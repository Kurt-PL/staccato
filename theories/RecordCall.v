(** RecordCall.v -- bridge A at a call: the arguments (the walk's records of [Rule.call_s] against the events of [TraceSem.targs]), and what the
    walk leaves of the frame. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf Resolve UnfoldedFacts WalkCounters Trace TraceSem RunKinds FrameNames LifetimeCover RecordDefs RecordStatement RecordLeaf RecordSteps LifetimeCoverRun WalkRecords LeafRecordKinds MakingNodes RecordLog RecordLeafStmt.

Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma just_weaken : forall W lit sn q fs vms sig l k lo lo', lo' <= lo -> Just W lit sn q fs vms sig k lo l -> Just W lit sn q fs vms sig k lo' l.
Proof. intros W lit sn q fs vms sig l. induction l as [|e r IH]; intros k lo lo' L J; [exact I|]. cbn [Just] in *.
  destruct J as (m & Lm & [A B] & J). exists m. split; [lia|]. split; [split|exact J].
  - intros a Ia As. destruct (A a Ia As) as (j & x & Lj & R). exists j, x. split; [lia|exact R].
  - intros d s b E H. destruct (B d s b E H) as (h & x & H1 & H2 & H3 & H4 & H5 & H6 & H7 & R). exists h, x.
    repeat (split; [assumption|]). split; [lia|exact R]. Qed.

(** one argument, as [Rule.call_s] records it *)
Definition astep (F:Rule.frame) (n t b:nat) (w:facts) (pa:(nat*ty)*nat) : facts :=
  let '((p,pt),a) := pa in
  let ha := HArg (ffid F) n p in
  let w := s9_moveread F w a (Some pt) in
  let w := with_C (mkC ha t (inr (Some t)) None) w in
  s3_put F w a (Some pt) (Rule.V ha 0) b.
Lemma fx_astep : forall F n t b w pa, Fx w (astep F n t b w pa).
Proof. intros F n t b w [[p pt] a]. unfold astep. eapply fx_trans; [apply fx_moveread|]. eapply fx_trans; [apply fx_C|apply fx_put]. Qed.
Lemma fx_args : forall F n t b l w, Fx w (fold_left (astep F n t b) l w).
Proof. intros. apply fx_fold. intros. apply fx_astep. Qed.
Lemma pos_astep : forall F n t b w pa, fpos (astep F n t b w pa) = fpos w.
Proof. intros F n t b w [[p pt] a]. unfold astep, s3_put, s1_decay. destruct (vtype F a) as [[| |[] ?]|]; try reflexivity;
  destruct pt as [| |[] ?]; reflexivity. Qed.

(** the records of one argument *)
Lemma arg_records : forall F n q b W w p pt a, Bnd w -> fpos w = q -> Fx (astep F n q b w ((p,pt),a)) W ->
  let w1 := astep F n q b w ((p,pt),a) in
  (moves_ty (vtype F a) (Some pt) = true -> Has W q (nacc w1) (nacc w) (BVar (ffid F) a) [] MV) /\
  (forall kk, decays (vtype F a) (Some pt) kk -> BornOk W q (Some (born_var F w a)) ->
     exists j, nacc w <= j /\ Has W q (nacc w1) j (BVar (ffid F) a) [star] (md_of kk) /\
       exists h, In h (fH W) /\ hpos h = q /\ hbase h = BVar (ffid F) a /\ hpath h = [star] /\ hnode h = Rule.V (HArg (ffid F) n p) 0 /\
                 htr h = kk /\ born_at W q h /\ hown h = j).
Proof. intros F n q b W w p pt a B P X w1.
  assert (Ew : fend w1 = fend w).
  { unfold w1, astep, s3_put, s1_decay. destruct (vtype F a) as [[| |[] ?]|]; try reflexivity. all: destruct pt as [| |[] ?]; reflexivity. }
  set (wa := s9_moveread F w a (Some pt)).
  set (wc := with_C (mkC (HArg (ffid F) n p) q (inr (Some q)) None) wa).
  assert (W1 : w1 = s3_put F wc a (Some pt) (Rule.V (HArg (ffid F) n p) 0) b) by reflexivity.
  split.
  - intro M. apply (@has_of w w1 W q); try assumption.
    rewrite W1. eapply app_trans; [|exact (proj1 (proj2 (fx_put F wc a (Some pt) (Rule.V (HArg (ffid F) n p) 0) b)))].
    change (fA wc) with (fA wa). unfold wa, s9_moveread. cbv beta iota. rewrite M. apply app_refl.
  - intros kk (k1 & s1 & s2 & T1 & T2 & Kx1 & Kd & Nr) Bo.
    set (c := Rule.V (HArg (ffid F) n p) 0) in *.
    set (wE := with_E (of_value (Some pt) (put_edges (vnodes F a) c)) wc).
    assert (E1 : w1 = s4_hold (acc wE (BVar (ffid F) a) [star] (md_of kk)) (BVar (ffid F) a) [star] kk (put_node c) b (Some (born_var F wc a)) (nacc wE)).
    { rewrite W1. assert (Ep : pt = TRef kk s2) by (injection T2; auto). unfold s3_put, s1_decay, born_var. fold wE. rewrite T1, Ep. destruct k1; try discriminate Kx1; destruct kk; try discriminate Kd; try reflexivity; congruence. }
    assert (Bw : Bnd wE).
    { change (Bnd wc). change (Bnd wa). apply bnd_move, B. }
    assert (Pw : fpos wE = q). { change (fpos w = q). exact P. }
    assert (Le : nacc w <= nacc wE).
    { change (nacc wE) with (nacc wa). unfold wa, s9_moveread, nacc, acc, with_A. cbn [fA]. rewrite length_app. lia. }
    assert (H : Has W q (nacc w1) (nacc wE) (BVar (ffid F) a) [star] (md_of kk)).
    { apply (@has_of wE w1 W q); try assumption; try (rewrite E1; reflexivity). rewrite E1. apply app_refl. }
    exists (nacc wE). split; [exact Le|]. split; [exact H|].
    destruct X as (_ & _ & (x & Ex) & _). fold w1 in Ex.
    exists (mkH q (BVar (ffid F) a) [star] kk c b (Some (born_var F wc a)) (nacc wE)).
    split.
    { rewrite Ex. apply in_or_app. left. rewrite E1. unfold s4_hold, with_H. cbn [fH]. apply in_or_app. right. left.
      change (fpos (acc wE (BVar (ffid F) a) [star] (md_of kk))) with (fpos wE). rewrite Pw. reflexivity. }
    repeat (split; [reflexivity|]). split; [exact Bo|reflexivity]. Qed.

Lemma free_wr : forall lit vms c, free lit vms (EWrite (vloc_ c)).
Proof. intros lit vms c. split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I.
  destruct I as [<-|I]; [apply asks_bare|]. apply in_map_iff in I as (? & <- & _). reflexivity. Qed.
(** the events of one argument *)
Section Arg.
  Variables (W:facts) (sn q:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (sig:nat -> node).
  Notation lit := (2 * (2 + sn)).
  Variables (fid a c ca:nat) (ef:env) (m0:list (nat*nat)).
  Hypothesis InC : In ((fid,ef),m0) (combine fs vms).
  Hypothesis Ca : alook m0 a = Some ca.
  Lemma aloc : loc_is sn fs vms (vloc_ ca) (BVar fid a) [] = true.
  Proof. unfold loc_is. cbn [vloc_ fst snd map nl_eqb andb]. apply existsb_exists. exists ((fid,ef),m0). split; [exact InC|].
    cbn [fst snd]. rewrite Nat.eqb_refl, Ca, Nat.eqb_refl. reflexivity. Qed.
  Lemma aloc_dr : loc_is sn fs vms (vobj ca, [Dr]) (BVar fid a) [star] = true.
  Proof. unfold loc_is. cbn [fst snd map tstep nl_eqb]. rewrite Nat.eqb_refl. cbn [andb]. apply existsb_exists. exists ((fid,ef),m0). split; [exact InC|].
    cbn [fst snd]. rewrite Nat.eqb_refl, Ca, Nat.eqb_refl. reflexivity. Qed.

  Variables (k0 k' :kd) (lo hi k:nat).
  Hypothesis Lh : lo <= hi.
  Hypothesis As : k' = k0 \/ kd_decays k0 k' = true.
  Hypothesis Xfer : is_transfer k0 (Some k') = true -> exists j x, lo <= j < hi /\ nth_error (fA W) j = Some x /\ x = mkA q (BVar fid a) [] MV /\ alook_ (fend W) j = None.
  Hypothesis Dec : kx k0 = true -> kd_decays k0 k' = true -> tw (tribe_of k') = true -> exists j, lo <= j < hi /\ nth_error (fA W) j = Some (mkA q (BVar fid a) [star] (md_of k')) /\ alook_ (fend W) j = None /\
    exists h, In h (fH W) /\ hpos h = q /\ hbase h = BVar fid a /\ hpath h = [star] /\ hnode h = sig k /\ htr h = k' /\ born_at W q h /\ hown h = j.

  Lemma arg_events : forall r, let mv := move_ev (vloc_ ca) (vloc_ c) k0 (Some k') in
    Just W lit sn q fs vms sig (k + ntok mv) hi r -> Just W lit sn q fs vms sig k lo (mv ++ r).
  Proof. intros r mv J. subst mv.
    assert (Wd : asks vms (vloc_ c, KWrite) = false) by apply asks_bare.
    assert (Fr : forall l, free lit vms (ERead l)) by (intro; apply silent_free, reads_silent).
    assert (One : forall x, ev_rec W lit sn q fs vms sig k lo hi x -> Just W lit sn q fs vms sig (k + ntok [x]) hi r ->
              Just W lit sn q fs vms sig k lo ([x] ++ r)).
    { intros x R J1. cbn [app Just]. exists hi. split; [exact Lh|]. split; assumption. }
    assert (Two : forall l, Just W lit sn q fs vms sig (k + ntok [ERead l; EWrite (vloc_ c)]) hi r ->
              Just W lit sn q fs vms sig k lo ([ERead l; EWrite (vloc_ c)] ++ r)).
    { intros l J1. apply (@free_just W lit sn q fs vms sig [ERead l; EWrite (vloc_ c)] r k lo).
      - constructor; [apply Fr|]. constructor; [|constructor]. apply free_wr.
      - exact (just_weaken _ _ _ _ _ _ _ _ _ Lh J1). }
    assert (Cp : Just W lit sn q fs vms sig (k + ntok [ECopy (vloc_ ca) (vloc_ c)]) hi r ->
                 Just W lit sn q fs vms sig k lo ([ECopy (vloc_ ca) (vloc_ c)] ++ r)).
    { apply One. split; [|discriminate]. apply accs_recs. intros x [<-|[<-|[]]] S; [discriminate S|rewrite Wd in S; discriminate S]. }
    assert (Mks : Just W lit sn q fs vms sig (k + ntok [EMake (vloc_ c) (vobj ca, [Dr]) TS]) hi r ->
                  Just W lit sn q fs vms sig k lo ([EMake (vloc_ c) (vobj ca, [Dr]) TS] ++ r)).
    { apply One. split.
      - apply accs_recs. intros x [<-|[<-|[]]] S; [discriminate S|rewrite Wd in S; discriminate S].
      - intros d s x E H. injection E as <- <- <-. exfalso. apply andb_prop in H as [H _]. unfold needs_hold in H. cbn [tm orb fst] in H.
        apply andb_prop in H as [H _]. unfold vobj in H. replace (2*ca+1) with (1 + 2*ca) in H by lia.
        rewrite Nat.even_add_mul_2 in H. discriminate H. }
    destruct As as [->|D].
    - assert (Mvs : kx k0 = true -> Just W lit sn q fs vms sig (k + ntok [EMove (vloc_ ca) (vloc_ c)]) hi r ->
                    Just W lit sn q fs vms sig k lo ([EMove (vloc_ ca) (vloc_ c)] ++ r)).
      { intros Kx. apply One. split; [|discriminate]. apply accs_recs. intros x [<-|[<-|[]]] S; [|rewrite Wd in S; discriminate S].
        destruct Xfer as (j & y & Lj & Nj & -> & Fe); [clear -Kx; destruct k0; try discriminate Kx; reflexivity|]. exists j, (mkA q (BVar fid a) [] MV).
        split; [exact Lj|]. repeat (split; [assumption || reflexivity|]). split; [exact aloc|exact Fe]. }
      destruct k0; cbn [move_ev kd_decays] in J |- *; [apply Mvs; [reflexivity|exact J]|apply Cp, J|apply Cp, J|apply Two, J|apply Mvs; [reflexivity|exact J]].
    - (* an exclusive reference decays to one that asks for a record *)
      assert (Rec : kx k0 = true -> tw (tribe_of k') = true -> Just W lit sn q fs vms sig (k + ntok [EMake (vloc_ c) (vobj ca, [Dr]) (tribe_of k')]) hi r ->
                    Just W lit sn q fs vms sig k lo ([EMake (vloc_ c) (vobj ca, [Dr]) (tribe_of k')] ++ r)).
      { intros Kx Tw. destruct (Dec Kx D Tw) as (j & Lj & Nj & Fe & h & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
        apply One. split.
        + apply accs_recs. intros x [<-|[<-|[]]] S; [|rewrite Wd in S; discriminate S]. exists j, (mkA q (BVar fid a) [star] (md_of k')).
          split; [exact Lj|]. split; [exact Nj|]. split; [reflexivity|]. split; [clear -Tw; destruct k'; try discriminate Tw; reflexivity|]. split; [exact aloc_dr|exact Fe].
        + intros d s x Ev Nh. injection Ev as <- <- <-. exists h, (mkA q (BVar fid a) [star] (md_of k')).
          split; [exact H1|]. split; [exact H2|]. split; [rewrite H3, H4; exact aloc_dr|]. split; [exact H5|].
          split; [rewrite H6; clear -Tw; destruct k'; try discriminate Tw; reflexivity|]. split; [exact H7|]. split; [rewrite H8; exact Lj|]. split; [rewrite H8; exact Nj|].
          split; [reflexivity|]. split; [symmetry; exact H3|]. split; [symmetry; exact H4|]. split; [rewrite H6; reflexivity|rewrite H8; exact Fe]. }
      destruct k0, k'; try discriminate D; cbn [move_ev kd_decays tribe_of fst snd vloc_ app] in J |- *;
        try (apply Two, J; fail); try (apply Mks, J; fail); (apply Rec; [reflexivity|reflexivity|exact J]). Qed.
End Arg.

(** all the arguments *)
Section Args.
  Variables (W:facts) (sn q:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (sig:nat -> node).
  Notation lit := (2 * (2 + sn)).
  Variables (F:Rule.frame) (n b:nat) (ef:env) (m0:list (nat*nat)) (I:tinfo) (rt:option ty) (O:RunKinds.oty) (sc:list nat) (g0_:ghost) (e0:env).
  Hypothesis InC : In ((ffid F,ef),m0) (combine fs vms).
  Hypothesis Iv : Inv I sc g0_ e0.
  Hypothesis M0 : m0 = vm g0_.
  Hypothesis Fi : fty F = I.
  Hypothesis Born_ : forall a, In a sc -> forall w0, BornOk W q (Some (born_var F w0 a)).

  Lemma args_just : forall args ps e g sg acc wa,
    TyE O I rt e -> (forall v, in_force e v = true -> in_force e0 v = true) -> vm g = m0 ->
    forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args ps) = true ->
    Bnd wa -> fpos wa = q -> Fx (fold_left (astep F n q b) (combine ps args) wa) W ->
    agr sig (nt g) (argsigs (ffid F) n args ps e g sg) ->
    exists l, adds g (fst (targs args ps e g sg acc)) l /\ Just W lit sn q fs vms sig (nt g) (nacc wa) l
              /\ ntok l = length (argsigs (ffid F) n args ps e g sg).
  Proof. induction args as [|a args IH]; intros ps e g sg acc wa Ty Fo Vg Wf0 Bw Pw Fw Ag.
    - cbn [targs argsigs fst]. exists []. split; [apply adds_refl|]. split; [exact Logic.I|reflexivity].
    - destruct ps as [|[p pt] ps].
      + cbn [targs argsigs fst]. exists []. split; [apply adds_refl|]. split; [exact Logic.I|reflexivity].
      + cbn [combine forallb fst snd] in Wf0. apply andb_prop in Wf0 as [As0 Wf1].
        cbn [combine fold_left] in Fw. set (wa1 := astep F n q b wa ((p,pt),a)) in *.
        assert (F1 : Fx wa1 W) by (eapply fx_trans; [apply fx_args|exact Fw]).
        assert (Fa : Fx wa wa1) by apply fx_astep.
        cbn [targs argsigs] in Ag |- *. cbn [gfresh snd fst] in Ag |- *.
        match goal with |- context [emit ?g1 (mv_var e g a ?c ?t)] => set (ga := g1) in *; set (mv := mv_var e g a c t) in *; set (g2 := emit ga mv) in * end.
        assert (A2 : adds g g2 mv) by reflexivity.
        rewrite (way_toks_eq 0 A2) in Ag |- *.
        destruct (agr_app sn _ _ Ag) as [Ag1 Ag2]. rewrite repeat_length in Ag2.
        (* this argument *)
        assert (Step : forall r, Just W lit sn q fs vms sig (nt g + ntok mv) (nacc wa1) r -> Just W lit sn q fs vms sig (nt g) (nacc wa) (mv ++ r)).
        { intros r J. unfold mv, mv_var in J |- *. destruct (vkd e a) as [k0|] eqn:Vk.
          2:{ cbn [app]. change (ntok []) with 0 in J. rewrite Nat.add_0_r in J. exact (just_weaken _ _ _ _ _ _ _ _ _ (proj1 Fa) J). }
          destruct (vkd_ty _ Ty Vk) as (s & Vu). rewrite Vu in As0. destruct (asg_ref _ _ _ As0) as (k' & Dt & Dk).
          assert (Tk : tkind (Some pt) = Some k') by (rewrite Dt; reflexivity). rewrite Tk in J |- *.
          assert (Bo : alook (ev e) a <> None).
          { unfold vkd in Vk. destruct (alook (ev e) a); [discriminate|discriminate Vk]. }
          assert (Fc : in_force e0 a = true). { apply Fo. unfold in_force. destruct (alook (ev e) a); [|congruence]. rewrite orb_true_r. reflexivity. }
          destruct (cell_of Iv _ Fc) as ((ca & Hc) & Sa); [congruence|].
          assert (Vc : vc g a = ca) by (unfold vc; rewrite Vg, M0, Hc; reflexivity). rewrite Vc in J |- *.
          assert (Vf : vtype F a = Some (TRef k0 s)) by (unfold vtype; rewrite Fi; exact Vu).
          destruct (@arg_records F n q b W wa p pt a Bw Pw F1) as (Rx & Rd). fold wa1 in Rx, Rd.
          eapply arg_events with (fid := ffid F) (a := a) (ef := ef) (m0 := m0); try eassumption.
          - rewrite M0. exact Hc.
          - exact (proj1 Fa).
          - intros Tr. assert (X : moves_ty (vtype F a) (Some pt) = true).
            { rewrite Vf, Dt. clear -Tr Dk. destruct Dk as [->|Dk]; [|destruct k0, k'; discriminate Tr || discriminate Dk]. destruct k0; try discriminate Tr; reflexivity. }
            destruct (Rx X) as (L1 & N1 & E1). exists (nacc wa), (mkA q (BVar (ffid F) a) [] MV). rewrite <- Pw at 2. rewrite Pw.
            split; [split; [apply le_n|exact L1]|]. split; [exact N1|]. split; [reflexivity|exact E1].
          - intros Kx0 Kd Tw. assert (D : decays (vtype F a) (Some pt) k').
            { exists k0, s, s. rewrite Vf, Dt. repeat (split; [first [reflexivity|assumption]|]). intros ->. discriminate Tw. }
            destruct (Rd k' D (Born_ _ Sa wa)) as (j & Lj & (Lt & Nj & Ej) & h & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8).
            exists j. split; [split; assumption|]. split; [exact Nj|]. split; [exact Ej|]. exists h.
            repeat (split; [assumption|]). split; [|repeat (split; [assumption|]); exact H8].
            rewrite H5. symmetry. eapply (agr_rep sn); [exact Ag1|]. split; [apply le_n|].
            unfold mv, mv_var. rewrite Vk, Tk. clear -Kd Tw. destruct k0, k'; try discriminate Kd; try discriminate Tw; cbn; lia. }
        destruct (rdt e a (tkind (Some pt)) sg) as [[xe|] sg1] eqn:R.
        2:{ exists mv. cbn [fst]. split; [exact A2|]. split.
            - rewrite <- (app_nil_r mv). apply Step. exact Logic.I.
            - rewrite app_nil_r, repeat_length. reflexivity. }
        destruct (@rdt_typed _ O _ _ e a _ _ _ _ Ty R) as (x0 & _ & _ & _ & _ & Ty1 & _).
        destruct (@rdt_mod _ _ _ _ _ _ R) as (x1 & _ & _ & _ & M & _).
        assert (N2 : nt g2 = nt g + ntok mv) by exact (nt_adds A2).
        rewrite <- N2 in Ag2.
        destruct (IH ps (snd xe) g2 sg1 (aset acc p (nv g)) wa1 Ty1 (fun v H => Fo v (m_force M _ H)) Vg Wf1
                    (fx_bnd Bw Fa) ltac:(unfold wa1; rewrite pos_astep; exact Pw) Fw Ag2) as (l & A3 & J & Nl).
        exists (mv ++ l). split; [exact (adds_trans A2 A3)|]. split.
        * apply Step. rewrite <- N2. exact J.
        * rewrite ntok_app, length_app, repeat_length, Nl. reflexivity.
  Qed.
End Args.

Section Fexs.
  Variable Q : prog.
  Lemma wl_fex : forall d l b D F w, Fex (dnl l) F (fst (WL Q d l b D F w)).
  Proof. exact (FrameNames.wl_fex Q). Qed.

  (** the parameters: each in the block of the body *)
  Lemma params_frame : forall g b F w, fobj (fst (declare_params Q g b F w)) = fobj F /\ fdflt (fst (declare_params Q g b F w)) = fdflt F /\
    fR (fst (declare_params Q g b F w)) = fR F /\ fcall (fst (declare_params Q g b F w)) = fcall F /\
    (forall v x, alook_ (fvar (fst (declare_params Q g b F w))) v = Some x -> alook_ (fvar F) v = Some x \/ (fst x = b /\ In v (map fst (params g)))) /\
    (forall v, ~ In v (map fst (params g)) -> alook_ (fvar (fst (declare_params Q g b F w))) v = alook_ (fvar F) v).
  Proof. intros g b F w. unfold declare_params.
    set (f := fun (Fw:Rule.frame*facts) (p:nat*ty) => let '(F0,w0) := Fw in
                  let '(F1,w1) := s5_declare F0 w0 b (bs (blook w0 b) - 1) (fst p) (s5_early Q F0 (body g) (fst p)) in (fr_def F1 (fst p), w1)).
    change (let r := fst (fold_left f (params g) (F,w)) in
      fobj r = fobj F /\ fdflt r = fdflt F /\ fR r = fR F /\ fcall r = fcall F /\
      (forall v x, alook_ (fvar r) v = Some x -> alook_ (fvar F) v = Some x \/ (fst x = b /\ In v (map fst (params g)))) /\
      (forall v, ~ In v (map fst (params g)) -> alook_ (fvar r) v = alook_ (fvar F) v)).
    cbv zeta. generalize (params g). intro l. revert F w. induction l as [|p r IH]; intros F w.
    - cbn [fold_left fst map]. repeat split; auto.
    - cbn [fold_left map].
      set (y := f (F,w) p). assert (Y : fobj (fst y) = fobj F /\ fdflt (fst y) = fdflt F /\ fR (fst y) = fR F /\ fcall (fst y) = fcall F /\
        exists sq, fvar (fst y) = (fst p, (b,sq)) :: fvar F).
      { unfold y, f, s5_declare. cbn [fst fr_def fr_var fobj fdflt fR fcall fvar]. repeat split. eexists. reflexivity. }
      destruct y as [F1 w1]. cbn [fst] in Y. destruct Y as (Y1 & Y2 & Y3 & Y4 & sq & Y5).
      destruct (IH F1 w1) as (A & B & C & D & E & G). repeat (split; [congruence|]). split.
      + intros v x H. destruct (E v x H) as [K|[K1 K2]]; [|right; split; [exact K1|right; exact K2]].
        rewrite Y5 in K. unfold alook_ in K. cbn [find fst] in K. destruct (Nat.eqb_spec (fst p) v) as [<-|Ne].
        * cbn [snd] in K. injection K as <-. right. split; [reflexivity|left; reflexivity].
        * left. exact K.
      + intros v H. rewrite G by (intro; apply H; right; assumption). rewrite Y5. apply alook_cons_ne. intro E0. apply H. left. exact E0. Qed.
End Fexs.
End WithTable.

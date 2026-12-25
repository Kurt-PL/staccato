(** OriginInvSteps.v -- every statement that is not compound and no call, and the end of a scope, keep [OriginInv.Inv]; [needsO] = the edges that this asks for. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Sem Rule Wf OriginGhost OriginInvEdges OriginInv OriginInvPlaces RunKinds.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** what the steps ask for, of the statement [st] in a body whose typing is [I] and whose result type is [rt] (the frame of the root) *)
Definition needsO (fr:nat) (R:node) (I:tinfo) (rt:option ty) (st:stmt) : list edge :=
  let vt := fun v => tlookup (vars I) v in
  let cp := fun (a b:node) => s3_copy (view a) (view b) in
  let vn := fun v => V (HVar fr v) 0 in
  match st with
  | SRef v k pl => match k with KR => [] | _ => s3_through (rthru_of fr pl) (vn v) ++ s3_copy (behind pl (rcont_of fr pl)) [V (HVar fr v) 1; V (HVar fr v) 2; V (HVar fr v) 2] end
  | SCopy v w => if carries (vt v) then cp (vn w) (vn v) else []
  | SLoad v pl =>
      (if carries (vt v) then cp (rcont_of fr pl) (vn v) else []) ++
      (if decays_ty (place_ty I pl) (vt v) then s3_through (rthru_of fr pl) (vn v) else [])
  | SStore pl w => if carries (place_ty I pl) then put_edges (view (vn w)) (rcont_of fr pl) else []
  | SGst w => cp (vn w) (V HStat 0)
  | SGld v => cp (V HStat 0) (vn v)
  | SRet vs => flat_map (fun iw => if carries (ret_ty rt (fst iw)) then cp (vn (snd iw)) R else []) (enum vs)
  | _ => [] end.
(** a declaration declares a name that is not in force (the resolved form: every binding has a number of its own) *)
Definition fresh_decl (e:env) (st:stmt) : Prop :=
  match st with SDecl v _ | SObj v _ => alook (ev e) v = None /\ alook (eo e) v = None | _ => True end.

Section S.
  Variable E : list edge.
  Variable fr : nat.
  Variable Rn : node.
  Hypothesis DR : depth_ok Rn.
  Notation Inv := (Inv E fr Rn).
  Notation good := (good E).
  Notation carried := (carried E).

  Lemma good_unm : forall g n t x, managedv x = None -> good g n t x.
  Proof. intros g n t x H l M. congruence. Qed.
  Lemma depth0 : forall h, depth_ok (V h 0). Proof. intro h. split; cbn; [lia|reflexivity]. Qed.

  (** a value goes to a holder through a copy: J1 and J2 arrive, and the node at which a decayed reference is made reaches the holder *)
  Definition flow (x h sig:node) : Prop :=
    forall sigs, J1 E sigs x -> J1 E sigs h /\ (forall b, J2 E b x -> J2 E b h) /\ J1 E (sig :: sigs) h.
  Lemma flow_copy : forall a h, depth_ok a -> depth_ok h -> incl (s3_copy (view a) (view h)) E -> flow a h h.
  Proof. intros a h Da Dh Ed sigs K. destruct (copy_keeps (sigs:=sigs) Da Dh Ed K) as (A & B). split; [exact A|]. split; [exact B|].
    intros s [<-|In_]; [apply dep_refl|exact (A _ In_)]. Qed.

  (** the value [x] in the holder [n] arrives (converted: [y]) at the holder [h] *)
  Lemma arrive : forall e s g n t x y from to sig c h g' t',
    Inv e s g -> good g n t x -> (forall l, managedv y = Some l -> managedv x = Some l) ->
    pass g t from to sig c = (g', t') -> (managedv y <> None -> flow n h sig) ->
    Inv e s g' /\ gext g g' /\ gv g' = gv g /\ gc g' = gc g /\ gco g' = gco g /\ good g' h t' y.
  Proof. intros e s g n t x y from to sig c h g' t' I G Ref P Fl. unfold pass in P. destruct (is_dec from to).
    - destruct (new_tok sig (gtok g t) (xto to) c (fun _ => torig_of g t) g) as [g1 i] eqn:N. injection P as <- <-.
      assert (Ow : old_w g1 s (torig_of g t)).
      { pose proof (torig_old t I) as O. unfold new_tok in N. injection N as <- <-. destruct (torig_of g t); cbn in *; [exact O|lia]. }
      destruct (@newtok_inv _ E fr Rn e s g _ _ _ _ _ _ _ g1 None I N eq_refl ltac:(intros a Q; discriminate Q) Ow) as (I2 & X & Gn & Gv & Gc_ & Gco & _ & At & _).
      split; [exact I2|]. split; [exact X|]. split; [exact Gv|]. split; [exact Gc_|]. split; [exact Gco|].
      intros l M. destruct (G l (Ref _ M)) as (j & Tj & Lj & Cj & J). assert (F : flow n h sig) by (apply Fl; congruence).
      assert (Fr : fresh_ok e s g) by exact (ifr I).
      exists i. split; [reflexivity|]. split; [lia|]. split.
      + intros r Hr. unfold anc_of in Hr. rewrite At in Hr. cbn [tanc] in Hr. destruct Hr as [<-|Hr].
        * eexists. split; [exact At|]. cbn [tsig]. apply (proj2 (proj2 (F [] ltac:(intros z [])))). left. reflexivity.
        * rewrite Tj in Hr. cbn [gtok flat_map] in Hr. rewrite app_nil_r in Hr. destruct (Cj r Hr) as (R & L & D).
          destruct X as (_ & _ & X3). destruct (X3 r (anc_old _ _ Fr Hr)) as (T' & _). exists R. split; [congruence|].
          apply (proj1 (F [tsig R] ltac:(intros z [<-|[]]; exact D))). left. reflexivity.
      + assert (To : torig_of g1 (Some i) = torig_of g (Some j)) by (rewrite <- Tj; unfold torig_of at 1; rewrite At; reflexivity).
        assert (W : old_w g s (torig_of g (Some j))) by (rewrite <- Tj; exact (torig_old t I)).
        assert (On : forall o, alpha_w g1 (ON o) = alpha_w g (ON o)) by (intro o; destruct X as (_ & Xa & _); cbn [alpha_w]; rewrite Xa; reflexivity).
        rewrite To, (alpha_ext s _ X W), On. unfold al. rewrite To, (alpha_ext s _ X W).
        destruct (marked (alpha_w g (torig_of g (Some j)))); [exact J|]. exact (proj1 (proj2 (F [] ltac:(intros z []))) _ J).
    - injection P as <- <-. split; [exact I|]. split; [apply gext_refl|]. repeat (split; [reflexivity|]).
      intros l M. destruct (G l (Ref _ M)) as (j & Tj & Lj & Cj & J). assert (F : flow n h sig) by (apply Fl; congruence).
      exists j. split; [exact Tj|]. split; [exact Lj|]. split; [|destruct (marked (alpha_w g (torig_of g (Some j)))); [exact J|exact (proj1 (proj2 (F [] ltac:(intros z []))) _ J)]].
      intros r Hr. destruct (Cj r Hr) as (R & L & D). exists R. split; [exact L|]. apply (proj1 (F [tsig R] ltac:(intros z [<-|[]]; exact D))). left. reflexivity. Qed.

  (** a new token with an origin of its own, one behind the variable [v]: a literal, a making from `%` *)
  Lemma inv_own : forall e s g v x c g1 i y, new_tok (V (HVar fr v) 0) [] x c OW g = (g1,i) -> Inv e s g ->
    let g2 := setl i (V (HVar fr v) 1) g1 in Inv e s g2 /\ gv g2 = gv g /\ good g2 (V (HVar fr v) 0) (Some i) y.
  Proof. intros e s g v x c g1 i y N I g2.
    assert (Ow : old_w g2 s (OW i)). { unfold new_tok in N. injection N as <- <-. cbn. lia. }
    destruct (@newtok_inv _ E fr Rn e s g _ _ _ _ _ _ _ g2 (Some (V (HVar fr v) 1)) I N eq_refl
                ltac:(intros a Q; injection Q as <-; split; [split; cbn; [lia|reflexivity]|reflexivity]) Ow) as (I2 & X & Gn & Gv & _ & _ & _ & At & Al).
    split; [exact I2|]. split; [exact Gv|]. intros l _. exists i. split; [reflexivity|]. split; [lia|]. split.
    - intros r Hr. unfold anc_of in Hr. rewrite At in Hr. cbn [tanc flat_map] in Hr. destruct Hr as [<-|[]].
      eexists. split; [exact At|]. apply dep_refl.
    - unfold al, torig_of. rewrite At. cbn [torig alpha_w]. rewrite (Al _ eq_refl). exact (J2_behind E (V (HVar fr v) 0)). Qed.

  (** a reference made in a holder and decayed there: J1 and J2 need no edge *)
  Lemma decay_here : forall e s g n i x y from to c g' t, Inv e s g -> good g n (Some i) x -> (forall l, managedv y = Some l -> managedv x = Some l) ->
    pass g (Some i) from to n c = (g', t) -> Inv e s g' /\ good g' n t y.
  Proof. intros e s g n i x y from to c g' t I G Ref P. unfold pass in P. destruct (is_dec from to).
    - destruct (new_tok n (gtok g (Some i)) (xto to) c (fun _ => torig_of g (Some i)) g) as [g1 j] eqn:N. injection P as <- <-.
      assert (Ow : old_w g1 s (torig_of g (Some i))).
      { pose proof (torig_old (Some i) I) as O. unfold new_tok in N. injection N as <- <-. destruct (torig_of g (Some i)); cbn in *; [exact O|lia]. }
      destruct (@newtok_inv _ E fr Rn e s g _ _ _ _ _ _ _ g1 None I N eq_refl ltac:(intros a Q; discriminate Q) Ow) as (I2 & X & Gn & _ & _ & _ & _ & At & _).
      split; [exact I2|]. intros l M. destruct (G l (Ref _ M)) as (i0 & Q & Li & C & J). injection Q as <-.
      assert (Fr : fresh_ok e s g) by exact (ifr I). exists j. split; [reflexivity|]. split; [lia|]. split.
      + intros r Hr. unfold anc_of in Hr. rewrite At in Hr. cbn [tanc gtok flat_map] in Hr. rewrite app_nil_r in Hr. destruct Hr as [<-|Hr].
        * eexists. split; [exact At|apply dep_refl].
        * destruct (C r Hr) as (R0 & L0 & D). destruct X as (_ & _ & X3). destruct (X3 r (anc_old _ _ Fr Hr)) as (T' & _). exists R0. split; [congruence|exact D].
      + assert (To : torig_of g1 (Some j) = torig_of g (Some i)) by (unfold torig_of at 1; rewrite At; reflexivity).
        assert (On : forall o, alpha_w g1 (ON o) = alpha_w g (ON o)) by (intro o; destruct X as (_ & Xa & _); cbn [alpha_w]; rewrite Xa; reflexivity).
        rewrite To, (alpha_ext s _ X (torig_old (Some i) I)), On. unfold al. rewrite To, (alpha_ext s _ X (torig_old (Some i) I)). exact J.
    - injection P as <- <-. split; [exact I|]. intros l M. exact (G l (Ref _ M)). Qed.

  (** the value [conv (vtk e v) x] is assigned to [v]; its token is [t] *)
  Lemma assign : forall e s g v t x e' s', define e v x s = (Some e', s') -> Inv e s g ->
    good g (V (HVar fr v) 0) t (conv (vtk e v) x) -> Inv e' s' (setv v t g).
  Proof. intros e s g v t x e' s' H I G. destruct (@define_inv _ E fr Rn e s g v t x e' s' H I G) as (-> & R). exact R. Qed.
  Lemma drop : forall e s g v x e' s', define e v x s = (Some e', s') -> Inv e s g -> managedv (conv (vtk e v) x) = None -> Inv e' s' (setv v None g).
  Proof. intros. eapply assign; eauto. apply good_unm. assumption. Qed.

  Lemma inv_dead_if : forall e s g w (b:bool), Inv e s g -> Inv (if b then env_set e w VDead else e) s g.
  Proof. intros e s g w [|] I; [apply inv_dead, I|exact I]. Qed.

  (** the leaves of a [return] arrive at the result node one after the other *)
  Lemma rets_arrive : forall O I rt vs i e s g ts ys s', TyE O I rt e -> Inv e s g ->
    (forall j w, nth_error vs j = Some w -> exists t, ret_ty rt (i+j) = Some t /\ asg (tlookup (vars I) w) (Some t) = true /\ (carries (Some t) = true -> incl (s3_copy (view (V (HVar fr w) 0)) (view Rn)) E)) ->
    rdrets e i vs s = (Some ys, s') ->
    exists g1 new, rghost Rn i vs e s g ts = setr (ts ++ new) g1 /\ Inv (snd ys) s' g1 /\ gext g g1 /\ length new = length (fst ys)
      /\ (forall j x, nth_error (fst ys) j = Some x -> good g1 Rn (nth j new None) x).
  Proof. intros O I rt. induction vs as [|w r IH]; intros i e s g ts ys s' Ty Iv W H; cbn [rdrets] in H.
    - unfold mret in H. injection H as <- <-. exists g, []. rewrite app_nil_r. cbn [rghost fst snd]. split; [reflexivity|]. split; [exact Iv|]. split; [apply gext_refl|]. split; [reflexivity|].
      intros [|j] x N; discriminate N.
    - unfold mbind at 1 in H. fold (rtk e i) in H. destruct (rdt e w (rtk e i) s) as [[[x1 e1]|] s0] eqn:Rd; [|discriminate H]. cbn [fst snd] in H.
      destruct (W 0 w eq_refl) as (t0 & Rt & As & Ed). rewrite Nat.add_0_r in Rt. destruct (asg_some _ _ As) as (a & b & Va & Tb & Ab). injection Tb as <-.
      destruct (rdt_typed Ty Rd) as (x & Hw & Nd & Kx & Fx & E1 & K0). cbn [fst snd] in Fx, E1. rewrite Va in Kx.
      assert (I0 : Inv e1 s0 g).
      { apply (inv_same K0). unfold rdt in Rd. rewrite Hw in Rd. destruct x as [|k l lam f]; [contradiction|].
        unfold mbind, tick, add_use, mmod, mret in Rd. cbn beta iota zeta in Rd. injection Rd as _ <- _. apply inv_dead_if, Iv. }
      assert (Rk : rtk e i = tkind (Some t0)) by (unfold rtk; rewrite (te_ert Ty), Rt; reflexivity).
      cbn [rghost]. destruct (pass g (alook (gv g) w) (vk e w) (rtk e i) Rn (clk s)) as [g1 t] eqn:Ps. rewrite Rd. cbn [fst snd].
      assert (Ref : forall l, managedv x1 = Some l -> managedv x = Some l) by (intros l M; rewrite Fx in M; exact (managed_conv _ _ M)).
      assert (Fl : managedv x1 <> None -> flow (V (HVar fr w) 0) Rn Rn).
      { intro M. destruct (managedv x1) as [l|] eqn:My; [|contradiction]. apply flow_copy; try apply depth0; try exact DR.
        assert (Ky : kinded O (Some t0) x1) by (rewrite Fx, Rk; exact (conv_kinded Kx Ab)).
        exact (Ed (carries_val _ _ _ Ky My)). }
      destruct (@arrive e1 s0 g (V (HVar fr w) 0) (alook (gv g) w) x x1 (vk e w) (rtk e i) Rn (clk s) Rn g1 t I0 (iv Iv w Hw) Ref Ps Fl)
        as (I1 & X1 & _ & _ & _ & Gd).
      unfold mbind at 1 in H. destruct (rdrets e1 (S i) r s0) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- <-. cbn [fst snd].
      destruct (IH (S i) e1 s0 g1 (ts ++ [t]) yr s2 E1 I1) as (g2 & new & G2 & I2 & X2 & Ln & Gs); [|exact R2|].
      { intros j u N. destruct (W (S j) u N) as (t' & Q). rewrite Nat.add_succ_r in Q. exists t'. exact Q. }
      exists g2, (t :: new). rewrite G2, <- app_assoc. cbn [app]. split; [reflexivity|]. split; [exact I2|]. split; [exact (gext_trans X1 X2)|].
      split; [cbn [length]; congruence|]. intros [|j] y N; cbn [nth_error nth] in *; [|exact (Gs j y N)].
      injection N as <-.
      eapply good_ext; [exact (ifr I1)|exact X2|exact Gd].
      Unshelve. exact e1. Qed.
  Lemma enum_in : forall (A:Type) (l:list A) k j w, nth_error l j = Some w -> In (k+j, w) (combine (seq k (length l)) l).
  Proof. intros A l. induction l as [|a r IH]; intros k [|j] w N; try discriminate N; cbn [nth_error length seq combine] in *.
    - injection N as <-. left. rewrite Nat.add_0_r. reflexivity.
    - right. rewrite Nat.add_succ_r. exact (IH (S k) j w N). Qed.

  (* ---------- every statement that is not compound and no call ---------- *)
  Theorem stepO : forall P x e s g e' s' O I rt, leaf x = true -> wf_stmt P I rt x = true -> decl_ok I x ->
    exec_s P 1 x e s = (Some e', s') -> TyE O I rt e -> TyH O s -> Inv e s g -> incl (needsO fr Rn I rt x) E -> fresh_decl e x ->
    Inv e' s' (gstep fr Rn x e s g).
  Proof.
    intros P x e s g e' s' O I rt L Wx Dx H Ty Hp Iv Ed Fd.
    destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
      try discriminate L; cbn [wf_stmt] in Wx; try discriminate Wx; cbn [exec_s] in H; cbn [needsO] in Ed.
    - (* SObj *)
      cbn [fresh_decl] in Fd. destruct Fd as (Fv & Fo). unfold mbind in H. destruct (mkobj true t s) as [[i|] s1] eqn:M; [|discriminate H].
      unfold mret in H. injection H as <- <-. destruct (inv_newobj M Iv) as (Ei & I1). cbn [gstep]. subst i.
      assert (Old : forall w0, old_w g s w0 -> alpha_w (seta (S (nid s)) (V (HObj fr v) 0) g) w0 = alpha_w g w0).
      { intros [o|j] X; cbn [alpha_w seta ga gl]; [|reflexivity]. cbn in X. rewrite alook_aset_. destruct (Nat.eqb_spec (S (nid s)) o); [lia|reflexivity]. }
      assert (N1 : nid s1 = S (nid s)). { unfold mkobj in M. injection M as <-. reflexivity. }
      set (g' := seta (S (nid s)) (V (HObj fr v) 0) g).
      assert (Gd : forall n t0 y, good g n t0 y -> good g' n t0 y).
      { intros n t0 y G l Ml. destruct (G l Ml) as (j & Q & Lj & Cj & J). exists j. split; [exact Q|]. split; [exact Lj|]. split; [exact Cj|].
        change (torig_of g' (Some j)) with (torig_of g (Some j)).
        assert (Q1 : alpha_w g' (torig_of g (Some j)) = alpha_w g (torig_of g (Some j))) by exact (Old _ (torig_old (Some j) Iv)). rewrite Q1.
        replace (al g' j) with (al g j) by (symmetry; exact Q1).
        destruct (marked (alpha_w g (torig_of g (Some j)))); [|exact J]. assert (Q2 : alpha_w g' (ON (fst l)) = alpha_w g (ON (fst l))); [apply Old|rewrite Q2; exact J].
        cbn [alpha_w] in J. cbn [old_w]. destruct (alook (ga g) (fst l)) as [a9|] eqn:A9; [|discriminate J]. exact (proj1 (proj2 (iga Iv _ A9))). }
      pose proof Iv as [_ B0 _ _ _ _ _ Ga0 _ _ _ Lim0].
      assert (Ga1 : forall o a, alook (ga g) o = Some a -> o <= nid s) by (intros o a Q; exact (proj1 (proj2 (Ga0 _ _ Q)))). destruct I1 as [A B B' C D F Gh J K M0 P0 Q0].
      unfold decl_obj. constructor; cbn [ev eo eret ewhy decl]; auto.
      + intros u y Hu. rewrite (adel_none _ _ Fv) in Hu. exact (Gd _ _ _ (A _ _ Hu)).
      + intros o ob q y Ho Hq. assert (Ob : alook (objt s) o = Some ob).
        { unfold mkobj in M. injection M as <-. cbn [objt] in Ho. rewrite alook_aset_ in Ho. destruct (Nat.eqb_spec (S (nid s)) o); [injection Ho as <-; discriminate Hq|exact Ho]. }
        destruct (B _ _ _ _ Ho Hq) as (W0 & G0). split; [exact W0|]. change (corig g' o q) with (corig g o q). change (ctok g' o q) with (ctok g o q).
        replace (alpha_w g' (corig g o q)) with (alpha_w g (corig g o q)) by (symmetry; exact (Old _ (proj1 (B0 _ _ _ _ Ob Hq)))). exact (Gd _ _ _ G0).
      + intros xs j y Hx Ny. exact (Gd _ _ _ (C _ _ _ Hx Ny)).
      + intros u oid Hu. cbn [seta ga g']. rewrite alook_aset_ in Hu. rewrite alook_aset_. destruct (Nat.eqb_spec v u) as [<-|Nu].
        * injection Hu as <-. rewrite Nat.eqb_refl. reflexivity.
        * pose proof (D _ _ Hu) as Gu. destruct (Nat.eqb_spec (S (nid s)) oid) as [<-|]; [|exact Gu]. pose proof (Ga1 _ _ Gu). lia.
      + intros d Hd. apply in_app_iff in Hd as [Hd|[<-|[]]].
        * destruct (F _ Hd) as (Fs & Fo'). split; [exact Fs|]. intros oid Qo. pose proof (Fo' _ Qo) as Gu. cbn [seta ga g']. rewrite alook_aset_.
          destruct (Nat.eqb_spec (S (nid s)) oid) as [<-|]; [|exact Gu]. pose proof (Ga1 _ _ Gu). lia.
        * unfold hidden_of. cbn [dsv dso dn]. split; [exact Fv|]. intros oid Qo. congruence.
      + intros o a Ha. cbn [seta ga g'] in Ha. rewrite alook_aset_ in Ha. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|].
        * injection Ha as <-. split; [apply depth0|]. split; [rewrite N1; lia|]. right. left.
          assert (Lit : litid s1 = litid s) by (unfold mkobj in M; injection M as <-; reflexivity). split; [lia|]. split; [discriminate|].
          intros ob Ho. unfold mkobj in M. injection M as <-. cbn [objt] in Ho. rewrite alook_aset_, Nat.eqb_refl in Ho. injection Ho as <-. reflexivity.
        * exact (J _ _ Ha).
      + intros k0 Lk. cbn [seta ga g']. rewrite alook_aset_. pose proof (M0 _ Lk) as Gu. destruct (Nat.eqb_spec (S (nid s)) (stid k0)) as [Q|]; [|exact Gu].
        destruct (J _ _ Gu) as (_ & Lb & _). assert (litid s1 = litid s) by (unfold mkobj in M; injection M as <-; reflexivity). unfold stid in *. lia.
      + cbn [seta ga g']. rewrite alook_aset_. destruct (Nat.eqb_spec (S (nid s)) (gid s1)) as [Q|]; [|exact P0].
        assert (gid s1 = gid s) by (unfold mkobj in M; injection M as <-; reflexivity). lia.
    - (* SSetk *)
      unfold mbind in H. destruct (res e pl s) as [[r|] s2] eqn:R; [|discriminate H]. unfold tick, add_write, mmod, mret in H. cbn beta iota zeta in H.
      injection H as <- <-. unfold res, mbind in R. cbn [gstep]. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate R].
      destruct (place_ty_elems I _ _ El) as (K1 & _). destruct r as [[[o p] lam] f].
      destruct (way g e q s1) as [[g1 w] via] eqn:Wy. destruct (@way_ok _ E fr Rn q e s1 g o p lam f s2 g1 w via R Wy (te_static Ty) (inv_same K1 Iv) O (TyH_hsame (s:=s) K1 Hp)) as (K2 & I1 & _).
      cbn [fst]. refine (inv_same _ I1). destruct K2 as (a & b & c & d & d5). repeat split; assumption.
    - (* SRead *)
      unfold mbind in H. destruct (res e pl s) as [[r|] s2] eqn:R; [|discriminate H]. unfold mret in H. injection H as <- <-.
      unfold res, mbind in R. cbn [gstep]. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate R].
      destruct (place_ty_elems I _ _ El) as (K1 & _). destruct r as [[[o p] lam] f].
      destruct (way g e q s1) as [[g1 w] via] eqn:Wy. destruct (@way_ok _ E fr Rn q e s1 g o p lam f s2 g1 w via R Wy (te_static Ty) (inv_same K1 Iv) O (TyH_hsame (s:=s) K1 Hp)) as (K2 & I1 & _).
      cbn [fst]. exact (inv_same K2 I1).
    - (* SRef *)
      unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s2] eqn:R; [|discriminate H]. destruct r as [[[o p] lam] f]. cbn [fst snd] in H.
      unfold mbind at 1, getobj in H. destruct (alook (objt s2) o) as [ob|]; [|discriminate H]. destruct (negb (alive ob)); [discriminate H|].
      unfold mbind at 1 in H. match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[lam'|] s3] eqn:Lm; [|discriminate H] end.
      assert (K3 : same s2 s3).
      { destruct k; unfold newlease in Lm; unfold mbind, tick, mret in Lm; cbv beta iota in Lm; injection Lm as _ <-; repeat split. }
      unfold res, mbind in R. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate R].
      destruct (place_ty_elems I _ _ El) as (K1 & _).
      assert (Sh : rcont_of fr q = rcont_of fr pl /\ rthru_of fr q = rthru_of fr pl).
      { clear - El. revert s q s1 El. induction pl as [n p0|v0 p0|c IH p0]; intros s q s1 El; cbn [elems_pl] in El; unfold mbind in El.
        - destruct (elems p0 s) as [[p'|] s2]; [|discriminate]. unfold mret in El. injection El as <- _. split; reflexivity.
        - destruct (elems p0 s) as [[p'|] s2]; [|discriminate]. unfold mret in El. injection El as <- _. split; reflexivity.
        - destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|discriminate]. destruct (elems p0 s2) as [[p'|] s3]; [|discriminate].
          unfold mret in El. injection El as <- _. destruct (IH _ _ _ Ec) as (A & B). cbn [rcont_of rthru_of]. rewrite A, B. split; reflexivity. }
      destruct Sh as (Rc & Rt).
      destruct (way g e q s1) as [[g1 w] via] eqn:Wy. destruct (@way_ok _ E fr Rn q e s1 g o p lam f s2 g1 w via R Wy (te_static Ty) (inv_same K1 Iv) O (TyH_hsame (s:=s) K1 Hp)) as (K2 & I1 & X & Gv & Ow & Pls & Re & Mks).
      rewrite Rc in Pls. rewrite Rt in Re. assert (I3 : Inv e s3 g1) by exact (inv_same K3 (inv_same K2 I1)).
      assert (Ow3 : old_w g1 s3 w). { apply (same_old g1 w K3). exact (same_old g1 w K2 Ow). }
      cbn [gstep]. rewrite El.
      destruct k.
      4: { rewrite Wy. cbn [fst]. eapply drop; [exact H|exact I3|].
           unfold conv. destruct (vtk e v) as [k'|]; [destruct k'; reflexivity|reflexivity]. }
      all: rewrite Wy;
        match goal with |- context [new_tok ?a ?b ?c0 ?d ?ee ?ff] => destruct (new_tok a b c0 d ee ff) as [g2 i] eqn:N end;
        assert (Ow' : old_w g2 s3 w) by (clear - Ow3 N; unfold new_tok in N; injection N as <- <-; destruct w; cbn in *; [exact Ow3|lia]);
        destruct (@newtok_inv _ E fr Rn e s3 g1 _ _ _ _ _ _ _ g2 None I3 N eq_refl ltac:(intros a0 Q; discriminate Q) Ow') as (I4 & X2 & Gn & Gv2 & _ & _ & _ & At & _);
        match goal with |- context [pass ?aa (Some ?ii) ?bb ?cc ?dd ?ee] => destruct (pass aa (Some ii) bb cc dd ee) as [g3 tk] eqn:Ps end;
        match type of H with define _ ?vv ?x0 _ = _ => match type of N with _ = (_, ?ii) =>
          assert (Gi : good g2 (V (HVar fr vv) 0) (Some ii) x0) end end;
        [|match type of Ps with pass _ _ _ _ ?sig _ = _ => match type of H with define ?e0 ?vv ?x0 _ = _ => match type of Gi with OriginInv.good _ _ _ (Some ?ii) _ =>
            destruct (@decay_here _ _ _ sig ii x0 (conv (vtk e0 vv) x0) _ _ _ _ _ I4 Gi ltac:(intros l0 M0; exact (managed_conv _ _ M0)) Ps) as (I5 & Gd) end end end;
          (eapply assign; [exact H|exact I5|exact Gd])];
        intros l Ml; exists i; (split; [reflexivity|]); (split; [lia|]);
        apply incl_app_inv2 in Ed as [Et Ec];
        assert (Aw : alpha_w g2 w = alpha_w g1 w) by (exact (alpha_ext s3 w X2 Ow3));
        (split; [|unfold al, torig_of; rewrite At; cbn [torig]; rewrite Aw; destruct (marked (alpha_w g1 w)) eqn:Mk;
                  [assert (Lo_ : fst l = o) by (cbn in Ml; try (injection Ml as <-; reflexivity); discriminate Ml);
                   rewrite Lo_; replace (alpha_w g2 (ON o)) with (alpha_w g1 (ON o)) by (cbn [alpha_w]; destruct X2 as (_ & -> & _); reflexivity); exact (Mks eq_refl)
                  |assert (Pf : plain_op pl = false);
                   [destruct (plain_op pl) eqn:Po; [|reflexivity];
                    assert (Pq : plain_op q = true) by (clear - El Po; destruct pl as [n0 p0|v0 p0|c0 p0]; try discriminate Po; cbn [elems_pl] in El; unfold mbind in El; destruct (elems p0 s) as [[p'|] s2]; try discriminate El; injection El as <- _; exact Po);
                    rewrite (@way_plain _ E fr Rn q e s1 g _ _ g1 w via R Wy (te_static Ty) (inv_same K1 Iv) Pq) in Mk; discriminate Mk
                   |unfold behind in Ec; rewrite Pf in Ec;
                    apply (ref_J2 (E:=E) (a:=alpha_w g1 w) (c:=rcont_of fr pl) (x:=V (HVar fr v) 0) (alpha_depth _ I1) (rcont_ok fr pl) (proj1 (Pls eq_refl)) (depth0 _) eq_refl Ec)]]]);
        intros r0 Hr; unfold anc_of in Hr; rewrite At in Hr; cbn [tanc] in Hr; destruct Hr as [<-|Hr];
        [eexists; split; [exact At|apply dep_refl]
        |apply in_flat_map in Hr as (j & Ij & Hr); destruct (Re j Ij) as (Lj & Rj); destruct (Rj r0 Hr) as (R0 & t0 & L0 & It & D0);
         assert (F1 : fresh_ok e s3 g1) by (exact (ifr I3)); destruct X2 as (_ & _ & X3); destruct (X3 r0 (anc_old _ _ F1 Hr)) as (T' & _);
         exists R0; split; [congruence|]; eapply dep_trans; [exact D0|]; apply mk_edge_dep; intros z Iz; apply Et; unfold s3_through; apply in_flat_map;
         exists t0; split; assumption].
    - (* SCopy *)
      unfold mbind at 1 in H. destruct (rdt e w (vtk e v) s) as [[[x1 e1]|] s1] eqn:Rd; [|discriminate H]. cbn [fst snd] in H.
      unfold rdt in Rd. destruct (alook (ev e) w) as [x|] eqn:Hw; [|discriminate Rd]. destruct x as [|k l lam f]; [discriminate Rd|].
      set (x := VRef k l lam f) in *. unfold mbind, tick, add_use, mmod, mret in Rd. cbn beta iota zeta in Rd. injection Rd as <- <- <-.
      match type of H with define ?ee v ?y ?st = _ => set (s1 := st) in *; set (e1 := ee) in * end.
      assert (Sm : same s s1) by (repeat split).
      assert (I1 : Inv e1 s1 g) by exact (inv_same Sm (inv_dead_if w _ Iv)).
      assert (V1 : forall u, vtk e1 u = vtk e u) by (intro u; unfold e1; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity).
      cbn [gstep]. destruct (pass g (alook (gv g) w) (vk e w) (vtk e v) (V (HVar fr v) 0) (clk s)) as [g1 t] eqn:Ps.
      set (y := conv (vtk e1 v) (conv (vtk e v) x)).
      assert (Ref : forall l0, managedv y = Some l0 -> managedv x = Some l0).
      { intros l0 M. exact (managed_conv _ _ (managed_conv _ _ M)). }
      assert (Fl : managedv y <> None -> flow (V (HVar fr w) 0) (V (HVar fr v) 0) (V (HVar fr v) 0)).
      { intro M. apply flow_copy; try apply depth0. destruct (asg_some _ _ Wx) as (a & b & Va & Vv & Ab).
        destruct (managedv y) as [l0|] eqn:My; [|contradiction].
        assert (K : kinded O (Some b) y).
        { unfold y. rewrite V1. unfold vtk. rewrite (te_vars Ty), Vv. apply conv_same. apply (conv_kinded (a:=a)); [|exact Ab].
          rewrite <- Va. exact (te_ev Ty _ _ (alook_In _ _ Hw)). }
        rewrite Vv, (carries_val _ _ _ K My) in Ed. exact Ed. }
      destruct (@arrive e1 s1 g (V (HVar fr w) 0) (alook (gv g) w) x y (vk e w) (vtk e v) (V (HVar fr v) 0) (clk s) (V (HVar fr v) 0) g1 t I1) as (I2 & _ & _ & _ & _ & Gd).
      + exact (iv Iv w Hw).
      + exact Ref.
      + exact Ps.
      + exact Fl.
      + eapply assign; [exact H|exact I2|exact Gd].
    - (* SLoad *)
      destruct (wf_place I pl) as [t0|] eqn:Wp; [|discriminate Wx]. apply wf_place_ty in Wp.
      apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [As _]. destruct (asg_some _ _ As) as (a & b & Ra & Vv & Ab). injection Ra as <-.
      unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s2] eqn:R; [|discriminate H]. destruct r as [[[o p] lam] f]. cbn [fst snd] in H.
      destruct (res_full Ty Hp R Wp) as (_ & At0). cbn [fst] in At0.
      unfold mbind at 1, getobj in H. destruct (alook (objt s2) o) as [ob|] eqn:Ob; [|discriminate H]. destruct (negb (alive ob)); [discriminate H|].
      destruct (plook (cells ob) p) as [c0|] eqn:Pc; [|discriminate H]. destruct c0 as [|k l lam0 f0]; [discriminate H|]. set (c0 := VRef k l lam0 f0) in *.
      unfold mbind at 1, tick in H. cbn beta iota zeta in H.
      unfold res, mbind in R. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate R].
      destruct (place_ty_elems I _ _ El) as (K1 & Pq).
      assert (Sh : rcont_of fr q = rcont_of fr pl /\ rthru_of fr q = rthru_of fr pl).
      { clear - El. revert s q s1 El. induction pl as [n p0|v0 p0|c IH p0]; intros s q s1 El; cbn [elems_pl] in El; unfold mbind in El.
        - destruct (elems p0 s) as [[p'|] s2]; [|discriminate]. unfold mret in El. injection El as <- _. split; reflexivity.
        - destruct (elems p0 s) as [[p'|] s2]; [|discriminate]. unfold mret in El. injection El as <- _. split; reflexivity.
        - destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|discriminate]. destruct (elems p0 s2) as [[p'|] s3]; [|discriminate].
          unfold mret in El. injection El as <- _. destruct (IH _ _ _ Ec) as (A & B). cbn [rcont_of rthru_of]. rewrite A, B. split; reflexivity. }
      destruct Sh as (Rc & Rt).
      destruct (way g e q s1) as [[g1 w] via] eqn:Wy. destruct (@way_ok _ E fr Rn q e s1 g o p lam f s2 g1 w via R Wy (te_static Ty) (inv_same K1 Iv) O (TyH_hsame (s:=s) K1 Hp)) as (K2 & I1 & X & Gv & Ow & Pls & Re & Mks).
      rewrite Rc in Pls. rewrite Rt in Re.
      assert (I2 : Inv e s2 g1) by exact (inv_same K2 I1).
      assert (Ow2 : old_w g1 s2 w) by exact (same_old g1 w K2 Ow).
      cbn [gstep]. rewrite El, Wy. unfold locate. rewrite R. cbn [fst]. assert (Ob1 : alook (objt s1) o = Some ob) by (destruct K2 as (Q & _); rewrite <- Q; exact Ob).
      rewrite Ob1, Pc. cbn [vkind c0].
      destruct (match k with KR => true | _ => false end) eqn:Kr.
      { assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity). unfold mbind at 1 in H.
        replace (conv (vtk e v) c0) with c0 in H by (unfold c0; destruct (vtk e v) as [[]|]; reflexivity). unfold c0, mret in H.
        eapply drop; [exact H| |unfold conv; destruct (vtk e v) as [[]|]; reflexivity]. refine (inv_same _ I2). repeat split. }
      match goal with |- context [match k with KX => ?a | KM => _ | KS => _ | KR => ?b | KN => _ end] =>
        replace (match k with KX => a | KM => a | KS => a | KR => b | KN => a end) with a by (destruct k; try reflexivity; discriminate Kr) end.
      destruct (load_cell g1 w (passed (snd via) o p) o p (clk s)) as [g2 t] eqn:Ld.
      destruct (@load_ok _ E fr Rn e s2 g1 w _ o p ob c0 (clk s) g2 t I2 Ob Pc Ow2 Ld) as (I3 & X2 & Gv2 & Lj).
      assert (Ow3 : old_w g2 s2 w) by (destruct w; cbn in *; [exact Ow2|destruct X2 as (Xn & _); exact (Nat.le_trans _ _ _ Ow2 Xn)]).
      (* the value that arrives, and the state after it *)
      unfold mbind at 1 in H.
      match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[cell'|] s4] eqn:Mc; [|discriminate H] end.
      assert (Kc0 : kinded O (Some t0) c0).
      { pose proof (TyH_hsame (hsame_trans K1 (res_old_hsame _ _ _ R)) Hp) as Hp2. destruct (th_cell Hp2 Ob (plook_In _ _ Pc)) as (T & P1 & P2).
        destruct At0 as (T' & t' & A1 & A2 & A3). cbn [fst snd] in A1, A2. assert (T' = T) by congruence. subst T'. rewrite A2 in P2. destruct A3 as [->|[_ Nr]]; [exact P2|].
        destruct P2 as (s0 & Q & _). injection Q as ->. discriminate Nr. }
      assert (Vk : vtk e v = tkind (Some b)) by (unfold vtk; rewrite (te_vars Ty), Vv; reflexivity).
      assert (Kc : kinded O (Some b) (conv (vtk e v) c0)) by (rewrite Vk; exact (conv_kinded Kc0 Ab)).
      assert (Sub : csubO s2 s4 /\ (forall l0, managedv (conv (vtk e v) cell') = Some l0 -> managedv c0 = Some l0 /\ kinded O (Some b) (conv (vtk e v) cell'))).
      { destruct (conv (vtk e v) c0) as [|k' cl lam' cf] eqn:Cv.
        - unfold mret in Mc. injection Mc as <- <-. split; [apply csubO_same; repeat split|]. intros l0 M. apply managed_conv in M. discriminate M.
        - assert (Mg : forall lm l0, managedv (conv (vtk e v) (VRef k' cl lm cf)) = Some l0 -> managedv c0 = Some l0 /\ kinded O (Some b) (conv (vtk e v) (VRef k' cl lm cf))).
          { intros lm l0 M. split.
            - apply managed_conv in M. assert (M' : managedv (conv (vtk e v) c0) = Some l0) by (rewrite Cv; exact M). exact (managed_conv _ _ M').
            - rewrite Vk. apply conv_same. exact Kc. }
          match type of Mc with context [if ?c then _ else _] => destruct c end.
          + unfold mbind at 1 in Mc. unfold del_cell in Mc at 1.
            match type of Mc with context [modobj ?i ?gg ?st] => destruct (modobj i gg st) as [[[]|] s5] eqn:Md; [|discriminate Mc] end.
            unfold mbind, add_write, mmod, mret in Mc. injection Mc as <- <-. split; [|apply Mg].
            match type of Md with modobj _ _ ?st = _ => apply (csubO_trans (b:=st)); [apply csubO_same; repeat split|] end.
            apply (csubO_trans (b:=s5)); [|apply csubO_same; repeat split].
            eapply csubO_modobj; [exact Md|intro; reflexivity|]. intros o0 Nd. cbn [cells]. split; [apply nodup_pdel, Nd|intros q0 y; apply pdel_look, Nd].
          + unfold mret in Mc. injection Mc as <- <-. split; [apply csubO_same; repeat split|apply Mg]. }
      destruct Sub as (Sub & Ref). pose proof (inv_sub Sub I3) as I4.
      assert (Dc : depth_ok (rcont_of fr pl)) by apply rcont_ok.
      destruct (managedv (conv (vtk e v) cell')) as [l0|] eqn:My.
      2: { destruct (is_dec (Some k) (vtk e v)).
           - match goal with |- context [new_tok ?a0 ?b0 ?c1 ?d0 ?ee ?ff] => destruct (new_tok a0 b0 c1 d0 ee ff) as [g3 i] eqn:N end.
             assert (Ow' : old_w g3 s4 (torig_of g2 t)).
             { pose proof (torig_old t I4) as Ot. clear - Ot N. unfold new_tok in N. injection N as <- <-. destruct (torig_of g2 t); cbn in *; [exact Ot|lia]. }
             destruct (@newtok_inv _ E fr Rn e s4 g2 _ _ _ _ _ _ _ g3 None I4 N eq_refl ltac:(intros a0 Q; discriminate Q) Ow') as (I5 & _).
             eapply assign; [exact H|exact I5|apply good_unm, My].
           - eapply assign; [exact H|exact I4|apply good_unm, My]. }
      destruct (Ref _ eq_refl) as (M0 & Ky).
      assert (Um : marked (alpha_w g1 w) = false).
      { destruct (marked (alpha_w g1 w)) eqn:Mk; [|reflexivity].
        pose proof (TyH_hsame (hsame_trans K1 (res_old_hsame _ _ _ R)) Hp) as Hp3.
        rewrite (@plain_cell _ E fr Rn O e s2 g1 o ob p c0 I2 Hp3 (Mks eq_refl) Ob Pc) in M0. discriminate M0. }
      pose proof (proj1 (Pls Um)) as Pl.
      destruct (Lj _ M0) as (j & -> & Ljn & Cj & Jj).
      assert (Cr : carries (Some b) = true) by exact (carries_val _ _ _ Ky My).
      rewrite Vv, Cr, Wp in Ed. apply incl_app_inv2 in Ed as [Ec Et].
      assert (Dh : depth_ok (alpha_w g2 w)) by exact (alpha_depth w I3).
      assert (Plh : Place E (alpha_w g2 w) (rcont_of fr pl)).
      { assert (Aw : alpha_w g2 w = alpha_w g1 w) by exact (alpha_ext s2 w X2 Ow2). rewrite Aw. exact Pl. }
      assert (Fl : flow (alpha_w g2 w) (V (HVar fr v) 0) (V (HVar fr v) 0)).
      { intros sigs J. destruct (load_keeps (E:=E) (sigs:=sigs) Dh Dc (depth0 (HVar fr v)) Plh Ec J) as (A & B). split; [exact A|]. split; [exact B|].
        intros z [<-|Iz]; [apply dep_refl|exact (A _ Iz)]. }
      assert (Cv0 : forall r, In r (anc_of g2 j) -> exists R0, alook (gt g2) r = Some R0 /\ depends E (tsig R0) (V (HVar fr v) 0)).
      { intros r Hr. destruct (Cj r Hr) as (R0 & L0 & D0). exists R0. split; [exact L0|].
        apply (proj1 (Fl [tsig R0] ltac:(intros z [<-|[]]; exact D0))). left. reflexivity. }
      assert (J2v : if marked (alpha_w g2 (torig_of g2 (Some j))) then marked (alpha_w g2 (ON (fst l0))) = true else J2 E (al g2 j) (V (HVar fr v) 0)).
      { destruct (marked (alpha_w g2 (torig_of g2 (Some j)))); [exact Jj|]. exact (proj1 (proj2 (Fl [] ltac:(intros z []))) _ Jj). }
      destruct (is_dec (Some k) (vtk e v)) eqn:Dec.
      + (* a decay *)
        assert (Kk : (kx k = true /\ (vtk e v = Some KM \/ vtk e v = Some KS \/ vtk e v = Some KN)) \/ k = KM).
        { destruct k; try discriminate Dec; [left|right; reflexivity|left]; (split; [reflexivity|]); destruct (vtk e v) as [[]|]; try discriminate Dec; auto. }
        destruct Kk as [(Kx & Kv)| ->].
        2: { (* a [&mut]: the way makes no parent of the new reference *)
          cbn [app].
          match goal with |- context [new_tok ?a0 ?b0 ?c1 ?d0 ?ee ?ff] => destruct (new_tok a0 b0 c1 d0 ee ff) as [g3 i] eqn:N end.
          assert (Ow' : old_w g3 s4 (torig_of g2 (Some j))).
          { pose proof (torig_old (Some j) I4) as Ot. clear - Ot N. unfold new_tok in N. injection N as <- <-. destruct (torig_of g2 (Some j)); cbn in *; [exact Ot|lia]. }
          destruct (@newtok_inv _ E fr Rn e s4 g2 _ _ _ _ _ _ _ g3 None I4 N eq_refl ltac:(intros a0 Q; discriminate Q) Ow') as (I5 & X3 & Gn & _ & _ & _ & _ & At & _).
          eapply assign; [exact H|exact I5|]. intros l1 M1. assert (L1 : l1 = l0).
          { first [ rewrite My in M1; injection M1 as <-; reflexivity
                  | apply managed_conv in M1; pose proof (eq_trans (eq_sym M1) M0) as Q1; injection Q1 as <-; reflexivity
                  | idtac ]. }
          subst l1. exists i. split; [reflexivity|]. split; [lia|].
          assert (F2 : fresh_ok e s4 g2) by exact (ifr I4).
          assert (Old : forall r, r <= gn g2 -> alook (gt g3) r = alook (gt g2) r). { intros r Lr. destruct X3 as (_ & _ & X3). exact (proj1 (X3 r Lr)). }
          split.
          * intros r0 Hr. unfold anc_of in Hr. rewrite At in Hr. cbn [tanc gtok flat_map] in Hr. rewrite app_nil_r in Hr. destruct Hr as [<-|Hr].
            { eexists. split; [exact At|apply dep_refl]. }
            destruct (Cv0 r0 Hr) as (R0 & L0 & D0). exists R0. split; [rewrite Old; [exact L0|exact (anc_old _ _ F2 Hr)]|exact D0].
          * assert (T3 : torig_of g3 (Some i) = torig_of g2 (Some j)) by (unfold torig_of at 1; rewrite At; reflexivity).
            rewrite T3, (alpha_ext s4 _ X3 (torig_old (Some j) I4)).
            replace (alpha_w g3 (ON (fst l0))) with (alpha_w g2 (ON (fst l0))) by (cbn [alpha_w]; destruct X3 as (_ & Xa3 & _); rewrite Xa3; reflexivity).
            unfold al. rewrite T3, (alpha_ext s4 _ X3 (torig_old (Some j) I4)). exact J2v. } destruct Kc0 as (s0 & Q0 & _). injection Q0 as ->.
        assert (Et' : incl (s3_through (rthru_of fr pl) (V (HVar fr v) 0)) E).
        { rewrite Vk in Kv. destruct b as [|n|kb sb]; cbn [tkind] in Kv; try (destruct Kv as [Kv|[Kv|Kv]]; discriminate).
          rewrite Vk in Dec. cbn [tkind] in Dec. destruct k; try discriminate Kx; destruct kb; try discriminate Dec; exact Et. }
        match goal with |- context [new_tok ?a0 ?b0 ?c1 ?d0 ?ee ?ff] => destruct (new_tok a0 b0 c1 d0 ee ff) as [g3 i] eqn:N end.
        assert (Ow' : old_w g3 s4 (torig_of g2 (Some j))).
        { pose proof (torig_old (Some j) I4) as Ot. clear - Ot N. unfold new_tok in N. injection N as <- <-. destruct (torig_of g2 (Some j)); cbn in *; [exact Ot|lia]. }
        destruct (@newtok_inv _ E fr Rn e s4 g2 _ _ _ _ _ _ _ g3 None I4 N eq_refl ltac:(intros a0 Q; discriminate Q) Ow') as (I5 & X3 & Gn & _ & _ & _ & _ & At & _).
        eapply assign; [exact H|exact I5|]. intros l1 M1. assert (L1 : l1 = l0).
          { first [ rewrite My in M1; injection M1 as <-; reflexivity
                  | apply managed_conv in M1; pose proof (eq_trans (eq_sym M1) M0) as Q1; injection Q1 as <-; reflexivity
                  | idtac ]. }
          subst l1. exists i. split; [reflexivity|]. split; [lia|].
        assert (F2 : fresh_ok e s4 g2) by exact (ifr I4).
        assert (Old : forall r, r <= gn g2 -> alook (gt g3) r = alook (gt g2) r). { intros r Lr. destruct X3 as (_ & _ & X3). exact (proj1 (X3 r Lr)). }
        split.
        * intros r0 Hr. unfold anc_of in Hr. rewrite At in Hr. cbn [tanc gtok] in Hr. destruct Hr as [<-|Hr].
          { eexists. split; [exact At|apply dep_refl]. }
          rewrite flat_map_app in Hr. cbn [flat_map] in Hr. rewrite app_nil_r in Hr. apply in_app_iff in Hr as [Hr|Hr].
          -- apply in_flat_map in Hr as (z & Iz & Hr). assert (F1 : fresh_ok e s2 g1) by exact (ifr I2).
             replace (match k with KX | KN => fst via | _ => [] end) with (fst via) in Iz by (destruct k; reflexivity || discriminate Kx).
             destruct (reached_ext F1 X2 Re z Iz) as (Lz & Rz). destruct (Rz r0 Hr) as (R0 & t1 & L0 & It & D0).
             exists R0. split; [rewrite Old; [exact L0|exact (anc_old _ _ F2 Hr)]|]. eapply dep_trans; [exact D0|]. apply mk_edge_dep. intros y Iy.
             apply Et'. unfold s3_through. apply in_flat_map. exists t1. split; assumption.
          -- destruct (Cv0 r0 Hr) as (R0 & L0 & D0). exists R0. split; [rewrite Old; [exact L0|exact (anc_old _ _ F2 Hr)]|exact D0].
        * assert (T3 : torig_of g3 (Some i) = torig_of g2 (Some j)) by (unfold torig_of at 1; rewrite At; reflexivity).
            rewrite T3, (alpha_ext s4 _ X3 (torig_old (Some j) I4)).
            replace (alpha_w g3 (ON (fst l0))) with (alpha_w g2 (ON (fst l0))) by (cbn [alpha_w]; destruct X3 as (_ & Xa3 & _); rewrite Xa3; reflexivity).
            unfold al. rewrite T3, (alpha_ext s4 _ X3 (torig_old (Some j) I4)). exact J2v.
      + eapply assign; [exact H|exact I4|]. intros l1 M1. assert (L1 : l1 = l0).
          { first [ rewrite My in M1; injection M1 as <-; reflexivity
                  | apply managed_conv in M1; pose proof (eq_trans (eq_sym M1) M0) as Q1; injection Q1 as <-; reflexivity
                  | idtac ]. }
          subst l1. exists j. split; [reflexivity|]. split; [exact Ljn|]. split; [exact Cv0|exact J2v].
    - (* SStore *)
      apply andb_prop in Wx as [As _]. destruct (asg_some _ _ As) as (a & b & Va & Wb & Ab).
      destruct (wf_place I pl) as [t0|] eqn:Wp; [|discriminate Wb]. injection Wb as <-. apply wf_place_ty in Wp.
      unfold mbind at 1 in H. destruct (rdt e w (ptk e pl) s) as [[[x1 e1]|] s0] eqn:Rd; [|discriminate H]. cbn [fst snd] in H.
      destruct (rdt_typed Ty Rd) as (x & Hw & Nd & Kx & Fx & E1 & K0). cbn [fst snd] in Fx, E1. rewrite Va in Kx.
      assert (Pk : ptk e pl = tkind (Some t0)) by (unfold ptk; rewrite (ety_place Ty), Wp; reflexivity).
      assert (Ky : kinded O (Some t0) x1) by (rewrite Fx, Pk; exact (conv_kinded Kx Ab)).
      assert (I0 : Inv e1 s0 g).
      { apply (inv_same K0). unfold rdt in Rd. rewrite Hw in Rd. destruct x as [|k l lam f]; [contradiction|].
        unfold mbind, tick, add_use, mmod, mret in Rd. cbn beta iota zeta in Rd. injection Rd as _ <- _. apply inv_dead_if, Iv. }
      cbn [gstep]. rewrite Rd. cbn [fst snd].
      unfold mbind at 1 in H. destruct (res e1 pl s0) as [[r|] s2] eqn:R; [|discriminate H]. destruct r as [[[o p] lam] f]. cbn [fst snd] in H.
      pose proof R as R0_. unfold res, mbind in R. destruct (elems_pl pl s0) as [[q|] s1] eqn:El; [|discriminate R].
      destruct (place_ty_elems I _ _ El) as (K1 & _).
      assert (Rc : rcont_of fr q = rcont_of fr pl).
      { clear - El. revert s0 q s1 El. induction pl as [n p0|v0 p0|c IH p0]; intros s q s1 El; cbn [elems_pl] in El; unfold mbind in El.
        - destruct (elems p0 s) as [[p'|] s2]; [|discriminate]. unfold mret in El. injection El as <- _. reflexivity.
        - destruct (elems p0 s) as [[p'|] s2]; [|discriminate]. unfold mret in El. injection El as <- _. reflexivity.
        - destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|discriminate]. destruct (elems p0 s2) as [[p'|] s3]; [|discriminate].
          unfold mret in El. injection El as <- _. cbn [rcont_of]. rewrite (IH _ _ _ Ec). reflexivity. }
      destruct (way g e1 q s1) as [[g1 wo] via] eqn:Wy.
      destruct (@way_ok _ E fr Rn q e1 s1 g o p lam f s2 g1 wo via R Wy (te_static E1) (inv_same K1 I0) O (TyH_hsame (s:=s0) K1 (TyH_hsame (s:=s) K0 Hp))) as (K2 & I1 & X & Gv & Ow & Pls & _ & Mks).
      rewrite Rc in Pls.
      destruct (pass g1 (alook (gv g1) w) (vk e w) (ptk e pl) (put_node (rcont_of fr pl)) (clk s)) as [g2 t] eqn:Ps.
      unfold locate. rewrite R. cbn [fst].
      assert (I2 : Inv e1 s2 g1) by exact (inv_same K2 I1).
      assert (Ow2 : old_w g1 s2 wo) by exact (same_old g1 wo K2 Ow).
      assert (Gw : good g1 (V (HVar fr w) 0) (alook (gv g1) w) x).
      { rewrite Gv. assert (F0 : fresh_ok e s g) by exact (ifr Iv). exact (good_ext F0 X (iv Iv w Hw)). }
      set (h := alpha_w g1 wo).
      assert (Ref : forall l, managedv x1 = Some l -> managedv x = Some l) by (intros l M; rewrite Fx in M; exact (managed_conv _ _ M)).
      assert (Fl : managedv x1 <> None -> flow (V (HVar fr w) 0) h (put_node (rcont_of fr pl))).
      { intro M. destruct (managedv x1) as [l|] eqn:My; [|contradiction]. rewrite Wp, (carries_val _ _ _ Ky My) in Ed.
        assert (Um : marked (alpha_w g1 wo) = false).
        { destruct (marked (alpha_w g1 wo)) eqn:Mk; [|reflexivity]. exfalso.
          pose proof (TyH_hsame (s:=s0) K1 (TyH_hsame (s:=s) K0 Hp)) as Hp3.
          destruct (res_full E1 (TyH_hsame (s:=s) K0 Hp) R0_ Wp) as (_ & At3). cbn [fst] in At3. destruct At3 as (T3 & t3 & A1 & A2 & A3). cbn [fst snd] in A1, A2.
          destruct x1 as [|k1 l1 lam1 f1]; [discriminate My|]. destruct Ky as (s9 & Q9 & _). injection Q9 as ->.
          destruct A3 as [->|[Q _]]; [|discriminate Q].
          eapply plain_noref; [exact (inv_same K2 I1)|exact (TyH_hsame (s:=s1) K2 (TyH_hsame (s:=s0) K1 (TyH_hsame (s:=s) K0 Hp)))|exact (Mks eq_refl)|exact A1|exact A2]. }
        destruct (Pls Um) as (Pl & Z0).
        intros sigs J. apply (put_keeps (E:=E) (x:=V (HVar fr w) 0) (a:=h) (c:=rcont_of fr pl) (depth0 _) eq_refl (alpha_depth wo I1) (rcont_ok fr pl) Z0 Pl Ed J). }
      destruct (@arrive e1 s2 g1 (V (HVar fr w) 0) (alook (gv g1) w) x x1 (vk e w) (ptk e pl) (put_node (rcont_of fr pl)) (clk s) h g2 t I2 Gw Ref Ps Fl)
        as (I3 & X2 & _ & _ & _ & Gd).
      (* the cell is written *)
      unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_write, mmod in H. cbn beta iota zeta in H. unfold mbind in H.
      match type of H with context [store_cell ?i ?kk ?y ?gg ?st] => destruct (store_cell i kk y gg st) as [[[]|] s5] eqn:Sc; [|discriminate H];
        set (s3 := st) in * end.
      unfold mret in H. injection H as <- <-.
      assert (S3 : same s2 s3) by (repeat split). unfold store_cell, modobj in Sc. destruct (alook (objt s3) o) as [ob|] eqn:Ob; [|discriminate Sc].
      injection Sc as <-.
      assert (Aw : alpha_w g2 wo = h) by exact (alpha_ext s2 wo X2 Ow2).
      assert (Ow3 : old_w g2 s2 wo) by (destruct wo; cbn in *; [exact Ow2|destruct X2 as (Xn & _); exact (Nat.le_trans _ _ _ Ow2 Xn)]).
      pose proof (inv_same S3 I3) as I4.
      eapply (@inv_setcell _ E fr Rn e1 s3 g2 _ o p wo t); [reflexivity|reflexivity|reflexivity| |exact (same_old g2 wo S3 Ow3)|exact I4].
      intros o' ob' Ho'. cbn [objt] in Ho'. rewrite alook_aset_ in Ho'. destruct (Nat.eqb_spec o o') as [<-|No].
      + injection Ho' as <-. exists ob. split; [exact Ob|]. split; [reflexivity|]. cbn [cells]. split; [apply nodup_pset|]. intros q' y Hy.
        destruct (peq p q') eqn:Pq.
        * left. split; [reflexivity|]. split; [reflexivity|]. apply peq_eq in Pq. subst q'. rewrite plook_pset_same in Hy. injection Hy as <-.
          rewrite Aw. exact Gd.
        * right. rewrite plook_pset_other in Hy by exact Pq. auto.
      + exists ob'. split; [exact Ho'|]. split; [reflexivity|]. split; [auto|]. intros q' y Hy. right. auto.
    - (* SGst *)
      destruct (asg_some _ _ Wx) as (a & b & Va & Gb & Ab). injection Gb as <-.
      unfold mbind at 1 in H. destruct (rdt e w (tkind (Some global_ty)) s) as [[[x1 e1]|] s0] eqn:Rd; [|discriminate H]. cbn [fst snd] in H.
      destruct (rdt_typed Ty Rd) as (x & Hw & Nd & Kx & Fx & E1 & K0). cbn [fst snd] in Fx.
      assert (I0 : Inv e1 s0 g).
      { apply (inv_same K0). unfold rdt in Rd. rewrite Hw in Rd. destruct x as [|k l lam f]; [contradiction|].
        unfold mbind, tick, add_use, mmod, mret in Rd. cbn beta iota zeta in Rd. injection Rd as _ <- _. apply inv_dead_if, Iv. }
      cbn [gstep]. destruct (pass g (alook (gv g) w) (vk e w) (Some KM) (V HStat 0) (clk s)) as [g1 t] eqn:Ps.
      assert (Gid : alpha_w g (ON (gid s)) = V HStat 0) by (cbn [alpha_w]; rewrite (igid Iv); reflexivity).
      assert (Fl : managedv x1 <> None -> flow (V (HVar fr w) 0) (V HStat 0) (V HStat 0)) by (intros _; apply flow_copy; try apply depth0; exact Ed).
      assert (Ref : forall l, managedv x1 = Some l -> managedv x = Some l) by (intros l M; rewrite Fx in M; exact (managed_conv _ _ M)).
      destruct (@arrive e1 s0 g (V (HVar fr w) 0) (alook (gv g) w) x x1 (vk e w) (Some KM) (V HStat 0) (clk s) (V HStat 0) g1 t I0 (iv Iv w Hw) Ref Ps Fl)
        as (I1 & X & _ & _ & _ & Gd).
      unfold mbind at 1, mget in H. unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_write, mmod in H. cbn beta iota zeta in H. unfold mbind in H.
      match type of H with context [store_cell ?i ?kk ?y ?gg ?st] => destruct (store_cell i kk y gg st) as [[[]|] s5] eqn:Sc; [|discriminate H];
        set (s3 := st) in * end.
      unfold mret in H. injection H as <- <-.
      assert (S3 : same s0 s3) by (repeat split).
      assert (Gs : gid s0 = gid s) by (destruct K0 as (_ & _ & Q & _); exact Q).
      unfold store_cell, modobj in Sc. destruct (alook (objt s3) (gid s0)) as [ob|] eqn:Ob; [|discriminate Sc]. injection Sc as <-.
      rewrite Gs in *.
      assert (Og : old_w g1 s3 (ON (gid s))). { cbn. destruct (ilim Iv) as (_ & Q). destruct K0 as (_ & N & _). unfold s3. cbn [nid]. lia. }
      pose proof (inv_same S3 I1) as I4.
      eapply (@inv_setcell _ E fr Rn e1 s3 g1 _ (gid s) [] (ON (gid s)) t); [unfold s3; cbn [nid]; reflexivity|unfold s3; cbn [gid]; congruence|unfold s3; cbn [litid]; reflexivity| |exact Og|exact I4].
      assert (Aw : alpha_w g1 (ON (gid s)) = V HStat 0). { destruct X as (_ & Xa & _). cbn [alpha_w]. rewrite Xa, (igid Iv). reflexivity. }
      intros o' ob' Ho'. cbn [objt] in Ho'. rewrite alook_aset_ in Ho'. destruct (Nat.eqb_spec (gid s) o') as [<-|No].
      + injection Ho' as <-. exists ob. split; [exact Ob|]. split; [reflexivity|]. cbn [cells]. split; [apply nodup_pset|]. intros q' y Hy.
        destruct (peq [] q') eqn:Pq.
        * left. split; [reflexivity|]. split; [reflexivity|]. apply peq_eq in Pq. subst q'. rewrite plook_pset_same in Hy. injection Hy as <-.
          rewrite Aw. exact Gd.
        * right. rewrite plook_pset_other in Hy by exact Pq. auto.
      + exists ob'. split; [exact Ho'|]. split; [reflexivity|]. split; [auto|]. intros q' y Hy. right. auto.
    - (* SGld *)
      unfold mbind, mget, getobj in H. destruct (alook (objt s) (gid s)) as [ob|] eqn:Ob; [|discriminate H].
      destruct (negb (alive ob)); [discriminate H|]. destruct (plook (cells ob) []) as [c0|] eqn:Pc; [|discriminate H].
      destruct c0 as [|k l lam0 f0]; [discriminate H|]. set (c0 := VRef k l lam0 f0) in *.
      cbn [gstep]. destruct (load_cell g (ON (gid s)) false (gid s) [] (clk s)) as [g1 t] eqn:Ld.
      assert (Og : old_w g s (ON (gid s))) by (cbn; exact (proj2 (ilim Iv))).
      destruct (@load_ok _ E fr Rn e s g (ON (gid s)) _ (gid s) [] ob c0 (clk s) g1 t Iv Ob Pc Og Ld) as (I1 & X & _ & Lj).
      rewrite Ob, Pc. unfold c0 at 1. cbn [vkind].
      destruct (pass g1 t (Some k) (vtk e v) (V (HVar fr v) 0) (clk s)) as [g2 t2] eqn:Ps.
      assert (Gd1 : good g1 (V (HVar fr v) 0) t c0).
      2: { destruct (@arrive e s g1 (V (HVar fr v) 0) t c0 (conv (vtk e v) c0) _ _ _ _ (V (HVar fr v) 0) g2 t2 I1 Gd1
                       ltac:(intros l0 M0; exact (managed_conv _ _ M0)) Ps) as (I2 & _ & _ & _ & _ & Gd2).
           - intros _ sigs J. split; [exact J|]. split; [auto|]. intros z [<-|Iz]; [apply dep_refl|exact (J _ Iz)].
           - eapply assign; [exact H|exact I2|exact Gd2]. }
      intros l1 M. destruct (Lj _ M) as (j & -> & Ljn & Cj & Jj).
      assert (Aw : alpha_w g1 (ON (gid s)) = V HStat 0). { destruct X as (_ & Xa & _). cbn [alpha_w]. rewrite Xa, (igid Iv). reflexivity. }
      rewrite Aw in Cj, Jj.
      assert (Fl : flow (V HStat 0) (V (HVar fr v) 0) (V (HVar fr v) 0)).
      { intros sigs J. destruct (load_keeps (E:=E) (sigs:=sigs) (h:=V HStat 0) (c:=V HStat 0) (depth0 _) (depth0 _) (depth0 (HVar fr v)) (place_name E _) Ed J) as (A & B).
        split; [exact A|]. split; [exact B|]. intros z [<-|Iz]; [apply dep_refl|exact (A _ Iz)]. }
      exists j. split; [reflexivity|]. split; [exact Ljn|]. split; [|destruct (marked (alpha_w g1 (torig_of g1 (Some j)))); [exact Jj|exact (proj1 (proj2 (Fl [] ltac:(intros z []))) _ Jj)]].
      intros r Hr. destruct (Cj r Hr) as (R0 & L0 & D0). exists R0. split; [exact L0|]. apply (proj1 (Fl [tsig R0] ltac:(intros z [<-|[]]; exact D0))). left. reflexivity.
    - (* SLit *)
      unfold mbind, mget in H. cbn [gstep].
      destruct (new_tok (V (HVar fr v) 0) [] false (clk s) OW g) as [g1 i] eqn:N.
      destruct (@inv_own e s g v false (clk s) g1 i (conv (vtk e v) (VRef KS (litid s, []) [] (FN (litid s)))) N Iv) as (I1 & _ & Gd).
      eapply assign; [exact H|exact I1|exact Gd].
    - (* SUnm *)
      unfold mbind at 1 in H. destruct (rd e w false s) as [[[x e1]|] s1] eqn:R; [|discriminate H]. apply rd_spec_ in R as (_ & _ & -> & K1).
      unfold mbind in H. cbn [fst snd] in H. made H. unfold freshM in H. cbn [gstep]. eapply drop; [exact H|refine (inv_same _ Iv); destruct K1 as (a1 & a2 & a3 & a4 & a5); repeat split; assumption|].
      unfold conv. destruct (vtk e v) as [k'|]; [destruct k'; reflexivity|reflexivity].
    - (* SRaw *)
      unfold mbind in H. made H. destruct (mkobj false (raw_new n n0) (set_ch s c0)) as [[i|] s1] eqn:M; [|discriminate H].
      destruct (inv_newobj M (inv_same (s:=s) (s':=set_ch s c0) ltac:(repeat split) Iv)) as (_ & I1).
      cbn [gstep]. eapply drop; [exact H|exact I1|]. unfold conv. destruct (vtk e v) as [k'|]; [destruct k'; reflexivity|reflexivity].
    - (* SMng *)
      cbn [gstep]. destruct (alook (ev e) r) as [x|] eqn:Hr; [|discriminate H]. destruct x as [|k1 l lam f]; [discriminate H|]. cbn [vloc] in H.
      unfold mbind at 1, getobj in H. destruct (alook (objt s) (fst l)) as [ob|]; [|discriminate H].
      unfold mbind at 1 in H. match type of H with context [match ?m s with _ => _ end] => destruct (m s) as [[u|] s1] eqn:Sp; [|discriminate H] end.
      assert (K1 : same s s1). { destruct (negb (alive ob)); unfold set_prem, mmod, mret in Sp; injection Sp as _ <-; repeat split. }
      unfold mbind at 1, mget in H. unfold mbind at 1 in H.
      match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[uv|] sv] eqn:Sv; [|discriminate H] end.
      assert (sv = s1).
      { destruct k; try (destruct (vouches e r s1 l); [|unfold mbind, set_prem, mmod, mabort in Sv; discriminate Sv]); unfold mret in Sv; injection Sv; auto. }
      subst sv.
      unfold mbind at 1 in H. destruct (bump_mng (fst l) s1) as [[[]|] s3] eqn:B; [|discriminate H].
      assert (K2 : csubO s1 s3) by (eapply csubO_modobj; [exact B|intro; reflexivity|intros o0 Nd; cbn [cells]; auto]).
      unfold mbind at 1, freshM in H. unfold mbind at 1 in H.
      match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[lm|] s4] eqn:Lm; [|discriminate H];
        assert (K3 : same s3 st) by (repeat split) end.
      assert (K4 : same s3 s4).
      { destruct K3 as (a1 & a2 & a3 & a4 & a5). destruct k; unfold newlease in Lm; unfold mbind, tick, mret in Lm; cbv beta iota in Lm; injection Lm as _ <-; repeat split. }
      pose proof (inv_same K4 (inv_sub K2 (inv_same K1 Iv))) as I4.
      destruct (match k with KR => true | _ => false end) eqn:Kr.
      { assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity).
        eapply drop; [exact H|exact I4|]. unfold conv. destruct (vtk e v) as [k'|]; [destruct k'; reflexivity|reflexivity]. }
      replace (match k with KR => setv v None g | _ => let '(g1, i) := new_tok (V (HVar fr v) 0) [] (kx k) (clk s) OW g in
                 let '(g2, t) := pass (setl i (V (HVar fr v) 1) g1) (Some i) (Some k) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g2 end)
        with (let '(g1, i) := new_tok (V (HVar fr v) 0) [] (kx k) (clk s) OW g in
                 let '(g2, t) := pass (setl i (V (HVar fr v) 1) g1) (Some i) (Some k) (vtk e v) (V (HVar fr v) 0) (clk s) in setv v t g2)
        by (destruct k; try reflexivity; discriminate Kr).
      destruct (new_tok (V (HVar fr v) 0) [] (kx k) (clk s) OW g) as [g1 i] eqn:N.
      destruct (@inv_own e s4 g v (kx k) (clk s) g1 i (VRef k l lm (FM (S (nm s3)))) N I4) as (I5 & _ & Gd).
      match goal with |- context [pass ?aa (Some i) ?bb ?cc ?dd ?ee] => destruct (pass aa (Some i) bb cc dd ee) as [g3 tk] eqn:Ps end.
      destruct (@decay_here e s4 _ (V (HVar fr v) 0) i _ (conv (vtk e v) (VRef k l lm (FM (S (nm s3))))) _ (vtk e v) (clk s) g3 tk I5 Gd
                  ltac:(intros l0 M0; exact (managed_conv _ _ M0)) Ps) as (I6 & Gd6).
      eapply assign; [exact H|exact I6|exact Gd6].
    - (* SAcc, as [SRead] *)
      unfold mbind in H. destruct (res e pl s) as [[r|] s2] eqn:R; [|discriminate H].
      assert (Sm : forall s9, (match md with AR => mret e | _ => fun s0 => match tick s0 with (Some t, s3) => match add_write t (fst (fst r)) (snd (fst r)) (snd r) s3 with (Some _, s4) => mret e s4 | (None, s4) => (None, s4) end | (None, s3) => (None, s3) end end) s2 = (Some e', s9) -> e' = e /\ same s2 s9).
      { intros s9 Q. destruct md; unfold mbind, tick, add_write, mmod, mret in Q; cbn beta iota zeta in Q; injection Q as <- <-; repeat split. }
      destruct (Sm s') as [-> S9]; [destruct md; exact H|].
      unfold res, mbind in R. cbn [gstep]. destruct (elems_pl pl s) as [[q|] s1] eqn:El; [|discriminate R].
      destruct (place_ty_elems I _ _ El) as (K1 & _). destruct r as [[[o p] lam] f].
      destruct (way g e q s1) as [[g1 w] via] eqn:Wy. destruct (@way_ok _ E fr Rn q e s1 g o p lam f s2 g1 w via R Wy (te_static Ty) (inv_same K1 Iv) O (TyH_hsame (s:=s) K1 Hp)) as (K2 & I1 & _).
      cbn [fst]. refine (inv_same S9 _). exact (inv_same K2 I1).
    - (* SRet *)
      apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
      unfold mbind in H. destruct (rdrets e 0 vs s) as [[ye|] s0] eqn:Rd; [|discriminate H]. unfold mret in H. injection H as <- <-.
      assert (Wj : forall j w, nth_error vs j = Some w -> exists t, ret_ty rt (0+j) = Some t /\ asg (tlookup (vars I) w) (Some t) = true /\ (carries (Some t) = true -> incl (s3_copy (view (V (HVar fr w) 0)) (view Rn)) E)).
      { intros j w N. destruct (@forallb_nth (fun p => asg (tlookup (vars I) (fst p)) (Some (snd p))) vs (ret_tys rt) j w (Nat.eq_le_incl _ _ Ln) Wa N) as (t & Rt & As).
        exists t. split; [exact Rt|]. split; [exact As|]. intro C. intros q Iq. apply Ed. apply in_flat_map. exists (j,w). split; [exact (@enum_in _ vs 0 j w N)|].
        cbn [fst snd]. change (ret_ty rt j) with (nth_error (ret_tys rt) j). rewrite Rt, C. exact Iq. }
      cbn [gstep]. destruct (@rets_arrive O I rt vs 0 e s g [] ye s0 Ty Iv Wj Rd) as (g1 & new & G1 & I1 & _ & Lnew & Gs).
      rewrite G1. cbn [app]. destruct I1 as [A B B' C D F G J K M0 P0 Q0]. constructor; cbn [ev eo eret ewhy decl setr gv gc gr ga gco gl gt gn]; auto.
      intros xs j y Hy N. injection Hy as <-. exact (Gs j y N).
    - (* SRSet: nothing of the books *)
      unfold mbind at 1 in H. destruct (raw_loc_ e rsr rsq (raw_base e rsr) s) as [[lc|] s1] eqn:Lc0; [|discriminate H].
      destruct (@raw_loc_hsame _ _ _ _ _ _ _ Lc0) as (K1 & _). unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|]; [|discriminate H].
      destruct (alive ob && negb (hits_ref (fst lc) (cells ob) (snd lc))); [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
      unfold mret in H. injection H as <- <-. cbn [gstep]. exact (inv_same K1 Iv).
    - (* SRPut: the cell is marked, the rule is asked nothing *)
      destruct (tlookup (vars I) rpr) as [[|n|[] s0]|] eqn:Tr; try discriminate Wx.
      destruct (walk_path (TSt s0) rpq) as [[|n|k s2]|] eqn:Wq; try discriminate Wx. apply andb_prop in Wx as [Mg As]. apply put_ty in As.
      destruct (asg_some _ _ As) as (a & b & Va & Wb & Ab). injection Wb as <-.
      unfold mbind at 1 in H. destruct (raw_loc_ e rpr rpq (raw_base e rpr) s) as [[lc|] s1] eqn:Lc0; [|discriminate H].
      destruct (@raw_loc_hsame _ _ _ _ _ _ _ Lc0) as (K1 & _).
      assert (Rt : raw_ty e rpr rpq = Some (TRef k s2)) by (unfold raw_ty; rewrite (te_vars Ty), Tr; exact Wq).
      assert (Rk : raw_tk e rpr rpq = Some k) by (unfold raw_tk; rewrite Rt; reflexivity). cbn [gstep]. rewrite Lc0, Rt, Rk in *.
      unfold mbind at 1 in H. destruct (rdt e rpw (Some k) s1) as [[xe|] s2'] eqn:Rd; [|discriminate H].
      destruct (rdt_typed Ty Rd) as (x & Hw & Nd & Kx & Fx & E1 & K2). rewrite Va in Kx.
      pose proof (conv_kinded Kx Ab) as Kc. cbn [tkind] in Kc. rewrite <- Fx in Kc.
      assert (Nk : k <> KR) by (intro; subst k; unfold managed in Mg; discriminate Mg).
      assert (Nx : fst xe <> VDead). { rewrite Fx. destruct x as [|k0 l0 lam0 f0]; [contradiction|]. unfold conv. destruct (kd_decays _ _); discriminate. }
      destruct (fst xe) as [|k1 cl lam cf] eqn:Fe; [contradiction|]. destruct Kc as (s9 & Q9 & _). injection Q9 as <- <-. cbn [vkind].
      assert (I0 : Inv (snd xe) s2' g).
      { apply (inv_same K2). apply (inv_same K1) in Iv. unfold rdt in Rd. rewrite Hw in Rd. destruct x as [|k9 l9 lam9 f9]; [contradiction|].
        unfold mbind, tick, add_use, mmod, mret in Rd. cbn beta iota zeta in Rd. injection Rd as <- _. cbn [snd]. apply inv_dead_if, Iv. }
      unfold mbind at 1, getobj in H. destruct (alook (objt s2') (fst lc)) as [ob0|]; [|discriminate H].
      unfold mbind at 1, mget in H.
      destruct (alive ob0 && typed_cell s2' lc (Some (TRef k s2)) && Trace.viewfree (snd lc)); [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
      unfold mbind at 1, freshM in H. unfold mbind in H.
      match type of H with context [store_cell ?i ?kk ?y ?gg ?st] => destruct (store_cell i kk y gg st) as [[[]|] s5] eqn:Sc; [|discriminate H];
        set (s3 := st) in * end.
      unfold mret in H. injection H as <- <-.
      assert (S3 : same s2' s3) by (repeat split).
      pose proof (inv_same S3 I0) as I3.
      replace (match k with KR => g | _ => let '(g1, i) := new_tok (V HStat 2) [] (kx k) (clk s) OW g in
                 setco (fst lc) (snd lc) (OW i) (setc (fst lc) (snd lc) (Some i) (setl i (V HStat 2) g1)) end)
        with (let '(g1, i) := new_tok (V HStat 2) [] (kx k) (clk s) OW g in
                 setco (fst lc) (snd lc) (OW i) (setc (fst lc) (snd lc) (Some i) (setl i (V HStat 2) g1)))
        by (destruct k; try reflexivity; contradiction).
      destruct (new_tok (V HStat 2) [] (kx k) (clk s) OW g) as [g1 i] eqn:N.
      assert (D2 : depth_ok (V HStat 2)) by (split; [cbn; lia|reflexivity]).
      destruct (@newtok_inv _ E fr Rn (snd xe) s3 g (V HStat 2) [] (kx k) (clk s) OW g1 i (setl i (V HStat 2) g1) (Some (V HStat 2)) I3 N eq_refl)
        as (I4 & _ & Gn & _ & _ & _ & _ & At & Al_).
      { intros a0 Q. injection Q as <-. split; [exact D2|reflexivity]. }
      { cbn [old_w setl gn]. unfold new_tok in N. injection N as <- <-. cbn [gn]. apply le_n. }
      set (g2 := setl i (V HStat 2) g1) in *.
      unfold store_cell, modobj in Sc. destruct (alook (objt s3) (fst lc)) as [ob|] eqn:Ob; [|discriminate Sc]. injection Sc as <-.
      eapply (@inv_setcell _ E fr Rn (snd xe) s3 g2 _ (fst lc) (snd lc) (OW i) (Some i)); [reflexivity|reflexivity|reflexivity| | |exact I4].
      2:{ cbn [old_w]. rewrite Gn. apply le_n. }
      intros o' ob' Ho'. cbn [objt] in Ho'. rewrite alook_aset_ in Ho'. destruct (Nat.eqb_spec (fst lc) o') as [<-|No].
      + injection Ho' as <-. exists ob. split; [exact Ob|]. split; [reflexivity|]. cbn [cells]. split; [apply nodup_pset|]. intros q' y Hy.
        destruct (peq (snd lc) q') eqn:Pq.
        * left. split; [reflexivity|]. split; [reflexivity|]. apply peq_eq in Pq. subst q'. rewrite plook_pset_same in Hy. injection Hy as <-.
          intros l0 Ml. exists i. split; [reflexivity|]. split; [rewrite Gn; apply le_n|].
          assert (Aw : alpha_w g2 (OW i) = V HStat 2) by (cbn [alpha_w]; rewrite (Al_ _ eq_refl); reflexivity).
          split.
          -- intros r0 Hr0. unfold anc_of in Hr0. rewrite At in Hr0. cbn [tanc flat_map] in Hr0. destruct Hr0 as [<-|[]].
             eexists. split; [exact At|]. cbn [tsig]. rewrite Aw. apply dep_refl.
          -- unfold al, torig_of. rewrite At. cbn [torig]. rewrite Aw. intro j. left. unfold lev, V. cbn [nh nd]. f_equal; lia.
        * right. rewrite plook_pset_other in Hy by exact Pq. auto.
      + exists ob'. split; [exact Ho'|]. split; [reflexivity|]. split; [auto|]. intros q' y Hy. right. auto.
    - (* SRTake, as [SMng] *)
      destruct (tlookup (vars I) rtr) as [[|m|[] s0]|] eqn:Tr; try discriminate Wx.
      destruct (tlookup (vars I) rtv) as [[|m|kv9 sv9]|] eqn:Tv; try discriminate Wx.
      destruct (walk_path (TSt s0) rtq) as [[|m|k0 s2]|] eqn:Wq; try discriminate Wx.
      apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [_ Mk].
      assert (Nk : rtk <> KR) by (intro; subst rtk; unfold managed in Mk; discriminate Mk).
      unfold mbind at 1 in H. destruct (raw_loc_ e rtr rtq (raw_base e rtr) s) as [[lc|] s1] eqn:Lc0; [|discriminate H].
      destruct (@raw_loc_hsame _ _ _ _ _ _ _ Lc0) as (K1 & _). cbn [gstep]. rewrite Lc0.
      unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|]; [|discriminate H].
      destruct (negb (alive ob)); [unfold mbind, set_prem, mmod, mabort in H; discriminate H|].
      destruct (plook (cells ob) (snd lc)) as [[|k1 cl lam cf]|]; [unfold mabort in H; discriminate H| |unfold mabort in H; discriminate H].
      destruct (match k1 with KR => true | _ => false end); [unfold mabort in H; discriminate H|].
      unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst cl)) as [ob2|]; [|discriminate H].
      unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u|] s1a] eqn:Sp; [|discriminate H] end.
      assert (K5 : same s1 s1a). { destruct (negb (alive ob2)); unfold set_prem, mmod, mret in Sp; injection Sp as _ <-; repeat split. }
      unfold mbind at 1, mget in H. unfold mbind at 1 in H.
      match type of H with context [match ?m s1a with _ => _ end] => destruct (m s1a) as [[uv|] sv] eqn:Sv; [|discriminate H] end.
      assert (sv = s1a).
      { destruct (vouches e rtv s1a cl); [|unfold mbind, set_prem, mmod, mabort in Sv; discriminate Sv]; unfold mret in Sv; injection Sv; auto. }
      subst sv.
      unfold mbind at 1 in H. destruct (bump_mng (fst cl) s1a) as [[[]|] s3] eqn:B; [|discriminate H].
      assert (K2 : csubO s1a s3) by (eapply csubO_modobj; [exact B|intro; reflexivity|intros o0 Nd; cbn [cells]; auto]).
      unfold mbind at 1, freshM in H.
      match type of H with define _ _ _ ?st = _ => assert (K3 : same s3 st) by (repeat split) end.
      pose proof (inv_same K3 (inv_sub K2 (inv_same K5 (inv_same K1 Iv)))) as I4.
      replace (match rtk with KR => setv rtv None g | _ => let '(g1, i) := new_tok (V (HVar fr rtv) 0) [] (kx rtk) (clk s) OW g in
                 let '(g2, t) := pass (setl i (V (HVar fr rtv) 1) g1) (Some i) (Some rtk) (vtk e rtv) (V (HVar fr rtv) 0) (clk s) in setv rtv t g2 end)
        with (let '(g1, i) := new_tok (V (HVar fr rtv) 0) [] (kx rtk) (clk s) OW g in
                 let '(g2, t) := pass (setl i (V (HVar fr rtv) 1) g1) (Some i) (Some rtk) (vtk e rtv) (V (HVar fr rtv) 0) (clk s) in setv rtv t g2)
        by (destruct rtk; try reflexivity; contradiction).
      destruct (new_tok (V (HVar fr rtv) 0) [] (kx rtk) (clk s) OW g) as [g1 i] eqn:N.
      match type of H with define _ _ (VRef _ _ _ ?fm) ?st = _ =>
        destruct (@inv_own e st g rtv (kx rtk) (clk s) g1 i (VRef rtk cl [] fm) N I4) as (I5 & _ & Gd) end.
      match goal with |- context [pass ?aa (Some i) ?bb ?cc ?dd ?ee] => destruct (pass aa (Some i) bb cc dd ee) as [g3 tk] eqn:Ps end.
      match type of H with define _ _ (VRef _ _ _ ?fm) ?st = _ =>
        destruct (@decay_here e st _ (V (HVar fr rtv) 0) i _ (conv (vtk e rtv) (VRef rtk cl [] fm)) _ (vtk e rtv) (clk s) g3 tk I5 Gd
                  ltac:(intros l0 M0; exact (managed_conv _ _ M0)) Ps) as (I6 & Gd6) end.
      eapply assign; [exact H|exact I6|exact Gd6].
    - (* SKill *)
      cbn [gstep]. destruct (alook (ev e) v) as [x|] eqn:Hv; unfold mret in H; injection H as <- <-.
      + apply inv_set; [exact Iv|apply good_unm; reflexivity].
      + apply inv_setv; [intros x Q; congruence|intros u y _ Q; exact (iv Iv u Q)|exact Iv].
    - (* SDecl *)
      unfold mret in H. injection H as <- <-. cbn [fresh_decl] in Fd. destruct Fd as (Fv & Fo). cbn [gstep].
      assert (I1 : Inv e s (setv v None g)).
      { apply inv_setv; [intros x Q; congruence|intros u y _ Q; exact (iv Iv u Q)|exact Iv]. }
      destruct I1 as [A B B' C D F G J K M0 P0 Q0]. unfold decl_var. constructor; cbn [ev eo eret ewhy decl]; rewrite ?(adel_none _ _ Fv), ?(adel_none _ _ Fo); auto.
      intros d Hd. apply in_app_iff in Hd as [Hd|[<-|[]]]; [exact (F _ Hd)|]. unfold hidden_of. cbn [dsv dso dn]. split; [exact Fv|].
      intros oid Qo. congruence.
    - (* SExit *)
      destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- <-. cbn [gstep]. apply inv_why; [discriminate|exact Iv].
  Qed.

  (* ---------- the end of a scope ---------- *)
  Lemma inv_unbind : forall e s g d, In d (decl e) -> Inv e s g -> NoDup (map fst (ev e)) -> NoDup (map fst (eo e)) -> Inv (unbind e d) s g.
  Proof. intros e s g d Id I Nv No. pose proof (ih I _ Id) as (Sv & So). destruct I as [A B B' C D F G J K M0 P0 Q0].
    unfold unbind. constructor; cbn [ev eo eret ewhy decl]; auto.
    - intros u x Hu. rewrite Sv in Hu. cbn [restore] in Hu. apply adel_look in Hu; [exact (A _ _ Hu)|exact Nv].
    - intros u oid Hu. destruct (dso d) as [o0|] eqn:Q; cbn [restore] in Hu.
      + rewrite alook_aset_ in Hu. destruct (Nat.eqb_spec (dn d) u) as [<-|]; [injection Hu as <-; exact (So _ eq_refl)|exact (D _ _ Hu)].
      + apply adel_look in Hu; [exact (D _ _ Hu)|exact No]. Qed.
  Lemma unbind_nodup : forall e d, dsv d = None -> NoDup (map fst (ev e)) -> NoDup (map fst (eo e)) ->
    NoDup (map fst (ev (unbind e d))) /\ NoDup (map fst (eo (unbind e d))).
  Proof. intros e d Sv Nv No. unfold unbind. cbn [ev eo]. rewrite Sv. cbn [restore]. split; [apply nodup_adel, Nv|].
    destruct (dso d); cbn [restore]; [apply nodup_aset, No|apply nodup_adel, No]. Qed.
  Lemma kill_fold_inv : forall ents e s g e' s', (forall d, In d ents -> In d (decl e)) -> Inv e s g -> NoDup (map fst (ev e)) -> NoDup (map fst (eo e)) ->
    mfold (fun d e => match alook (eo e) (dn d) with
                      | Some oid => _ <- kill oid ;; mret (unbind e d)
                      | None => mret (unbind e d) end) ents e s = (Some e', s') ->
    Inv e' s' g /\ decl e' = decl e /\ NoDup (map fst (ev e')) /\ NoDup (map fst (eo e')).
  Proof. induction ents as [|d r IH]; intros e s g e' s' Sub I Nv No H; cbn [mfold] in H.
    - unfold mret in H. injection H as <- <-. auto.
    - assert (Id : In d (decl e)) by (apply Sub; left; reflexivity).
      pose proof (proj1 (ih I _ Id)) as Sv. destruct (unbind_nodup e _ Sv Nv No) as (Nv' & No').
      unfold mbind at 1 in H. destruct (alook (eo e) (dn d)) as [oid|].
      + unfold mbind at 1 in H. destruct (kill oid s) as [[u|] s1] eqn:Kl; [|discriminate H]. unfold mret at 1 in H.
        assert (Ks : csubO s s1). { destruct u. eapply csubO_modobj; [exact Kl|intro; reflexivity|]. intros o0 Nd. cbn [cells]. auto. }
        apply (IH (unbind e d) s1 g e' s' (fun d0 I0 => Sub d0 (or_intror I0)) (inv_unbind _ Id (inv_sub Ks I) Nv No) Nv' No') in H. exact H.
      + unfold mret at 1 in H. apply (IH (unbind e d) s g e' s' (fun d0 I0 => Sub d0 (or_intror I0)) (inv_unbind _ Id I Nv No) Nv' No') in H. exact H. Qed.
  Theorem step_end : forall e n0 s g e' s', Inv e s g -> NoDup (map fst (ev e)) -> NoDup (map fst (eo e)) ->
    kill_decl e n0 s = (Some e', s') -> Inv e' s' g.
  Proof. intros e n0 s g e' s' I Nv No H. unfold kill_decl, mbind in H.
    match type of H with context [mfold ?ff ?l e s] => destruct (mfold ff l e s) as [[e1|] s1] eqn:Fo; [|discriminate H] end.
    unfold mret in H. injection H as <- <-.
    assert (Sub : forall d, In d (rev (skipn n0 (decl e))) -> In d (decl e)) by (intros d K; apply in_rev in K; exact (In_skipn _ _ _ K)).
    destruct (kill_fold_inv _ Sub I Nv No Fo) as (I1 & Dq & _ & _). destruct I1 as [A B B' C D F G J K M0 P0 Q0].
    constructor; cbn [ev eo eret ewhy decl]; auto. intros d Hd. apply F. exact (In_firstn _ _ _ Hd). Qed.
End S.
End WithTable.

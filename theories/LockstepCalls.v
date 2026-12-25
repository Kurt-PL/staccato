(** LockstepCalls.v -- calls in lockstep, and [B1]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Resolve Trace TraceProof TraceSem SimInv CoreInv PlaceLemma SimpleStmts TraceExec FrameWalk RunKinds DanglingTrace TypedPlace TypedStmts RunWalk GhostTraceRel LockstepBase LockstepWay LockstepLeaves LockstepStmts LockstepRun.
From Staccato Require OriginGhost OriginInvRun.
From Staccato Require RecordStatement RecordLeaf RecordLog MakingNodes RecordRun GhostNodes.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the general frame step: the holders of the new state are old ones, at places that the events did not touch *)
Lemma rel_gen : forall tr tr' vm_ rs gh gh' e e' s s',
  Rel tr vm_ rs gh e s -> Tab tr' gh' -> Grows tr gh tr' gh' ->
  OriginGhost.gc gh' = OriginGhost.gc gh -> OriginGhost.gco gh' = OriginGhost.gco gh ->
  (forall u x y, alook (ev e') u = Some x -> OriginGhost.managedv x = Some y -> alook (ev e) u = Some x /\ alook (OriginGhost.gv gh') u = alook (OriginGhost.gv gh) u /\
       forall c, alook vm_ u = Some c -> look (tmem tr') (vobj c, []) = look (tmem tr) (vobj c, [])) ->
  (forall o ob q x y, alook (objt s') o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some y ->
       look (tmem tr') (oobj o, q) = look (tmem tr) (oobj o, q) /\ mlook (marks (books_of tr')) (oobj o, q) = mlook (marks (books_of tr)) (oobj o, q) /\
       image tr' (OriginGhost.corig gh o q) = image tr (OriginGhost.corig gh o q)) ->
  (forall xs i x y, eret e' = Some xs -> nth_error xs i = Some x -> OriginGhost.managedv x = Some y -> eret e = Some xs /\ OriginGhost.gr gh' = OriginGhost.gr gh /\
       look (tmem tr') (vobj (rs + i), []) = look (tmem tr) (vobj (rs + i), [])) ->
  Origs tr' gh' e' s' -> sub_heap s s' ->
  Rel tr' vm_ rs gh' e' s'.
Proof. intros tr tr' vm_ rs gh gh' e e' s s' [Tb Rv Rc _ Rr] Tb' G Gc Gco Hv Hc Hr Og Sb. constructor; [exact Tb'| | |exact Og|].
  - intros u x y Hu M. destruct (Hv _ _ _ Hu M) as (Hu0 & Gv & Mem). destruct (Rv _ _ _ Hu0 M) as (c & Vc & H). exists c. split; [exact Vc|].
    rewrite Gv. apply (holds_grows G); [exact (Mem _ Vc)|exact H].
  - intros o ob q x y Ho Al Hq M. destruct (Sb _ _ _ _ Ho Al Hq) as (ob0 & Ho0 & Al0 & Hq0).
    destruct (Rc _ _ _ _ _ Ho0 Al0 Hq0 M) as (H & Im & Rg). destruct (Hc _ _ _ _ _ Ho Al Hq M) as (Mem & Mk & Img).
    assert (C : OriginGhost.corig gh' o q = OriginGhost.corig gh o q) by (unfold OriginGhost.corig; rewrite Gco; reflexivity).
    assert (Ct : OriginGhost.ctok gh' o q = OriginGhost.ctok gh o q) by (unfold OriginGhost.ctok, OriginGhost.cells_of; rewrite Gc; reflexivity).
    rewrite C, Ct. split; [apply (holds_grows G); assumption|]. split; [rewrite Img, Mk; exact Im|].
    intros j Q. specialize (Rg j Q). destruct G. lia.
  - intros xs i x y Hx Ni M. destruct (Hr _ _ _ _ Hx Ni M) as (Hx0 & Gr & Mem). rewrite Gr. apply (holds_grows G); [exact Mem|]. exact (Rr _ _ _ _ Hx0 Ni M). Qed.

(** what a parameter holds, it holds by the token that the ghost gives it *)
Definition Bnd (M:list (nat*val)) (acc gp:list (nat*nat)) (n:nat) (tr:trace) (gh:OriginGhost.ghost) : Prop :=
  (forall p c, alook acc p = Some c -> c < n) /\
  (forall p x y, alook M p = Some x -> OriginGhost.managedv x = Some y ->
     exists c, alook acc p = Some c /\ holds tr gh (vobj c, []) (alook gp p)).
Definition KXs (vm_:list (nat*nat)) (e:env) (tr:trace) : Prop :=
  forall u k l lam f c w, kx k = true -> alook (ev e) u = Some (VRef k l lam f) -> alook vm_ u = Some c -> look (tmem tr) (vobj c, []) = Some w -> wide tr w = true.

(* ====================== the receivers, one (receiver, result object) pair after the other ====================== *)
Lemma irecv_fst : forall fr gs xs vals i e s g, fst (OriginGhost.irecv fr gs i xs vals e s g) = recvs e xs vals s.
Proof. intros fr gs. induction xs as [|x r IH]; intros vals i e s g; [reflexivity|]. destruct vals as [|y rr]; [reflexivity|].
  cbn [OriginGhost.irecv recvs]. unfold mbind. unfold define at 1 2. destruct (in_force e x); cbn [mret mabort]; unfold mret, mabort; [|reflexivity].
  destruct (OriginGhost.pass _ _ _ _ _ _) as [g3 t]. apply IH. Qed.
Lemma ntok_recv : forall a b c d k tk, RecordStatement.ntok (move_ev a b k tk) = length (filter MakingNodes.is_make (move_ev c d k tk)).
Proof. intros a b c d k tk. unfold move_ev. destruct tk as [[]|]; destruct k; reflexivity. Qed.

Section Recvs.
  Variables (g:TraceSem.ghost) (e1:env) (s:Sem.st) (K:list (Trace.place * nat)) (rs fr:nat) (gs:list (option nat)).
  Hypothesis Aw : Away g K.
  Hypothesis Lo : Low g e1.
  Hypothesis Sl : LockstepBase.Slots g e1.
  Hypothesis Ndf : NoDup (map fst (vm g)).
  Hypothesis Nds : NoDup (map snd (vm g)).
  Hypothesis Old : forall u c, alook (vm g) u = Some c -> c < nv g.
  Hypothesis Above : nv g <= rs.

  Lemma recvs_lock : forall xs vals i e e2 s2 tr gh g9,
    recvs e xs vals s = (Some e2, s2) -> eti e = eti e1 -> eret e = eret e1 -> ert e = ert e1 ->
    (forall x, In x xs -> in_force e x = true -> In x (map fst (vm g))) ->
    (forall j y, nth_error vals j = Some y -> y <> VDead) ->
    (forall j k l lam fm, nth_error vals j = Some (VRef k l lam fm) -> k <> KR -> holds tr gh (vobj (rs + (i + j)), []) (nth (i + j) gs None)) ->
    (forall j k l lam fm u, kx k = true -> nth_error vals j = Some (VRef k l lam fm) -> look (tmem tr) (vobj (rs + (i + j)), []) = Some u -> wide tr u = true) ->
    books g9 tr -> Bc g9 tr -> vm g9 = vm g -> rslot g9 = rslot g ->
    Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K ->
    let g' := recv_evs g9 e1 rs i xs vals in
    exists lm gh', RecordLeaf.adds g9 g' lm /\ books g' (tr ++ lm) /\ Bc g' (tr ++ lm) /\
      OriginGhost.irecv fr gs i xs vals e s gh = ((Some e2, s), gh') /\ s2 = s /\
      Rel (tr ++ lm) (vm g) (rslot g) gh' e2 s /\ Kept (tr ++ lm) gh' K /\ vm g' = vm g /\ rslot g' = rslot g /\ OriginInvRun.vle e e2 /\
      GhostNodes.NA g9 g' (MakingNodes.rsigs fr e1 i xs vals) gh gh' true.
  Proof.
    induction xs as [|x xr IH]; intros vals i e e2 s2 tr gh g9 Rc Et Ee Er In_ Live Hold Stor B C Vg Rg Rl Kp g'.
    { cbn [recvs] in Rc. unfold mret in Rc. injection Rc as <- <-.
      assert (Z : recv_evs g9 e1 rs i [] vals = g9 /\ MakingNodes.rsigs fr e1 i [] vals = [] /\ OriginGhost.irecv fr gs i [] vals e s gh = ((Some e, s), gh)) by (destruct vals; repeat split).
      destruct Z as (Z1 & Z2 & Z3). exists [], gh. unfold g'. rewrite Z1, Z2, Z3, app_nil_r. split; [apply RecordLeaf.adds_refl|]. split; [exact B|]. split; [exact C|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Rl|]. split; [exact Kp|]. split; [exact Vg|]. split; [exact Rg|]. split; [apply OriginInvRun.vle_refl|].
      apply GhostNodes.na_nil. reflexivity. }
    destruct vals as [|y rr].
    { cbn [recvs] in Rc. unfold mret in Rc. injection Rc as <- <-. exists [], gh. unfold g'. cbn [recv_evs OriginGhost.irecv MakingNodes.rsigs]. rewrite app_nil_r.
      split; [apply RecordLeaf.adds_refl|]. split; [exact B|]. split; [exact C|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Rl|]. split; [exact Kp|].
      split; [exact Vg|]. split; [exact Rg|]. split; [apply OriginInvRun.vle_refl|]. apply GhostNodes.na_nil. reflexivity. }
    cbn [recvs] in Rc. unfold mbind in Rc. destruct (define e x y s) as [[e3|] s3] eqn:Df; [|discriminate Rc].
    pose proof (define_force _ _ _ _ _ _ Df) as Fc. destruct (define_spec _ _ _ _ _ _ Df) as [Qe ->].
    assert (Iv : In x (map fst (vm g))) by exact (In_ x (or_introl eq_refl) Fc).
    destruct (vc_in (vm g) x Iv) as [_ Vc]. set (cv := vc_ (vm g) x) in *.
    assert (Lv : y <> VDead) by exact (Live 0 y eq_refl).
    destruct y as [|k l lam fm]; [congruence|].
    set (tk := vtk e x) in *.
    assert (Tk : vtk e1 x = tk) by (unfold tk, vtk; rewrite Et; reflexivity).
    assert (Cv : vc g9 x = cv) by (unfold vc, cv, vc_; rewrite Vg; reflexivity).
    set (c0 := rs + i). set (mv := move_ev (vloc_ c0) (vloc_ cv) k tk).
    destruct (OriginGhost.pass gh (nth i gs None) (Some k) tk (Rule.V (HVar fr x) 0) (clk s)) as [gh3 t] eqn:Ps.
    assert (Hres : k <> KR -> holds tr gh (vobj c0, []) (nth i gs None)).
    { intro Nk. pose proof (Hold 0 k l lam fm eq_refl Nk) as Q. rewrite Nat.add_0_r in Q. exact Q. }
    assert (Sx : kx k = true -> forall u, look (tmem tr) (vobj c0, []) = Some u -> wide tr u = true).
    { intros Kx u Lu. apply (Stor 0 k l lam fm u Kx eq_refl). rewrite Nat.add_0_r. exact Lu. }
    destruct (@var_move_sim tr gh c0 cv k tk l lam fm (Rule.V (HVar fr x) 0) (clk s) gh3 t _ (rl_tab Rl) Hres Sx Ps)
      as (Tb5 & G5 & To5 & Mem5 & Mk5 & New5 & Ot5).
    destruct To5 as (Tgv & Tgc & Tgco & Tgr & _ & _). fold mv in Tb5, G5, Mem5, Mk5, Ot5, New5.
    assert (Ab : nv g <= c0) by (unfold c0; lia).
    destruct (@set_var2 _ tr mv g gh gh3 e s s x cv (conv tk (VRef k l lam fm)) t K Rl Kp Aw) as [R6 K7].
    { destruct Lo as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2|]. intros ys Q. rewrite Ee in Q. exact (A3 _ Q). }
    { exact Tb5. } { exact G5. } { exact Vc. } { exact Nds. } { exact Ndf. }
    { destruct Sl as (A1 & A2 & A3). unfold LockstepBase.Slots, RunWalk.nres in *. rewrite Er, Ee. auto. }
    { intros q Ha N. apply Mem5; [exact N|]. intros _ Q. rewrite Q in Ha. destruct Ha as [(c1 & E9 & L9)|(o1 & ob1 & p1 & x1 & _ & _ & _ & E9)].
      - apply vplace_inj in E9. lia.
      - injection E9 as E9 _. unfold oobj, vobj in E9. lia. }
    { intros q Ev9 _. apply Mk5. exact Ev9. }
    { exact Tgv. } { exact Tgc. } { exact Tgco. } { exact Tgr. }
    { apply sub_same. reflexivity. } { reflexivity. } { apply le_n. }
    { exact (Ot5 _ (og_tok (rl_org Rl))). }
    { exact (proj1 G5). }
    { intros z Mz. exact (New5 z Mz). }
    set (g10 := emit g9 mv).
    assert (B6 : books g10 (tr ++ mv)) by exact (books_emit g9 mv _ B).
    assert (C6 : Bc g10 (tr ++ mv)) by exact (bc_emit mv B C).
    assert (R7 : Rel (tr ++ mv) (vm g) (rslot g) (OriginGhost.setv x t gh3) e3 s).
    { rewrite Qe. destruct R6 as [z1 z2 z3 [y1 y2 y3 y4] z5]. constructor; [exact z1|exact z2|exact z3|constructor; assumption|exact z5]. }
    assert (Keep : forall j, holds tr gh (vobj (rs + (S i + j)), []) (nth (S i + j) gs None) ->
                             holds (tr ++ mv) (OriginGhost.setv x t gh3) (vobj (rs + (S i + j)), []) (nth (S i + j) gs None)).
    { intros j H. apply (holds_grows (gh':=OriginGhost.setv x t gh3) (tr':=tr ++ mv) G5); [|exact H]. apply Mem5.
      - intro Q. apply vplace_inj in Q. pose proof (@Old _ _ Vc). lia.
      - intros _ Q. apply vplace_inj in Q. unfold c0 in Q. lia. }
    assert (Same : forall j, look (tmem (tr ++ mv)) (vobj (rs + (S i + j)), []) = look (tmem tr) (vobj (rs + (S i + j)), [])).
    { intro j. apply Mem5.
      - intro Q. apply vplace_inj in Q. pose proof (@Old _ _ Vc). lia.
      - intros _ Q. apply vplace_inj in Q. unfold c0 in Q. lia. }
    assert (Et3 : eti e3 = eti e1) by (rewrite Qe; exact Et).
    assert (Ee3 : eret e3 = eret e1) by (rewrite Qe; exact Ee).
    assert (Er3 : ert e3 = ert e1) by (rewrite Qe; exact Er).
    assert (In3 : forall z, In z xr -> in_force e3 z = true -> In z (map fst (vm g))).
    { intros z Iz F3. destruct (@LifetimeCover.define_mod _ _ _ _ _ _ Df) as [M2 _]. exact (In_ z (or_intror Iz) (LifetimeCover.m_force M2 _ F3)). }
    destruct (IH rr (S i) e3 e2 s2 (tr ++ mv) (OriginGhost.setv x t gh3) g10 Rc Et3 Ee3 Er3 In3) as (lm & gh' & A9 & B9 & C9 & I9 & S9 & R9 & K9 & V9 & Rg9 & Vl9 & N9).
    { intros j y0 N. exact (Live (S j) y0 N). }
    { intros j k0 l0 lam0 fm0 N Nk. apply Keep. replace (S i + j) with (i + S j) by lia. exact (Hold (S j) k0 l0 lam0 fm0 N Nk). }
    { intros j k0 l0 lam0 fm0 u Kk N Lu. rewrite Same in Lu. rewrite wide_app by exact (proj1 (mem_tok _ _ _ _ Lu)).
      replace (S i + j) with (i + S j) in Lu by lia. exact (Stor (S j) k0 l0 lam0 fm0 u Kk N Lu). }
    { exact B6. } { exact C6. } { exact Vg. } { exact Rg. } { exact R7. } { exact K7. }
    assert (Eg : g' = recv_evs g10 e1 rs (S i) xr rr).
    { unfold g'. cbn [recv_evs]. unfold g10, mv, c0. rewrite Tk. unfold rloc. unfold vc in *. rewrite Vg. unfold cv, vc_. reflexivity. }
    rewrite Eg. exists (mv ++ lm), gh'. rewrite app_assoc.
    split; [exact (RecordLeaf.adds_trans (RecordLeaf.adds_emit g9 mv) A9)|]. split; [exact B9|]. split; [exact C9|].
    split.
    { cbn [OriginGhost.irecv]. rewrite Df. cbn [vkind]. fold tk. rewrite Ps. exact I9. }
    split; [exact S9|]. split; [exact R9|]. split; [exact K9|]. split; [exact V9|]. split; [exact Rg9|].
    split; [exact (OriginInvRun.vle_trans (OriginInvRun.vle_define _ _ _ _ Df) Vl9)|].
    cbn [MakingNodes.rsigs]. eapply GhostNodes.na_comp; [|exact N9].
    eapply GhostNodes.na_rep with (l := mv).
    - apply RecordLeaf.adds_emit.
    - rewrite Tk. unfold mv. apply ntok_recv.
    - rewrite GhostNodes.tsl_setv. replace gh3 with (fst (OriginGhost.pass gh (nth i gs None) (Some k) tk (Rule.V (HVar fr x) 0) (clk s))) by (rewrite Ps; reflexivity).
      rewrite GhostNodes.tsl_pass, GhostNodes.dec_rep. f_equal. f_equal. rewrite Tk. unfold MakingNodes.is_make, rloc, OriginGhost.is_dec. destruct tk as [[]|]; destruct k; reflexivity.
  Qed.
End Recvs.

(* ====================== the arguments ====================== *)
Section Args.
  Variables (fr cn:nat).
  Variables (g0_:TraceSem.ghost) (K:list (Trace.place * nat)).
  Hypothesis Nd1 : NoDup (map fst (vm g0_)).
  Hypothesis Nd2 : NoDup (map snd (vm g0_)).
  Variable n0 : nat.   (* the leaves of the result of the running frame *)
  Hypothesis Rn : forall i, i < n0 -> ~ In (rslot g0_ + i) (objs g0_).
  Hypothesis Rsl : rslot g0_ + n0 <= nv g0_.
  Hypothesis Vlt : forall u c, alook (vm g0_) u = Some c -> c < nv g0_.
  Hypothesis Aw : Away g0_ K.

  Lemma args_sim : forall args ps e sg gh bad n gp acc g tr M r s1,
    length args = length ps -> books g tr -> Bc g tr -> vm g = vm g0_ -> vstack g = vstack g0_ -> rslot g = rslot g0_ -> nv g0_ <= nv g ->
    Rel tr (vm g0_) (rslot g0_) gh e sg -> Kept tr gh K -> KXs (vm g0_) e tr ->
    Bnd M acc gp (nv g) tr gh -> (forall p c, alook acc p = Some c -> nv g0_ <= c) ->
    (forall u, In u (map fst (ev e)) -> In u (map fst (vm g0_))) ->
    RunKinds.rdargs args ps e sg = (r, s1) -> (forall xs, eret e = Some xs -> length xs <= n0) ->
    let '(vs, J1, gp') := OriginGhost.iargs fr cn args ps (OriginGhost.mkI e sg gh bad true n) gp in
    match r with
    | Some ae =>
        vs = fst ae /\ OriginGhost.ie J1 = snd ae /\ OriginGhost.is_ J1 = s1 /\ OriginGhost.iok J1 = true /\
        exists g1 pm tr', targs args ps e g sg acc = (g1, pm) /\ books g1 (tr ++ tr') /\ Bc g1 (tr ++ tr') /\
          vm g1 = vm g0_ /\ vstack g1 = vstack g0_ /\ rslot g1 = rslot g0_ /\ nv g <= nv g1 /\
          Rel (tr ++ tr') (vm g0_) (rslot g0_) (OriginGhost.ig J1) (snd ae) s1 /\ Kept (tr ++ tr') (OriginGhost.ig J1) K /\
          Bnd (bind_params (combine ps (fst ae)) M) pm gp' (nv g1) (tr ++ tr') (OriginGhost.ig J1) /\
          (forall p c, alook pm p = Some c -> nv g0_ <= c) /\ eret (snd ae) = eret e
    | None => OriginGhost.iok J1 = false /\ OriginGhost.is_ J1 = s1
    end.
  Proof.
    induction args as [|a args IH]; intros ps e sg gh bad n gp acc g tr M r s1 Ln B C V Vs Rs Nv Rl Kp Kx Bd Lo Ky Rd Len0.
    - destruct ps; [|discriminate Ln]. cbn [RunKinds.rdargs] in Rd. unfold mret in Rd. injection Rd as <- <-. cbn [OriginGhost.iargs fst snd].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists g, acc, []. rewrite app_nil_r.
      cbn [targs combine bind_params fold_left]. split; [reflexivity|]. split; [exact B|]. split; [exact C|]. split; [exact V|]. split; [exact Vs|].
      split; [exact Rs|]. split; [apply le_n|]. split; [exact Rl|]. split; [exact Kp|]. split; [exact Bd|]. split; [exact Lo|reflexivity].
    - destruct ps as [|q ps]; [discriminate Ln|]. cbn [length] in Ln. injection Ln as Ln.
      cbn [RunKinds.rdargs hd_error option_map tl] in Rd. unfold mbind in Rd.
      cbn [OriginGhost.iargs OriginGhost.ie OriginGhost.is_ OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps].
      set (tk := tkind (Some (snd q))) in *.
      destruct (rdt e a tk sg) as [[xe|] s0] eqn:Er.
      2:{ injection Rd as <- <-. split; reflexivity. }
      destruct (rdt_spec_ _ _ _ _ (eq_trans Er (f_equal (fun z => (Some z, s0)) (surjective_pairing xe))))
        as (sk & l & lam & f0 & Xa & Ex & Ee & Ob & _).
      assert (Msf : same_mem sg s0) by exact (rdt_mem _ _ _ _ _ _ Er).
      assert (Ia : In a (map fst (vm g0_))) by (apply Ky; exact (key_alook _ _ _ Xa)).
      destruct (vc_in (vm g0_) a Ia) as [_ Vc]. set (cw := vc_ (vm g0_) a) in *. set (c := nv g).
      change (OriginGhost.vk e a) with (match alook (ev e) a with Some x => vkind x | None => None end). rewrite Xa. cbn [vkind].
      destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) a) (Some sk) tk (Rule.V (HArg fr cn (fst q)) 0) (clk sg)) as [gh1 t] eqn:Ps.
      pose proof (rl_tab Rl) as Tb.
      assert (Hw : sk <> KR -> holds tr gh (vobj cw, []) (alook (OriginGhost.gv gh) a)).
      { intro Ns. assert (Mx : OriginGhost.managedv (VRef sk l lam f0) = Some l) by (destruct sk; try reflexivity; congruence).
        destruct (rl_var Rl _ Xa Mx) as (c0 & Vc0 & Hd). assert (c0 = cw) by congruence. subst c0. exact Hd. }
      assert (Sx : kx sk = true -> forall u, look (tmem tr) (vobj cw, []) = Some u -> wide tr u = true).
      { intros Kk u Lu. exact (Kx _ _ _ _ _ _ _ Kk Xa Vc Lu). }
      destruct (@var_move_sim tr gh cw c sk tk l lam f0 (Rule.V (HArg fr cn (fst q)) 0) (clk sg) gh1 t _ Tb Hw Sx Ps)
        as (Tb' & G & To & Mem & Mk & New & Ot).
      set (l0 := move_ev (vloc_ cw) (vloc_ c) sk tk) in *.
      destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
      set (g1 := TraceSem.mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)).
      set (g2 := emit g1 l0).
      assert (Mv : mv_var e g a (vloc_ c) tk = l0).
      { unfold mv_var, vkd. rewrite Xa. unfold vc. rewrite V, Vc. reflexivity. }
      assert (T : targs (a::args) (q::ps) e g sg acc = targs args ps (snd xe) g2 s0 (aset acc (fst q) c)).
      { cbn [targs]. unfold gfresh. cbv zeta. fold tk. fold c. rewrite Er. fold g1. fold g1 in Mv |- *. rewrite Mv. reflexivity. }
      assert (B2 : books g2 (tr ++ l0)) by exact (books_emit g1 l0 tr B).
      assert (C2 : Bc g2 (tr ++ l0)) by exact (bc_emit (g:=g1) l0 B C).
      assert (Lv : forall u c0, alook (vm g0_) u = Some c0 -> c0 < c) by (intros u c0 H; pose proof (Vlt _ H); unfold c; lia).
      (* the old places *)
      assert (Keep : forall c0, c0 < c -> (is_transfer sk tk = true -> c0 <> cw) -> look (tmem (tr ++ l0)) (vobj c0, []) = look (tmem tr) (vobj c0, [])).
      { intros c0 Lc N. apply Mem.
        - intro Q. apply vplace_inj in Q. lia.
        - intros Tr Q. apply vplace_inj in Q. exact (N Tr Q). }
      assert (Ev1 : forall u x, alook (ev (snd xe)) u = Some x -> x <> VDead -> alook (ev e) u = Some x /\ (is_transfer sk tk = true -> u <> a)).
      { intros u x Hu Nd. rewrite Ee in Hu. match type of Hu with context [if ?c then _ else _] => change c with (is_transfer sk tk) in Hu end. destruct (is_transfer sk tk) eqn:Tr.
        - cbn [ev] in Hu. rewrite alook_aset_ in Hu. destruct (Nat.eqb_spec a u) as [<-|N]; [injection Hu as <-; congruence|]. split; [exact Hu|intros _; congruence].
        - split; [exact Hu|discriminate]. }
      assert (Other : forall u c0, (is_transfer sk tk = true -> u <> a) -> alook (vm g0_) u = Some c0 -> is_transfer sk tk = true -> c0 <> cw).
      { intros u c0 N H Tr Q. apply (N Tr). apply (snd_inj (vm g0_) u a cw Nd1 Nd2); congruence. }
      assert (Er1 : eret (snd xe) = eret e) by (rewrite Ee; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity).
      assert (Eo1 : eo (snd xe) = eo e) by (rewrite Ee; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity).
      assert (Rsk : forall i, i < n0 -> rslot g0_ + i < c) by (intros i Li; unfold c; lia).
      assert (Rcw : forall i, i < n0 -> rslot g0_ + i <> cw).
      { intros i Li Q. apply (Rn Li). unfold objs. apply in_or_app. left. rewrite Q. apply alook_some_in in Vc. apply in_map_iff. exists (a,cw). auto. }
      pose proof Msf as (So & _ & _ & Sl & _ & Sn & _).
      assert (Rl2 : Rel (tr ++ l0) (vm g0_) (rslot g0_) gh1 (snd xe) s0).
      { apply (@rel_gen tr (tr ++ l0) (vm g0_) (rslot g0_) gh gh1 e (snd xe) sg s0 Rl Tb' G Tgc Tgco).
        - intros u x y Hu Mx. destruct (Ev1 _ _ Hu) as (Hu0 & N). { intros ->. discriminate Mx. }
          split; [exact Hu0|]. split; [rewrite Tgv; reflexivity|]. intros c0 Vc0. apply Keep; [exact (Lv _ _ Vc0)|exact (Other _ _ N Vc0)].
        - intros o ob q0 x y Ho Al Hq My. rewrite So in Ho. destruct (rl_cell Rl _ _ Ho Al Hq My) as (_ & _ & Rg). split; [|split].
          + apply Mem; [intro Q; injection Q as Q _; unfold oobj, vobj in Q; lia|]. intros _ Q. injection Q as Q _. unfold oobj, vobj in Q. lia.
          + apply Mk. cbn [fst]. unfold oobj. rewrite Nat.even_mul. reflexivity.
          + exact (@image_app tr l0 gh _ Tb Rg).
        - intros xs i x y Hx Hn Mx. rewrite Er1 in Hx. split; [exact Hx|]. split; [exact Tgr|].
          assert (Li : i < n0). { specialize (Len0 _ Hx). assert (i < length xs) by (apply nth_error_Some; congruence). lia. }
          apply Keep; [exact (Rsk _ Li)|intros _; exact (Rcw _ Li)].
        - apply (@origs_same tr l0 gh gh1 e (snd xe) sg s0 Tb (proj1 G) (rl_org Rl)); auto; try lia.
          + exact (Ot _ (og_tok (rl_org Rl))).
          + intros o q0. unfold OriginGhost.corig. rewrite Tgco. reflexivity.
        - apply sub_same. exact So. }
      assert (Kp2 : Kept (tr ++ l0) gh1 K).
      { intros q0 k0 I. destruct (Aw _ _ I) as (c0 & -> & Lc & No & _). apply (holds_grows G); [|exact (Kp _ _ I)]. apply Keep; [unfold c; lia|].
        intros _ Q. apply No. rewrite Q. unfold objs. apply in_or_app. left. apply alook_some_in in Vc. apply in_map_iff. exists (a,cw). auto. }
      assert (Kx2 : KXs (vm g0_) (snd xe) (tr ++ l0)).
      { intros u k1 l1 lam1 f1 c0 w Kk Hu Vc0 Lw. destruct (Ev1 _ _ Hu) as (Hu0 & N); [discriminate|].
        rewrite (Keep c0 (Lv _ _ Vc0) (Other _ _ N Vc0)) in Lw. rewrite wide_app; [exact (Kx _ _ _ _ _ _ _ Kk Hu0 Vc0 Lw)|].
        exact (proj1 (mem_tok _ _ _ _ Lw)). }
      assert (Bd2 : Bnd (aset M (fst q) (conv tk (VRef sk l lam f0))) (aset acc (fst q) c) (match t with Some i => aset gp (fst q) i | None => gp end)
                      (S c) (tr ++ l0) gh1).
      { destruct Bd as [B1_ B2_]. split.
        - intros p c0 H. rewrite alook_aset_ in H. destruct (Nat.eqb_spec (fst q) p); [injection H as <-; lia|]. pose proof (B1_ _ _ H). unfold c. lia.
        - intros p x y Hp Mx. rewrite alook_aset_ in Hp. rewrite alook_aset_. destruct (Nat.eqb_spec (fst q) p) as [<-|N].
          + injection Hp as <-. exists c. split; [reflexivity|]. destruct (New _ Mx) as (k & -> & Rk & Lk).
            exists k. rewrite alook_aset_, Nat.eqb_refl. auto.
          + destruct (B2_ _ _ _ Hp Mx) as (c0 & Ac & Hd). exists c0. split; [exact Ac|].
            assert (Gq : alook (match t with Some i => aset gp (fst q) i | None => gp end) p = alook gp p).
            { destruct t; [|reflexivity]. rewrite alook_aset_. destruct (Nat.eqb_spec (fst q) p); [contradiction|reflexivity]. }
            rewrite Gq. apply (holds_grows G); [|exact Hd]. apply Keep; [exact (B1_ _ _ Ac)|].
            intros _ Q. pose proof (Lo _ _ Ac). pose proof (Vlt _ Vc). lia. }
      assert (Lo2 : forall p c0, alook (aset acc (fst q) c) p = Some c0 -> nv g0_ <= c0).
      { intros p c0 H. rewrite alook_aset_ in H. destruct (Nat.eqb (fst q) p); [injection H as <-; exact Nv|exact (Lo _ _ H)]. }
      assert (Ky2 : forall u, In u (map fst (ev (snd xe))) -> In u (map fst (vm g0_))).
      { intros u I. rewrite Ee in I. match type of I with context [if ?c then _ else _] => destruct c end; [|exact (Ky _ I)]. cbn [ev] in I. apply keys_aset_in in I as [->|I]; [exact Ia|exact (Ky _ I)]. }
      destruct (RunKinds.rdargs args ps (snd xe) s0) as [[yr|] s2] eqn:Rr; unfold mret in Rd; injection Rd as <- <-.
      + pose proof (IH ps (snd xe) s0 gh1 bad n (match t with Some i => aset gp (fst q) i | None => gp end) (aset acc (fst q) c) g2 (tr ++ l0)
                      (aset M (fst q) (conv tk (VRef sk l lam f0))) (Some yr) s2 Ln B2 C2 V Vs Rs ltac:(change (nv g2) with (S (nv g)); lia)
                      Rl2 Kp2 Kx2 Bd2 Lo2 Ky2 Rr (fun xs Q => Len0 xs (eq_trans (eq_sym Er1) Q))) as Z.
        destruct (OriginGhost.iargs fr cn args ps (OriginGhost.mkI (snd xe) s0 gh1 bad true n) (match t with Some i => aset gp (fst q) i | None => gp end))
          as [[vs J1] gp'] eqn:Ia_.
        destruct Z as (Z1 & Z2 & Z3 & Z4 & g3 & pm & tr' & T3 & B3 & C3 & V3 & Vs3 & Rs3 & Nv3 & Rl3 & Kp3 & Bd3 & Lo3 & Er3).
        cbn [fst snd]. split; [rewrite Ex, Z1; reflexivity|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
        exists g3, pm, (l0 ++ tr'). rewrite app_assoc. split; [rewrite T; exact T3|]. split; [exact B3|]. split; [exact C3|]. split; [exact V3|].
        split; [exact Vs3|]. split; [exact Rs3|]. split; [change (nv g2) with (S (nv g)) in Nv3; lia|]. split; [exact Rl3|]. split; [exact Kp3|].
        split; [|split; [exact Lo3|rewrite Er3; exact Er1]].
        rewrite Ex. exact Bd3.
      + pose proof (IH ps (snd xe) s0 gh1 bad n (match t with Some i => aset gp (fst q) i | None => gp end) (aset acc (fst q) c) g2 (tr ++ l0)
                      (aset M (fst q) (conv tk (VRef sk l lam f0))) None s2 Ln B2 C2 V Vs Rs ltac:(change (nv g2) with (S (nv g)); lia)
                      Rl2 Kp2 Kx2 Bd2 Lo2 Ky2 Rr (fun xs Q => Len0 xs (eq_trans (eq_sym Er1) Q))) as Z.
        destruct (OriginGhost.iargs fr cn args ps (OriginGhost.mkI (snd xe) s0 gh1 bad true n) (match t with Some i => aset gp (fst q) i | None => gp end))
          as [[vs J1] gp'] eqn:Ia_. exact Z.
  Qed.
End Args.

(* ====================== the run keeps the literals' object and the global object ====================== *)
Definition glit (s:Sem.st) : nat * nat := (gid s, litid s).
Definition lm {A} (m:M A) : Prop := forall s r s', m s = (r, s') -> glit s' = glit s.
Lemma lm_ret : forall A (x:A), lm (mret x). Proof. intros A x s r s' H. injection H as _ <-. reflexivity. Qed.
Lemma lm_abort : forall A, lm (@mabort A). Proof. intros A s r s' H. injection H as _ <-. reflexivity. Qed.
Lemma lm_bind : forall A B (m:M A) (k:A -> M B), lm m -> (forall x, lm (k x)) -> lm (mbind m k).
Proof. intros A B m k Hm Hk s r s' H. unfold mbind in H. destruct (m s) as [[x|] s1] eqn:Q.
  - rewrite (Hk _ _ _ _ H). exact (Hm _ _ _ Q).
  - injection H as _ <-. exact (Hm _ _ _ Q). Qed.
End WithTable.
Ltac lm1 := let s := fresh "s" in let r := fresh "r" in let s' := fresh "s'" in let H := fresh "H" in
  intros s r s' H; cbv beta iota delta [mret mabort mmod tick add_use add_write newlease mbind set_objt set_prem deadderef mget] in H.
Section WithTable.
Context {TB:Table}.
Lemma lm_tick : lm tick. Proof. intros s r s' H. unfold tick in H. injection H as _ <-. reflexivity. Qed.
Lemma lm_mmod : forall f, (forall s, glit (f s) = glit s) -> lm (mmod f).
Proof. intros f Hf s r s' H. unfold mmod in H. injection H as _ <-. apply Hf. Qed.
Lemma lm_add_write : forall a b c d, lm (add_write a b c d). Proof. intros. apply lm_mmod. intro. reflexivity. Qed.
Lemma lm_add_use : forall a b c, lm (add_use a b c). Proof. intros. apply lm_mmod. intro. reflexivity. Qed.
Lemma lm_set_prem : lm set_prem. Proof. apply lm_mmod. intro. reflexivity. Qed.
Lemma lm_mget : lm mget. Proof. intros s r s' H. unfold mget in H. injection H as _ <-. reflexivity. Qed.
Lemma lm_getobj : forall i, lm (getobj i).
Proof. intros i s r s' H. unfold getobj in H. destruct (alook (objt s) i); injection H as _ <-; reflexivity. Qed.
Lemma lm_modobj : forall i f, lm (modobj i f).
Proof. intros i f s r s' H. unfold modobj in H. destruct (alook (objt s) i); injection H as _ <-; reflexivity. Qed.
Lemma lm_mkobj : forall b t, lm (mkobj b t). Proof. intros b t s r s' H. unfold mkobj in H. injection H as _ <-. reflexivity. Qed.
Lemma lm_freshM : lm freshM. Proof. intros s r s' H. unfold freshM in H. injection H as _ <-. reflexivity. Qed.
Lemma lm_choose : forall n, lm (choose n). Proof. intros n s r s' H. unfold choose in H. destruct (Sem.ch s); injection H as _ <-; reflexivity. Qed.
Lemma lm_any_place : forall l, lm (any_place l). Proof. intros l s r s' H. made H. injection H as _ <-. reflexivity. Qed.
Lemma lm_choose_any : lm choose_any. Proof. intros s r s' H. made H. injection H as _ <-. reflexivity. Qed.
Lemma lm_deadderef : forall A, lm (@deadderef A). Proof. intros A s r s' H. unfold deadderef in H. injection H as _ <-. reflexivity. Qed.
Lemma lm_newlease : forall l f, lm (newlease l f).
Proof. intros l f. unfold newlease. apply lm_bind; [apply lm_tick|]. intros b s r s' H. injection H as _ <-. reflexivity. Qed.
End WithTable.
Ltac lms := repeat first
  [ apply lm_any_place | apply lm_choose_any | apply lm_ret | apply lm_abort | apply lm_tick | apply lm_add_write | apply lm_add_use | apply lm_set_prem | apply lm_mget
  | apply lm_getobj | apply lm_modobj | apply lm_mkobj | apply lm_freshM | apply lm_choose | apply lm_deadderef | apply lm_newlease
  | (apply lm_bind; [|intro]) | assumption
  | match goal with |- lm (match ?y with _ => _ end) => destruct y end ].
Section WithTable.
Context {TB:Table}.
Lemma lm_rd : forall e v b, lm (rd e v b). Proof. intros. unfold rd. lms. Qed.
Lemma lm_rdt : forall e v t, lm (rdt e v t). Proof. intros. unfold rdt. lms. Qed.
Lemma lm_define : forall e v x, lm (define e v x). Proof. intros. unfold define. lms. Qed.
Lemma lm_thru : forall q p, lm (thru q p). Proof. intros. unfold thru. lms. Qed.
Lemma lm_elems : forall p, lm (elems p).
Proof. induction p as [|f r IH]; cbn [elems]; lms. Qed.
Lemma lm_elems_pl : forall pl, lm (elems_pl pl).
Proof. induction pl as [o p|v p|c IH p]; cbn [elems_pl]; lms; apply lm_elems. Qed.
Lemma lm_res_old : forall e pl, lm (res_old e pl).
Proof. intros e. induction pl as [o p|v p|c IH p]; cbn [res_old]; lms; first [apply lm_rd|apply lm_thru]. Qed.
Lemma lm_res : forall e pl, lm (res e pl).
Proof. intros. unfold res. apply lm_bind; [apply lm_elems_pl|intro; apply lm_res_old]. Qed.
Lemma lm_kills : forall (l:list (nat*nat)) u, lm (mfold (fun po (_:unit) => kill (snd po)) l u).
Proof. induction l as [|a r IH]; intro u; cbn [mfold]; [apply lm_ret|]. apply lm_bind; [unfold kill; apply lm_modobj|intro; apply IH]. Qed.
Lemma lm_unbinds : forall (l:list dent) (e0:env), lm (mfold (fun d e => match alook (eo e) (dn d) with
    | Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) l e0).
Proof. induction l as [|d r IH]; intro e0; cbn [mfold]; [apply lm_ret|]. apply lm_bind; [|intro; apply IH].
  destruct (alook (eo e0) (dn d)); [|apply lm_ret]. apply lm_bind; [unfold kill; apply lm_modobj|intro; apply lm_ret]. Qed.
Lemma lm_kill_decl : forall e n, lm (kill_decl e n).
Proof. intros e n. unfold kill_decl. apply lm_bind; [apply lm_unbinds|intro; apply lm_ret]. Qed.
Lemma lm_rdargs : forall l ps e, lm (RunKinds.rdargs l ps e).
Proof. induction l as [|a l IHl]; intros ps e; [apply lm_ret|]. apply lm_bind; [apply lm_rdt|]. intro xe. apply lm_bind; [apply IHl|intro; apply lm_ret]. Qed.
Lemma lm_rdrets : forall vs e i, lm (rdrets e i vs).
Proof. induction vs as [|v r IH]; intros e i; cbn [rdrets]; [apply lm_ret|]. apply lm_bind; [apply lm_rdt|]. intro xe. apply lm_bind; [apply IH|intro; apply lm_ret]. Qed.
Lemma lm_recvs : forall xs vals e, lm (recvs e xs vals).
Proof. induction xs as [|x r IH]; intros vals e; cbn [recvs]; [apply lm_ret|]. destruct vals as [|y rr]; [apply lm_ret|]. apply lm_bind; [apply lm_define|intro; apply IH]. Qed.
Lemma lm_exec : forall P f x e, lm (exec_s P f x e).
Proof. intros P. induction f as [|f IH]; intros x e; [apply lm_abort|]. cbn [exec_s].
  set (go := fix go (l:list stmt) (e0:env) {struct l} : M env :=
      match l with [] => mret e0 | s::r => e' <- exec_s P f s e0 ;; if retstop s e' then mret e' else go r e' end).
  assert (Go : forall l e0, lm (go l e0)).
  { induction l as [|y l IHl]; intro e0; cbn [go]; [apply lm_ret|]. apply lm_bind; [apply IH|]. intro e'. destruct (retstop y e'); [apply lm_ret|apply IHl]. }
  destruct x; unfold store_cell, del_cell, bump_mng, kill, raw_loc_.
  all: repeat (lms; first [apply lm_elems_pl|apply lm_res_old|apply lm_res|apply lm_rd|apply lm_rdt|apply lm_define|apply lm_thru|apply lm_unbinds|apply lm_kill_decl|apply lm_kills|apply lm_rdrets|apply lm_recvs|apply lm_rdargs|apply lm_elems|apply Go|apply IH|idtac]); lms.
  all: try apply lm_rdargs. Qed.

(* ====================== the call ====================== *)
Definition names_ok (P:prog) : Prop := forall g h, find_fn P g = Some h -> NoDup (map fst (params h)) /\ NoDup (Resolve.dnums (SBlk (body h)))
  /\ (forall v, In v (Resolve.dnums (SBlk (body h))) -> ~ In v (map fst (params h))).

Lemma kills_sub : forall (l:list (nat*nat)) s u s', mfold (fun po (_:unit) => kill (snd po)) l tt s = (Some u, s') ->
  sub_heap s s' /\ litid s' = litid s /\ nid s' = nid s /\
  (forall oid ob, In oid (map snd l) -> alook (objt s') oid = Some ob -> alive ob = false).
Proof. induction l as [|[a o] l IH]; intros s u s' H; cbn [mfold] in H.
  - unfold mret in H. injection H as _ <-. split; [apply sub_same; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros oid ob [].
  - unfold mbind in H. cbn [snd] in H. destruct (kill o s) as [[[]|] s1] eqn:Kl; [|discriminate H].
    unfold kill in Kl. destruct (sub_mod _ _ _ Kl) as (Sb & L & N). { intros ob q x _ A _. discriminate A. }
    destruct (IH _ _ _ H) as (Sb2 & L2 & N2 & D). split; [exact (sub_trans Sb Sb2)|]. split; [congruence|]. split; [congruence|].
    intros oid ob I Ho. cbn [map snd] in I. destruct I as [<-|I]; [|exact (D _ _ I Ho)].
    destruct (alive ob) eqn:Al; [|reflexivity]. exfalso.
    (* a dead object stays dead under further kills *)
    assert (Dead : forall (l0:list (nat*nat)) s0 u0 s2, mfold (fun po (_:unit) => kill (snd po)) l0 tt s0 = (Some u0, s2) ->
              (forall ob0, alook (objt s0) o = Some ob0 -> alive ob0 = false) -> forall ob0, alook (objt s2) o = Some ob0 -> alive ob0 = false).
    { induction l0 as [|[a0 o0] l0 IH0]; intros s0 u0 s2 H0 Dd ob0 Ho0; cbn [mfold] in H0.
      - unfold mret in H0. injection H0 as _ <-. exact (Dd _ Ho0).
      - unfold mbind in H0. cbn [snd] in H0. destruct (kill o0 s0) as [[[]|] s3] eqn:K0; [|discriminate H0].
        apply (IH0 _ _ _ H0); [|exact Ho0]. intros ob1 Ho1. unfold kill, modobj in K0. destruct (alook (objt s0) o0) as [ob2|] eqn:E2; [|discriminate K0].
        injection K0 as <-. cbn [objt] in Ho1. rewrite alook_aset_ in Ho1. destruct (Nat.eqb_spec o0 o) as [->|Nq]; [injection Ho1 as <-; reflexivity|exact (Dd _ Ho1)]. }
    assert (X : alive ob = false). { apply (Dead _ _ _ _ H); [|exact Ho]. intros ob0 Ho0. unfold modobj in Kl. destruct (alook (objt s) o) as [ob1|]; [|discriminate Kl].
      injection Kl as <-. cbn [objt] in Ho0. rewrite alook_aset_, Nat.eqb_refl in Ho0. injection Ho0 as <-. reflexivity. }
    rewrite X in Al. discriminate Al. Qed.

(** the holders of the caller while the callee runs *)
Definition held_vars (vm_:list (nat*nat)) (gv:list (nat*nat)) (e:env) : list (Trace.place * nat) :=
  flat_map (fun ux => match OriginGhost.managedv (snd ux), alook vm_ (fst ux), alook gv (fst ux) with
                      | Some _, Some c, Some k => [((vobj c, @nil nat), k)] | _, _, _ => [] end) (ev e).
Definition held_res (rs:nat) (gr:list (option nat)) (e:env) : list (Trace.place * nat) :=
  match eret e with
  | Some xs => flat_map (fun p => match OriginGhost.managedv (snd p), nth (fst p) gr None with Some _, Some k => [((vobj (rs + fst p), @nil nat), k)] | _, _ => [] end)
                 (combine (seq 0 (length xs)) xs)
  | None => [] end.
Lemma in_enum_nth : forall (A:Type) (l:list A) k i x, In (i,x) (combine (seq k (length l)) l) -> k <= i /\ nth_error l (i - k) = Some x.
Proof. intros A. induction l as [|a r IH]; intros k i x H; [destruct H|]. cbn [length seq combine] in H. destruct H as [H|H].
  - injection H as <- <-. rewrite Nat.sub_diag. auto.
  - destruct (IH _ _ _ H) as [L N]. split; [lia|]. replace (i - k) with (S (i - S k)) by lia. exact N. Qed.
Lemma in_held_res : forall rs gr e q k, In (q,k) (held_res rs gr e) ->
  exists xs i x y, eret e = Some xs /\ nth_error xs i = Some x /\ OriginGhost.managedv x = Some y /\ q = (vobj (rs + i), []) /\ nth i gr None = Some k.
Proof. intros rs gr e q k I. unfold held_res in I. destruct (eret e) as [xs|] eqn:Er; [|destruct I]. apply in_flat_map in I as ([i x] & Ix & I). cbn [fst snd] in I.
  destruct (in_enum_nth _ _ _ _ Ix) as [_ N]. rewrite Nat.sub_0_r in N. destruct (OriginGhost.managedv x) as [y|] eqn:M; [|destruct I].
  destruct (nth i gr None) as [k0|] eqn:G; [|destruct I]. destruct I as [I|[]]. injection I as <- <-. exists xs, i, x, y. auto. Qed.
Lemma held_res_in : forall rs gr e xs i x y k, eret e = Some xs -> nth_error xs i = Some x -> OriginGhost.managedv x = Some y -> nth i gr None = Some k ->
  In ((vobj (rs + i), []), k) (held_res rs gr e).
Proof. intros rs gr e xs i x y k Er N M G. unfold held_res. rewrite Er. apply in_flat_map. exists (i,x). cbn [fst snd]. rewrite M, G. split; [|left; reflexivity].
  assert (H : forall (l:list val) a j z, nth_error l j = Some z -> In (a + j, z) (combine (seq a (length l)) l)).
  { induction l as [|v r IH]; intros a [|j] z Q; try discriminate Q; cbn [nth_error length seq combine] in *; [injection Q as <-; left; rewrite Nat.add_0_r; reflexivity|].
    right. rewrite Nat.add_succ_r. exact (IH (S a) j z Q). }
  exact (H xs 0 i x N). Qed.

Lemma call_keep : forall tr vm_ rs gh e s K, Rel tr vm_ rs gh e s -> Kept tr gh K -> NoDup (map fst (ev e)) ->
  Kept tr gh (K ++ held_vars vm_ (OriginGhost.gv gh) e ++ held_res rs (OriginGhost.gr gh) e).
Proof. intros tr vm_ rs gh e s K Rl Kp Nd q k I. apply in_app_or in I as [I|I]; [exact (Kp _ _ I)|]. apply in_app_or in I as [I|I].
  - unfold held_vars in I. apply in_flat_map in I as ([u x] & Ix & I). cbn [fst snd] in I.
    destruct (OriginGhost.managedv x) as [y|] eqn:M; [|destruct I]. destruct (alook vm_ u) as [c|] eqn:Vc; [|destruct I].
    destruct (alook (OriginGhost.gv gh) u) as [k0|] eqn:Gv; [|destruct I]. destruct I as [I|[]]. injection I as <- <-.
    assert (A : alook (ev e) u = Some x).
    { clear - Ix Nd. induction (ev e) as [|[a b] l IH]; [destruct Ix|]. cbn [map fst] in Nd. inversion Nd as [|? ? Na Nr]; subst. cbn [alook].
      destruct Ix as [Ix|Ix]; [injection Ix as -> ->; rewrite Nat.eqb_refl; reflexivity|].
      destruct (Nat.eqb_spec a u) as [->|N]; [exfalso; apply Na; apply in_map_iff; exists (u,x); auto|exact (IH Nr Ix)]. }
    destruct (rl_var Rl _ A M) as (c' & Vc' & H). assert (c' = c) by congruence. subst c'. rewrite Gv in H. exact H.
  - destruct (in_held_res _ _ _ _ _ I) as (xs & i & x & y & Er & Ni & M & -> & G).
    pose proof (rl_res Rl i Er Ni M) as H. rewrite G in H. exact H. Qed.

Lemma tgo_lit : forall P f l e g s r s' g', tgo P f l e g s = ((r,s'),g') -> litid s' = litid s.
Proof. intros P f. induction l as [|x l IH]; intros e g s r s' g' H; cbn [tgo] in H; [injection H as _ <- _; reflexivity|].
  pose proof (texec_exec P f x e g s) as Ex. destruct (texec P f x e g s) as [[[e1|] s1] g1] eqn:T; cbn [fst] in Ex; symmetry in Ex;
    pose proof (f_equal snd (@lm_exec P f x e s _ _ Ex)) as L1; cbn [snd glit] in L1.
  - destruct (retstop x e1); [injection H as _ <- _; exact L1|]. rewrite (IH _ _ _ _ _ _ H). exact L1.
  - injection H as _ <- _. exact L1. Qed.

(** ... and they give the caller's relation back *)
Lemma call_back : forall tr tr' vm_ rs gh gh2 e s s0 K,
  Rel tr vm_ rs gh e s0 -> Tab tr' gh2 ->
  (forall o ob q x y, alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some y ->
     holds tr' gh2 (oobj o, q) (OriginGhost.ctok gh2 o q) /\ image tr' (OriginGhost.corig gh2 o q) = mlook (marks (books_of tr')) (oobj o, q) /\
     (forall j, OriginGhost.corig gh2 o q = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn gh2)) ->
  Kept tr' gh2 (K ++ held_vars vm_ (OriginGhost.gv gh) e ++ held_res rs (OriginGhost.gr gh) e) ->
  Origs tr' (OriginGhost.gback gh gh2) e s ->
  Rel tr' vm_ rs (OriginGhost.gback gh gh2) e s /\ Kept tr' (OriginGhost.gback gh gh2) K.
Proof.
  intros tr tr' vm_ rs gh gh2 e s s0 K Rl Tb Cl Kp Og.
  assert (H : forall q t, holds tr' gh2 q t -> holds tr' (OriginGhost.gback gh gh2) q t).
  { intros q t (k & -> & Rk & Lk). exists k. auto. }
  split.
  - constructor.
    + apply (tab_gkeep (g:=gh2)); [split; reflexivity|exact Tb].
    + intros u x y Hu M. destruct (rl_var Rl _ Hu M) as (c & Vc & Hd). exists c. split; [exact Vc|].
      destruct Hd as (k & Q & _). change (OriginGhost.gv (OriginGhost.gback gh gh2)) with (OriginGhost.gv gh). rewrite Q. apply H. apply Kp.
      apply in_or_app. right. apply in_or_app. left. unfold held_vars. apply in_flat_map. exists (u,x).
      split; [apply alook_some_in; exact Hu|]. cbn [fst snd]. rewrite M, Vc, Q. left. reflexivity.
    + intros o ob q x y Ho Al Hq M. destruct (Cl _ _ _ _ _ Ho Al Hq M) as (Hd & Im & Rg). split; [apply H; exact Hd|]. split; [exact Im|exact Rg].
    + exact Og.
    + intros xs i x y Hx Ni M. destruct (rl_res Rl i Hx Ni M) as (k & Q & _). change (OriginGhost.gr (OriginGhost.gback gh gh2)) with (OriginGhost.gr gh). rewrite Q. apply H. apply Kp.
      apply in_or_app. right. apply in_or_app. right. exact (held_res_in _ _ _ _ Hx Ni M Q).
  - intros q k I. apply H. apply Kp. apply in_or_app. left. exact I. Qed.

Lemma iargs_bad : forall fr cn args ps J gp, OriginGhost.ibad (snd (fst (OriginGhost.iargs fr cn args ps J gp))) = OriginGhost.ibad J.
Proof. intros fr cn. induction args as [|a args IH]; intros ps J gp; [reflexivity|]. destruct ps as [|q ps]; [reflexivity|]. cbn [OriginGhost.iargs].
  destruct (rdt (OriginGhost.ie J) a (tkind (Some (snd q))) (OriginGhost.is_ J)) as [[xe|] s]; [|reflexivity].
  destruct (OriginGhost.pass _ _ _ _ _ _) as [g t].
  match goal with |- context [OriginGhost.iargs fr cn args ps ?J0 ?g0] => specialize (IH ps J0 g0); destruct (OriginGhost.iargs fr cn args ps J0 g0) as [[vs J'] gp'] end.
  exact IH. Qed.
Lemma vle_rdargs : forall args ps e s r s', RunKinds.rdargs args ps e s = (Some r, s') -> OriginInvRun.vle e (snd r).
Proof. induction args as [|a args IH]; intros ps e s r s' H; cbn [RunKinds.rdargs] in H.
  - unfold mret in H. injection H as <- _. apply OriginInvRun.vle_refl.
  - unfold mbind in H. destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] s1] eqn:R; [|discriminate H].
    destruct (RunKinds.rdargs args (tl ps) (snd xe) s1) as [[yr|] s2] eqn:Rr; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
    exact (OriginInvRun.vle_trans (OriginInvRun.vle_rdt _ _ _ _ R) (IH _ _ _ _ _ Rr)). Qed.
Lemma keys_alook : forall (A:Type) (l:list (nat*A)) u x, NoDup (map fst l) -> In (u,x) l -> alook l u = Some x.
Proof. induction l as [|[a y] r IH]; intros u x N I; [destruct I|]. cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst. cbn [alook].
  destruct I as [I|I]; [injection I as -> ->; rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb_spec a u) as [->|Nq]; [exfalso; apply Na; apply in_map_iff; exists (u,x); auto|exact (IH _ _ Nr I)]. Qed.

Lemma iexec_call : forall P chk f fr base cn R d v gn args J,
  OriginGhost.iexec P chk (S f) fr base cn R (S d) (SCall v gn args) J =
  if negb (OriginGhost.iok J) then J else
  match find_fn P gn with
  | None => OriginGhost.istop J
  | Some callee =>
      let '(vs, J1, gp) := OriginGhost.iargs fr cn args (params callee) J [] in
      if negb (OriginGhost.iok J1) then J1 else
      let e1 := OriginGhost.ie J1 in let gc_ := OriginGhost.ig J1 in
      let ne0 := mkEnv (bind_params (combine (params callee) vs) []) [] [] None (frame_ti P callee) (ret callee) in
      let fr' := S base in let R' := Rule.V (HRes fr cn) 0 in
      let J2 := igo P chk f fr' R' d tt (body callee) fr' 1 (OriginGhost.imark chk fr' R' (OriginGhost.mkI ne0 (OriginGhost.is_ J1) (OriginGhost.genter gc_ gp) (OriginGhost.ibad J1) true (OriginGhost.isteps J1))) in
      if negb (OriginGhost.iok J2) then J2 else
      match mfold (fun po (_:unit) => kill (snd po)) (eo (OriginGhost.ie J2)) tt (OriginGhost.is_ J2) with
      | (Some _, s) =>
          let g2 := OriginGhost.ig J2 in let back := OriginGhost.gback gc_ g2 in
          match v with
          | [] => OriginGhost.imark chk fr R (OriginGhost.mkI e1 s back (OriginGhost.ibad J2) true (OriginGhost.isteps J2))
          | _ :: _ =>
              match eret (OriginGhost.ie J2) with
              | None => OriginGhost.istop (OriginGhost.mkI e1 s back (OriginGhost.ibad J2) true (OriginGhost.isteps J2))
              | Some rs =>
                  match OriginGhost.irecv fr (OriginGhost.gr g2) 0 v rs e1 s back with
                  | ((Some e2, s2), g3) => OriginGhost.imark chk fr R (OriginGhost.mkI e2 s2 g3 (OriginGhost.ibad J2) true (OriginGhost.isteps J2))
                  | ((None, s2), g3) => OriginGhost.istop (OriginGhost.mkI e1 s2 g3 (OriginGhost.ibad J2) true (OriginGhost.isteps J2)) end
              end
          end
      | (None, s) => OriginGhost.istop J2 end
  end.
Proof. reflexivity. Qed.

Lemma irecv_app : forall fr gs xs vals i e s g, GhostNodes.app_to g (snd (OriginGhost.irecv fr gs i xs vals e s g)).
Proof. intros fr gs. induction xs as [|x r IH]; intros vals i e s g; [apply GhostNodes.app_refl_; destruct vals; reflexivity|].
  destruct vals as [|y rr]; [apply GhostNodes.app_refl_; reflexivity|]. cbn [OriginGhost.irecv]. destruct (define e x y s) as [[e2|] s2]; [|apply GhostNodes.app_refl_; reflexivity].
  destruct (OriginGhost.pass g (nth i gs None) (vkind y) (vtk e x) (Rule.V (HVar fr x) 0) (clk s)) as [g3 t] eqn:Ps.
  apply (@GhostNodes.app_trans_ g (OriginGhost.setv x t g3)); [|apply IH]. exists (if OriginGhost.is_dec (vkind y) (vtk e x) then [Rule.V (HVar fr x) 0] else []).
  rewrite GhostNodes.tsl_setv. replace g3 with (fst (OriginGhost.pass g (nth i gs None) (vkind y) (vtk e x) (Rule.V (HVar fr x) 0) (clk s))) by (rewrite Ps; reflexivity).
  apply GhostNodes.tsl_pass. Qed.
Lemma recvs_eret : forall xs vals e s e2 s2, recvs e xs vals s = (Some e2, s2) -> eret e2 = eret e.
Proof. induction xs as [|x r IH]; intros vals e s e2 s2 H; [cbn [recvs] in H; unfold mret in H; injection H as <- _; reflexivity|].
  destruct vals as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as <- _; reflexivity|]. unfold mbind in H.
  destruct (define e x y s) as [[e3|] s3] eqn:Df; [|discriminate H]. destruct (define_spec _ _ _ _ _ _ Df) as [-> _]. rewrite (IH _ _ _ _ _ H). reflexivity. Qed.
Lemma tgo_ert : forall P f l e g s ne s' g', tgo P f l e g s = ((Some ne,s'),g') -> ert ne = ert e.
Proof. intros P f. induction l as [|x l IH]; intros e g s ne s' g' H; cbn [tgo] in H; [injection H as <- _ _; reflexivity|].
  pose proof (texec_exec P f x e g s) as Ex. destruct (texec P f x e g s) as [[[e1|] s1] g1]; cbn [fst] in Ex; [|discriminate H]. symmetry in Ex.
  apply TypedStmts.ert_exec in Ex. destruct (retstop x e1); [injection H as <- _ _; exact Ex|]. rewrite (IH _ _ _ _ _ _ H). exact Ex. Qed.
Lemma in_combine_len : forall (A B:Type) (l:list A) (l':list B) x, length l <= length l' -> In x l -> exists y, In (x,y) (combine l l').
Proof. intros A B. induction l as [|a l IH]; intros [|b l'] x L I; cbn [length] in L; try (destruct I; fail); try lia.
  destruct I as [->|I]; [exists b; left; reflexivity|]. destruct (IH l' x ltac:(lia) I) as (y & H). exists y. right. exact H. Qed.
Lemma hres_in : forall xs rs i j y, nth_error xs j = Some y -> In (rplace rs (i + j), y) (hres rs i xs).
Proof. induction xs as [|x r IH]; intros rs i [|j] y H; try discriminate H; cbn [nth_error hres] in *.
  - injection H as <-. rewrite Nat.add_0_r. left. reflexivity.
  - right. replace (i + S j) with (S i + j) by lia. exact (IH _ _ _ _ H). Qed.

(** entering a callee, after its arguments are passed: what the walk of its body starts from.  [gc_]: the ghost state after the arguments, [gp]: the
    ghost tokens of the parameters *)
Lemma callee_entry : forall P, prog_ok P -> facts P -> names_ok P ->
  forall gn h args g tr e sg O H Ot I rt ae s1 g1 pm tr1 K gc_ gp,
  find_fn P gn = Some h -> length args = length (params h) ->
  forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args (params h)) = true ->
  Wr g tr e sg O -> Alv tr sg e H -> TyE Ot I rt e -> TyH Ot sg -> TY g -> Away g K ->
  RunKinds.rdargs args (params h) e sg = (Some ae, s1) -> targs args (params h) e g sg [] = (g1, pm) -> books g1 (tr ++ tr1) ->
  Rel (tr ++ tr1) (vm g) (rslot g) gc_ (snd ae) s1 -> Kept (tr ++ tr1) gc_ K ->
  Bnd (bind_params (combine (params h) (fst ae)) []) pm gp (nv g1) (tr ++ tr1) gc_ ->
  eret (snd ae) = eret e ->
  let e1 := snd ae in
  let nb := Nat.max 1 (length (ret_tys (ret h))) in
  let gin := set_stk (mkG (evs g1) pm [] (nb + nv g1) (nv g1) (bks g1)) ((e1, frame_of g) :: stk (bks g)) in
  let en := mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti P h) (ret h) in
  let Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O in
  let H' := eids e (decl e) ++ H in
  let gh0 := OriginGhost.genter gc_ gp in
  let K' := K ++ held_vars (vm g) (OriginGhost.gv gc_) e1 ++ held_res (rslot g) (OriginGhost.gr gc_) e1 in
  Forall (body_ok P (infer P h) (ret h)) (body h) /\ TyE Ot (infer P h) (ret h) en /\ TyH Ot s1 /\ disj (infer P h) /\
  Wr gin (tr ++ tr1) en s1 Oc /\ Frc (infer P h) en gin /\ TY gin /\ Alv (tr ++ tr1) s1 en H' /\
  OriginInvRun.Sc (map fst (params h)) en /\ OriginInvRun.ahead (map fst (params h)) en (flat_map Resolve.dnums (body h)) /\
  NoDup (flat_map Resolve.dnums (body h)) /\ Rel (tr ++ tr1) pm (nv g1) gh0 en s1 /\ Kept (tr ++ tr1) gh0 K' /\ Away gin K' /\
  objs gin = map snd pm /\ (forall c, In c (map snd pm) -> nv g <= c) /\
  (forall q k, In (q,k) K' -> exists c, q = (vobj c, []) /\ c < nv g) /\
  TyE Ot I rt e1 /\ (forall v, In v (map fst (ev e1)) -> In v (map fst (ev e))) /\ decl e1 = decl e /\ NoDup (map fst (params h)).
Proof.
  intros P Po Fx Na gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm tr1 K gc_ gp Fg Ln Wa Wr0 Av E Hp Ty Aw Rd Tg B1 Rl1 Kp1 Bd1 Er1.
  cbv zeta. pose proof Wr0 as [W0 S0].
  assert (Old0 : forall u c, alook (vm g) u = Some c -> c < nv g).
  { intros u c A. apply (w_lt _ _ _ _ _ _ W0). unfold objs. apply in_or_app. left. apply alook_some_in in A. apply in_map_iff. exists (u,c). auto. }
  destruct (@callee_walk _ P Po Fx gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm Fg Ln Wa Wr0 Av E Hp Rd Tg)
    as (tr1' & B1' & Wcin & Fin & Tyin & Avc & Fb & En & Hp1 & Djc & Obin & Pmk & Nv1 & Sp1 & E1 & K1 & D1 & _).
  assert (tr1' = tr1) as -> by (apply (app_inv_head tr); exact (eq_trans (eq_sym (proj1 B1')) (proj1 B1))).
  specialize (Tyin Ty). destruct (Na _ _ Fg) as (Npar & Ndn & Disj_).
  set (e1 := snd ae) in *. set (nv0 := bind_params (combine (params h) (fst ae)) []) in *.
  set (rs := nv g1) in *. set (nb := Nat.max 1 (length (ret_tys (ret h)))) in *.
  set (gin := set_stk (mkG (evs g1) pm [] (nb + rs) rs (bks g1)) ((e1, frame_of g) :: stk (bks g))) in *.
  set (en := mkEnv nv0 [] [] None (frame_ti P h) (ret h)) in *.
  set (Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O) in *.
  set (H' := eids e (decl e) ++ Hh) in *.
  (* the entry of the callee *)
  set (gh0 := OriginGhost.genter gc_ gp).
  assert (Rlc : Rel (tr ++ tr1) pm rs gh0 en s1).
  { destruct Rl1 as [Tb1 _ Rc1 [Ot1 Oc1 Ol1 _] _]. constructor.
    - apply (tab_gkeep (g:=gc_)); [split; reflexivity|exact Tb1].
    - intros u x y Hu M. cbn [en ev] in Hu. destruct Bd1 as [_ Bv]. exact (Bv _ _ _ Hu M).
    - exact Rc1.
    - constructor; [exact Ot1|exact Oc1|exact Ol1|intros u oid []].
    - intros xs i x y Hx. discriminate Hx. }
  set (K' := K ++ held_vars (vm g) (OriginGhost.gv gc_) e1 ++ held_res (rslot g) (OriginGhost.gr gc_) e1).
  assert (Ne1 : NoDup (map fst (ev e1))) by exact (proj1 Sp1).
  assert (Kpc : Kept (tr ++ tr1) gh0 K') by exact (call_keep Rl1 Kp1 Ne1).
  assert (Kc : forall q k, In (q,k) K' -> exists c, q = (vobj c, []) /\ c < nv g).
  { intros q k I0. apply in_app_or in I0 as [I0|I0]; [destruct (Aw _ _ I0) as (c & Q & L & _); eauto|]. apply in_app_or in I0 as [I0|I0].
    - unfold held_vars in I0. apply in_flat_map in I0 as ([u x] & _ & I0). cbn [fst snd] in I0.
      destruct (OriginGhost.managedv x); [|destruct I0]. destruct (alook (vm g) u) as [c|] eqn:Vc; [|destruct I0].
      destruct (alook (OriginGhost.gv gc_) u); [|destruct I0]. destruct I0 as [I0|[]]. injection I0 as <- _. exists c. split; [reflexivity|exact (Old0 _ _ Vc)].
    - destruct (in_held_res _ _ _ _ _ I0) as (xs & i & x & y & Ex_ & Ni_ & _ & -> & _). eexists. split; [reflexivity|].
      rewrite Er1 in Ex_. pose proof (proj2 (rs_live _ _ _ S0 _ Ex_)) as Lx. pose proof (rs_lt _ _ _ S0) as Lt_.
      assert (i < length xs) by (apply nth_error_Some; congruence). lia. }
  assert (Awc : Away gin K').
  { intros q k I0. destruct (Kc _ _ I0) as (c & Q & L). exists c. split; [exact Q|]. change (nv gin) with (nb + nv g1). change (rslot gin) with (nv g1).
    split; [lia|]. split; [|lia]. rewrite Obin. intro J0. pose proof (Pmk _ J0). lia. }
  assert (Sc0 : OriginInvRun.Sc (map fst (params h)) en).
  { constructor; cbn [en ev eo decl].
    - intros u [Iu|[]]. right. apply in_map_iff in Iu as ([a x] & Q & Iu). cbn in Q. subst a.
      destruct (bind_In _ _ _ _ Iu) as [[]|(t & It)]. apply in_combine_l in It. apply in_map_iff. exists (u,t). auto.
    - exact (@OriginInvRun.bind_nodup (combine (params h) (fst ae)) [] (NoDup_nil _)).
    - constructor.
    - intros d0 []. }
  assert (Ndb : NoDup (flat_map Resolve.dnums (body h))) by (cbn [Resolve.dnums] in Ndn; rewrite RunKinds.dnums_go in Ndn; exact Ndn).
  assert (Ahb : OriginInvRun.ahead (map fst (params h)) en (flat_map Resolve.dnums (body h))).
  { intros u Iu. split; [intros []|]. apply Disj_. cbn [Resolve.dnums]. rewrite RunKinds.dnums_go. exact Iu. }
  repeat (split; [assumption|]). assumption. Qed.

Theorem ls_call : forall P, prog_ok P -> facts P -> names_ok P -> forall f, (forall x, LS P f x) -> forall v gn args, LS P (S f) (SCall v gn args).
Proof.
  intros P Po Fx Na f IH v gn args Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl0 Kp Aw Pa J.
  destruct dep as [|d]; [lia|]. unfold J. rewrite iexec_call. cbn [OriginGhost.iok negb].
  pose proof Tx as Tx0.
  pose proof Av as Av0. destruct Av as [Av Nav].
  destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. cbn [texec] in Tx. fold (tgo P f) RunKinds.rdargs in Tx.
  destruct (wr_books _ _ _ _ _ Wr0) as [B G].
  destruct (find_fn P gn) as [h|] eqn:Fg; [|discriminate Wx].
  apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr_]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln. apply Nat.leb_le in Ld.
  pose proof Wr0 as [W0 S0]. pose proof (fr_of_wr _ _ _ _ _ Wr0) as Fr0.
  destruct (targs args (params h) e g sg []) as [g1 pm] eqn:Tg.
  (* the arguments *)
  assert (Old0 : forall u c, alook (vm g) u = Some c -> c < nv g).
  { intros u c A. apply (w_lt _ _ _ _ _ _ W0). unfold objs. apply in_or_app. left. apply alook_some_in in A. apply in_map_iff. exists (u,c). auto. }
  assert (Kx0 : KXs (vm g) e tr).
  { intros u k l lam f0 c w Kk Hu Vc Lw. exact (@var_stor _ _ _ _ _ _ _ _ _ _ _ W0 Kk Hu Vc w Lw). }
  assert (Bd0 : Bnd [] [] [] (nv g) tr gh) by (split; intros; discriminate).
  destruct (RunKinds.rdargs args (params h) e sg) as [r0 s1] eqn:Rd.
  assert (Rn_ : forall i, i < RunWalk.nres e -> ~ In (rslot g + i) (objs g)) by (intros i Li; apply (rs_objs _ _ _ S0); lia).
  pose proof (@args_sim fr cn g K (w_vm _ _ _ _ _ _ W0) (w_objs_vm W0) (RunWalk.nres e) Rn_ (rs_lt _ _ _ S0) Old0 Aw
                args (params h) e sg gh bad n [] [] g tr [] r0 s1 Ln B Cb eq_refl eq_refl eq_refl (le_n _) Rl0 Kp Kx0 Bd0
                ltac:(intros; discriminate) (w_keys _ _ _ _ _ _ W0) Rd (fun xs Q => proj2 (rs_live _ _ _ S0 _ Q))) as As.
  pose proof (iargs_bad fr cn args (params h) (OriginGhost.mkI e sg gh bad true n) []) as Ib0. cbn [OriginGhost.ibad] in Ib0.
  destruct (OriginGhost.iargs fr cn args (params h) (OriginGhost.mkI e sg gh bad true n) []) as [[vs J1] gp] eqn:Ia. cbn [fst snd] in Ib0.
  destruct r0 as [ae|].
  2:{ destruct As as [Ok1 _]. rewrite Ok1. cbn [negb]. injection Tx as <- <- <-. split; [split; [exact Ib0|exact Ok1]|].
      intros p Ks. destruct (GhostNodes.tstuck_nomake (SCall v gn args) e g sg) as (lz & Az & Nz).
      destruct (GhostNodes.args_app fr cn args (params h) (OriginGhost.mkI e sg gh bad true n) []) as (tz & Tz). rewrite Ia in Tz. cbn [fst snd OriginGhost.ig] in Tz.
      eapply GhostNodes.na_stuck; [exact Az|exact Nz|exact Tz]. }
  destruct As as (Ev_ & Ie1 & Is1 & Ok1 & g1' & pm' & tr1 & Tg' & B1 & C1 & V1 & Vs1 & Rs1 & Nv1 & Rl1 & Kp1 & Bd1 & Lo1 & Er1).
  rewrite Tg in Tg'. injection Tg' as <- <-. rewrite Ok1. cbn [negb].
  assert (NAa : GhostNodes.NA g g1 (MakingNodes.argsigs fr cn args (params h) e g sg) gh (OriginGhost.ig J1) true).
  { pose proof (@GhostNodes.args_na fr cn args (params h) e sg gh bad n [] g [] ae s1 Ln Rd) as Z. rewrite Ia, Tg in Z. exact Z. }
  pose proof (@callee_entry P Po Fx Na gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm tr1 K (OriginGhost.ig J1) gp Fg Ln Wa Wr0 Av0 E Hp Ty Aw Rd Tg B1 Rl1 Kp1 Bd1 Er1) as CE.
  cbv zeta in CE. destruct CE as (Fb & En & Hp1 & Djc & Wcin & Fin & Tyin & Avc & Sc0 & Ahb & Ndb & Rlc & Kpc & Awc & Obin & Pmk & Kc & E1 & K1 & D1 & Npar).
  set (e1 := snd ae) in *. set (nv0 := bind_params (combine (params h) (fst ae)) []) in *.
  unfold gfreshn in Tx. cbv zeta in Tx. cbn [evs nv bks] in Tx. set (rs := nv g1) in *. set (nb := Nat.max 1 (length (ret_tys (ret h)))) in *.
  assert (Nb1 : 1 <= nb) by (unfold nb; lia).
  set (gin := set_stk (mkG (evs g1) pm [] (nb + rs) rs (bks g1)) ((e1, frame_of g) :: stk (bks g))) in *.
  set (en := mkEnv nv0 [] [] None (frame_ti P h) (ret h)) in *.
  set (Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O).
  set (H' := eids e (decl e) ++ Hh).
  set (gc_ := OriginGhost.ig J1) in *.
  set (gh0 := OriginGhost.genter gc_ gp).
  set (K' := K ++ held_vars (vm g) (OriginGhost.gv gc_) e1 ++ held_res (rslot g) (OriginGhost.gr gc_) e1).
  pose proof (vle_rdargs _ _ _ _ Rd) as Vle. fold e1 in Vle.
  match goal with |- context [igo P chk f ?a ?b d tt (body h) ?c ?dd ?JJ] => set (J2 := igo P chk f a b d tt (body h) c dd JJ) end.
  assert (Im : OriginGhost.imark chk (S base) (Rule.V (HRes fr cn) 0) (OriginGhost.mkI en (OriginGhost.is_ J1) gh0 (OriginGhost.ibad J1) true (OriginGhost.isteps J1))
               = OriginGhost.mkI en s1 gh0 bad true (S (OriginGhost.isteps J1))).
  { unfold OriginGhost.imark. cbn [OriginGhost.ie OriginGhost.is_ OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps]. rewrite Is1, Ib0.
    rewrite (Pa (S base) (Rule.V (HRes fr cn) 0) en s1 gh0) by (eexists _, _, _; exact Rlc). destruct bad; reflexivity. }
  assert (Jq : J2 = igo P chk f (S base) (Rule.V (HRes fr cn) 0) d tt (body h) (S base) 1 (OriginGhost.mkI en s1 gh0 bad true (S (OriginGhost.isteps J1)))).
  { unfold J2. rewrite Ev_. fold nv0 en gc_ gh0. rewrite Im. reflexivity. }
  match type of Tx with context [tgo P f (body h) en ?x s1] => change x with gin in Tx end.
  destruct (tgo P f (body h) en gin s1) as [[r2 s2] g3] eqn:Tb.
  pose proof (@ls_list _ P Po Fx f IH (body h) (map fst (params h)) chk (S base) (S base) 1 (Rule.V (HRes fr cn) 0) d Ot (infer P h) (ret h) en gin s1 r2 s2 g3
                (tr ++ tr1) Oc H' K' gh0 bad (S (OriginGhost.isteps J1)) ltac:(lia) Tb Fb En Hp1 Djc Wcin Fin Avc Tyin C1 Sc0 Ahb Ndb Rlc Kpc Awc Pa) as S1.
  cbv zeta in S1. rewrite <- Jq in S1. destruct S1 as [S1 NB].
  assert (Nb : forall p Ks, GhostNodes.NA g1 g3 (RecordRun.ulist P f (S base) d ((fr,e1)::Ks) (Rule.V (HRes fr cn) 0) (body h) (S p) (S base) 1 en gin s1) (OriginGhost.ig J1)
                 (OriginGhost.ig J2) (match r2 with Some _ => true | None => false end)).
  { intros p Ks. destruct (NB (S p) ((fr,e1)::Ks)) as (lz & tz & Az & Rz). eapply (@GhostNodes.na_ghost g1 g3 _ gh0); [apply GhostNodes.tsl_same; reflexivity|].
    exists lz, tz. split; [exact Az|exact Rz]. }
  assert (Us : forall p Ks, MakingNodes.usigs P (S f) p fr base cn (S d) Ks R (SCall v gn args) e g sg =
      MakingNodes.argsigs fr cn args (params h) e g sg ++
      RecordRun.ulist P f (S base) d ((fr,e1)::Ks) (Rule.V (HRes fr cn) 0) (body h) (S p) (S base) 1 en gin s1 ++
      match r2 with
      | Some ne => match eret ne with Some vals => MakingNodes.rsigs fr e1 0 v vals | None => [] end
      | None => [] end).
  { intros p Ks. rewrite (@GhostNodes.usigs_call _ P f p fr base cn d Ks R v gn args h e g sg Fg). f_equal. rewrite Rd.
    cbv zeta. rewrite Tg. cbn [fst snd]. fold e1. fold nv0. fold en. fold rs. fold gin.
    f_equal. pose proof (GhostNodes.ugo_tgo P f (S base) d ((fr,e1)::Ks) (body h) (S p) (S base) en gin s1 []) as U.
    change (fst (LifetimeCover.ugo P f (S base) d ((fr,e1)::Ks) (body h) (S p) (S base) en gin s1 []) = tgo P f (body h) en gin s1) in U. rewrite Tb in U.
    match goal with |- context [LifetimeCover.ugo P f (S base) d ?K9 (body h) (S p) (S base) en ?G9 s1 []] => change G9 with gin end.
    destruct (LifetimeCover.ugo P f (S base) d ((fr,e1)::Ks) (body h) (S p) (S base) en gin s1 []) as [[[ro9 sg9] g9] L9]. cbn [fst] in U. injection U as -> -> ->.
    cbn [fst snd]. reflexivity. }
  assert (Na3 : forall p Ks (ghz:OriginGhost.ghost) done, r2 <> None ->
            GhostNodes.NA g3 g' (match r2 with Some ne => match eret ne with Some vals => MakingNodes.rsigs fr e1 0 v vals | None => [] end | None => [] end)
              (OriginGhost.ig J2) ghz done ->
            GhostNodes.NA g g' (MakingNodes.usigs P (S f) p fr base cn (S d) Ks R (SCall v gn args) e g sg) gh ghz done).
  { intros p Ks ghz done Nz X. rewrite Us. pose proof (Nb p Ks) as Y. destruct r2 as [ne9|]; [|congruence].
    eapply GhostNodes.na_comp; [exact NAa|]. eapply GhostNodes.na_comp; [exact Y|]. exact X. }
  destruct (@walk_list _ P Po f (@walk2 _ P Po Fx f) (body h) Ot (infer P h) (ret h) en gin s1 _ _ _ (tr ++ tr1) Oc H' Tb Fb En Hp1 Djc Wcin Fin Avc) as [_ [P3 _]].
  destruct r2 as [ne|].
  2:{ injection Tx as <- <- <-. destruct S1 as [A1 A2]. rewrite A2. cbn [negb]. split; [split; [exact A1|exact A2]|].
      intros p Ks. rewrite Us, app_nil_r. eapply GhostNodes.na_comp; [exact NAa|]. eapply GhostNodes.na_evs; [|exact (Nb p Ks)]. reflexivity. }
  destruct S1 as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & _). rewrite A3. cbn [negb]. rewrite A2, A1.
  destruct (P3 _ eq_refl) as (tr3 & a3 & oa3 & W3_ & _ & Gr & _). pose proof W3_ as [W3 S3]. destruct Gr as (Gr1 & Gr2 & Gr3).
  change (rslot gin) with (nv g1) in Gr1. change (nv gin) with (nb + nv g1) in Gr2.
  assert (Te : ert ne = ret h) by exact (tgo_ert _ _ _ _ _ _ Tb).
  assert (Nne : RunWalk.nres ne = nb) by (unfold RunWalk.nres; rewrite Te; reflexivity).
  set (tr2 := (tr ++ tr1) ++ tr3) in *. rewrite (wr_trace _ _ _ _ _ W3_) in A4, A5, A6.
  set (gh2 := OriginGhost.ig J2) in *.
  set (ends := map (fun po : nat*nat => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)) in *.
  set (g4 := emit g3 ends) in *.
  set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))) in *.
  destruct (wr_books _ _ _ _ _ W3_) as [B3 G3'].
  assert (B4 : books back (tr2 ++ ends)) by exact (books_emit g3 ends tr2 B3).
  assert (C4 : Bc back (tr2 ++ ends)) by exact (bc_emit ends B3 A6).
  assert (Ae : RecordLeaf.adds g3 back ends) by reflexivity.
  assert (Ne0 : RecordStatement.ntok ends = 0).
  { unfold ends. rewrite RecordLog.ntok_app. assert (Z : forall (A:Type) (ff:A -> nat) (l:list A), RecordStatement.ntok (map (fun x => EEnd (ff x)) l) = 0).
    { intros A ff. induction l as [|x r0 IHl]; [reflexivity|exact IHl]. }
    rewrite (Z _ (fun po : nat*nat => oobj (snd po))), (Z _ vobj). reflexivity. }
  assert (Nm0 : GhostNodes.nmake ends = 0).
  { unfold ends, GhostNodes.nmake. rewrite filter_app.
    assert (Q1 : forall (A:Type) (ff:A -> nat) (l:list A), filter GhostNodes.ismake (map (fun x => EEnd (ff x)) l) = []) by (intros A ff; induction l as [|x r0 IHl]; [reflexivity|exact IHl]).
    rewrite (Q1 _ (fun po : nat*nat => oobj (snd po))), (Q1 _ vobj). reflexivity. }
  assert (Fail : forall gz s9 (J9:OriginGhost.ist), ((None, s9), back) = ((r,sg'),gz) -> gz = g' -> GhostNodes.app_to (OriginGhost.ig J2) (OriginGhost.ig J9) ->
            forall p Ks, GhostNodes.NA g g' (MakingNodes.usigs P (S f) p fr base cn (S d) Ks R (SCall v gn args) e g sg) gh (OriginGhost.ig J9) false).
  { intros gz s9 J9 Q Eg [a_ Ea] p Ks. pose proof (f_equal snd Q) as Qg. cbn [snd] in Qg.
    apply Na3; [discriminate|]. eapply GhostNodes.na_stuck with (l := ends); [rewrite <- Eg, <- Qg; exact Ae|exact Nm0|exact Ea]. }
  unfold mbind at 1 in Tx. destruct (mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt s2) as [[u|] s3] eqn:Kl.
  2:{ pose proof (Fail g' s3 (OriginGhost.istop J2) Tx eq_refl (GhostNodes.app_refl_ _ _ eq_refl)) as Z. injection Tx as <- <- <-.
      split; [cbn [OriginGhost.istop OriginGhost.ibad OriginGhost.iok]; split; [exact A0|reflexivity]|exact Z]. }
  destruct (kills_sub _ _ Kl) as (Sb & Li3 & Ni3 & Dead).
  cbv zeta. rewrite !Ie1.
  (* the frame ends: the memory of its cells and objects *)
  set (L := map (fun po : nat*nat => oobj (snd po)) (eo ne) ++ map vobj (frame_cells g3)).
  assert (Eq_ : ends = map EEnd L) by (unfold ends, L; rewrite map_app, !map_map; reflexivity).
  pose proof (rl_tab A4) as Tb2. destruct (ends_ev L Tb2) as (Tb3 & Mem3 & Mk3). rewrite <- Eq_ in Tb3, Mem3, Mk3.
  assert (Frame3 : forall c, In c (frame_cells g3) -> nv g <= c /\ ~ (nv g1 <= c < nv g1 + nb)).
  { intros c I0. assert (J0 : In c (objs g3)) by exact I0. split.
    - destruct (Gr3 _ J0) as [J3|J3]; [rewrite Obin in J3; exact (Pmk _ J3)|change (nv gin) with (nb + nv g1) in J3; lia].
    - intro Q. apply (rs_objs _ _ _ S3 c); [rewrite Gr1, Nne; exact Q|exact J0]. }
  assert (Old3 : forall c, c < nv g \/ nv g1 <= c < nv g1 + nb -> look (tmem (tr2 ++ ends)) (vobj c, []) = look (tmem tr2) (vobj c, [])).
  { intros c Lc. apply Mem3. cbn [fst]. unfold L. intro I0. apply in_app_or in I0 as [I0|I0].
    - apply in_map_iff in I0 as (po & Q & _). unfold oobj, vobj in Q. lia.
    - apply in_map_iff in I0 as (c0 & Q & I0). assert (c0 = c) by (unfold vobj in Q; lia). subst c0. destruct (Frame3 _ I0). lia. }
  assert (G3 : Grows tr2 gh2 (tr2 ++ ends) gh2) by (apply grows_of; [exact Tb2|lia]).
  assert (Cells3 : forall o ob q x y, alook (objt s3) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some y ->
     holds (tr2 ++ ends) gh2 (oobj o, q) (OriginGhost.ctok gh2 o q) /\ image (tr2 ++ ends) (OriginGhost.corig gh2 o q) = mlook (marks (books_of (tr2 ++ ends))) (oobj o, q) /\
     (forall j, OriginGhost.corig gh2 o q = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn gh2)).
  { intros o ob q x y Ho Al Hq M. destruct (Sb _ _ _ _ Ho Al Hq) as (ob0 & Ho0 & Al0 & Hq0).
    destruct (rl_cell A4 _ _ Ho0 Al0 Hq0 M) as (Hd & Imc & Rg). split; [|split; [|exact Rg]].
    - apply (holds_grows G3); [|exact Hd]. apply Mem3. cbn [fst]. unfold L. intro I0. apply in_app_or in I0 as [I0|I0].
      + apply in_map_iff in I0 as (po & Q & I0). assert (snd po = o) by (unfold oobj in Q; lia).
        assert (Dd : alive ob = false). { apply (Dead o); [apply in_map_iff; exists po; auto|exact Ho]. } rewrite Dd in Al. discriminate Al.
      + apply in_map_iff in I0 as (c0 & Q & _). unfold oobj, vobj in Q. lia.
    - rewrite (@image_app tr2 ends gh2 _ Tb2 Rg), Mk3. exact Imc. }
  assert (Kp3 : Kept (tr2 ++ ends) gh2 K').
  { intros q k I0. apply (holds_grows G3); [|exact (A5 _ _ I0)]. destruct (Kc _ _ I0) as (c & -> & X). apply Old3. left. exact X. }
  assert (L2 : litid s2 = litid s1) by exact (tgo_lit _ _ _ _ _ _ Tb).
  assert (L3 : litid s3 = litid s2) by exact Li3.
  assert (Og3 : Origs (tr2 ++ ends) (OriginGhost.gback gc_ gh2) e1 s3).
  { destruct (rl_org A4) as [Ot2 Oc2 Ol2 _]. destruct (rl_org Rl1) as [_ _ _ Oe1]. constructor.
    - rewrite L3. apply (@otok_app _ tr2 ends gh2 (OriginGhost.gback gc_ gh2) Tb2 eq_refl eq_refl Ot2).
    - rewrite L3. intros o ob q x y Ho Al Hq M. destruct (Sb _ _ _ _ Ho Al Hq) as (ob0 & Ho0 & Al0 & Hq0).
      change (OriginGhost.corig (OriginGhost.gback gc_ gh2) o q) with (OriginGhost.corig gh2 o q).
      apply (@osound_app _ tr2 ends gh2 (OriginGhost.gback gc_ gh2) _ Tb2 (le_n _)). exact (Oc2 _ _ _ _ _ Ho0 Al0 Hq0 M).
    - lia.
    - intros u0 oid Hu. rewrite L3, L2. exact (Oe1 _ _ Hu). }
  destruct (@call_back (tr ++ tr1) (tr2 ++ ends) (vm g) (rslot g) gc_ gh2 e1 s3 s1 K Rl1 Tb3 Cells3 Kp3 Og3) as [Rb_ Kb].
  set (bk_ := OriginGhost.gback gc_ gh2) in *.
  assert (Nrs : forall u0 c, alook (vm g) u0 = Some c -> c < rs) by (intros u0 c Vc; pose proof (Old0 _ _ Vc); unfold rs; lia).
  set (ends2 := map EEnd (map vobj (seq rs nb))) in *.
  assert (E2_ : map (fun c => EEnd (vobj c)) (seq rs nb) = ends2) by (unfold ends2; rewrite map_map; reflexivity).
  rewrite E2_ in Tx.
  assert (Ne2 : RecordStatement.ntok ends2 = 0).
  { assert (Q2 : forall l, RecordStatement.ntok (map EEnd l) = 0) by (clear; induction l as [|x r0 IHl]; [reflexivity|exact IHl]). apply Q2. }
  (* the end of the call: the result objects are emptied *)
  assert (Done : forall g5 gh' e' s' trx n', books g5 trx -> Bc g5 trx -> Rel trx (vm g) (rslot g) gh' e' s' -> Kept trx gh' K ->
     vm g5 = vm g -> rslot g5 = rslot g -> OriginInvRun.vle e e' -> eret e' = eret e ->
     ((Some e', s'), snapshot e' s' (emit g5 ends2)) = ((r,sg'),g') ->
     let J9 := OriginGhost.imark chk fr R (OriginGhost.mkI e' s' gh' (OriginGhost.ibad J2) true n') in
     OriginGhost.ibad J9 = bad /\
     match r with
     | Some e'' => OriginGhost.is_ J9 = sg' /\ OriginGhost.ie J9 = e'' /\ OriginGhost.iok J9 = true /\ grel (rev (evs g')) g' (OriginGhost.ig J9) e'' sg' /\
                   Kept (rev (evs g')) (OriginGhost.ig J9) K /\ Bc g' (rev (evs g')) /\ OriginInvRun.after Pm (Resolve.dnums (SCall v gn args)) e e''
     | None => OriginGhost.iok J9 = false
     end).
  { intros g5 gh' e' s' trx n' Bg Cg Rg Kg Vg5 Rg5 Vl Ee' Q J9. injection Q as <- <- <-.
    assert (B5 : books (emit g5 ends2) (trx ++ ends2)) by exact (books_emit g5 _ trx Bg).
    assert (C5 : Bc (emit g5 ends2) (trx ++ ends2)) by exact (bc_emit _ Bg Cg).
    destruct (ends_ev (map vobj (seq rs nb)) (rl_tab Rg)) as (T5 & M5 & K5). fold ends2 in T5, M5, K5.
    assert (Far : forall c, c < rs -> look (tmem (trx ++ ends2)) (vobj c, []) = look (tmem trx) (vobj c, [])).
    { intros c N. apply M5. cbn [fst]. intro I0. apply in_map_iff in I0 as (c' & Q & I0). apply in_seq in I0. unfold vobj in Q. lia. }
    destruct (@rel_keep ends2 trx (vm g) (rslot g) gh' e' s' K Rg Kg T5) as [R5 K6].
    { intros u0 c x y _ _ Vc. apply Far. exact (Nrs _ _ Vc). }
    { intros o ob q x y _ _ _ _. apply M5. cbn [fst]. intro I0. apply in_map_iff in I0 as (c' & Q & _). unfold oobj, vobj in Q. lia. }
    { intros xs i x y Ex_ Hn _. apply Far. rewrite Ee' in Ex_. pose proof (proj2 (rs_live _ _ _ S0 _ Ex_)) as Lx. pose proof (rs_lt _ _ _ S0) as Lt_.
      assert (i < length xs) by (apply nth_error_Some; congruence). unfold rs. lia. }
    { intros q k I0. destruct (Aw _ _ I0) as (c & -> & Lc & _). apply Far. unfold rs. lia. }
    { exact K5. }
    unfold J9, OriginGhost.imark. cbn [OriginGhost.ie OriginGhost.is_ OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps].
    rewrite (Pa fr R e' s' gh') by (eexists _, _, _; exact Rg). cbn [Nat.eqb]. rewrite A0.
    split; [destruct bad; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    change (rev (evs (snapshot e' s' (emit g5 ends2)))) with (rev (evs (emit g5 ends2))). rewrite (proj1 B5).
    split.
    { unfold grel. change (vm (snapshot e' s' (emit g5 ends2))) with (vm g5).
      change (rslot (snapshot e' s' (emit g5 ends2))) with (rslot g5). rewrite Vg5, Rg5. exact R5. }
    split; [exact K6|]. split; [exact C5|]. exact (@OriginInvRun.vle_after Pm (Resolve.dnums (SCall v gn args)) e e' Sc Vl). }
  (* no result to deliver *)
  assert (Plain : ((Some e1, s3), snapshot e1 s3 (emit back ends2)) = ((r,sg'),g') ->
     let J9 := OriginGhost.imark chk fr R (OriginGhost.mkI e1 s3 bk_ (OriginGhost.ibad J2) true (OriginGhost.isteps J2)) in
     OriginGhost.ibad J9 = bad /\
     match r with
     | Some e'' => OriginGhost.is_ J9 = sg' /\ OriginGhost.ie J9 = e'' /\ OriginGhost.iok J9 = true /\ grel (rev (evs g')) g' (OriginGhost.ig J9) e'' sg' /\
                   Kept (rev (evs g')) (OriginGhost.ig J9) K /\ Bc g' (rev (evs g')) /\ OriginInvRun.after Pm (Resolve.dnums (SCall v gn args)) e e''
     | None => OriginGhost.iok J9 = false
     end).
  { intro Q. exact (Done back bk_ e1 s3 (tr2 ++ ends) (OriginGhost.isteps J2) B4 C4 Rb_ Kb eq_refl eq_refl Vle Er1 Q). }
  assert (Sil2 : forall gx, RecordLeaf.adds gx (emit gx ends2) ends2) by (intro gx; apply RecordLeaf.adds_emit).
  destruct v as [|vv vr].
  { cbv iota in Tx. unfold mret in Tx.
    assert (Tx1 : ((Some e1, s3), snapshot e1 s3 (emit back ends2)) = ((r,sg'),g')).
    { destruct (eret ne) as [rv|]; [destruct rv|]; exact Tx. }
    split; [exact (Plain Tx1)|]. intros p Ks. pose proof (f_equal snd Tx1) as Qg. cbn [snd] in Qg. unfold OriginGhost.imark. cbn [OriginGhost.ig].
    assert (Az : RecordLeaf.adds g3 g' (ends ++ ends2)). { rewrite <- Qg. exact (RecordLeaf.adds_trans Ae (Sil2 back)). }
    apply Na3; [discriminate|].
    replace (match eret ne with Some vals => MakingNodes.rsigs fr e1 0 [] vals | None => [] end) with (@nil node) by (destruct (eret ne) as [rv|]; [destruct rv|]; reflexivity).
    assert (X : GhostNodes.NA g3 g' [] (OriginGhost.ig J2) bk_ true).
    { eapply GhostNodes.na_silent; [exact Az|rewrite RecordLog.ntok_app, Ne0, Ne2; reflexivity|apply GhostNodes.tsl_same; reflexivity]. }
    destruct r; [exact X|apply GhostNodes.na_weak, X]. }
  destruct (eret ne) as [rv|] eqn:Ern.
  2:{ unfold mabort in Tx. pose proof (Fail g' s3 (OriginGhost.istop J2) Tx eq_refl (GhostNodes.app_refl_ _ _ eq_refl)) as Z. injection Tx as <- <- <-.
      split; [cbn [OriginGhost.istop OriginGhost.ibad OriginGhost.iok]; split; [exact A0|reflexivity]|]. exact Z. }
  pose proof (irecv_fst fr (OriginGhost.gr gh2) (vv::vr) rv 0 e1 s3 bk_) as If.
  destruct (recvs e1 (vv::vr) rv s3) as [[e2|] s4] eqn:Rv.
  2:{ destruct (OriginGhost.irecv fr (OriginGhost.gr gh2) 0 (vv::vr) rv e1 s3 bk_) as [[o9 s9] g9] eqn:Ir. cbn [fst] in If. injection If as -> ->.
      assert (Ap : GhostNodes.app_to (OriginGhost.ig J2) g9).
      { pose proof (irecv_app fr (OriginGhost.gr gh2) (vv::vr) rv 0 e1 s3 bk_) as Z. rewrite Ir in Z. cbn [snd] in Z.
        eapply GhostNodes.app_trans_; [apply GhostNodes.app_refl_; apply GhostNodes.tsl_same; reflexivity|exact Z]. }
      pose proof (Fail g' s4 (OriginGhost.istop (OriginGhost.mkI e1 s4 g9 (OriginGhost.ibad J2) true (OriginGhost.isteps J2))) Tx eq_refl Ap) as Z. injection Tx as <- <- <-.
      split; [cbn [OriginGhost.istop OriginGhost.ibad OriginGhost.iok]; split; [exact A0|reflexivity]|]. exact Z. }
  assert (Ib : forall u0, In u0 (map fst (ev e1)) -> In u0 (map fst (vm g))) by (intros u0 J0; apply (w_keys _ _ _ _ _ _ W0), K1, J0).
  assert (Fr1 : Frc I e1 g) by (intros u0 tu Tu Dc; apply (F u0 tu Tu); unfold in_decl in *; rewrite D1 in Dc; exact Dc).
  assert (Typed : forall x, In x (vv::vr) -> in_force e1 x = true -> In x (map fst (vm g))).
  { intros x Ix Fc. destruct (in_combine_len (vv::vr) (ret_tys (ret h)) x Ld Ix) as (t0 & It).
    pose proof (proj1 (forallb_forall _ _) Wr_ _ It) as As_. cbn [fst snd] in As_. destruct (asg_some _ _ As_) as (a & b0 & Qa & Tvv & Ab).
    exact (force_in _ _ _ _ _ _ _ E1 Dj Fr1 Ib Tvv Fc). }
  destruct (rs_live _ _ _ S3 _ Ern) as [Live Lrv].
  assert (Jlt : forall j y, nth_error rv j = Some y -> nv g1 <= rs + j < nv g1 + nb).
  { intros j y N. assert (j < length rv) by (apply nth_error_Some; congruence). unfold rs. lia. }
  assert (Hold : forall j k l lam fm, nth_error rv j = Some (VRef k l lam fm) -> k <> KR -> holds (tr2 ++ ends) bk_ (vobj (rs + (0 + j)), []) (nth (0 + j) (OriginGhost.gr gh2) None)).
  { intros j k l lam fm N Nk. cbn [Nat.add]. assert (M : OriginGhost.managedv (VRef k l lam fm) = Some l) by (destruct k; try reflexivity; congruence).
    pose proof (rl_res A4 j Ern N M) as Hd. rewrite Gr1 in Hd. fold rs in Hd.
    apply (holds_grows (gh':=gh2) (tr':=tr2 ++ ends) G3) in Hd; [|apply Old3; right; exact (Jlt _ _ N)].
    destruct Hd as (k0 & Q & Rk & Lk). exists k0. auto. }
  assert (Stor : forall j k l lam fm u0, kx k = true -> nth_error rv j = Some (VRef k l lam fm) -> look (tmem (tr2 ++ ends)) (vobj (rs + (0 + j)), []) = Some u0 -> wide (tr2 ++ ends) u0 = true).
  { intros j k l lam fm u0 Kk N Lu. cbn [Nat.add] in Lu. rewrite (Old3 (rs + j) (or_intror (Jlt _ _ N))) in Lu.
    assert (I0 : In (rplace rs j, VRef k l lam fm) (hret ne g3)).
    { unfold hret. rewrite Ern, Gr1. exact (hres_in rv rs 0 j N). }
    assert (I1 : In (rplace rs j, VRef k l lam fm) (h_frame ne (vm g3) ++ h_hidden (decl ne) (vstack g3) ++ h_cells s2 ++ (hret ne g3 ++ Oc))).
    { apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. exact I0. }
    destruct (val_at _ _ _ _ _ _ (w_rep _ _ _ _ _ _ W3 _ I1) ltac:(intros ->; discriminate Kk)) as (t0 & Lt & _ & Tr_ & _).
    change (mem_of tr2) with (tmem tr2) in Lt. change (rplace rs j) with (vobj (rs + j), @nil nat) in Lt. assert (t0 = u0) by congruence. subst t0.
    rewrite wide_app by exact (proj1 (mem_tok _ _ _ _ Lu)). apply excl_wide. unfold tribe_ok in Tr_. destruct k; try discriminate Kk; apply andb_prop in Tr_ as [A _]; exact A. }
  assert (Te1 : ert e1 = ert e) by exact (@TypedStmts.ert_rdargs _ _ _ _ _ _ Rd).
  assert (Sl_ : LockstepBase.Slots g e).
  { split; [exact (rs_lt _ _ _ S0)|]. split; [exact (rs_objs _ _ _ S0)|]. intros ys Ey. exact (proj2 (rs_live _ _ _ S0 _ Ey)). }
  assert (Sl1_ : LockstepBase.Slots g e1).
  { split; [|split].
    - unfold RunWalk.nres. rewrite Te1. exact (rs_lt _ _ _ S0).
    - intros c Hc. apply (rs_objs _ _ _ S0). unfold RunWalk.nres in *. rewrite Te1 in Hc. exact Hc.
    - intros ys Ey. unfold RunWalk.nres. rewrite Te1. rewrite Er1 in Ey. exact (proj2 (rs_live _ _ _ S0 _ Ey)). }
  assert (Lo1_ : Low g e1).
  { destruct (low_wk W0 Sl_) as (Lw1 & Lw2 & Lw3). split; [exact Lw1|]. split; [exact Lw2|]. intros ys Ey. rewrite Er1 in Ey. exact (Lw3 _ Ey). }
  assert (Above : nv g <= rs) by (unfold rs; lia).
  destruct (@recvs_lock _ g e1 s3 K rs fr (OriginGhost.gr gh2) Aw Lo1_ Sl1_ (w_vm _ _ _ _ _ _ W0) (w_objs_vm W0) Old0 Above (vv::vr) rv 0 e1 e2 s4 (tr2 ++ ends) bk_ back
              Rv eq_refl eq_refl eq_refl Typed (fun j y N => proj1 (Forall_forall _ _) Live y (nth_error_In _ _ N)) Hold Stor B4 C4 eq_refl eq_refl Rb_ Kb)
    as (lm & gh3 & Am & B6 & C6 & Ir & S4 & R7 & K7 & V7 & Rg7 & Vl & NAr).
  subst s4. rewrite Ir in Tx |- * || idtac. rewrite Ir.
  set (g5 := recv_evs back e1 rs 0 (vv::vr) rv) in *.
  assert (Ee2 : eret e2 = eret e) by (rewrite (recvs_eret _ _ _ _ Rv); exact Er1).
  split; [exact (Done g5 gh3 e2 s3 ((tr2 ++ ends) ++ lm) (OriginGhost.isteps J2) B6 C6 R7 K7 V7 Rg7 (OriginInvRun.vle_trans Vle Vl) Ee2 Tx)|].
  intros p Ks. unfold OriginGhost.imark. cbn [OriginGhost.ig].
  pose proof (f_equal snd Tx) as Qg. cbn [snd] in Qg.
  apply Na3; [discriminate|].
  assert (X : GhostNodes.NA g3 g' ([] ++ MakingNodes.rsigs fr e1 0 (vv::vr) rv ++ []) (OriginGhost.ig J2) gh3 true).
  { eapply GhostNodes.na_comp with (g1 := back) (gh1 := bk_).
    - eapply GhostNodes.na_silent; [exact Ae|exact Ne0|apply GhostNodes.tsl_same; reflexivity].
    - eapply GhostNodes.na_comp; [exact NAr|]. rewrite <- Qg. eapply GhostNodes.na_silent; [exact (Sil2 g5)|exact Ne2|reflexivity]. }
  cbn [app] in X. rewrite app_nil_r in X. destruct r; [exact X|apply GhostNodes.na_weak, X]. Qed.

(* ====================== every statement, by induction on the fuel ====================== *)
Theorem lockstep : forall P, prog_ok P -> facts P -> names_ok P -> forall fu x, LS P fu x.
Proof.
  intros P Po Fx Na. induction fu as [|f IH]; intros x.
  - intros Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa J.
    cbn [texec] in Tx. injection Tx as <- <- <-. unfold J. cbn. split; [split; reflexivity|].
    intros p Ks. eapply GhostNodes.na_stuck with (l := []) (ts := []); [reflexivity|reflexivity|]. symmetry. apply app_nil_r.
  - destruct (leaf x) eqn:Lf; [exact (@ls_leaf _ P f x Lf)|]. destruct x; try discriminate Lf.
    + exact (@ls_if _ P Po Fx f IH _ _).
    + exact (@ls_loop _ P Po Fx f IH _).
    + exact (@ls_blk _ P Po Fx f IH _).
    + exact (@ls_call P Po Fx Na f IH _ _ _).
    + exact (@ls_lab _ P f IH _ _). Qed.
End WithTable.

(** LifetimeCoverRun.v -- (2): the scope invariant is preserved by the run, and [Cover_run]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Resolve TokenGhost Trace TraceSem TraceExec LoggedRun RunKinds LifetimeCover RecordDefs RecordStatement ScopeInv RecordEventsOk.
From Staccato Require TypedStmts.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

End WithTable.
Abbreviation GT g := (tst (bks g)).
Section WithTable.
Context {TB:Table}.

Definition bnd (e:env) (v:nat) : Prop := alook (ev e) v <> None.
(** the cell [o] is the cell of a name that is bound, in the frame with the environment [e] and the map [m] *)
Definition named (e:env) (m:list (nat*nat)) (o:nat) : Prop := exists v c, o = vobj c /\ alook m v = Some c /\ bnd e v.
Definition rslots (g:ghost) (e:env) : list nat := sblock e (rslot g) ++ flat_map (fun x => sblock (fst x) (f_rslot (snd x))) (stk (bks g)).
Definition deeper (g:ghost) (o:nat) : Prop := exists x, In x (stk (bks g)) /\ named (fst x) (f_vm (snd x)) o.
Definition Where (g:ghost) (e:env) (o:nat) : Prop := named e (vm g) o \/ deeper g o \/ In o (map vobj (rslots g e)).
Definition Cov (e:env) (g:ghost) : Prop := forall o, Nat.odd o = true -> filled (GT g) o -> Where g e o.

(** the invariant of the running frame at a statement boundary; [sc]: the names in scope *)
Record Inv (I:tinfo) (sc:list nat) (g:ghost) (e:env) : Prop := {
  iv_sync : Reach g0 g;
  iv_nd : nd e;
  iv_vnd : NoDup (map fst (vm g));
  iv_lt : forall v c, alook (vm g) v = Some c -> c < nv g;
  iv_has : forall v, in_force e v = true -> alook (eo e) v = None -> exists c, alook (vm g) v = Some c;
  iv_sc : forall v c, alook (vm g) v = Some c -> In v sc;
  iv_force : forall v, in_force e v = true -> In v sc;
  iv_vst : vstack g = repeat None (length (decl e));
  iv_objs : forall v, alook (eo e) v <> None -> tlookup (vars I) v = None;
  iv_deep : forall x v c, In x (stk (bks g)) -> In (v,c) (f_vm (snd x)) -> c < nv g;
  iv_cov : Cov e g;
  iv_own : nown (GT g) }.

(* ---------- the state and the log ---------- *)
Lemma sync_st : forall g, Reach g0 g -> GT g = st (rev (evs g)) (length (evs g)).
Proof. intros g (l & A & B & _ & _). change (evs g0) with (@nil event) in A. rewrite app_nil_r in A.
  rewrite B, A, rev_involutive, length_rev. unfold st. rewrite firstn_all. reflexivity. Qed.
Lemma sync_even : forall g, Reach g0 g -> evenrefs (GT g).
Proof. intros g H. apply (reach_even H). intro u. reflexivity. Qed.

Definition CovE (s:state) (x:lentry) : Prop := forall o, Nat.odd o = true -> filled s o ->
  named_cell (efr x) (evms x) o = true \/ exists r, In r (esl x) /\ o = vobj r.
Definition LogOk (g:ghost) (L:ulog) : Prop :=
  Forall (fun x => en x <= length (evs g) /\ CovE (st (rev (evs g)) (en x)) x /\ nown (st (rev (evs g)) (en x))
    /\ fmt (skipn (en x) (rev (evs g)))) L.
Lemma log_reach : forall g g' L, Reach g g' -> LogOk g L -> LogOk g' L.
Proof. intros g g' L (l & A & _ & [_ Fm] & _) H. eapply Forall_impl; [|exact H]. intros x (Le & C & N & Fx). rewrite A.
  split; [rewrite length_app; lia|]. rewrite rev_app_distr, rev_involutive.
  replace (st (rev (evs g) ++ l) (en x)) with (st (rev (evs g)) (en x)).
  - split; [exact C|]. split; [exact N|]. rewrite skipn_app. apply fmt_app; [exact Fx|]. rewrite length_rev. replace (en x - length (evs g)) with 0 by lia. exact Fm.
  - unfold st. rewrite firstn_app, length_rev. replace (en x - length (evs g)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. Qed.

(** the frames of the walk and those of the ghost are the same *)
Definition Kok (K:list (nat*env)) (g:ghost) : Prop := map snd K = map fst (stk (bks g)).

Lemma named_in : forall fs vms f m o, In (f,m) (combine fs vms) -> named (snd f) m o -> named_cell fs vms o = true.
Proof. intros fs vms f m o I (v & c & -> & A & B). unfold named_cell. apply existsb_exists. exists (f,m). split; [exact I|].
  apply existsb_exists. exists (v,c). cbn [fst snd]. split; [exact (alook_In _ _ A)|]. rewrite Nat.eqb_refl. cbn [andb].
  unfold bnd in B. destruct (alook (ev (snd f)) v); [reflexivity|congruence]. Qed.
Lemma log_note : forall I sc g e K fr p lap L, Inv I sc g e -> Kok K g -> LogOk g L -> LogOk g (note g p lap ((fr,e)::K) L).
Proof. intros I sc g e K fr p lap L V Kk H. constructor; [|exact H]. cbn [en]. split; [apply le_n|].
  rewrite <- (sync_st (iv_sync V)). split; [|split; [exact (iv_own V)|rewrite skipn_all2 by (rewrite length_rev; apply le_n); apply fmt_nil]]. intros o Od F. cbn [efr evms]. destruct (iv_cov V Od F) as [N|[D|R]].
  - left. eapply named_in with (f := (fr,e)) (m := vm g); [left; reflexivity|exact N].
  - left. destruct D as (x & Ix & N). unfold Kok in Kk. clear H V F. destruct x as [ex fx]. cbn [fst snd] in N.
    assert (C : exists f, In (f, f_vm fx) (combine K (map (fun x => f_vm (snd x)) (stk (bks g)))) /\ snd f = ex).
    { revert K Kk Ix. generalize (stk (bks g)). induction l as [|y l IH]; intros K Kk Ix; [destruct Ix|].
      destruct K as [|f K]; [discriminate Kk|]. cbn [map] in Kk. injection Kk as Q Kk. cbn [map combine].
      destruct Ix as [->|Ix]; [exists f; split; [left; reflexivity|exact Q]|].
      destruct (IH K Kk Ix) as (f' & A & B). exists f'. split; [right; exact A|exact B]. }
    destruct C as (f & A & B). eapply named_in with (f := f) (m := f_vm fx); [right; exact A|]. rewrite B. exact N.
  - right. apply in_map_iff in R as (r & <- & R). exists r. split; [|reflexivity]. unfold esl. cbn [ers efr map combine flat_map fst snd].
    unfold rslots in R. apply in_app_or in R as [R|R]; apply in_or_app; [left; exact R|right].
    assert (G : forall l (K0:list (nat*env)), map snd K0 = map fst l -> In r (flat_map (fun x => sblock (fst x) (f_rslot (snd x))) l) ->
              In r (flat_map (fun p => sblock (snd p) (fst p)) (combine (map (fun x => f_rslot (snd x)) l) (map snd K0)))).
    { induction l as [|y l IHl]; intros K0 Q H0; [destruct H0|]. destruct K0 as [|f K0]; [discriminate Q|]. cbn [map] in Q. injection Q as Q1 Q2.
      cbn [map combine flat_map fst snd] in *. apply in_app_or in H0 as [H0|H0]; apply in_or_app; [left; rewrite Q1; exact H0|right; exact (IHl K0 Q2 H0)]. }
    exact (G _ K Kk R). Qed.

(* ---------- what an operation can fill ---------- *)
Lemma reach_fill : forall g g' l, Reach g g' -> Reach g0 g -> evs g' = rev l ++ evs g -> forall o, Nat.odd o = true -> filled (GT g') o ->
  (filled (GT g) o /\ ~ In (EEnd o) l) \/ (exists x, In x l /\ In o (bare_dst x)).
Proof. intros g g' l (l' & A & B & _ & D) S E o Od F.
  assert (Q : l' = l). { rewrite E in A. apply app_inv_tail in A. apply (f_equal (@rev event)) in A. rewrite !rev_involutive in A. symmetry. exact A. }
  subst l'. rewrite B in F. destruct (@fill_run l _ _ o D (sync_even S) Od F) as [H|(a & x & b & -> & H & _)]; [left; exact H|].
  right. exists x. split; [apply in_or_app; right; left; reflexivity|exact H]. Qed.

(** no temporary of a load is filled over events that make none *)
Lemma reach_own : forall g g' l, Reach g g' -> Reach g0 g -> evs g' = rev l ++ evs g -> forall o t, Nat.odd o = true -> In ((o,[0]),t) (sm (GT g')) ->
  (In ((o,[0]),t) (sm (GT g)) /\ ~ In (EEnd o) l) \/ (exists x, In x l /\ In o (own_of x)).
Proof. intros g g' l (l' & A & B & _ & D) S E o t Od F.
  assert (Q : l' = l). { rewrite E in A. apply app_inv_tail in A. apply (f_equal (@rev event)) in A. rewrite !rev_involutive in A. symmetry. exact A. }
  subst l'. rewrite B in F. exact (@own_run l _ _ o t D (sync_even S) Od F). Qed.
Lemma reach_nown : forall g g' l, Reach g g' -> Reach g0 g -> evs g' = rev l ++ evs g -> Forall (fun x => own_of x = []) l -> nown (GT g) -> nown (GT g').
Proof. intros g g' l R S E F N o t Od I. destruct (@reach_own g g' l R S E o t Od I) as [[J _]|(x & Ix & Ox)]; [exact (N o t Od J)|].
  rewrite Forall_forall in F. rewrite (F x Ix) in Ox. destruct Ox. Qed.
Lemma ends_own : forall (A:Type) (f:A -> nat) l, Forall (fun x => own_of x = []) (map (fun c => EEnd (f c)) l).
Proof. intros. apply Forall_forall. intros x I. apply in_map_iff in I as (c & <- & _). reflexivity. Qed.
Lemma move_own : forall src c k tk, Forall (fun x => own_of x = []) (move_ev src (vloc_ c) k tk).
Proof. intros. unfold move_ev. destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k; repeat constructor. Qed.
Lemma mv_own : forall e g w c tk, Forall (fun x => own_of x = []) (mv_var e g w (vloc_ c) tk).
Proof. intros. unfold mv_var. destruct (vkd e w); [apply move_own|constructor]. Qed.

(** what changes of the ghost: events are added whose bare destinations satisfy [T]; names, hidden names, result slots and frames stay *)
Section Grow.
  Variables (n0:nat) (Q:nat -> Prop).
  Definition T (hi o:nat) : Prop := (exists c, o = vobj c /\ n0 <= c < hi) \/ Q o.
  (** a temporary of a load is a fresh one *)
  Definition dk (hi:nat) (x:event) : Prop := (forall o, In o (bare_dst x) -> Nat.odd o = true -> T hi o) /\
    (forall o, In o (own_of x) -> Nat.odd o = true -> exists c, o = vobj c /\ n0 <= c < hi).
  Record Grow (g g1:ghost) : Prop := {
    gr_vm : vm g1 = vm g; gr_vs : vstack g1 = vstack g; gr_rs : rslot g1 = rslot g; gr_stk : stk (bks g1) = stk (bks g);
    gr_nv : nv g <= nv g1; gr_ev : exists l, evs g1 = rev l ++ evs g /\ Forall (dk (nv g1)) l }.
  Lemma T_mono : forall a b o, a <= b -> T a o -> T b o.
  Proof. intros a b o L [(c & E & H)|H]; [left; exists c; split; [exact E|lia]|right; exact H]. Qed.
  Lemma dk_mono : forall a b x, a <= b -> dk a x -> dk b x.
  Proof. intros a b x L [H1 H2]. split; intros o I Od; [eapply T_mono; eauto|]. destruct (H2 o I Od) as (c & E & K). exists c. split; [exact E|lia]. Qed.
  Lemma grow_same : forall g g1, evs g1 = evs g -> vm g1 = vm g -> vstack g1 = vstack g -> rslot g1 = rslot g ->
    stk (bks g1) = stk (bks g) -> nv g <= nv g1 -> Grow g g1.
  Proof. intros. constructor; try assumption. exists []. split; [assumption|constructor]. Qed.
  Lemma grow_refl : forall g, Grow g g. Proof. intro. apply grow_same; auto. Qed.
  Lemma grow_trans : forall a b c, Grow a b -> Grow b c -> Grow a c.
  Proof. intros a b c [A B C D E (l & F & G)] [A' B' C' D' E' (l' & F' & G')]. constructor; try congruence; [lia|].
    exists (l ++ l'). split; [rewrite F', F, rev_app_distr, app_assoc; reflexivity|]. apply Forall_app. split; [|exact G'].
    eapply Forall_impl; [|exact G]. intros x. apply dk_mono. exact E'. Qed.
  Lemma stk_emit : forall l g, stk (bks (emit g l)) = stk (bks g).
  Proof. intros l g. unfold emit. cbn [bks]. generalize (bks g). induction l as [|x l IH]; intro b; [reflexivity|].
    cbn [fold_left]. rewrite IH. destruct x; reflexivity. Qed.
  Lemma grow_emit : forall g l, Forall (dk (nv g)) l -> Grow g (emit g l).
  Proof. intros g l F. constructor; [reflexivity|reflexivity|reflexivity|apply stk_emit|apply le_n|]. exists l. split; [reflexivity|exact F]. Qed.
  Lemma grow_addw : forall g g1, Grow g g1 -> Grow g (add_w g1).
  Proof. intros. eapply grow_trans; [exact H|]. apply grow_same; auto. Qed.
  (** a fresh binding object *)
  Lemma grow_fresh : forall g g1 l, Grow g g1 -> n0 <= nv g1 -> Forall (dk (S (nv g1))) l ->
    Grow g (emit (mkG (evs g1) (vm g1) (vstack g1) (S (nv g1)) (rslot g1) (bks g1)) l).
  Proof. intros g g1 l H L F. eapply grow_trans; [exact H|].
    eapply grow_trans; [|apply grow_emit; exact F]. apply grow_same; try reflexivity. cbn [nv]. lia. Qed.
  Lemma T_fresh : forall c hi, n0 <= c -> c < hi -> T hi (vobj c).
  Proof. intros. left. exists c. split; [reflexivity|lia]. Qed.

  Definition okdst (hi:nat) (dst:locus) : Prop := (names (snd dst) = true -> Nat.odd (fst dst) = true -> T hi (fst dst)) /\
    (forall o, In o (dst0 dst) -> Nat.odd o = true -> exists c, o = vobj c /\ n0 <= c < hi).
  Lemma ok_cell : forall hi c, T hi (vobj c) -> okdst hi (vloc_ c).
  Proof. intros hi c H. split; [intros _ _; exact H|intros o []]. Qed.
  Lemma ok_src : forall hi l, good_src l -> okdst hi l.
  Proof. intros hi l G. split.
    - destruct G as [E|E]; intros N Od; [rewrite <- Nat.negb_odd, Od in E; discriminate E|rewrite N in E; discriminate E].
    - intros o I Od. exfalso. destruct l as [d sp]. unfold dst0 in I. cbn [fst snd] in *. destruct sp as [|[[|f]|] [|x r]]; try destruct I as [<-|[]]; try destruct I.
      destruct G as [E|E]; cbn [fst snd] in E; [rewrite <- Nat.negb_odd, Od in E; discriminate E|discriminate E]. Qed.
  Lemma dk_dst : forall hi x dst, okdst hi dst -> bare_dst x = (if names (snd dst) then [fst dst] else []) -> own_of x = dst0 dst -> dk hi x.
  Proof. intros hi x dst [H H2] E E2. split; [|rewrite E2; exact H2]. intros o I Od. rewrite E in I. destruct (names (snd dst)) eqn:N; [|destruct I]. destruct I as [<-|[]]. exact (H eq_refl Od). Qed.
  Lemma dk_none : forall hi x, bare_dst x = [] -> dk hi x.
  Proof. intros hi x E. split; intros o I; [|apply own_sub in I]; rewrite E in I; destruct I. Qed.
  Lemma dk_move : forall hi src dst k tk, okdst hi dst -> Forall (dk hi) (move_ev src dst k tk).
  Proof. intros hi src dst k tk H.
    assert (A : forall x, bare_dst x = (if names (snd dst) then [fst dst] else []) -> own_of x = dst0 dst -> dk hi x) by (intros; eapply dk_dst; eauto).
    assert (B : forall x, bare_dst x = [] -> dk hi x) by (intros; apply dk_none; assumption).
    unfold move_ev. destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k;
      repeat (apply Forall_cons); try apply Forall_nil; try (apply A; reflexivity); apply B; reflexivity. Qed.
  Lemma dk_mv : forall hi e g w dst tk, okdst hi dst -> Forall (dk hi) (mv_var e g w dst tk).
  Proof. intros. unfold mv_var. destruct (vkd e w); [apply dk_move; assumption|constructor]. Qed.

  Lemma grow_def_new : forall g g1 v k tk mk0, Grow g g1 -> n0 <= nv g1 -> T (nv g1) (vobj (vc g1 v)) ->
    (forall hi d, nv g1 <= hi -> okdst hi d -> Forall (dk hi) (mk0 d)) -> Grow g (def_new g1 v k tk mk0).
  Proof. intros g g1 v k tk mk0 H L Tv M.
    assert (Plain : Grow g (emit g1 (mk0 (vloc_ (vc g1 v))))).
    { eapply grow_trans; [exact H|]. apply grow_emit, M; [apply le_n|]. apply ok_cell, Tv. }
    unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try exact Plain.
    cbn [gfresh]. apply grow_fresh; [exact H|exact L|]. apply Forall_app. split.
    - apply M; [lia|]. apply ok_cell, T_fresh; [exact L|lia].
    - apply dk_move, ok_cell. eapply T_mono; [|exact Tv]. lia. Qed.
  Lemma grow_load : forall g g1 lc v k tk, Grow g g1 -> n0 <= nv g1 -> T (nv g1) (vobj (vc g1 v)) -> Grow g (load_ev g1 lc v k tk).
  Proof. intros g g1 lc v k tk H L Tv.
    assert (Plain : Grow g (emit g1 (move_ev lc (vloc_ (vc g1 v)) k tk))).
    { eapply grow_trans; [exact H|]. apply grow_emit, dk_move, ok_cell, Tv. }
    unfold load_ev. destruct k; try exact Plain. destruct tk as [[]|]; try exact Plain.
    cbn [gfresh]. apply grow_fresh; [exact H|exact L|]. constructor.
    - eapply dk_dst with (dst := vloc_ (nv g1)); [apply ok_cell, T_fresh; [exact L|lia]|reflexivity|reflexivity].
    - apply dk_move, ok_cell. eapply T_mono; [|exact Tv]. lia. Qed.

  Lemma grow_tload : forall g lc g2 lc2, tload g lc = (g2, lc2) -> good_src lc -> n0 <= nv g -> Grow g g2.
  Proof. intros g lc g2 lc2 H Gs L. unfold tload in H.
    destruct (evl (GT g) lc) as [[q ?]|]; [|injection H as <- <-; apply grow_refl].
    destruct (look (sm (GT g)) q) as [y|]; [|injection H as <- <-; apply grow_refl].
    match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; apply grow_refl|].
    cbv zeta in H. match type of H with (if ?c then _ else _) = _ => destruct c eqn:Tx end.
    - injection H as <- <-. apply grow_emit. constructor; [|constructor]. apply dk_none. cbn [bare_dst]. apply andb_prop in Tx as [Tx _]. rewrite Tx.
      assert (No : own_cell q lc = false); [|rewrite No; reflexivity]. unfold own_cell. destruct Gs as [Ev|Nm].
      + rewrite <- Nat.negb_even, Ev. reflexivity.
      + destruct (snd lc) as [|[f|] [|x r]]; try discriminate Nm; apply andb_false_r.
    - cbn [gfresh] in H. injection H as <- <-. unfold adopt.
      match goal with |- Grow g (emit (emit ?g1 ?l1) ?l2) => change (emit (emit g1 l1) l2) with (mkG (rev l2 ++ rev l1 ++ evs g1) (vm g1) (vstack g1) (nv g1) (rslot g1) (fold_left book l2 (fold_left book l1 (bks g1)))) end.
      constructor; [reflexivity|reflexivity|reflexivity|cbn [bks]; unfold cut_evs; match goal with |- context [if tx ?x then [_] else _] => destruct (tx x) end; reflexivity|cbn [nv]; lia|].
      + cbn [evs]. match goal with |- exists l, rev ?l2 ++ rev ?l1 ++ evs g = _ /\ _ => exists (l1 ++ l2) end. split; [rewrite rev_app_distr, <- app_assoc; reflexivity|].
        apply Forall_app. split.
        { unfold cut_evs. match goal with |- context [tx ?x] => destruct (tx x) eqn:Tx0 end; [|constructor; [apply dk_none; reflexivity|constructor]].
          constructor; [apply dk_none; reflexivity|]. constructor; [|constructor]. apply dk_none. cbn [bare_dst]. rewrite Tx0.
          assert (No : own_cell q lc = false); [|rewrite No; reflexivity]. unfold own_cell. destruct Gs as [Ev|Nm].
          + rewrite <- Nat.negb_even, Ev. reflexivity.
          + destruct (snd lc) as [|[f|] [|x r]]; try discriminate Nm; apply andb_false_r. }
        constructor; [|constructor]. split; intros o I Od; [|apply own_sub in I]; cbn [bare_dst nv] in *;
        (match type of I with context [if ?c then _ else _] => destruct c end; [destruct I|]); destruct I as [<-|[]]; cbn [own_p fst];
        [apply T_fresh; [exact L|lia]|].
        exists (nv g). split; [reflexivity|lia]. Qed.
  Lemma grow_tres : forall e pl g sg g1 lc r s1, tres e g pl sg = (g1, lc, r, s1) -> n0 <= nv g -> Grow g g1.
  Proof. intros e. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 H L; cbn [tres] in H.
    - injection H as <- _ _ _. apply grow_refl.
    - injection H as <- _ _ _. apply grow_refl.
    - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:T0. pose proof (IH _ _ _ _ _ _ T0 L) as G0.
      destruct r0 as [[l orig]|]; [|injection H as <- _ _ _; exact G0].
      destruct (cellv s0 l) as [[|[] [o0 p0] lam f]|]; try (injection H as <- _ _ _; exact G0);
        (destruct (tload g0' lc0) as [g2 lc2] eqn:Tl; injection H as <- _ _ _;
         exact (grow_trans G0 (@grow_tload _ _ _ _ Tl (@tres_src _ _ _ _ _ _ _ _ T0) (Nat.le_trans _ _ _ L (gr_nv G0))))). Qed.
End Grow.

(* ---------- what a leaf statement binds ---------- *)
Lemma bnd_aset : forall e v x e' u, ev e' = aset (ev e) v x -> bnd e u -> bnd e' u.
Proof. intros e v x e' u E H. unfold bnd in *. rewrite E, Resolve.alook_aset. destruct (Nat.eqb v u); [discriminate|exact H]. Qed.
Lemma bnd_define : forall e v x s e' s', define e v x s = (Some e', s') -> (forall u, bnd e u -> bnd e' u) /\ bnd e' v.
Proof. intros e v x s e' s' H. unfold define in H. destruct (in_force e v); [|discriminate H]. unfold mret in H. injection H as <- _.
  split.
  - intros u. apply (@bnd_aset e v (conv (vtk e v) x)). reflexivity.
  - unfold bnd. cbn [env_set ev]. rewrite Resolve.alook_aset, Nat.eqb_refl. discriminate. Qed.
Lemma bnd_rdt : forall e w tk s xe s', rdt e w tk s = (Some xe, s') -> forall u, bnd e u -> bnd (snd xe) u.
Proof. intros e w tk s xe s' H u B. unfold rdt in H. destruct (alook (ev e) w) as [[|k l lam f]|]; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- _. cbn [snd].
  match goal with |- bnd (if ?c then _ else _) _ => destruct c end; [|exact B]. eapply bnd_aset; [reflexivity|exact B]. Qed.
Lemma bnd_rd : forall e w mv s xe s', rd e w mv s = (Some xe, s') -> forall u, bnd e u -> bnd (snd xe) u.
Proof. intros e w mv s xe s' H u B. unfold rd in H. destruct (alook (ev e) w) as [[|k l lam f]|]; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- _. cbn [snd].
  match goal with |- bnd (if ?c then _ else _) _ => destruct c end; [|exact B]. eapply bnd_aset; [reflexivity|exact B]. Qed.

Definition leafp (s:stmt) : Prop := match s with SObj _ _ | SDecl _ _ | SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end.
End WithTable.
Ltac inv H :=
  repeat (match type of H with
          | mbind ?m ?k ?s = _ => unfold mbind at 1 in H; let E := fresh "Em" in destruct (m s) as [[?x|] ?s'] eqn:E; [|discriminate H]
          | (if ?c then _ else _) ?s = _ => let E := fresh "Ec" in destruct c eqn:E
          | deadderef ?s = _ => discriminate H
          | mabort ?s = _ => discriminate H
          | (match ?x with _ => _ end) ?s = _ => let E := fresh "Ex" in destruct x eqn:E
          end).
Section WithTable.
Context {TB:Table}.

Lemma bnd_rdrets : forall vs i e s ys s', rdrets e i vs s = (Some ys, s') -> forall u, bnd e u -> bnd (snd ys) u.
Proof. induction vs as [|w r IH]; intros i e s ys s' H u B; cbn [rdrets] in H; [unfold mret in H; injection H as <- _; exact B|].
  unfold mbind at 1 in H. destruct (rdt e w (tkind (ret_ty (ert e) i)) s) as [[xe|] s1] eqn:R; [|discriminate H].
  unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
  exact (IH _ _ _ _ _ R2 u (bnd_rdt _ _ _ R B)). Qed.
Lemma leaf_bnd : forall (Q:prog) I rt f s e sg e1 sg1, leafp s -> wf_stmt Q I rt s = true ->
  exec_s Q (S f) s e sg = (Some e1, sg1) ->
  (forall u, bnd e u -> bnd e1 u) /\ (forall v, In v (st_defs s) -> bnd e1 v).
Proof. intros Q I rt f s e sg e1 sg1 Pl Wf0 H.
  assert (Df : forall e0 v x s0 e' s', define e0 v x s0 = (Some e', s') -> (forall u, bnd e u -> bnd e0 u) ->
             (forall u, bnd e u -> bnd e' u) /\ (forall u, In u [v] -> bnd e' u)).
  { intros e0 v x s0 e' s' D M. destruct (@bnd_define _ _ _ _ _ _ D) as [A B]. split; [auto|]. intros u [<-|[]]. exact B. }
  assert (R0 : forall u, bnd e u -> bnd e u) by auto.
  assert (Nd : forall (e':env), (forall u, bnd e u -> bnd e' u) -> (forall u, bnd e u -> bnd e' u) /\ (forall u:nat, In u [] -> bnd e' u)).
  { intros e' A. split; [exact A|intros u []]. }
  destruct s; try (exfalso; exact Pl); try discriminate Wf0; cbn [exec_s] in H; cbn [st_defs].
  - inv H. unfold mret in H. injection H as <- _. apply Nd, R0.
  - inv H. unfold mret in H. injection H as <- _. apply Nd, R0.
  - inv H; exact (Df _ _ _ _ _ _ H R0).
  - unfold mbind at 1 in H. destruct (rdt e w (vtk e v) sg) as [[xe|] s1] eqn:R; [|discriminate H].
    exact (Df _ _ _ _ _ _ H (bnd_rdt _ _ _ R)).
  - inv H; exact (Df _ _ _ _ _ _ H R0).
  - unfold mbind at 1 in H. destruct (rdt e w (ptk e p) sg) as [[xe|] s1] eqn:R; [|discriminate H].
    inv H. unfold mret in H. injection H as <- _. apply Nd. exact (bnd_rdt _ _ _ R).
  - unfold mbind at 1 in H. destruct (rdt e w (tkind (Some global_ty)) sg) as [[xe|] s1] eqn:R; [|discriminate H].
    inv H. unfold mret in H. injection H as <- _. apply Nd. exact (bnd_rdt _ _ _ R).
  - inv H; exact (Df _ _ _ _ _ _ H R0).
  - inv H; exact (Df _ _ _ _ _ _ H R0).
  - unfold mbind at 1 in H. destruct (rd e w false sg) as [[xe|] s1] eqn:R; [|discriminate H].
    inv H. exact (Df _ _ _ _ _ _ H (bnd_rd _ _ _ R)).
  - inv H; exact (Df _ _ _ _ _ _ H R0).
  - inv H; exact (Df _ _ _ _ _ _ H R0).
  - (* SAcc *) destruct m; inv H; unfold mret in H; injection H as <- _; apply Nd, R0.
  - unfold mbind at 1 in H. destruct (rdrets e 0 vs sg) as [[ye|] s1] eqn:R; [|discriminate H].
    unfold mret in H. injection H as <- _. apply Nd. intros u B. exact (@bnd_rdrets _ _ _ _ _ _ R u B).
  - (* SRSet *)
    unfold mbind at 1 in H. match type of H with context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[lc|] s0] eqn:L0; [|discriminate H] end.
    inv H. unfold mret in H. injection H as <- _. apply Nd, R0.
  - (* SRPut *)
    unfold mbind at 1 in H. match type of H with context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[lc|] s0] eqn:L0; [|discriminate H] end.
    unfold mbind at 1 in H. match type of H with context [rdt ?a ?b ?c s0] => destruct (rdt a b c s0) as [[xe|] s1] eqn:R; [|discriminate H] end.
    inv H. unfold mret in H. injection H as <- _. apply Nd. exact (bnd_rdt _ _ _ R).
  - (* SRTake *) inv H; exact (Df _ _ _ _ _ _ H R0).
  - destruct (alook (ev e) v) as [x0|] eqn:Ev; unfold mret in H; injection H as <- _; apply Nd; [|exact R0].
    intros u B. eapply bnd_aset; [reflexivity|exact B].
  - (* SExit *) destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- _. apply Nd, R0.
Qed.

(* ---------- the events of a leaf statement ---------- *)
Lemma atom_grow : forall (Q:prog) I rt f s e g sg e1 sg1, leafp s -> wf_stmt Q I rt s = true ->
  exec_s Q (S f) s e sg = (Some e1, sg1) ->
  Grow (nv g) (fun o => (exists v, In v (st_defs s) /\ o = vobj (vc g v)) \/ (exists l j, s = SRet l /\ j < length l /\ o = vobj (rslot g + j))) g (atom s e g sg e1 sg1).
Proof. intros Q I rt f s e g sg e1 sg1 Pl Wf0 X.
  set (P := fun o => (exists v, In v (st_defs s) /\ o = vobj (vc g v)) \/ (exists l j, s = SRet l /\ j < length l /\ o = vobj (rslot g + j))).
  assert (Td : forall hi g1 v, vm g1 = vm g -> In v (st_defs s) -> T (nv g) P hi (vobj (vc g1 v))).
  { intros hi g1 v E Iv. right. left. exists v. split; [exact Iv|]. unfold vc. rewrite E. reflexivity. }
  assert (Fr : forall g1 hi, Grow (nv g) P g g1 -> nv g < hi -> T (nv g) P hi (vobj (nv g))).
  { intros. apply T_fresh; [apply le_n|assumption]. }
  assert (Rf : forall g1, Grow (nv g) P g g1 -> Grow (nv g) P g g1) by auto.
  assert (Em : forall g1 l, Grow (nv g) P g g1 -> Forall (dk (nv g) P (nv g1)) l -> Grow (nv g) P g (emit g1 l)).
  { intros g1 l G F. eapply grow_trans; [exact G|]. apply grow_emit, F. }
  assert (No : forall hi x, bare_dst x = [] -> dk (nv g) P hi x) by (intros; apply dk_none; assumption).
  assert (Wr : forall g1 pl g2 lc r s1, tplace e g1 pl sg = (g2, lc, r, s1) -> Grow (nv g) P g g1 -> Grow (nv g) P g g2).
  { intros g1 pl g2 lc r s1 T0 G. unfold tplace in T0. eapply grow_trans; [exact G|].
    exact (@grow_tres (nv g) P _ _ _ _ _ _ _ _ T0 (gr_nv G)). }
  pose proof (grow_refl (nv g) P g) as G0.
  destruct s; try (exfalso; exact Pl); try discriminate Wf0; cbn [atom].
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (Wr _ _ _ _ _ _ T0 G0) as G1.
    apply grow_addw, Em; [exact G1|]. constructor; [apply No; reflexivity|constructor].
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (Wr _ _ _ _ _ _ T0 G0) as G1.
    apply Em; [exact G1|]. constructor; [apply No; reflexivity|constructor].
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (Wr _ _ _ _ _ _ T0 G0) as G1.
    assert (Gs : r <> None -> good_src lc).
    { assert (E0 : evenrefs (GT g) -> True) by auto. clear E0. revert T0. unfold tplace. generalize (chosen p sg) (let (_, s) := elems_pl p sg in s).
      intros pl sg0 T0 N. clear -T0 N. revert g sg0 g1 lc r s1 T0 N. induction pl as [o q|u q|c IH q]; intros g sg0 g1 lc r s1 H N; cbn [tres] in H.
      - injection H as _ <- _ _. left. apply even_oobj.
      - injection H as _ <- <- _. right. cbn [snd]. revert N. destruct (alook (ev e) u) as [[|[] [o0 p0] lam fm]|]; cbn [fst snd]; intro N;
          try (exfalso; apply N; reflexivity); apply (names_dr [] (fields q)).
      - destruct (tres e g c sg0) as [[[g0' lc0] r0] s0] eqn:T1. destruct r0 as [[l orig]|]; [|injection H as _ _ <- _; congruence].
        destruct (cellv s0 l) as [[|[] [o0 p0] lam f0]|]; try (injection H as _ _ <- _; congruence);
          (destruct (tload g0' lc0) as [g2 lc2]; injection H as _ <- _ _; right; cbn [snd]; apply names_dr). }
    cbn [exec_s] in X. unfold mbind at 1 in X. destruct (res e p sg) as [[le|] s'] eqn:Rs; [|discriminate X].
    assert (Gl : good_src lc) by (apply Gs; eapply res_way; eassumption).
    assert (Mk : forall b hi d, nv g1 <= hi -> okdst (nv g) P hi d -> Forall (dk (nv g) P hi) [EMake d lc b]).
    { intros b hi d _ Ok. constructor; [|constructor]. eapply dk_dst with (dst := d); [exact Ok|reflexivity|reflexivity]. }
    assert (Iv : In v (st_defs (SRef v k p))) by (left; reflexivity).
    destruct k.
    + apply grow_def_new; [|exact (gr_nv G1)|apply Td; [exact (gr_vm G1)|exact Iv]|intros hi d; apply Mk].
      eapply grow_trans; [exact G1|]. apply grow_same; auto.
    + apply grow_def_new; [exact G1|exact (gr_nv G1)|apply Td; [exact (gr_vm G1)|exact Iv]|intros hi d; apply Mk].
    + apply grow_def_new; [exact G1|exact (gr_nv G1)|apply Td; [exact (gr_vm G1)|exact Iv]|intros hi d; apply Mk].
    + apply Em; [exact G1|]. constructor; [apply No; reflexivity|constructor; [apply No; reflexivity|constructor]].
    + apply grow_def_new; [|exact (gr_nv G1)|apply Td; [exact (gr_vm G1)|exact Iv]|intros hi d; apply Mk].
      eapply grow_trans; [exact G1|]. apply grow_same; auto.
  - apply Em; [exact G0|]. apply dk_mv, ok_cell, Td; [reflexivity|left; reflexivity].
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (Wr _ _ _ _ _ _ T0 G0) as G1.
    destruct r as [[l orig]|]; [|exact G1]. destruct (tload g1 lc) as [g2 lc2] eqn:Tl.
    assert (G2 : Grow (nv g) P g g2) by (eapply grow_trans; [exact G1|exact (@grow_tload (nv g) P _ _ _ _ Tl (@tres_src _ _ _ _ _ _ _ _ T0) (gr_nv G1))]).
    destruct (cellv s1 l) as [[|k cl lam cf]|]; try exact G2.
    assert (G3 : Grow (nv g) P g (load_ev g2 lc2 v k (vtk e v))).
    { apply grow_load; [exact G2|exact (gr_nv G2)|apply Td; [exact (gr_vm G2)|left; reflexivity]]. }
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply grow_addw|]; exact G3.
  - cbn [exec_s] in X. unfold mbind at 1 in X. destruct (rdt e w (ptk e p) sg) as [[xe|] s2] eqn:R; [|discriminate X].
    destruct (tplace (snd xe) g p s2) as [[[g1 lc] r] s1] eqn:T0.
    assert (G1 : Grow (nv g) P g g1).
    { unfold tplace in T0. exact (@grow_tres (nv g) P _ _ _ _ _ _ _ _ T0 (le_n _)). }
    apply grow_addw, Em; [exact G1|]. apply dk_mv, ok_src.
    unfold mbind at 1 in X. destruct (res (snd xe) p s2) as [[le|] s'] eqn:Rs; [|discriminate X].
    pose proof (@res_way _ _ g _ _ _ Rs _ _ _ _ T0) as N. unfold tplace in T0. revert T0 N. generalize (chosen p s2) (let (_, s) := elems_pl p s2 in s).
    intros pl sg0 T0 N. clear -T0 N. set (e0 := snd xe) in *. clearbody e0. revert g sg0 g1 lc r s1 T0 N.
    induction pl as [o q|u q|c IH q]; intros g sg0 g1 lc r s1 H N; cbn [tres] in H.
    + injection H as _ <- _ _. left. apply even_oobj.
    + injection H as _ <- <- _. right. cbn [snd]. revert N. destruct (alook (ev e0) u) as [[|[] [o0 p0] lam fm]|]; cbn [fst snd]; intro N;
        try (exfalso; apply N; reflexivity); apply (names_dr [] (fields q)).
    + destruct (tres e0 g c sg0) as [[[g0' lc0] r0] s0] eqn:T1. destruct r0 as [[l orig]|]; [|injection H as _ _ <- _; congruence].
      destruct (cellv s0 l) as [[|[] [o0 p0] lam f0]|]; try (injection H as _ _ <- _; congruence);
        (destruct (tload g0' lc0) as [g2 lc2]; injection H as _ <- _ _; right; cbn [snd]; apply names_dr).
  - apply grow_addw, Em; [exact G0|]. apply dk_mv, ok_src. left. apply even_oobj.
  - destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl.
    pose proof (@grow_tload (nv g) P _ _ _ _ Tl (or_introl (even_oobj _)) (le_n _)) as G2.
    destruct (cellv sg (gid sg, [])) as [[|k cl lam cf]|]; try exact G2.
    apply grow_load; [exact G2|exact (gr_nv G2)|apply Td; [exact (gr_vm G2)|left; reflexivity]].
  - apply grow_def_new; [exact G0|apply le_n|apply Td; [reflexivity|left; reflexivity]|].
    intros hi d _ Ok. constructor; [|constructor]. eapply dk_dst with (dst := d); [exact Ok|reflexivity|reflexivity].
  - apply Em; [exact G0|]. constructor; [apply No; reflexivity|constructor; [apply No; reflexivity|constructor]].
  - apply Em; [exact G0|]. constructor; [apply No; reflexivity|constructor].
  - destruct (alook (ev e) r) as [[|k0 l lam fm]|]; try exact G0.
    assert (Mk : forall b hi d, nv g <= hi -> okdst (nv g) P hi d -> Forall (dk (nv g) P hi) [EWild d b (eloc l)]).
    { intros b hi d _ Ok. constructor; [|constructor]. eapply dk_dst with (dst := d); [exact Ok|reflexivity|reflexivity]. }
    assert (Tv : T (nv g) P (nv g) (vobj (vc g v))) by (apply Td; [reflexivity|left; reflexivity]).
    destruct k.
    + apply grow_def_new; [|apply le_n|exact Tv|intros hi d; apply Mk]. apply grow_same; auto.
    + apply grow_def_new; [exact G0|apply le_n|exact Tv|intros hi d; apply Mk].
    + apply grow_def_new; [exact G0|apply le_n|exact Tv|intros hi d; apply Mk].
    + apply Em; [exact G0|]. constructor; [apply No; reflexivity|constructor].
    + apply grow_def_new; [|apply le_n|exact Tv|intros hi d; apply Mk]. apply grow_same; auto.
  - (* SAcc *) match goal with |- context [tplace e g ?q sg] => destruct (tplace e g q sg) as [[[g1 lc] r] s1] eqn:T0 end. pose proof (Wr _ _ _ _ _ _ T0 G0) as G1.
    match goal with |- context [match ?x with AR => _ | _ => _ end] => destruct x end; [|apply grow_addw|apply grow_addw]; (apply Em; [exact G1|]; constructor; [apply No; reflexivity|constructor]).
  - assert (Go : forall l e0 g1 i sg0, Grow (nv g) P g g1 -> (forall j, i <= j < i + length l -> P (vobj (rslot g + j))) -> Grow (nv g) P g (ret_evs e0 g1 i l sg0)).
    { induction l as [|w r IHl]; intros e0 g1 i sg0 G1 Pj; [exact G1|]. cbn [ret_evs]. cbv zeta.
      assert (G2 : Grow (nv g) P g (emit g1 (mv_var e0 g1 w (rloc (rslot g1) i) (tkind (ret_ty (ert e0) i))))).
      { apply Em; [exact G1|]. apply dk_mv, ok_cell. right. rewrite (gr_rs G1). apply Pj. cbn [length]. lia. }
      destruct (rdt e0 w (tkind (ret_ty (ert e0) i)) sg0) as [[xe|] sg1'] eqn:R; [|exact G2].
      apply IHl; [exact G2|]. intros j L. apply Pj. cbn [length]. lia. }
    apply Go; [exact G0|]. intros j L. right. exists vs, j. split; [reflexivity|]. split; [lia|reflexivity].
  - (* SRSet *) exact G0.
  - (* SRPut *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|exact G0].
    match goal with |- context [rdt ?a ?b ?c s1] => destruct (rdt a b c s1) as [[xe|] s2] end; [|exact G0].
    destruct (fst xe) as [|k l lam fm]; [exact G0|].
    assert (Pt : forall x, Grow (nv g) P g (emit (emit g [ERead (vloc_ (vc g w))]) [EPut (eloc cl) x (eloc l)])).
    { intro x. apply Em; [apply Em; [exact G0|]|]; (constructor; [first [apply dk_none; reflexivity|apply No; reflexivity]|constructor]). }
    match goal with |- context [if ?c then _ else _] => destruct c end;
      destruct k; try apply Pt; apply Em; first [apply Pt|exact G0|constructor; [apply No; reflexivity|constructor]].
  - (* SRTake *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|exact G0].
    destruct (cellv sg cl) as [[|k0 l lam fm]|]; try exact G0.
    assert (Mk : forall b hi d, nv g <= hi -> okdst (nv g) P hi d -> Forall (dk (nv g) P hi) [EWild d b (eloc l)]).
    { intros b hi d _ Ok. constructor; [|constructor]. eapply dk_dst with (dst := d); [exact Ok|reflexivity|reflexivity]. }
    match goal with |- context [def_new _ ?z] => assert (Tv : T (nv g) P (nv g) (vobj (vc g z))) by (apply Td; [reflexivity|left; reflexivity]) end.
    match goal with |- context [tribe_of ?k] => destruct k end.
    + apply grow_def_new; [|apply le_n|exact Tv|intros hi d; apply Mk]. apply grow_same; auto.
    + apply grow_def_new; [exact G0|apply le_n|exact Tv|intros hi d; apply Mk].
    + apply grow_def_new; [exact G0|apply le_n|exact Tv|intros hi d; apply Mk].
    + apply Em; [exact G0|]. constructor; [apply No; reflexivity|constructor].
    + apply grow_def_new; [|apply le_n|exact Tv|intros hi d; apply Mk]. apply grow_same; auto.
  - destruct (alook (ev e) v) as [[|]|]; try exact G0; apply Em; [exact G0|]; constructor; [apply No; reflexivity|constructor].
  - exact G0.
Qed.

(* ---------- leaving a scope ---------- *)
Lemma alook_In_nd : forall (A:Type) (l:list (nat*A)) k x, NoDup (map fst l) -> In (k,x) l -> alook l k = Some x.
Proof. induction l as [|[a y] r IH]; intros k x N H; [destruct H|]. cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst. cbn [alook].
  destruct H as [H|H].
  - injection H as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec a k) as [->|Ne]; [|apply IH; assumption]. exfalso. apply Na. apply in_map_iff. exists (k,x). split; [reflexivity|exact H]. Qed.
Lemma end_fill : forall g x o, evenrefs (GT g) -> Nat.odd o = true -> filled (GT (emit g [EEnd x])) o -> filled (GT g) o /\ o <> x.
Proof. intros g x o E Od F. unfold emit in F. cbn [bks fold_left] in F. destruct (book_st (bks g) (EEnd x)) as [S1 _]. rewrite S1 in F.
  destruct (@fill_step (tn (bks g)) (EEnd x) (GT g) o E I Od F) as [[H|[]] N]. split; [exact H|]. intro Q. apply N. rewrite Q. reflexivity. Qed.

Lemma repeat_rev : forall (A:Type) (a:A) n, rev (repeat a n) = repeat a n.
Proof. induction n as [|n IH]; [reflexivity|]. cbn [repeat rev]. rewrite IH.
  clear IH. induction n as [|n IH]; [reflexivity|]. cbn [repeat app]. rewrite IH. reflexivity. Qed.

Definition gk1 (a:env*ghost) (d:dent) : env*ghost :=
  let '(e1,g1) := a in
  let g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end in
  let g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end in
  (unbind e1 d, gunbind g3 (dn d)).
Lemma gkill_eq : forall e n0 g, gkill e n0 g = snd (fold_left gk1 (rev (skipn n0 (decl e))) (e,g)).
Proof. reflexivity. Qed.

Lemma gkill_fold : forall n0 l e1 g, Reach g0 g -> NoDup (map fst (vm g)) -> vstack g = repeat None (n0 + length l) ->
  let g' := snd (fold_left gk1 l (e1,g)) in
  Reach g g' /\ NoDup (map fst (vm g')) /\ vstack g' = repeat None n0 /\ nv g' = nv g /\ rslot g' = rslot g /\ stk (bks g') = stk (bks g)
  /\ (forall v, alook (vm g') v = if smem_ v (map dn l) then None else alook (vm g) v)
  /\ (forall o, Nat.odd o = true -> filled (GT g') o ->
        filled (GT g) o /\ (forall v c, In v (map dn l) -> alook (vm g) v = Some c -> o <> vobj c)).
Proof. intros n0. induction l as [|d l IH]; intros e1 g S0 Nd Vs.
  - cbn. rewrite Nat.add_0_r in Vs. repeat split; try apply reach_refl; auto.
  - cbn [fold_left length map] in *.
    assert (En : forall h x, Reach h (emit h [EEnd x])) by (intros; apply reach_always; repeat constructor).
    set (g2 := match alook (eo e1) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
    set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
    assert (A2 : Reach g g2 /\ vm g2 = vm g /\ vstack g2 = vstack g /\ nv g2 = nv g /\ rslot g2 = rslot g /\ stk (bks g2) = stk (bks g)
                 /\ (forall o, Nat.odd o = true -> filled (GT g2) o -> filled (GT g) o)).
    { unfold g2. destruct (alook (eo e1) (dn d)).
      - repeat split; try apply En; try apply stk_emit. intros o Od F. exact (proj1 (@end_fill _ _ _ (sync_even S0) Od F)).
      - repeat split; try apply reach_refl. auto. }
    destruct A2 as (R2 & V2 & S2 & N2 & Q2 & K2 & F2).
    assert (S02 : Reach g0 g2) by exact (reach_trans S0 R2).
    assert (A3 : Reach g2 g3 /\ vm g3 = vm g /\ vstack g3 = vstack g /\ nv g3 = nv g /\ rslot g3 = rslot g /\ stk (bks g3) = stk (bks g)
                 /\ (forall o, Nat.odd o = true -> filled (GT g3) o ->
                       filled (GT g) o /\ (forall c, alook (vm g) (dn d) = Some c -> o <> vobj c))).
    { unfold g3. rewrite V2. destruct (alook (vm g) (dn d)) as [c|] eqn:Hc.
      - split; [apply En|]. cbn [emit vm vstack nv rslot]. rewrite stk_emit. repeat split; try assumption.
        + apply F2; [assumption|]. exact (proj1 (@end_fill _ _ _ (sync_even S02) H H0)).
        + intros c0 Q. injection Q as <-. exact (proj2 (@end_fill _ _ _ (sync_even S02) H H0)).
      - split; [apply reach_refl|]. repeat split; try assumption; [apply F2; assumption|]. intros ? Q. discriminate Q. }
    destruct A3 as (R3 & V3 & S3 & N3 & Q3 & K3 & F3).
    set (g4 := gunbind g3 (dn d)).
    assert (A4 : g4 = gset g3 (adel (vm g) (dn d)) (repeat None (n0 + length l))).
    { unfold g4, gunbind. rewrite S3, Vs, repeat_rev. replace (n0 + S (length l)) with (S (n0 + length l)) by lia.
      cbn [repeat restore]. rewrite repeat_rev, V3. reflexivity. }
    assert (R4 : Reach g g4).
    { rewrite A4. eapply reach_trans; [exact R2|]. eapply reach_trans; [exact R3|]. apply reach_same; reflexivity. }
    assert (E : gk1 (e1,g) d = (unbind e1 d, g4)) by reflexivity.
    rewrite E.
    specialize (IH (unbind e1 d) g4 (reach_trans S0 R4)). cbv zeta in IH.
    destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8).
    { rewrite A4. cbn [gset vm]. apply Resolve.adel_nd, Nd. }
    { rewrite A4. reflexivity. }
    split; [exact (reach_trans R4 I1)|]. split; [exact I2|]. split; [exact I3|].
    split. { rewrite I4, A4. exact N3. }
    split. { rewrite I5, A4. exact Q3. }
    split. { rewrite I6, A4. exact K3. }
    split.
    + intro v. rewrite I7, A4. cbn [gset vm]. rewrite Resolve.alook_adel by exact Nd.
      change (smem_ v (dn d :: map dn l)) with (Nat.eqb v (dn d) || smem_ v (map dn l)). rewrite (Nat.eqb_sym v (dn d)).
      destruct (Nat.eqb (dn d) v); cbn [orb]; destruct (smem_ v (map dn l)); reflexivity.
    + intros o Od F. destruct (I8 o Od F) as [F4 Ne]. rewrite A4 in F4. change (GT (gset g3 _ _)) with (GT g3) in F4.
      destruct (F3 o Od F4) as [F0 Ne0]. split; [exact F0|]. intros v c Iv Hc.
      destruct (Nat.eq_dec (dn d) v) as [<-|N]; [exact (Ne0 c Hc)|]. destruct Iv as [Iv|Iv]; [contradiction|].
      apply (Ne v c Iv). rewrite A4. cbn [gset vm]. rewrite Resolve.alook_adel by exact Nd.
      destruct (Nat.eqb_spec (dn d) v); [contradiction|exact Hc]. Qed.

Lemma gkill_own : forall l e1 g, Reach g0 g -> nown (GT g) -> nown (GT (snd (fold_left gk1 l (e1,g)))).
Proof. induction l as [|d l IH]; intros e1 g S0 N; [exact N|]. cbn [fold_left].
  assert (En : forall h x, Reach g0 h -> nown (GT h) -> Reach g0 (emit h [EEnd x]) /\ nown (GT (emit h [EEnd x]))).
  { intros h x Sh Nh. assert (R : Reach h (emit h [EEnd x])) by (apply reach_always; repeat constructor). split; [exact (reach_trans Sh R)|].
    apply (@reach_nown h _ [EEnd x] R Sh eq_refl); [repeat constructor|exact Nh]. }
  unfold gk1 at 2.
  set (g2 := match alook (eo e1) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (A2 : Reach g0 g2 /\ nown (GT g2)) by (unfold g2; destruct (alook (eo e1) (dn d)); [apply En; assumption|split; assumption]).
  assert (A3 : Reach g0 g3 /\ nown (GT g3)) by (unfold g3; destruct (alook (vm g2) (dn d)); [apply En; apply A2|exact A2]).
  assert (Q : evs (gunbind g3 (dn d)) = evs g3 /\ bks (gunbind g3 (dn d)) = bks g3) by (unfold gunbind; destruct (rev (vstack g3)); split; reflexivity).
  destruct Q as [Q1 Q2].
  apply IH; [eapply reach_trans; [exact (proj1 A3)|apply reach_same; [exact Q1|rewrite Q2; reflexivity|rewrite Q2; reflexivity]]|rewrite Q2; exact (proj2 A3)]. Qed.

Lemma smem_in : forall v l, smem_ v l = true <-> In v l.
Proof. exact smem_true. Qed.

Lemma block_exit : forall I sc N g1 e e1 sg1 e2 sg2 ds,
  Inv I (sc ++ names_ ds) g1 e1 -> decl e1 = decl e ++ ds -> Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds ->
  (forall v, In v sc -> ~ In v N) -> (forall v, in_decl e v = true -> In v sc) ->
  kill_decl e1 (length (decl e)) sg1 = (Some e2, sg2) ->
  let g2 := snapshot e2 sg2 (gkill e1 (length (decl e)) g1) in
  Inv I sc g2 e2 /\ decl e2 = decl e /\ stk (bks g2) = stk (bks g1) /\ rslot g2 = rslot g1 /\ nv g2 = nv g1.
Proof. intros I sc N g1 e e1 sg1 e2 sg2 ds V D F Fr Dc Kd g2.
  assert (Nd1 : nd e1) by exact (iv_nd V).
  assert (D3 : forall v, in_force e1 v = true -> In v sc \/ In v (names_ ds)).
  { intros v H. apply in_app_or. exact (iv_force V _ H). }
  destruct (@kill_post e e1 sg1 e2 sg2 ds sc N Nd1 D F D3 Fr Dc Kd) as (P1 & P2 & P3 & P4 & P5 & P6).
  destruct (@kill_decl_env _ _ _ _ _ Kd) as (K1 & K2 & _ & _).
  assert (Sk : skipn (length (decl e)) (decl e1) = ds).
  { rewrite D, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Sk in K1, K2.
  assert (Fd : Forall (fun d => dsv d = None /\ dso d = None) (rev ds)).
  { apply Forall_rev. eapply Forall_impl; [|exact F]. intros d (_ & H). exact H. }
  destruct (@ub_spec (rev ds) e1 Nd1 Fd) as (_ & Uev & Ueo).
  assert (Vs : vstack g1 = repeat None (length (decl e) + length (rev ds))).
  { rewrite (iv_vst V), D, length_app, length_rev. reflexivity. }
  destruct (@gkill_fold (length (decl e)) (rev ds) e1 g1 (iv_sync V) (iv_vnd V) Vs) as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  rewrite <- Sk, <- gkill_eq in G1, G2, G3, G4, G5, G6, G7, G8. rewrite Sk in G7, G8. fold (names_ (rev ds)) in G7, G8, Uev, Ueo.
  set (g' := gkill e1 (length (decl e)) g1) in *.
  assert (Sm : forall v, smem_ v (names_ (rev ds)) = true <-> In v (names_ ds)).
  { intro v. rewrite smem_in. unfold names_. rewrite map_rev. symmetry. apply in_rev. }
  assert (Nsc : forall v, In v sc -> smem_ v (names_ (rev ds)) = false).
  { intros v Iv. apply not_true_iff_false. intro H. apply Sm in H. apply (Fr v Iv). unfold names_ in H.
    apply in_map_iff in H as (d & <- & Id). rewrite Forall_forall in F. exact (proj1 (F d Id)). }
  assert (Ev : forall v, In v sc -> alook (ev e2) v = alook (ev e1) v).
  { intros v Iv. rewrite K1, Uev, (Nsc v Iv). reflexivity. }
  assert (Eo : forall v, alook (eo e2) v <> None -> alook (eo e1) v <> None).
  { intros v H. rewrite K2, Ueo in H. destruct (smem_ v (names_ (rev ds))); [congruence|exact H]. }
  split; [|split; [exact P2|split; [exact G6|split; [exact G5|exact G4]]]].
  change (vm g2) with (vm g'). constructor.
  - eapply reach_trans; [exact (iv_sync V)|]. eapply reach_trans; [exact G1|]. apply reach_same; reflexivity.
  - exact P3.
  - exact G2.
  - intros v c H. change (nv g2) with (nv g'). rewrite G4. change (vm g2) with (vm g') in H. rewrite G7 in H.
    destruct (smem_ v (names_ (rev ds))); [discriminate H|]. exact (iv_lt V _ H).
  - intros v H He. pose proof (P1 v H) as Iv. change (vm g2) with (vm g'). rewrite G7, (Nsc v Iv).
    apply (iv_has V).
    + unfold in_force, in_decl in *. apply orb_true_iff in H as [H|H].
      * apply orb_true_iff in H as [H|H].
        -- rewrite D, existsb_app, <- P2, H. reflexivity.
        -- rewrite (Ev v Iv) in H. rewrite H, orb_true_r. reflexivity.
      * rewrite (P5 v Iv) in H. rewrite H, orb_true_r. reflexivity.
    + rewrite <- (P5 v Iv). exact He.
  - intros v c H. change (vm g2) with (vm g') in H. rewrite G7 in H.
    destruct (smem_ v (names_ (rev ds))) eqn:S0; [discriminate H|].
    pose proof (iv_sc V _ H) as Iv. apply in_app_or in Iv as [Iv|Iv]; [exact Iv|]. apply Sm in Iv. congruence.
  - exact P1.
  - exact (eq_trans G3 (f_equal (fun l => repeat None (length l)) (eq_sym P2))).
  - intros v H. exact (iv_objs V _ (Eo v H)).
  - intros x v c Ix Ic. change (nv g2) with (nv g'). rewrite G4. change (stk (bks g2)) with (stk (bks g')) in Ix. rewrite G6 in Ix.
    exact (iv_deep V _ _ _ Ix Ic).
  - intros o Od Fi. change (GT g2) with (GT g') in Fi. destruct (G8 o Od Fi) as [F1 Ne].
    destruct (iv_cov V Od F1) as [(v & c & Q & A & B)|[H|H]].
    + left. exists v, c. split; [exact Q|]. destruct (smem_ v (names_ (rev ds))) eqn:S0.
      * exfalso. exact (Ne v c (proj1 (smem_in _ _) S0) A Q).
      * split; [change (vm g2) with (vm g'); rewrite G7, S0; exact A|]. unfold bnd in *. rewrite K1, Uev, S0. exact B.
    + right. left. destruct H as (x & Ix & H). exists x. split; [change (stk (bks g2)) with (stk (bks g')); rewrite G6; exact Ix|exact H].
    + right. right. unfold rslots in *. change (rslot g2) with (rslot g'). change (stk (bks g2)) with (stk (bks g')). rewrite G5, G6.
      unfold sblock, nslots in *. rewrite (TypedStmts.ert_kill_decl _ _ _ _ _ Kd). exact H.
  - change (GT g2) with (GT g'). unfold g'. rewrite gkill_eq. apply gkill_own; [exact (iv_sync V)|exact (iv_own V)].
Qed.

(* ---------- the declarations ---------- *)
Lemma decl_bnd : forall e v t u, u <> v -> bnd e u -> bnd (decl_var e v t) u.
Proof. intros e v t u N B. unfold bnd, decl_var in *. cbn [ev]. rewrite RunKinds.alook_adel_ne by congruence. exact B. Qed.
Lemma obj_bnd : forall e v i t u, u <> v -> bnd e u -> bnd (decl_obj e v i t) u.
Proof. intros e v i t u N B. unfold bnd, decl_obj in *. cbn [ev]. rewrite RunKinds.alook_adel_ne by congruence. exact B. Qed.

(** a declaration: [m'] is the new map, [e1] the new environment; no event *)
Lemma decl_inv : forall I sc g e v g1 e1, Inv I sc g e -> ~ In v sc -> nd e1 -> Reach g g1 ->
  NoDup (map fst (vm g1)) -> nv g <= nv g1 -> stk (bks g1) = stk (bks g) -> rslot g1 = rslot g ->
  vstack g1 = vstack g ++ [None] -> length (decl e1) = S (length (decl e)) ->
  (forall u, u <> v -> alook (vm g1) u = alook (vm g) u) ->
  (forall c, alook (vm g1) v = Some c -> c < nv g1) ->
  (forall u, in_force e1 u = true -> In u sc \/ u = v) ->
  (forall u, u <> v -> in_force e1 u = true -> in_force e u = true) ->
  (forall u, u <> v -> alook (eo e1) u = alook (eo e) u) ->
  (alook (eo e1) v = None -> exists c, alook (vm g1) v = Some c) ->
  (alook (eo e1) v <> None -> tlookup (vars I) v = None) ->
  (forall u, u <> v -> bnd e u -> bnd e1 u) ->
  (forall o, Nat.odd o = true -> filled (GT g1) o -> filled (GT g) o) -> nown (GT g1) -> ert e1 = ert e ->
  Inv I (sc ++ [v]) g1 e1.
Proof. intros I sc g e v g1 e1 V Nv Nd1 R Vnd Nv1 K1 Rs Vs Ld Am Lt Fo Fo2 Eo Has Obj Bn Fil Ow Rt.
  assert (Old : forall u c, alook (vm g) u = Some c -> u <> v) by (intros u c H ->; apply Nv; exact (iv_sc V _ H)).
  constructor; try assumption.
  - exact (reach_trans (iv_sync V) R).
  - intros u c H. destruct (Nat.eq_dec u v) as [->|N]; [exact (Lt c H)|]. rewrite Am in H by exact N.
    eapply Nat.lt_le_trans; [|exact Nv1]. exact (iv_lt V _ H).
  - intros u H He. destruct (Nat.eq_dec u v) as [->|N]; [exact (Has He)|]. rewrite Am by exact N. rewrite Eo in He by exact N.
    apply (iv_has V); [apply Fo2; assumption|exact He].
  - intros u c H. apply in_or_app. destruct (Nat.eq_dec u v) as [->|N]; [right; left; reflexivity|]. left. rewrite Am in H by exact N. exact (iv_sc V _ H).
  - intros u H. apply in_or_app. destruct (Fo u H) as [J| ->]; [left; exact J|right; left; reflexivity].
  - rewrite Vs, (iv_vst V), Ld. symmetry. change [None] with (repeat (@None nat) 1). rewrite <- repeat_app. f_equal. lia.
  - intros u H. destruct (Nat.eq_dec u v) as [->|N]; [exact (Obj H)|]. rewrite Eo in H by exact N. exact (iv_objs V _ H).
  - intros x u c Ix Ic. eapply Nat.lt_le_trans; [|exact Nv1]. rewrite K1 in Ix. exact (iv_deep V _ _ _ Ix Ic).
  - intros o Od F. destruct (iv_cov V Od (Fil o Od F)) as [(u & c & Q & A & B)|[H|H]].
    + left. exists u, c. split; [exact Q|]. pose proof (Old _ _ A) as N. split; [rewrite Am by exact N; exact A|exact (Bn u N B)].
    + right. left. destruct H as (x & Ix & H). exists x. split; [rewrite K1; exact Ix|exact H].
    + right. right. unfold rslots, sblock, nslots in *. rewrite Rs, K1, Rt. exact H.
Qed.

(* ====================================================================================================================================
   the induction
   ==================================================================================================================================== *)
Lemma ert_ugo : forall Q f fr d K l p base e g sg L e1 sg1 g1 L1, ugo Q f fr d K l p base e g sg L = (Some e1, sg1, g1, L1) -> ert e1 = ert e.
Proof. intros Q f fr d K. induction l as [|a r IH]; intros p base e g sg L e1 sg1 g1 L1 H; cbn [ugo] in H; [injection H as <- _ _ _; reflexivity|].
  destruct (uexec Q f p fr base d K a e g sg L) as [[[[e2|] s2] g2] L2] eqn:U; [|discriminate H].
  assert (X : exec_s Q f a e sg = (Some e2, s2)).
  { pose proof (f_equal (fun z => fst (fst z)) U) as Z. cbn [fst] in Z. rewrite uexec_texec, texec_exec in Z. exact Z. }
  apply TypedStmts.ert_exec in X. destruct (retstop a e2); [injection H as <- _ _ _; exact X|]. rewrite (IH _ _ _ _ _ _ _ _ _ _ H). exact X. Qed.
Lemma ends_fill : forall l g o, evenrefs (GT g) -> Nat.odd o = true -> filled (GT (emit g (map (fun c => EEnd (vobj c)) l))) o ->
  filled (GT g) o /\ ~ In o (map vobj l).
Proof. induction l as [|c r IH]; intros g o E Od F; [split; [exact F|intros []]|]. cbn [map] in F |- *.
  change (EEnd (vobj c) :: map (fun c0 => EEnd (vobj c0)) r) with ([EEnd (vobj c)] ++ map (fun c0 => EEnd (vobj c0)) r) in F. rewrite <- TypedStmts.emit_app_ in F.
  assert (E1 : evenrefs (GT (emit g [EEnd (vobj c)]))).
  { unfold emit. cbn [bks fold_left]. destruct (book_st (bks g) (EEnd (vobj c))) as [S1 _]. rewrite S1. apply evenrefs_step; [exact E|exact I]. }
  destruct (IH _ o E1 Od F) as [F1 N]. destruct (@end_fill g (vobj c) o E Od F1) as [F0 Ne]. split; [exact F0|].
  intros [Q0|Q0]; [exact (Ne (eq_sym Q0))|exact (N Q0)]. Qed.
Lemma recvs_env : forall xs rs e s e3 s3, recvs e xs rs s = (Some e3, s3) ->
  Mod e e3 xs /\ (forall u, bnd e u -> bnd e3 u) /\ (forall j x y, nth_error xs j = Some x -> nth_error rs j = Some y -> bnd e3 x).
Proof. induction xs as [|x r IH]; intros rs e s e3 s3 H.
  - cbn [recvs] in H. unfold mret in H. injection H as <- _. split; [apply mod_refl|]. split; [auto|]. intros [|j] x0 y N; discriminate N.
  - destruct rs as [|y rr]; cbn [recvs] in H.
    + unfold mret in H. injection H as <- _. split; [exact (mod_weak (x::r) (@mod_refl e []) (fun v (I0:In v []) => match I0 with end))|]. split; [auto|]. intros [|j] x0 y0 _ N; discriminate N.
    + unfold mbind in H. destruct (define e x y s) as [[e2|] s2] eqn:Df; [|discriminate H].
      destruct (@define_mod _ _ _ _ _ _ Df) as [M2 _]. destruct (@bnd_define _ _ _ _ _ _ Df) as [Ba Bb].
      destruct (IH _ _ _ _ _ H) as (M3 & B3 & Bv). split; [exact (@mod_trans _ _ _ [x] r M2 M3)|]. split; [auto|].
      intros [|j] x0 y0 N1 N2; cbn [nth_error] in N1, N2; [injection N1 as <-; exact (B3 _ Bb)|exact (Bv j x0 y0 N1 N2)]. Qed.
Lemma bnd_rdargs : forall args ps e sg r s', RunKinds.rdargs args ps e sg = (Some r, s') -> forall u, bnd e u -> bnd (snd r) u.
Proof. induction args as [|a args IH]; intros ps e sg r s' H u B; cbn [RunKinds.rdargs] in H.
  - unfold mret in H. injection H as <- _. exact B.
  - unfold mbind at 1 in H. destruct (rdt e a (tkind (option_map snd (hd_error ps))) sg) as [[xe|] s1] eqn:R; [|discriminate H].
    unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[yr|] s2] eqn:Y; [|discriminate H] end.
    unfold mret in H. injection H as <- _. cbn [snd]. eapply IH; [exact Y|]. exact (bnd_rdt _ _ _ R B). Qed.

Definition pname (pv:(nat*ty)*val) : nat := fst (fst pv).
Lemma bind_spec : forall l acc, NoDup (map fst acc) ->
  NoDup (map fst (bind_params l acc)) /\ (forall u, alook (bind_params l acc) u <> None -> In u (map pname l) \/ alook acc u <> None).
Proof. unfold bind_params. induction l as [|pv l IH]; intros acc N; [split; [exact N|right; assumption]|].
  cbn [fold_left map]. destruct (IH _ (@Resolve.aset_nd _ acc (fst (fst pv)) (snd pv) N)) as [A B]. split; [exact A|].
  intros u H. destruct (B u H) as [I|I]; [left; right; exact I|]. rewrite Resolve.alook_aset in I.
  destruct (Nat.eqb_spec (fst (fst pv)) u) as [<-|Ne]; [left; left; reflexivity|right; exact I]. Qed.

Lemma targs_spec : forall args ps e g sg acc r s', RunKinds.rdargs args ps e sg = (Some r, s') ->
  NoDup (map fst ps) -> NoDup (map fst acc) -> Reach g0 g ->
  let g1 := fst (targs args ps e g sg acc) in let pm := snd (targs args ps e g sg acc) in
  Reach g g1 /\ vm g1 = vm g /\ rslot g1 = rslot g /\ stk (bks g1) = stk (bks g) /\ nv g <= nv g1 /\ NoDup (map fst pm)
  /\ (forall u c, alook pm u = Some c -> alook acc u = Some c \/ (nv g <= c < nv g1 /\ In u (map fst ps)))
  /\ (forall u, ~ In u (map fst ps) -> alook pm u = alook acc u)
  /\ (forall u, In u (map pname (combine ps (fst r))) -> alook pm u <> None)
  /\ (forall o, Nat.odd o = true -> filled (GT g1) o ->
        filled (GT g) o \/ exists u c, o = vobj c /\ alook pm u = Some c /\ In u (map pname (combine ps (fst r)))).
Proof. induction args as [|a args IH]; intros ps e g sg acc r s' H Np Na S0.
  - cbn [RunKinds.rdargs] in H. unfold mret in H. injection H as <- _. cbn [targs fst snd].
    split; [apply reach_refl|]. repeat split; try reflexivity; auto.
    intros u I. exfalso. destruct ps; exact I.
  - destruct ps as [|p ps].
    + cbn [targs fst snd]. split; [apply reach_refl|]. repeat split; try reflexivity; auto.
    + cbn [RunKinds.rdargs hd_error option_map tl] in H. cbn [targs]. cbn [gfresh].
      unfold mbind at 1 in H. destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] s1] eqn:R; [|discriminate H].
      unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[yr|] s2] eqn:Y; [|discriminate H] end.
      unfold mret in H. injection H as <- _. cbn [fst].
      match goal with |- context [emit ?g1 (mv_var e g a ?c ?t)] => set (ga := g1); set (g2 := emit ga (mv_var e g a c t)) end.
      cbn [map fst] in Np. inversion Np as [|? ? Np1 Np2]; subst.
      assert (R2 : Reach g g2).
      { unfold g2. eapply reach_trans; [|apply reach_always, always_mv]. apply reach_same; reflexivity. }
      assert (Na2 : NoDup (map fst (aset acc (fst p) (nv g)))) by (apply Resolve.aset_nd, Na).
      destruct (IH ps (snd xe) g2 s1 (aset acc (fst p) (nv g)) yr s2 Y Np2 Na2 (reach_trans S0 R2))
        as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10).
      assert (Nv2 : nv g2 = S (nv g)) by reflexivity.
      assert (Vm2 : vm g2 = vm g) by reflexivity.
      assert (Rs2 : rslot g2 = rslot g) by reflexivity.
      assert (K2 : stk (bks g2) = stk (bks g)) by (unfold g2; rewrite stk_emit; reflexivity).
      split; [exact (reach_trans R2 I1)|].
      split; [exact (eq_trans I2 Vm2)|].
      split; [exact (eq_trans I3 Rs2)|].
      split; [exact (eq_trans I4 K2)|].
      split; [clear -I5 Nv2; lia|].
      split; [exact I6|].
      assert (Keep : alook (snd (targs args ps (snd xe) g2 s1 (aset acc (fst p) (nv g)))) (fst p) = Some (nv g)).
      { rewrite (I8 _ Np1), Resolve.alook_aset, Nat.eqb_refl. reflexivity. }
      split.
      { intros u c Q. destruct (I7 u c Q) as [A|[A B]].
        - rewrite Resolve.alook_aset in A. destruct (Nat.eqb_spec (fst p) u) as [<-|Ne]; [|left; exact A].
          injection A as <-. right. split; [lia|left; reflexivity].
        - right. split; [lia|right; exact B]. }
      split.
      { intros u N. cbn [map fst] in N. rewrite I8 by (intro; apply N; right; assumption). rewrite Resolve.alook_aset.
        destruct (Nat.eqb_spec (fst p) u) as [<-|Ne]; [exfalso; apply N; left; reflexivity|reflexivity]. }
      split.
      { intros u [<-|I]; [unfold pname; cbn [fst]; rewrite Keep; discriminate|exact (I9 u I)]. }
      intros o Od F. destruct (I10 o Od F) as [F2|(u & c & A & B & C)].
      * assert (F3 : filled (GT g) o \/ o = vobj (nv g)).
        { assert (E2 : evs g2 = rev (mv_var e g a (vloc_ (nv g)) (tkind (Some (snd p)))) ++ evs g) by reflexivity.
          destruct (@reach_fill g g2 _ R2 S0 E2 o Od F2) as [[A _]|(x & Ix & Bx)]; [left; exact A|right].
          assert (D : Forall (dk (nv g) (fun _ => False) (S (nv g))) (mv_var e g a (vloc_ (nv g)) (tkind (Some (snd p))))).
          { apply dk_mv, ok_cell, T_fresh; lia. }
          rewrite Forall_forall in D. destruct (proj1 (D x Ix) o Bx Od) as [(c & -> & L)|[]]. f_equal. lia. }
        destruct F3 as [F3| ->]; [left; exact F3|]. right. exists (fst p), (nv g). split; [reflexivity|]. split; [exact Keep|left; reflexivity].
      * right. exists u, c. split; [exact A|]. split; [exact B|right; exact C].
Qed.

Lemma targs_own : forall args ps e g sg acc r s', RunKinds.rdargs args ps e sg = (Some r, s') -> Reach g0 g -> nown (GT g) ->
  nown (GT (fst (targs args ps e g sg acc))).
Proof. induction args as [|a args IH]; intros ps e g sg acc r s' H S0 N; [exact N|]. destruct ps as [|p ps]; [exact N|].
  cbn [RunKinds.rdargs hd_error option_map tl] in H. cbn [targs]. cbn [gfresh].
  unfold mbind at 1 in H. destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] s1] eqn:R; [|discriminate H].
  unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[yr|] s2] eqn:Y; [|discriminate H] end.
  match goal with |- context [emit ?g1 (mv_var e g a ?c ?t)] => set (ga := g1); set (g2 := emit ga (mv_var e g a c t)) end.
  assert (R2 : Reach g g2). { unfold g2. eapply reach_trans; [|apply reach_always, always_mv]. apply reach_same; reflexivity. }
  assert (N2 : nown (GT g2)) by exact (@reach_nown g g2 _ R2 S0 eq_refl ltac:(apply mv_own) N).
  exact (IH ps (snd xe) g2 s1 _ yr s2 Y (reach_trans S0 R2) N2). Qed.
Lemma recvs_own : forall xs vals e1 rs i h, Reach g0 h -> nown (GT h) -> Reach h (recv_evs h e1 rs i xs vals) /\ nown (GT (recv_evs h e1 rs i xs vals)).
Proof. induction xs as [|x xr IH]; intros vals e1 rs i h S0 N; [split; [apply reach_refl|exact N]|].
  destruct vals as [|y yr]; [split; [apply reach_refl|exact N]|]. cbn [recv_evs].
  set (h1 := match y with VRef k _ _ _ => emit h (move_ev (rloc rs i) (vloc_ (vc h x)) k (vtk e1 x)) | VDead => h end).
  assert (A : Reach h h1 /\ nown (GT h1)).
  { unfold h1. destruct y as [|k cl lam cf]; [split; [apply reach_refl|exact N]|]. set (mv := move_ev (rloc rs i) (vloc_ (vc h x)) k (vtk e1 x)).
    assert (R : Reach h (emit h mv)) by (apply reach_always, always_move). split; [exact R|]. exact (@reach_nown h _ mv R S0 eq_refl ltac:(apply move_own) N). }
  destruct (IH yr e1 rs (S i) h1 (reach_trans S0 (proj1 A)) (proj2 A)) as [B C]. split; [exact (reach_trans (proj1 A) B)|exact C]. Qed.

(* ---------- one statement ---------- *)
Definition Post (I:tinfo) (sc N:list nat) (cp:bool) (e:env) (g:ghost) (r:res_) : Prop :=
  LogOk (snd (fst r)) (snd r) /\
  forall e1, fst (fst (fst r)) = Some e1 ->
    exists ds, decl e1 = decl e ++ ds /\ Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds /\ (cp = true -> ds = []) /\
      Inv I (sc ++ names_ ds) (snd (fst r)) e1 /\ stk (bks (snd (fst r))) = stk (bks g) /\ rslot (snd (fst r)) = rslot g /\
      nv g <= nv (snd (fst r)).

Section Run.
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.
  Hypothesis Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h)).

  Definition SOK (fu:nat) : Prop :=
    forall s fr p base d K I rt e g sg L O sc,
      Inv I sc g e -> Kok K g -> TyE O I rt e -> TyH O sg -> body_ok Q I rt s -> nolet s ->
      (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) -> LogOk g L ->
      Post I sc (dnums s) (compound s) e g (uexec Q fu p fr base d K s e g sg L).

  Definition LOK (f:nat) : Prop :=
    forall l fr p base d K I rt e g sg L O sc,
      Inv I sc g e -> Kok K g -> TyE O I rt e -> TyH O sg -> Forall (body_ok Q I rt) l -> nolet_l l ->
      (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) -> LogOk g L ->
      Post I sc (dnl l) false e g (ugo Q f fr d K l p base e g sg L).

  Lemma names_app : forall a b, names_ (a ++ b) = names_ a ++ names_ b.
  Proof. intros. unfold names_. apply map_app. Qed.
  Lemma names_sub : forall N (ds:list dent), Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds ->
    forall v, In v (names_ ds) -> In v N.
  Proof. intros N ds F v H. apply in_map_iff in H as (d & <- & I). rewrite Forall_forall in F. exact (proj1 (F d I)). Qed.
  Lemma sub_dents : forall (N M:list nat) ds, (forall v, In v N -> In v M) ->
    Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds -> Forall (fun d => In (dn d) M /\ dsv d = None /\ dso d = None) ds.
  Proof. intros N M ds H F. eapply Forall_impl; [|exact F]. intros d (A & B). split; [apply H, A|exact B]. Qed.

  Lemma list_of : forall f, SOK f -> LOK f.
  Proof. intros f IH. unfold LOK. induction l as [|s r IHr]; intros fr p base d K I rt e g sg L O sc V Kk Ty Th Bo Nl Fr Nd Lg.
    - cbn [ugo]. split; [exact Lg|]. intros e1 E. cbn [fst] in E. injection E as <-. exists [].
      rewrite app_nil_r. split; [reflexivity|]. split; [constructor|]. split; [reflexivity|]. cbn [fst snd names_ map].
      rewrite app_nil_r. auto.
    - inversion Bo as [|? ? Bs Br]; subst. inversion Nl as [|? ? Ns Nr]; subst.
      change (dnl (s :: r)) with (dnums s ++ dnl r) in *.
      destruct (nodup_split _ _ _ Nd) as (Us & Ur & Dj).
      assert (Fs : forall v, In v (dnums s) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
      pose proof (IH s fr p base d K I rt e g sg L O sc V Kk Ty Th Bs Ns Fs Us Lg) as P1.
      cbn [ugo].
      pose proof (@run_typed _ Q Po f p fr base d K s e g sg L I rt O) as Rt.
      destruct (uexec Q f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [Lg1 P1]; cbn [fst snd] in *.
      2:{ split; [exact Lg1|]. intros e2 E. discriminate E. }
      destruct (P1 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & N1).
      destruct (retstop s e1).
      { split; [exact Lg1|]. intros e2 E. cbn [fst] in E. injection E as <-. exists ds. cbn [fst snd].
        split; [exact D1|]. split; [apply (sub_dents (dnums s)); [intros; apply in_or_app; left; assumption|exact D2]|].
        split; [discriminate|]. auto. }
      destruct (Rt e1 Bs Ty Th eq_refl) as (O1 & Ty1 & Th1).
      assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
      assert (Fr1 : forall v, In v (dnl r) -> ~ In v (sc ++ names_ ds)).
      { intros v Hv J. apply in_app_or in J as [J|J].
        - exact (Fr v (in_or_app _ _ _ (or_intror Hv)) J).
        - exact (Dj v (names_sub _ D2 _ J) Hv). }
      pose proof (IHr fr (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) d K I rt e1 g1 sg1 L1 O1 (sc ++ names_ ds)
                    V1 Kk1 Ty1 Th1 Br Nr Fr1 Ur Lg1) as P2.
      destruct P2 as [Lg2 P2]. split; [exact Lg2|]. intros e2 E.
      destruct (P2 e2 E) as (ds2 & D3 & D4 & _ & V2 & K2 & R2 & N2).
      exists (ds ++ ds2). split; [rewrite D3, D1, app_assoc; reflexivity|]. split.
      { apply Forall_app. split; [apply (sub_dents (dnums s))|apply (sub_dents (dnl r))]; try assumption;
          intros; apply in_or_app; auto. }
      split; [discriminate|]. rewrite names_app, app_assoc. split; [exact V2|]. split; [congruence|]. split; [congruence|]. lia.
  Qed.

  (** a statement that is no declaration, no call and not compound *)
  Lemma leaf_inv : forall f I rt sc O s e g sg e1 sg1, Inv I sc g e -> TyE O I rt e -> body_ok Q I rt s -> leafp s ->
    exec_s Q (S f) s e sg = (Some e1, sg1) ->
    let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in
    Inv I sc g1 e1 /\ decl e1 = decl e /\ stk (bks g1) = stk (bks g) /\ rslot g1 = rslot g /\ nv g <= nv g1.
  Proof. intros f I rt sc O s e g sg e1 sg1 V Ty Bo Pl X g1.
    destruct (Bo s (st_self s)) as [Wf0 _].
    assert (Mo : Mod e e1 (st_defs s)).
    { set (F := mkFr 0 I rt [] [] [] None [] 1 (0,0)).
      assert (Pp : plain s) by (destruct s; try exact Pl; exact Logic.I).
      destruct (@leaf_env _ Q f s e sg e1 sg1 O F Pp Wf0 Ty X) as [M _]. destruct s; try exact M. destruct Pl. }
    destruct (@leaf_bnd Q I rt f s e sg e1 sg1 Pl Wf0 X) as [Bp Bd].
    pose proof (@atom_grow Q I rt f s e g sg e1 sg1 Pl Wf0 X) as G.
    set (a := atom s e g sg e1 sg1) in *.
    assert (Ra : Reach g a) by (apply (@atom_reach _ Q (S f) s e g sg e1 sg1 X), sync_even, (iv_sync V)).
    set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
    assert (Eg : gtemps (nv g) a = emit a ends) by reflexivity.
    assert (Re : Reach a (emit a ends)) by (apply reach_always, always_ends).
    destruct G as [Gv Gs Gr Gk Gn (l & El & Fl)].
    assert (K1 : stk (bks g1) = stk (bks g)).
    { change (stk (bks g1)) with (stk (bks (gtemps (nv g) a))). rewrite Eg, stk_emit. exact Gk. }
    assert (V1 : vm g1 = vm g) by exact Gv.
    assert (N1 : nv g1 = nv a) by reflexivity.
    assert (R1 : rslot g1 = rslot g) by exact Gr.
    assert (Fresh_ended : forall c, nv g <= c < nv a -> In (EEnd (vobj c)) ends).
    { intros c Lc. unfold ends. apply (in_map (fun c => EEnd (vobj c))). apply filter_In. split; [apply in_seq; lia|].
      apply negb_true_iff, not_true_iff_false. intro H. apply existsb_exists in H as (c' & Ic & Q0). apply Nat.eqb_eq in Q0. subst c'.
      unfold frame_cells in Ic. apply in_app_or in Ic as [Ic|Ic].
      - apply in_map_iff in Ic as ([v c'] & Q0 & Ic). cbn [snd] in Q0. subst c'. rewrite Gv in Ic.
        pose proof (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) Ic)). lia.
      - rewrite Gs, (iv_vst V) in Ic. unfold somes in Ic. apply in_flat_map in Ic as (y & Iy & Ic). apply repeat_spec in Iy. subst y. destruct Ic. }
    split; [|split; [exact (m_decl Mo)|split; [exact K1|split; [exact R1|lia]]]].
    constructor.
    - eapply reach_trans; [exact (iv_sync V)|]. eapply reach_trans; [exact Ra|]. unfold g1. rewrite Eg.
      eapply reach_trans; [exact Re|]. apply reach_same; reflexivity.
    - exact (m_nd Mo (iv_nd V)).
    - rewrite V1. exact (iv_vnd V).
    - intros v c H. rewrite V1 in H. pose proof (iv_lt V _ H). lia.
    - intros v H He. rewrite V1. rewrite (m_eo Mo) in He. exact (iv_has V _ (m_force Mo _ H) He).
    - intros v c H. rewrite V1 in H. exact (iv_sc V _ H).
    - intros v H. exact (iv_force V _ (m_force Mo _ H)).
    - change (vstack g1) with (vstack a). rewrite Gs, (m_decl Mo). exact (iv_vst V).
    - intros v H. rewrite (m_eo Mo) in H. exact (iv_objs V _ H).
    - intros x v c Ix Ic. rewrite K1 in Ix. pose proof (iv_deep V _ _ _ Ix Ic). lia.
    - intros o Od Fi. change (GT g1) with (GT (gtemps (nv g) a)) in Fi. rewrite Eg in Fi.
      assert (Sa : Reach g0 a) by exact (reach_trans (iv_sync V) Ra).
      assert (Lift : forall o0, Where g e o0 -> Where g1 e1 o0).
      { intros o0 [(v & c & A & B & C)|[(x & Ix & H)|H]].
        - left. exists v, c. rewrite V1. auto.
        - right. left. exists x. rewrite K1. auto.
        - right. right. unfold rslots, sblock, nslots in *. rewrite R1, K1, (TypedStmts.ert_exec _ _ _ _ _ _ _ X). exact H. }
      destruct (@reach_fill a (emit a ends) ends Re Sa eq_refl o Od Fi) as [[Fa Ne]|(x & Ix & Bx)].
      2:{ unfold ends in Ix. apply in_map_iff in Ix as (c & <- & _). destruct Bx. }
      destruct (@reach_fill g a l Ra (iv_sync V) El o Od Fa) as [[Fg _]|(x & Ix & Bx)]; [exact (Lift _ (iv_cov V Od Fg))|].
      rewrite Forall_forall in Fl. destruct (proj1 (Fl x Ix) o Bx Od) as [(c & -> & Lc)|[(v & Iv & ->)|(l0 & j & Es & Lj & ->)]].
      + exfalso. exact (Ne (Fresh_ended c Lc)).
      + assert (F1 : in_force e1 v = true).
        { unfold in_force. pose proof (Bd v Iv) as B. unfold bnd in B. destruct (alook (ev e1) v); [|congruence]. rewrite orb_true_r. reflexivity. }
        pose proof (m_force Mo _ F1) as F0.
        assert (No : alook (eo e) v = None).
        { destruct (alook (eo e) v) eqn:Eo; [|reflexivity]. exfalso. apply (@def_typed _ Q I rt s v Bo Iv). apply (iv_objs V). congruence. }
        destruct (iv_has V _ F0 No) as (c & Hc). left. exists v, c. unfold vc. rewrite Hc, V1. split; [reflexivity|]. split; [exact Hc|exact (Bd v Iv)].
      + right. right. unfold rslots. rewrite R1, map_app. apply in_or_app. left. apply in_map. unfold sblock, nslots. apply in_seq.
        rewrite (TypedStmts.ert_exec _ _ _ _ _ _ _ X), (te_ert Ty). subst s. cbn [wf_stmt] in Wf0. apply andb_prop in Wf0 as [Ln _]. apply Nat.eqb_eq in Ln. lia.
    - intros o t Od Fi. change (GT g1) with (GT (gtemps (nv g) a)) in Fi. rewrite Eg in Fi.
      assert (Sa : Reach g0 a) by exact (reach_trans (iv_sync V) Ra).
      destruct (@reach_own a (emit a ends) ends Re Sa eq_refl o t Od Fi) as [[Fa Ne]|(x & Ix & Bx)].
      2:{ unfold ends in Ix. apply in_map_iff in Ix as (c & <- & _). destruct Bx. }
      destruct (@reach_own g a l Ra (iv_sync V) El o t Od Fa) as [[Fg _]|(x & Ix & Bx)]; [exact (iv_own V o t Od Fg)|].
      rewrite Forall_forall in Fl. destruct (proj2 (Fl x Ix) o Bx Od) as (c & -> & Lc). exact (Ne (Fresh_ended c Lc)).
  Qed.

  Lemma obj_inv : forall f I rt sc O v t e g sg e1 sg1, Inv I sc g e -> TyE O I rt e -> body_ok Q I rt (SObj v t) -> ~ In v sc ->
    exec_s Q (S f) (SObj v t) e sg = (Some e1, sg1) ->
    let g1 := snapshot e1 sg1 (gtemps (nv g) (atom (SObj v t) e g sg e1 sg1)) in
    Inv I (sc ++ [v]) g1 e1 /\ (exists d, decl e1 = decl e ++ [d] /\ dn d = v /\ dsv d = None /\ dso d = None) /\
    stk (bks g1) = stk (bks g) /\ rslot g1 = rslot g /\ nv g <= nv g1.
  Proof. intros f I rt sc O v t e g sg e1 sg1 V Ty Bo Nv X g1.
    cbn [exec_s] in X. unfold mbind in X. destruct (mkobj true _ sg) as [[i|] s1] eqn:Mk; [|discriminate X]. unfold mret in X. injection X as <- <-.
    set (a := atom (SObj v t) e g sg (decl_obj e v i t) s1) in *.
    assert (Ra : Reach g a) by (apply reach_same; reflexivity).
    set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
    assert (Eg : gtemps (nv g) a = emit a ends) by reflexivity.
    assert (En : ends = []). { unfold ends. change (nv a) with (nv g). rewrite Nat.sub_diag. reflexivity. }
    rewrite En in Eg.
    assert (Ev : alook (ev e) v = None).
    { destruct (alook (ev e) v) eqn:E; [|reflexivity]. exfalso. apply Nv, (iv_force V). unfold in_force. rewrite E, orb_true_r. reflexivity. }
    assert (Eo : alook (eo e) v = None).
    { destruct (alook (eo e) v) eqn:E; [|reflexivity]. exfalso. apply Nv, (iv_force V). unfold in_force. rewrite E, orb_true_r. reflexivity. }
    assert (Hv : alook (vm g) v = None).
    { destruct (alook (vm g) v) eqn:E; [|reflexivity]. exfalso. exact (Nv (iv_sc V _ E)). }
    destruct (iv_nd V) as [Na Nb].
    assert (A : forall u, alook (vm g1) u = alook (vm g) u).
    { intro u. change (vm g1) with (adel (vm g) v). rewrite Resolve.alook_adel by exact (iv_vnd V).
      destruct (Nat.eqb_spec v u) as [<-|N]; [symmetry; exact Hv|reflexivity]. }
    assert (Eo1 : forall u, alook (eo (decl_obj e v i t)) u = if Nat.eqb v u then Some i else alook (eo e) u).
    { intro u. unfold decl_obj. cbn [eo]. apply Resolve.alook_aset. }
    assert (Ev1 : forall u, u <> v -> alook (ev (decl_obj e v i t)) u = alook (ev e) u).
    { intros u N. unfold decl_obj. cbn [ev]. apply RunKinds.alook_adel_ne. congruence. }
    assert (K1 : stk (bks g1) = stk (bks g)).
    { change (stk (bks g1)) with (stk (bks (gtemps (nv g) a))). rewrite Eg. reflexivity. }
    assert (N1 : nv g1 = nv g) by reflexivity.
    split; [|split; [exists (hidden_of e v); split; [reflexivity|]; split; [reflexivity|]; split; [exact Ev|exact Eo]|
                     split; [exact K1|split; [reflexivity|lia]]]].
    eapply decl_inv with (g := g) (e := e); try exact V; try exact Nv; try exact K1.
    - split; [apply adel_nd, Na|unfold decl_obj; cbn [eo]; apply Resolve.aset_nd, Nb].
    - eapply reach_trans; [exact Ra|]. unfold g1. rewrite Eg. apply reach_same; reflexivity.
    - change (vm g1) with (adel (vm g) v). apply Resolve.adel_nd, (iv_vnd V).
    - lia.
    - reflexivity.
    - change (vstack g1) with (vstack g ++ [alook (vm g) v]). rewrite Hv. reflexivity.
    - unfold decl_obj. cbn [decl]. rewrite length_app. cbn [length]. lia.
    - intros u _. apply A.
    - intros c H. rewrite A, Hv in H. discriminate H.
    - intros u H. destruct (Nat.eq_dec u v) as [->|N]; [right; reflexivity|]. left. apply (iv_force V).
      unfold in_force, in_decl, decl_obj in *. cbn [decl ev eo] in H. rewrite existsb_app in H. cbn [existsb hidden_of dn] in H.
      rewrite RunKinds.alook_adel_ne, Resolve.alook_aset in H by congruence.
      destruct (Nat.eqb_spec v u); [congruence|]. rewrite !orb_false_r in H. exact H.
    - intros u N H.
      unfold in_force, in_decl, decl_obj in *. cbn [decl ev eo] in H. rewrite existsb_app in H. cbn [existsb hidden_of dn] in H.
      rewrite RunKinds.alook_adel_ne, Resolve.alook_aset in H by congruence.
      destruct (Nat.eqb_spec v u); [congruence|]. rewrite !orb_false_r in H. exact H.
    - intros u N. rewrite Eo1. destruct (Nat.eqb_spec v u); [congruence|reflexivity].
    - intro H. rewrite Eo1, Nat.eqb_refl in H. discriminate H.
    - intros _. destruct (Bo _ (st_self _)) as [_ (_ & _ & Vn)]. exact Vn.
    - intros u N B. apply obj_bnd; assumption.
    - intros o Od F. change (GT g1) with (GT (gtemps (nv g) a)) in F. rewrite Eg in F. exact F.
    - change (GT g1) with (GT (gtemps (nv g) a)). rewrite Eg. exact (iv_own V).
    - reflexivity.
  Qed.

  Lemma sdecl_inv : forall I sc v t e g sg, Inv I sc g e -> ~ In v sc ->
    let e1 := decl_var e v t in
    let g1 := snapshot e1 sg (gtemps (nv g) (atom (SDecl v t) e g sg e1 sg)) in
    Inv I (sc ++ [v]) g1 e1 /\ (exists d, decl e1 = decl e ++ [d] /\ dn d = v /\ dsv d = None /\ dso d = None) /\
    stk (bks g1) = stk (bks g) /\ rslot g1 = rslot g /\ nv g <= nv g1.
  Proof. intros I sc v t e g sg V Nv e1 g1.
    destruct (@decl_env _ e v t sc (iv_nd V) (iv_force V) Nv) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
    fold e1 in A1, A2, A6, A7, A8, A9, A10.
    set (a := atom (SDecl v t) e g sg e1 sg) in *.
    assert (Ra : Reach g a) by (apply reach_same; reflexivity).
    set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
    assert (Eg : gtemps (nv g) a = emit a ends) by reflexivity.
    assert (Re : Reach a (emit a ends)) by (apply reach_always, always_ends).
    assert (Hv : alook (vm g) v = None).
    { destruct (alook (vm g) v) eqn:E; [|reflexivity]. exfalso. exact (Nv (iv_sc V _ E)). }
    assert (A : forall u, alook (vm g1) u = if Nat.eqb v u then Some (nv g) else alook (vm g) u).
    { intro u. change (vm g1) with (aset (vm g) v (nv g)). apply Resolve.alook_aset. }
    assert (K1 : stk (bks g1) = stk (bks g)).
    { change (stk (bks g1)) with (stk (bks (gtemps (nv g) a))). rewrite Eg, stk_emit. reflexivity. }
    assert (N1 : nv g1 = S (nv g)) by reflexivity.
    split; [|split; [exists (hidden_of e v); split; [exact A2|]; split; [exact A5|]; split; [exact A3|exact A4]|
                     split; [exact K1|split; [reflexivity|lia]]]].
    eapply decl_inv with (g := g) (e := e); try exact V; try exact Nv; try exact A1; try exact K1.
    - eapply reach_trans; [exact Ra|]. unfold g1. rewrite Eg. eapply reach_trans; [exact Re|]. apply reach_same; reflexivity.
    - change (vm g1) with (aset (vm g) v (nv g)). apply Resolve.aset_nd, (iv_vnd V).
    - lia.
    - reflexivity.
    - change (vstack g1) with (vstack g ++ [alook (vm g) v]). rewrite Hv. reflexivity.
    - rewrite A2, length_app. cbn [length]. lia.
    - intros u N. rewrite A. destruct (Nat.eqb_spec v u); [congruence|reflexivity].
    - intros c H. rewrite A, Nat.eqb_refl in H. injection H as <-. lia.
    - exact A6.
    - intros u N H. unfold in_force, in_decl in *. rewrite A2, existsb_app in H. cbn [existsb] in H. rewrite A5 in H.
      destruct (Nat.eqb_spec v u); [congruence|]. rewrite !orb_false_r in H.
      unfold e1, decl_var in H. cbn [ev eo] in H. rewrite !RunKinds.alook_adel_ne in H by congruence. exact H.
    - exact A8.
    - intros _. exists (nv g). rewrite A, Nat.eqb_refl. reflexivity.
    - intro H. congruence.
    - intros u N B. apply decl_bnd; assumption.
    - intros o Od F. change (GT g1) with (GT (gtemps (nv g) a)) in F. rewrite Eg in F.
      assert (Sa : Reach g0 a) by exact (reach_trans (iv_sync V) Ra).
      destruct (@reach_fill a (emit a ends) ends Re Sa eq_refl o Od F) as [[Fa _]|(x & Ix & Bx)]; [exact Fa|].
      unfold ends in Ix. apply in_map_iff in Ix as (c & <- & _). destruct Bx.
    - change (GT g1) with (GT (gtemps (nv g) a)). rewrite Eg.
      exact (@reach_nown a (emit a ends) ends Re (reach_trans (iv_sync V) Ra) eq_refl (ends_own _ _) (iv_own V)).
    - reflexivity.
  Qed.

  (** the exit of a block *)
  Lemma exit_post : forall I sc N q fr K e g e1 sg1 g1 L1 cp,
    LogOk g1 L1 ->
    forall ds, decl e1 = decl e ++ ds -> Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds ->
    Inv I (sc ++ names_ ds) g1 e1 -> stk (bks g1) = stk (bks g) -> rslot g1 = rslot g -> nv g <= nv g1 ->
    Kok K g -> (forall v, In v sc -> ~ In v N) -> (forall v, in_decl e v = true -> In v sc) ->
    Post I sc N cp e g
      (let r := kill_decl e1 (length (decl e)) sg1 in
       let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end in
       (r, g2, match r with (Some e2, _) => note g2 q None ((fr,e2)::K) L1 | _ => L1 end)).
  Proof. intros I sc N q fr K e g e1 sg1 g1 L1 cp Lg ds D1 D2 V1 K1 R1 N1 Kk Fr Dc. cbv zeta.
    destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2] eqn:Kd.
    2:{ split; [|intros ? E; discriminate E]. cbn [fst snd]. eapply log_reach; [apply reach_gkill|exact Lg]. }
    destruct (@block_exit I sc N g1 e e1 sg1 e2 sg2 ds V1 D1 D2 Fr Dc Kd) as (V2 & D3 & K2 & R2 & N2).
    set (g2 := snapshot e2 sg2 (gkill e1 (length (decl e)) g1)) in *.
    assert (Kk2 : Kok K g2) by (unfold Kok in *; rewrite K2, K1; exact Kk).
    assert (Lg2 : LogOk g2 L1).
    { eapply log_reach; [|exact Lg]. eapply reach_trans; [apply reach_gkill|apply reach_same; reflexivity]. }
    split; [cbn [fst snd]; eapply log_note; eassumption|]. intros e3 E. cbn [fst snd] in *. injection E as <-.
    exists []. rewrite app_nil_r. split; [exact D3|]. split; [constructor|]. split; [reflexivity|].
    cbn [names_ map]. rewrite app_nil_r. split; [exact V2|]. split; [congruence|]. split; [congruence|]. lia.
  Qed.

  Theorem stmt_inv : forall fu, SOK fu.
  Proof.
    induction fu as [|f IH]; unfold SOK; intros s fr p base d K I rt e g sg L O sc V Kk Ty Th Bo Nl Fr Nd Lg.
    { split; [exact Lg|]. intros e1 E. discriminate E. }
    pose proof (list_of IH) as LO.
    assert (Dc : forall v, in_decl e v = true -> In v sc).
    { intros v H. apply (iv_force V). unfold in_force. rewrite H. reflexivity. }
    destruct (match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ | SDecl _ _ => true | _ => false end) eqn:Sp.
    - destruct s; try discriminate Sp; cbn [uexec].
      + (* SIf *)
        destruct (choose 2 sg) as [[c|] sg0] eqn:Ch.
        2:{ split; [exact Lg|]. intros e1 E. discriminate E. }
        assert (Th0 : TyH O sg0).
        { eapply TyH_hsame; [|exact Th]. unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
        destruct (body_ok_if Bo) as (Fa & Fb).
        assert (Nl2 : nolet_l a /\ nolet_l b). { cbn [nolet] in Nl. split; apply nolet_go; apply Nl. }
        rewrite dnums_if in Fr, Nd |- *. destruct (nodup_split _ _ _ Nd) as (Na & Nb & _).
        destruct (Nat.eqb c 0).
        * match goal with |- context [?go a p base e g sg0 L] => change (go a p base e g sg0 L) with (ugo Q f fr d K a p base e g sg0 L) end.
          assert (Fa0 : forall v, In v (dnl a) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
          pose proof (LO a fr p base d K I rt e g sg0 L O sc V Kk Ty Th0 Fa (proj1 Nl2) Fa0 Na Lg) as P1.
          destruct (ugo Q f fr d K a p base e g sg0 L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [Lg1 P1]; cbn [fst snd] in *.
          2:{ split; [exact Lg1|]. intros e2 E. discriminate E. }
          destruct (P1 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & N1).
          apply (@exit_post I sc (dnl a ++ dnl b) _ fr K e g e1 sg1 g1 L1 true Lg1 ds D1); try assumption.
          -- apply (sub_dents (dnl a)); [intros; apply in_or_app; left; assumption|exact D2].
          -- intros v0 Hv0 Hn. exact (Fr v0 Hn Hv0).
        * match goal with |- context [?go b ?p1 ?b1 e g sg0 L] => change (go b p1 b1 e g sg0 L) with (ugo Q f fr d K b p1 b1 e g sg0 L) end.
          assert (Fb0 : forall v, In v (dnl b) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; right; exact Hv).
          match goal with |- context [ugo Q f fr d K b ?p1 ?b1 e g sg0 L] =>
            pose proof (LO b fr p1 b1 d K I rt e g sg0 L O sc V Kk Ty Th0 Fb (proj2 Nl2) Fb0 Nb Lg) as P1;
            destruct (ugo Q f fr d K b p1 b1 e g sg0 L) as [[[[e1|] sg1] g1] L1] end; destruct P1 as [Lg1 P1]; cbn [fst snd] in *.
          2:{ split; [exact Lg1|]. intros e2 E. discriminate E. }
          destruct (P1 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & N1).
          apply (@exit_post I sc (dnl a ++ dnl b) _ fr K e g e1 sg1 g1 L1 true Lg1 ds D1); try assumption.
          -- apply (sub_dents (dnl b)); [intros; apply in_or_app; right; assumption|exact D2].
          -- intros v0 Hv0 Hn. exact (Fr v0 Hn Hv0).
      + (* SLoop *)
        destruct (choose 2 sg) as [[c|] sg0] eqn:Ch.
        2:{ split; [exact Lg|]. intros e1 E. discriminate E. }
        assert (Th0 : TyH O sg0).
        { eapply TyH_hsame; [|exact Th]. unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
        destruct (Nat.eqb c 1).
        2:{ split; [exact Lg|]. intros e1 E. cbn [fst] in E. injection E as <-. exists []. rewrite app_nil_r.
            split; [reflexivity|]. split; [constructor|]. split; [reflexivity|]. cbn [fst snd names_ map]. rewrite app_nil_r. auto. }
        destruct (body_ok_loop Bo) as (Fb & Bb).
        assert (Dm : dnums (SBlk b) = dnums (SLoop b)) by reflexivity.
        pose proof (IH (SBlk b) fr p base d K I rt e g sg0 L O sc V Kk Ty Th0 Bb Nl Fr Nd Lg) as P1.
        pose proof (@run_typed _ Q Po f p fr base d K (SBlk b) e g sg0 L I rt O) as Rt.
        destruct (uexec Q f p fr base d K (SBlk b) e g sg0 L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [Lg1 P1]; cbn [fst snd] in *.
        2:{ split; [exact Lg1|]. intros e2 E. discriminate E. }
        destruct (P1 e1 eq_refl) as (ds & D1 & D2 & Cp & V1 & K1 & R1 & N1).
        rewrite (Cp eq_refl) in *. cbn [names_ map] in V1. rewrite app_nil_r in V1, D1.
        destruct (retstop (SBlk b) e1).
        { split; [exact Lg1|]. intros e2 E. cbn [fst] in E. injection E as <-. exists []. rewrite app_nil_r.
          split; [exact D1|]. split; [constructor|]. split; [reflexivity|]. cbn [fst snd names_ map]. rewrite app_nil_r. auto. }
        destruct (Rt e1 Bb Ty Th0 eq_refl) as (O1 & Ty1 & Th1).
        assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
        assert (Lg2 : LogOk g1 (note g1 (S p) (Some (S p, p + pl_ Q d b)) ((fr, e1) :: K) L1)) by (eapply log_note; eassumption).
        pose proof (IH (SLoop b) fr p base d K I rt e1 g1 sg1 _ O1 sc V1 Kk1 Ty1 Th1 Bo Nl Fr Nd Lg2) as P2.
        destruct P2 as [Lg3 P2]. split; [exact Lg3|]. intros e2 E.
        destruct (P2 e2 E) as (ds2 & D3 & D4 & Cp2 & V2 & K2 & R2 & N2).
        exists ds2. split; [rewrite D3, D1; reflexivity|]. split; [exact D4|]. split; [exact Cp2|]. split; [exact V2|].
        split; [congruence|]. split; [congruence|]. lia.
      + (* SBlk *)
        pose proof (body_ok_blk Bo) as Fb. rewrite dnums_blk in Fr, Nd |- *.
        assert (Nlb : nolet_l b). { apply nolet_go. exact Nl. }
        match goal with |- context [?go b p base e g sg L] => change (go b p base e g sg L) with (ugo Q f fr d K b p base e g sg L) end.
        pose proof (LO b fr p base d K I rt e g sg L O sc V Kk Ty Th Fb Nlb Fr Nd Lg) as P1.
        destruct (ugo Q f fr d K b p base e g sg L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [Lg1 P1]; cbn [fst snd] in *.
        2:{ split; [exact Lg1|]. intros e2 E. discriminate E. }
        destruct (P1 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & N1).
        apply (@exit_post I sc (dnl b) _ fr K e g e1 sg1 g1 L1 true Lg1 ds D1); try assumption.
        intros v0 Hv0 Hn. exact (Fr v0 Hn Hv0).
      + (* SCall *)
        rename f0 into gn. rename dsts into gn_dsts. destruct (find_fn Q gn) as [callee|] eqn:Fg.
        2:{ split; [exact Lg|]. intros e1 E. discriminate E. }
        destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. rewrite Fg in Wx.
        apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
        match goal with |- context [targs args (params callee) e g sg []] =>
          match goal with |- context [match ?m args (params callee) e sg with _ => _ end] => change (m args (params callee) e sg) with (RunKinds.rdargs args (params callee) e sg) end end.
        set (L0 := note g (S p) None ((fr,e)::K) L).
        assert (Lg0 : LogOk g L0) by (eapply log_note; eassumption).
        destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Tg.
        destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] sg1] eqn:Ra.
        2:{ split; [cbn [fst snd]|intros e1 E; discriminate E]. eapply log_reach; [apply reach_tstuck, sync_even, (iv_sync V)|exact Lg0]. }
        pose proof (@Qnd _ _ Fg) as Np. pose proof (@Qst _ _ Fg) as Sc. pose proof (@Po _ _ Fg) as Fo.
        destruct (@targs_spec args (params callee) e g sg [] ae sg1 Ra Np (NoDup_nil _) (iv_sync V))
          as (Tr & Tv & Trs & Tk & Tn & Tnd & Tp & _ & Th2 & Tf).
        rewrite Tg in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf. cbn [fst snd] in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf.
        destruct (rdargs_typed Ln Wa Ty Th Ra) as (Ty1 & Hs1 & Pv).
        destruct (@args_env _ O _ _ args (params callee) e sg ae sg1 Ln Wa Ty Th Ra) as (M1 & _).
        pose proof (@bnd_rdargs args (params callee) e sg ae sg1 Ra) as B1.
        set (e1 := snd ae) in *.
        unfold gfreshn. cbv beta iota zeta. cbn [evs vm vstack nv rslot bks].
        set (rs := nv g1). set (nn := Nat.max 1 (length (ret_tys (ret callee)))).
        match goal with |- context [set_stk ?a ?k] => set (gin := set_stk a k) end.
        set (nv0 := bind_params (combine (params callee) (fst ae)) []).
        set (ne0 := mkEnv nv0 [] [] None (frame_ti Q callee) (ret callee)).
        match goal with |- context [?go (body callee) (S p) (S base) ne0 gin sg1 ?LL] =>
          change (go (body callee) (S p) (S base) ne0 gin sg1 LL) with (ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 LL) end.
        set (pns := map fst (params callee)).
        destruct (@bind_spec (combine (params callee) (fst ae)) [] (NoDup_nil _)) as (Bnd & Bkeys). fold nv0 in Bnd, Bkeys.
        assert (Comb : forall (ps:list (nat*ty)) (vs:list val) u, In u (map pname (combine ps vs)) -> In u (map fst ps)).
        { induction ps as [|x ps IHps]; intros vs u H; [destruct H|]. destruct vs as [|v0 vs]; [destruct H|]. destruct H as [<-|H]; [left; reflexivity|right; eauto]. }
        assert (Bin : forall u, bnd ne0 u -> In u (map pname (combine (params callee) (fst ae)))).
        { intros u H. destruct (Bkeys u H) as [I0|I0]; [exact I0|destruct I0; reflexivity]. }
        assert (Fin : forall u, in_force ne0 u = true -> bnd ne0 u).
        { intros u H. unfold in_force, in_decl in H. change (decl ne0) with (@nil dent) in H. change (ev ne0) with nv0 in H. change (eo ne0) with (@nil (nat*nat)) in H.
          cbn [existsb alook orb] in H. unfold bnd. change (ev ne0) with nv0. destruct (alook nv0 u); [discriminate|discriminate H]. }
        assert (Rgin : Reach g gin) by (eapply reach_trans; [exact Tr|apply reach_same; reflexivity]).
        assert (Ngin : nv gin = nn + nv g1) by reflexivity.
        assert (Nn : 1 <= nn) by (unfold nn; lia).
        assert (Rt1 : ert e1 = ert e) by exact (TypedStmts.ert_rdargs _ _ _ _ _ _ Ra).
        assert (Sb1 : sblock e1 (rslot g) = sblock e (rslot g)) by (unfold sblock, nslots; rewrite Rt1; reflexivity).
        assert (Kgin : stk (bks gin) = (e1, frame_of g) :: stk (bks g)) by reflexivity.
        assert (Vc : Inv (infer Q callee) pns gin ne0).
        { constructor.
          - exact (reach_trans (iv_sync V) Rgin).
          - split; [exact Bnd|constructor].
          - exact Tnd.
          - intros u c H. change (vm gin) with pm in H. destruct (Tp u c H) as [A|[A _]]; [discriminate A|]. rewrite Ngin. lia.
          - intros u H _. change (vm gin) with pm. pose proof (Th2 u (Bin u (Fin u H))) as N.
            destruct (alook pm u); [eauto|congruence].
          - intros u c H. change (vm gin) with pm in H. destruct (Tp u c H) as [A|[_ A]]; [discriminate A|exact A].
          - intros u H. exact (Comb _ _ _ (Bin u (Fin u H))).
          - reflexivity.
          - intros u H. exfalso. apply H. reflexivity.
          - intros x u c Ix Ic. rewrite Kgin in Ix. destruct Ix as [<-|Ix].
            + cbn [snd f_vm frame_of] in Ic. pose proof (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) Ic)). rewrite Ngin. lia.
            + pose proof (iv_deep V _ _ _ Ix Ic). rewrite Ngin. lia.
          - intros o Od F. change (GT gin) with (GT g1) in F. destruct (Tf o Od F) as [F0|(u & c & -> & A & B)].
            + right. destruct (iv_cov V Od F0) as [(v0 & c & Q0 & A & B)|[(x & Ix & H)|H]].
              * left. exists (e1, frame_of g). split; [rewrite Kgin; left; reflexivity|]. exists v0, c.
                split; [exact Q0|]. split; [exact A|exact (B1 v0 B)].
              * left. exists x. split; [rewrite Kgin; right; exact Ix|exact H].
              * right. unfold rslots in *. rewrite Kgin. cbn [flat_map fst snd f_rslot frame_of]. rewrite Sb1, map_app. apply in_or_app. right. exact H.
            + left. exists u, c. split; [reflexivity|]. split; [exact A|]. unfold bnd. change (ev ne0) with nv0.
              (* the parameter is bound *)
              assert (G : forall l (acc:list (nat*val)), In u (map pname l) \/ alook acc u <> None -> alook (bind_params l acc) u <> None).
              { unfold bind_params. induction l as [|pv l IHl]; intros acc H; [destruct H as [[]|H]; exact H|].
                cbn [fold_left]. apply IHl. destruct H as [[H|H]|H].
                - right. rewrite Resolve.alook_aset. unfold pname in H. rewrite H, Nat.eqb_refl. discriminate.
                - left. exact H.
                - right. rewrite Resolve.alook_aset. destruct (Nat.eqb (fst (fst pv)) u); [discriminate|exact H]. }
              unfold nv0. apply G. left. exact B.
          - change (GT gin) with (GT g1). pose proof (@targs_own args (params callee) e g sg [] ae sg1 Ra (iv_sync V) (iv_own V)) as Z. rewrite Tg in Z. exact Z. }
        assert (Kkc : Kok ((fr,e1)::K) gin) by (unfold Kok; rewrite Kgin; cbn [map snd fst]; f_equal; exact Kk).
        assert (Lgin : LogOk gin (note gin (S p) None ((S base,ne0)::(fr,e1)::K) L0)).
        { eapply log_note; [exact Vc|exact Kkc|]. eapply log_reach; eassumption. }
        assert (Tyc : TyE O (infer Q callee) (ret callee) ne0) by exact (callee_typed Fo Fg Pv).
        assert (Thc : TyH O sg1) by exact (TyH_hsame Hs1 Th).
        assert (Boc : Forall (body_ok Q (infer Q callee) (ret callee)) (body callee)) by (apply Forall_forall; exact (fo_body Fo)).
        assert (Frc : forall u, In u (dnl (body callee)) -> ~ In u pns).
        { intros u H I0. exact (st_disj Sc u I0 H). }
        pose proof (LO (body callee) (S base) (S p) (S base) (pred d) ((fr,e1)::K) _ _ ne0 gin sg1 _ O pns
                      Vc Kkc Tyc Thc Boc (st_nolet Sc) Frc (st_nd Sc) Lgin) as P1.
        destruct (ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1
                    (note gin (S p) None ((S base,ne0)::(fr,e1)::K) L0)) as [[[[ne|] sg2] g3] L3] eqn:Eu; destruct P1 as [Lg3 P1]; cbn [fst snd] in Lg3, P1.
        2:{ split; [cbn [fst snd]|intros e2 E; discriminate E]. exact Lg3. }
        destruct (P1 ne eq_refl) as (ds & D1 & D2 & _ & V3 & K3 & R3 & N3).
        set (ends := map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)).
        set (g4 := emit g3 ends).
        set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))).
        assert (R4 : Reach g3 g4).
        { apply reach_always. apply Forall_app. split; apply always_ends. }
        assert (Rb : Reach g3 back) by (eapply reach_trans; [exact R4|apply reach_same; reflexivity]).
        match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] eqn:Fin3 end.
        2:{ split; [cbn [fst snd]; eapply log_reach; eassumption|intros e2 E; discriminate E]. }
        (* what the call leaves in the environment, and what it fills *)
        set (g5 := match eret ne with Some vals => recv_evs back e1 rs 0 gn_dsts vals | None => back end).
        assert (Rtne : ert ne = ret callee).
        { pose proof (ert_ugo _ _ _ _ _ _ _ _ _ _ _ _ Eu) as Z. exact Z. }
        assert (E3 : Mod e e3 (st_defs (SCall gn_dsts gn args)) /\ (forall u, bnd e1 u -> bnd e3 u) /\
                     (forall j x y vals, eret ne = Some vals -> nth_error gn_dsts j = Some x -> nth_error vals j = Some y -> bnd e3 x) /\ ert e3 = ert e).
        { unfold mbind at 1 in Fin3. match type of Fin3 with context [mfold ?fn ?l tt sg2] => destruct (mfold fn l tt sg2) as [[u0|] s3] eqn:Kl; [|discriminate Fin3] end.
          destruct gn_dsts as [|d0 dr].
          - unfold mret in Fin3. injection Fin3 as <- _. split; [exact (mod_weak _ M1 (fun v0 (I0:In v0 []) => match I0 with end))|]. split; [auto|].
            split; [intros [|j] x y vals _ N; discriminate N|exact Rt1].
          - destruct (eret ne) as [rv|]; [|unfold mabort in Fin3; discriminate Fin3].
            destruct (@recvs_env _ _ _ _ _ _ Fin3) as (M2 & Ba & Bv). split; [exact (mod_trans M1 M2)|]. split; [exact Ba|].
            split; [intros j x y vals Q0; injection Q0 as <-; exact (Bv j x y)|]. rewrite (TypedStmts.ert_recvs _ _ _ _ _ _ Fin3). exact Rt1. }
        destruct E3 as (M3 & B3 & Bv & Rt3).
        assert (R5 : Reach back g5 /\ vm g5 = vm g /\ vstack g5 = vstack g /\ rslot g5 = rslot g /\ stk (bks g5) = stk (bks g) /\ nv g5 = nv g3 /\
                     (forall o, Nat.odd o = true -> filled (GT g5) o ->
                        filled (GT back) o \/ exists j x y vals, eret ne = Some vals /\ nth_error gn_dsts j = Some x /\ nth_error vals j = Some y /\ o = vobj (vc g x))).
        { assert (Sb : Reach g0 back) by exact (reach_trans (iv_sync V3) Rb).
          assert (Rv : forall xs vals i h, Reach g0 h -> vm h = vm g -> vstack h = vstack g -> rslot h = rslot g -> stk (bks h) = stk (bks g) -> nv h = nv g3 ->
                    let h' := recv_evs h e1 rs i xs vals in
                    Reach h h' /\ vm h' = vm g /\ vstack h' = vstack g /\ rslot h' = rslot g /\ stk (bks h') = stk (bks g) /\ nv h' = nv g3 /\
                    (forall o, Nat.odd o = true -> filled (GT h') o -> filled (GT h) o \/
                       exists j x y, nth_error xs j = Some x /\ nth_error vals j = Some y /\ o = vobj (vc g x))).
          { induction xs as [|x xr IHx]; intros vals i h Sh Vh Sth Rh Kh Nh; cbv zeta; cbn [recv_evs].
            - split; [apply reach_refl|]. repeat (split; [assumption|]). auto.
            - destruct vals as [|y yr]; [split; [apply reach_refl|]; repeat (split; [assumption|]); auto|].
              set (h1 := match y with VRef k _ _ _ => emit h (move_ev (rloc rs i) (vloc_ (vc h x)) k (vtk e1 x)) | VDead => h end).
              assert (A1 : Reach h h1 /\ vm h1 = vm g /\ vstack h1 = vstack g /\ rslot h1 = rslot g /\ stk (bks h1) = stk (bks g) /\ nv h1 = nv g3 /\
                          (forall o, Nat.odd o = true -> filled (GT h1) o -> filled (GT h) o \/ o = vobj (vc g x))).
              { unfold h1. destruct y as [|k cl lam cf]; [split; [apply reach_refl|]; repeat (split; [assumption|]); auto|].
                set (mv := move_ev (rloc rs i) (vloc_ (vc h x)) k (vtk e1 x)).
                assert (Rm : Reach h (emit h mv)) by (apply reach_always, always_move).
                split; [exact Rm|]. split; [exact Vh|]. split; [exact Sth|]. split; [exact Rh|]. split; [rewrite stk_emit; exact Kh|]. split; [exact Nh|].
                intros o Od F. destruct (@reach_fill h (emit h mv) mv Rm Sh eq_refl o Od F) as [[A _]|(z & Iz & Bx)]; [left; exact A|right].
                assert (Dk : Forall (dk 0 (fun o0 => o0 = vobj (vc g x)) 0) mv).
                { apply dk_move, ok_cell. right. unfold vc. rewrite Vh. reflexivity. }
                rewrite Forall_forall in Dk. destruct (proj1 (Dk z Iz) o Bx Od) as [(c & _ & L1)|Q0]; [lia|exact Q0]. }
              destruct A1 as (R1 & V1 & S1 & Q1 & K1' & N1' & F1).
              destruct (IHx yr (Datatypes.S i) h1 (reach_trans Sh R1) V1 S1 Q1 K1' N1') as (R2 & V2 & S2 & Q2 & K2' & N2' & F2).
              split; [exact (reach_trans R1 R2)|]. repeat (split; [assumption|]). intros o Od F. destruct (F2 o Od F) as [F0|(j & x0 & y0 & A & B & C)].
              + destruct (F1 o Od F0) as [F3|F3]; [left; exact F3|right; exists 0, x, y; auto].
              + right. exists (Datatypes.S j), x0, y0. auto. }
          unfold g5. destruct (eret ne) as [vals|].
          - destruct (Rv gn_dsts vals 0 back Sb eq_refl eq_refl eq_refl eq_refl eq_refl) as (R2 & V2 & S2 & Q2 & K2' & N2' & F2).
            repeat (split; [assumption|]). intros o Od F. destruct (F2 o Od F) as [F0|(j & x & y & A & B & C)]; [left; exact F0|right; exists j, x, y, vals; auto].
          - split; [apply reach_refl|]. repeat (split; [reflexivity|]). auto. }
        destruct R5 as (R5 & V5 & S5 & Rs5 & K5 & N5 & F5).
        set (g6 := emit g5 (map (fun c => EEnd (vobj c)) (seq rs nn))).
        set (g7 := snapshot e3 sg3 g6).
        assert (R6 : Reach g3 g7).
        { eapply reach_trans; [exact Rb|]. eapply reach_trans; [exact R5|]. apply reach_snap, reach_always, always_ends. }
        assert (K7 : stk (bks g7) = stk (bks g)).
        { change (stk (bks g7)) with (stk (bks g6)). unfold g6. rewrite stk_emit. exact K5. }
        assert (V7 : vm g7 = vm g) by exact V5.
        assert (N7 : nv g7 = nv g3) by exact N5.
        assert (S7 : Reach g0 g7) by exact (reach_trans (iv_sync V3) R6).
        assert (V6 : Inv I sc g7 e3).
        { constructor.
          - exact S7.
          - exact (m_nd M3 (iv_nd V)).
          - rewrite V7. exact (iv_vnd V).
          - intros u c H. rewrite V7 in H. pose proof (iv_lt V _ H). lia.
          - intros u H He. rewrite V7. rewrite (m_eo M3) in He. exact (iv_has V _ (m_force M3 _ H) He).
          - intros u c H. rewrite V7 in H. exact (iv_sc V _ H).
          - intros u H. exact (iv_force V _ (m_force M3 _ H)).
          - change (vstack g7) with (vstack g5). rewrite S5, (m_decl M3). exact (iv_vst V).
          - intros u H. rewrite (m_eo M3) in H. exact (iv_objs V _ H).
          - intros x u c Ix Ic. rewrite K7 in Ix. pose proof (iv_deep V _ _ _ Ix Ic). lia.
          - intros o Od F. change (GT g7) with (GT g6) in F.
            destruct (@ends_fill (seq rs nn) g5 o (sync_even (reach_trans (iv_sync V3) (reach_trans Rb R5))) Od F) as [F6 Nrs].
            assert (Rsl : rslots g7 e3 = rslots g e).
            { unfold rslots, sblock, nslots. change (rslot g7) with (rslot g5). rewrite Rs5, K7, Rt3. reflexivity. }
            destruct (F5 o Od F6) as [Fb|(j & vv & y & vals & Qv & Nx & Ny & ->)].
            2:{ pose proof (Bv _ _ _ _ Qv Nx Ny) as Bvv.
                assert (F1 : in_force e3 vv = true).
                { unfold in_force. unfold bnd in Bvv. destruct (alook (ev e3) vv); [|congruence]. rewrite orb_true_r. reflexivity. }
                pose proof (m_force M3 _ F1) as F0.
                assert (No : alook (eo e) vv = None).
                { destruct (alook (eo e) vv) eqn:Eo; [|reflexivity]. exfalso.
                  apply (@def_typed _ Q I rt (SCall gn_dsts gn args) vv Bo); [exact (nth_error_In _ _ Nx)|]. apply (iv_objs V). congruence. }
                destruct (iv_has V _ F0 No) as (c & Hc). left. exists vv, c. unfold vc. rewrite Hc, V7.
                split; [reflexivity|]. split; [exact Hc|exact Bvv]. }
            change (GT back) with (GT g4) in Fb.
            destruct (@reach_fill g3 g4 ends R4 (iv_sync V3) eq_refl o Od Fb) as [[F3 Ne]|(x & Ix & Bx)].
            2:{ unfold ends in Ix. apply in_app_or in Ix as [Ix|Ix]; apply in_map_iff in Ix as (z & <- & _); destruct Bx. }
            destruct (iv_cov V3 Od F3) as [(u & c & -> & A & B)|[(x & Ix & H)|H]].
            + exfalso. apply Ne. unfold ends. apply in_or_app. right. apply (in_map (fun c => EEnd (vobj c))).
              unfold frame_cells. apply in_or_app. left. apply in_map_iff. exists (u,c). split; [reflexivity|exact (alook_In _ _ A)].
            + rewrite K3, Kgin in Ix. destruct Ix as [<-|Ix].
              * cbn [fst snd f_vm frame_of] in H. destruct H as (u & c & -> & A & B). left. exists u, c.
                split; [reflexivity|]. split; [rewrite V7; exact A|exact (B3 u B)].
              * right. left. exists x. split; [rewrite K7; exact Ix|exact H].
            + right. right. rewrite Rsl. unfold rslots in H. rewrite R3, K3, Kgin in H. change (rslot gin) with rs in H.
              cbn [flat_map fst snd f_rslot frame_of] in H. rewrite Sb1, map_app in H. apply in_app_or in H as [H|H]; [|exact H].
              exfalso. apply Nrs. unfold sblock, nslots in H. rewrite Rtne in H. exact H.
          - change (GT g7) with (GT g6).
            assert (N4 : nown (GT back)).
            { change (GT back) with (GT g4). apply (@reach_nown g3 g4 ends R4 (iv_sync V3) eq_refl); [apply Forall_app; split; apply ends_own|exact (iv_own V3)]. }
            assert (N5_ : nown (GT g5)).
            { unfold g5. destruct (eret ne) as [vals|]; [|exact N4]. exact (proj2 (@recvs_own gn_dsts vals e1 rs 0 back (reach_trans (iv_sync V3) Rb) N4)). }
            apply (@reach_nown g5 g6 (map (fun c => EEnd (vobj c)) (seq rs nn))); [apply reach_always, always_ends|exact (reach_trans (iv_sync V3) (reach_trans Rb R5))|reflexivity|apply ends_own|exact N5_]. }
        assert (Kk7 : Kok K g7) by (unfold Kok in *; rewrite K7; exact Kk).
        fold g5. fold g6. fold g7.
        match goal with |- context [note g6 ?a ?b ?c ?d] => change (note g6 a b c d) with (note g7 a b c d) end.
        split; [cbn [fst snd]; eapply log_note; [exact V6|exact Kk7|exact (log_reach R6 Lg3)]|].
        intros e4 E. cbn [fst snd] in E |- *. injection E as <-. exists []. rewrite app_nil_r.
        split; [exact (m_decl M3)|]. split; [constructor|]. split; [reflexivity|]. cbn [names_ map]. rewrite app_nil_r.
        split; [exact V6|]. split; [exact K7|]. split; [exact Rs5|]. lia.
      + (* SDecl *)
        assert (Nv : ~ In v sc) by (apply Fr; left; reflexivity).
        destruct (exec_s Q (S f) (SDecl v t) e sg) as [[e1|] sg1] eqn:X.
        2:{ cbn [exec_s] in X. unfold mret in X. discriminate X. }
        destruct (@decl_exec _ Q (S f) v t e sg e1 sg1 X) as [-> ->].
        destruct (@sdecl_inv I sc v t e g sg V Nv) as (V1 & (dd & D1 & D2 & D3 & D4) & K1 & R1 & N1).
        split; [cbn [fst snd]; eapply log_reach; [|exact Lg]|].
        { eapply reach_trans; [|apply reach_snap, reach_gtemps]. apply reach_same; reflexivity. }
        intros e2 E. cbn [fst snd] in *. injection E as <-. exists [dd]. split; [exact D1|].
        split. { constructor; [rewrite D2; split; [left; reflexivity|split; assumption]|constructor]. }
        split; [discriminate|]. cbn [names_ map]. rewrite D2. auto.
      + (* SLab *)
        pose proof (IH (SBlk b) fr p base d K I rt e g sg L O sc V Kk Ty Th (body_ok_lab Bo) Nl Fr Nd Lg) as P1.
        destruct (uexec Q f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [Lg1 P1]; cbn [fst snd] in *.
        2:{ split; [exact Lg1|]. intros e2 E. discriminate E. }
        split; [exact Lg1|]. intros e2 E. cbn [fst] in E. injection E as <-.
        destruct (P1 e1 eq_refl) as (ds & D1 & D2 & Cp & V1 & K1 & R1 & N1). exists ds. split; [exact D1|]. split; [exact D2|]. split; [exact Cp|].
        split; [destruct V1; constructor; assumption|]. auto.
    - (* the statements that are a step of the log *)
      assert (U : uexec Q (S f) p fr base d K s e g sg L =
        (let q := S p in let L0 := note g q None ((fr,e)::K) L in
         match exec_s Q (S f) s e sg with
         | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 q None ((fr,e1)::K) L0)
         | (None, sg1) => ((None, sg1), tstuck s e g sg, L0) end)).
      { destruct s; try discriminate Sp; reflexivity. }
      rewrite U. cbv zeta.
      assert (Cp : compound s = false) by (destruct s; try discriminate Sp; reflexivity). rewrite Cp.
      assert (Lg0 : LogOk g (note g (S p) None ((fr,e)::K) L)) by (eapply log_note; eassumption).
      destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:X.
      2:{ split; [cbn [fst snd]|intros e1 E; discriminate E]. eapply log_reach; [apply reach_tstuck, sync_even, (iv_sync V)|exact Lg0]. }
      set (g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1))).
      assert (Rg : Reach g g1).
      { eapply reach_trans; [exact (@atom_reach _ Q (S f) s e g sg e1 sg1 X (sync_even (iv_sync V)))|]. apply reach_snap, reach_gtemps. }
      destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
      + destruct s; try discriminate So.
        assert (Nv : ~ In v sc) by (apply Fr; left; reflexivity).
        destruct (@obj_inv f I rt sc O v t e g sg e1 sg1 V Ty Bo Nv X) as (V1 & (dd & D1 & D2 & D3 & D4) & K1 & R1 & N1).
        fold g1 in V1, K1, R1, N1.
        assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
        split; [cbn [fst snd]; eapply log_note; [exact V1|exact Kk1|eapply log_reach; eassumption]|].
        intros e2 E. cbn [fst snd] in *. injection E as <-. exists [dd]. split; [exact D1|].
        split. { constructor; [rewrite D2; split; [left; reflexivity|split; assumption]|constructor]. }
        split; [discriminate|]. cbn [names_ map]. rewrite D2. auto.
      + assert (Pl : leafp s) by (destruct s; try discriminate Sp; try discriminate So; exact Logic.I).
        destruct (@leaf_inv f I rt sc O s e g sg e1 sg1 V Ty Bo Pl X) as (V1 & D1 & K1 & R1 & N1).
        fold g1 in V1, K1, R1, N1.
        assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
        split; [cbn [fst snd]; eapply log_note; [exact V1|exact Kk1|eapply log_reach; eassumption]|].
        intros e2 E. cbn [fst snd] in *. injection E as <-. exists []. rewrite app_nil_r.
        split; [exact D1|]. split; [constructor|]. split; [reflexivity|]. cbn [names_ map]. rewrite app_nil_r. auto.
  Qed.
End Run.

(* ---------- the run ---------- *)
Lemma resolved_params : forall P n h, find_fn (res_prog P) n = Some h -> NoDup (map fst (params h)).
Proof. intros P n h H. unfold res_prog, find_fn in H. apply find_some in H as [I0 _]. apply in_map_iff in I0 as (g & <- & _).
  destruct (resolve_facts g) as (out & c' & _ & _ & _ & _ & N & _). exact N. Qed.

Theorem cover_own : forall P entry m fuel chs x, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  In x (log_of (res_prog P) entry fuel chs) -> Cover_at (run_tr (res_prog P) entry fuel chs) x /\ nown (st (run_tr (res_prog P) entry fuel chs) (en x)) /\
    fmt (skipn (en x) (run_tr (res_prog P) entry fuel chs)).
Proof. intros P entry m fuel chs x W Fm Ix. unfold log_of in Ix. apply in_rev in Ix. unfold run_tr.
  set (Q := res_prog P) in *.
  assert (Lg : LogOk (snd (fst (urun Q entry fuel chs))) (snd (urun Q entry fuel chs))).
  { assert (Fm' : find_fn (map resolve_fn P) entry = Some m) by exact Fm.
    pose proof (@wf_prog_ok _ P entry W) as Po. change (map resolve_fn P) with Q in Po.
    assert (Qst : forall n h, find_fn Q n = Some h -> Stat h) by (intros n h; apply (@find_resolved P)).
    assert (Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h))) by (intros n h; apply (@resolved_params P)).
    destruct (@root_typed _ P entry m W Fm') as (Ty & Bo & Pm). change (map resolve_fn P) with Q in Ty, Bo.
    unfold urun. rewrite Fm.
    assert (En : env_for Q m = mkEnv [] [] [] None (frame_ti Q m) (ret m)) by (unfold env_for; rewrite Pm; reflexivity).
    assert (V : Inv (infer Q m) [] (groot m) (env_for Q m)).
    { rewrite En. constructor; cbn.
      - apply reach_same; reflexivity.
      - split; constructor.
      - constructor.
      - intros ? ? H. discriminate H.
      - intros v H. discriminate H.
      - intros ? ? H. discriminate H.
      - intros v H. discriminate H.
      - reflexivity.
      - intros v H. congruence.
      - intros ? ? ? [].
      - intros o _ (p & t & []).
      - intros o t _ []. }
    pose proof (@stmt_inv Q Po Qst Qnd fuel (SBlk (body m)) 0 1 0 fuel [] _ _ (env_for Q m) (groot m) (init_stn (snum_prog Q) chs) []
                  (init_oty_n (snum_prog Q)) [] V eq_refl Ty (TyH_init _ _) Bo) as S.
    refine (proj1 (S _ _ _ _)).
    - apply nolet_go. exact (st_nolet (Qst _ _ Fm)).
    - intros v _ [].
    - rewrite dnums_blk. exact (st_nd (Qst _ _ Fm)).
    - constructor. }
  unfold LogOk in Lg. rewrite Forall_forall in Lg. destruct (Lg x Ix) as [_ [C N]].
  split; [|exact N]. destruct N as [N _]. intros o p t I0 Od. apply C; [exact Od|]. exists p, t. exact I0. Qed.
Theorem cover_run : Cover_run.
Proof. intros P entry m fuel chs x W Fm Ix. exact (proj1 (@cover_own P entry m fuel chs x W Fm Ix)). Qed.
End WithTable.

(** RecordLeafStmt.v -- bridge A, every statement that is a step of the log, from the state of the run and the state of the walk: the events that it adds
    are justified, the records coming from the walk of the statement ([Rule.s_leaf]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf UnfoldedFacts Trace TraceSem RunKinds LifetimeCover RecordPlaces RecordStatement RecordLeaf RecordSteps ScopeInv LifetimeCoverRun WalkRecords LeafRecordKinds MakingNodes RecordLog.
From Staccato Require OriginGhost.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- the blocks of the names ---------- *)
(** the blocks of the declarations of the names in scope are among [Is] *)
Definition Born (F:Rule.frame) (sc:list nat) (Is:list nat) : Prop :=
  In (fst (fdflt F)) Is /\
  forall v, In v sc -> (forall x, alook_ (fvar F) v = Some x -> In (fst x) Is) /\ (forall x, alook_ (fobj F) v = Some x -> In (fst x) Is).
(** every block of [Is] contains the positions from [lo] to [hi] *)
Definition Open (W:facts) (Is:list nat) (lo hi:nat) : Prop := forall i, In i Is -> bs (blook W i) <= lo /\ hi <= be (blook W i).
Lemma open_sub : forall W Is a b a' b', Open W Is a b -> a <= a' -> b' <= b -> Open W Is a' b'.
Proof. intros W Is a b a' b' H A B i I. destruct (H i I). split; lia. Qed.
Lemma born_in : forall W F sc Is lo hi q v, Born F sc Is -> Open W Is lo hi -> lo <= q <= hi -> In v sc ->
  forall w, BornOk W q (Some (born_var F w v)).
Proof. intros W F sc Is lo hi q v [Bd B] O L I w. unfold born_var, BornOk.
  assert (In (fst (match alook_ (fvar F) v with Some x => x | None => fdflt F end)) Is) as J.
  { destruct (alook_ (fvar F) v) eqn:E; [exact (proj1 (B v I) _ E)|exact Bd]. }
  destruct (match alook_ (fvar F) v with Some x => x | None => fdflt F end) as [bo x]. cbn [fst] in J. destruct (O bo J). lia. Qed.
Lemma born_place : forall W F sc Is lo hi q pl w, Born F sc Is -> Open W Is lo hi -> lo <= q <= hi ->
  (forall v, In v (pl_vars pl) -> In v sc) -> (forall o, In o (pl_objs pl) -> isstatn o = false -> In o sc) ->
  BornOk W q (rborn (s4_resolve F w pl)).
Proof. intros W F sc Is lo hi q pl w B O L. induction pl as [o p|v p|c IH p]; intros V Ob; cbn [s4_resolve].
  - destruct (isstatn o) eqn:S; cbn [rborn]; [exact I|]. destruct (alook_ (fobj F) o) as [[bo so]|] eqn:E; [|exact I].
    unfold BornOk. destruct B as [_ B]. destruct (B o (Ob o (or_introl eq_refl) S)) as [_ B2]. specialize (B2 _ E). cbn [fst] in B2.
    destruct (O bo B2). lia.
  - cbn [rborn]. exact (@born_in W F sc Is lo hi q v B O L (V v (or_introl eq_refl)) w).
  - cbn [rborn]. apply IH; [exact V|exact Ob]. Qed.

Lemma resolve_indep : forall F w w' pl, rbase (s4_resolve F w pl) = rbase (s4_resolve F w' pl) /\ rpath (s4_resolve F w pl) = rpath (s4_resolve F w' pl).
Proof. intros F w w' pl. induction pl as [o p|v p|c IH p]; cbn [s4_resolve].
  - destruct (isstatn o); split; reflexivity.
  - split; reflexivity.
  - cbn [rbase rpath]. destruct IH as [A B]. rewrite A, B. split; reflexivity. Qed.

(* ---------- the run ---------- *)
(** a decay of an exclusive reference is recorded as one making *)
Lemma decay_ev : forall a b k tk, is_decay k tk = true -> kx k = true -> exists x, move_ev a b k tk = [EMake b (fst a, snd a ++ [Dr]) x].
Proof. intros a b k tk D K. destruct k; try discriminate K; destruct tk as [[]|]; try discriminate D; eexists; reflexivity. Qed.
Definition gl (s:Sem.st) : nat * nat := (gid s, litid s).
Definition ids_ok (sn:nat) (s:Sem.st) : Prop := litid s = 2 + sn /\ gid s <= 2 + sn.
Lemma ids_gl : forall sn s s', gl s' = gl s -> ids_ok sn s -> ids_ok sn s'.
Proof. intros sn s s' E [A B]. unfold gl in E. injection E as E1 E2. split; congruence. Qed.
Lemma gl_hsame : forall s s', RunKinds.hsame s s' -> gl s' = gl s.
Proof. intros s s' (_ & _ & A & B & _). unfold gl. congruence. Qed.

(** the cell of a loaded reference has the kind of the type of the place *)
Lemma cell_kind : forall O I rt e pl sg r s1 t ob k l lam f, TyE O I rt e -> TyH O sg -> place_ty I pl = Some t ->
  res e pl sg = (Some r, s1) -> alook (objt s1) (fst (fst (fst r))) = Some ob -> plook (cells ob) (snd (fst (fst r))) = Some (VRef k l lam f) ->
  exists s, t = TRef k s.
Proof. intros O I rt e pl sg r s1 t ob k l lam f E Hp Pt R Ob Pl. destruct (res_full E Hp R Pt) as (K1 & At).
  pose proof (TyH_hsame K1 Hp) as Hp1. destruct (th_cell Hp1 Ob (plook_In _ _ Pl)) as (T & P1 & P2).
  destruct At as (T' & t' & At1 & At2 & At3). assert (T' = T) by congruence. subst T'. rewrite At2 in P2.
  destruct At3 as [->|[_ Nr]].
  - destruct P2 as (s & Q & _). exists s. injection Q as ->. reflexivity.
  - destruct P2 as (s & Q & _). injection Q as ->. discriminate Nr. Qed.

(** what [res] gives: the choices made, the resolved path *)
Lemma res_split : forall e pl sg r s1, res e pl sg = (Some r, s1) ->
  exists q s2, elems_pl pl sg = (Some q, s2) /\ res_old e q s2 = (Some r, s1) /\ chosen pl sg = q.
Proof. intros e pl sg r s1 H. unfold res, mbind in H. unfold chosen. destruct (elems_pl pl sg) as [[q|] s2]; [|discriminate].
  exists q, s2. auto. Qed.
Lemma pl_of_elems : forall F w pl sg q s2, elems_pl pl sg = (Some q, s2) ->
  rbase (s4_resolve F w q) = rbase (s4_resolve F w pl) /\ rpath (s4_resolve F w q) = rpath (s4_resolve F w pl)
  /\ pl_objs q = pl_objs pl /\ pl_vars q = pl_vars pl.
Proof. intros F w pl sg q s2 H. exact (elems_resolve F w _ _ H). Qed.
Lemma rcont_is : forall F w pl, rcont (s4_resolve F w pl) = OriginGhost.rcont_of (ffid F) pl.
Proof. intros F w. induction pl as [o p|v p|c IH p]; cbn [s4_resolve OriginGhost.rcont_of].
  - destruct (isstatn o); reflexivity.
  - reflexivity.
  - cbn [rcont]. rewrite IH. reflexivity. Qed.

Section Names.
  Variables (I:tinfo) (sc:list nat) (g:ghost) (e:env) (sn:nat).
  Hypothesis Iv : Inv I sc g e.
  Lemma no_obj : forall v, tlookup (vars I) v <> None -> alook (eo e) v = None.
  Proof. intros v H. destruct (alook (eo e) v) eqn:E; [|reflexivity]. exfalso. apply H, (iv_objs Iv). congruence. Qed.
  Lemma cell_of : forall v, in_force e v = true -> tlookup (vars I) v <> None -> (exists c, alook (vm g) v = Some c) /\ In v sc.
  Proof. intros v F T. destruct (iv_has Iv _ F (no_obj _ T)) as (c & Hc). split; [eauto|exact (iv_sc Iv _ Hc)]. Qed.
  Lemma run_below : below (nv g) (vm g :: vks g).
  Proof. intros m v c [<-|Im] Jv.
    - exact (iv_lt Iv _ (alook_In_nd _ _ _ (iv_vnd Iv) Jv)).
    - unfold vks in Im. apply in_map_iff in Im as (x & <- & Ix). exact (iv_deep Iv _ _ _ Ix Jv). Qed.

  (** a place that resolves: its names have cells (those read through) and are in scope *)
  Lemma way_names : forall O rt e0 pl s r s1, TyE O I rt e0 -> eo e0 = eo e -> (forall v, in_force e0 v = true -> in_force e v = true) ->
    litid s = 2 + sn -> res_old e0 pl s = (Some r, s1) -> place_ty I pl <> None ->
    pl_ok sn e0 g pl /\ (forall v, In v (pl_vars pl) -> In v sc) /\ (forall o, In o (pl_objs pl) -> isstatn o = false -> In o sc).
  Proof.
    intros O rt e0 pl s r s1 Ty Eo Fo Li. revert r s1. induction pl as [o p|v p|c IH p]; intros r s1 R P; cbn [res_old] in R.
    - destruct (in_force e0 o) eqn:F.
      + destruct (alook (eo e0) o) as [oid|] eqn:Q; [|discriminate R].
        assert (Ns : isstatn o = false). { destruct (isstatn o) eqn:S; [|reflexivity]. rewrite (te_static Ty _ S) in F. discriminate F. }
        split; [|split].
        * split; [intros o' [<-|[]] S; congruence|intros v []].
        * intros v [].
        * intros o' [<-|[]] _. apply (iv_force Iv), Fo, F.
      + destruct (isstatn o) eqn:S; [|discriminate R]. unfold mbind, mget in R. destruct (Nat.ltb_spec (stid o) (litid s)) as [L|L]; [|discriminate R].
        split; [|split].
        * split; [|intros v []]. intros o' [<-|[]] _. split; [exact F|]. unfold stid in L. lia.
        * intros v [].
        * intros o' [<-|[]] S'. congruence.
    - unfold mbind in R. destruct (rd e0 v false s) as [[[x e1]|] s'] eqn:Rd; [|discriminate R]. apply rd_spec_ in Rd as (Hv & _ & _ & _).
      assert (F : in_force e v = true). { apply Fo. unfold in_force. rewrite Hv, orb_true_r. reflexivity. }
      assert (T : tlookup (vars I) v <> None). { intro N. cbn [place_ty] in P. rewrite N in P. apply P. reflexivity. }
      destruct (cell_of _ F T) as [C S]. split; [|split].
      + split; [intros o []|intros v' [<-|[]]; exact C].
      + intros v' [<-|[]]. exact S.
      + intros o [].
    - unfold mbind at 1 in R. destruct (res_old e0 c s) as [[r1|] s'] eqn:Rc; [|discriminate R].
      cbn [place_ty] in P. assert (Pc : place_ty I c <> None). { intro N. rewrite N in P. apply P. reflexivity. }
      destruct (IH _ _ eq_refl Pc) as ((A & B) & C & D). cbn [pl_objs pl_vars].
      split; [split; [exact A|exact B]|]. split; [exact C|exact D].
  Qed.
End Names.

(** the makings of the events of one statement have the node [n] *)
Definition all_are (sig:nat -> node) (g g':ghost) (n:node) : Prop := forall i, nt g <= i < nt g' -> sig i = n.

Section Leaf.
  Variables (Q:prog) (I:tinfo) (rt:option ty) (sc:list nat) (e:env) (g:ghost) (sg:Sem.st) (O:RunKinds.oty).
  Variables (F:Rule.frame) (W:facts) (sn q:nat) (K:list (nat*env)) (sig:nat -> node) (w:facts) (rest:list stmt) (b d:nat) (Is:list nat).
  Variables (f:nat) (Rh:hid).
  Hypothesis Iv : Inv I sc g e.
  Hypothesis Ty : TyE O I rt e.
  Hypothesis Th : TyH O sg.
  Hypothesis Id : ids_ok sn sg.
  Hypothesis Fi : fty F = I.
  Hypothesis Ft : fret F = rt.
  Hypothesis Fr : fR F = Some Rh.
  Hypothesis Bw : Bnd w.
  Hypothesis Pw : fpos w = q.
  Hypothesis Bo : Born F sc Is.
  Hypothesis Op : Open W Is q q.
  Notation lit := (2 * (2 + sn)).
  Notation call := (call_u Q no_dtor d).
  Notation J e1 g' := (Jd W lit sn q ((ffid F, e1) :: K) (vm g :: vks g) sig g g' (nt g)).

  Let Born_var : forall v, In v sc -> forall w0, BornOk W q (Some (born_var F w0 v)).
  Proof. intros v H w0. exact (@born_in W F sc Is q q q v Bo Op (conj (le_n q) (le_n q)) H w0). Qed.

  Theorem leaf_just : forall s e1 sg1, leafp s -> wf_stmt Q I rt s = true ->
    exec_s Q (S f) s e sg = (Some e1, sg1) ->
    Fx (snd (s_leaf no_dtor call s rest b F w)) W ->
    all_are sig g (atom s e g sg e1 sg1) (node_of (ffid F) (Rule.V Rh 0) s) ->
    J e1 (atom s e g sg e1 sg1).
  Proof.
    intros s e1 sg1 Lp Wf0 X Fx0 Sg.
    pose proof (@run_below I sc g e Iv) as Bl.
    destruct Id as [Li Gi].
    assert (Born_var' : forall v, In v sc -> forall w0, BornOk W q (Some (born_var F w0 v))) by exact Born_var.
    assert (Vk : forall v, vtk e v = tkind (tlookup (vars I) v)) by (intro; apply (vtk_vars _ Ty)).
    assert (Vty : forall v, vtype F v = tlookup (vars I) v) by (intro; unfold vtype; rewrite Fi; reflexivity).
    (* a variable that is defined *)
    assert (Def : forall e0 v x s0 e' s', define e0 v x s0 = (Some e', s') -> (forall u, in_force e0 u = true -> in_force e u = true) ->
              tlookup (vars I) v <> None -> (exists c, alook (vm g) v = Some c) /\ In v sc).
    { intros e0 v x s0 e' s' D M T. unfold define in D. destruct (in_force e0 v) eqn:Fv; [|discriminate D].
      exact (cell_of Iv _ (M _ Fv) T). }
    (* a variable that is read *)
    assert (Rdv : forall e0 u tk s0 xe s', rdt e0 u tk s0 = (Some xe, s') -> TyE O I rt e0 -> (forall v, in_force e0 v = true -> in_force e v = true) ->
              tlookup (vars I) u <> None /\ (exists c, alook (vm g) u = Some c) /\ In u sc).
    { intros e0 u tk s0 xe s' R T0 M. destruct (@rdt_mod _ _ _ _ _ _ R) as (x & Hx & Nd & _ & _ & _).
      pose proof (te_ev T0 _ _ (alook_In _ _ Hx)) as Kx. destruct x as [|k l lam f0]; [congruence|]. destruct Kx as (s2 & Tu & _).
      assert (T : tlookup (vars I) u <> None) by congruence. split; [exact T|].
      apply (cell_of Iv); [|exact T]. apply M. unfold in_force. rewrite Hx, orb_true_r. reflexivity. }
    (* a place: the way, the walk's locus *)
    assert (Way : forall e0 pl s0 r s1, TyE O I rt e0 -> eo e0 = eo e -> (forall v, in_force e0 v = true -> in_force e v = true) ->
              litid s0 = 2 + sn -> res e0 pl s0 = (Some r, s1) -> place_ty I pl <> None ->
              forall g1 lc wy s3, tplace e0 g pl s0 = (g1, lc, wy, s3) ->
              (exists rr, wy = Some rr /\ fst rr = fst (fst r) /\ objt s1 = objt s3) /\ pl_ok sn e0 g (chosen pl s0) /\
              BornOk W q (rborn (s4_resolve F w pl))).
    { intros e0 pl s0 r s1 T0 E0 M L0 R P g1 lc wy s3 Tp.
      destruct (res_split _ _ _ R) as (pq & s2 & El & Ro & Ch).
      destruct (place_ty_elems I _ _ El) as (Hs & Pq).
      assert (Ls : litid s2 = 2 + sn) by (destruct Hs as (_ & _ & _ & H & _); congruence).
      assert (P' : place_ty I pq <> None) by (rewrite Pq; exact P).
      destruct (@way_names I sc g e sn Iv O rt e0 pq s2 r s1 T0 E0 M Ls Ro P') as (Ok & Vs & Os).
      destruct (pl_of_elems F w _ _ El) as (_ & _ & Eo1 & Ev1). rewrite Ev1 in Vs. rewrite Eo1 in Os.
      split; [|split; [rewrite Ch; exact Ok|exact (@born_place W F sc Is q q q pl w Bo Op (conj (le_n q) (le_n q)) Vs Os)]].
      unfold tplace in Tp. rewrite Ch, El in Tp.
      destruct (@tres_res e0 pq s2 r s1 Ro g s2) as (g1' & lc' & T); [repeat split|].
      rewrite T in Tp. injection Tp as _ _ <- <-. eexists. split; [reflexivity|]. split; [reflexivity|].
      exact (proj1 (res_old_hsame _ _ _ Ro)). }
    assert (Wp : forall pl t, wf_place I pl = Some t -> place_ty I pl = Some t) by (intros; apply wf_place_ty; assumption).
    assert (Wq : forall pl, tplace e g pl sg = tplace e g pl sg) by reflexivity.
    assert (Eo1 : match s with SObj _ _ => True | _ => eo e1 = eo e end).
    { assert (Pp : plain s) by (destruct s; try exact Logic.I; exfalso; exact Lp).
      assert (Wf1 : wf_stmt Q (fty F) (fret F) s = true) by (rewrite Fi, Ft; exact Wf0).
      assert (Ty1 : TyE O (fty F) (fret F) e) by (rewrite Fi, Ft; exact Ty).
      pose proof (proj1 (@leaf_env _ Q f s e sg e1 sg1 O F Pp Wf1 Ty1 X)) as M. destruct s; try exact Logic.I; exact (m_eo M). }
    destruct s; try (exfalso; exact Lp); try (cbn in Wf0; discriminate Wf0); cbn [exec_s] in X; cbn [atom] in Sg |- *.
    - (* SSetk *)
      unfold mbind at 1 in X. destruct (res e p sg) as [[r|] s1] eqn:R; [|discriminate X].
      cbn [wf_stmt] in Wf0. destruct (wf_place I p) as [t|] eqn:Wp0; [|discriminate Wf0]. apply Wp in Wp0.
      destruct (tplace e g p sg) as [[[g1 lc] wy] s3] eqn:Tp.
      destruct (Way e p sg r s1 Ty eq_refl (fun v H => H) Li R ltac:(congruence) _ _ _ _ Tp) as ((rr & -> & _ & _) & Ok & _).
      destruct (w_SSetk Bw Fx0) as (j & Hj). rewrite Pw in Hj.
      assert (E1 : e1 = e).
      { unfold mbind, tick, mret in X. cbn beta iota zeta in X.
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[?|] ?] end; [|discriminate X].
        injection X as <- _. reflexivity. }
      subst e1. eapply a_SSetk; try eassumption; reflexivity.
    - (* SRead *)
      unfold mbind at 1 in X. destruct (res e p sg) as [[r|] s1] eqn:R; [|discriminate X].
      cbn [wf_stmt] in Wf0. destruct (wf_place I p) as [t|] eqn:Wp0; [|discriminate Wf0]. apply Wp in Wp0.
      destruct (tplace e g p sg) as [[[g1 lc] wy] s3] eqn:Tp.
      destruct (Way e p sg r s1 Ty eq_refl (fun v H => H) Li R ltac:(congruence) _ _ _ _ Tp) as ((rr & -> & _ & _) & _ & _).
      unfold mbind, mret in X. injection X as <- <-.
      eapply a_SRead; eassumption.
    - (* SRef *)
      unfold mbind at 1 in X. destruct (res e p sg) as [[r|] s1] eqn:R; [|discriminate X].
      cbn [wf_stmt] in Wf0. destruct (wf_place I p) as [t|] eqn:Wp0; [|discriminate Wf0]. apply Wp in Wp0.
      apply andb_prop in Wf0 as [As _].
      destruct (tplace e g p sg) as [[[g1 lc] wy] s3] eqn:Tp.
      destruct (Way e p sg r s1 Ty eq_refl (fun v H => H) Li R ltac:(congruence) _ _ _ _ Tp) as ((rr & -> & _ & _) & Ok & Bp).
      assert (Ro : exists s0, ref_of k t = Some (TRef k s0)).
      { destruct t as [|n|k1 n]; cbn [ref_of] in As |- *; [eauto|eauto|discriminate As]. }
      destruct Ro as (s0 & Ro). rewrite Ro in As. destruct (asg_ref _ _ _ As) as (k' & Vt & Dk).
      assert (Tk : vtk e v = Some k') by (rewrite Vk, Vt; reflexivity).
      assert (Dv : (exists c, alook (vm g) v = Some c) /\ In v sc).
      { unfold mbind at 1, getobj in X. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|]; [|discriminate X].
        destruct (negb (alive ob)); [discriminate X|]. unfold mbind at 1 in X.
        match type of X with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[lm|] s4] end; [|discriminate X].
        eapply Def; [exact X|auto|congruence]. }
      destruct Dv as ((c & Hc) & Sv).
      destruct (w_adds : True) || idtac.
      pose proof (tres_quiet _ _ _ _ Tp) as Qt.
      assert (Ad : exists pre, adds g g1 pre /\ Forall silent pre) by (destruct Qt as (pre & A & S0); exists pre; split; assumption).
      destruct Ad as (pre & A & Sl).
      assert (Gm : gmono g g1) by (exact (tres_gmono _ _ _ _ Tp)).
      destruct (kd_eqb k KR) eqn:Kr.
      { assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity).
        eapply a_SRef_raw; eassumption. }
      assert (Nk : k <> KR) by (intros ->; discriminate Kr).
      destruct (w_SRef call F rest b Bw v p Nk Fx0) as ((j & Hj) & Ho). rewrite Pw in Hj, Ho. specialize (Ho Bp).
      set (g2 := if kx k then add_lease g1 (S (nl sg)) (tn (bks g1)) else g1).
      set (mk0 := fun d0 : Trace.locus => [EMake d0 lc (tribe_of k)]) in *.
      assert (E2 : evs g2 = evs g1 /\ vm g2 = vm g1 /\ nv g2 = nv g1) by (destruct k; repeat split).
      destruct E2 as (E2 & V2 & N2).
      match goal with |- J _ ?t => assert (Eq : t = def_new g2 v k (vtk e v) mk0)
        by (unfold g2, mk0; clear -Nk; destruct k; try reflexivity; contradiction Nk; reflexivity) end.
      rewrite Eq in Sg |- *. clear Eq.
      assert (Ec : vc g2 v = c) by (unfold vc; rewrite V2, (proj1 Gm), Hc; reflexivity).
      set (n0 := Rule.V (HVar (ffid F) v) 0) in *. change (node_of (ffid F) (Rule.V Rh 0) (SRef v k p)) with n0 in Sg.
      rewrite Tk in Sg |- *.
      destruct (kd_decays k k') eqn:Dc.
      + assert (Si : sig (nt g + ntok pre) = n0).
        { apply Sg. split; [lia|]. unfold def_new. rewrite Dc. cbn [gfresh].
          match goal with |- _ < nt (emit ?ga (mk0 ?d1 ++ ?post)) => set (gz := ga); set (po := post); set (dd := d1) end.
          assert (A1 : adds g (emit gz (mk0 dd ++ po)) (pre ++ mk0 dd ++ po)).
          { unfold adds, emit, gz. cbn [evs]. rewrite E2, A, !rev_app_distr, !app_assoc. reflexivity. }
          rewrite (nt_adds A1), !ntok_app. unfold mk0 at 1. cbn. lia. }
        eapply def_dec with (g1 := g1) (pre := pre) (x := EMake (vloc_ (nv g2)) lc (tribe_of k)) (m := nacc (snd (s_leaf no_dtor call (SRef v k p) rest b F w))).
        * exact Bl.
        * exact A.
        * eapply Forall_impl; [|exact Sl]. intros x; apply silent_free.
        * exact E2.
        * rewrite N2. exact (proj1 (proj2 Gm)).
        * exact Dc.
        * reflexivity.
        * apply ev_make.
          -- eapply rec_of; [exact Hj|destruct k; try reflexivity; contradiction Nk; reflexivity|].
             eapply way_loc; try eassumption; symmetry; exact Eo1.
          -- apply rec_bare.
          -- eapply make_of; [rewrite Si; exact Ho|exact Nk|]. eapply way_loc; try eassumption; symmetry; exact Eo1.
      + assert (Si : sig (nt g + way_toks g g1) = n0).
        { apply Sg. rewrite (way_toks_eq 0 A). split; [lia|]. unfold def_new. rewrite Dc.
          assert (A1 : adds g (emit g2 (mk0 (vloc_ (vc g2 v)))) (pre ++ mk0 (vloc_ (vc g2 v)))).
          { unfold adds, emit. cbn [evs]. rewrite E2, A, rev_app_distr, app_assoc. reflexivity. }
          rewrite (nt_adds A1), ntok_app. unfold mk0. cbn. lia. }
        change (Rule.V (vhid F v) 0) with n0 in Ho. rewrite <- Si in Ho.
        eapply a_SRef with (c := c); try eassumption; [exact (eq_sym Eo1)|]. intros k0 H0. injection H0 as <-. exact Dc.
    - (* SCopy *)
      unfold mbind at 1 in X. destruct (rdt e w0 (vtk e v) sg) as [[xe|] s1] eqn:R; [|discriminate X].
      cbn [wf_stmt] in Wf0.
      destruct (Rdv _ _ _ _ _ _ R Ty (fun v H => H)) as (Tu & Cu & Su).
      destruct (w_SCopy call F rest b Bw v w0 Fx0) as (Mv & Dc). rewrite Pw in Mv, Dc.
      eapply a_SCopy with (m := nacc (snd (s_leaf no_dtor call (SCopy v w0) rest b F w))); [exact Cu|].
      intros k0 Vk0. rewrite Vty in Mv, Dc. 
      eapply move_change with (d := tlookup (vars I) v); try eassumption.
      + apply Vk.
      + exact (Born_var' _ Su w).
      + intros K0 A0. change (node_of (ffid F) (Rule.V Rh 0) (SCopy v w0)) with (Rule.V (HVar (ffid F) v) 0) in Sg.
        apply Sg. split; [lia|]. unfold mv_var. rewrite Vk0.
        destruct (decay_ev (vloc_ (vc g w0)) (vloc_ (vc g v)) _ _ K0 A0) as (x9 & Ev).
        rewrite Ev. rewrite (nt_adds (adds_emit g _)). cbn. lia.
    - (* SLoad *)
      unfold mbind at 1 in X. destruct (res e p sg) as [[r|] s1] eqn:R; [|discriminate X].
      cbn [wf_stmt] in Wf0. destruct (wf_place I p) as [t|] eqn:Wp0; [|discriminate Wf0]. apply Wp in Wp0.
      apply andb_prop in Wf0 as [Wf0 _]. apply andb_prop in Wf0 as [As _].
      unfold mbind at 1, getobj in X. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|] eqn:Ob; [|discriminate X].
      destruct (negb (alive ob)) eqn:Al; [discriminate X|]. apply negb_false_iff in Al.
      destruct (plook (cells ob) (snd (fst (fst r)))) as [c0|] eqn:Pl; [|discriminate X].
      destruct c0 as [|k0 l0 lam0 f0]; [discriminate X|].
      destruct (tplace e g p sg) as [[[g1 lc] wy] s3] eqn:Tp.
      destruct (Way e p sg r s1 Ty eq_refl (fun v H => H) Li R ltac:(congruence) _ _ _ _ Tp) as (([l orig] & -> & El & Eo3) & Ok & Bp).
      cbn [fst] in El. subst l.
      destruct (tload g1 lc) as [g2 lc2] eqn:Tl.
      assert (Cv : cellv s3 (fst (fst r)) = Some (VRef k0 l0 lam0 f0)) by (unfold cellv; rewrite <- Eo3, Ob, Al; exact Pl).
      rewrite Cv in Sg |- *.
      assert (Def0 : (exists c, alook (vm g) v = Some c) /\ In v sc).
      { destruct (asg_some _ _ As) as (a0 & b0 & _ & Vv & _).
        unfold mbind at 1, tick in X. cbn beta iota zeta in X. unfold mbind at 1 in X.
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[cell'|] s4] end; [|discriminate X].
        eapply Def; [exact X|auto|congruence]. }
      destruct Def0 as ((c & Hc) & Sv).
      destruct (@cell_kind O I rt e p sg r s1 t ob k0 l0 lam0 f0 Ty Th Wp0 R Ob Pl) as (s0 & ->).
      assert (Pt : place_ty (fty F) p = Some (TRef k0 s0)) by (rewrite Fi; exact Wp0).
      assert (Ad : exists pre, adds g g1 pre) by (destruct (tres_quiet _ _ _ _ Tp) as (pre & A & _); exists pre; exact A).
      destruct Ad as (pre & A).
      set (gz := load_ev g2 lc2 v k0 (vtk e v)) in *.
      assert (Jz : J e1 gz).
      { eapply a_SLoad with (c := c) (m := nacc (snd (s_leaf no_dtor call (SLoad v p) rest b F w))); try eassumption; try reflexivity; try exact (eq_sym Eo1).
        intros pre2 A2.
        destruct (w_SLoad call F rest b Bw v p Fx0) as (Dc & Mv). rewrite Pw in Dc, Mv.
        eapply load_change with (v := v) (n := Rule.V (HVar (ffid F) v) 0) (pl := p) (s := s0); try eassumption.
        - rewrite Vty, Pt. exact As.
        - intros kk Dk. change (node_of (ffid F) (Rule.V Rh 0) (SLoad v p)) with (Rule.V (HVar (ffid F) v) 0) in Sg.
          destruct Dk as (k9 & s5 & s6 & D1 & D2 & Kx & Kd & Nr). rewrite Pt in D1. injection D1 as <- <-.
          assert (Tk : vtk e v = Some kk) by (rewrite Vk, <- Vty, D2; reflexivity).
          assert (Ev : gz = emit g2 [EMake (vloc_ (vc g2 v)) (fst lc2, snd lc2 ++ [Dr]) (tribe_of kk)]).
          { unfold gz, load_ev. rewrite Tk. destruct k0; try discriminate Kx; destruct kk; try discriminate Kd; try reflexivity; congruence. }
          assert (Az : adds g gz (pre ++ pre2 ++ [EMake (vloc_ (vc g2 v)) (fst lc2, snd lc2 ++ [Dr]) (tribe_of kk)])).
          { rewrite Ev. exact (adds_trans A (adds_trans A2 (adds_emit _ _))). }
          rewrite (way_toks_eq 0 A).
          assert (L : nt g + ntok pre + ntok pre2 < nt gz) by (rewrite (nt_adds Az), !ntok_app; cbn; lia).
          fold gz in Sg. apply Sg. split; [lia|]. match goal with |- context [if ?c then _ else _] => destruct c end; exact L.
        - intros kk Dk. destruct (Dc kk Dk) as [H1 H2]. split; [exact (H1 Bp)|exact H2].
 }
      match goal with |- context [if ?c then _ else _] => destruct c end; exact Jz.
    - (* SStore *)
      unfold mbind at 1 in X. destruct (rdt e w0 (ptk e p) sg) as [[xe|] s0] eqn:R; [|discriminate X].
      unfold mbind at 1 in X. destruct (res (snd xe) p s0) as [[r|] s1] eqn:Rr; [|discriminate X].
      cbn [wf_stmt] in Wf0. apply andb_prop in Wf0 as [As _].
      destruct (wf_place I p) as [t|] eqn:Wp0; [|destruct (tlookup (vars I) w0); discriminate As]. apply Wp in Wp0.
      destruct (@rdt_typed _ O _ _ e w0 _ _ _ _ Ty R) as (x0 & _ & _ & _ & _ & Ty1 & Hs).
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x1 & _ & _ & _ & M & _).
      destruct (Rdv _ _ _ _ _ _ R Ty (fun v H => H)) as (Tu & Cu & Su).
      destruct (tplace (snd xe) g p s0) as [[[g1 lc] wy] s3] eqn:Tp.
      assert (Ls : litid s0 = 2 + sn) by (destruct Hs as (_ & _ & _ & H & _); congruence).
      destruct (Way (snd xe) p s0 r s1 Ty1 (m_eo M) (m_force M) Ls Rr ltac:(congruence) _ _ _ _ Tp) as ((rr & -> & _ & _) & Ok & _).
      assert (E1 : e1 = snd xe).
      { unfold mbind, tick, mret in X. cbn beta iota zeta in X.
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[?|] ?] end; [|discriminate X].
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[?|] ?] end; [|discriminate X].
        injection X as <- _. reflexivity. }
      subst e1.
      destruct (w_SStore call F rest b Bw p w0 Fx0) as (Mv & (j & Hj) & Dc). rewrite Pw in Mv, Hj, Dc.
      set (wm := s9_moveread F w w0 (place_ty (fty F) p)) in *.
      destruct (resolve_indep F wm w p) as (L1 & L2). rewrite L1, L2 in Hj. rewrite (rcont_is F wm p) in Dc.
      assert (Pk : ptk e p = tkind (place_ty I p)) by (unfold ptk; rewrite (ety_place Ty); reflexivity).
      eapply a_SStore with (g1 := g1) (lc := lc) (j := j) (m := nacc (snd (s_leaf no_dtor call (SStore p w0) rest b F w))); try eassumption.
      + reflexivity.
      + intros k0 Vk0.
        rename Vk0 into Vk1.
        eapply move_change with (e := e) (d := place_ty (fty F) p); try eassumption.
        * rewrite Fi, Wp0. exact As.
        * rewrite Fi. exact Pk.
        * exact (Born_var' _ Su w).
        * intros K0 A0.
          assert (Ad : exists pre, adds g g1 pre) by (destruct (tres_quiet _ _ _ _ Tp) as (pre & A & _); exists pre; exact A).
          destruct Ad as (pre & A). rewrite (way_toks_eq 0 A).
          change (node_of (ffid F) (Rule.V Rh 0) (SStore p w0)) with (put_node (OriginGhost.rcont_of (ffid F) p)) in Sg.
          apply Sg. split; [lia|]. change (nt (add_w (emit g1 (mv_var e g1 w0 lc (ptk e p))))) with (nt (emit g1 (mv_var e g1 w0 lc (ptk e p)))).
          rewrite (nt_adds (adds_trans A (adds_emit g1 _))), ntok_app. unfold mv_var. rewrite Vk1.
          destruct (decay_ev (vloc_ (vc g1 w0)) lc _ _ K0 A0) as (x9 & Ev).
          rewrite Ev. cbn. lia.
    - (* SGst *)
      unfold mbind at 1 in X. destruct (rdt e w0 (tkind (Some global_ty)) sg) as [[xe|] s0] eqn:R; [|discriminate X].
      cbn [wf_stmt] in Wf0.
      destruct (Rdv _ _ _ _ _ _ R Ty (fun v H => H)) as (Tu & Cu & Su).
      assert (E1 : e1 = snd xe).
      { unfold mbind, mget, tick, mret in X. cbn beta iota zeta in X.
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[?|] ?] end; [|discriminate X].
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[?|] ?] end; [|discriminate X].
        injection X as <- _. reflexivity. }
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x1 & _ & _ & _ & M & _).
      destruct (w_SGst call F rest b Bw w0 Fx0) as (Mv & (j & Hj) & Dc). rewrite Pw in Mv, Hj, Dc.
      assert (Je : J (snd xe) (add_w (emit g (mv_var e g w0 (oobj (gid sg), []) (tkind (Some global_ty)))))).
      { eapply a_SGst with (j := j) (m := nacc (snd (s_leaf no_dtor call (SGst w0) rest b F w))); try eassumption.
        intros k0 Vk0. eapply move_change with (d := Some global_ty); try eassumption; try reflexivity.
        - exact (Born_var' _ Su w).
        - intros K0 A0. destruct (decay_ev (vloc_ (vc g w0)) (oobj (gid sg), []) _ _ K0 A0) as (x9 & Ev9).
          change (node_of (ffid F) (Rule.V Rh 0) (SGst w0)) with (Rule.V HStat 0) in Sg. apply Sg. split; [lia|].
          change (nt (add_w ?x)) with (nt x). rewrite (nt_adds (adds_emit g _)). unfold mv_var. rewrite Vk0, Ev9. cbn. lia. }
      (* the frame after the statement binds the same objects *)
      subst e1. exact Je.
    - (* SGld *)
      unfold mbind at 1, mget in X. unfold mbind at 1, getobj in X. destruct (alook (objt sg) (gid sg)) as [ob|] eqn:Ob; [|discriminate X].
      destruct (negb (alive ob)) eqn:Al; [discriminate X|]. apply negb_false_iff in Al.
      destruct (plook (cells ob) []) as [c0|] eqn:Pl; [|discriminate X]. destruct c0 as [|k0 l0 lam0 f0]; [discriminate X|].
      cbn [wf_stmt] in Wf0. destruct (asg_some _ _ Wf0) as (a0 & b0 & _ & Vv & _).
      destruct (Def e v _ _ _ _ X (fun v H => H) ltac:(congruence)) as ((c & Hc) & Sv).
      assert (Kz : k0 = KM).
      { destruct (th_cell Th Ob (plook_In _ _ Pl)) as (T & P1 & P2). rewrite (th_gid Th) in P1. injection P1 as <-.
        destruct P2 as (s2 & P2 & _). cbn in P2. injection P2 as <- _. reflexivity. }
      destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl.
      assert (Cv : cellv sg (gid sg, []) = Some (VRef k0 l0 lam0 f0)) by (unfold cellv; cbn [fst snd]; rewrite Ob, Al; exact Pl).
      rewrite Cv.
      eapply a_SGld with (c := c) (m := 0); try eassumption.
      intros pre2 _. rewrite Kz. split; [discriminate|discriminate].
    - (* SLit *)
      unfold mbind, mget in X. cbn [wf_stmt] in Wf0. destruct (asg_ref _ _ _ Wf0) as (k' & Vt & Dk).
      destruct (Def e v _ _ _ _ X (fun v H => H) ltac:(congruence)) as ((c & Hc) & Sv).
      assert (Tk : vtk e v = Some k') by (rewrite Vk, Vt; reflexivity). rewrite Tk, Li.
      destruct (kd_decays KS k') eqn:Dc.
      + eapply def_dec with (g1 := g) (pre := []) (x := EMake (vloc_ (nv g)) (oobj (2 + sn), []) TS) (m := 0);
          try reflexivity; try exact Bl; try exact Dc; try apply Forall_nil; try apply le_n.
        apply ev_make; [apply rec_quiet; reflexivity|apply rec_bare|]. apply make_none; [reflexivity|]. right. reflexivity.
      + eapply a_SLit with (c := c); [|exact Hc]. intros k1 H1. injection H1 as <-. exact Dc.
    - (* SUnm *)
      apply a_SUnm.
    - (* SRaw *)
      apply a_SKill.
    - (* SMng *)
      cbn [wf_stmt] in Wf0. destruct (tlookup (vars I) r) as [[| |[] s2]|] eqn:Tr; try discriminate Wf0.
      destruct (tlookup (vars I) v) as [[| |k' s']|] eqn:Tv; try discriminate Wf0.
      apply andb_prop in Wf0 as [Kk _].
      assert (k = k') by (destruct k, k'; try discriminate Kk; reflexivity). subst k'.
      destruct (alook (ev e) r) as [[|k1 l1 lm1 f1]|] eqn:Er; try discriminate X.
      assert (Dv : (exists c, alook (vm g) v = Some c) /\ In v sc).
      { unfold mbind at 1, getobj in X. destruct (alook (objt sg) (fst (vloc (VRef k1 l1 lm1 f1)))) as [ob|]; [|discriminate X].
        unfold mbind at 1 in X. match type of X with context [match ?m sg with _ => _ end] => destruct (m sg) as [[?|] s4] end; [|discriminate X].
        unfold mbind at 1, mget in X. unfold mbind at 1 in X. match type of X with context [match ?m s4 with _ => _ end] => destruct (m s4) as [[?|] s4v] end; [|discriminate X].
        unfold mbind at 1 in X. match type of X with context [match ?m s4v with _ => _ end] => destruct (m s4v) as [[?|] s5] end; [|discriminate X].
        unfold mbind at 1, freshM in X. cbn beta iota zeta in X. unfold mbind at 1 in X.
        match type of X with context [match ?m ?st with _ => _ end] => destruct (m st) as [[?|] ?] end; [|discriminate X].
        eapply Def; [exact X|auto|congruence]. }
      destruct Dv as ((c & Hc) & Sv).
      assert (Tk : vtk e v = Some k) by (rewrite Vk, Tv; reflexivity). rewrite Tk.
      assert (Nd : forall k0, Some k = Some k0 -> kd_decays k k0 = false) by (intros k0 H0; injection H0 as <-; destruct k; reflexivity).
      destruct k.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
      + apply a_SKill.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
    - (* SAcc: [SRead], or [SSetk] with the recorded mode *)
      unfold mbind at 1 in X. match type of X with context [res e ?q sg] => destruct (res e q sg) as [[r0|] s1] eqn:R; [|discriminate X] end.
      cbn [wf_stmt] in Wf0. match type of Wf0 with context [wf_place I ?q] => destruct (wf_place I q) as [t|] eqn:Wp0; [|discriminate Wf0] end. apply Wp in Wp0.
      match goal with |- context [tplace e g ?q sg] => destruct (tplace e g q sg) as [[[g1 lc] wy] s3] eqn:Tp end.
      destruct (Way e _ sg r0 s1 Ty eq_refl (fun v H => H) Li R ltac:(congruence) _ _ _ _ Tp) as ((rr & -> & _ & _) & Ok & _).
      destruct (w_SAcc Bw Fx0) as (j & Hj). rewrite Pw in Hj.
      match type of X with context [match ?x with AR => _ | _ => _ end] => destruct x end.
      + unfold mret in X. injection X as <- <-. eapply a_SRead; eassumption.
      + assert (E1 : e1 = e).
        { unfold mbind, tick, mret in X. cbn beta iota zeta in X.
          match type of X with context [match ?m0 ?st with _ => _ end] => destruct (m0 st) as [[?|] ?] end; [|discriminate X].
          injection X as <- _. reflexivity. }
        subst e1. eapply a_SSetk with (md := MW); try eassumption; reflexivity.
      + assert (E1 : e1 = e).
        { unfold mbind, tick, mret in X. cbn beta iota zeta in X.
          match type of X with context [match ?m0 ?st with _ => _ end] => destruct (m0 st) as [[?|] ?] end; [|discriminate X].
          injection X as <- _. reflexivity. }
        subst e1. eapply a_SSetk with (md := MV); try eassumption; reflexivity.
    - (* SRet: one leaf after the other, each justified by the accesses of its own stretch of the walk *)
      unfold mbind at 1 in X. destruct (rdrets e 0 vs sg) as [[[ys en]|] s0] eqn:R; [|discriminate X].
      unfold mret in X. cbn [fst snd] in X. injection X as <- <-.
      set (e1 := mkEnv7 (ev en) (eo en) (decl en) (Some (WRet ys)) (eti en) (ert en)).
      cbn [wf_stmt] in Wf0. apply andb_prop in Wf0 as [Ln Wa]. apply Nat.eqb_eq in Ln.
      set (N := nt (ret_evs e g 0 vs sg)).
      assert (Loop : forall l i e0 s2 g0 pre u ys0 en0 s3, l = skipn i vs -> rdrets e0 i l s2 = (Some (ys0,en0), s3) ->
                 u = fold_left (ret_one F b) (firstn i (enum vs)) w ->
                 vm g0 = vm g -> stk (bks g0) = stk (bks g) -> nv g0 = nv g -> rslot g0 = rslot g -> adds g g0 pre ->
                 TyE O I rt e0 -> (forall v, in_force e0 v = true -> in_force e v = true) -> nt (ret_evs e0 g0 i l s2) = N ->
                 exists evs_, ret_evs e0 g0 i l s2 = emit g0 evs_ /\ Just W lit sn q ((ffid F, e1) :: K) (vm g :: vks g) sig (nt g0) (nacc u) evs_).
      { induction l as [|v r IH]; intros i e0 s2 g0 pre u ys0 en0 s3 El Qr Eu V0 K0 N0 R0 A0 T0 M0 Nf; cbn [rdrets] in Qr.
        - exists []. cbn [ret_evs]. split; [destruct g0; reflexivity|exact Logic.I].
        - unfold mbind at 1 in Qr. destruct (rdt e0 v (tkind (ret_ty (ert e0) i)) s2) as [[xe|] sa] eqn:Rd; [|discriminate Qr].
          unfold mbind at 1 in Qr. destruct (rdrets (snd xe) (S i) r sa) as [[[ys1 en1]|] sb] eqn:R2; [|discriminate Qr].
          assert (Ni : nth_error vs i = Some v).
          { replace i with (i + 0) by lia. rewrite <- nth_error_skipn, <- El. reflexivity. }
          assert (Er_ : r = skipn (S i) vs).
          { clear - El. revert i El. induction vs as [|a t IHt]; intros [|i] El; try discriminate El; cbn [skipn] in *.
            - injection El as _ ->. reflexivity.
            - exact (IHt i El). }
          destruct (Rdv _ _ _ _ _ _ Rd T0 M0) as (Tu & Cu & Su).
          assert (T1 : TyE O I rt (snd xe)) by (destruct (@rdt_typed _ O I rt e0 v _ _ _ _ T0 Rd) as (x0 & _ & _ & _ & _ & H & _); exact H).
          destruct (@rdt_mod _ _ _ _ _ _ Rd) as (x1 & _ & _ & _ & M & _).
          assert (M1 : forall z, in_force (snd xe) z = true -> in_force e z = true) by (intros z H; exact (M0 _ (LifetimeCover.m_force M _ H))).
          set (tk := tkind (ret_ty (ert e0) i)) in *.
          set (mv := mv_var e0 g0 v (rloc (rslot g0) i) tk). set (g1 := emit g0 mv).
          assert (Eq_ : ret_evs e0 g0 i (v :: r) s2 = ret_evs (snd xe) g1 (S i) r sa) by (cbn [ret_evs]; fold tk; rewrite Rd; reflexivity).
          rewrite Eq_ in Nf |- *.
          set (u1 := ret_one F b u (i,v)).
          assert (Eu1 : u1 = fold_left (ret_one F b) (firstn (S i) (enum vs)) w).
          { assert (Ne : nth_error (enum vs) i = Some (i,v)).
            { unfold enum. assert (G : forall (l:list nat) k0 j x, nth_error l j = Some x -> nth_error (combine (seq k0 (length l)) l) j = Some (k0+j, x)).
              { induction l as [|a t IHt]; intros k0 [|j] x H; try discriminate H; cbn [nth_error length seq combine] in *.
                - injection H as <-. rewrite Nat.add_0_r. reflexivity.
                - rewrite Nat.add_succ_r. exact (IHt (S k0) j x H). }
              exact (G vs 0 i v Ni). }
            assert (G : forall (A:Type) (l:list A) j x, nth_error l j = Some x -> firstn (S j) l = firstn j l ++ [x]).
            { intros A. induction l as [|a t IHt]; intros [|j] x H; try discriminate H; cbn [nth_error firstn app] in *; [injection H as <-; reflexivity|].
              f_equal. exact (IHt j x H). }
            rewrite (G _ _ _ _ Ne), fold_left_app. cbn [fold_left]. rewrite <- Eu. reflexivity. }
          destruct (IH (S i) (snd xe) sa g1 (pre ++ mv) u1 ys1 en1 sb Er_ R2 Eu1) as (rest_ & Er2 & J2).
          { exact V0. } { unfold g1. rewrite LifetimeCoverRun.stk_emit. exact K0. } { exact N0. } { exact R0. } { exact (adds_trans A0 (adds_emit g0 mv)). }
          { exact T1. } { exact M1. } { exact Nf. }
          assert (Lt : nt g1 <= N).
          { rewrite <- Nf, Er2. rewrite (nt_adds (adds_emit g1 rest_)). lia. }
          assert (Fre : fret F = rt) by exact Ft.
          destruct (@w_SRet_at call F w W q rest b Bw Pw vs Rh Fr Fx0 i v Ni u Eu) as (Le & Mv & Dc) || destruct (@w_SRet_at _ call F w W rest b Bw vs Rh Fr Fx0 i v Ni u Eu) as (Le & Mv & Dc).
          fold u1 in Le, Mv, Dc. rewrite Pw, Fre in Mv, Dc.
          set (Wt := trim (nacc u) (nacc u1) q W).
          assert (Ert : ret_ty (ert e0) i = ret_ty rt i) by (rewrite (te_ert T0); reflexivity).
          destruct (@forallb_nth (fun p => asg (tlookup (vars I) (fst p)) (Some (snd p))) vs (ret_tys rt) i v (Nat.eq_le_incl _ _ Ln) Wa Ni) as (t0 & Rt0 & As).
          cbn [fst snd] in As. assert (Rt1 : ret_ty rt i = Some t0) by exact Rt0.
          assert (Sr : forall k0, vkd e0 v = Some k0 -> SrcRec F Wt q sig (nacc u1) (nt g0) v k0 tk).
          { intros k0 Vk0. destruct (vkd_ty _ T0 Vk0) as (s4 & Tt). destruct (asg_some _ _ As) as (a0 & b0 & Ea0 & Eb0 & Ab). injection Eb0 as <-.
            rewrite Rt1 in Mv, Dc. eapply (@move_change _ O I rt e0 F w Wt q (nacc u1) sig v (nt g0) (Rule.V Rh 0) (Some t0)); try eassumption.
            - unfold tk. rewrite Ert, Rt1. reflexivity.
            - exact (Born_var' _ Su w).
            - intros K1 A1. change (node_of (ffid F) (Rule.V Rh 0) (SRet vs)) with (Rule.V Rh 0) in Sg. apply Sg.
              assert (Lo : nt g <= nt g0) by (rewrite (nt_adds A0); lia).
              assert (Hi : nt g0 < nt g1).
              { unfold g1. rewrite (nt_adds (adds_emit g0 mv)). unfold mv, mv_var. rewrite Vk0.
                destruct (decay_ev (vloc_ (vc g0 v)) (rloc (rslot g0) i) _ _ K1 A1) as (x9 & Ev).
                rewrite Ev. cbn. lia. }
              split; [exact Lo|]. change (nt (ret_evs e g 0 vs sg)) with N. lia. }
          assert (Jt : Jd Wt lit sn q ((ffid F, e1) :: K) (vm g0 :: vks g) sig g0 (emit g0 (mv_var e0 g0 v (vloc_ (rslot g0 + i)) tk)) (nt g0)).
          { assert (Bl0 : below (nv g0) (vm g0 :: vks g)) by (rewrite V0, N0; exact Bl).
            eapply a_SCopy; [rewrite V0; exact Cu|exact Sr]. }
          destruct Jt as (l1 & Al1 & Jt).
          assert (Eml : l1 = mv).
          { unfold adds, emit in Al1. cbn [evs] in Al1. apply app_inv_tail in Al1. apply (f_equal (@rev event)) in Al1. rewrite !rev_involutive in Al1. symmetry. exact Al1. }
          subst l1. rewrite V0 in Jt.
          exists (mv ++ rest_). split.
          { rewrite Er2. unfold g1. apply TypedStmts.emit_app_. }
          assert (Nt1 : nt g1 = nt g0 + ntok mv) by exact (nt_adds (adds_emit g0 mv)).
          rewrite Nt1 in J2. pose proof (@just_trim (nacc u) (nacc u1) W lit sn q _ _ _ mv (nt g0) 0 rest_ Le (Nat.le_0_l _) Jt J2) as G.
          replace (Nat.max 0 (nacc u)) with (nacc u) in G by lia. exact G. }
      destruct (Loop vs 0 e sg g [] w ys en s0) as (evs_ & Ev_ & J_); try reflexivity; try assumption.
      { intros v H. exact H. }
      exists evs_. split; [rewrite Ev_; apply adds_emit|]. exact (@just_down W lit sn q _ _ _ _ (nt g) 0 (nacc w) (Nat.le_0_l _) J_).
    - (* SRSet *) apply j_none; reflexivity.
    - (* SRPut *)
      cbn [wf_stmt] in Wf0. match type of Wf0 with match tlookup _ ?r9 with _ => _ end = _ => destruct (tlookup (vars I) r9) as [[| |[] s2]|] eqn:Tr9; try discriminate Wf0 end.
      match type of Wf0 with match walk_path ?a ?b with _ => _ end = _ => destruct (walk_path a b) as [[| |k9 s9]|] eqn:Wq9; try discriminate Wf0 end.
      apply andb_prop in Wf0 as [Mg As]. apply put_ty in As. destruct (asg_some _ _ As) as (a9 & b9 & Va & Wb & Ab). injection Wb as <-.
      unfold mbind at 1 in X. match type of X with context [raw_loc_ ?a9 ?b9 ?c9 ?d9 sg] => destruct (raw_loc_ a9 b9 c9 d9 sg) as [[lc|] s0] eqn:Lc0; [|discriminate X] end.
      unfold mbind at 1 in X. match type of X with context [rdt ?a9 ?b9 ?c9 s0] => destruct (rdt a9 b9 c9 s0) as [[xe|] s1] eqn:R; [|discriminate X] end.
      destruct (@rdt_typed _ _ _ _ _ _ _ _ _ _ Ty R) as (x & Hw & Nd & Kx & Fx & _). rewrite Va in Kx.
      assert (Rk : forall r9 q9 k0 s3, tlookup (vars I) r9 = Some (TRef KR s3) -> walk_path (TSt s3) q9 = Some k0 -> raw_ty e r9 q9 = Some k0)
        by (intros r9 q9 k0 s3 T9 W9; unfold raw_ty; rewrite (te_vars Ty), T9; exact W9).
      destruct (fst xe) as [|k0 l lam fm] eqn:Fe; [apply j_none; reflexivity|].
      assert (Nk : k0 <> KR).
      { assert (Tk : forall r9 q9, tlookup (vars I) r9 = Some (TRef KR s2) -> walk_path (TSt s2) q9 = Some (TRef k9 s9) -> raw_tk e r9 q9 = Some k9)
          by (intros r9 q9 T9 W9; unfold raw_tk; rewrite (Rk _ _ _ _ T9 W9); reflexivity).
        rewrite (Tk _ _ Tr9 Wq9) in Fx. pose proof (conv_kinded Kx Ab) as Kc. cbn [tkind] in Kc. rewrite <- Fx in Kc.
        destruct Kc as (s4 & Q4 & _). injection Q4 as <- <-. intro E9. rewrite E9 in Mg. unfold managed in Mg. discriminate Mg. }
      match goal with |- context [if ?c then _ else _] => destruct c end; destruct k0; try contradiction;
        first [eapply jd_free; [eapply adds_trans; [eapply adds_trans; apply adds_emit|apply adds_emit]|];
                 constructor; [apply silent_free, reads_silent|constructor; [apply free_put|constructor; [apply free_write|constructor]]]
              |eapply jd_free; [eapply adds_trans; apply adds_emit|]; constructor; [apply silent_free, reads_silent|constructor; [apply free_put|constructor]]].
    - (* SRTake *)
      cbn [wf_stmt] in Wf0. match type of Wf0 with match tlookup _ ?r9 with _ => _ end = _ => destruct (tlookup (vars I) r9) as [[| |[] s2]|] eqn:Tr9; try discriminate Wf0 end.
      match type of Wf0 with match tlookup _ ?r9 with _ => _ end = _ => destruct (tlookup (vars I) r9) as [[| |kv9 sv9]|] eqn:Tv; try discriminate Wf0 end.
      match type of Wf0 with match walk_path ?a ?b with _ => _ end = _ => destruct (walk_path a b) as [[| |k9 s9]|] eqn:Wq9; try discriminate Wf0 end.
      apply andb_prop in Wf0 as [Wf0 _]. apply andb_prop in Wf0 as [Wf0 Kk]. apply andb_prop in Wf0 as [_ Mk].
      unfold mbind at 1 in X. match type of X with context [raw_loc_ ?a9 ?b9 ?c9 ?d9 sg] => destruct (raw_loc_ a9 b9 c9 d9 sg) as [[lc|] s0] eqn:Lc0; [|discriminate X] end.
      destruct (cellv sg lc) as [[|k1 l1 lm1 f1]|]; try (apply j_none; reflexivity).
      match goal with |- context [def_new _ ?z] => assert (Dv : (exists c, alook (vm g) z = Some c) /\ In z sc) end.
      { unfold mbind at 1, getobj in X. destruct (alook (objt s0) (fst lc)) as [ob|]; [|discriminate X].
        destruct (negb (alive ob)); [unfold mbind, set_prem, mmod, mabort in X; discriminate X|].
        destruct (plook (cells ob) (snd lc)) as [[|k2 cl lam2 cf]|]; try (unfold mabort in X; discriminate X).
        destruct (match k2 with KR => true | _ => false end); [unfold mabort in X; discriminate X|].
        unfold mbind at 1 in X. destruct (alook (objt s0) (fst cl)) as [ob2|]; [|discriminate X].
        unfold mbind at 1 in X. match type of X with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[?|] s4] end; [|discriminate X].
        unfold mbind at 1, mget in X. unfold mbind at 1 in X. match type of X with context [match ?m s4 with _ => _ end] => destruct (m s4) as [[?|] s4v] end; [|discriminate X].
        unfold mbind at 1 in X. match type of X with context [match ?m s4v with _ => _ end] => destruct (m s4v) as [[?|] s5] end; [|discriminate X].
        unfold mbind at 1, freshM in X. cbn beta iota zeta in X.
        eapply Def; [exact X|auto|congruence]. }
      destruct Dv as ((c & Hc) & Sv).
      match type of Mk with managed (TRef ?kk _) = true =>
        assert (kv9 = kk) by (destruct kk, kv9; try discriminate Kk; reflexivity); subst kv9;
        match goal with |- context [def_new _ ?z _ (vtk e ?z) _] => assert (Tk : vtk e z = Some kk) by (rewrite Vk, Tv; reflexivity); rewrite Tk end;
        assert (Nd9 : forall k0, Some kk = Some k0 -> kd_decays kk k0 = false) by (intros k0 H0; injection H0 as <-; destruct kk; reflexivity);
        destruct kk
      end.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
      + unfold managed in Mk. discriminate Mk.
      + eapply a_SMng with (c := c); try eassumption; reflexivity.
    - (* SKill *)
      destruct (alook (ev e) v) as [[|]|].
      2:{ apply a_SKill. }
      all: exists []; split; [apply adds_refl|exact Logic.I].
    - (* SExit *) exists []. split; [apply adds_refl|exact Logic.I].
  Qed.
End Leaf.
End WithTable.

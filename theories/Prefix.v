(** Prefix.v -- soundness, of every initial part of a run.  Honesty is asked of the events before some event [n], judged by themselves (the
    uses that make a reference wanted are those before [n]), and safety is concluded of those events, whatever follows them.  [n] is any
    number: it may fall inside an invocation, a lap, a destructor or a statement of several events.  [run_safety] is the instance at the whole
    run.  Assembled from: the use hypothesis ([UseHypothesis], [EndedUse.use_all]), D7 ([LoopLemma.run_D7_lap], with the node agreement), the end of objects
    ([ObjectEndRunSide.end_moment_from_use], [NoDangling.run_S1_from]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require GhostTraceRel T5Run EndedUse.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract UnfoldedFacts DepthInduction Trace TraceProof TraceSem RunToTrace Honest.
From Staccato Require Import NoDangling ObjectEndLog ObjectEndRunSide LoopLemma UseCells UseHypothesis.
From Staccato Require VouchedEvents TypedTrace NodeAgreement Custody LockstepLog ObjectEnd NoDisturbRun.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** no access through a managed reference after the end of the object that it designates *)
Definition NoDangle (tr:trace) : Prop :=
  forall i j t o, i < j -> nth_error tr i = Some (EEnd o) -> In t (derefs tr j) -> Trace.tok tr t = true -> fst (des tr t) = o -> False.
(** [Honest.honest] and the conclusion of [Statements.soundness], of a trace taken by itself *)
Definition honest_tr (tr:trace) : Prop := Hname tr (vuses tr) /\ Hlive tr (vuses tr) /\ Hroot tr (vuses tr).
Definition safe_tr (tr:trace) : Prop := S2 tr (vuses tr) /\ NoDangle tr.

(* ====================== a trace and its first [n] events ====================== *)
Section Cut.
  Variables (tr:trace) (n:nat).
  Notation c := (firstn n tr).

  Lemma ne_cut : forall j, j < n -> nth_error c j = nth_error tr j.
  Proof. intros j L. rewrite nth_error_firstn. destruct (Nat.ltb_spec j n); [reflexivity|lia]. Qed.
  Lemma ne_some : forall j e, nth_error c j = Some e -> j < n /\ nth_error tr j = Some e.
  Proof. intros j e H. rewrite nth_error_firstn in H. destruct (Nat.ltb_spec j n); [auto|discriminate H]. Qed.
  Lemma st_cut : forall i, i <= n -> st c i = st tr i.
  Proof. intros i L. unfold st. rewrite firstn_firstn, Nat.min_l by exact L. reflexivity. Qed.
  Lemma first_cut : forall i, i <= n -> firstn i c = firstn i tr.
  Proof. intros i L. rewrite firstn_firstn, Nat.min_l by exact L. reflexivity. Qed.

  Lemma loci_in : forall j l, In l (loci c j) -> j < n /\ loci c j = loci tr j.
  Proof. intros j l H. unfold loci in *. destruct (nth_error c j) as [e|] eqn:N; [|destruct H]. destruct (ne_some _ _ N) as [L N'].
    rewrite N'. auto. Qed.
  Lemma accs_in : forall j a, In a (accs c j) -> j < n /\ accs c j = accs tr j.
  Proof. intros j a H. unfold accs in *. destruct (nth_error c j) as [e|] eqn:N; [|destruct H]. destruct (ne_some _ _ N) as [L N'].
    rewrite N'. auto. Qed.
  Lemma derefs_cut : forall j u, In u (derefs c j) -> j < n /\ derefs c j = derefs tr j.
  Proof. intros j u H. assert (L : exists l, In l (loci c j)).
    { unfold derefs in H. apply in_flat_map in H as (l & I & _). eauto. }
    destruct L as (l & I). destruct (loci_in _ _ I) as [L E]. split; [exact L|]. unfold derefs. rewrite E, st_cut by lia. reflexivity. Qed.
  Lemma derefs_cut_eq : forall j, j < n -> derefs c j = derefs tr j.
  Proof. intros j L. unfold derefs, loci. rewrite ne_cut, st_cut by lia. reflexivity. Qed.

  Lemma tok_lt : forall t, Trace.tok c t = true -> t < n.
  Proof. intros t H. unfold Trace.tok in H. destruct (nth_error c t) as [e|] eqn:N; [|discriminate H]. exact (proj1 (ne_some _ _ N)). Qed.
  Lemma lc_lt : forall t l, lc c t = Some l -> t < n.
  Proof. intros t l H. unfold lc in H. destruct (nth_error c t) as [e|] eqn:N; [|discriminate H]. exact (proj1 (ne_some _ _ N)). Qed.
  Lemma tok_cut : forall t, t < n -> Trace.tok c t = Trace.tok tr t.
  Proof. intros t L. unfold Trace.tok. rewrite ne_cut by lia. reflexivity. Qed.
  Lemma wild_cut : forall t, t < n -> wild c t = wild tr t.
  Proof. intros t L. unfold wild. rewrite ne_cut by lia. reflexivity. Qed.
  Lemma excl_cut : forall t, t < n -> excl c t = excl tr t.
  Proof. intros t L. unfold excl. rewrite ne_cut by lia. reflexivity. Qed.
  Lemma stor_cut : forall t, t < n -> stor c t = stor tr t.
  Proof. intros t L. unfold stor. rewrite ne_cut by lia. reflexivity. Qed.
  Lemma wide_cut : forall t, t < n -> wide c t = wide tr t.
  Proof. intros t L. unfold wide. rewrite excl_cut, stor_cut by exact L. reflexivity. Qed.
  Lemma lc_cut : forall t, t < n -> lc c t = lc tr t.
  Proof. intros t L. unfold lc. rewrite ne_cut by lia. reflexivity. Qed.
  Lemma des_cut : forall t, t < n -> des c t = des tr t.
  Proof. intros t L. unfold des. rewrite st_cut by lia. reflexivity. Qed.
  Lemma via_cut : forall t, t < n -> via c t = via tr t.
  Proof. intros t L. unfold via. rewrite lc_cut by lia. rewrite st_cut by lia. reflexivity. Qed.
  Lemma base_cut : forall t, t < n -> base c t = base tr t.
  Proof. intros t L. unfold base. rewrite via_cut by lia. reflexivity. Qed.

  Lemma way_old : forall k sp p q ds u, eval (st tr k) sp p [] = Some (q, ds) -> In u ds -> u < k.
  Proof. intros k sp p q ds u E I. destruct (Custody.eval_held _ _ _ _ _ _ E u I) as [[]|[cc M]].
    destruct (NoDangling.mem_old _ _ _ _ M) as [A _]. exact A. Qed.
  Lemma derefs_l_old : forall k l u, In u (derefs_l (st tr k) l) -> u < k.
  Proof. intros k l u H. unfold derefs_l in H. destruct (evl (st tr k) l) as [[p ds]|] eqn:E; [|destruct H]. unfold evl in E.
    exact (way_old _ _ _ _ _ _ E H). Qed.
  Lemma via_old : forall t u, In u (via tr t) -> u < t.
  Proof. intros t u H. unfold via in H. destruct (lc tr t); [exact (derefs_l_old _ _ _ H)|destruct H]. Qed.

  Lemma before_cut : forall k l i, i <= n -> before c k l i = before tr k l i.
  Proof. induction k as [|k IH]; intros l i L; [reflexivity|]. cbn [before]. rewrite st_cut by exact L. destruct (on_own l); [|reflexivity].
    destruct (look (sm (st tr i)) (fst l, [0])) as [v|] eqn:Lk; [|reflexivity].
    assert (Lv : v < i). { destruct (@Custody.look_In _ _ _ Lk) as (p & M & _). exact (proj1 (NoDangling.mem_old _ _ _ _ M)). }
    rewrite excl_cut by lia. destruct (excl tr v); [|reflexivity]. rewrite ne_cut by lia. destruct (nth_error tr (v - 2)) as [[]|]; try reflexivity.
    rewrite st_cut, IH by lia. reflexivity. Qed.
  Lemma made_cut : forall t, t < n -> made c t = made tr t.
  Proof. intros t L. unfold made. rewrite via_cut, lc_cut by exact L. destruct (lc tr t); [rewrite before_cut by lia|]; reflexivity. Qed.
  Lemma made_old : forall t u, In u (made tr t) -> u < t.
  Proof. intros t u H. exact (proj1 (GhostTraceRel.made_older _ _ _ H)). Qed.

  Lemma anc_of_cut : forall a t, anc c a t -> anc tr a t.
  Proof. intros a t H. induction H as [t|a t u I H IH]; [constructor|].
    assert (L : t < n). { unfold made, via in I. destruct (lc c t) eqn:E; [exact (lc_lt _ _ E)|destruct I]. }
    rewrite made_cut in I by exact L. eapply anc_via; eauto. Qed.
  Lemma anc_to_cut : forall a t, anc tr a t -> t < n -> anc c a t.
  Proof. intros a t H. induction H as [t|a t u I H IH]; intro L; [constructor|].
    apply anc_via with u; [rewrite made_cut by exact L; exact I|]. apply IH. pose proof (made_old _ _ I). lia. Qed.

  Lemma vuses_cut : forall j, j < n -> vuses c j = vuses tr j.
  Proof. intros j L. unfold vuses, books_at. rewrite ne_cut, st_cut, first_cut by lia. reflexivity. Qed.

  (** what is wanted in the first [n] events is wanted by a use among them *)
  Lemma live_cut : forall t i, live c (vuses c) t i ->
    exists j u, i <= j /\ j < n /\ j < length tr /\ (In u (derefs tr j) \/ In u (vuses tr j)) /\ anc tr t u.
  Proof. intros t i (j & u & A & B & C & D). rewrite length_firstn in B. exists j, u.
    assert (Lj : j < n) by lia. rewrite derefs_cut_eq, vuses_cut in C by exact Lj.
    repeat split; try assumption; try lia. apply anc_of_cut, D. Qed.

  (* the facts that every trace of a run has *)
  Lemma Valid_cut : Valid tr -> Valid c.
  Proof. intros V i l I. destruct (loci_in _ _ I) as [L E]. rewrite E in I. rewrite st_cut by lia. exact (V i l I). Qed.
  Lemma T1_cut : T1 tr -> T1 c.
  Proof. intros H i src dst N y Lk. destruct (ne_some _ _ N) as [L N']. rewrite st_cut in Lk by lia.
    assert (Ly : y < i). { destruct (Custody.look_In _ _ _ Lk) as (p9 & M9 & _). destruct (NoDangling.mem_old _ _ _ _ M9) as [A _]. exact A. }
    rewrite excl_cut by lia. exact (H i src dst N' y Lk). Qed.
  Lemma t2_ext : forall (x y:nat->bool) ds, (forall u, In u ds -> x u = y u) -> t2_ok x ds = t2_ok y ds.
  Proof. intros x y. induction ds as [|a r IH]; intro E; [reflexivity|]. cbn [t2_ok]. rewrite (E a (or_introl eq_refl)).
    rewrite IH by (intros u I; apply E; right; exact I).
    assert (F : forallb x r = forallb y r).
    { assert (G : forall s, (forall u, In u s -> x u = y u) -> forallb x s = forallb y s).
      { induction s as [|b s IHs]; intro Es; [reflexivity|]. cbn [forallb]. rewrite (Es b (or_introl eq_refl)), IHs; [reflexivity|].
        intros u I. apply Es. right. exact I. }
      apply G. intros u I. apply E. right. exact I. }
    rewrite F. reflexivity. Qed.
  Lemma T2_cut : T2 tr -> T2 c.
  Proof. intros H i l I. destruct (loci_in _ _ I) as [L E]. rewrite E in I. rewrite st_cut by lia.
    rewrite (@t2_ext (excl c) (excl tr)); [exact (H i l I)|]. intros u Iu. apply excl_cut. pose proof (derefs_l_old _ _ _ Iu). lia. Qed.
  Lemma T3_cut : T3 tr -> T3 c.
  Proof. intros H t b Lc Xc B. destruct (lc c t) as [l0|] eqn:E; [|congruence]. pose proof (lc_lt _ _ E) as L.
    rewrite lc_cut in E by exact L. rewrite base_cut in B by exact L. rewrite excl_cut in Xc by exact L.
    assert (Lb : b < t). { apply via_old. unfold base in B. destruct (via tr t) as [|z r]; [discriminate B|]. injection B as ->. left. reflexivity. }
    rewrite excl_cut by lia. apply (H t b); [congruence|exact Xc|exact B]. Qed.
  Lemma W_cut : Trace.W tr -> Trace.W c.
  Proof. intros H i l k q ds Ac Wk E. destruct (accs_in _ _ Ac) as [L Eq]. rewrite Eq in Ac. rewrite st_cut in E by lia.
    apply (TypedTrace.sway_ext (excl tr) (excl c) (stor tr) (stor c)); [|exact (H i l k q ds Ac Wk E)].
    intros u Iu. assert (Lu : u < i) by (unfold evl in E; exact (way_old _ _ _ _ _ _ E Iu)). split; [apply excl_cut|apply stor_cut]; lia. Qed.
  Lemma T5_cut : T5 tr -> T5 c.
  Proof. intros H i l I. unfold loci in I. destruct (nth_error c i) as [e|] eqn:N; [|destruct I].
    destruct (ne_some _ _ N) as [_ N']. apply (H i). unfold loci. rewrite N'. exact I. Qed.
  Lemma T4_cut : T4 tr -> T4 c.
  Proof. intros H i src dst N. destruct (ne_some _ _ N) as [_ N']. exact (H i src dst N'). Qed.
  Lemma mem_excl : forall i, i <= n -> forall q t, look (sm (st tr i)) q = Some t -> excl c t = excl tr t.
  Proof. intros i L q t Lk. apply excl_cut. destruct (Custody.look_In _ _ _ Lk) as (p9 & M9 & _).
    destruct (NoDangling.mem_old _ _ _ _ M9) as [A _]. lia. Qed.
  Lemma Vouched_cut : VouchedEvents.Vouched tr -> VouchedEvents.Vouched c.
  Proof. intros H i e N. destruct (ne_some _ _ N) as [L N']. rewrite st_cut, first_cut by lia.
    exact (H i e N'). Qed.
End Cut.

(* ====================== the theorem ====================== *)
(** [ObjectEndLog.H_use_s] asks less than [UseCells.H_use]: its uses are among those of [UseCells.used] (no use by value) *)
Lemma use_s_of_use : forall P entry fuel chs bnd, UseCells.H_use P entry fuel chs bnd -> H_use_s P entry fuel chs bnd.
Proof. intros P entry fuel chs bnd H. unfold H_use_s. cbv zeta. intros x Ix St fr R e s gh vm0 rs0 Fs K Ea a La (q & u & k & An & Le & Kb & Hd & Rd).
  apply (H x Ix St fr R e s gh vm0 rs0 Fs K Ea a La). exists q, u, k. repeat (split; [assumption|]).
  destruct Rd as [K9 D]. split; [exact K9|]. destruct D as [D|D]; [left; exact D|right; right; exact D]. Qed.
Lemma wf_entry : forall P entry, wf P entry = true -> exists m, find_fn (res_prog P) entry = Some m.
Proof. intros P entry W. unfold wf in W. rewrite !andb_true_iff in W. destruct W as [[[[[_ _] E] _] _] _].
  unfold res_prog. destruct (find_fn P entry) as [g|] eqn:F; [|discriminate E]. clear E. unfold find_fn in *. clear - F.
  induction P as [|h r IH]; [discriminate F|]. cbn [map find] in *. change (fname (resolve_fn h)) with (fname h).
  destruct (Nat.eqb (fname h) entry); [eexists; reflexivity|apply IH; exact F]. Qed.

(** what the rule accepts is safe in every initial part of a run that is honest taken alone *)
Theorem prefix_soundness : forall P entry fuel chs n,
  wf P entry = true -> check_module P no_dtor entry = None ->
  honest_tr (firstn n (tr_of P entry fuel chs)) -> safe_tr (firstn n (tr_of P entry fuel chs)).
Proof.
  intros P entry fuel chs n Wfp Acc (HN & HL & HR).
  set (full := tr_of P entry fuel chs) in *. set (c := firstn n full) in *.
  destruct (run_walk P entry fuel chs Wfp) as (Va & H1 & Ty & V & _). fold full in Va, H1, Ty, V.
  pose proof (TypedTrace.typed_T2 _ Ty) as H2. pose proof (TypedTrace.typed_T3 _ Ty) as H3.
  pose proof (T5Run.tr_T5 P entry fuel chs Wfp) as H5.
  pose proof (tr_T4 P entry fuel chs Wfp) as H4. pose proof (tr_W P entry fuel chs Wfp) as HW. fold full in H4, HW.
  assert (Vac : Valid c) by exact (Valid_cut _ _ Va). assert (H1c : T1 c) by exact (T1_cut _ _ H1).
  assert (H2c : T2 c) by exact (T2_cut _ _ H2). assert (H3c : T3 c) by exact (T3_cut _ _ H3).
  assert (Ok : ok_u P entry fuel) by exact (@module_ok_u _ P entry Wfp Acc fuel).
  destruct (wf_entry P entry Wfp) as (m & Em).
  (* the use hypothesis for the uses before [n] *)
  assert (Hu : UseCells.H_use P entry fuel chs n).
  { exact (@EndedUse.use_all _ P entry fuel chs n Wfp Ok). }
  split.
  - (* no [$] is broken *)
    pose proof (@run_D7_lap _ P entry m fuel chs n Wfp Em Ok Hu) as D. cbv zeta in D.
    assert (Tf : LockstepLog.full_tr (res_prog P) entry fuel chs = full) by (symmetry; exact (ObjectEnd.tr_full P entry fuel chs)).
    unfold NoDisturbRun.liveB in D. rewrite Tf in D.
    assert (Dc : D7 c (vuses c)).
    { intros t i lt l k Lc Ti Lv Ac. unfold c in Lc, Lv, Ac |- *. destruct (accs_in _ _ _ _ Ac) as [Li E]. rewrite E in Ac.
      assert (Lt : t < n) by lia. rewrite lc_cut in Lc by exact Lt. rewrite excl_cut, wide_cut by exact Lt.
      apply (D t i lt l k Lc Ti); [|exact Ac]. destruct (live_cut _ _ _ _ Lv) as (j & u & A & B & C & Dd & Ee). exists j, u. exact (conj A (conj B (conj C (conj Dd Ee)))). }
    pose proof (VouchedEvents.vouched_Hvouch _ H1c (Vouched_cut _ _ V)) as HH.
    exact (proj2 (staccato_runs _ _ Vac H1c H2c H3c (T4_cut _ _ H4) (T5_cut _ _ H5) (W_cut _ _ HW) HN HH HR Dc)).
  - (* nothing dangles *)
    intros i j t o Lij Ne Dr Tk Ob.
    unfold c in Ne, Dr, Tk, Ob. destruct (derefs_cut _ _ _ _ Dr) as [Lj Ed]. destruct (ne_some _ _ _ _ Ne) as [Li Ne'].
    assert (Lt : t < n) by exact (tok_lt _ _ _ Tk).
    rewrite Ed in Dr. rewrite tok_cut in Tk by exact Lt. rewrite des_cut in Ob by exact Lt.
    assert (Ljl : j < length full).
    { unfold derefs, loci in Dr. destruct (nth_error full j) eqn:N; [apply nth_error_Some; congruence|destruct Dr]. }
    assert (Hend : end_moment P entry fuel chs n (facts_u (res_prog P) no_dtor fuel m)).
    { exact (@end_moment_from_use _ P entry m fuel chs n NodeAgreement.a_bridge Wfp Em (use_s_of_use _ _ _ _ _ Hu)). }
    assert (Hl : forall r i0, wild full r = true -> nth_error full i0 = Some (EEnd (fst (des full r))) ->
              (exists j0 u, i0 <= j0 /\ j0 < n /\ j0 < length full /\ In u (derefs full j0) /\ anc full r u) -> False).
    { intros r i0 Wr N (j0 & u & A & B & C & D & E).
      assert (Lu : u < j0).
      { unfold derefs in D. apply in_flat_map in D as (l0 & _ & D). exact (derefs_l_old _ _ _ _ D). }
      assert (Lr : r < n). { clear - E Lu B. assert (r <= u). { induction E as [t|a t w I E IH]; [lia|]. pose proof (made_old _ _ _ I). specialize (IH). lia. } lia. }
      apply (HL r i0).
      - unfold c. rewrite wild_cut by exact Lr. exact Wr.
      - unfold c. rewrite ne_cut, des_cut by lia. exact N.
      - exists j0, u. split; [exact A|]. split; [unfold c; rewrite length_firstn; lia|]. split.
        + left. unfold c. rewrite derefs_cut_eq by exact B. exact D.
        + apply anc_to_cut; [exact E|lia]. }
    exact (@run_S1_from _ P entry fuel chs n _ (Ok m Em) Hl Va Hend i j t o Lij Lj Ljl Ne' Dr Tk Ob).
Qed.

(** the whole run, which is its own initial part *)
Corollary run_safety : forall P entry fuel chs,
  wf P entry = true -> check_module P no_dtor entry = None -> honest P entry fuel chs ->
  S2 (tr_of P entry fuel chs) (xs_of P entry fuel chs) /\ ~ Dangling P entry fuel chs.
Proof. intros P entry fuel chs W A Ho.
  pose proof (prefix_soundness P entry fuel chs (length (tr_of P entry fuel chs)) W A) as S.
  rewrite firstn_all in S. destruct (S Ho) as [S2_ Nd]. split; [exact S2_|]. intro Dg.
  destruct (RunToTrace.dang_in_trace P entry fuel chs W Dg) as (_ & i & j & t & o & L & _ & Ne & Dr & Tk & Ob).
  exact (Nd i j t o L Ne Dr Tk Ob). Qed.

End WithTable.

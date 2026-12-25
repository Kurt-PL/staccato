(** WayStart.v -- the way of a statement begins in the statement: what is made at a log entry or later is made from references that are read there
    or later ([ways_from_log]).  A way that goes on from an object of its own does so by a reference made at the third event of a load
    ([RecordEventsOk.fmt]), and no such object is filled at an entry ([LifetimeCoverRun.cover_own]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require TraceProof VouchedEvents RunToTrace NoDangling GhostTraceRel.
From Staccato Require Import Syntax Sem Rule Wf Resolve ObjectEnd Trace TraceSem Custody CustodyAtUse RecordDefs LoggedRun RecordStatement ScopeInv RecordEventsOk LifetimeCoverRun LockstepLog Honest UseCells.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Section Way.
  Variables (full:trace) (n:nat).
  Hypothesis V : VouchedEvents.Vouched full.
  Hypothesis Ok : okl 0 full s0.
  Hypothesis No : nown (st full n).
  Hypothesis Fm : fmt (skipn n full).

  (** what lies in the object of a way was adopted there after [n] *)
  Lemma own_after : forall m, n <= m -> forall q v, In (q,v) (sm (st full m)) -> Nat.odd (fst q) = true -> snd q = [0] ->
    n <= v /\ exists x p via, nth_error full v = Some (EAdopt q x p via).
  Proof.
    intros m Le. induction Le as [|m Le IH]; intros q v H Od Sq.
    { exfalso. destruct q as [o p]. cbn [fst snd] in *. subst p. exact (No _ _ Od H). }
    destruct (nth_error full m) as [e|] eqn:N.
    2:{ rewrite (st_past _ _ N) in H. exact (IH _ _ H Od Sq). }
    rewrite (st_S _ _ _ N) in H. destruct (V _ N) as (_ & _ & _ & Wp).
    assert (Put : forall mm d o, (Nat.odd (fst d) = true -> snd d = []) -> In (q,v) (put mm d o) -> In (q,v) mm).
    { intros mm d o C J. apply put_In in J as [J|[E _]]; [exact J|]. exfalso. subst q. rewrite (C Od) in Sq. discriminate Sq. }
    destruct e; cbn [exec1 sm VouchedEvents.wpath] in H, Wp; try exact (IH _ _ H Od Sq).
    - exact (IH _ _ (Put _ _ _ Wp H) Od Sq).
    - exact (IH _ _ (Put _ _ _ Wp H) Od Sq).
    - exact (IH _ _ (Put _ _ _ Wp H) Od Sq).
    - exact (IH _ _ (del_In _ _ _ (Put _ _ _ Wp H)) Od Sq).
    - exact (IH _ _ (del_In _ _ _ H) Od Sq).
    - apply put_In in H as [H|[-> H]]; [exact (IH _ _ H Od Sq)|]. injection H as ->. split; [exact Le|]. do 3 eexists. exact N.
    - exact (IH _ _ (Put _ _ _ Wp H) Od Sq).
    - unfold wipe in H. apply filter_In in H as [H _]. exact (IH _ _ H Od Sq). Qed.

  Lemma before_from : forall k l i u, n <= i -> In u (before full k l i) -> exists j, n <= j /\ j < i /\ In u (derefs full j).
  Proof.
    induction k as [|k IH]; intros l i u Le H; [destruct H|]. cbn [before] in H. destruct (on_own l) eqn:Oo; [|destruct H].
    apply andb_prop in Oo as [Od _].
    destruct (look (sm (st full i)) (fst l, [0])) as [v|] eqn:L; [|destruct H]. destruct (excl full v) eqn:Ex; [|destruct H].
    destruct (@Custody.look_In _ _ _ L) as (p9 & M9 & E9). apply TraceProof.pleqb_eq in E9. subst p9.
    destruct (@own_after i Le _ _ M9 Od eq_refl) as (Lv & x & p & via & Nv).
    pose proof (proj1 (NoDangling.mem_old _ _ _ _ M9)) as Li.
    assert (Lv2 : n + 2 <= v).
    { pose proof (proj1 (@okl_at full v _ Ok Nv)) as A. cbn [ev_ok] in A. destruct A as (_ & A & _). unfold excl in Ex. rewrite Nv in Ex.
      assert (Ow : own_cell (fst l, [0]) via = true).
      { destruct (own_cell (fst l, [0]) via) eqn:O; [reflexivity|]. exfalso. rewrite Ex in A. specialize (A eq_refl). cbn [fst] in A.
        rewrite <- Nat.negb_odd, Od in A. discriminate A. }
      assert (N2 : nth_error (skipn n full) (v - n) = Some (EAdopt (fst l, [0]) x p via)) by (rewrite nth_error_skipn; replace (n + (v - n)) with v by lia; exact Nv).
      assert (O2 : own_new (EAdopt (fst l, [0]) x p via) = true) by (cbn [own_new]; rewrite Ex, Ow; reflexivity).
      pose proof (@Fm _ _ N2 O2). lia. }
    destruct (nth_error full (v - 2)) as [[]|] eqn:N0; try destruct H.
    apply in_app_or in H as [H|H].
    - exists (v - 2). split; [lia|]. split; [lia|]. unfold derefs, loci. rewrite N0. cbn [main_accs map fst flat_map]. rewrite app_nil_r. exact H.
    - apply IH in H; [|lia]. destruct H as (j & A & B & C). exists j. split; [exact A|]. split; [lia|exact C]. Qed.

  Theorem ways_from_here : ways_from full n.
  Proof. intros m w Le H. unfold made in H. apply in_app_or in H as [H|H].
    - exists m. split; [exact Le|]. split; [apply le_n|]. exact (via_derefs _ _ _ H).
    - destruct (lc full m) as [l|]; [|destruct H]. destruct (@before_from _ _ _ _ Le H) as (j & A & B & C). exists j. split; [exact A|]. split; [lia|exact C]. Qed.
End Way.

Theorem ways_from_log : forall P entry m fuel chs x, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  In x (log_of (res_prog P) entry fuel chs) -> ways_from (full_tr (res_prog P) entry fuel chs) (en x).
Proof. intros P entry m fuel chs x W F Ix.
  destruct (@RunToTrace.run_walk _ P entry fuel chs W) as (_ & _ & _ & V_ & _). rewrite tr_full in V_.
  destruct (@cover_own _ P entry m fuel chs x W F Ix) as (_ & No & Fm).
  apply ways_from_here; [exact V_|exact (@run_ok _ (res_prog P) entry fuel chs)|exact No|exact Fm]. Qed.
End WithTable.

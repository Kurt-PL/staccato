(** CustodyAtUse.v -- custody on the way to a use, a fact about any trace: what is read out of a cell at [j], and descends from a making before
    [n <= j], has at the state [n] a cell that holds a descendant of that making and is read out, at [n] or later and no later than [j]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Trace TraceSem Custody.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the event [k] reads the token [v] out of the cell [q]: through it, or to copy it *)
Definition reads (tr:trace) (k:nat) (q:place) (v:nat) : Prop :=
  held tr k q v /\ (In v (derefs tr k) \/ exists e q0, nth_error tr k = Some e /\ source e (st tr k) = Some q0 /\ look (sm (st tr k)) q0 = Some v).

Lemma derefs_reads : forall tr k v, In v (derefs tr k) -> exists q, reads tr k q v.
Proof. intros tr k v H. pose proof H as H0. unfold derefs in H. apply in_flat_map in H as (l & _ & H).
  destruct (derefs_held _ _ _ H) as (q & K). exists q. split; [exact K|left; exact H0]. Qed.
Lemma via_derefs : forall tr k v, In v (via tr k) -> In v (derefs tr k).
Proof. intros tr k v H. unfold via, lc in H. destruct (nth_error tr k) as [e|] eqn:N; [|destruct H]. destruct e; try (destruct H; fail).
  unfold derefs, loci. rewrite N. cbn [main_accs map fst flat_map]. apply in_or_app. left. exact H. Qed.

(** what is made at [n] or later is made from references that are read at [n] or later: the way of a statement does not begin before the statement *)
Definition ways_from (tr:trace) (n:nat) : Prop := forall m w, n <= m -> In w (made tr m) -> exists k, n <= k /\ k <= m /\ In w (derefs tr k).

(** [U]: any notion of use that reads a held token and counts a read through a reference and a copy ([reads]) as a use *)
Theorem custody_use : forall tr (U:nat -> place -> nat -> Prop),
  (forall k q v, reads tr k q v -> U k q v) -> (forall k q v, U k q v -> held tr k q v) ->
  forall a n, ways_from tr n -> forall j q v, anc tr a v -> U j q v -> a < n -> n <= j ->
  exists q' v' k, anc tr a v' /\ n <= k /\ k <= j /\ held tr n q' v' /\ U k q' v'.
Proof.
  intros tr U Of Held a n Wf j. induction j as [j IH] using lt_wf_ind. intros q v An R La Le.
  pose proof (Held _ _ _ R) as H.
  assert (Back : forall m, n <= m -> m <= j -> held tr m q v ->
                 exists q' v' k, anc tr a v' /\ n <= k /\ k <= j /\ held tr n q' v' /\ U k q' v').
  { induction m as [|m IHm]; intros Ln Lm Hm; [lia|]. destruct (Nat.eq_dec n (S m)) as [->|N].
    { exists q, v, j. split; [exact An|]. split; [exact Le|]. split; [lia|]. split; [exact Hm|exact R]. }
    assert (Ln' : n <= m) by lia. assert (Lm' : m <= j) by lia.
    destruct (nth_error tr m) as [e|] eqn:E.
    2:{ apply IHm; [exact Ln'|exact Lm'|]. unfold held in *. rewrite (st_past _ _ E) in Hm. exact Hm. }
    pose proof Hm as H'. unfold held in H'. rewrite (st_S _ _ _ E) in H'.
    destruct (exec1_In _ _ _ _ _ H') as [K|[->|(q0 & q1 & Sr & Lk & K)]].
    - apply IHm; assumption.
    - inversion An as [t Q1 Q2|a0 t w Iv An' Q1 Q2]; [lia|]. subst.
      destruct (Wf m w Ln' Iv) as (m' & Lo & Hi & Dm).
      destruct (derefs_reads _ _ _ Dm) as (q2 & R2). destruct (IH m' ltac:(lia) q2 w An' (Of _ _ _ R2) La Lo) as (q9 & v9 & k9 & A9 & B9 & C9 & D9 & F9).
      exists q9, v9, k9. repeat split; try assumption; lia.
    - assert (R2 : reads tr m q1 v).
      { split; [exact K|]. right. exists e, q0. split; [exact E|]. split; assumption. }
      destruct (IH m ltac:(lia) q1 v An (Of _ _ _ R2) La Ln') as (q9 & v9 & k9 & A9 & B9 & C9 & D9 & F9).
      exists q9, v9, k9. repeat split; try assumption; lia. }
  exact (Back j Le (le_n _) H). Qed.
End WithTable.

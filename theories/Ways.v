(** Ways.v -- [Rule.leaves_by] and [Rule.s5_empties]: what they read of a statement is [t] of the statements in it that are no compounds; on a list and on a
    compound statement. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Lower.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
(** on a list *)
Definition list_by (t:stmt -> bool) : list stmt -> option nat -> bool :=
  fix go (l:list stmt) (k:option nat) {struct l} : bool :=
    match l with
    | [] => match k with None => true | Some _ => false end
    | s::r => (match k with Some _ => leaves_by t s k | None => false end) || (leaves_by t s None && go r k) end.
Lemma by_if : forall t a b k, leaves_by t (SIf a b) k = list_by t a k || list_by t b k. Proof. reflexivity. Qed.
Lemma by_blk : forall t b k, leaves_by t (SBlk b) k = list_by t b k. Proof. reflexivity. Qed.
Lemma by_loop : forall t b k, leaves_by t (SLoop b) k = match k with None => true | Some _ => list_by t b k end. Proof. reflexivity. Qed.
Lemma by_lab : forall t l b k, leaves_by t (SLab l b) k =
  match k with None => list_by t b None || list_by t b (Some l) | Some m => negb (Nat.eqb m l) && list_by t b k end. Proof. reflexivity. Qed.
Lemma by_none : forall t l, list_by t l None = forallb (fun s => leaves_by t s None) l.
Proof. intros t l. induction l as [|s r IH]; [reflexivity|]. cbn [list_by forallb orb]. fold (list_by t). rewrite IH. reflexivity. Qed.

Lemma by_one : forall t s k, list_by t [s] k = leaves_by t s k.
Proof. intros t s [m|]; cbn [list_by]; [rewrite andb_false_r, orb_false_r|rewrite andb_true_r]; reflexivity. Qed.
Lemma by_app : forall t a b k, list_by t (a ++ b) k = match k with Some _ => list_by t a k | None => false end || (list_by t a None && list_by t b k).
Proof. intros t a b k. induction a as [|s a IH]; [destruct k; reflexivity|]. cbn [app list_by]. fold (list_by t). rewrite IH.
  destruct k as [m|]; cbn [orb]; [|rewrite andb_assoc; reflexivity].
  destruct (leaves_by t s (Some m)), (leaves_by t s None), (list_by t a (Some m)), (list_by t a None); reflexivity. Qed.

(** the induction over statements, with every number of a list *)
Section Ind.
  Variable Q : stmt -> Prop.
  Hypothesis leaf : forall s, compound s = false -> Q s.
  Hypothesis hif : forall a b, Forall Q a -> Forall Q b -> Q (SIf a b).
  Hypothesis hloop : forall b, Forall Q b -> Q (SLoop b).
  Hypothesis hblk : forall b, Forall Q b -> Q (SBlk b).
  Hypothesis hlab : forall l b, Forall Q b -> Q (SLab l b).
  Fixpoint ways_ind (s:stmt) : Q s.
  Proof. assert (L : forall l, Forall Q l) by (fix go 1; intros [|x r]; constructor; [exact (ways_ind x)|exact (go r)]).
    destruct s; first [apply hif; apply L|apply hloop; apply L|apply hblk; apply L|apply hlab; apply L|apply leaf; reflexivity]. Defined.
End Ind.

(** [t2 (f x)] beside [t1 x], for a map [f] of statements that keeps the form of the compound ones *)
Definition ways_le (t1 t2:stmt -> bool) (s:stmt) : Prop := forall k, leaves_by t1 s k = true -> leaves_by t2 s k = true.
Lemma list_le : forall t1 t2 l, Forall (ways_le t1 t2) l -> forall k, list_by t1 l k = true -> list_by t2 l k = true.
Proof. intros t1 t2 l F. induction F as [|s r Hs _ IH]; intros k H; [exact H|]. cbn [list_by] in *. fold (list_by t1) in H. fold (list_by t2).
  apply orb_true_iff in H. apply orb_true_iff. destruct H as [H|H].
  - left. destruct k; [exact (Hs _ H)|exact H].
  - right. apply andb_true_iff in H as [A B]. apply andb_true_iff. split; [exact (Hs _ A)|exact (IH _ B)]. Qed.
(** the more a test holds of the leaves, the fewer ways are left *)
Lemma leaves_le : forall t1 t2 s, (forall x, In x (st_all s) -> compound x = false -> t2 x = true -> t1 x = true) -> ways_le t1 t2 s.
Proof. intros t1 t2. apply (@ways_ind (fun s => (forall x, In x (st_all s) -> compound x = false -> t2 x = true -> t1 x = true) -> ways_le t1 t2 s)).
  - intros s C H k. specialize (H s). assert (I : In s (st_all s)) by (destruct s; left; reflexivity). specialize (H I C).
    destruct s; try discriminate C; try (intro K; exact K); cbn [leaves_by]; destruct k; try (intro K; exact K);
      (match goal with |- negb (t1 ?x) = true -> _ => destruct (t2 x); [rewrite (H eq_refl); intro K; exact K|reflexivity] end).
  - intros a b Ha Hb H k. rewrite !by_if, !orb_true_iff.
    assert (Fa : Forall (ways_le t1 t2) a).
    { rewrite Forall_forall in Ha |- *. intros s I. apply (Ha s I). intros x J. apply H. cbn [st_all]. right. apply in_or_app. left. apply (proj2 (in_flat_map st_all a x)). eauto. }
    assert (Fb : Forall (ways_le t1 t2) b).
    { rewrite Forall_forall in Hb |- *. intros s I. apply (Hb s I). intros x J. apply H. cbn [st_all]. right. apply in_or_app. right. apply (proj2 (in_flat_map st_all b x)). eauto. }
    intros [K|K]; [left; exact (list_le Fa _ K)|right; exact (list_le Fb _ K)].
  - intros b Hb H k. rewrite !by_loop. destruct k; [|reflexivity]. apply list_le.
    rewrite Forall_forall in Hb |- *. intros s I. apply (Hb s I). intros x J. apply H. cbn [st_all]. right. apply (proj2 (in_flat_map st_all b x)). eauto.
  - intros b Hb H k. rewrite !by_blk. apply list_le.
    rewrite Forall_forall in Hb |- *. intros s I. apply (Hb s I). intros x J. apply H. cbn [st_all]. right. apply (proj2 (in_flat_map st_all b x)). eauto.
  - intros l b Hb H k. rewrite !by_lab.
    assert (Fb : Forall (ways_le t1 t2) b).
    { rewrite Forall_forall in Hb |- *. intros s I. apply (Hb s I). intros x J. apply H. cbn [st_all]. right. apply (proj2 (in_flat_map st_all b x)). eauto. }
    destruct k as [m|]; [rewrite !andb_true_iff; intros [A B]; split; [exact A|exact (list_le Fb _ B)]|].
    rewrite !orb_true_iff. intros [K|K]; [left; exact (list_le Fb _ K)|right; exact (list_le Fb _ K)]. Qed.
Lemma leaves_ext : forall t1 t2 s, (forall x, In x (st_all s) -> compound x = false -> t1 x = t2 x) -> forall k, leaves_by t1 s k = leaves_by t2 s k.
Proof. intros t1 t2 s H k. apply eq_true_iff_eq. split; apply leaves_le; intros x I C E; [rewrite (H x I C)|rewrite <- (H x I C)]; exact E. Qed.
Lemma empties_le : forall P1 F1 v1 P2 F2 v2 s, (forall x, In x (st_all s) -> compound x = false -> transfers P1 F1 x v1 = true -> transfers P2 F2 x v2 = true) ->
  s5_empties P1 F1 s v1 = true -> s5_empties P2 F2 s v2 = true.
Proof. intros P1 F1 v1 P2 F2 v2 s H E. unfold s5_empties in *. apply negb_true_iff in E. apply negb_true_iff.
  destruct (leaves_by (fun s => transfers P2 F2 s v2) s None) eqn:L; [|reflexivity]. rewrite <- E. symmetry. revert L. apply leaves_le. exact H. Qed.
Lemma empties_ext : forall P1 F1 v1 P2 F2 v2 s, (forall x, In x (st_all s) -> compound x = false -> transfers P1 F1 x v1 = transfers P2 F2 x v2) ->
  s5_empties P1 F1 s v1 = s5_empties P2 F2 s v2.
Proof. intros. unfold s5_empties. f_equal. apply leaves_ext. assumption. Qed.
Lemma empties_blk : forall P F v b, s5_empties P F (SBlk b) v = existsb (fun s => s5_empties P F s v) b.
Proof. intros P F v b. unfold s5_empties. rewrite by_blk, by_none. induction b as [|x r IH]; [reflexivity|]. cbn [forallb existsb]. rewrite negb_andb, IH. reflexivity. Qed.
Lemma empties_if : forall P F v a b, s5_empties P F (SIf a b) v = s5_empties P F (SBlk a) v && s5_empties P F (SBlk b) v.
Proof. intros. unfold s5_empties. rewrite by_if, !by_blk, negb_orb. reflexivity. Qed.
Lemma empties_loop : forall P F v b, s5_empties P F (SLoop b) v = false.
Proof. reflexivity. Qed.
(** ---------- the exits that leave a statement ---------- *)
Fixpoint exits_of (s:stmt) : list nat :=
  let go := fix go (l:list stmt) : list nat := match l with [] => [] | y::r => exits_of y ++ go r end in
  match s with
  | SIf a b => go a ++ go b | SLoop b | SBlk b => go b
  | SLab l b => filter (fun k => negb (Nat.eqb k l)) (go b)
  | SExit l => [l] | _ => [] end.
Lemma exits_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | y::r => exits_of y ++ go r end) l = flat_map exits_of l.
Proof. induction l as [|y r IH]; [reflexivity|]. cbn [flat_map]. rewrite IH. reflexivity. Qed.
Lemma by_exits : forall t s l, leaves_by t s (Some l) = true -> In l (exits_of s).
Proof. intro t. apply (@ways_ind (fun s => forall l, leaves_by t s (Some l) = true -> In l (exits_of s))).
  - intros s C l H. destruct s; try discriminate C; try discriminate H. apply Nat.eqb_eq in H. subst. left. reflexivity.
  - intros a b Ha Hb l H. cbn [exits_of]. rewrite !exits_go. rewrite by_if in H. apply in_or_app.
    apply orb_true_iff in H as [H|H]; [left; revert H Ha; generalize a|right; revert H Hb; generalize b]; intros c H F;
      (induction F as [|x r Hx _ IH]; [discriminate H|]; cbn [list_by] in H; cbn [flat_map]; apply in_or_app; apply orb_true_iff in H as [H|H];
       [left; exact (Hx _ H)|right; apply andb_true_iff in H as [_ H]; exact (IH H)]).
  - intros b Hb l H. cbn [exits_of]. rewrite exits_go. rewrite by_loop in H. induction Hb as [|x r Hx _ IH]; [discriminate H|]. cbn [list_by] in H. cbn [flat_map]. apply in_or_app.
    apply orb_true_iff in H as [H|H]; [left; exact (Hx _ H)|right; apply andb_true_iff in H as [_ H]; exact (IH H)].
  - intros b Hb l H. cbn [exits_of]. rewrite exits_go. rewrite by_blk in H. induction Hb as [|x r Hx _ IH]; [discriminate H|]. cbn [list_by] in H. cbn [flat_map]. apply in_or_app.
    apply orb_true_iff in H as [H|H]; [left; exact (Hx _ H)|right; apply andb_true_iff in H as [_ H]; exact (IH H)].
  - intros m b Hb l H. cbn [exits_of]. rewrite exits_go. rewrite by_lab in H. apply andb_true_iff in H as [N H]. apply filter_In. split; [|exact N].
    clear N. induction Hb as [|x r Hx _ IH]; [discriminate H|]. cbn [list_by] in H. cbn [flat_map]. apply in_or_app.
    apply orb_true_iff in H as [H|H]; [left; exact (Hx _ H)|right; apply andb_true_iff in H as [_ H]; exact (IH H)]. Qed.
(** [m] comes in the list, and no exit leaves the list before it: every trace that goes on from here performs it *)
Definition comes (m:stmt) (l:list stmt) : Prop := exists a c, l = a ++ m :: c /\ forall x, In x a -> exits_of x = [].
Fixpoint comes_b (p:stmt -> bool) (l:list stmt) : bool :=
  match l with [] => false | x::r => p x || (match exits_of x with [] => true | _ => false end && comes_b p r) end.
Lemma comes_In : forall m l, comes m l -> In m l.
Proof. intros m l (a & c & -> & _). apply in_or_app. right. left. reflexivity. Qed.
Lemma comes_ok : forall p l, comes_b p l = true -> exists m, p m = true /\ comes m l.
Proof. intros p l. induction l as [|x r IH]; [discriminate|]. cbn [comes_b]. intro H. apply orb_true_iff in H as [H|H].
  - exists x. split; [exact H|]. exists [], r. split; [reflexivity|intros y []].
  - apply andb_true_iff in H as [N H]. destruct (IH H) as (m & A & a & c & -> & B). exists m. split; [exact A|]. exists (x :: a), c. split; [reflexivity|].
    intros y [<-|I]; [destruct (exits_of x); [reflexivity|discriminate N]|exact (B y I)]. Qed.
(** where a statement with [t] comes, no trace leaves without one *)
Lemma comes_by : forall t m l k, compound m = false -> exits_of m = [] -> t m = true -> comes m l -> list_by t l k = false.
Proof. intros t m l k C X T (a & c & -> & B). destruct (list_by t (a ++ m :: c) k) eqn:E; [|reflexivity]. exfalso. induction a as [|x a IH]; cbn [app list_by] in E.
  - assert (N : leaves_by t m None = false) by (destruct m; try discriminate C; cbn [leaves_by]; try rewrite T; reflexivity). rewrite N in E.
    cbn [andb] in E. rewrite orb_false_r in E. destruct k as [n|]; [|discriminate E].
    apply by_exits in E. rewrite X in E. destruct E.
  - apply orb_true_iff in E as [E|E].
    + destruct k as [n|]; [|discriminate E]. apply by_exits in E. rewrite (B x (or_introl eq_refl)) in E. destruct E.
    + apply andb_true_iff in E as [_ E]. exact (IH (fun y I => B y (or_intror I)) E). Qed.
Definition kills_ (v:nat) (s:stmt) : bool := match s with SKill w => Nat.eqb w v | _ => false end.
Lemma comes_kill : forall v l, comes_b (kills_ v) l = true -> comes (SKill v) l.
Proof. intros v l H. apply comes_ok in H as (m & E & C). destruct m; try discriminate E. apply Nat.eqb_eq in E. subst. exact C. Qed.
End WithTable.

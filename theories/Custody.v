(** Custody.v -- facts about the memory of any trace of [Trace.v], with no run and no rule in it: a token gets into the memory only by the event
    that makes it or by a copy or move from the memory ([exec1_In]), and the tokens read on the way to a place lie in the memory ([eval_held]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Trace.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition held (tr:trace) (i:nat) (q:place) (v:nat) : Prop := In (q,v) (sm (st tr i)).

Lemma look_In : forall m q v, look m q = Some v -> exists p, In (p,v) m /\ pleqb p q = true.
Proof. induction m as [|[p t] r IH]; intros q v H; [discriminate|]. cbn [look] in H. destruct (pleqb p q) eqn:E.
  - injection H as ->. exists p. split; [left; reflexivity|exact E].
  - destruct (IH q v H) as (p' & I & Q). exists p'. split; [right; exact I|exact Q]. Qed.
Lemma del_In : forall m q x, In x (del m q) -> In x m.
Proof. intros m q x H. unfold del in H. apply filter_In in H. apply H. Qed.
Lemma put_In : forall m q o p v, In (p,v) (put m q o) -> In (p,v) m \/ (p = q /\ o = Some v).
Proof. intros m q [t|] p v H; cbn [put] in H.
  - destruct H as [E|H]; [injection E as -> ->; right; split; reflexivity|left; exact (del_In _ _ _ H)].
  - left. exact (del_In _ _ _ H). Qed.

(** what an event leaves in the memory: what was there, its own token, or a copy of the cell that it takes from *)
Definition source (e:event) (s:state) : option place :=
  match e with ECopy src _ | EMove src _ => Some (plc s src) | _ => None end.
Lemma exec1_In : forall k e s p v, In (p,v) (sm (exec1 k e s)) ->
  In (p,v) (sm s) \/ v = k \/ (exists q q', source e s = Some q /\ look (sm s) q = Some v /\ In (q',v) (sm s)).
Proof. intros k e s p v H.
  assert (C : forall src m dst, In (p,v) (put m dst (look (sm s) (plc s src))) ->
              In (p,v) m \/ (exists q', look (sm s) (plc s src) = Some v /\ In (q',v) (sm s))).
  { intros src m dst K. apply put_In in K as [K|[_ K]]; [left; exact K|]. right. destruct (look_In _ _ _ K) as (p' & I & _). exists p'. split; assumption. }
  destruct e; cbn [exec1 sm] in H; try (left; exact H).
  - apply put_In in H as [H|[_ H]]; [left; exact H|right; left; congruence].
  - apply put_In in H as [H|[_ H]]; [left; exact H|right; left; congruence].
  - destruct (C src _ _ H) as [K|(q' & L & I)]; [left; exact K|right; right; exists (plc s src), q'; auto].
  - destruct (C src _ _ H) as [K|(q' & L & I)]; [left; exact (del_In _ _ _ K)|right; right; exists (plc s src), q'; auto].
  - left. exact (del_In _ _ _ H).
  - apply put_In in H as [H|[_ H]]; [left; exact H|right; left; congruence].
  - apply put_In in H as [H|[_ H]]; [left; exact H|right; left; congruence].
  - left. unfold wipe in H. apply filter_In in H. apply H. Qed.

Lemma run_from_app : forall a b k s, run_from k (a ++ b) s = run_from (k + length a) b (run_from k a s).
Proof. induction a as [|x a IH]; intros b k s; cbn [app run_from length]; [rewrite Nat.add_0_r; reflexivity|].
  rewrite IH. f_equal. lia. Qed.
Lemma firstn_S : forall (tr:trace) k e, nth_error tr k = Some e -> firstn (S k) tr = firstn k tr ++ [e].
Proof. induction tr as [|x r IH]; intros [|k] e H; try discriminate H.
  - injection H as ->. reflexivity.
  - cbn [nth_error] in H. change (firstn (S (S k)) (x::r)) with (x :: firstn (S k) r). rewrite (IH k e H). reflexivity. Qed.
Lemma st_S : forall tr k e, nth_error tr k = Some e -> st tr (S k) = exec1 k e (st tr k).
Proof. intros tr k e H. unfold st. rewrite (firstn_S _ _ _ H), run_from_app. cbn [run_from].
  rewrite firstn_length_le; [reflexivity|]. assert (k < length tr) by (apply nth_error_Some; congruence). lia. Qed.
Lemma st_past : forall tr k, nth_error tr k = None -> st tr (S k) = st tr k.
Proof. intros tr k H. apply nth_error_None in H. unfold st. rewrite !firstn_all2 by lia. reflexivity. Qed.

(** the tokens read on the way to a place lie in the memory *)
Lemma eval_held : forall s sp p ds q ds', eval s sp p ds = Some (q,ds') -> forall v, In v ds' -> In v ds \/ exists c, In (c,v) (sm s).
Proof. intros s. induction sp as [|[f|] r IH]; intros p ds q ds' H v I; cbn [eval] in H.
  - injection H as _ <-. left. exact I.
  - exact (IH _ _ _ _ H v I).
  - destruct (look (sm s) p) as [t|] eqn:L; [|discriminate]. destruct (IH _ _ _ _ H v I) as [[<-|K]|K]; [|left; exact K|right; exact K].
    right. destruct (look_In _ _ _ L) as (c & K & _). exists c. exact K. Qed.
Lemma derefs_held : forall s l v, In v (derefs_l s l) -> exists c, In (c,v) (sm s).
Proof. intros s l v H. unfold derefs_l in H. destruct (evl s l) as [[q ds]|] eqn:E; [|destruct H].
  destruct (eval_held _ _ _ _ _ _ E v H) as [[]|K]. exact K. Qed.

End WithTable.

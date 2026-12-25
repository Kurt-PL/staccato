(** AccessOrder.v -- [H_sorted]: the accesses of the walk are in the order of their positions. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule CallContract UnfoldedFacts WalkCounters WalkRel.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition Srt (w:facts) : Prop :=
  Forall (fun a => apos a <= fpos w) (fA w) /\
  (forall i j a b, nth_error (fA w) i = Some a -> nth_error (fA w) j = Some b -> apos a < apos b -> i < j).
Definition Sx (w w':facts) : Prop := fpos w <= fpos w' /\ (Srt w -> Srt w').
Lemma sx_refl : forall w, Sx w w. Proof. split; [apply le_n|auto]. Qed.
Lemma sx_trans : forall a b c, Sx a b -> Sx b c -> Sx a c.
Proof. intros a b c [L1 H1] [L2 H2]. split; [lia|auto]. Qed.
Lemma sx_same : forall w w', fA w' = fA w -> fpos w <= fpos w' -> Sx w w'.
Proof. intros w w' A L. split; [exact L|]. intros [B O]. split; rewrite A; [|exact O]. eapply Forall_impl; [|exact B]. intros a Ha. cbn in *. lia. Qed.
End WithTable.
Ltac same := apply sx_same; [reflexivity|cbn; lia].
Section WithTable.
Context {TB:Table}.
Lemma sx_E : forall w e, Sx w (with_E e w). Proof. intros. same. Qed.
Lemma sx_C : forall w c, Sx w (with_C c w). Proof. intros. same. Qed.
Lemma sx_bad : forall w, Sx w (with_bad w). Proof. intros. same. Qed.
Lemma sx_tick : forall w, Sx w (tickw w). Proof. intros. same. Qed.
Lemma sx_frame : forall w, Sx w (new_frame w). Proof. intros. same. Qed.
Lemma sx_open : forall w a b c, Sx w (open_blk a b c w). Proof. intros. same. Qed.
Lemma sx_close : forall w i, Sx w (close_blk i w). Proof. intros. same. Qed.
Lemma sx_hold : forall w r p t n b bo own, Sx w (s4_hold w r p t n b bo own). Proof. intros. same. Qed.
Lemma sx_acc : forall w b p m, Sx w (acc w b p m).
Proof. intros w b p m. split; [cbn; lia|]. intros [B O]. unfold acc, with_A. split; cbn [fA fpos].
  - apply Forall_app. split; [exact B|constructor; [cbn; lia|constructor]].
  - intros i j a c Hi Hj Lt. destruct (Nat.lt_ge_cases j (length (fA w))) as [Lj|Lj].
    + rewrite nth_error_app1 in Hj by exact Lj. destruct (Nat.lt_ge_cases i (length (fA w))) as [Li|Li].
      * rewrite nth_error_app1 in Hi by exact Li. exact (O i j a c Hi Hj Lt).
      * rewrite nth_error_app2 in Hi by exact Li. destruct (i - length (fA w)) as [|k]; cbn [nth_error] in Hi; [|destruct k; discriminate Hi]. injection Hi as <-.
        apply nth_error_In in Hj. rewrite Forall_forall in B. specialize (B _ Hj). cbn in Lt. lia.
    + rewrite nth_error_app2 in Hj by exact Lj. destruct (j - length (fA w)) as [|k] eqn:Ej; cbn [nth_error] in Hj; [|destruct k; discriminate Hj].
      injection Hj as <-. assert (Lij : i < length (fA w ++ [mkA (fpos w) b p m])) by (apply nth_error_Some; congruence).
      rewrite length_app in Lij. cbn [length] in Lij. destruct (Nat.eq_dec i (length (fA w))) as [->|Ne]; [|lia].
      rewrite nth_error_app2, Nat.sub_diag in Hi by apply le_n. cbn [nth_error] in Hi. injection Hi as <-. cbn in Lt. lia. Qed.
Lemma sx_preserved : preserved Sx.
Proof. constructor. exact sx_refl. exact sx_trans. exact sx_E. exact sx_C. exact sx_bad. exact sx_tick. exact sx_frame. exact sx_open. exact sx_close.
  exact sx_acc. exact sx_hold. intros w ij _. same.
  intros w f o c. eapply sx_trans; [apply sx_acc|]. same. Qed.

(** where the end of an object is written, all of it is accessed as by a transfer; and no access is that of a destructor *)
Definition EndA (w:facts) (r:way) : Prop := match r with Ends f o a => In (mkA a (BObj f o) [] MV) (fA w) | _ => True end.
Definition Ex_ (w w':facts) : Prop := incl (fA w) (fA w') /\ (forall r, In r (falt w') -> In r (falt w) \/ EndA w' r) /\ fend w' = fend w.
Lemma ex_same : forall w w', fA w' = fA w -> falt w' = falt w -> fend w' = fend w -> Ex_ w w'.
Proof. intros w w' A B C. unfold Ex_. rewrite A, B. split; [apply incl_refl|]. split; [auto|exact C]. Qed.
Lemma enda_mono : forall w w' r, incl (fA w) (fA w') -> EndA w r -> EndA w' r.
Proof. intros w w' r I H. destruct r; try exact Logic.I. exact (I _ H). Qed.
Lemma ex_preserved : preserved Ex_.
Proof. constructor; try (intros; apply ex_same; reflexivity).
  - intros a b c (A1 & B1 & C1) (A2 & B2 & C2). split; [exact (incl_tran A1 A2)|]. split; [|congruence]. intros r I. destruct (B2 r I) as [J|J]; [|right; exact J].
    destruct (B1 r J) as [K|K]; [left; exact K|right; exact (@enda_mono _ _ r A2 K)].
  - intros w b p m. split; [cbn; intros x I; apply in_or_app; left; exact I|]. split; [auto|reflexivity].
  - intros w ij H. split; [apply incl_refl|]. split; [|reflexivity]. intros r [<-|I]; [right; destruct ij; try exact Logic.I; destruct H|left; exact I].
  - intros w f o c. split; [cbn; intros x I; apply in_or_app; left; exact I|]. split; [|reflexivity]. intros r [<-|I]; [right|left; exact I].
    cbn. apply in_or_app. right. left. reflexivity. Qed.
Theorem facts_ends : forall P D m, (forall f o a, In (Ends f o a) (falt (facts_u P no_dtor D m)) -> In (mkA a (BObj f o) [] MV) (fA (facts_u P no_dtor D m))) /\
  fend (facts_u P no_dtor D m) = [].
Proof. intros P D m. unfold facts_u. cbv zeta.
  set (b := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (F := new_fr P m 0 (Some HRet) [fname m] (0,0)).
  pose proof (pr_params ex_preserved P m 0 F b) as X1. destruct (declare_params P m 0 F b) as [G w1]. cbn [snd] in X1.
  match goal with |- context [fold_left ?f ?l w1] => assert (X2 : Ex_ w1 (fold_left f l w1)); [|set (w2 := fold_left f l w1) in *] end.
  { apply (pr_fold ex_preserved). intros w0 pa. apply ex_same; reflexivity. }
  pose proof (@body_pr _ Ex_ ex_preserved P (call_u P no_dtor D) (@call_pr _ Ex_ ex_preserved P st_never D) (body m) 0 (map fst (params m)) G w2) as X3.
  unfold walk_body. destruct (walk_list P no_dtor (call_u P no_dtor D) (walk_s P no_dtor (call_u P no_dtor D)) (body m) 0 (map fst (params m)) G w2) as [G2 w3].
  cbn [snd] in X3.
  assert (X : Ex_ b (close_blk 0 w3)).
  { eapply (p_trans ex_preserved); [exact X1|]. eapply (p_trans ex_preserved); [exact X2|]. eapply (p_trans ex_preserved); [exact X3|apply ex_same; reflexivity]. }
  destruct X as (_ & A & B). split; [|exact B]. intros f o a I. destruct (A _ I) as [[]|J]. exact J. Qed.

Theorem facts_sorted : forall P D m, Srt (facts_u P no_dtor D m).
Proof. intros P D m. unfold facts_u. cbv zeta.
  set (b := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  assert (S1 : Srt b) by (split; [constructor|intros [|i] j x y H; discriminate H]).
  set (F := new_fr P m 0 (Some HRet) [fname m] (0,0)).
  pose proof (pr_params sx_preserved P m 0 F b) as X1. destruct (declare_params P m 0 F b) as [G w1]. cbn [snd] in X1.
  match goal with |- context [fold_left ?f ?l w1] => assert (X2 : Sx w1 (fold_left f l w1)); [|set (w2 := fold_left f l w1) in *] end.
  { apply (pr_fold sx_preserved). intros w0 pa. eapply sx_trans; [apply sx_C|apply sx_E]. }
  pose proof (@body_pr _ Sx sx_preserved P (call_u P no_dtor D) (@call_pr _ Sx sx_preserved P st_never D) (body m) 0 (map fst (params m)) G w2) as X3.
  unfold walk_body. destruct (walk_list P no_dtor (call_u P no_dtor D) (walk_s P no_dtor (call_u P no_dtor D)) (body m) 0 (map fst (params m)) G w2) as [G2 w3].
  cbn [snd] in X3.
  assert (X : Sx b (close_blk 0 w3)).
  { eapply sx_trans; [exact X1|]. eapply sx_trans; [exact X2|]. eapply sx_trans; [exact X3|apply sx_close]. }
  exact (proj2 X S1). Qed.
End WithTable.

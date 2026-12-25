(** TameRuns.v -- a run that makes no reference from `%` and vouches for no load is honest. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest Statements.
Import ListNotations.

Section Tame.
Context {TB:Table}.
(** no reference made from [%] and no load that had to be vouched for: the run is honest *)
Definition tame (e:event) : bool := match e with EWild _ _ _ | EAdopt _ _ _ _ | EPut _ _ _ => false | _ => true end.
Lemma tame_wild : forall tr w, forallb tame tr = true -> wild tr w = true -> False.
Proof. intros tr w T W. unfold wild in W. destruct (nth_error tr w) as [e|] eqn:N; [|discriminate W].
  apply nth_error_In in N. rewrite forallb_forall in T. specialize (T _ N). destruct e; discriminate. Qed.
Lemma tame_honest : forall P entry fuel chs, forallb tame (tr_of P entry fuel chs) = true -> honest P entry fuel chs.
Proof. intros P entry fuel chs T. split; [|split].
  - intros w i l k W. destruct (tame_wild _ _ T W).
  - intros w i W. destruct (tame_wild _ _ T W).
  - intros a b _ _ _ _ _ W. apply orb_true_iff in W as [W|W]; destruct (tame_wild _ _ T W). Qed.
End Tame.

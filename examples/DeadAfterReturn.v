(** DeadAfterReturn.v -- nothing after an executed [return] in the same list runs ([Sem.retstop]).  A callee returns a reborrow of its parameter [5]
    and the list goes on with a making through its parameter [7]: the making does not happen, the programme is well formed and accepted, and its
    honest runs are safe. *)
From Stdlib Require Import List Arith Bool.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Rule Wf UnfoldedFacts RuleExamples Honest.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

Definition dead_callee (tail:list stmt) : fn :=
  mkFn 2 [(5, TRef KX sN); (7, TRef KM sN)] (Some (TRef KX sN)) None ([SDecl 3 (TRef KX sN); SRef 3 KX (PThru 5 []); SRet [3]] ++ tail).
Definition dead_prog (tail:list stmt) : prog :=
  [main_ [SObj 1 N; SObj 8 N; SDecl 6 (TRef KX sN); SRef 6 KX (PObj 1 []); SDecl 9 (TRef KM sN); SRef 9 KM (PObj 8 []);
          SDecl 2 (TRef KX sN); SCall [2] 2 [6;9]; SRead (PThru 2 [])]; dead_callee tail].
Definition after_ret : list stmt := [SDecl 4 (TRef KM sN); SRef 4 KM (PThru 7 [])].
Example dead_wf : wf (dead_prog after_ret) 1 = true. Proof. vm_compute. reflexivity. Qed.
Example dead_accepted : ok_u_b (dead_prog after_ret) 1 30 = true. Proof. vm_compute. reflexivity. Qed.
(* the run of the callee with the tail has the events of the run without it *)
Example dead_not_run : tr_of (dead_prog after_ret) 1 30 [] = tr_of (dead_prog []) 1 30 []. Proof. vm_compute. reflexivity. Qed.

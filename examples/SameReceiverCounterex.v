(** SameReceiverCounterex.v -- why [wf] asks that the receivers of one invocation be pairwise different. *)
(** This is a condition on the form of the lowering (it
    gives each reference constituent of a result its own fresh variable), not a restriction of the language.  Without it [ObjectEndRunSide.close_run] is
    false: [dup] below receives two leaves in one variable ([$mut] taken as [&mut]); the second conversion overwrites the first, and no log entry
    names the reference that reads through the object that has ended ([close_codes] = [3;3;3]).  The checker refuses both programmes in the
    callee. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Rule Check Wf CallContract RuleExamples ObjectEndTest.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.
(** struct 21 has three [$mut] leaves *)
Definition cal := mkFn 2 [] (Some (TSt 21)) None [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SObj 3 N; SDecl 4 xN; SRef 4 KX (PObj 3 []);
                                               SObj 6 N; SDecl 7 xN; SRef 7 KX (PObj 6 []); SRet [2;4;7]].
Definition dup : prog := [main_ [SDecl 5 (TSt 21); SDecl 9 mN; SCall [5;9;9] 2 []]; cal].
Definition three : prog := [main_ [SDecl 5 (TSt 21); SDecl 9 mN; SDecl 8 mN; SCall [5;9;8] 2 []]; cal].
Example dup_refused_by_wf : (wf dup 1, wf three 1) = (false, true).
Proof. vm_compute. reflexivity. Qed.
Example dup_would_break_close : (close_codes dup 1 40 [], close_codes three 1 40 []) = ([3;3;3], []).
Proof. vm_compute. reflexivity. Qed.
Example dup_refused_by_check : (check_module dup no_dtor 1, check_module three no_dtor 1) = (Some (2,2), Some (2,2)).
Proof. vm_compute. reflexivity. Qed.

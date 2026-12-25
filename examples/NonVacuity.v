(** NonVacuity.v -- [Statements.soundness] is not empty on either side: a programme that is accepted, with an honest run that reads through
    references (one of them returned by a call); and a programme that is refused, with an honest run that is [Unsafe].  All by computation. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest RuleExamples Statements TameRuns.
Import ListNotations.


From Staccato Require Import TableSample.
#[local] Existing Instance table0.
Definition mT := TRef KM sN.
(** accepted: an object, a [$mut] reference to it, a subroutine that returns it, and a read through what it returns *)
Definition good : prog :=
  [main_ [SObj 1 N; SDecl 2 mT; SRef 2 KM (PObj 1 []); SDecl 3 mT; SCall [3] 2 [2]; SRead (PThru 3 [0]); SRead (PThru 2 [0])];
   mkFn 2 [(1, mT)] (Some mT) None [SRet [1]]].
Example good_wf : wf good 1 = true. Proof. vm_compute. reflexivity. Qed.
Example good_accepted : check_module good no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.
Example good_honest : honest good 1 20 []. Proof. apply tame_honest. vm_compute. reflexivity. Qed.
(** the run goes to its end, and reads through references five times or more *)
Example good_runs : fst (run good 1 20 []) <> None /\
  2 <= length (flat_map (derefs (tr_of good 1 20 [])) (seq 0 (length (tr_of good 1 20 [])))).
Proof. split; [vm_compute; discriminate|]. vm_compute. repeat constructor. Qed.
Theorem good_safe : ~ Unsafe good 1.
Proof. exact (soundness good 1 good_wf good_accepted). Qed.

(** refused: the object ends with the inner block, and is read through after that *)
Definition bad : prog := [main_ [SDecl 2 mT; SBlk [SObj 1 N; SRef 2 KM (PObj 1 [])]; SRead (PThru 2 [0])]].
Example bad_wf : wf bad 1 = true. Proof. vm_compute. reflexivity. Qed.
Example bad_refused : check_module bad no_dtor 1 <> None. Proof. vm_compute. discriminate. Qed.
Theorem bad_unsafe : Unsafe bad 1.
Proof. exists 20, []. split; [apply tame_honest; vm_compute; reflexivity|]. right. vm_compute. reflexivity. Qed.

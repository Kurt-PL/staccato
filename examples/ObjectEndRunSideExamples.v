(** ObjectEndRunSideExamples.v -- an instance for the run side of the end of an object. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Wf.

Import ListNotations.
Set Implicit Arguments.

From Staccato Require Import RuleExamples ObjectEndTest TableSample.
#[local] Existing Instance table0.

(* ---------- a statement behind a [return], in the same list, does not run ---------- *)
(** a call after a [return] would leave an ended object that is read through, with the result slot filled: it is not run ([Sem.retstop]) *)
Definition deadp : prog := [main_ [SDecl 2 (T KM); SCall [2] 2 []];
  mkFn 2 [] (Some (T KM)) None [SObj 6 N; SDecl 7 (T KM); SRef 7 KM (PObj 6 []); SRet [7]; SDecl 4 (T KM); SCall [4] 3 []; SRead (PThru 4 [0])];
  leaf 3 KM].
Example deadp_wf : (wf deadp 1, close_codes deadp 1 40 []) = (true, []).
Proof. vm_compute. reflexivity. Qed.


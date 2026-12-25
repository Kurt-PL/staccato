(** RawAccess.v -- loads and stores through [%] ([SRSet], [SRPut], [SRTake]).  All by computation.  Struct 21 of the table is three [$N]
    (fields 0, 2, 4). *)
From Stdlib Require Import List Arith Bool.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest Statements TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition xN := TRef KX sN.
Definition rN := TRef KR sN.
Definition xH := TRef KX 21.
Definition rH := TRef KR 21.
Definition main_ (b:list stmt) : prog := [mkFn 1 [] None (Some []) b].
(** well-formed, accepted, and the run with the choices [[]] is honest and keeps every [$] *)
Definition good (b:list stmt) := wf (main_ b) 1 = true /\ check_module (main_ b) no_dtor 1 = None
  /\ honest_b (main_ b) 1 40 [] = true /\ S2_b (tr_of (main_ b) 1 40 []) (xs_of (main_ b) 1 40 []) = true.
Ltac comp := unfold good; repeat match goal with |- _ /\ _ => split end; vm_once.

(** a register written through a [%volatile mut] made from a [$] while the [$] rests; the [$] is used afterwards *)
Definition reg := [SObj 1 (TSt sN); SDecl 2 xN; SRef 2 KX (PObj 1 []); SDecl 3 rN; SUnm 3 2; SRSet 3 [0]; SRead (PThru 2 [0])].
Example reg_good : good reg. Proof. comp. Qed.

(** two [$] swapped through a [%] of their holder; both are then read and written by name *)
Definition holder := [SObj 1 (TSt sN); SObj 2 (TSt sN); SObj 3 (TSt 21);
  SDecl 4 xN; SRef 4 KX (PObj 1 []); SStore (PObj 3 [0]) 4; SDecl 5 xN; SRef 5 KX (PObj 2 []); SStore (PObj 3 [2]) 5;
  SDecl 7 rH; SBlk [SDecl 6 xH; SRef 6 KX (PObj 3 []); SUnm 7 6]].
Definition swap := holder ++ [SDecl 8 xN; SRTake 8 KX 7 [0]; SDecl 9 xN; SRTake 9 KX 7 [2]; SRPut 7 [0] 9; SRPut 7 [2] 8;
  SSetk (PCell (PObj 3 [0]) [0]); SRead (PCell (PObj 3 [2]) [0])].
Example swap_good : good swap. Proof. comp. Qed.

(** a raw cell: a [$] put in, taken out once and used *)
Definition vec := [SObj 1 (TSt sN); SDecl 2 rH; SRaw 2 21; SDecl 3 xN; SRef 3 KX (PObj 1 []); SRPut 2 [0] 3].
Definition once := vec ++ [SDecl 4 xN; SRTake 4 KX 2 [0]; SSetk (PThru 4 [0])].
Example once_good : good once. Proof. comp. Qed.
(** ... taken twice and both used: accepted (the books hold nothing of the cell), and the run is not honest *)
Definition twice := vec ++ [SDecl 4 xN; SRTake 4 KX 2 [0]; SDecl 5 xN; SRTake 5 KX 2 [0]; SSetk (PThru 4 [0]); SSetk (PThru 5 [0])].
Example twice_accepted : wf (main_ twice) 1 = true /\ check_module (main_ twice) no_dtor 1 = None. Proof. comp. Qed.
Example twice_dishonest : honest_b (main_ twice) 1 40 [] = false /\ S2_b (tr_of (main_ twice) 1 40 []) (xs_of (main_ twice) 1 40 []) = false.
Proof. comp. Qed.

(** the three safe ones have no unsafe honest run at all *)
Theorem raw_safe : ~ Unsafe (main_ reg) 1 /\ ~ Unsafe (main_ swap) 1 /\ ~ Unsafe (main_ once) 1.
Proof. split; [|split]; [exact (soundness _ _ (proj1 reg_good) (proj1 (proj2 reg_good)))|exact (soundness _ _ (proj1 swap_good) (proj1 (proj2 swap_good)))
                  |exact (soundness _ _ (proj1 once_good) (proj1 (proj2 once_good)))]. Qed.

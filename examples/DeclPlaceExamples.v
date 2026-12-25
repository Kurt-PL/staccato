(** DeclPlaceExamples.v -- instances: the place of a declaration is where it stands (destruction in the reverse order of declaration,
    specification §2.2.6), whether or not the definition follows at once. *)
From Stdlib Require Import List Arith Bool.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition mt := TRef KM sN.
Definition st_ := TRef KS sN.
Definition main_ (b:list stmt) : prog := [mkFn 1 [] None (Some []) b].
Definition ok (b:list stmt) := (wf (main_ b) 1, check_module (main_ b) no_dtor 1).
(** [obj x; let a: &T; if c { a = &x; } read *a]: [a] declared after [x], defined in an arm *)
Definition after_arm := [SObj 1 (TSt sN); SDecl 3 mt; SIf [SRef 3 KM (PObj 1 [])] []; SSetk (PThru 3 [0])].
Example after_arm_ok : ok after_arm = (true, None). Proof. vm_compute. reflexivity. Qed.
(** ... defined in a loop and in a block; a copy *)
Definition after_loop := [SObj 1 (TSt sN); SDecl 3 mt; SLoop [SRef 3 KM (PObj 1 []); SSetk (PThru 3 [0])]].
Example after_loop_ok : ok after_loop = (true, None). Proof. vm_compute. reflexivity. Qed.
Definition after_blk := [SObj 1 (TSt sN); SDecl 2 mt; SRef 2 KM (PObj 1 []); SDecl 3 mt; SBlk [SCopy 3 2]; SSetk (PThru 3 [0])].
Example after_blk_ok : ok after_blk = (true, None). Proof. vm_compute. reflexivity. Qed.
(** declared before the object: the variable outlives it, refused (specification §8.1.2) *)
Definition before_arm := [SDecl 3 mt; SObj 1 (TSt sN); SIf [SRef 3 KM (PObj 1 [])] []].
Example before_arm_refused : ok before_arm = (true, Some (1,2)). Proof. vm_compute. reflexivity. Qed.
Definition between := [SDecl 3 mt; SDecl 4 mt; SObj 1 (TSt sN); SObj 2 (TSt sN); SRef 4 KM (PObj 2 [])].
Example between_refused : ok between = (true, Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(** two objects with a declaration between them: the older one may be referred to, the younger one may not *)
Definition mid_old := [SObj 1 (TSt sN); SDecl 3 mt; SObj 2 (TSt sN); SIf [SRef 3 KM (PObj 1 [])] []].
Example mid_old_ok : ok mid_old = (true, None). Proof. vm_compute. reflexivity. Qed.
Definition mid_young := [SObj 1 (TSt sN); SDecl 3 mt; SObj 2 (TSt sN); SIf [SRef 3 KM (PObj 2 [])] []].
Example mid_young_refused : ok mid_young = (true, Some (1,2)). Proof. vm_compute. reflexivity. Qed.
(** ... and as runs: the refused ones do dangle if the variable is read after its object ended, in a block *)
Definition dang_ := [SDecl 3 mt; SBlk [SObj 1 (TSt sN); SIf [SRef 3 KM (PObj 1 [])] [SRef 3 KM (PObj 1 [])]]; SSetk (PThru 3 [0])].
Example dang_refused : ok dang_ = (true, Some (1,2)). Proof. vm_compute. reflexivity. Qed.

(** RunRecords.v -- the run's own records ([Sem.viol]) keep a stored reference for one reference whatever loads it.  M.4.5.2 makes it another one where
    the load goes by something else.  So [~ ViolX] is not a theorem: the programme here is accepted, its run is vouched for, and [viol] is not empty. *)
From Stdlib Require Import List Arith Bool.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample.
Import ListNotations.
#[local] Existing Instance table0.
(** [{ let a = $mut x; let v = $mut *p; v.next = a; } x.0 = _; let w = $mut *p; let b = $mut *w.next; b.0 = _;] with a [p] that is a [%] *)
Definition stored (l:list stmt) : prog := [mkFn 1 [] None (Some []) ([SObj 1 (TSt 51); SDecl 3 (TRef KR 51); SRaw 3 51;
  SBlk [SDecl 2 (TRef KX 51); SRef 2 KX (PObj 1 []); SDecl 5 (TRef KX 51); SMng 5 KX 3; SStore (PThru 5 [2]) 2]] ++ l ++
  [SDecl 6 (TRef KX 51); SMng 6 KX 3; SDecl 4 (TRef KX 51); SRef 4 KX (PCell (PThru 6 [2]) []); SSetk (PThru 4 [0])])].
Definition by_name_between : prog := stored [SSetk (PObj 1 [0])].
Example stored_accepted : (wf by_name_between 1, check_module by_name_between no_dtor 1) = (true, None). Proof. vm_compute. reflexivity. Qed.
Theorem stored_vouched_and_safe : let t := firstn 40 (tr_of by_name_between 1 40 []) in honest_tr t /\ safe_tr t.
Proof. cbv zeta. assert (H : honest_tr (firstn 40 (tr_of by_name_between 1 40 []))) by (apply honest_ok; vm_compute; reflexivity).
  split; [exact H|]. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|exact H]. Qed.
(** the store to [x.0] is recorded between the making of [a] and a use that goes by way of the cell in which [a] was stored *)
Theorem stored_viol : ViolX (map resolve_fn by_name_between) 1 40 []. Proof. vm_compute. discriminate. Qed.

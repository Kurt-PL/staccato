(** LiteralStoreCounterex.v -- the premise "nothing is stored into the literals' object" does not follow from [wf]: a `&mut` made from `%`
    on the object of a literal (casts [SUnm], [SMng]) permits a store into it.  The run below is well formed, accepted and honest. *)
From Stdlib Require Import List. Import ListNotations.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest RuleExamples.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.
Definition exLit := P1 [SObj 1 N; SDecl 2 sNr; SLit 2; SDecl 3 (TRef KR sN); SUnm 3 2; SDecl 4 mN; SMng 4 KM 3;
   SDecl 5 mN; SRef 5 KM (PObj 1 []); SStore (PThru 4 [3]) 5].
Definition lit_cells (P:prog) := let s := snd (run (res_prog P) 1 40 []) in
  match alook (objt s) (litid s) with Some ob => length (cells ob) | None => 0 end.
Example lit_stored : (wf exLit 1, check_module exLit no_dtor 1, check_inline exLit no_dtor 1, honest_b exLit 1 40 [], lit_cells exLit)
  = (true, None, None, true, 1). Proof. vm_compute. reflexivity. Qed.

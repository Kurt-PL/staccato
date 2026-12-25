(** AnnexExamples.v -- M.4.1.5 where the operand is at [(Z, 0)], and translation-time expressions as MAP.md reads them.  All by computation.
    In [table0] the static object 0 ([stn 0] = 999) has the reference-bearing type [sN], and code 12 is [struct { f: &N }]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest NoPercent TraceTests Statements TableSample.
Import ListNotations.
#[local] Existing Instance table0.

Definition NS := TRef KS sN.
Definition hN := 12.
Definition main_ (b:list stmt) : fn := mkFn 1 [] None (Some []) b.
Definition refused (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 <> None.
Definition accepted_run (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 = None /\ fst (run P 1 60 []) <> None /\ honest P 1 60 [].
Ltac ref_ := split; [vm_compute; reflexivity|vm_compute; discriminate].
Ltac run_ := split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; discriminate|apply honest_ok; vm_compute; reflexivity]]].

(* ====================== M.4.1.5: "where u is (Z, 0), (q, 0) takes it too" ====================== *)
(** the call without arguments at the head of a body adds M.4.1.8 (MAP.md) *)
Definition unit_ : fn := mkFn 9 [] None (Some []) [].
(** [static S: N; fn f(p: &mut H) routes(..) { p.f = &S; }]: [&S] is what [static] names, so what is put directly behind [p] is it *)
Definition f_ (ro:list (slot*slot)) : fn := mkFn 2 [(5,TRef KM hN)] None (Some ro)
  [SCall [] 9 []; SDecl 7 NS; SRef 7 KS (PObj 999 []); SStore (PThru 5 [8]) 7].
Definition p_f (ro:list (slot*slot)) : prog := [main_ [SObj 1 (TSt hN); SDecl 2 (TRef KM hN); SRef 2 KM (PObj 1 []); SCall [] 2 [2]]; f_ ro; unit_].
(** [routes(static -> **p)] says that it comes only further behind: refused *)
Theorem further_only_refused : refused (p_f [(SlStatic, SlP 5 3)]). Proof. ref_. Qed.
(** [routes(static -> *...p)] *)
Theorem behind_accepted : accepted_run (p_f [(SlStatic, SlP 5 2)]). Proof. run_. Qed.

(* ====================== §8.1.4: translation-time expressions ====================== *)
(** A translation-time expression is read as a subroutine [k] without parameters with the route [static -> return], which the evaluation root
    invokes.  What it yields is crossed (§6.11.5): the body reads the yield, and returns a reference to the immortal copy, a static object, in its
    place.  What is in the copy the root stores before the execution, as for any permanent object. *)
Definition k_ (ret_:option ty) (b:list stmt) : fn := mkFn 2 [] ret_ (Some [(SlStatic, SlRet 0)]) b.
Definition eval_ (b:list stmt) : prog := [main_ [SDecl 3 NS; SCall [3] 2 []; SRead (PThru 3 [0])]; k_ (Some NS) b].
(** [const C: &N = { let x: N; let r = &x; r };]: the yield refers to an object of the expression *)
Definition as_crossed : list stmt := [SObj 1 (TSt sN); SDecl 4 NS; SRef 4 KS (PObj 1 []); SRead (PThru 4 [0]); SDecl 5 NS; SRef 5 KS (PObj 999 []); SRet [5]].
Theorem crossed_accepted : accepted_run (eval_ as_crossed). Proof. run_. Qed.
(** the evaluation and what execution does with the copy are safe, on every run *)
Theorem crossed_safe : forall fuel chs,
  S2 (tr_of (eval_ as_crossed) 1 fuel chs) (xs_of (eval_ as_crossed) 1 fuel chs) /\ ~ Dangling (eval_ as_crossed) 1 fuel chs.
Proof. apply no_percent_soundness; vm_compute; reflexivity. Qed.
(** written with the yield itself returned it is refused: the crossing is what lets the yield refer to the expression's objects *)
Theorem uncrossed_refused : refused (eval_ [SObj 1 (TSt sN); SDecl 4 NS; SRef 4 KS (PObj 1 []); SRet [4]]). Proof. ref_. Qed.
(** the body is judged like any other: a store that disturbs a [$mut] in it is refused *)
Theorem body_judged : refused (eval_ [SObj 1 (TSt sN); SDecl 6 (TRef KX sN); SRef 6 KX (PObj 1 []); SSetk (PObj 1 [0]); SRead (PThru 6 [0]);
  SDecl 5 NS; SRef 5 KS (PObj 999 []); SRet [5]]). Proof. ref_. Qed.
(** a yield that is a reference to a static object is returned as it is: [static -> return] allows it *)
Theorem static_yield : accepted_run (eval_ [SDecl 5 NS; SRef 5 KS (PObj 999 []); SRet [5]]). Proof. run_. Qed.

(* ====================== M.4.1.5, the value that a literal yields ====================== *)
(** a literal of a reference-bearing referent type is written as a static object.  [fn g() -> &N routes(..) { return LIT; }]: the reference that it
    yields is itself one that [static] names, not only what lies behind it *)
Definition g_ (ro:list (slot*slot)) : fn := mkFn 2 [] (Some NS) (Some ro) [SCall [] 9 []; SDecl 7 NS; SRef 7 KS (PObj 999 []); SRet [7]].
Definition p_g (ro:list (slot*slot)) : prog := [main_ [SDecl 3 NS; SCall [3] 2 []]; g_ ro; unit_].
(** [routes(static -> *return)] says that it comes only behind the result: refused; [routes(static -> return)] is accepted *)
Theorem literal_both_depths : refused (p_g [(SlStatic, SlRet 1)]) /\ accepted_run (p_g [(SlStatic, SlRet 0)]).
Proof. split; [ref_|run_]. Qed.

(** an array of ints holds no reference: a static object of that type is at no place *)
Example int_array_bears_none : is_ref (TSt aint) = false. Proof. vm_compute. reflexivity. Qed.

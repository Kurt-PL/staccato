(** ExitIndirectExamples.v -- [Whole.indirect_prefix_soundness] on a programme with a loop, an exit from it and an invocation through a pointer
    of three candidates, one of which invokes through the same pointer:
      [a: loop { let r = f(p, q); r.0 = _; if _ { break.a; } p.0; } x.1 = _;]
    What the theorem asks holds, a run invokes a candidate and leaves the loop, and what uses the result after its object is gone is refused. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample Indirect Dispatcher DispatcherExample Whole.
Import ListNotations.
#[local] Existing Instance table0.
Definition main_x : fn := mkFn 1 [] None (Some [])
  [SObj 1 (TSt sN); SObj 2 (TSt sN); SDecl 3 mt; SRef 3 KM (PObj 1 []); SDecl 4 mt; SRef 4 KM (PObj 2 []);
   SLab 10 [SLoop [SDecl 5 mt; SCall [5] 9 [3; 4]; SSetk (PThru 5 [0]); SIf [SExit 10] []; SRead (PThru 3 [0])]; SExit never_lab];
   SSetk (PObj 1 [1])].
Definition P_ptr : prog := [main_x; first_; second_; again_].
Lemma ptr_wf : wf (lower P_ptr D_ok) 1 = true. Proof. vm_compute. reflexivity. Qed.
(** each body is judged on its own text; the dispatcher (9) is not judged *)
Lemma ptr_own : own_accepted P_ptr D_ok 1 no_dtor.
Proof. intros n I. vm_compute in I.
  repeat (destruct I as [<-|I]; [cbn [find_fn find fname P_ptr main_x first_ second_ again_ Nat.eqb]; try (apply by_frame; vm_compute; reflexivity); try (vm_compute; discriminate)|]).
  destruct I. Qed.
Lemma ptr_types : types_ok P_ptr D_ok.
Proof. intros t [<-|[]] name I. destruct (ok_types (pick_type [2;3;4] None) (or_introl eq_refl) name I) as (h & [F A N R C U]).
  exists h. constructor; try assumption. rewrite <- F. cbn [ptargets pick_type] in I. destruct I as [<-|[<-|[<-|[]]]]; vm_compute; reflexivity. Qed.
Theorem ptr_safe : forall fuel chs n,
  honest_tr (firstn n (tr_of (lower P_ptr D_ok) 1 fuel chs)) -> safe_tr (firstn n (tr_of (lower P_ptr D_ok) 1 fuel chs)).
Proof. intros fuel chs n. exact (indirect_prefix_soundness P_ptr D_ok 1 fuel chs n ptr_wf ptr_own ptr_types). Qed.
(** the first turn invokes the third candidate, which invokes the second through the pointer; the loop is then left, and [x] is stored into *)
#[local] Abbreviation t0 := (tr_of (lower P_ptr D_ok) 1 60 [1; 1; 1; 0; 0]).
Example ptr_runs : In (ETouch (6,[F 1])) t0 /\ forallb (fun e => match e with ERead _ => false | _ => true end) t0 = true /\ honest_tr t0.
Proof. split; [vm_compute; repeat (first [left; reflexivity|right])|]. split; [vm_compute; reflexivity|]. split; [|split].
  - apply Hname_ok. vm_compute. reflexivity.
  - apply Hlive_ok. vm_compute. reflexivity.
  - apply Hroot_ok. vm_compute. reflexivity. Qed.
(** refused: one argument is an object of an inner block, and the result may be it *)
Definition P_inner : prog := [mkFn 1 [] None (Some [])
  [SObj 1 (TSt sN); SDecl 3 mt; SRef 3 KM (PObj 1 []); SDecl 5 mt; SBlk [SObj 2 (TSt sN); SDecl 4 mt; SRef 4 KM (PObj 2 []); SCall [5] 9 [3; 4]]; SRead (PThru 5 [0])];
  first_; second_; again_].
Example inner_refused : wf (lower P_inner D_ok) 1 = true /\ check_module (lower P_inner D_ok) no_dtor 1 <> None.
Proof. split; vm_compute; [reflexivity|discriminate]. Qed.

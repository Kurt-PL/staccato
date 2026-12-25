(** ScopeExamples.v -- instances of the scope survivors. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Trace TraceSem Rule Check CallContract Wf UnfoldedFacts LoggedRun LifetimeCover.
From Staccato Require Import RuleExamples LiveTokens.
Import ListNotations.
From Staccato Require Import ScopeSurvivors LivenessExamples.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

(** the loop that begins with a declaration *)
Definition exLapDecl := [mkFn 1 [] None (Some []) [SObj 1 (TSt sN); SBlk [SDecl 2 (TRef KM sN); SLoop [SDecl 3 (TRef KM sN); SRef 2 KM (PObj 1 [])]]]].
(** instances: a loop, a recursive call, an early exit from a block, and a variable emptied early.  Each is checked at every step ([steps]:
    how many (step, frame, name) there are).  The form "every binding in scope is covered", without "that holds something", is false *)
Definition steps (L:ulog) : nat := fold_right (fun x n => fold_right (fun f k => length (names_of (snd f)) + k) 0 (efr x) + n) 0 L.
Definition sc (P:prog) (fuel:nat) (chs:list nat) := (wf P 1, scope_bad P 1 fuel chs, Nat.ltb 0 (steps (log_of (res_prog P) 1 fuel chs))).
Definition exRet := [main_ [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SCall [] 2 [2]; SRead (PThru 2 [0])];
                     mkFn 2 [(1, mN)] None None [SBlk [SDecl 3 mN; SCopy 3 1; SIf [SRead (PThru 3 [0])] []]; SRead (PThru 1 [0])]].
Definition exEmptied := P1 [SObj 1 N; SDecl 2 xN; SDecl 3 xN; SRef 2 KX (PObj 1 []); SCopy 3 2; SRead (PThru 3 [0])].
Example scope_lap_decl : (wf exLapDecl 1, scope_bad exLapDecl 1 40 [1;1;0], ok_u_b exLapDecl 1 40) = (true, None, true).
Proof. vm_compute. reflexivity. Qed.
Example scope_loop : sc exNextLap 40 [1;1;0] = (true, None, true). Proof. vm_compute. reflexivity. Qed.
Example scope_rec : sc exRec 12 [0;0;0;0;0] = (true, None, true). Proof. vm_compute. reflexivity. Qed.
Example scope_ret : sc exRet 20 [0] = (true, None, true). Proof. vm_compute. reflexivity. Qed.
Example scope_emptied : sc exEmptied 20 [] = (true, None, true). Proof. vm_compute. reflexivity. Qed.
Example scope_all_names_false :
  exists x, In x (log_of (res_prog exEmptied) 1 20 []) /\
    forallb (fun f => forallb (fun v => covered (facts_u (res_prog exEmptied) no_dtor 20 (match find_fn (res_prog exEmptied) 1 with Some m => m | None => main_ [] end))
                                               (HVar (fst f) v) (epos x)) (map fst (ev (snd f)))) (efr x) = false.
Proof.
  match goal with |- exists x, In x ?L /\ forallb (fun f => @?g x f) (efr x) = false =>
    destruct (find (fun x => negb (forallb (g x) (efr x))) L) as [x|] eqn:E end.
  - apply find_some in E as [I B]. exists x. split; [exact I|]. apply negb_true_iff in B. exact B.
  - vm_compute in E. discriminate E. Qed.


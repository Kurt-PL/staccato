(** NoPercentExamples.v -- instances of [NoPercent.no_percent_soundness]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace Honest.
From Staccato Require Import RuleExamples NonVacuity.

Import ListNotations.
From Staccato Require Import NoPercent.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

(* ====================== instances ====================== *)
(** [NonVacuity.good] makes no reference from `%`: accepted, and safe on every run, no hypothesis *)
Example good_no_percent : no_percent good = true. Proof. reflexivity. Qed.
Theorem good_all_runs : forall fuel chs, S2 (tr_of good 1 fuel chs) (xs_of good 1 fuel chs) /\ ~ Dangling good 1 fuel chs.
Proof. exact (no_percent_soundness good 1 good_no_percent good_wf good_accepted). Qed.
(** a loop, a store of a reference into a field and a load of it back, through a call: accepted, and the run does load *)
Definition busy : prog :=
  [main_ [SObj 3 N; SObj 1 N; SDecl 2 mT; SRef 2 KM (PObj 3 []);
          SLoop [SStore (PObj 1 [3]) 2; SDecl 4 mT; SLoad 4 (PObj 1 [3]); SRead (PThru 4 [0]); SDecl 5 mT; SCall [5] 2 [4]; SRead (PThru 5 [0])]];
   mkFn 2 [(1, mT)] (Some mT) None [SRet [1]]].
Example busy_no_percent : no_percent busy = true. Proof. reflexivity. Qed.
Example busy_wf : wf busy 1 = true. Proof. vm_compute. reflexivity. Qed.
Example busy_accepted : check_module busy no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.
Example busy_runs : length (flat_map (derefs (tr_of busy 1 40 [1;1;0])) (seq 0 (length (tr_of busy 1 40 [1;1;0])))) = 4.
Proof. vm_compute. reflexivity. Qed.
(** the check is not vacuous: a programme with [SMng] fails it *)
Example mng_is_percent : no_percent [main_ [SMng 1 KM 2]] = false. Proof. reflexivity. Qed.

(** StmtExamples.v -- statements on both sides of [Statements.soundness]: programmes that are accepted and have honest runs, and programmes that are refused
    and are [Unsafe].  All by computation.  (The two-sided pair of the plain rule is in NonVacuity.v.) *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest RuleExamples Statements NonVacuity TameRuns.
Import ListNotations.
From Staccato Require Import TableSample.
#[local] Existing Instance table0.

Definition mI := TRef KM sInt.
Definition dself : fn := mkFn 2 [(5,xN)] None None [SSetk (PThru 5 [0])].
Definition dleak : fn := mkFn 2 [(5,xN)] None (Some []) [SDecl 6 mN; SRef 6 KM (PThru 5 []); SGst 6].
Definition p_acc : prog := [main_ [SObj 1 N; SDecl 2 mN; SRef 2 KM (PObj 1 []); SAcc AR (PObj 1 []); SAcc AW (PObj 1 []); SRead (PThru 2 [0])]].
Definition p_accw : prog := [main_ [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SAcc AW (PObj 1 []); SRead (PThru 2 [0])]].
Definition p_accv : prog := [main_ [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SAcc AV (PObj 1 []); SRead (PThru 2 [0])]].
Definition p_cast : prog := [main_ [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 (TRef KR sSub); SUnm 2 1; SObj 8 N; SDecl 3 mN; SRef 3 KM (PObj 8 []); SRead (PThru 3 [0])]].
Definition p_dt : prog := [main_ [SObj 8 N; SBlk [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SCall [] 2 [2]]; SRead (PObj 8 [0])]; dself].
Definition p_dtb : prog := [main_ [SBlk [SObj 1 N; SDecl 2 xN; SRef 2 KX (PObj 1 []); SCall [] 2 [2]]; SDecl 7 mN; SGld 7; SRead (PThru 7 [0])]; dleak].
Definition p_st : prog := [main_ [SDecl 2 sNr; SRef 2 KS (PObj 999 []); SStore (PObj 1999 [4]) 2; SDecl 4 sNr; SLoad 4 (PObj 1999 [4]); SRead (PThru 4 [0])]].
(* the [$] field of a static object can be filled only from [%]: no [$] is made from an immortal object and no local one lives long enough *)
Definition p_stx : prog := [main_ [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 xN; SMng 2 KX 1; SStore (PObj 1999 [3]) 2; SDecl 3 mN; SRef 3 KM (PCell (PObj 1999 [3]) []); SRead (PThru 3 [0])]].
Definition p_stb : prog := [main_ [SBlk [SObj 1 N; SDecl 2 sNr; SRef 2 KS (PObj 1 []); SStore (PObj 1999 [4]) 2]; SDecl 4 sNr; SLoad 4 (PObj 1999 [4]); SRead (PThru 4 [0])]].
(* a struct result of two reference leaves: one variable per leaf on both sides ([SRet [8;9]], [SCall [5;6]]) *)
Definition sr_main : fn := main_ [SObj 1 N; SObj 2 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SDecl 4 mN; SRef 4 KM (PObj 2 []);
  SDecl 5 Dm; SDecl 6 mN; SCall [5;6] 2 [3;4]; SRead (PThru 5 [0]); SRead (PThru 6 [0])].
Definition p_sr : prog := [sr_main; mkFn 2 [(8,mN);(9,mN)] (Some Dm) None [SRet [8;9]]].
(* the second leaf refers to a local of the callee *)
Definition p_srb : prog := [sr_main; mkFn 2 [(8,mN);(9,mN)] (Some Dm) None [SObj 7 N; SDecl 4 mN; SRef 4 KM (PObj 7 []); SRet [8;4]]].
(* ====================== accepted: well formed, accepted, a run that goes to its end and is honest; safe by the theorem ====================== *)
Definition goes (P:prog) : Prop := fst (run P 1 40 []) <> None /\ honest P 1 40 [].
Ltac acc := split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [split; [vm_compute; discriminate|apply tame_honest; vm_compute; reflexivity]|]]];
  apply soundness; vm_compute; reflexivity.
Definition Accepted (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 = None /\ goes P /\ ~ Unsafe P 1.
(** a read and a write of a whole object beside a [&mut] reference into it *)
Theorem acc_good : Accepted p_acc. Proof. acc. Qed.
(** a [%] reference taken as a [%] reference to another type (no managed reference is made from it here: [prem_b] and [honest] are of the run) *)
Theorem cast_good : Accepted p_cast. Proof. acc. Qed.
(** a destructor run as a call: it writes through [self]; the object ends with its block *)
Theorem dtor_good : Accepted p_dt. Proof. acc. Qed.
(** a [&] put into a field of the static object that has a [$] field, and read back *)
Theorem static_good : Accepted p_st. Proof. acc. Qed.
(** the [$] field itself, filled from [%] and reborrowed through.  The run vouches for one reference, so [honest] is shown by its boolean form
    only ([Honest.honest_b], computed; there is no lemma from it to [honest]) *)
Theorem static_dollar_good : wf p_stx 1 = true /\ check_module p_stx no_dtor 1 = None /\ fst (run p_stx 1 40 []) <> None /\
  honest_b p_stx 1 40 [] = true /\ ~ Unsafe p_stx 1.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [vm_compute; reflexivity|].
  apply soundness; vm_compute; reflexivity. Qed.

(* ====================== refused, and [Unsafe] ====================== *)
Definition Refused (P:prog) : Prop := wf P 1 = true /\ check_module P no_dtor 1 <> None /\ Unsafe P 1.
Ltac dang n := split; [vm_compute; reflexivity|split; [vm_compute; discriminate|]];
  exists n, []; split; [apply tame_honest; vm_compute; reflexivity|right; vm_compute; reflexivity].
(** the destructor gives what [self] denotes to static storage, without a route *)
Theorem dtor_bad : Refused p_dtb. Proof. dang 40. Qed.
(** a reference to a local put into a [&] field of a static object *)
Theorem static_bad : Refused p_stb. Proof. dang 40. Qed.
(** a write ([AW]) or a transfer ([AV]) of the whole object while a [$] into it is still used: (S2) *)
Ltac s2 := split; [vm_compute; reflexivity|split; [vm_compute; discriminate|]];
  exists 40, []; split; [apply tame_honest; vm_compute; reflexivity|left; intro H];
  match goal with H : S2 ?tr ?X |- _ =>
    assert (L : live tr X 0 1) by (exists 2, 0; split; [lia|split; [vm_compute; lia|split; [left; vm_compute; auto|apply anc_refl]]]);
    destruct (H 0 1 (6, []) KWrite (6, []) []) as (u & r & E & _);
    [vm_compute; reflexivity|vm_compute; reflexivity|lia|exact L|vm_compute; auto|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|discriminate E] end.
Theorem accw_bad : Refused p_accw. Proof. s2. Qed.
Theorem accv_bad : Refused p_accv. Proof. s2. Qed.

(** a struct result of two reference leaves *)
Theorem leaves_good : Accepted p_sr. Proof. acc. Qed.
(** ... and one leaf of it that dangles: refused, and [Unsafe] *)
Theorem leaves_bad : Refused p_srb. Proof. dang 40. Qed.

(* ====================== refused only ====================== *)
(** the transfer out of a static object: refused; no unsafe run of this programme is claimed (the ban is what [module_below_inline] needs) *)
Example immortal_refused : wf gS_bad 1 = true /\ check_module gS_bad no_dtor 1 <> None.
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
(** a void subroutine returns the empty list; [wf] refuses it where the signature has a result *)
Lemma wf_refuses_no_result : forall P ti t, wf_stmt P ti (Some t) (SRet []) = false.
Proof. intros P ti t. cbn [wf_stmt]. unfold ret_tys, res_tys. destruct t as [|sn|k sn]; try reflexivity. destruct (refl_tys (TSt sn)); reflexivity. Qed.

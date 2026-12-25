(** Exclusions.v -- the exclusions of M.4.5.6, by example.  No definition of the model is changed: each case here is written in the present
    language.
    - field mutability: the IR writes the tribe that carries [mut] ([KM], [KX]) for a reference whose referent type holds a field with field
      mutability.  [wf] refuses the store through [KS]; the rule reads no [mut], so it judges both alike;
    - [trap]: an invocation of the handler; that it does not return is an initial part of a run ([Prefix.prefix_soundness]);
    - a permanent object that holds a reference before the execution: the root first stores it;
    - a part of an array as another type, through [%]: a load or a store of data as [SRSet] at any place; a managed reference to an element as
      one to an integer (runs of elements and other views: [RangeExamples]);
    - [express] that ends the construct it targets where it stands: the value goes to a binding declared outside the block.  The exits
      are the statements [SLab] and [SExit]; examples are in [ExitExamples].
    In the table, the struct [sN] stands for a struct whose fields have field mutability: field 0 an integer, field 3 a [&mut N], field 4 a [&N]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition root (b:list stmt) : prog := [mkFn 1 [] None (Some []) b].
Definition tN := TSt sN. Definition rN := TRef KR sN. Definition mN := TRef KM sN. Definition sNt := TRef KS sN.
Definition rI := TRef KR sInt. Definition nI := TRef KN sInt.
Definition judged (p:prog) : bool * option (nat*nat) := (wf p 1, check_module p no_dtor 1).
(** the run with the choices [c]: honest, the exclusive half of safety, stopped where a vouched place is not of its type *)
Definition ran (p:prog) (c:list nat) : bool * bool * bool :=
  let t := tr_of p 1 60 c in (honest_b p 1 60 c, S2_b t (vuses t), prem_b p 1 60 c).
Ltac safe_ := apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|apply honest_ok; vm_compute; reflexivity].

(* ====================== field mutability ====================== *)
(** what an access disturbs does not depend on [mut] *)
Example mut_blind : forall m, clash m KS = clash m KM /\ clash m KN = clash m KX. Proof. intros []; split; reflexivity. Qed.
(** [let r: &tally = &s; airside { r.v = 1; } let a = r.v;] *)
Definition fm (k:kd) : prog := root [SObj 1 tN; SDecl 2 (TRef k sN); SRef 2 k (PObj 1 []); SSetk (PThru 2 [0]); SRead (PThru 2 [0])].
(** written with [&] it is no programme of the model: the theorem is silent about it.  Written with [&mut] it is, and the rule judges both alike *)
Example fm_judged : (judged (fm KS), judged (fm KM)) = ((false, None), (true, None)). Proof. vm_compute. reflexivity. Qed.
Theorem fm_safe : safe_tr (firstn 60 (tr_of (fm KM) 1 60 [])). Proof. safe_. Qed.
(** a reference stored through the field: [let r = &s; let x = &t; airside { r.f = x; }] with [t] outliving [s], and with [t] ending first *)
Definition fm_put (k:kd) : prog := root [SObj 7 tN; SObj 1 tN; SDecl 2 (TRef k sN); SRef 2 k (PObj 1 []); SDecl 3 sNt; SRef 3 KS (PObj 7 []);
  SStore (PThru 2 [4]) 3; SDecl 4 sNt; SLoad 4 (PThru 2 [4]); SRead (PThru 4 [0])].
Example fm_put_judged : (judged (fm_put KS), judged (fm_put KM)) = ((false, None), (true, None)). Proof. vm_compute. reflexivity. Qed.
Theorem fm_put_safe : safe_tr (firstn 60 (tr_of (fm_put KM) 1 60 [])). Proof. safe_. Qed.
Definition fm_dangle : prog := root [SObj 1 tN; SDecl 2 mN; SRef 2 KM (PObj 1 []); SBlk [SObj 7 tN; SDecl 3 sNt; SRef 3 KS (PObj 7 []);
  SStore (PThru 2 [4]) 3]].
(** a [$mut] to the field while [r] is still used *)
Definition fm_excl : prog := root [SObj 1 tN; SDecl 2 mN; SRef 2 KM (PObj 1 []); SDecl 3 (TRef KX sInt); SRef 3 KX (PObj 1 [0]);
  SSetk (PThru 2 [0]); SSetk (PThru 3 [])].
Example fm_refused : (wf fm_dangle 1, wf fm_excl 1) = (true, true) /\ check_module fm_dangle no_dtor 1 <> None /\ check_module fm_excl no_dtor 1 <> None.
Proof. split; [vm_compute; reflexivity|split; vm_compute; discriminate]. Qed.

(** M.4.5.5 AS IT IS WRITTEN DOES NOT SUFFICE.
    [let r = &s; let e: $ui4 = airside { express (&s.v as %ui4) as $ui4 }; airside { r.v = 1; } let a = *e;]
    The reference [e] is unchecked and exclusive; [r] permits no store by its store permission.  With [r] written [&], the execution meets what
    M.4.5.5 asks of it and the conclusion of M.4.5.7 fails.  With [r] written [&mut], it is not vouched for. *)
Definition hole (k:kd) : prog := root [SObj 1 tN; SDecl 2 (TRef k sN); SRef 2 k (PObj 1 []); SDecl 4 rI; SUnm 4 2; SDecl 3 nI; SMng 3 KN 4;
  SSetk (PThru 2 [0]); SRead (PThru 3 [])].
Definition at0 : list nat := [4;1;0].
Example hole_ran : (judged (hole KS), ran (hole KS) at0) = ((false, None), (true, false, false))
                /\ (judged (hole KM), ran (hole KM) at0) = ((true, None), (false, false, false)).
Proof. vm_compute. split; reflexivity. Qed.
(** the same from the trace and the definitions: the run is honest and not safe *)
#[local] Abbreviation ht := (tr_of (hole KS) 1 60 at0).
Theorem hole_honest : honest_tr ht. Proof. apply honest_ok; vm_compute; reflexivity. Qed.
(** the store through [r], the event 4, overlaps the referent of [e], the reference of the event 3, which is used at the event 5 *)
Theorem hole_not_safe : ~ S2 ht (vuses ht).
Proof. intro H. destruct (H 3 4 (3, [Dr; F 0]) KWrite (6, [0]) [0]) as (u & r & Q & C); try (vm_compute; reflexivity).
  - exists 5, 3. split; [lia|]. split; [vm_compute; lia|]. split; [left; vm_compute; left; reflexivity|constructor].
  - vm_compute. left. reflexivity.
  - injection Q as <- <-. inversion C as [|a t b B]; subst. vm_compute in B. discriminate B. Qed.
(** and the other way round, [e] checked and [r] unchecked: [let e = $s.v; let r = airside { express (%s) as &tally }; airside { r.v = 1; }] *)
Definition hole2 (k:kd) : prog := root [SObj 1 tN; SDecl 4 rN; SBlk [SDecl 8 sNt; SRef 8 KS (PObj 1 []); SUnm 4 8]; SDecl 3 nI; SRef 3 KN (PObj 1 [0]);
  SDecl 2 (TRef k sN); SMng 2 k 4; SSetk (PThru 2 [0]); SRead (PThru 3 [])].
Example hole2_ran : ran (hole2 KS) [0] = (true, false, false) /\ ran (hole2 KM) [0] = (false, false, false)
  /\ (judged (hole2 KS), judged (hole2 KM)) = ((false, None), (true, None)).
Proof. vm_compute. repeat split. Qed.

(** what the chosen way asks more of: [let r = &s; let e: $ui4 = airside { express (&s.v as %ui4) as $ui4 }; let a = r.v; let b = *e;], no store.
    Written with [&mut] it is not vouched for; with [&], as M.4.5.5 reads, it is *)
Definition readonly (k:kd) : prog := root [SObj 1 tN; SDecl 2 (TRef k sN); SRef 2 k (PObj 1 []); SDecl 4 rI; SUnm 4 2; SDecl 3 nI; SMng 3 KN 4;
  SRead (PThru 2 [0]); SRead (PThru 3 [])].
Example readonly_ran : ran (readonly KM) at0 = (false, true, false) /\ ran (readonly KS) at0 = (true, true, false). Proof. vm_compute. split; reflexivity. Qed.

(** THE OTHER WAY, not taken: a store that only field mutability permits deemed one through [%].  In the model it is [SRSet] or [SRPut] by the
    address of the reference.  [hole] is then vouched for and safe, the store not being one of the conclusion; a reference that was stored so is,
    when loaded, made from [%] *)
Definition hole_u : prog := root [SObj 1 tN; SDecl 2 (TRef KS sN); SRef 2 KS (PObj 1 []); SDecl 4 rI; SUnm 4 2; SDecl 3 nI; SMng 3 KN 4;
  SDecl 5 rN; SUnm 5 2; SRSet 5 [0]; SRead (PThru 3 [])].
Example hole_u_ran : (judged hole_u, ran hole_u [4;1;0;0]) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.
Definition fm_put_u : prog := root [SObj 7 tN; SObj 1 tN; SDecl 2 (TRef KS sN); SRef 2 KS (PObj 1 []); SDecl 3 sNt; SRef 3 KS (PObj 7 []);
  SDecl 5 rN; SUnm 5 2; SRPut 5 [4] 3; SDecl 4 sNt; SLoad 4 (PThru 2 [4]); SRead (PThru 4 [0])].
Example fm_put_u_ran : (judged fm_put_u, ran fm_put_u [0]) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.

(* ====================== trap ====================== *)
(** the handler is a subroutine without parameters; [trap()] invokes it; what follows the invocation is never performed *)
Definition trapping (h b:list stmt) : prog := [mkFn 1 [] None (Some []) b; mkFn 2 [] None (Some []) h].
(** [static mut entered]: the handler stores into it *)
Definition h_ok : list stmt := [SSetk (PObj (stn 0) [0])].
Definition t_ok : prog := trapping h_ok [SObj 1 tN; SCall [] 2 []].
Example t_ok_judged : judged t_ok = (true, None). Proof. vm_compute. reflexivity. Qed.
(** the handler keeps a reference to its local in a permanent object *)
Definition t_bad : prog := trapping [SObj 5 tN; SDecl 6 sNt; SRef 6 KS (PObj 5 []); SStore (PObj (stn 0) [4]) 6] [SCall [] 2 []].
Example t_bad_refused : wf t_bad 1 = true /\ check_module t_bad no_dtor 1 <> None. Proof. split; vm_compute; [reflexivity|discriminate]. Qed.
(** an unchecked [$] to the permanent object, the trap, and behind it a use that no execution reaches.  The model performs the use, and its whole
    run is not vouched for; the part up to the end of the handler is, and is safe *)
Definition t_part : prog := trapping h_ok [SDecl 8 sNt; SRef 8 KS (PObj (stn 0) []); SDecl 4 rI; SUnm 4 8; SDecl 3 nI; SMng 3 KN 4;
  SRead (PThru 3 []); SCall [] 2 []; SRead (PThru 3 [])].
Definition atg : list nat := [3;1;0].
Example t_part_ran : (judged t_part, ran t_part atg) = ((true, None), (false, false, false)). Proof. vm_compute. reflexivity. Qed.
Theorem t_part_safe : safe_tr (firstn 6 (tr_of t_part 1 60 atg)). Proof. safe_. Qed.

(* ====================== a permanent object that holds a reference before the execution ====================== *)
(** [static b: tally; static a = holder.{ .f = &b };] then [let x = a.f; let n = x.v;] *)
Definition init_a : stmt := SBlk [SDecl 5 sNt; SRef 5 KS (PObj (stn 5) []); SStore (PObj (stn 0) [4]) 5].
Definition s_read : prog := root [init_a; SDecl 6 sNt; SLoad 6 (PObj (stn 0) [4]); SRead (PThru 6 [0])].
Example s_read_judged : judged s_read = (true, None). Proof. vm_compute. reflexivity. Qed.
Theorem s_read_safe : safe_tr (firstn 60 (tr_of s_read 1 60 [])). Proof. safe_. Qed.
Definition s_bad : prog := root [init_a; SBlk [SObj 7 tN; SDecl 6 sNt; SRef 6 KS (PObj 7 []); SStore (PObj (stn 0) [4]) 6]].
Example s_bad_refused : wf s_bad 1 = true /\ check_module s_bad no_dtor 1 <> None. Proof. split; vm_compute; [reflexivity|discriminate]. Qed.
(** an unchecked [$] to [b], then a store into [b] by name *)
Definition s_unv : prog := root [init_a; SDecl 6 sNt; SLoad 6 (PObj (stn 0) [4]); SDecl 4 rI; SUnm 4 6; SDecl 3 nI; SMng 3 KN 4;
  SSetk (PObj (stn 5) [0]); SRead (PThru 3 [])].
(** the object of [b] is the sixth permanent object, 7 *)
Example s_unv_ran : (judged s_unv, ran s_unv [8;1;0]) = ((true, None), (false, false, false)). Proof. vm_compute. reflexivity. Qed.

(* ====================== part of an array as another type, through [%] ====================== *)
Definition tA := TSt aint.
(** [let p = &a as %[ui4; n]; airside { *(p as %half) = 1; }] over two elements: two stores of data, at places that the run takes *)
Definition a_store : prog := root [SObj 1 tA; SDecl 8 (TRef KS aint); SRef 8 KS (PObj 1 []); SDecl 4 rI; SUnm 4 8; SRSet 4 [];
  SUnm 4 8; SRSet 4 []; SRead (PObj 1 [elf 1])].
Definition els : list nat := [4;1;9;4;1;11].
Example a_store_ran : (judged a_store, ran a_store els) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.
Theorem a_store_safe : safe_tr (firstn 60 (tr_of a_store 1 60 els)). Proof. safe_. Qed.
(** a managed reference to an element as another type *)
Definition a_elem : prog := root [SObj 1 tA; SDecl 8 (TRef KS aint); SRef 8 KS (PObj 1 []); SDecl 4 rI; SUnm 4 8; SDecl 3 (TRef KS sInt);
  SMng 3 KS 4; SRead (PThru 3 [])].
Example a_elem_ran : (judged a_elem, ran a_elem [4;1;9]) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.
(** a checked [$mut] to an element while a [&] to the array is used: refused *)
Definition a_bad : prog := root [SObj 1 tA; SDecl 8 (TRef KS aint); SRef 8 KS (PObj 1 []); SDecl 3 (TRef KX sInt); SRef 3 KX (PObj 1 [fE]);
  SRead (PThru 8 [fE]); SRead (PThru 3 [])].
Example a_bad_refused : wf a_bad 1 = true /\ check_module a_bad no_dtor 1 <> None. Proof. split; vm_compute; [reflexivity|discriminate]. Qed.
(** two runs of elements, each to an exclusive reference, both used: written as references to the whole array they are not vouched for.  Written
    with views they are ([RangeExamples.halves_safe]) *)
Definition a_split : prog := root [SObj 1 tA; SDecl 8 (TRef KS aint); SRef 8 KS (PObj 1 []); SDecl 4 (TRef KR aint); SUnm 4 8;
  SDecl 2 (TRef KX aint); SMng 2 KX 4; SDecl 3 (TRef KX aint); SMng 3 KX 4; SSetk (PThru 2 [fE]); SSetk (PThru 3 [fE])].
Example a_split_ran : (judged a_split, ran a_split [0;0;0]) = ((true, None), (false, false, false)). Proof. vm_compute. reflexivity. Qed.

(* ====================== an object as another struct type, where the table has no view of it: the run stops ([RangeExamples.pun_safe]) ====================== *)
Definition pun : prog := root [SObj 1 tN; SDecl 8 sNt; SRef 8 KS (PObj 1 []); SDecl 4 (TRef KR sSub); SUnm 4 8; SDecl 3 (TRef KS sSub);
  SMng 3 KS 4; SRead (PThru 3 [1])].
Example pun_stops : (judged pun, ran pun [0]) = ((true, None), (true, true, true)). Proof. vm_compute. reflexivity. Qed.

(* ====================== [express] that ends the construct it targets where it stands ====================== *)
(** [let w = { let x = &s; express x; }; let n = w.v;] *)
Definition ex_ok : prog := root [SObj 1 tN; SDecl 2 sNt; SBlk [SDecl 3 sNt; SRef 3 KS (PObj 1 []); SCopy 2 3]; SRead (PThru 2 [0])].
Example ex_ok_judged : judged ex_ok = (true, None). Proof. vm_compute. reflexivity. Qed.
Theorem ex_ok_safe : safe_tr (firstn 60 (tr_of ex_ok 1 60 [])). Proof. safe_. Qed.
(** [let w = { let t = tally.{..}; express &t; };] *)
Definition ex_bad : prog := root [SDecl 2 sNt; SBlk [SObj 4 tN; SDecl 3 sNt; SRef 3 KS (PObj 4 []); SCopy 2 3]; SRead (PThru 2 [0])].
Example ex_bad_refused : wf ex_bad 1 = true /\ check_module ex_bad no_dtor 1 <> None. Proof. split; vm_compute; [reflexivity|discriminate]. Qed.
(** an unchecked reference to a local of the block, expressed out of it *)
Definition ex_unv : prog := root [SDecl 2 nI; SBlk [SObj 4 tN; SDecl 8 sNt; SRef 8 KS (PObj 4 []); SDecl 5 rI; SUnm 5 8; SDecl 3 nI; SMng 3 KN 5;
  SCopy 2 3]; SRead (PThru 2 [])].
Example ex_unv_ran : (judged ex_unv, (honest_b ex_unv 1 60 [4;1;0], dang_b ex_unv 1 60 [4;1;0])) = ((true, None), (false, true)).
Proof. vm_compute. reflexivity. Qed.

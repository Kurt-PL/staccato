(** StayExamples.v -- objects that are never destroyed ([Rule.gets_out], [Rule.stay_mark]): a scope that no way leaves does not end, so a holder that is
    declared before an object of that scope may keep a reference to it.  Each verdict by subroutine and unfolded. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest Prefix Prep TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition N := TSt sN. Definition mN := TRef KM sN.
Definition ok (o:option (nat*nat)) : bool := match o with None => true | Some _ => false end.
Definition root (b:list stmt) : fn := mkFn 1 [] None (Some []) b.
Definition judged (P:prog) : bool * bool * bool := (wf P 1, ok (check_module P no_dtor 1), ok (check_inline P no_dtor 1)).
(** Kurt's [loop], which its exits alone leave: the label [l] round it is that of [break] *)
Definition loop_ (l:nat) (b:list stmt) : stmt := SLab l [SLoop b; SExit never_lab].
Definition when (b:list stmt) : stmt := SIf b [].
(** [let v1 = _; let v3 = &mut v1; let v5 = _;] and [v3 = &mut v5;] *)
Definition start : list stmt := [SObj 1 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SObj 5 N].
Definition take : stmt := SRef 3 KM (PObj 5 []).
(** two objects that point at each other *)
Definition knot : list stmt := [SObj 1 N; SObj 5 N; SDecl 2 mN; SRef 2 KM (PObj 5 []); SStore (PObj 1 [3]) 2; SDecl 4 mN; SRef 4 KM (PObj 1 []); SStore (PObj 5 [3]) 4].
(** what is behind the parameter may come to depend on what is behind it *)
Definition all_ := list_prod [SlP 9 0; SlP 9 1; SlP 9 2] [SlP 9 0; SlP 9 1; SlP 9 2].
(** a callee that puts a reference to an object of its own behind its parameter, then goes on as [b] *)
Definition lends (b:list stmt) : fn := mkFn 2 [(9, mN)] None (Some all_) ([SObj 7 N; SDecl 8 mN; SRef 8 KM (PObj 7 []); SStore (PThru 9 [3]) 8] ++ b).
Definition calls (b after:list stmt) : prog := [root ([SObj 1 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SCall [] 2 [3]] ++ after); lends b].

Example stays : map judged [
  [root (start ++ [loop_ 10 [take]])]; [root (knot ++ [loop_ 10 []])];
  (* a [continue] leaves no scope of [v5]; every branch may be endless *)
  [root (start ++ [loop_ 10 [SLab 11 [when [take; SExit 11]; SRead (PThru 3 [0])]]])]; [root (start ++ [take; SIf [loop_ 10 []] [loop_ 11 []]])];
  (* the callee never returns, whatever its caller says behind the invocation *)
  calls [loop_ 10 []] []; calls [loop_ 10 []] [SRead (PThru 3 [0])]] = repeat (true, true, true) 6.
Proof. vm_compute. reflexivity. Qed.
Example leaves : map judged [
  [root (start ++ [take])]; [root knot];
  (* a [break], a [return], or an exit of an outer label leaves the scope of [v5] *)
  [root (start ++ [loop_ 10 [take; when [SExit 10]]])]; [root (start ++ [loop_ 10 [take; when [SRet []]]])];
  [root ([SObj 1 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); SLab 12 [SObj 5 N; loop_ 10 [take; when [SExit 12]]]])];
  (* the scope of an object declared in the lap ends with the lap *)
  [root [SObj 1 N; SDecl 3 mN; SRef 3 KM (PObj 1 []); loop_ 10 [SObj 5 N; take]]];
  calls [when [loop_ 10 []]] []] = repeat (true, false, false) 7.
Proof. vm_compute. reflexivity. Qed.

(** a subroutine [halt] that returns [!]: no programme point follows its invocation (§2.4), so [SExit never_lab] stands behind it, as behind a [loop].
    [spin]: its body comes to no end; [ends]: in the model it comes to its end, and the run stops at the exit behind the invocation *)
Definition halt : list stmt := [SCall [] 4 []; SExit never_lab].
Definition spin : list stmt := [SObj 40 N; SLoop [SSetk (PObj 40 [0])]; SExit never_lab].
Definition ends : list stmt := [SObj 40 N; SLoop [SSetk (PObj 40 [0])]].
(** the destructor of the type of [v5], and its invocation at the end of the scope *)
Definition dtor : fn := mkFn 9 [(20, TRef KX sN)] None (Some []) [SSetk (PThru 20 [0])].
Definition drop5 : stmt := SBlk [SDecl 6 (TRef KX sN); SRef 6 KX (PObj 5 []); SCall [] 9 [6]].
Definition with_halt (h b:list stmt) : prog := [root (start ++ [take] ++ b); mkFn 4 [] None (Some []) h; dtor].
Example halts : flat_map (fun h => map (fun b => judged (with_halt h b)) [
  halt; [SIf halt halt]]) [spin; ends] = repeat (true, true, true) 4.
Proof. vm_compute. reflexivity. Qed.
(** with a destructor on the type of [v5]: its invocation at the end of the scope is reached by no way, and [prep] drops it *)
Example halts_dtor : flat_map (fun h => map (fun b => judged (prep (with_halt h b))) [
  halt ++ [drop5]; [SIf halt halt; drop5]]) [spin; ends] = repeat (true, true, true) 4.
Proof. vm_compute. reflexivity. Qed.
(** the invocation stands in one branch only: the scope ends on the other way *)
Example may_halt : flat_map (fun h => map (fun b => judged (with_halt h b)) [
  [SIf halt []]; [SIf [] halt]; [SIf halt []; drop5]; [SIf [] halt; drop5]]) [spin; ends] = repeat (true, false, false) 8.
Proof. vm_compute. reflexivity. Qed.
Example may_halt_prepared : flat_map (fun h => map (fun b => judged (prep (with_halt h b))) [
  [SIf halt []]; [SIf [] halt]; [SIf halt []; drop5]; [SIf [] halt; drop5]]) [spin; ends] = repeat (true, false, false) 8.
Proof. vm_compute. reflexivity. Qed.
(** the invoked body comes to its end in the run, which stops behind the invocation; every initial part is safe *)
Definition halted : prog := with_halt ends halt.
Theorem halted_safe : forall fuel chs n, honest_tr (firstn n (tr_of halted 1 fuel chs)) -> safe_tr (firstn n (tr_of halted 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.

(** the first is safe, however long it runs *)
Definition endless : prog := [root (start ++ [loop_ 10 [take; SSetk (PThru 3 [0])]])].
Theorem endless_safe : forall fuel chs n, honest_tr (firstn n (tr_of endless 1 fuel chs)) -> safe_tr (firstn n (tr_of endless 1 fuel chs)).
Proof. intros. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|assumption]. Qed.
Example endless_runs : (match fst (run endless 1 9 [1;1;1;1;1;1;1;1;1;1;1;1]) with None => true | Some _ => false end,
  Nat.ltb 6 (length (tr_of endless 1 9 [1;1;1;1;1;1;1;1;1;1;1;1]))) = (true, true).
Proof. vm_compute. reflexivity. Qed.

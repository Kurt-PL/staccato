(** FillExamples.v -- a managed reference loaded from a cell that was last filled with bytes ([Fill.filled_accepted]).
      [let x: node; let y: node;  airside { <write the address of y, as an integer, into the bytes of x.next> }  let r = x.next;  r.v;]
    where [next] is a [&node].  The load yields a reference that nothing in the programme made: an unchecked one, made at the load, to whatever the address
    designates.  Written alone the run stops at the load; with the call before it, which is accepted wherever the programme is, the run goes on with a
    reference to any object of its type that lives.  Where that object lives on, the run is vouched for, and it is safe. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample InstanceWritten Fill.
Import ListNotations.
#[local] Existing Instance table0.
(** the call: it puts into some cell that holds a [&node] a reference made from [%] to some object of that type, or does nothing.  [k], [f]: the kind of the
    reference, and the field of the node that holds one *)
Definition put_some (k:kd) (f:nat) : fn := mkFn 90 [] None (Some [])
  [SIf [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 (TRef KR sN); SUnm 2 1; SDecl 3 (TRef k sN); SMng 3 k 2; SDecl 4 (TRef KR sN); SUnm 4 1; SRPut 4 [f] 3; SKill 3] []].
Definition main_ (k:kd) (f:nat) (last:list stmt) : fn := mkFn' 1 [] None (Some [])
  ([SCall [] 90 []; SObj 5 (TSt sN); SObj 6 (TSt sN); SDecl 7 (TRef KX sN); SRef 7 KX (PObj 5 []); SDecl 8 (TRef KR sN); SUnm 8 7;
    SDecl 9 (TRef KR sInt); SUnm 9 8; SRSet 9 []; SDecl 10 (TRef k sN); SLoad 10 (PObj 5 [f])] ++ last) true.
Definition w_ (n:nat) (s:stmt) : list nat := match n, s with 1, SLoad _ _ => [90] | _, _ => [] end.
Section One.
Variables (k:kd) (f:nat) (last:list stmt).
Definition P_ : prog := [main_ k f last; put_some k f].
Definition F_ : prog := filled w_ P_.
End One.
Lemma accepted_by : forall k f last,
  forallb (fun g => own_b g && forallb (calls_ok (P_ k f last)) (body g) && match check_frame (P_ k f last) no_dtor false (Nat.eqb (fname g) 1) g with None => true | _ => false end) (P_ k f last) = true ->
  forallb (fun n => match find_fn (P_ k f last) n with Some _ => true | None => false end) (reachable (F_ k f last) 1) = true -> check_module (F_ k f last) no_dtor 1 = None.
Proof. intros k f last C R. apply filled_accepted; [|exact R]. intros g I. rewrite forallb_forall in C. specialize (C g I). apply andb_prop in C as [C A]. apply andb_prop in C as [O K].
  split; [|apply (proj1 (check_frame_spec _ _ _ _ _)); destruct (check_frame (P_ k f last) no_dtor false (Nat.eqb (fname g) 1) g); [discriminate A|reflexivity]].
  split; [exact O|]. split; [exact K|]. split; [destruct I as [<-|[<-|[]]]; [left; exists 90, (put_some k f); eexists; split; [reflexivity|split; reflexivity]|right; intros []; reflexivity]|].
  intros s u J. exists (put_some k f). assert (E : u = 90) by (destruct I as [<-|[<-|[]]]; destruct s; cbn in J; try (destruct J; fail); destruct J as [J|[]]; symmetry; exact J). subst u. repeat split. Qed.
Definition read_ : list stmt := [SRead (PThru 10 [0])].
Theorem list_accepted : check_module (F_ KS 4 read_) no_dtor 1 = None. Proof. apply accepted_by; vm_compute; reflexivity. Qed.
Theorem list_safe : forall fuel chs n, honest_tr (firstn n (tr_of (F_ KS 4 read_) 1 fuel chs)) -> safe_tr (firstn n (tr_of (F_ KS 4 read_) 1 fuel chs)).
Proof. intros fuel chs n. apply prefix_soundness; [vm_compute; reflexivity|exact list_accepted]. Qed.
(** the address of [y] (the object 4 of the run) in the bytes of [x] (the object 3): the load yields a reference of its own, the run goes to its end and is vouched
    for; without the call it stops at the load *)
Definition to_y : list nat := [1; 0; 4; 1; 4; 0; 0; 5; 0; 4; 0].
Example goes_on : honest_b (F_ KS 4 read_) 1 60 to_y = true /\ fst (run (F_ KS 4 read_) 1 60 to_y) <> None /\ In (EAdopt (23,[0]) TS (8,[]) (6,[F 4])) (tr_of (F_ KS 4 read_) 1 60 to_y) /\
  In (ERead (11,[Dr;F 0])) (tr_of (F_ KS 4 read_) 1 60 to_y) /\ fst (run (P_ KS 4 read_) 1 60 to_y) = None.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [vm_compute; repeat (first [left; reflexivity|right])|]. split; [vm_compute; repeat (first [left; reflexivity|right])|]. vm_compute. reflexivity. Qed.
(** the reference in the cell is read on the way to what it designates, [x.next.v]: no variable takes it *)
Definition P_on : prog := [mkFn' 1 [] None (Some []) ([SCall [] 90 []; SObj 5 (TSt sN); SObj 6 (TSt sN); SDecl 7 (TRef KX sN); SRef 7 KX (PObj 5 []); SDecl 8 (TRef KR sN); SUnm 8 7; SRead (PCell (PObj 5 [4]) [0])]) true; put_some KS 4].
Definition w_on (n:nat) (s:stmt) : list nat := match n, s with 1, SRead _ => [90] | _, _ => [] end.
Definition to_z : list nat := [1; 0; 0; 0; 5; 0; 4; 0].
Example on_the_way : check_module (filled w_on P_on) no_dtor 1 = None /\ honest_b (filled w_on P_on) 1 60 to_z = true /\ fst (run (filled w_on P_on) 1 60 to_z) <> None /\ fst (run P_on 1 60 to_z) = None.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity]. Qed.
(** the same for a [$mut]: the load transfers it out of the cell *)
Definition sB := 5.
Definition put_excl : fn := mkFn 90 [] None (Some [])
  [SIf [SDecl 1 (TRef KR sN); SRaw 1 sN; SDecl 2 (TRef KR sN); SUnm 2 1; SDecl 3 (TRef KX sN); SMng 3 KX 2; SDecl 4 (TRef KR sB); SUnm 4 1; SRPut 4 [3] 3; SKill 3] []].
Definition P_ex : prog := [mkFn' 1 [] None (Some []) [SCall [] 90 []; SObj 5 (TSt sB); SObj 6 (TSt sN); SDecl 7 (TRef KX sB); SRef 7 KX (PObj 5 []); SDecl 8 (TRef KR sB); SUnm 8 7; SKill 7;
    SDecl 10 (TRef KX sN); SLoad 10 (PObj 5 [3]); SSetk (PThru 10 [0])] true; put_excl].
Example excl_runs : check_module (filled w_ P_ex) no_dtor 1 = None /\ let c := to_z in honest_b (filled w_ P_ex) 1 60 c = true /\ fst (run (filled w_ P_ex) 1 60 c) <> None.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
(** a table of registers: a [&mut] made of the bytes of a cell, and a store through it *)
Definition store_ : list stmt := [SSetk (PThru 10 [0])].
Theorem table_accepted : check_module (F_ KM 3 store_) no_dtor 1 = None. Proof. apply accepted_by; vm_compute; reflexivity. Qed.
Example table_runs : let c := [1; 0; 4; 1; 3; 0; 0; 5; 0; 4; 0] in honest_b (F_ KM 3 store_) 1 60 c = true /\ fst (run (F_ KM 3 store_) 1 60 c) <> None.
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
(** the address of an object that has ended when the reference is used: the run is not vouched for *)
Definition P_end : prog := [mkFn' 1 [] None (Some []) [SCall [] 90 []; SObj 5 (TSt sN); SDecl 10 (TRef KS sN); SBlk [SObj 6 (TSt sN); SLoad 10 (PObj 5 [4])]; SRead (PThru 10 [0])] true; put_some KS 4].
Example ended : check_module (filled w_ P_end) no_dtor 1 = None /\ let c := [1; 0; 0; 5; 0; 4; 0] in existsb (fun e => match e with EAdopt _ TS (8,[]) _ => true | _ => false end) (tr_of (filled w_ P_end) 1 60 c) = true /\ honest_b (filled w_ P_end) 1 60 c = false.
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

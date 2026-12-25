(** InstanceRaw.v -- generic bodies that move a value of type [T] through [%] (swap, the push and pop of a raw vec), at T = the struct of two [$N] (struct 9).
    The instances are accepted by the theorems (premise computed), and a whole programme that calls them is safe.  Table and constituents of
    InstanceGroups: N = 5, the generic box 6 {1: $N}, the box 8 {1: 9}; the constituents of a value of type [T] named [v] are [2v], [2v+1], of
    any other name [2v]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf ModuleInline FactMaps InstanceFrame CallContract Trace TraceSem Honest Statements InstanceAccept InstancePrograms InstanceDecide
  InstanceGroups.
Import ListNotations.
#[local] Existing Instance InstanceGroups.tbl.

Definition R6 := TRef KR 6.  Definition R8 := TRef KR 8.
Definition nor : option (list (slot*slot)) := Some [].

(** [fn swap[T](a:%Box[T], b:%Box[T])] *)
Definition swp : fn := mkFn 1 [(1, R6); (3, R6)] None nor
  [SDecl 4 X; SRTake 4 KX 1 [1]; SDecl 5 X; SRTake 5 KX 3 [1]; SRPut 1 [1] 5; SKill 5; SRPut 3 [1] 4; SKill 4].
Definition swp' : fn := mkFn 1 [(2, R8); (6, R8)] None nor
  [SDecl 8 X; SDecl 9 X; SRTake 8 KX 2 [1;1]; SRTake 9 KX 2 [1;2]; SDecl 10 X; SDecl 11 X; SRTake 10 KX 6 [1;1]; SRTake 11 KX 6 [1;2];
   SRPut 2 [1;1] 10; SRPut 2 [1;2] 11; SKill 10; SKill 11; SRPut 6 [1;1] 8; SRPut 6 [1;2] 9; SKill 8; SKill 9].
(** [fn push[T](v:%Box[T], x:T)] *)
Definition psh : fn := mkFn 2 [(1, R6); (4, X)] None nor [SRPut 1 [1] 4; SKill 4].
Definition psh' : fn := mkFn 2 [(2, R8); (8, X); (9, X)] None nor [SRPut 2 [1;1] 8; SRPut 2 [1;2] 9; SKill 8; SKill 9].
(** [fn pop[T](v:%Box[T]) -> T] *)
Definition pop : fn := mkFn 3 [(1, R6)] (Some X) nor [SDecl 5 X; SRTake 5 KX 1 [1]; SRet [5]; SKill 5].
Definition pop' : fn := mkFn 3 [(2, R8)] (Some (TSt 9)) nor
  [SDecl 10 X; SDecl 11 X; SRTake 10 KX 2 [1;1]; SRTake 11 KX 2 [1;2]; SRet [10;11]; SKill 10; SKill 11].

Lemma swp_ok : frame_ok [swp] (fun _ => false) false false swp. Proof. apply by_check. vm_compute. reflexivity. Qed.
Lemma psh_ok : frame_ok [psh] (fun _ => false) false false psh. Proof. apply by_check. vm_compute. reflexivity. Qed.
Lemma pop_ok : frame_ok [pop] (fun _ => false) false false pop. Proof. apply by_check. vm_compute. reflexivity. Qed.
Ltac inst := apply instance_of_b_sound; [exact vs_mv|exact vs_nodup|]; vm_once.
Lemma swp_instance : instance_of vs mv [swp] [swp'] swp swp'. Proof. inst. Qed.
Lemma psh_instance : instance_of vs mv [psh] [psh'] psh psh'. Proof. inst. Qed.
Lemma pop_instance : instance_of vs mv [pop] [pop'] pop pop'. Proof. inst. Qed.
Theorem swap_accepted : frame_ok [swp'] (fun _ => false) false false swp'.
Proof. exact (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) swp_instance swp_ok). Qed.
Theorem push_accepted : frame_ok [psh'] (fun _ => false) false false psh'.
Proof. exact (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) psh_instance psh_ok). Qed.
Theorem pop_accepted : frame_ok [pop'] (fun _ => false) false false pop'.
Proof. exact (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) pop_instance pop_ok). Qed.

(** a concrete caller: two boxes, each holding two [$N]; their contents swapped through [%]; then popped from one and pushed back; the two [$]
    that come out are used *)
Definition fill (o n0 n1 x0 x1:nat) : list stmt :=
  [SDecl x0 X; SRef x0 KX (PObj n0 []); SStore (PObj o [1;1]) x0; SKill x0; SDecl x1 X; SRef x1 KX (PObj n1 []); SStore (PObj o [1;2]) x1; SKill x1].
Definition root : fn := mkFn' 0 [] None (Some [])
  ([SObj 1 (TSt 5); SObj 2 (TSt 5); SObj 3 (TSt 5); SObj 4 (TSt 5); SObj 5 (TSt 8); SObj 6 (TSt 8)]
   ++ fill 5 1 2 20 21 ++ fill 6 3 4 22 23 ++
   [SDecl 30 (TRef KX 8); SRef 30 KX (PObj 5 []); SDecl 31 R8; SUnm 31 30; SDecl 32 (TRef KX 8); SRef 32 KX (PObj 6 []); SDecl 33 R8; SUnm 33 32;
    SCall [] 1 [31;33]; SDecl 40 (TSt 9); SDecl 41 X; SCall [40;41] 3 [31]; SSetk (PThru 40 [0]); SCall [] 2 [31;40;41]; SKill 40; SKill 41;
    SDecl 42 (TSt 9); SDecl 43 X; SCall [42;43] 3 [33]; SSetk (PThru 42 [0]); SSetk (PThru 43 [0])]) true.
Definition Pr : prog := [swp'; psh'; pop'; root].

Lemma covered_by : forall Q g0 g', frame_ok [g0] (fun _ => false) false false g0 -> instance_of vs mv [g0] Q g0 g' -> covered_fn Q false g'.
Proof. intros Q g0 g' F I. right. left. split; [reflexivity|]. exists vs, mv, [g0], g0.
  split; [exact vs_mv|]. split; [exact vs_nodup|]. split; [exact vs_ne|]. split; [exact I|exact F]. Qed.
Lemma as_it_stands : forall Q r h, check_frame Q no_dtor false r h = None -> covered_fn Q r h.
Proof. intros Q r h C. left. exact (proj1 (check_frame_spec _ _ _ _ _) C). Qed.
Lemma Pr_covered : all_covered Pr 0.
Proof. intros n I. assert (R : reachable (res_prog Pr) 0 = [0; 1; 3; 2]) by (vm_compute; reflexivity). rewrite R in I.
  assert (E1 : find_fn (res_prog Pr) 1 = Some swp') by (vm_compute; reflexivity).
  assert (E2 : find_fn (res_prog Pr) 2 = Some psh') by (vm_compute; reflexivity).
  assert (E3 : find_fn (res_prog Pr) 3 = Some pop') by (vm_compute; reflexivity).
  destruct I as [<-|[<-|[<-|[<-|[]]]]].
  - exists (resolve_fn root). split; [vm_compute; reflexivity|]. apply as_it_stands. vm_compute. reflexivity.
  - exists swp'. split; [exact E1|]. eapply covered_by; [exact swp_ok|inst].
  - exists pop'. split; [exact E3|]. eapply covered_by; [exact pop_ok|inst].
  - exists psh'. split; [exact E2|]. eapply covered_by; [exact psh_ok|inst]. Qed.
Lemma Pr_wf : wf Pr 0 = true. Proof. vm_compute. reflexivity. Qed.
Theorem Pr_safe : ~ Unsafe Pr 0.
Proof. apply instances_sound; [exact Pr_wf|exact Pr_covered]. Qed.
(** the statement is not empty: the run of the programme is honest, and keeps every [$] *)
Example Pr_runs : honest_b Pr 0 80 [] = true /\ S2_b (tr_of Pr 0 80 []) (xs_of Pr 0 80 []) = true /\ length (tr_of Pr 0 80 []) <> 0.
Proof. split; [vm_cast_no_check (eq_refl true)|split; [vm_cast_no_check (eq_refl true)|vm_compute; discriminate]]. Qed.

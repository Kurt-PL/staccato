(** SelfTetherExamples.v -- an object that holds a reference tethered to itself.  Where the referenced part has a destructor of its own,
    destroying it makes [$mut] on it, which disturbs the reference that the object still holds: refused.  Where no destructor runs on the
    referenced part, nothing is done to it before the whole object ends: accepted.  The destructors are written as calls (MAP.md). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check Wf CallContract Sem Trace TraceSem Honest.
Import ListNotations.
(* noisy = 0 {0:int}; guard = 5 {0:&noisy}; pair = 6 {1: guard, 2: noisy}, declared in that order; xguard = 7 {0:$mut noisy}; xpair = 8 *)
Definition raw (s f:nat) : option ty :=
  match s, f with
  | 0, 0 => Some TInt | 5, 0 => Some (TRef KS 0) | 6, 1 => Some (TSt 5) | 6, 2 => Some (TSt 0)
  | 7, 0 => Some (TRef KX 0) | 8, 1 => Some (TSt 7) | 8, 2 => Some (TSt 0) | _, _ => None end.
Lemma raw_big : forall s f, 3 <= f -> raw s f = None.
Proof. intros s f H. unfold raw. do 3 (destruct f as [|f]; [lia|]). do 9 (destruct s as [|s]; try reflexivity). Qed.
Definition names (s:nat) : list nat := [0;1;2;fE].
Definition rank (s:nat) : nat := s.
Definition T0 : Table.
Proof. refine {| tfield := raw; tnames := names; trank := rank; tstat := fun _ => TInt; tlay := no_layout |}.
  - intros s f t H. destruct (le_lt_dec 3 f) as [F|F]; [rewrite (raw_big s f F) in H; discriminate|].
    destruct f as [|[|[|]]]; try lia; cbn [is_elf]; unfold is_elf, fE; cbn; auto.
  - intros s f H. assert (9 <= f). { unfold is_elf, fE in H. apply andb_prop in H as [H _]. apply Nat.leb_le in H. exact H. }
    rewrite (raw_big s f), (raw_big s fE); auto; unfold fE; lia.
  - intros s f c H. destruct (le_lt_dec 3 f) as [F|F]; [rewrite (raw_big s f F) in H; discriminate|].
    unfold rank. unfold raw in H. do 9 (destruct s as [|s]; [destruct f as [|[|[|]]]; try discriminate; injection H as <-; lia|]).
    destruct f as [|[|[|]]]; discriminate.
  - reflexivity.
  - intros f. destruct (le_lt_dec 3 f) as [F|F]; [apply raw_big; exact F|]. destruct f as [|[|[|]]]; try reflexivity; lia.
Defined.

(* the destructors *)
Definition noisy_drop := mkFn 2 [(1, TRef KX 0)] None None [SRead (PThru 1 [0])].
Definition guard_drop (g:nat) (k:kd) := mkFn 3 [(2, TRef KX g)] None None [SBlk [SDecl 3 (TRef k 0); SLoad 3 (PThru 2 [0]); SRead (PThru 3 [0])]].
Definition guard_dropx := mkFn 3 [(2, TRef KX 7)] None None [SRead (PCell (PThru 2 [0]) [])].
Definition drop_noisy := SBlk [SDecl 20 (TRef KX 0); SRef 20 KX (PObj 11 [2]); SCall [] 2 [20]].
Definition drop_guard (g:nat) := SBlk [SDecl 21 (TRef KX g); SRef 21 KX (PObj 11 [1]); SCall [] 3 [21]].
(* let d: noisy; let mut s: pair = { b: { r: &d }, a: noisy };  s.b.r = &s.a;  <end of scope> *)
Definition main (pair guard:nat) (k:kd) (drops:block) :=
  mkFn 1 [] None None
    ([SObj 10 (TSt 0); SObj 11 (TSt pair);
      SBlk [SDecl 12 (TRef k 0); SRef 12 k (PObj 10 []); SStore (PObj 11 [1;0]) 12];
      SBlk [SDecl 13 (TRef k 0); SRef 13 k (PObj 11 [2]); SStore (PObj 11 [1;0]) 13]] ++ drops).
Definition prog_ (pair guard:nat) (k:kd) (drops:block) : prog := [main pair guard k drops; noisy_drop; if kd_eqb k KX then guard_dropx else guard_drop guard k].
Definition V P := (@wf T0 P 1, @check_module T0 P no_dtor 1).
(* a (declared last) has a destructor: a first, then b *)
Example own_first : V (prog_ 6 5 KS [drop_noisy; drop_guard 5]) = (true, Some (1, 2)). Proof. vm_compute. reflexivity. Qed.
Example own_last : V (prog_ 6 5 KS [drop_guard 5; drop_noisy]) = (true, Some (1, 2)). Proof. vm_compute. reflexivity. Qed.
Example own_excl : V (prog_ 8 7 KX [drop_noisy; drop_guard 7]) = (true, Some (1, 2)). Proof. vm_compute. reflexivity. Qed.
Example harmless : V (prog_ 6 5 KS [drop_guard 5]) = (true, None). Proof. vm_compute. reflexivity. Qed.
Example harmless_excl : V (prog_ 8 7 KX [drop_guard 7]) = (true, None). Proof. vm_compute. reflexivity. Qed.
Example no_destructor : V (prog_ 6 5 KS []) = (true, None). Proof. vm_compute. reflexivity. Qed.

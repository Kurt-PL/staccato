(** InstanceExample.v -- [instance_of] has instances: a vec-like [push] (a store of x through the box parameter, x emptied) at T = a struct of two [$], the instance
    accepted by [instance_frame_ok] from the generic body.  Its own small table: N = 5 {0: int}, the generic box 6 {1: $N}, T's struct 9
    {1: $N, 2: $N}, the instance's box 8 {1: 9}. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check Wf ModuleInline FactMaps CrossEdges CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk CallContract Sem Trace TraceSem Honest Statements NoPercent InstanceAccept InstanceDecide InstancePrograms.
Import ListNotations.

Definition fld (s f:nat) : option ty :=
  match s, f with
  | 5, 0 => Some TInt | 6, 1 => Some (TRef KX 5) | 8, 1 => Some (TSt 9) | 9, 1 => Some (TRef KX 5) | 9, 2 => Some (TRef KX 5)
  | _, _ => None end.
Lemma fld_cases : forall s f t, fld s f = Some t ->
  (s,f,t) = (5,0,TInt) \/ (s,f,t) = (6,1,TRef KX 5) \/ (s,f,t) = (8,1,TSt 9) \/ (s,f,t) = (9,1,TRef KX 5) \/ (s,f,t) = (9,2,TRef KX 5).
Proof. intros s f t H. unfold fld in H.
  do 10 (destruct s as [|s]; [do 3 (destruct f as [|f]; [try discriminate H; injection H as <-; auto 10|]); discriminate H|]). discriminate H. Qed.
Definition nms (s:nat) : list nat := [0;1;2].
Definition rnk (s:nat) : nat := match s with 8 => 1 | _ => 0 end.
#[local] Instance tbl : Table.
Proof. refine {| tfield := fld; tnames := nms; trank := rnk; tstat := fun _ => TInt; tlay := Trace.no_layout |}.
  - intros s f t H. apply fld_cases in H as [H|[H|[H|[H|H]]]]; injection H as -> -> ->; cbn; auto.
  - intros s f E. assert (N : forall g, is_elf g = true -> fld s g = None).
    { intros g K. destruct (fld s g) as [t|] eqn:Q; [|reflexivity]. apply fld_cases in Q as [Q|[Q|[Q|[Q|Q]]]]; injection Q as _ -> _; discriminate K. }
    rewrite (N f E), (N fE is_elf_fE). reflexivity.
  - intros s f c H. apply fld_cases in H as [H|[H|[H|[H|H]]]]; try discriminate H. injection H as -> _ ->. cbn. lia.
  - vm_compute. reflexivity.
  - intros f. destruct (fld sInt f) as [t|] eqn:Q; [|exact Q]. apply fld_cases in Q as [Q|[Q|[Q|[Q|Q]]]]; discriminate Q.
Defined.

(** the generic variables: 1 the box, 2 the value of type [T] (two constituents, 4 and 5) *)
Definition vs (v:nat) : list nat := if Nat.eqb v 2 then [4;5] else [2*v].
Definition mv (x:nat) : nat := if Nat.eqb x 4 || Nat.eqb x 5 then 2 else x / 2.
Lemma vs_mv : forall v x, In x (vs v) -> mv x = v.
Proof. intros v x H. unfold vs in H. destruct (Nat.eqb_spec v 2) as [->|N].
  - destruct H as [<-|[<-|[]]]; reflexivity.
  - destruct H as [<-|[]]. unfold mv. destruct (Nat.eqb_spec (2*v) 4); [lia|]. destruct (Nat.eqb_spec (2*v) 5); [lia|]. cbn [orb].
    rewrite Nat.mul_comm. apply Nat.div_mul. lia. Qed.
Lemma vs_nodup : forall v, NoDup (vs v).
Proof. intro v. unfold vs. destruct (Nat.eqb v 2).
  - repeat constructor; cbn; intuition lia.
  - repeat constructor. intros []. Qed.
Lemma vs_ne : forall v, vs v <> [].
Proof. intro v. unfold vs. destruct (Nat.eqb v 2); discriminate. Qed.

Definition X := TRef KX 5.
Definition grt : list (slot*slot) := [(SlP 2 0, SlP 1 1); (SlP 2 1, SlP 1 2); (SlP 2 2, SlP 1 2); (SlP 2 1, SlP 2 2); (SlP 2 2, SlP 2 1)].
Definition g : fn := mkFn 1 [(1, TRef KX 6); (2, X)] None (Some grt) [SStore (PThru 1 [1]) 2; SKill 2].
Definition g' : fn := mkFn 1 [(2, TRef KX 8); (4, X); (5, X)] None (Some (prod_routes vs grt))
  [SStore (PThru 2 [1;1]) 4; SStore (PThru 2 [1;2]) 5; SKill 4; SKill 5].

Lemma push_instance : forall P', instance_of vs mv [g] P' g g'.
Proof. intro P'. apply instance_of_b_sound; [exact vs_mv|exact vs_nodup|]. vm_compute. reflexivity. Qed.

Lemma push_generic_accepted : frame_ok [g] (fun _ => false) false false g.
Proof. apply check_frame_spec. vm_compute. reflexivity. Qed.
Theorem push_instance_accepted : frame_ok [g'] (fun _ => false) false false g'.
Proof. exact (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) (push_instance [g']) push_generic_accepted). Qed.

(** a whole programme: a concrete caller of the instance.  The generic body is not in it; the safety theorem holds of it *)
Definition root : fn := mkFn' 0 [] None (Some [])
  [SObj 2 (TSt 5); SObj 3 (TSt 5); SObj 1 (TSt 8); SDecl 4 (TRef KX 8); SRef 4 KX (PObj 1 []); SDecl 5 X; SRef 5 KX (PObj 2 []);
   SDecl 6 X; SRef 6 KX (PObj 3 []); SCall [] 1 [4;5;6]; SKill 4; SKill 5; SKill 6] true.
Definition Pr : prog := [g'; root].
Lemma covered_checked : forall Q r h, check_frame Q no_dtor false r h = None -> covered_fn Q r h.
Proof. intros Q r h C. left. exact (proj1 (check_frame_spec _ _ _ _ _) C). Qed.
Lemma Pr_covered : all_covered Pr 0.
Proof. intros n I. assert (R : reachable (res_prog Pr) 0 = [0; 1]) by (vm_compute; reflexivity). rewrite R in I.
  assert (E1 : find_fn (res_prog Pr) 1 = Some g') by (vm_compute; reflexivity).
  destruct I as [<-|[<-|[]]].
  - exists (resolve_fn root). split; [vm_compute; reflexivity|]. apply covered_checked. vm_compute. reflexivity.
  - exists g'. split; [exact E1|]. right. left. split; [reflexivity|]. exists vs, mv, [g], g.
    split; [exact vs_mv|]. split; [exact vs_nodup|]. split; [exact vs_ne|]. split; [apply push_instance|exact push_generic_accepted]. Qed.
Theorem Pr_safe : ~ Unsafe Pr 0.
Proof. apply instances_sound; [vm_compute; reflexivity|exact Pr_covered]. Qed.

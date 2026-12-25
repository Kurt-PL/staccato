(** InstanceGroups.v -- groups of stores, loads, copies, arguments and results of a [T] value; the whole-place accesses of a variant; an array as the
    argument; constituents weakened to [&mut] and [&].  Each instance is accepted by the theorems; the premises are computed. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check Wf FactMaps InstanceFrame InstanceAccept InstanceAnyKind WeakenDecide InstanceDecide.
Import ListNotations.

(** N = 5 {0: int}; the generic box 6 {1: $N}; T = the struct 9 {1: $N, 2: $N} in the box 8; T = an array of [$N] (10) in the box 11;
    T = {&mut N, &N} (19) in the box 18 *)
Definition fld (s f:nat) : option ty :=
  match s, f with
  | 5, 0 => Some TInt | 6, 1 => Some (TRef KX 5) | 8, 1 => Some (TSt 9) | 9, 1 => Some (TRef KX 5) | 9, 2 => Some (TRef KX 5)
  | 11, 1 => Some (TSt 10) | 18, 1 => Some (TSt 19) | 19, 1 => Some (TRef KM 5) | 19, 2 => Some (TRef KS 5)
  | 10, _ => if is_elf f then Some (TRef KX 5) else None
  | _, _ => None end.
Lemma fld_cases : forall s f t, fld s f = Some t ->
  (s,f,t) = (5,0,TInt) \/ (s,f,t) = (6,1,TRef KX 5) \/ (s,f,t) = (8,1,TSt 9) \/ (s,f,t) = (9,1,TRef KX 5) \/ (s,f,t) = (9,2,TRef KX 5) \/
  (s,f,t) = (11,1,TSt 10) \/ (s,f,t) = (18,1,TSt 19) \/ (s,f,t) = (19,1,TRef KM 5) \/ (s,f,t) = (19,2,TRef KS 5) \/
  (s = 10 /\ is_elf f = true /\ t = TRef KX 5).
Proof. intros s f t H. destruct (Nat.eq_dec s 10) as [->|N].
  - do 9 right. unfold fld in H. assert (E : (if is_elf f then Some (TRef KX 5) else None) = Some t) by (destruct f as [|[|[|f]]]; exact H).
    destruct (is_elf f) eqn:Q; [injection E as <-; auto|discriminate E].
  - unfold fld in H. do 20 (destruct s as [|s]; [try lia; do 3 (destruct f as [|f]; [try discriminate H; injection H as <-; auto 12|]); discriminate H|]).
    discriminate H. Qed.
Definition nms (s:nat) : list nat := if Nat.eqb s 10 then [fE] else [0;1;2].
Definition rnk (s:nat) : nat := match s with 8 | 11 | 18 => 1 | _ => 0 end.
#[local] Instance tbl : Table.
Proof. refine {| tfield := fld; tnames := nms; trank := rnk; tstat := fun _ => TInt; tlay := Trace.no_layout |}.
  - intros s f t H. apply fld_cases in H as [H|[H|[H|[H|[H|[H|[H|[H|[H|(-> & E & _)]]]]]]]]]; try (injection H as -> -> ->; cbn; auto; fail).
    rewrite E. left. reflexivity.
  - intros s f E. destruct (Nat.eq_dec s 10) as [->|N]; [cbn; rewrite E; reflexivity|].
    assert (Z : forall g, is_elf g = true -> fld s g = None).
    { intros g K. destruct (fld s g) as [t|] eqn:Q; [|reflexivity].
      apply fld_cases in Q as [Q|[Q|[Q|[Q|[Q|[Q|[Q|[Q|[Q|(Q & _)]]]]]]]]]; try (injection Q as _ -> _; discriminate K). contradiction. }
    rewrite (Z f E), (Z fE is_elf_fE). reflexivity.
  - intros s f c H. apply fld_cases in H as [H|[H|[H|[H|[H|[H|[H|[H|[H|(_ & _ & H)]]]]]]]]]; try discriminate H; injection H as -> _ ->; cbn; lia.
  - vm_once.
  - intros f. destruct (fld sInt f) as [t|] eqn:Q; [|exact Q].
    apply fld_cases in Q as [Q|[Q|[Q|[Q|[Q|[Q|[Q|[Q|[Q|(Q & _)]]]]]]]]]; discriminate Q.
Defined.

(** the generic names with a value of type [T]: 2 (parameter), 4, 5, 6, 7.  The constituents of [v] are [2v], [2v+1]; of any other name [2v] *)
Definition isT (v:nat) : bool := existsb (Nat.eqb v) [2;4;5;6;7].
Definition vs (v:nat) : list nat := if isT v then [2*v; 2*v+1] else [2*v].
Definition mv (x:nat) : nat := x / 2.
Lemma half : forall v, (2*v) / 2 = v /\ (2*v+1) / 2 = v.
Proof. intro v. split; [rewrite Nat.mul_comm; apply Nat.div_mul; lia|]. rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add by lia. reflexivity. Qed.
Lemma vs_mv : forall v x, In x (vs v) -> mv x = v.
Proof. intros v x H. unfold vs in H. unfold mv. destruct (isT v); cbn in H.
  - destruct H as [<-|[<-|[]]]; apply half.
  - destruct H as [<-|[]]; apply half. Qed.
Lemma vs_nodup : forall v, NoDup (vs v).
Proof. intro v. unfold vs. destruct (isT v); repeat constructor; cbn; intuition lia. Qed.
Lemma vs_ne : forall v, vs v <> [].
Proof. intro v. unfold vs. destruct (isT v); discriminate. Qed.

Definition X := TRef KX 5.
(** every source to every target: the routes of the generic signature *)
Definition all_routes (ps:list nat) : list (slot*slot) :=
  list_prod (flat_map (fun p => [SlP p 0; SlP p 1; SlP p 2]) ps) (flat_map (fun p => [SlP p 1; SlP p 2]) ps ++ [SlRet 0; SlRet 1; SlRet 2]).
(** the subroutine that the body calls: [fn h(x:T) -> T] *)
Definition h : fn := mkFn 2 [(2, X)] (Some X) (Some (all_routes [2])) [SRet [2]; SKill 2].
Definition h' : fn := mkFn 2 [(4, X); (5, X)] (Some (TSt 9)) (Some (prod_routes vs (all_routes [2]))) [SRet [4;5]; SKill 4; SKill 5].
(** [fn g(b:$mut Box, x:T) -> T]: x stored into a local box, loaded, copied, passed to [h], the result stored through [b], a value loaded and
    returned *)
Definition g : fn := mkFn 1 [(1, TRef KX 6); (2, X)] (Some X) (Some (all_routes [1;2]))
  [SObj 3 (TSt 6); SStore (PObj 3 [1]) 2; SKill 2; SDecl 4 X; SLoad 4 (PObj 3 [1]); SDecl 5 X; SCopy 5 4; SKill 4;
   SDecl 6 X; SCall [6] 2 [5]; SKill 5; SStore (PThru 1 [1]) 6; SKill 6; SDecl 7 X; SLoad 7 (PObj 3 [1]); SRet [7]; SKill 7].
Definition body' (accL accS:list stmt) (accT:list stmt) : list stmt :=
  [SObj 3 (TSt 8); SStore (PObj 3 [1;1]) 4; SStore (PObj 3 [1;2]) 5] ++ accS ++ [SKill 4; SKill 5; SDecl 8 X; SDecl 9 X] ++ accL ++
  [SLoad 8 (PObj 3 [1;1]); SLoad 9 (PObj 3 [1;2]); SDecl 10 X; SDecl 11 X; SCopy 10 8; SCopy 11 9; SKill 8; SKill 9;
   SDecl 12 (TSt 9); SDecl 13 X; SCall [12;13] 2 [10;11]; SKill 10; SKill 11; SStore (PThru 2 [1;1]) 12; SStore (PThru 2 [1;2]) 13] ++ accT ++
  [SKill 12; SKill 13; SDecl 14 X; SDecl 15 X] ++ accL ++ [SLoad 14 (PObj 3 [1;1]); SLoad 15 (PObj 3 [1;2]); SRet [14;15]; SKill 14; SKill 15].
Definition gi (b:list stmt) : fn :=
  mkFn 1 [(2, TRef KX 8); (4, X); (5, X)] (Some (TSt 9)) (Some (prod_routes vs (all_routes [1;2]))) b.
(** a struct: the constituents alone.  A variant: with the access to the whole place beside them *)
Definition g_struct : fn := gi (body' [] [] []).
Definition g_variant : fn := gi (body' [SAcc AV (PObj 3 [1])] [SAcc AW (PObj 3 [1])] [SAcc AW (PThru 2 [1])]).

Lemma by_check : forall P f, check_frame P (fun _ => false) false false f = None -> frame_ok P (fun _ => false) false false f.
Proof. intros P f H. exact (proj1 (check_frame_spec _ _ _ _ _) H). Qed.
Lemma g_accepted : frame_ok [g; h] (fun _ => false) false false g.
Proof. apply by_check. vm_once. Qed.
Theorem struct_accepted : frame_ok [g_struct; h'] (fun _ => false) false false g_struct.
Proof. refine (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) _ g_accepted).
  apply instance_of_b_sound; [exact vs_mv|exact vs_nodup|]. vm_once. Qed.
Theorem variant_accepted : frame_ok [g_variant; h'] (fun _ => false) false false g_variant.
Proof. refine (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) _ g_accepted).
  apply instance_of_b_sound; [exact vs_mv|exact vs_nodup|]. vm_once. Qed.
(** ... and the subroutine that it calls is an instance too *)
Lemma h_accepted : frame_ok [g; h] (fun _ => false) false false h.
Proof. apply by_check. vm_once. Qed.
Theorem h_instance_accepted : frame_ok [g_struct; h'] (fun _ => false) false false h'.
Proof. refine (instance_frame_ok vs_mv vs_nodup vs_ne (fun _ => false) _ h_accepted).
  apply instance_of_b_sound; [exact vs_mv|exact vs_nodup|]. vm_once. Qed.

(* ---------- T = an array of [$]: one constituent, the element ---------- *)
Definition vs1 (v:nat) : list nat := [2*v].
Lemma vs1_mv : forall v x, In x (vs1 v) -> mv x = v. Proof. intros v x [<-|[]]. apply half. Qed.
Lemma vs1_nodup : forall v, NoDup (vs1 v). Proof. intro v. repeat constructor. intros []. Qed.
Lemma vs1_ne : forall v, vs1 v <> []. Proof. discriminate. Qed.
Definition a : fn := mkFn 1 [(1, TRef KX 6); (2, X)] None (Some (all_routes [1;2]))
  [SStore (PThru 1 [1]) 2; SKill 2].
Definition a' : fn := mkFn 1 [(2, TRef KX 11); (4, X)] None (Some (prod_routes vs1 (all_routes [1;2])))
  [SStore (PThru 2 [1; fE]) 4; SKill 4].
Theorem array_accepted : frame_ok [a'] (fun _ => false) false false a'.
Proof. assert (A : frame_ok [a] (fun _ => false) false false a) by (apply by_check; vm_once).
  refine (instance_frame_ok vs1_mv vs1_nodup vs1_ne (fun _ => false) _ A).
  apply instance_of_b_sound; [exact vs1_mv|exact vs1_nodup|]. vm_once. Qed.

(* ---------- constituents of other kinds: {&mut N, &N} ---------- *)
Definition wm := TRef KM 5. Definition ws := TRef KS 5.
Definition wty (t:ty) : ty := match t with TSt 8 => TSt 18 | TSt 9 => TSt 19 | TRef k 8 => TRef k 18 | _ => t end.
Definition wx (x:nat) (t:ty) : ty := match t with TRef KX 5 => if Nat.even x then wm else ws | _ => wty t end.
Fixpoint wst (s:stmt) : stmt :=
  match s with SDecl v t => SDecl v (wx v t) | SObj v t => SObj v (wty t) | SIf p q => SIf (map wst p) (map wst q)
  | SLoop p => SLoop (map wst p) | SBlk p => SBlk (map wst p) | _ => s end.
Definition wfn (f:fn) : fn := mkFn (fname f) (map (fun p => (fst p, wx (fst p) (snd p))) (params f)) (option_map wty (ret f))
  (routes f) (map wst (body f)).
Theorem weak_accepted : frame_ok (map wfn [g_struct; h']) (fun _ => false) false false (wfn g_struct).
Proof.
  assert (I : instance_of vs mv [g; h] [g_struct; h'] g g_struct)
    by (apply instance_of_b_sound; [exact vs_mv|exact vs_nodup|]; vm_once).
  refine (instance_any_ok vs_mv vs_nodup vs_ne (fun _ => false) I _ g_accepted).
  apply weakening_b_sound with (rs := [(18,8); (19,9)]). vm_once. Qed.

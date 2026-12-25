(** OtherTable.v -- the theorems at another table: a [$mut next] list, trees with two children.  Verdicts and runs by computation. *)
(** The table:
      10  List  {next: $List, n: int}
      12  Tree  {left: &mut Tree, right: &mut Tree, n: int}
      13  TreeX {left: $TreeX, right: $TreeX, n: int}
    and N (0): {n: int}.  The fields are numbered 0, 2, 4. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest NoPercent TraceTests Statements.
Import ListNotations.

Definition f1 (s f:nat) : option ty :=
  match s, f with
  | 0, 0 => Some TInt
  | 10, 0 => Some (TRef KX 10) | 10, 2 => Some TInt
  | 12, 0 => Some (TRef KM 12) | 12, 2 => Some (TRef KM 12) | 12, 4 => Some TInt
  | 13, 0 => Some (TRef KX 13) | 13, 2 => Some (TRef KX 13) | 13, 4 => Some TInt
  | _, _ => None end.
Definition names1 (s:nat) : list nat := [0; 2; 4].
Definition rank1 (s:nat) : nat := 0.
Definition stat1 (k:nat) : ty := TSt 10.

(** the fields that there are *)
Lemma f1_cases : forall s f t, f1 s f = Some t ->
  In (s, f, t) [(0,0,TInt); (10,0,TRef KX 10); (10,2,TInt); (12,0,TRef KM 12); (12,2,TRef KM 12); (12,4,TInt);
                (13,0,TRef KX 13); (13,2,TRef KX 13); (13,4,TInt)].
Proof. intros s f t H. unfold f1 in H.
  do 14 (try (destruct s as [|s]; [do 5 (try (destruct f as [|f]; [try discriminate H; injection H as <-; cbn; tauto|])); discriminate H|])).
  discriminate H. Qed.
Ltac cases H := apply f1_cases in H; cbn [In] in H; repeat (destruct H as [H|H]; [injection H as <- <- <-|]); [..|destruct H].

Lemma t1_names : forall s f t, f1 s f = Some t -> In (if is_elf f then fE else f) (names1 s).
Proof. intros s f t H. cases H; cbn; tauto. Qed.
Lemma t1_elem : forall s f, is_elf f = true -> f1 s f = f1 s fE.
Proof. intros s f E.
  assert (N : forall g, is_elf g = true -> f1 s g = None).
  { intros g G. destruct (f1 s g) as [t|] eqn:H; [|reflexivity]. cases H; discriminate G. }
  rewrite (N f E), (N fE eq_refl). reflexivity. Qed.
Lemma t1_nest : forall s f c, f1 s f = Some (TSt c) -> rank1 c < rank1 s.
Proof. intros s f c H. apply f1_cases in H. cbn [In] in H. repeat (destruct H as [H|H]; [discriminate H|]). destruct H. Qed.
Lemma t1_int : forall f, f1 sInt f = None.
Proof. intro f. destruct (f1 sInt f) as [t|] eqn:H; [|reflexivity]. apply f1_cases in H. cbn [In] in H.
  repeat (destruct H as [H|H]; [discriminate H|]). destruct H. Qed.

Definition table1 : Table :=
  {| tfield := f1; tnames := names1; trank := rank1; tstat := stat1;
     t_names := t1_names; t_elem := t1_elem; t_nest := t1_nest;
     t_cell := eq_refl; t_int := t1_int; tlay := Trace.no_layout |}.
#[local] Existing Instance table1.

(** the table has a type that the language has not: [&mut List] has a [$] constituent *)
Example list_shared_refused : wf_ty (TRef KM 10) = false /\ wf_ty (TRef KS 13) = false /\ wf_ty (TRef KM 12) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition xl := TRef KX 10.
Definition main1 (b:list stmt) : fn := mkFn 1 [] None (Some []) b.

(* ---------- push on a [$mut next] list ---------- *)
(** [fn push(head: $List, node: $List) -> $List routes(head -> *node, node -> return) { node.next = head; return node; }] *)
Definition push_fn : fn :=
  mkFn 2 [(6, xl); (7, xl)] (Some xl) (Some [(SlP 6 0, SlP 7 1); (SlP 7 0, SlRet 0)])
       [SStore (PThru 7 [0]) 6; SRet [7]].
(** three nodes, the older pushed first; the list is then walked and written through *)
Definition push : prog :=
  [main1 [SObj 1 (TSt 10); SObj 2 (TSt 10); SObj 3 (TSt 10);
          SDecl 11 xl; SRef 11 KX (PObj 1 []); SDecl 12 xl; SRef 12 KX (PObj 2 []); SDecl 13 xl; SRef 13 KX (PObj 3 []);
          SDecl 14 xl; SCall [14] 2 [11; 12]; SDecl 15 xl; SCall [15] 2 [14; 13];
          SSetk (PThru 15 [2]); SSetk (PCell (PThru 15 [0]) [2]); SSetk (PCell (PCell (PThru 15 [0]) [0]) [2])];
   push_fn].
Example push_wf : wf push 1 = true. Proof. vm_compute. reflexivity. Qed.
Example push_accepted : check_module push no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.
Example push_runs : fst (run push 1 40 []) <> None. Proof. vm_compute. discriminate. Qed.
Theorem push_safe : forall fuel chs, S2 (tr_of push 1 fuel chs) (xs_of push 1 fuel chs) /\ ~ Dangling push 1 fuel chs.
Proof. apply no_percent_soundness; [reflexivity|exact push_wf|exact push_accepted]. Qed.
(** refused: the tail is read by name while the list holds it, and written *)
Definition push_bad : prog :=
  [main1 [SObj 1 (TSt 10); SObj 2 (TSt 10);
          SDecl 11 xl; SRef 11 KX (PObj 1 []); SDecl 12 xl; SRef 12 KX (PObj 2 []);
          SDecl 14 xl; SCall [14] 2 [11; 12]; SSetk (PObj 1 [2]); SSetk (PCell (PThru 14 [0]) [2])];
   push_fn].
Example push_bad_refused : wf push_bad 1 = true /\ check_module push_bad no_dtor 1 <> None.
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.

(* ---------- a tree with two [$] children ---------- *)
Definition xt := TRef KX 13.
Definition treex : prog :=
  [main1 [SObj 1 (TSt 13); SObj 2 (TSt 13); SObj 3 (TSt 13);
          SDecl 11 xt; SRef 11 KX (PObj 1 []); SStore (PObj 3 [0]) 11;
          SDecl 12 xt; SRef 12 KX (PObj 2 []); SStore (PObj 3 [2]) 12;
          SDecl 13 xt; SRef 13 KX (PObj 3 []);
          SIf [SSetk (PCell (PThru 13 [0]) [4])] [SSetk (PCell (PThru 13 [2]) [4])];
          SSetk (PThru 13 [4])]].
Example treex_wf : wf treex 1 = true. Proof. vm_compute. reflexivity. Qed.
Example treex_accepted : check_module treex no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.
Example treex_runs : fst (run treex 1 40 []) <> None /\ fst (run treex 1 40 [1]) <> None.
Proof. split; vm_compute; discriminate. Qed.
Theorem treex_safe : forall fuel chs, S2 (tr_of treex 1 fuel chs) (xs_of treex 1 fuel chs) /\ ~ Dangling treex 1 fuel chs.
Proof. apply no_percent_soundness; [reflexivity|exact treex_wf|exact treex_accepted]. Qed.

(* ---------- a rotation in a tree with two [&mut] children ---------- *)
Definition mt := TRef KM 12.
(** objects: 1, 2 leaves; 3 = the left child, holding them; 4 = the root, holding 3.  [r = &mut root; c = r.left; r.left = c.right; c.right = r] *)
Definition rot : prog :=
  [main1 [SObj 4 (TSt 12); SObj 3 (TSt 12); SObj 1 (TSt 12); SObj 2 (TSt 12);
          SDecl 11 mt; SRef 11 KM (PObj 1 []); SStore (PObj 3 [0]) 11;
          SDecl 12 mt; SRef 12 KM (PObj 2 []); SStore (PObj 3 [2]) 12;
          SDecl 13 mt; SRef 13 KM (PObj 3 []); SStore (PObj 4 [0]) 13;
          SDecl 14 mt; SRef 14 KM (PObj 4 []);
          SDecl 15 mt; SLoad 15 (PThru 14 [0]);
          SDecl 16 mt; SLoad 16 (PThru 15 [2]);
          SStore (PThru 14 [0]) 16;
          SStore (PThru 15 [2]) 14;
          SSetk (PThru 15 [4]); SSetk (PThru 16 [4])]].
Example rot_verdict : wf rot 1 = true /\ check_module rot no_dtor 1 <> None.
Proof. split; [vm_compute; reflexivity|vm_compute; discriminate]. Qed.
(** the leaves and the child are destroyed before the root, so the root may not be put under the child; the same walk without it is accepted *)
Definition walk : prog :=
  [main1 [SObj 1 (TSt 12); SObj 2 (TSt 12); SObj 3 (TSt 12); SObj 4 (TSt 12);
          SDecl 11 mt; SRef 11 KM (PObj 1 []); SStore (PObj 3 [0]) 11;
          SDecl 12 mt; SRef 12 KM (PObj 2 []); SStore (PObj 3 [2]) 12;
          SDecl 13 mt; SRef 13 KM (PObj 3 []); SStore (PObj 4 [0]) 13;
          SDecl 14 mt; SRef 14 KM (PObj 4 []);
          SLoop [SDecl 15 mt; SIf [SLoad 15 (PThru 14 [0])] [SLoad 15 (PThru 14 [2])]; SSetk (PThru 15 [4]); SCopy 14 15]]].
Example walk_wf : wf walk 1 = true. Proof. vm_compute. reflexivity. Qed.
Example walk_accepted : check_module walk no_dtor 1 = None. Proof. vm_compute. reflexivity. Qed.
Example walk_runs : fst (run walk 1 40 [1; 0; 1; 0; 0]) <> None. Proof. vm_compute. discriminate. Qed.
Theorem walk_safe : forall fuel chs, S2 (tr_of walk 1 fuel chs) (xs_of walk 1 fuel chs) /\ ~ Dangling walk 1 fuel chs.
Proof. apply no_percent_soundness; [reflexivity|exact walk_wf|exact walk_accepted]. Qed.

(* ---------- a cycle of [$], made through [%]: an honest walk and a dishonest one ---------- *)
(** [y = $b; a.next = y; w = $( *a.next ); v = a [$] made from [%a]; w.next = v].  Then a walk by name from [b] *)
Definition cycle (tail:list stmt) : prog :=
  [main1 ([SObj 2 (TSt 10); SObj 1 (TSt 10);
           SDecl 3 xl; SRef 3 KX (PObj 2 []); SStore (PObj 1 [0]) 3;
           SDecl 4 xl; SRef 4 KX (PCell (PObj 1 [0]) []);
           SDecl 5 (TRef KR 10); SRef 5 KR (PObj 1 []); SDecl 6 xl; SMng 6 KX 5;
           SStore (PThru 4 [0]) 6] ++ tail)].
Definition step1 := [SRead (PCell (PObj 2 [0]) [2])].
Definition step3 := [SRead (PCell (PCell (PCell (PObj 2 [0]) [0]) [0]) [2])].
Example cycle_accepted : forall t, t = step1 \/ t = step3 -> wf (cycle t) 1 = true /\ check_module (cycle t) no_dtor 1 = None.
Proof. intros t [->| ->]; split; vm_compute; reflexivity. Qed.
Example cycle_honest : honest (cycle step1) 1 40 [].
Proof. apply honest_ok; vm_compute; reflexivity. Qed.
(** the walk that comes back to the cell [b.next] is not honest *)
Example cycle_dishonest : honest_b (cycle step3) 1 40 [] = false.
Proof. vm_compute. reflexivity. Qed.

(** [Statements.soundness] at a table with recursion through [$], at a programme that makes a [$] from [%]: it is safe, and it has an honest run *)
Theorem cycle_safe : ~ Unsafe (cycle step1) 1.
Proof. apply soundness; apply (cycle_accepted step1); left; reflexivity. Qed.

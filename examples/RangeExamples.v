(** RangeExamples.v -- storage seen at another type through [%]: a view is one more step under the object that holds it, and two places overlap
    where one is a part of the other or they span a common cell ([Trace.overlap]).  Where a part lies is the layout of the table.  In the table
    below, 10 stands for an array of integers, 11 for a shorter one, 2 for a header of two integer fields, 15 for one of three, 3 for a struct of
    two integer fields, 13 for an array of integers of four cells, 14 for an array of the structs 3, 12 for an array of [&N]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix.
Import ListNotations.

(** the views: their numbers say nothing *)
Definition hdr_v := 100.    (* the cells 0, 1 of an array, as a header *)
Definition low_v := 102.    (* the cells 0, 1, as an array *)
Definition high_v := 104.   (* the cells 2, 3, as an array *)
Definition whole_v := 106.  (* the cells 0, 1 of a struct, as a header *)
Definition lo_v := 108.     (* the cells 0, 1, as a header: half of an element of four cells *)
Definition up_v := 110.     (* the cells 2, 3, as a header *)
Definition tri_v := 112.    (* the cells 0, 1, 2, as a header of three fields *)

(* ---------- a layout, given node by node ---------- *)
Definition vpos (v:nat) : nat * nat :=
  match v with 100 | 102 | 106 | 108 => (0,2) | 104 | 110 => (2,2) | 112 => (0,3) | _ => (0,0) end.
(** the part of [c] that lies in [d] *)
Definition inter (c d:nat * nat) : nat * nat :=
  (Nat.max (fst c) (fst d), Nat.min (fst c + snd c) (fst d + snd d) - Nat.max (fst c) (fst d)).
Section Tree.
(** what the node at a path is: an array ([true]) or a struct, and the cells of each of its elements or fields *)
Variable node : list nat -> bool * nat.
Definition child (pre:list nat) (off f:nat) : nat * nat :=
  if isview f then (off + fst (vpos f), snd (vpos f))
  else let '(arr, k) := node pre in
       if arr then (if is_elf f then (off + Nat.div2 (f - 9) * k, k) else (off, 0))
       else (if Nat.ltb f 9 then (off + f * k, k) else (off, 0)).
Fixpoint go (pre:list nat) (c:nat * nat) (p:list nat) : nat * nat :=
  match p with [] => c | f :: r => go (pre ++ [f]) (inter c (child pre (fst c) f)) r end.
Lemma inter_l : forall c d x, meets (inter c d) x = true -> meets c x = true.
Proof. intros c d x H. unfold meets, inter in *. apply Nat.ltb_lt in H. apply Nat.ltb_lt. cbn [fst snd] in *. lia. Qed.
Lemma inter_r : forall c d x, meets (inter c d) x = true -> meets d x = true.
Proof. intros c d x H. unfold meets, inter in *. apply Nat.ltb_lt in H. apply Nat.ltb_lt. cbn [fst snd] in *. lia. Qed.
Lemma meets_comm : forall a b, meets a b = meets b a.
Proof. intros. unfold meets. rewrite Nat.max_comm, Nat.min_comm. reflexivity. Qed.
Lemma go_sub : forall a pre c x, meets (go pre c a) x = true -> meets c x = true.
Proof. induction a as [|f a IH]; intros pre c x H; [exact H|]. cbn [go] in H. apply IH in H. exact (inter_l _ _ _ H). Qed.
Lemma go_app : forall p pre c a, go pre c (p ++ a) = go (pre ++ p) (go pre c p) a.
Proof. induction p as [|f p IH]; intros; cbn [go app]; [rewrite app_nil_r; reflexivity|]. rewrite IH, <- app_assoc. reflexivity. Qed.
Lemma siblings : forall pre off f g, f <> g -> isview f = false -> isview g = false -> meets (child pre off f) (child pre off g) = false.
Proof. intros pre off f g N Vf Vg. unfold child. rewrite Vf, Vg. destruct (node pre) as [arr k]. unfold meets. apply Nat.ltb_ge. destruct arr.
  - destruct (is_elf f) eqn:Ef, (is_elf g) eqn:Eg; cbn [fst snd]; try lia.
    assert (D : Nat.div2 (f - 9) <> Nat.div2 (g - 9)).
    { intros E. apply N. unfold is_elf, fE in Ef, Eg. apply andb_prop in Ef as [Lf Of]. apply andb_prop in Eg as [Lg Og].
      apply Nat.leb_le in Lf, Lg. apply Nat.odd_spec in Of as [i ->], Og as [j ->].
      replace (2 * i + 1 - 9) with (2 * (i - 4)) in E by lia. replace (2 * j + 1 - 9) with (2 * (j - 4)) in E by lia.
      rewrite !Nat.div2_double in E. lia. }
    destruct (lt_dec (Nat.div2 (f - 9)) (Nat.div2 (g - 9))); nia.
  - destruct (Nat.ltb f 9), (Nat.ltb g 9); cbn [fst snd]; try lia. destruct (lt_dec f g); nia. Qed.
Definition tree (size:nat) : Layout.
Proof. refine {| lcells := fun _ p => go [] (0, size) p |}.
  - intros _ p a x H. rewrite go_app in H. exact (go_sub _ _ _ _ H).
  - intros _ p f g a b N Vf Vg. rewrite !go_app. cbn [go app]. set (c := go [] (0, size) p). apply not_true_is_false. intros H.
    apply go_sub in H. apply inter_r in H. rewrite meets_comm in H. apply go_sub in H. apply inter_r in H.
    rewrite (siblings p (fst c) g f) in H; [discriminate|auto|exact Vg|exact Vf].
Defined.
End Tree.
(** the object: an array or a struct with parts of [k] cells; a view as array or header; the struct elements of an array *)
Definition nodes (arr:bool) (k:nat) (pre:list nat) : bool * nat :=
  match pre with
  | [] => (arr, k)
  | [f] => if isview f then (Nat.eqb f low_v || Nat.eqb f high_v, 1) else (false, 1)
  | _ => (false, 1) end.

Definition rawv (s f:nat) : option ty :=
  match s with
  | 0 => if Nat.eqb f 0 then Some TInt else None
  | 2 => if Nat.eqb f 0 || Nat.eqb f 1 then Some TInt else None
  | 3 => if Nat.eqb f 0 || Nat.eqb f 1 then Some TInt else if Nat.eqb f whole_v then Some (TSt 2) else None
  | 10 => if is_elf f then Some TInt else if Nat.eqb f hdr_v then Some (TSt 2) else if Nat.eqb f low_v || Nat.eqb f high_v then Some (TSt 11) else None
  | 11 => if is_elf f then Some TInt else None
  | 12 => if is_elf f then Some (TRef KS 0) else if Nat.eqb f hdr_v then Some (TSt 2) else None
  | 13 => if is_elf f then Some TInt else if Nat.eqb f lo_v || Nat.eqb f up_v then Some (TSt 2) else None
  | 14 => if is_elf f then Some (TSt 3) else if Nat.eqb f tri_v then Some (TSt 15) else None
  | 15 => if Nat.ltb f 3 then Some TInt else None
  | _ => None end.
Definition namesv (s:nat) : list nat := [0;1;2;fE;hdr_v;low_v;high_v;whole_v;lo_v;up_v;tri_v].
Definition rankv (s:nat) : nat := match s with 0 | 2 | 11 | 15 => 1 | 14 => 3 | _ => 2 end.
Lemma elf_ne : forall f v, is_elf f = true -> Nat.even v = true -> Nat.eqb f v = false.
Proof. intros f v H E. apply Nat.eqb_neq. intros ->. unfold is_elf in H. apply andb_prop in H as [_ H]. rewrite <- Nat.negb_even, E in H. discriminate. Qed.
Lemma elf_small : forall f, is_elf f = true -> Nat.eqb f 0 = false /\ Nat.eqb f 1 = false.
Proof. intros f H. split; apply Nat.eqb_neq; intros ->; discriminate H. Qed.
Ltac fields_ H := repeat match type of H with
  | context [is_elf ?f] => destruct (is_elf f) eqn:?
  | context [Nat.eqb ?f ?v] => destruct (Nat.eqb_spec f v); [subst|] end; cbn [orb andb] in H; try discriminate H.
Lemma v_names : forall s f t, rawv s f = Some t -> In (if is_elf f then fE else f) (namesv s).
Proof. intros s f t H. destruct (is_elf f) eqn:E; [cbn; tauto|]. unfold namesv.
  destruct s as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|s]]]]]]]]]]]]]]]]; cbn [rawv] in H; try discriminate H; cbn [Nat.eqb] in H; rewrite ?E in H; fields_ H; try (cbn; tauto).
  destruct (Nat.ltb_spec f 3); [|discriminate H]. destruct f as [|[|[|f]]]; cbn; try tauto. lia. Qed.
Lemma v_elem : forall s f, is_elf f = true -> rawv s f = rawv s fE.
Proof. intros s f H. destruct (elf_small f H) as [E0 E1].
  assert (V : forall v, Nat.even v = true -> Nat.eqb f v = false) by (intros; apply elf_ne; assumption).
  assert (S : Nat.ltb f 3 = false). { apply Nat.ltb_ge. unfold is_elf, fE in H. apply andb_prop in H as [H _]. apply Nat.leb_le in H. lia. }
  unfold rawv. rewrite H, E0, E1, S, !V by reflexivity. change (is_elf fE) with true.
  destruct s as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|s]]]]]]]]]]]]]]]]; reflexivity. Qed.
Lemma v_nest : forall s f c, rawv s f = Some (TSt c) -> rankv c < rankv s.
Proof. intros s f c H. destruct s as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|s]]]]]]]]]]]]]]]]; cbn [rawv] in H; try discriminate H; cbn [Nat.eqb andb] in H; fields_ H; try (destruct (Nat.ltb f 3); discriminate H); injection H as <-; cbn; lia. Qed.
Lemma v_int : forall f, rawv sInt f = None. Proof. reflexivity. Qed.
(** the table with the layout in which the object of the example has [size] cells and parts of [k] cells *)
Definition tableV (arr:bool) (k size:nat) : Table :=
  {| tfield := rawv; tnames := namesv; trank := rankv; tstat := fun _ => TInt;
     t_names := v_names; t_elem := v_elem; t_nest := v_nest;
     t_cell := eq_refl; t_int := v_int; tlay := tree (nodes arr k) size |}.

Section Run.
Context {TB:Table}.
Definition root (b:list stmt) : prog := [mkFn 1 [] None (Some []) b].
Definition judged (p:prog) : bool * option (nat*nat) := (wf p 1, check_module p no_dtor 1).
(** honest, the exclusive half of safety, stopped where a vouched place is not of its type *)
Definition ran (p:prog) (c:list nat) : bool * bool * bool :=
  let t := tr_of p 1 60 c in (honest_b p 1 60 c, S2_b t (vuses t), prem_b p 1 60 c).
End Run.
Ltac safe_ := apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|apply honest_ok; vm_compute; reflexivity].
(** the choices that send an address to the place [p] of the object [o] *)
Definition to (o:nat) (p:list nat) : list nat := S o :: length p :: p.
(** the address of the object [x], as a [%] reference of the referent type [c] in [r]; the shared reference it is taken from ends at once *)
Definition raw (r x t c:nat) : list stmt := [SDecl r (TRef KR c); SBlk [SDecl (20+r) (TRef KS t); SRef (20+r) KS (PObj x []); SUnm r (20+r)]].

(* ====================== a header over a declared buffer ====================== *)
Module Header.
#[local] Instance tb : Table := tableV true 1 64.
(** [let buf = ..; let h = %(&buf) as %hdr; let m = airside { express &mut *h; }; m.a = ..; let x = m.b; let y = buf.at(i);] *)
Definition header (k:kd) : prog := root ([SObj 1 (TSt 10)] ++ raw 2 1 10 2 ++ [SDecl 3 (TRef k 2); SMng 3 k 2;
  SSetk (PThru 3 [0]); SRead (PThru 3 [1]); SRead (PObj 1 [fE])]).
Example header_judged : (judged (header KM), judged (header KX)) = ((true, None), (true, None)). Proof. vm_compute. reflexivity. Qed.
Theorem header_safe : safe_tr (firstn 60 (tr_of (header KM) 1 60 (to 3 [hdr_v]))). Proof. safe_. Qed.
(** the run did reach the view: it is honest, not stopped *)
Example header_ran : ran (header KM) (to 3 [hdr_v]) = (true, true, false) /\ ran (header KX) (to 3 [hdr_v]) = (true, true, false).
Proof. vm_compute. split; reflexivity. Qed.
End Header.

(* ====================== two disjoint halves ====================== *)
Module Halves.
#[local] Instance tb : Table := tableV true 1 64.
Definition halves : prog := root ([SObj 1 (TSt 10)] ++ raw 2 1 10 11 ++ raw 6 1 10 11 ++ [SDecl 3 (TRef KX 11); SMng 3 KX 2; SDecl 7 (TRef KX 11); SMng 7 KX 6;
  SSetk (PThru 3 [fE]); SSetk (PThru 7 [fE]); SSetk (PThru 3 [fE])]).
Definition halves_c : list nat := to 3 [low_v] ++ to 3 [high_v] ++ [0;1;1].
Example halves_ran : (judged halves, ran halves halves_c) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.
Theorem halves_safe : safe_tr (firstn 60 (tr_of halves 1 60 halves_c)). Proof. safe_. Qed.
(** the same half twice is not vouched for *)
Example halves_same : ran halves (to 3 [low_v] ++ to 3 [low_v]) = (false, false, false). Proof. vm_compute. reflexivity. Qed.
End Halves.

(* ====================== a struct viewed as another struct ====================== *)
Module Pun.
#[local] Instance tb : Table := tableV false 1 2.
Definition pun : prog := root ([SObj 1 (TSt 3)] ++ raw 2 1 3 2 ++ [SDecl 3 (TRef KM 2); SMng 3 KM 2; SSetk (PThru 3 [0]); SRead (PThru 3 [1]); SRead (PObj 1 [1])]).
Example pun_ran : (judged pun, ran pun (to 3 [whole_v])) = ((true, None), (true, true, false)). Proof. vm_compute. reflexivity. Qed.
Theorem pun_safe : safe_tr (firstn 60 (tr_of pun 1 60 (to 3 [whole_v]))). Proof. safe_. Qed.
End Pun.

(* ====================== two halves of one element ====================== *)
Module Split.
#[local] Instance tb : Table := tableV true 4 64.
(** an array of elements of four cells; two disjoint [$mut] pairs of cells of its first element, and another element by name *)
Definition split : prog := root ([SObj 1 (TSt 13)] ++ raw 2 1 13 2 ++ raw 6 1 13 2 ++ [SDecl 3 (TRef KX 2); SMng 3 KX 2; SDecl 7 (TRef KX 2); SMng 7 KX 6;
  SSetk (PThru 3 [0]); SSetk (PThru 7 [0]); SSetk (PObj 1 [fE]); SSetk (PThru 3 [1])]).
Example split_ran : judged split = (true, None) /\ ran split (to 3 [lo_v] ++ to 3 [up_v] ++ [1]) = (true, true, false)
  /\ ran split (to 3 [lo_v] ++ to 3 [up_v] ++ [0]) = (false, false, false).
Proof. vm_compute. repeat split. Qed.
Theorem split_safe : safe_tr (firstn 60 (tr_of split 1 60 (to 3 [lo_v] ++ to 3 [up_v] ++ [1]))). Proof. safe_. Qed.
End Split.

(* ====================== excluded: a header and a byte of it used as exclusive ====================== *)
Module Overl.
#[local] Instance tb : Table := tableV true 1 64.
(** [m = &mut *h; let e = $mut buf.at(i); m.a = ..; *e = ..;] *)
Definition overl : prog := root ([SObj 1 (TSt 10)] ++ raw 2 1 10 2 ++ [SDecl 3 (TRef KM 2); SMng 3 KM 2;
  SDecl 4 (TRef KX sInt); SRef 4 KX (PObj 1 [fE]); SSetk (PThru 3 [0]); SSetk (PThru 4 [])]).
(** the byte 0 lies in the header: the rule accepts the text, the execution is not vouched for, and it breaks the [$mut].  The byte 2 does not *)
Example overl_ran : judged overl = (true, None) /\ ran overl (to 3 [hdr_v] ++ [0]) = (false, false, false)
  /\ ran overl (to 3 [hdr_v] ++ [2]) = (true, true, false).
Proof. vm_compute. repeat split. Qed.
End Overl.

(* ====================== a header that ends within an element ====================== *)
(** an array of structs of two cells; the header has the cells 0 to 2, so the first element and the field 0 of the second.  The field 1 of the
    second is used by name as exclusive beside it, and is the only field there that may be *)
Module Ends.
#[local] Instance tb : Table := tableV true 2 64.
Definition ends (f:nat) : prog := root ([SObj 1 (TSt 14)] ++ raw 2 1 14 15 ++ [SDecl 3 (TRef KM 15); SMng 3 KM 2;
  SDecl 4 (TRef KX sInt); SRef 4 KX (PObj 1 [fE; f]); SSetk (PThru 3 [2]); SSetk (PThru 4 [])]).
Example ends_ran : judged (ends 1) = (true, None) /\ ran (ends 1) (to 3 [tri_v] ++ [1]) = (true, true, false)
  /\ ran (ends 0) (to 3 [tri_v] ++ [1]) = (false, false, false).
Proof. vm_compute. repeat split. Qed.
Theorem ends_safe : safe_tr (firstn 60 (tr_of (ends 1) 1 60 (to 3 [tri_v] ++ [1]))). Proof. safe_. Qed.
End Ends.

(* ====================== a store of data through [%] over a cell that holds a managed reference ====================== *)
Module Refs.
#[local] Instance tb : Table := tableV true 1 64.
Definition refs : prog := root ([SObj 7 (TSt 0); SObj 1 (TSt 12); SDecl 8 (TRef KS 0); SRef 8 KS (PObj 7 []); SStore (PObj 1 [fE]) 8] ++ raw 2 1 12 2 ++ [SRSet 2 [0]]).
(** the element 0 holds the reference: the run stops.  The element 2 holds it: the store is of data alone *)
Example refs_ran : judged refs = (true, None) /\ prem_b refs 1 60 (0 :: to 4 [hdr_v]) = true /\ ran refs (2 :: to 4 [hdr_v]) = (true, true, false).
Proof. vm_compute. repeat split. Qed.
End Refs.

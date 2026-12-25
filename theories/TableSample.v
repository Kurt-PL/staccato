(** TableSample.v -- an instance of [Syntax.Table]: a fixed set of struct codes, used by the examples (and only by them).
    N = 0, L = 1, sub = 2, G = 3, {x: $N, s: &N} = 5, {a, b, c: $N} = 21, {a, b: &mut N} = 45,
    a node {n, a: $node, b: $mut node} = 51, the boxes [wid k s] (one field of the type [TRef k s])
    and the arrays [aid s], [aint].  What the language does not have is not in it: no [&mut L] field in L (L has a [$] constituent), no box of
    [&]/[&mut] to such a struct. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax.
Import ListNotations.

Definition sL := 1. Definition sSub := 2. Definition sG := 3.
(* fields: a=0 g=1 b=2 r=3 s=4 x=5 h=6 q=7 ff=8 *)

Definition ff := 8.
Definition kcode (k:kd) : nat := match k with KX => 0 | KM => 1 | KS => 2 | KR => 3 | KN => 4 end.
Definition kdec (n:nat) : kd := match n with 0 => KX | 1 => KM | 2 => KS | _ => KR end.
Definition wid (k:kd) (s:nat) : nat := 10 + 6*s + kcode k.
Definition is_wid (n:nat) : bool := (10 <=? n) && ((n - 10) mod 6 <? 4).
Definition aid (s:nat) : nat := 10 + 6*s + 4.
Definition aint : nat := 15.
Definition is_arr (n:nat) : bool := (10 <=? n) && (4 <=? (n - 10) mod 6).
Definition wk (n:nat) : kd := kdec ((n - 10) mod 6).
Definition ws (n:nat) : nat := (n - 10) / 6.
Definition elem_ty (st:nat) : option ty :=
  if is_arr st then (if Nat.eqb ((st - 10) mod 6) 4 then Some (TSt (ws st)) else if Nat.eqb st aint then Some TInt else None) else None.

(** the structs that have an exclusive reference as a constituent *)
Fixpoint xcl_f (fu s:nat) : bool :=
  match fu with 0 => false | S fu' =>
    Nat.eqb s 1 || Nat.eqb s 5 || Nat.eqb s 21 || Nat.eqb s 51 || (is_wid s && kd_eqb (wk s) KX) || (is_arr s && Nat.eqb ((s - 10) mod 6) 4 && xcl_f fu' (ws s)) end.
Definition xcl (s:nat) : bool := xcl_f (S s) s.
Definition legal0 (t:ty) : bool := match t with TRef (KM|KS) s => negb (xcl s) | _ => true end.

Definition raw0 (s f:nat) : option ty :=
  match s, f with
  | 0, 7 => Some (TRef KR sN) | 1, 7 => Some (TRef KR sL)
  | 0, 0 => Some TInt | 0, 1 => Some TInt | 0, 2 => Some (TSt sSub)
  | 0, 3 => Some (TRef KM sN) | 0, 4 => Some (TRef KS sN)
  | 1, 0 => Some TInt | 1, 1 => Some TInt | 1, 2 => Some (TSt sSub)
  | 1, 5 => Some (TRef KX sL)
  | 2, 1 => Some TInt | 2, 6 => Some TInt
  | 3, 0 => Some TInt | 3, 3 => Some (TRef KM sN)
  | 5, 3 => Some (TRef KX sN) | 5, 4 => Some (TRef KS sN)
  | _, 8 => if is_wid s then (if legal0 (TRef (wk s) (ws s)) then Some (TRef (wk s) (ws s)) else None) else None
  | _, _ => if Nat.eqb s 21 then (match f with 0 | 2 | 4 => Some (TRef KX sN) | _ => None end)
            else if Nat.eqb s 45 then (match f with 0 | 2 => Some (TRef KM sN) | _ => None end)
            else if Nat.eqb s 51 then (match f with 0 => Some TInt | 1 => Some (TRef KN 51) | 2 => Some (TRef KX 51) | _ => None end)
            else if is_elf f then elem_ty s else None end.
Definition names0 (s:nat) : list nat := [0;1;2;3;4;5;6;7;8;fE].
Definition rank0 (s:nat) : nat := if Nat.ltb s 6 then (if Nat.ltb s 2 then 2 else 1) else s.
Definition stat0 (k:nat) : ty := match k mod 5 with 0 => TSt sN | 1 => TSt 5 | 2 => TSt sSub | 3 => TSt sG | _ => TInt end.

Lemma ws_lt : forall s, 10 <= s -> ws s < s.
Proof. intros s H. unfold ws. assert ((s-10)/6 <= s-10) by (apply Nat.Div0.div_le_upper_bound; lia). lia. Qed.
Lemma raw0_big : forall s f, 9 <= f -> raw0 s f = if is_elf f then elem_ty s else None.
Proof. intros s f F. assert (E : raw0 s f = if Nat.eqb s 21 then None else if Nat.eqb s 45 then None else if Nat.eqb s 51 then None else if is_elf f then elem_ty s else None).
  { unfold raw0. do 9 (destruct f as [|f]; [lia|]). destruct s as [|[|[|[|[|[|s]]]]]]; try reflexivity;
      destruct (Nat.eqb_spec (S (S (S (S (S (S s)))))) 21) as [|]; try reflexivity; destruct (Nat.eqb (S (S (S (S (S (S s)))))) 45); try reflexivity; destruct (Nat.eqb (S (S (S (S (S (S s)))))) 51); reflexivity. }
  rewrite E. destruct (Nat.eqb_spec s 21) as [->|]; [destruct (is_elf f); reflexivity|]. destruct (Nat.eqb_spec s 45) as [->|]; [destruct (is_elf f); reflexivity|].
  destruct (Nat.eqb_spec s 51) as [->|]; [destruct (is_elf f); reflexivity|reflexivity]. Qed.
Lemma raw0_cases : forall s f t, raw0 s f = Some t ->
  (s < 6 /\ f < 9) \/ (f = 8 /\ is_wid s = true /\ t = TRef (wk s) (ws s) /\ legal0 t = true) \/ (is_elf f = true /\ elem_ty s = Some t)
  \/ (s = 21 /\ f < 6 /\ t = TRef KX sN)
  \/ (s = 45 /\ f < 6 /\ t = TRef KM sN)
  \/ (s = 51 /\ f < 6 /\ (t = TInt \/ t = TRef KN 51 \/ t = TRef KX 51)).
Proof. intros s f t H.
  destruct (le_lt_dec 9 f) as [F|F].
  - right. right. left. rewrite (raw0_big s f F) in H. destruct (is_elf f); [auto|discriminate].
  - destruct (Nat.eq_dec s 51) as [->|N51].
    { right. right. right. right. right. do 9 (destruct f as [|f]; [unfold raw0 in H; cbn in H; try discriminate H; injection H as <-; (split; [reflexivity|split; [lia|auto]])|]). lia. }
    destruct (Nat.eq_dec s 45) as [->|N45].
    { right. right. right. right. left. do 9 (destruct f as [|f]; [unfold raw0 in H; cbn in H; try discriminate H; injection H as <-; repeat split; lia|]). lia. }
    destruct (Nat.eq_dec s 21) as [->|N21].
    + right. right. right. left. do 9 (destruct f as [|f]; [unfold raw0 in H; cbn in H; try discriminate H; injection H as <-; repeat split; lia|]). lia.
    + assert (E8 : f = 8 -> (if is_wid s then (if legal0 (TRef (wk s) (ws s)) then Some (TRef (wk s) (ws s)) else None) else None) = Some t).
      { intros ->. unfold raw0 in H. destruct s as [|[|[|[|[|[|s]]]]]]; exact H. }
      destruct (Nat.eq_dec f 8) as [->|N].
      * right. left. specialize (E8 eq_refl). destruct (is_wid s); [|discriminate]. destruct (legal0 (TRef (wk s) (ws s))) eqn:L; [|discriminate].
        injection E8 as <-. auto.
      * destruct (le_lt_dec 6 s) as [S6|S6]; [|left; lia].
        exfalso. apply Nat.eqb_neq in N21. apply Nat.eqb_neq in N45. apply Nat.eqb_neq in N51. do 6 (destruct s as [|s]; [lia|]).
        do 8 (destruct f as [|f]; [unfold raw0 in H; rewrite N21, N45, N51 in H; cbn in H; discriminate|]). lia. Qed.
Lemma elem_cases : forall s t, elem_ty s = Some t -> 10 <= s /\ is_arr s = true /\
  ((t = TSt (ws s) /\ (s-10) mod 6 = 4) \/ t = TInt).
Proof. intros s t H. unfold elem_ty in H. destruct (is_arr s) eqn:A; [|discriminate]. assert (10 <= s).
  { unfold is_arr in A. apply andb_prop in A as [A _]. apply Nat.leb_le, A. }
  split; [assumption|]. split; [reflexivity|]. destruct (Nat.eqb_spec ((s - 10) mod 6) 4); [injection H as <-; auto|].
  destruct (Nat.eqb s aint); [injection H as <-; auto|discriminate]. Qed.

Lemma xcl_f_mono : forall a s b, s < a -> s < b -> xcl_f a s = xcl_f b s.
Proof. induction a as [|a IH]; intros s b A B; [lia|]. destruct b as [|b]; [lia|]. cbn [xcl_f].
  destruct (is_arr s) eqn:R; [|reflexivity]. assert (10 <= s) by (unfold is_arr in R; apply andb_prop in R as [R _]; apply Nat.leb_le, R).
  pose proof (ws_lt s H). rewrite (IH (ws s) b) by lia. reflexivity. Qed.

(** an exclusive leaf of a struct of the table: the struct is one of [xcl] *)
Lemma leaves_xcl : forall kk, kx kk = true -> forall n s p c, In (p, TRef kk c) (leaves_g (members_of raw0 names0) n (TSt s)) -> xcl s = true.
Proof. intros kk Hk. induction n as [|n IH]; intros s p c H; [destruct H|]. cbn [leaves_g] in H. apply in_flat_map in H as [[f t] [M L]].
  apply in_map_iff in L as [[p' t'] [E L]]. cbn [fst snd] in E, L. injection E as _ ->.
  unfold members_of in M. apply in_flat_map in M as [f' [_ M]]. destruct (raw0 s f') as [t0|] eqn:R; [|destruct M].
  destruct M as [M|[]]. injection M as -> ->.
  assert (Lf : forall u, (forall z, u <> TSt z) -> In (p', TRef kk c) (leaves_g (members_of raw0 names0) n u) -> u = TRef kk c).
  { intros u N I. destruct u as [|z|k z].
    - destruct n; cbn in I; destruct I as [I|[]]; discriminate I.
    - exfalso. exact (N z eq_refl).
    - destruct n; cbn in I; destruct I as [I|[]]; injection I as _ -> ->; reflexivity. }
  match type of R with raw0 _ ?g = _ => rename g into fld end.
  destruct (raw0_cases _ _ _ R) as [[S6 F9]|[(-> & W & -> & _)|[[_ El]|[(-> & _ & _)|[(-> & _ & ->)|(-> & _ & _)]]]]].
  - destruct s as [|[|[|[|[|[|s]]]]]]; [| reflexivity | | | |reflexivity|lia].
    all: do 9 (try (destruct fld as [|fld]; [cbn in R; try discriminate R; injection R as <-; try (solve [apply Lf in L; [first [discriminate L|injection L as <- _; discriminate Hk]|intros; discriminate]])|])); try lia.
    all: first [solve [apply Lf in L; [first [discriminate L|injection L as <- _; discriminate Hk]|intros; discriminate]]
               |solve [apply IH in L; unfold xcl in L; cbn in L; discriminate L]].
  - apply Lf in L; [|intros; discriminate]. injection L as Q _. unfold xcl. cbn [xcl_f]. assert (Hw : wk s = KX).
    { assert (Nn : wk s <> KN) by (unfold wk, kdec; destruct ((s - 10) mod 6) as [|[|[|]]]; discriminate).
      rewrite Q in *. destruct kk; try discriminate Hk; [reflexivity|congruence]. }
    rewrite W, Hw. cbn. rewrite !orb_true_r. reflexivity.
  - destruct (elem_cases _ _ El) as (S10 & A & [[-> E4]| ->]).
    + apply IH in L. pose proof (ws_lt _ S10). unfold xcl in *. cbn [xcl_f]. rewrite A, E4. cbn [Nat.eqb andb].
      rewrite (xcl_f_mono s (ws s) (S (ws s))) by lia. rewrite L. rewrite !orb_true_r. reflexivity.
    + apply Lf in L; [discriminate L|intros; discriminate].
  - reflexivity.
  - apply Lf in L; [injection L as <- _; discriminate Hk|intros; discriminate].
  - reflexivity. Qed.
Lemma legal0_wf : forall t, legal0 t = true -> wf_ty_g (members_of raw0 names0) rank0 t = true.
Proof. intros [|s|k s] H; try reflexivity. destruct k; try reflexivity.
  all: cbn [legal0] in H; unfold wf_ty_g; apply negb_true_iff in H; apply negb_true_iff; unfold excl_g;
    apply not_true_iff_false; intro E; apply existsb_exists in E as ((p,t)&I&Q); cbn [snd] in Q; destruct t as [| |k c]; try discriminate Q;
    apply (leaves_xcl _ Q) in I; congruence. Qed.

Lemma t0_names : forall s f t, raw0 s f = Some t -> In (if is_elf f then fE else f) (names0 s).
Proof. intros s f t H. destruct (is_elf f) eqn:E; [cbn; tauto|].
  destruct (raw0_cases _ _ _ H) as [[_ F]|[(-> & _)|[[E1 _]|[(_ & F & _)|[(_ & F & _)|(_ & F & _)]]]]]; [|cbn; tauto|congruence| | |].
  all: cbn; unfold fE; do 9 (destruct f as [|f]; [tauto|]); lia. Qed.
Lemma t0_elem : forall s f, is_elf f = true -> raw0 s f = raw0 s fE.
Proof. intros s f H. assert (9 <= f) by (unfold is_elf in H; apply andb_prop in H as [H _]; apply Nat.leb_le, H).
  rewrite (raw0_big s f H0), (raw0_big s fE (le_n _)), H. reflexivity. Qed.
Lemma t0_nest : forall s f c, raw0 s f = Some (TSt c) -> rank0 c < rank0 s.
Proof. intros s f c H. destruct (raw0_cases _ _ _ H) as [[S6 F9]|[(_ & _ & Q & _)|[[_ El]|[(_ & _ & Q)|[(_ & _ & Q)|(_ & _ & [Q|[Q|Q]])]]]]]; [|discriminate Q| |discriminate Q|discriminate Q|discriminate Q|discriminate Q|discriminate Q].
  - destruct s as [|[|[|[|[|[|s]]]]]]; [| | | | | |lia]; do 9 (destruct f as [|f]; [cbn in H; try discriminate H; injection H as <-; cbn; lia|]); lia.
  - destruct (elem_cases _ _ El) as (S10 & _ & [[Q _]|Q]); [|discriminate Q]. injection Q as ->. pose proof (ws_lt _ S10). unfold rank0.
    destruct (Nat.ltb_spec s 6); [lia|]. destruct (Nat.ltb_spec (ws s) 6); [destruct (Nat.ltb (ws s) 2)|]; lia. Qed.
Lemma t0_int : forall f, raw0 sInt f = None.
Proof. intro f. destruct (raw0 sInt f) as [t|] eqn:E; [|reflexivity].
  destruct (raw0_cases _ _ _ E) as [[_ F]|[(_ & W & _)|[[_ El]|[(Q & _)|[(Q & _)|(Q & _)]]]]]; [|discriminate W|discriminate El|discriminate Q|discriminate Q|discriminate Q].
  do 9 (destruct f as [|f]; [cbn in E; discriminate E|]). lia. Qed.

Definition table0 : Table :=
  {| tfield := raw0; tnames := names0; trank := rank0; tstat := stat0;
     t_names := t0_names; t_elem := t0_elem; t_nest := t0_nest;
     t_cell := eq_refl; t_int := t0_int; tlay := Trace.no_layout |}.

(** positive and negative instances *)
Example arr_ex1 : @field_ty table0 (aid sN) fE = Some (TSt sN). Proof. reflexivity. Qed.
Example arr_ex2 : @field_ty table0 (aid sN) (elf 1000) = Some (TSt sN). Proof. vm_compute. reflexivity. Qed.
Example arr_ex7 : @field_ty table0 sN fE = None. Proof. reflexivity. Qed.
Example box_ex : @field_ty table0 (wid KM sN) ff = Some (TRef KM sN) /\ @field_ty table0 (wid KM sL) ff = None. Proof. split; vm_compute; reflexivity. Qed.

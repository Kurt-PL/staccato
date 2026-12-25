(** KurtTable.v -- a table for a finite list of types, and that it represents them ([KurtTypes.represents]), from a boolean ([tab_ok]).  The list has with a
    type its referents and the types of its fields. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule InstanceWrite InstanceWritten KurtTypes.
Import ListNotations.
Fixpoint kty_eqb (a b:kty) {struct a} : bool :=
  match a, b with
  | KDat, KDat => true
  | KRef k t, KRef k' t' => kd_eqb k k' && kty_eqb t t'
  | KStr d l, KStr d' l' => Nat.eqb d d' && (fix go (l l':list kty) {struct l} : bool := match l, l' with [], [] => true | x::r, y::r' => kty_eqb x y && go r r' | _, _ => false end) l l'
  | KPar i, KPar i' => Nat.eqb i i'
  | _, _ => false end.
Lemma kd_eqb_eq : forall a b, kd_eqb a b = true <-> a = b. Proof. intros [] []; cbn; split; intro H; try reflexivity; discriminate H. Qed.
Lemma kty_eqb_eq : forall a b, kty_eqb a b = true <-> a = b.
Proof. apply (kty_all (fun a => forall b, kty_eqb a b = true <-> a = b)).
  - intros [| | |]; cbn; split; intro H; try reflexivity; discriminate H.
  - intros k t IH [|k' t'| |]; cbn; try (split; intro H; discriminate H). rewrite andb_true_iff, kd_eqb_eq, IH. split; [intros [-> ->]; reflexivity|intro H; injection H; auto].
  - intros d l IH [| |d' l'|]; cbn; try (split; intro H; discriminate H). rewrite andb_true_iff, Nat.eqb_eq.
    assert (G : forall l', (fix go (l l':list kty) {struct l} : bool := match l, l' with [], [] => true | x::r, y::r' => kty_eqb x y && go r r' | _, _ => false end) l l' = true <-> l = l').
    { clear d' l'. induction IH as [|x r Hx _ IHr]; intros [|y r']; try (split; intro H; [discriminate H|discriminate H]); [tauto|]. rewrite andb_true_iff, Hx, IHr. split; [intros [-> ->]; reflexivity|intro H; injection H; auto]. }
    rewrite G. split; [intros [-> ->]; reflexivity|intro H; injection H; auto].
  - intros i [| | |i']; cbn; try (split; intro H; discriminate H). rewrite Nat.eqb_eq. split; [intros ->; reflexivity|intro H; injection H; auto]. Qed.

Section Tab.
Variable fld : nat -> list (nat*kty).
Variable cp : nat -> bool.
Variable tys : list kty.
Fixpoint pos (t:kty) (l:list kty) : nat := match l with [] => 0 | x::r => if kty_eqb x t then 0 else S (pos t r) end.
Definition cell_ (t:kty) : nat := 3 * pos t tys + 6.
Definition str_ (d:nat) (l:list kty) : nat := 3 * pos (KStr d l) tys + 7.
Definition pst_ (i:nat) : nat := 3 * pos (KPar i) tys + 8.
Definition dat_ := 5.
Definition what_ (s:nat) : option code :=
  if Nat.ltb s 6 then None else match nth_error tys ((s - 6) / 3) with
  | None => None
  | Some t => match (s - 6) mod 3, t with 0, _ => Some (CCell t) | 1, KStr d l => Some (CStr d l) | 2, KPar i => Some (CPar i) | _, _ => None end end.
Definition sf (s:nat) : list (nat*ty) := match what_ s with Some (CCell t) => [(1, lty cell_ str_ pst_ cp dat_ t)] | Some (CStr d l) => sfields fld cell_ dat_ d l | _ => [] end.
Definition norm (f:nat) : nat := if is_elf f then fE else f.
Definition assoc (l:list (nat*ty)) (f:nat) : option ty := match find (fun p => Nat.eqb (fst p) f) l with Some p => Some (snd p) | None => None end.
Definition rf (s f:nat) : option ty := assoc (sf s) (norm f).
Definition rn_ (s:nat) : list nat := map fst (sf s).
(** the rank of a struct: above those of its fields *)
Fixpoint rk (n:nat) (t:ty) : nat := match n with 0 => 0 | S n => match t with TSt s => S (fold_right (fun p r => Nat.max (rk n (snd p)) r) 0 (sf s)) | _ => 0 end end.
Definition rank_ (s:nat) : nat := rk (2 * length tys + 2) (TSt s).
Definition codes : list nat := flat_map (fun i => [3*i+6; 3*i+7; 3*i+8]) (seq 0 (length tys)).
Definition mem (t:kty) : bool := existsb (kty_eqb t) tys.
Definition list_eqb (a b:list (nat*ty)) : bool := Nat.eqb (length a) (length b) && forallb (fun z => Nat.eqb (fst (fst z)) (fst (snd z)) && ty_eqb (snd (fst z)) (snd (snd z))) (combine a b).
Definition tab_ok : bool :=
  (fix nd (l:list kty) : bool := match l with [] => true | x::r => negb (existsb (kty_eqb x) r) && nd r end) tys &&
  forallb (fun s => forallb (fun p => Nat.eqb (norm (fst p)) (fst p)) (sf s) && list_eqb (members_of rf rn_ s) (sf s) &&
     forallb (fun p => match snd p with TSt c => Nat.ltb (rank_ c) (rank_ s) | _ => true end) (sf s)) codes &&
  forallb (fun t => match t with KRef _ u => mem u | KStr d l => forallb (fun ft => mem (at_args l (snd ft))) (fld d) | _ => true end) tys.
Hypothesis Ok : tab_ok = true.

Lemma ok3 : (forall s, In s codes -> (forall p, In p (sf s) -> norm (fst p) = fst p) /\ members_of rf rn_ s = sf s /\
    (forall p, In p (sf s) -> match snd p with TSt c => rank_ c < rank_ s | _ => True end)) /\
  (forall t, In t tys -> match t with KRef _ u => In u tys | KStr d l => forall ft, In ft (fld d) -> In (at_args l (snd ft)) tys | _ => True end) /\ NoDup tys.
Proof.
  assert (Mm : forall t, mem t = true -> In t tys) by (intros t H; unfold mem in H; apply existsb_exists in H as (u & I & E); apply kty_eqb_eq in E; subst; exact I).
  unfold tab_ok in Ok. apply andb_prop in Ok as [H C]. apply andb_prop in H as [A B]. split; [|split].
  - intros s I. rewrite forallb_forall in B. specialize (B s I). apply andb_prop in B as [B B3]. apply andb_prop in B as [B1 B2]. rewrite forallb_forall in B1, B3. repeat split.
    + intros p J. apply Nat.eqb_eq, (B1 p J).
    + revert B2. generalize (members_of rf rn_ s) (sf s). induction l as [|[x t] a IH]; intros [|[y u] b] H; try discriminate H; [reflexivity|]. unfold list_eqb in *. cbn [length combine forallb fst snd] in H.
      apply andb_prop in H as [L H]. apply andb_prop in H as [H R]. apply andb_prop in H as [E1 E2]. apply Nat.eqb_eq in E1. apply ty_eqb_eq in E2. subst. f_equal. apply IH. rewrite R, andb_true_r. exact L.
    + intros p J. specialize (B3 p J). destruct (snd p); try exact I0; try exact Logic.I. apply Nat.ltb_lt, B3.
  - intros t I. rewrite forallb_forall in C. specialize (C t I). destruct t as [|k u|d l|b i]; try exact Logic.I; [exact (Mm _ C)|]. intros ft J. rewrite forallb_forall in C. exact (Mm _ (C ft J)).
  - clear - A. induction tys as [|x r IH]; [constructor|]. apply andb_prop in A as [A1 A2]. constructor; [|exact (IH A2)]. intro I. apply negb_true_iff in A1. assert (E : existsb (kty_eqb x) r = true) by (apply existsb_exists; exists x; split; [exact I|apply kty_eqb_eq; reflexivity]). congruence. Qed.
Lemma pos_nth : forall t l, In t l -> nth_error l (pos t l) = Some t.
Proof. intros t l. induction l as [|x r IH]; intro I; [destruct I|]. cbn [pos]. destruct (kty_eqb x t) eqn:E; [apply kty_eqb_eq in E; subst; reflexivity|]. destruct I as [->|I]; [exfalso; assert (kty_eqb t t = true) by (apply kty_eqb_eq; reflexivity); congruence|exact (IH I)]. Qed.
Lemma what_at : forall i r, r < 3 -> what_ (3*i+6+r) = match nth_error tys i with None => None | Some t => match r, t with 0, _ => Some (CCell t) | 1, KStr d l => Some (CStr d l) | 2, KPar j => Some (CPar j) | _, _ => None end end.
Proof. intros i r L. unfold what_. destruct (Nat.ltb_spec (3*i+6+r) 6); [lia|]. replace (3*i+6+r-6) with (r + i*3) by lia. rewrite Nat.div_add, Nat.Div0.mod_add, (Nat.div_small r 3 L), (Nat.mod_small r 3 L) by lia. reflexivity. Qed.
Lemma what_cell : forall t, In t tys -> what_ (cell_ t) = Some (CCell t).
Proof. intros t I. unfold cell_. replace (3 * pos t tys + 6) with (3 * pos t tys + 6 + 0) by lia. rewrite what_at by lia. rewrite (pos_nth t tys I). reflexivity. Qed.
Lemma what_str : forall d l, In (KStr d l) tys -> what_ (str_ d l) = Some (CStr d l).
Proof. intros d l I. unfold str_. replace (3 * pos (KStr d l) tys + 7) with (3 * pos (KStr d l) tys + 6 + 1) by lia. rewrite what_at by lia. rewrite (pos_nth _ tys I). reflexivity. Qed.
Lemma what_pst : forall i, In (KPar i) tys -> what_ (pst_ i) = Some (CPar i).
Proof. intros i I. unfold pst_. replace (3 * pos (KPar i) tys + 8) with (3 * pos (KPar i) tys + 6 + 2) by lia. rewrite what_at by lia. rewrite (pos_nth _ tys I). reflexivity. Qed.
Lemma what_inv : forall s c, what_ s = Some c -> In s codes /\ match c with CCell t => In t tys /\ s = cell_ t | CStr d l => In (KStr d l) tys /\ s = str_ d l | CPar i => In (KPar i) tys /\ s = pst_ i end.
Proof. intros s c H. destruct (Nat.ltb_spec s 6) as [L|L]; [unfold what_ in H; apply Nat.ltb_lt in L; rewrite L in H; discriminate H|].
  pose proof (Nat.div_mod (s-6) 3 ltac:(lia)) as D. pose proof (Nat.mod_upper_bound (s-6) 3 ltac:(lia)) as M. set (i := (s-6)/3) in *. set (r := (s-6) mod 3) in *.
  assert (Es : s = 3*i+6+r) by lia. rewrite Es in H |- *. rewrite (what_at i r M) in H. destruct (nth_error tys i) as [t|] eqn:E; [|discriminate H].
  assert (It : In t tys) by exact (nth_error_In _ _ E). assert (Li : i < length tys) by (apply nth_error_Some; congruence).
  assert (Ep : pos t tys = i). { destruct ok3 as (_ & _ & N). apply (proj1 (NoDup_nth_error tys) N); [apply nth_error_Some; rewrite (pos_nth t tys It); discriminate|]. rewrite (pos_nth t tys It), E. reflexivity. }
  split.
  - unfold codes. apply in_flat_map. exists i. split; [apply in_seq; lia|]. destruct r as [|[|[|r]]]; [left|right; left|right; right; left|]; lia.
  - destruct r as [|[|[|r]]]; [| | |lia].
    + injection H as <-. split; [exact It|]. unfold cell_. rewrite Ep. lia.
    + destruct t as [| |d l|]; try discriminate H. injection H as <-. split; [exact It|]. unfold str_. rewrite Ep. lia.
    + destruct t as [| | |j]; try discriminate H. injection H as <-. split; [exact It|]. unfold pst_. rewrite Ep. lia. Qed.
Lemma sf_code : forall s p, In p (sf s) -> In s codes.
Proof. intros s p I. unfold sf in I. destruct (what_ s) as [c|] eqn:W; [exact (proj1 (what_inv s c W))|destruct I]. Qed.
Lemma assoc_in : forall l f u, assoc l f = Some u -> In (f,u) l.
Proof. intros l f u H. unfold assoc in H. destruct (find _ l) as [[g w]|] eqn:E; [|discriminate H]. injection H as <-. apply find_some in E as [I E]. cbn in *. apply Nat.eqb_eq in E. subst. exact I. Qed.
Lemma norm_norm : forall f, norm (norm f) = norm f. Proof. intro f. unfold norm. destruct (is_elf f) eqn:E; [reflexivity|rewrite E; reflexivity]. Qed.
Definition tab : Table.
Proof. refine {| tfield := rf; tnames := rn_; trank := rank_; tstat := fun _ => TInt; tlay := Trace.no_layout |}.
  - intros s f t H. apply assoc_in in H. exact (in_map fst _ _ H).
  - intros s f E. unfold rf, norm. rewrite E, is_elf_fE. reflexivity.
  - intros s f c H. apply assoc_in in H. exact (proj2 (proj2 (proj1 ok3 s (sf_code _ _ H))) _ H).
  - reflexivity.
  - reflexivity. Defined.
#[local] Existing Instance tab.
Theorem tab_represents : (forall d, NoDup (map fst (fld d)) /\ (forall ft, In ft (fld d) -> is_elf (fst ft) = true -> fst ft = fE)) ->
  represents fld cell_ str_ pst_ cp dat_ what_ (fun t => In t tys).
Proof. intro Fd. destruct ok3 as (K1 & K2 & _). constructor.
  - exact what_cell.
  - exact what_str.
  - exact what_pst.
  - intros s i H. exact (proj1 (proj2 (what_inv _ _ H))).
  - intros s c H. pose proof (proj2 (what_inv _ _ H)) as Z. destruct c; exact (proj2 Z).
  - reflexivity.
  - reflexivity.
  - intros t H. unfold cell_, sInt in H. lia.
  - intros d l H. unfold str_, sInt in H. lia.
  - intros s f u H. change (rf s f = Some u) in H. apply assoc_in in H. unfold sf in H. destruct (what_ s) as [[t|d l|i]|] eqn:W; [| |destruct H|destruct H].
    + pose proof (proj2 (what_inv _ _ W)) as Z. exists t. split; [exact (proj1 Z)|left; exact (proj2 Z)].
    + destruct (proj2 (what_inv _ _ W)) as [It ->]. exists (KStr d l). split; [exact It|]. right. eauto.
  - intros t It. change (members_of rf rn_ (cell_ t) = [(1, lty cell_ str_ pst_ cp dat_ t)]). rewrite (proj1 (proj2 (K1 _ (proj1 (what_inv _ _ (what_cell t It)))))). unfold sf. rewrite (what_cell t It). reflexivity.
  - intros d l It. change (members_of rf rn_ (str_ d l) = sfields fld cell_ dat_ d l). rewrite (proj1 (proj2 (K1 _ (proj1 (what_inv _ _ (what_str d l It)))))). unfold sf. rewrite (what_str d l It). reflexivity.
  - intros k t It. exact (K2 _ It).
  - intros d l ft It I. exact (K2 _ It ft I).
  - exact Fd.
  - intros k p t H. change (stat_ty k) with TInt in H. destruct p; [injection H as <-; exact Logic.I|discriminate H]. Qed.
End Tab.

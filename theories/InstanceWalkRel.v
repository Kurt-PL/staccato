(** InstanceWalkRel.v -- the walk simulation between a generic body and an instance whose type arguments have several reference constituents: a statement
    on a value of a type parameter stands against a group of statements, one per constituent.  The invariant [Inv]: every item of the instance's
    facts has an image in the generic facts, under maps of positions, names and accesses.  It ends in [FactMaps.fhom] ([inv_fhom]) and, with
    [InstanceFrame.instance_frame], in the acceptance of the instance ([instance_accepted]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule LeadsMap FactMaps CrossRoutes.
From Staccato Require Images.
Import ListNotations.
Set Implicit Arguments.

(* ====================== 1. the names ====================== *)
Section Names.
Context {TB:Table}.
(** [vs v]: the constituents of the variable [v] of the generic body; [mv]: back.  A name that stands for no value of a type parameter has one *)
Variables (vs : nat -> list nat) (mv : nat -> nat).
(** [am t]: the same for the parameters of the callee of the [t]th call of the body, whose names are the callee's own; [am 0], for the body's *)
Variable am : nat -> nat -> nat.
(** the instance may have calls that stand for nothing in the generic body: [ins t], the [t]th call of the instance is one; otherwise it is the
    [tm t]th of the generic body.  What such a call yields counts as immortal storage, of whose dependences [Ez] says some that the generic body has *)
Variables (ins : nat -> bool) (tm : nat -> nat) (Ez : list edge).
(** the variables of the generic body that stand for data in the instance: no reference made depends on what they hold ([DataVars]) *)
Variable nev : nat -> Prop.
Definition valid (x:nat) : Prop := In x (vs (mv x)).

Definition phi (h:hid) : hid :=
  match h with HVar f x => HVar f (mv x) | HArg f t p => HArg f (tm t) (am (tm t) p) | HRes f t => if ins t then HStat else HRes f (tm t) | _ => h end.
(** what is yielded by a call that stands for nothing *)
Definition idle (h:hid) : bool := match h with HRes _ t => ins t | _ => false end.
(** a holder of whose lifetime the generic body need say nothing *)
Definition free (h:hid) : Prop := idle h = true \/ match h with HVar _ x => valid x /\ nev (mv x) | _ => False end.
Abbreviation nm := (FactMaps.nm phi).
Definition mb (b:Rule.base) : Rule.base := match b with BVar f x => BVar f (mv x) | _ => b end.
Definition pe (pos:nat->nat) (o:nat*nat) : nat*nat := (fst o, pos (snd o)).
Definition mchi (pos:nat->nat) (c:nat + option nat) : nat + option nat := match c with inl b => inl b | inr e => inr (option_map pos e) end.
Definition mapC (pos:nat->nat) (c:cover) : cover := mkC (phi (chid c)) (pos (clo c)) (mchi pos (chi_blk c)) (option_map pos (cseq c)).
Definition mapB (pos:nat->nat) (b:blk) : blk := mkB (bpar b) (bloop b) (pos (bs b)) (pos (be b)).
(** [p] is strict at [q]: whatever is below [q] stays below it *)
Definition stp (pos:nat->nat) (q:nat) : Prop := q = 0 \/ pos (q-1) < pos q.
Definition hrel (pos:nat->nat) (h h':hold) : Prop :=
  hpos h' = pos (hpos h) /\ hbase h' = mb (hbase h) /\ hpath h' = hpath h /\ htr h' = htr h /\ hnode h' = nm (hnode h) /\
  hblk h' = hblk h /\ hborn h' = option_map (pe pos) (hborn h).
Definition mle (m m':mode) : Prop := forall t, clash m t = true -> clash m' t = true.
Definition arel (pos:nat->nat) (a a':access) : Prop :=
  apos a' = pos (apos a) /\ abase a' = mb (abase a) /\ is_prefix (apath a') (apath a) = true /\ mle (amode a) (amode a').

(* ---------- what is recorded lies at or below [n] ---------- *)
Definition oleb (o:option nat) (n:nat) : Prop := match o with Some q => q <= n | None => True end.
Record bnd (n:nat) (x:facts) : Prop := {
  b_A : forall a, In a (fA x) -> apos a <= n;
  b_H : forall h, In h (fH x) -> hpos h <= n /\ (forall bo so, hborn h = Some (bo,so) -> so <= n /\ (~ In star (hpath h) -> so < n \/ so <= n));
  b_C : forall c, In c (fC x) -> clo c <= n /\ oleb (cseq c) n /\ (forall e, chi_blk c = inr e -> oleb e n);
  b_B : forall i, bs (blook x i) <= n /\ be (blook x i) <= n }.

(* ====================== 2. the invariant of the facts ====================== *)
(** the ways of the instance have their images among the generic ones; what the generic ones say of a place, the instance's say of the last
    position that has it as its image.  An object of the generic walk that is never destroyed is so in the instance's *)
Definition way_to (O:list nat) (pos:nat->nat) (x y:facts) (r:way) : Prop :=
  match r with
  | Also p q => p < q <= fpos x /\ lastp pos p /\ In (Also (pos p) (pos q)) (falt y)
  | Goto p q => p < q <= fpos x /\ lastp pos p /\ In (Goto (pos p) (pos q)) (falt y)
  | Leave p f l => p <= fpos x /\ In (Leave (pos p) f l) (falt y)
  | Stop p => p <= fpos x
  | Catch i f l q => (i < fnblk x /\ ~ In i O) /\ q <= fpos x /\ In (Catch i f l (pos q)) (falt y)
  | _ => True end.
Definition way_fro (pos:nat->nat) (x:facts) (r:way) : Prop :=
  match r with
  | Goto p' _ => exists p q, p < q <= fpos x /\ lastp pos p /\ pos p = p' /\ In (Goto p q) (falt x)
  | Leave p' _ _ | Stop p' => exists p, p <= fpos x /\ lastp pos p /\ pos p = p' /\ left x p
  | Stay b s => exists p, p <= fpos x /\ stp pos p /\ pos p = s /\ In (Stay b p) (falt x)
  | _ => True end.
Definition way_ok (O:list nat) (pos:nat->nat) (x y:facts) : Prop :=
  Forall (fun i => i < fnblk x) O /\ (forall r, In r (falt x) -> way_to O pos x y r) /\ (forall r, In r (falt y) -> way_fro pos x r).
(** [k = 0]: a statement has begun, and none has left at the present position *)
Definition steps (k:nat) (pos:nat->nat) (x:facts) : Prop :=
  (forall p, pos (S p) <= S (pos p)) /\ (forall i, i < fnblk x -> 1 <= bs (blook x i)) /\ (k = 0 -> forall p, left x p -> p < fpos x).
Lemma left_same : forall x x' p, falt x' = falt x -> left x' p <-> left x p.
Proof. intros x x' p E. unfold left. rewrite E. reflexivity. Qed.
Lemma way_move : forall O O' pos pos' x x' y y', way_ok O pos x y ->
  (forall p, p <= fpos x -> pos' p = pos p) ->
  (forall p, p <= fpos x -> (p < fpos x \/ left x p) -> lastp pos p -> lastp pos' p) ->
  fpos x <= fpos x' -> fnblk x <= fnblk x' -> (forall i, i < fnblk x -> ~ In i O -> ~ In i O') ->
  (Forall (fun i => i < fnblk x) O -> Forall (fun i => i < fnblk x') O') -> falt x' = falt x -> falt y' = falt y -> way_ok O' pos' x' y'.
Proof. intros O O' pos pos' x x' y y' (W & A & B) Ep El L1 L2 Oi Ow Ex Ey. split; [exact (Ow W)|]. split.
  - intros r I. rewrite Ex in I. pose proof (A r I) as H. destruct r as [p q|p q|p f l|p|i f l q|b s|f9 o9 b9 s9|f9 o9 p9]; cbn [way_to] in *; try exact Logic.I; try rewrite Ey.
    + destruct H as (H1 & H2 & H3). rewrite !Ep by lia. split; [lia|]. split; [apply El; [lia|lia|exact H2]|exact H3].
    + destruct H as (H1 & H2 & H3). rewrite !Ep by lia. split; [lia|]. split; [apply El; [lia|lia|exact H2]|exact H3].
    + destruct H as (H1 & H2). rewrite Ep by exact H1. split; [lia|exact H2].
    + lia.
    + destruct H as ((H1 & H2) & H3 & H4). rewrite Ep by exact H3. split; [split; [lia|exact (Oi i H1 H2)]|]. split; [lia|exact H4].
  - intros r I. rewrite Ey in I. pose proof (B r I) as H. destruct r as [p q|p q|p f l|p|i f l q|b s|f9 o9 b9 s9|f9 o9 p9]; cbn [way_fro] in *; try exact Logic.I.
    + destruct H as (p0 & q0 & H1 & H2 & H3 & H4). exists p0, q0. rewrite Ex, Ep by lia. split; [lia|]. split; [apply El; [lia|lia|exact H2]|]. split; assumption.
    + destruct H as (p0 & H1 & H2 & H3 & H4). exists p0. rewrite Ep by exact H1. split; [lia|]. split; [apply El; [exact H1|right; exact H4|exact H2]|]. split; [exact H3|]. apply (left_same x); assumption.
    + destruct H as (p0 & H1 & H2 & H3 & H4). exists p0. rewrite Ep by exact H1. split; [lia|]. split; [apply El; [exact H1|right; exact H4|exact H2]|]. split; [exact H3|]. apply (left_same x); assumption.
    + destruct H as (p0 & H1 & H2 & H3 & H4). exists p0. rewrite Ex, Ep by exact H1. split; [lia|]. split; [|split; assumption].
      destruct H2 as [->|H2]; [left; reflexivity|right]. rewrite !Ep by lia. exact H2. Qed.
Lemma left_le : forall O pos x y p, way_ok O pos x y -> left x p -> p <= fpos x.
Proof. intros O pos x y p (_ & A & _) [I|(f & l & I)]; pose proof (A _ I) as H; cbn [way_to] in H; [exact H|exact (proj1 H)]. Qed.
Record Inv (k:nat) (O:list nat) (pos:nat->nat) (AP:list nat) (x y:facts) : Prop := {
  i_mono : forall p q, p <= q -> pos p <= pos q;
  i_zero : pos 0 = 0;
  i_one : pos 0 < pos 1;
  i_shift : forall q, fpos x <= q -> pos q = fpos y + (q - fpos x);
  i_fpos : 1 <= fpos x;
  i_nb : fnblk x = fnblk y;
  i_blk : forall i, blook y i = mapB pos (blook x i);
  i_fresh : forall i, fnblk x <= i -> blook x i = mkB None false 0 0;
  i_bs : forall i, bs (blook x i) <= fpos x -> stp pos (bs (blook x i));
  i_be : forall i, i < fnblk x -> ~ In i O -> 1 <= be (blook x i) < fpos x /\ pos (be (blook x i)) < pos (S (be (blook x i)));
  i_bad : fbad x = true -> fbad y = true;
  i_fend : fend x = [] /\ fend y = [] /\ way_ok O pos x y /\ steps k pos x;
  i_E : forall a b, In (a,b) (fE_ x) -> depends (Ez ++ fE_ y) (nm a) (nm b);
  i_C : forall c, In c (fC x) -> In (mapC pos c) (fC y) \/ free (chid c);
  i_len : length AP = length (fA x);
  i_A : forall i a, nth_error (fA x) i = Some a ->
          exists j a', nth_error AP i = Some j /\ nth_error (fA y) j = Some a' /\ arel pos a a';
  i_H : forall h, In h (fH x) -> exists h', In h' (fH y) /\ hrel pos h h' /\ nth_error AP (hown h) = Some (hown h') /\
          (forall i j, nth_error AP i = Some j -> hown h < i -> hown h' < j) /\
          (forall bo so, hborn h = Some (bo,so) -> ~ In star (hpath h) -> stp pos so);
  i_k : k <= 1;
  i_bnd : bnd (k + fpos x) x }.

(* ---------- the generic facts only grow ---------- *)
Record grows (y y':facts) : Prop := {
  g_fpos : fpos y' = fpos y; g_nb : fnblk y' = fnblk y; g_blk : forall i, blook y' i = blook y i;
  g_bad : fbad y = true -> fbad y' = true; g_fend : fend y' = fend y;
  g_E : incl (fE_ y) (fE_ y'); g_C : incl (fC y) (fC y'); g_H : incl (fH y) (fH y');
  g_A : exists l, fA y' = fA y ++ l;
  g_alt : falt y' = falt y }.
Lemma grows_refl : forall y, grows y y.
Proof. intro y. constructor; auto using incl_refl. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma grows_trans : forall a b c, grows a b -> grows b c -> grows a c.
Proof. intros a b c [P1 P2 P3 P4 P5 P6 P7 P8 [l P9] P10] [Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 [m Q9] Q10]. constructor.
  - congruence.
  - congruence.
  - intro i. rewrite Q3. apply P3.
  - auto.
  - congruence.
  - eapply incl_tran; eassumption.
  - eapply incl_tran; eassumption.
  - eapply incl_tran; eassumption.
  - exists (l ++ m). rewrite Q9, P9, app_assoc. reflexivity.
  - congruence. Qed.
Lemma grows_E : forall y e, grows y (with_E e y).
Proof. intros. constructor; cbn; auto using incl_refl. apply incl_appl, incl_refl. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma grows_C : forall y c, grows y (with_C c y).
Proof. intros. constructor; cbn; auto using incl_refl. apply incl_appl, incl_refl. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma grows_A : forall y a, grows y (with_A a y).
Proof. intros. constructor; cbn; auto using incl_refl. exists [a]. reflexivity. Qed.
Lemma grows_acc : forall y b p m, grows y (acc y b p m).
Proof. intros. apply grows_A. Qed.
Lemma grows_H : forall y h, grows y (with_H h y).
Proof. intros. constructor; cbn; auto using incl_refl. apply incl_appl, incl_refl. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma grows_bad : forall y, grows y (with_bad y).
Proof. intros. constructor; cbn; auto using incl_refl. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma grows_nth : forall y y' j a, grows y y' -> nth_error (fA y) j = Some a -> nth_error (fA y') j = Some a.
Proof. intros y y' j a G H. destruct (g_A G) as [l E]. rewrite E. rewrite nth_error_app1; [exact H|]. apply nth_error_Some. congruence. Qed.
Lemma dep_incl : forall E F a b, incl E F -> depends E a b -> depends F a b.
Proof. intros E F a b I H. induction H as [u v H|u|u v w _ IH1 _ IH2]; [apply rt_step, I, H|apply rt_refl|eapply rt_trans; eassumption]. Qed.

Lemma inv_grows : forall k O pos AP x y y', Inv k O pos AP x y -> grows y y' -> Inv k O pos AP x y'.
Proof. intros k O pos AP x y y' V0 G. pose proof V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; auto.
  - intros q Q. rewrite (g_fpos G). exact (P4 q Q).
  - rewrite (g_nb G). exact P6.
  - intro i. rewrite (g_blk G). apply P7.
  - intro Q. exact (g_bad G (P11 Q)).
  - destruct P12 as (F1 & F2 & F3 & F4). split; [exact F1|]. split; [rewrite (g_fend G); exact F2|]. split; [|exact F4]. eapply way_move; [exact F3|auto|auto|apply le_n|apply le_n|auto|auto|reflexivity|exact (g_alt G)].
  - intros a b H. refine (dep_incl _ (P13 a b H)). apply incl_app; [apply incl_appl, incl_refl|apply incl_appr, (g_E G)].
  - intros c H. destruct (P14 c H) as [Q|Q]; [left; exact (g_C G _ Q)|right; exact Q].
  - intros i a H. destruct (P16 i a H) as (j & a' & Q1 & Q2 & Q3). exists j, a'. split; [exact Q1|]. split; [exact (grows_nth _ G Q2)|exact Q3].
  - intros h H. destruct (P17 h H) as (h' & Q1 & Q2). exists h'. split; [exact (g_H G _ Q1)|exact Q2]. Qed.

(* ---------- the instance adds an item that has an image ---------- *)
Lemma bnd_le : forall n m x, bnd n x -> n <= m -> bnd m x.
Proof. intros n m x [A H C B] L. constructor.
  - intros a I. specialize (A a I). lia.
  - intros h I. destruct (H h I) as [P Q]. split; [lia|]. intros bo so E. destruct (Q bo so E) as [R _]. split; [lia|]. intros _. right. lia.
  - intros c I. destruct (C c I) as (P & Q & R). split; [lia|]. split; [destruct (cseq c); cbn in *; [lia|exact Logic.I]|].
    intros e E. specialize (R e E). destruct e; cbn in *; [lia|exact Logic.I].
  - intro i. destruct (B i). lia. Qed.
Lemma add_E0 : forall k O pos AP x y e, Inv k O pos AP x y -> (forall a b, In (a,b) e -> depends (Ez ++ fE_ y) (nm a) (nm b)) ->
  Inv k O pos AP (with_E e x) y.
Proof. intros k O pos AP x y e V0 H. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; auto.
  - intros a b I. cbn in I. apply in_app_iff in I as [I|I]; [exact (P13 _ _ I)|exact (H _ _ I)].
  - destruct P18. constructor; assumption. Qed.
Lemma add_E : forall k O pos AP x y e, Inv k O pos AP x y -> (forall a b, In (a,b) e -> depends (fE_ y) (nm a) (nm b)) ->
  Inv k O pos AP (with_E e x) y.
Proof. intros k O pos AP x y e V0 H. apply add_E0; [exact V0|]. intros a b I. exact (dep_incl (incl_appr Ez (incl_refl _)) (H a b I)). Qed.
Lemma add_C0 : forall k O pos AP x y c, Inv k O pos AP x y -> In (mapC pos c) (fC y) \/ free (chid c) ->
  clo c <= k + fpos x -> oleb (cseq c) (k + fpos x) -> (forall e, chi_blk c = inr e -> oleb e (k + fpos x)) ->
  Inv k O pos AP (with_C c x) y.
Proof. intros k O pos AP x y c V0 H B1 B2 B3. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; auto.
  - intros d I. cbn in I. apply in_app_iff in I as [I|[<-|[]]]; [exact (P14 _ I)|exact H].
  - destruct P18 as [QA QH QC QB]. constructor; auto. intros d I. cbn in I. apply in_app_iff in I as [I|[<-|[]]]; [exact (QC _ I)|].
    split; [exact B1|]. split; [exact B2|exact B3]. Qed.
Lemma add_C : forall k O pos AP x y c, Inv k O pos AP x y -> In (mapC pos c) (fC y) ->
  clo c <= k + fpos x -> oleb (cseq c) (k + fpos x) -> (forall e, chi_blk c = inr e -> oleb e (k + fpos x)) ->
  Inv k O pos AP (with_C c x) y.
Proof. intros k O pos AP x y c V0 H. apply add_C0; [exact V0|left; exact H]. Qed.
Lemma add_A : forall k O pos AP x y a j a', Inv k O pos AP x y -> nth_error (fA y) j = Some a' -> arel pos a a' -> apos a <= k + fpos x ->
  (forall h k, In h (fH x) -> nth_error AP (hown h) = Some k -> k < j) ->
  Inv k O pos (AP ++ [j]) (with_A a x) y.
Proof. intros k O pos AP x y a j a' V0 N R B K. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; auto.
  - cbn. rewrite !length_app, P15. reflexivity.
  - intros i b I. cbn in I. destruct (Nat.lt_ge_cases i (length (fA x))) as [L|L].
    + rewrite nth_error_app1 in I by exact L. destruct (P16 i b I) as (j0 & b' & Q1 & Q2 & Q3). exists j0, b'.
      split; [rewrite nth_error_app1; [exact Q1|apply nth_error_Some; congruence]|]. auto.
    + rewrite nth_error_app2 in I by exact L. assert (i = length (fA x)) by
        (destruct (i - length (fA x)) as [|n] eqn:E; [lia|cbn in I; destruct n; discriminate I]). subst i. rewrite Nat.sub_diag in I. injection I as <-.
      exists j, a'. split; [rewrite nth_error_app2 by lia; rewrite P15, Nat.sub_diag; reflexivity|]. auto.
  - intros h I. cbn in I. destruct (P17 h I) as (h' & Q1 & Q2 & Q3 & Q4 & Q5). exists h'. split; [exact Q1|]. split; [exact Q2|].
    split; [rewrite nth_error_app1; [exact Q3|apply nth_error_Some; congruence]|]. split; [|exact Q5].
    intros i m Ni Li. destruct (Nat.lt_ge_cases i (length AP)) as [L|L].
    + rewrite nth_error_app1 in Ni by exact L. exact (Q4 i m Ni Li).
    + rewrite nth_error_app2 in Ni by exact L. destruct (i - length AP) as [|n] eqn:E; [|cbn in Ni; destruct n; discriminate Ni].
      injection Ni as <-. exact (K h (hown h') I Q3).
  - destruct P18 as [QA QH QC QB]. constructor; auto. intros b I. cbn in I. apply in_app_iff in I as [I|[<-|[]]]; [exact (QA _ I)|exact B]. Qed.
Lemma add_H : forall k O pos AP x y h h', Inv k O pos AP x y -> In h' (fH y) -> hrel pos h h' -> nth_error AP (hown h) = Some (hown h') ->
  (forall i j, nth_error AP i = Some j -> hown h < i -> hown h' < j) ->
  hpos h <= k + fpos x -> (forall bo so, hborn h = Some (bo,so) -> so <= k + fpos x /\ (~ In star (hpath h) -> stp pos so)) ->
  Inv k O pos AP (with_H h x) y.
Proof. intros k O pos AP x y h h' V0 I R N K B1 B2. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; auto.
  - intros g J. cbn in J. apply in_app_iff in J as [J|[<-|[]]]; [exact (P17 _ J)|]. exists h'. repeat split; try assumption; try apply R.
    intros bo so E. exact (proj2 (B2 bo so E)).
  - destruct P18 as [QA QH QC QB]. constructor; auto. intros g J. cbn in J. apply in_app_iff in J as [J|[<-|[]]]; [exact (QH _ J)|].
    split; [exact B1|]. intros bo so E. destruct (B2 bo so E) as [L _]. split; [exact L|]. intros _. right. exact L. Qed.
Lemma add_bad : forall k O pos AP x y, Inv k O pos AP x y -> fbad y = true -> Inv k O pos AP (with_bad x) y.
Proof. intros k O pos AP x y [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18] B. constructor; auto. destruct P18. constructor; assumption. Qed.

(* ---------- positions ---------- *)
(** both tick: the map stays *)
Lemma tick_both : forall k O pos AP x y, Inv k O pos AP x y -> Inv 0 O pos AP (tickw x) (tickw y).
Proof. intros k O pos AP x y V0. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; cbn [tickw fpos fnblk fbad fend fE_ fC fA fH]; auto.
  - intros q Q. rewrite P4 by lia. lia.
  - intros i B. change (bs (blook x i) <= S (fpos x)) in B. change (stp pos (bs (blook x i))).
    destruct (Nat.eq_dec (bs (blook x i)) (S (fpos x))) as [E|E]; [|apply P9; lia].
    rewrite E. right. replace (S (fpos x) - 1) with (fpos x) by lia. rewrite !P4 by lia. lia.
  - intros i L N. destruct (P10 i L N) as [A B]. change (1 <= be (blook x i) < S (fpos x) /\ pos (be (blook x i)) < pos (S (be (blook x i)))).
    split; [lia|exact B].
  - destruct P12 as (F1 & F2 & F3 & (S1 & S2 & S3)). split; [exact F1|]. split; [exact F2|]. split; [eapply way_move; [exact F3|auto|auto|cbn; lia|apply le_n|auto|auto|reflexivity|reflexivity]|].
    split; [exact S1|]. split; [exact S2|]. intros _ p Lp. change (left x p) in Lp. change (p < S (fpos x)). exact (le_n_S _ _ (left_le F3 Lp)).
  - apply (@bnd_le (k + fpos x)); [destruct P18; constructor; assumption|change (k + fpos x <= S (fpos x)); lia]. Qed.
(** the instance alone ticks, inside a group: the map is lowered above the old position *)
Definition lower (p:nat) (pos:nat->nat) : nat -> nat := fun q => if q <=? p then pos q else pos q - 1.
Lemma lower_low : forall p pos q, q <= p -> lower p pos q = pos q.
Proof. intros p pos q H. unfold lower. apply Nat.leb_le in H. rewrite H. reflexivity. Qed.
Lemma inv_tick_x : forall O pos AP x y, Inv 0 O pos AP x y -> Inv 0 O (lower (fpos x) pos) AP (tickw x) y.
Proof. intros O pos AP x y V0. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18].
  set (p := fpos x). assert (Pp : pos p = fpos y) by (unfold p; rewrite P4 by lia; lia).
  assert (PS : forall q, p < q -> pos q = fpos y + (q - p)) by (intros q Q; unfold p in *; rewrite P4 by lia; lia).
  assert (LS : forall q, p < q -> lower p pos q = fpos y + (q - S p)).
  { intros q Q. unfold lower. destruct (Nat.leb_spec q p); [lia|]. rewrite PS by exact Q. lia. }
  assert (LL : forall q, q <= p -> lower p pos q = pos q) by (intros; apply lower_low; assumption).
  destruct P18 as [TA TH TC Tbk]. change (0 + fpos x) with p in TA, TH, TC, Tbk.
  assert (ST : forall q, q <= p -> stp pos q -> stp (lower p pos) q).
  { intros q Q [->|S0]; [left; reflexivity|right]. rewrite !LL by lia. exact S0. }
  constructor; cbn [tickw fpos fnblk fbad fend fE_ fC fA fH].
  - intros a b L. unfold lower. destruct (Nat.leb_spec a p), (Nat.leb_spec b p); try lia.
    + exact (P1 _ _ L).
    + assert (pos a <= pos p) by (apply P1; lia). rewrite (PS b) by lia. lia.
    + pose proof (P1 a b L). lia.
  - rewrite LL by lia. exact P2.
  - rewrite !LL by (unfold p; lia). exact P3.
  - intros q Q. fold p in Q. rewrite LS by lia. reflexivity.
  - lia.
  - exact P6.
  - intro i. change (blook (tickw x) i) with (blook x i). rewrite P7. unfold mapB. destruct (Tbk i) as [B1 B2]. fold p in B1, B2.
    rewrite !LL by assumption. reflexivity.
  - exact P8.
  - intros i _. change (blook (tickw x) i) with (blook x i). destruct (Tbk i) as [B1 _]. apply ST; [exact B1|]. apply P9, B1.
  - intros i L N. change (blook (tickw x) i) with (blook x i). destruct (P10 i L N) as [A B]. fold p in A. split; [unfold p in *; lia|].
    rewrite !LL by lia. exact B.
  - exact P11.
  - destruct P12 as (F1 & F2 & F3 & (S1 & S2 & S3)). split; [exact F1|]. split; [exact F2|]. split; [|split; [|split; [exact S2|]]].
    + eapply way_move; [exact F3|exact LL| |cbn; lia|apply le_n|auto|auto|reflexivity|reflexivity].
      intros q Lq Hq Q. assert (q < p) by (destruct Hq as [Hq|Hq]; [exact Hq|exact (S3 eq_refl q Hq)]). unfold lastp in *. rewrite !LL by lia. exact Q.
    + intro q. unfold lower. pose proof (S1 q). destruct (Nat.leb_spec (S q) p), (Nat.leb_spec q p); lia.
    + intros _ q Lq. change (left x q) in Lq. change (q < S (fpos x)). exact (le_n_S _ _ (left_le F3 Lq)).
  - exact P13.
  - intros c I. specialize (P14 c I). destruct (TC c I) as (C1 & C2 & C3). fold p in C1, C2, C3.
    replace (mapC (lower p pos) c) with (mapC pos c); [exact P14|]. unfold mapC. f_equal.
    + symmetry. apply LL, C1.
    + unfold mchi. destruct (chi_blk c) as [|e]; [reflexivity|]. specialize (C3 e eq_refl). destruct e; [|reflexivity]. cbn in *. rewrite LL by exact C3. reflexivity.
    + destruct (cseq c); [|reflexivity]. cbn in *. rewrite LL by exact C2. reflexivity.
  - exact P15.
  - intros i a I. destruct (P16 i a I) as (j & a' & Q1 & Q2 & Q3). exists j, a'. split; [exact Q1|]. split; [exact Q2|].
    destruct Q3 as (R1 & R2). split; [|exact R2]. rewrite LL; [exact R1|]. apply TA. exact (nth_error_In _ _ I).
  - intros h I. destruct (P17 h I) as (h' & Q1 & Q2 & Q3 & Q4 & Q5). exists h'. split; [exact Q1|]. destruct (TH h I) as [H1 H2]. fold p in H1, H2.
    split; [|split; [exact Q3|split; [exact Q4|]]].
    + destruct Q2 as (R1 & R2 & R3 & R4 & R5 & R6 & R7). unfold hrel. repeat split; try assumption.
      * rewrite LL by exact H1. exact R1.
      * rewrite R7. destruct (hborn h) as [[bo so]|] eqn:E; [|reflexivity]. cbn. unfold pe. cbn. rewrite LL; [reflexivity|]. exact (proj1 (H2 bo so eq_refl)).
    + intros bo so E N. apply ST; [exact (proj1 (H2 bo so E))|]. exact (Q5 bo so E N).
  - lia.
  - constructor; change (0 + fpos (tickw x)) with (S p); try (intros i; change (blook (tickw x) i) with (blook x i)).
    + intros a I. specialize (TA a I). fold p in TA. lia.
    + intros h I. destruct (TH h I) as [H1 H2]. fold p in H1, H2. split; [lia|]. intros bo so E. destruct (H2 bo so E) as [H3 _]. split; [lia|]. intros _. right. lia.
    + intros c I. destruct (TC c I) as (C1 & C2 & C3). fold p in C1, C2, C3. split; [lia|]. split; [destruct (cseq c); cbn in *; [lia|exact Logic.I]|].
      intros e E. specialize (C3 e E). destruct e; cbn in *; [lia|exact Logic.I].
    + destruct (Tbk i) as [K1 K2]. unfold p. lia. Qed.

(* ---------- blocks ---------- *)
Lemma blook_cons : forall (w:facts) i j b l, fblk w = (j,b) :: l -> blook w i = (if Nat.eqb j i then b else match alook_ l i with Some c => c | None => mkB None false 0 0 end).
Proof. intros w i j b l E. unfold blook. rewrite E. unfold alook_. cbn [find fst]. destruct (Nat.eqb j i); reflexivity. Qed.
Lemma blook_open : forall (w:facts) par lp s i, blook (open_blk par lp s w) i = if Nat.eqb (fnblk w) i then mkB par lp s s else blook w i.
Proof. intros. rewrite (@blook_cons _ i (fnblk w) (mkB par lp s s) (fblk w)) by reflexivity. reflexivity. Qed.
Lemma blook_close : forall (w:facts) k i, blook (close_blk k w) i =
  if Nat.eqb k i then mkB (bpar (blook w k)) (bloop (blook w k)) (bs (blook w k)) (fpos w) else blook w i.
Proof. intros. rewrite (@blook_cons _ i k (mkB (bpar (blook w k)) (bloop (blook w k)) (bs (blook w k)) (fpos w)) (fblk w)) by reflexivity. reflexivity. Qed.
Lemma inv_open : forall k O pos AP x y par lp, Inv k O pos AP x y ->
  Inv 1 (fnblk x :: O) pos AP (open_blk par lp (S (fpos x)) x) (open_blk par lp (S (fpos y)) y).
Proof. intros k O pos AP x y par lp V0. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18].
  assert (PS : pos (S (fpos x)) = S (fpos y)) by (rewrite P4 by lia; lia).
  constructor; try assumption.
  - change (S (fnblk x) = S (fnblk y)). congruence.
  - intro i. rewrite !blook_open. rewrite <- P6. destruct (Nat.eqb (fnblk x) i); [unfold mapB; cbn; rewrite PS; reflexivity|apply P7].
  - intros i L. change (S (fnblk x) <= i) in L. rewrite blook_open. destruct (Nat.eqb_spec (fnblk x) i); [lia|]. apply P8. lia.
  - intros i B. rewrite blook_open in B |- *. destruct (Nat.eqb (fnblk x) i); [|apply P9, B]. cbn [bs] in B. change (S (fpos x) <= fpos x) in B. lia.
  - intros i L N. change (i < S (fnblk x)) in L. rewrite blook_open. destruct (Nat.eqb_spec (fnblk x) i) as [E|E].
    + exfalso. apply N. left. exact E.
    + apply P10; [lia|]. intro I. apply N. right. exact I.
  - destruct P12 as (F1 & F2 & F3 & (S1 & S2 & S3)). split; [exact F1|]. split; [exact F2|]. split; [|split; [exact S1|split; [|intro Z; discriminate Z]]].
    + eapply way_move; [exact F3|auto|auto|apply le_n|cbn; lia| | |reflexivity|reflexivity].
      * intros i Li Ni [X|X]; [lia|exact (Ni X)].
      * intro W. change (Forall (fun i => i < S (fnblk x)) (fnblk x :: O)). constructor; [lia|]. eapply Forall_impl; [|exact W]. cbn. intros. lia.
    + intros i L. change (i < S (fnblk x)) in L. rewrite blook_open. destruct (Nat.eqb_spec (fnblk x) i); [cbn; lia|]. apply S2. lia.
  - lia.
  - assert (Q : bnd (1 + fpos x) x) by (apply (@bnd_le (k + fpos x)); [exact P18|lia]). destruct Q as [QA QH QC QB].
    constructor; try assumption. intro i. rewrite blook_open.
    change (1 + fpos (open_blk par lp (S (fpos x)) x)) with (1 + fpos x).
    destruct (Nat.eqb (fnblk x) i); [cbn [bs be]; lia|apply QB]. Qed.
Lemma inv_close : forall k O pos AP x y j, Inv k (j :: O) pos AP x y -> j < fnblk x -> Inv 0 O pos AP (close_blk j x) (close_blk j y).
Proof. intros k O pos AP x y j V0 Lk. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18].
  assert (PF : pos (fpos x) = fpos y) by (rewrite P4 by lia; lia).
  assert (PS : pos (S (fpos x)) = S (fpos y)) by (rewrite P4 by lia; lia).
  assert (Q : bnd (1 + fpos x) x) by (apply (@bnd_le (k + fpos x)); [exact P18|lia]). destruct Q as [TA TH TC Tbk].
  constructor; try assumption.
  - intros q Q. change (S (fpos x) <= q) in Q. change (pos q = S (fpos y) + (q - S (fpos x))). rewrite P4 by lia. lia.
  - change (1 <= S (fpos x)). lia.
  - intro i. rewrite !blook_close. destruct (Nat.eqb j i); [|apply P7]. rewrite P7. unfold mapB. cbn. rewrite PF. reflexivity.
  - intros i L. change (fnblk x <= i) in L. rewrite blook_close. destruct (Nat.eqb_spec j i); [lia|]. apply P8. exact L.
  - intros i B. change (fpos (close_blk j x)) with (S (fpos x)) in B. rewrite blook_close in B |- *.
    assert (Q : forall m, bs (blook x m) <= S (fpos x) -> stp pos (bs (blook x m))).
    { intros m Bj. destruct (Nat.eq_dec (bs (blook x m)) (S (fpos x))) as [E|E]; [|apply P9; lia].
      rewrite E. right. replace (S (fpos x) - 1) with (fpos x) by lia. rewrite PF, PS. lia. }
    destruct (Nat.eqb j i); apply Q; assumption.
  - intros i L N. change (i < fnblk x) in L. change (fpos (close_blk j x)) with (S (fpos x)). rewrite blook_close.
    destruct (Nat.eqb_spec j i) as [E|E].
    + cbn [be]. split; [lia|]. rewrite PF, PS. lia.
    + destruct (P10 i L) as [A B]; [intros [J|J]; [exact (E J)|exact (N J)]|]. split; [lia|exact B].
  - destruct P12 as (F1 & F2 & F3 & (S1 & S2 & S3)). split; [exact F1|]. split; [exact F2|]. split; [|split; [exact S1|split]].
    + eapply way_move; [exact F3|auto|auto|cbn; lia|apply le_n| | |reflexivity|reflexivity].
      * intros i _ Ni X. apply Ni. right. exact X.
      * intro W. inversion W. assumption.
    + intros i L. change (i < fnblk x) in L. rewrite blook_close. destruct (Nat.eqb_spec j i) as [->|]; [cbn [bs]|]; apply S2; exact L.
    + intros _ p Lp. change (left x p) in Lp. change (p < S (fpos x)). exact (le_n_S _ _ (left_le F3 Lp)).
  - lia.
  - constructor; change (0 + fpos (close_blk j x)) with (S (fpos x)).
    + intros a I. specialize (TA a I). lia.
    + intros h I. destruct (TH h I) as [H1 H2]. split; [lia|]. intros bo so E. destruct (H2 bo so E) as [H3 _]. split; [lia|]. intros _. right. lia.
    + intros c I. destruct (TC c I) as (C1 & C2 & C3). split; [lia|]. split; [destruct (cseq c); cbn in *; [lia|exact Logic.I]|].
      intros e E. specialize (C3 e E). destruct e; cbn in *; [lia|exact Logic.I].
    + intro i. rewrite blook_close. destruct (Tbk i), (Tbk j). destruct (Nat.eqb j i); cbn [bs be]; lia. Qed.

(** the two walks note the same: a jump, a block that catches, an object that is never destroyed *)
Definition may_note (O:list nat) (pos:nat->nat) (x:facts) (r:way) : Prop :=
  match r with
  | Also p q | Goto p q => p < q <= fpos x /\ lastp pos p
  | Catch i _ _ q => (i < fnblk x /\ ~ In i O) /\ q <= fpos x
  | Stay b p => p <= fpos x /\ stp pos p
  | Leave _ _ _ | Stop _ => False
  | _ => True end.
Lemma left_note : forall x r p, (match r with Leave _ _ _ | Stop _ => False | _ => True end) -> left (with_alt r x) p <-> left x p.
Proof. intros x r p N. unfold left. cbn [with_alt falt In]. split; (intros [H|(f & l & H)]; [left|right; exists f, l]); auto; destruct H as [->|H]; try contradiction; exact H. Qed.
Lemma inv_way : forall k O pos AP x y r, Inv k O pos AP x y -> may_note O pos x r ->
  Inv k O pos AP (with_alt r x) (with_alt (rway pos (fun i => i) (fun f => f) r) y).
Proof. intros k O pos AP x y r V0 M. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; try assumption.
  - destruct P12 as (F1 & F2 & (W & A & B) & (S1 & S2 & S3)). split; [exact F1|]. split; [exact F2|].
    assert (Nl : match r with Leave _ _ _ | Stop _ => False | _ => True end) by (destruct r; try contradiction; exact Logic.I).
    split; [split; [exact W|split]|split; [exact S1|split; [exact S2|intros K p Lp; apply (S3 K); apply (left_note x r p Nl); exact Lp]]].
    + assert (Old : forall z, way_to O pos x y z -> way_to O pos (with_alt r x) (with_alt (rway pos (fun i => i) (fun f => f) r) y) z).
      { intros z. destruct z; cbn [way_to]; cbn [with_alt falt fpos fnblk In]; tauto. }
      intros z [<-|I]; [|exact (Old z (A z I))]. destruct r; cbn [may_note way_to rway] in *; try contradiction; try exact Logic.I; cbn [with_alt falt fpos fnblk In]; tauto.
    + assert (Old : forall z, way_fro pos x z -> way_fro pos (with_alt r x) z).
      { intros z. destruct z; cbn [way_fro]; try (intro; exact Logic.I); cbn [with_alt fpos].
        - intros (p0 & q0 & H1 & H2 & H3 & H4). exists p0, q0. repeat (split; [assumption|]). right. exact H4.
        - intros (p0 & H1 & H2 & H3 & H4). exists p0. repeat (split; [assumption|]). apply (left_note x r p0 Nl). exact H4.
        - intros (p0 & H1 & H2 & H3 & H4). exists p0. repeat (split; [assumption|]). apply (left_note x r p0 Nl). exact H4.
        - intros (p0 & H1 & H2 & H3 & H4). exists p0. repeat (split; [assumption|]). right. exact H4. }
      intros z [<-|I]; [|exact (Old z (B z I))]. destruct r as [p q|p q|p f l|p|i f l q|b s|f9 o9 b9 s9|f9 o9 p9]; cbn [may_note way_fro rway] in *; try contradiction; try exact Logic.I.
      * exists p, q. destruct M as [M1 M2]. repeat (split; [assumption|]). split; [reflexivity|left; reflexivity].
      * exists s. destruct M as [M1 M2]. repeat (split; [assumption|]). split; [reflexivity|left; reflexivity].
  - destruct P18. constructor; assumption. Qed.
Lemma inv_note : forall O pos AP x y b, Inv 0 O pos AP x y -> stp pos (fpos x) -> Inv 0 O pos AP (with_alt (stay_mark (b,fpos x)) x) (with_alt (stay_mark (b,fpos y)) y).
Proof. intros O pos AP x y b V0 St. assert (PF : pos (fpos x) = fpos y) by (rewrite (i_shift V0) by lia; lia). rewrite <- PF.
  apply (inv_way (Stay b (fpos x)) V0). split; [apply le_n|exact St]. Qed.
(** ... and what leaves, or stops, at the present position *)
Lemma inv_leave : forall k O pos AP x y r, Inv k O pos AP x y -> (match r with Leave p _ _ | Stop p => p = fpos x | _ => False end) ->
  Inv 1 O pos AP (with_alt r x) (with_alt (rway pos (fun i => i) (fun f => f) r) y).
Proof. intros k O pos AP x y r V0 M. destruct V0 as [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18].
  assert (La : lastp pos (fpos x)) by (unfold lastp; rewrite !P4 by lia; lia). constructor; try assumption.
  - destruct P12 as (F1 & F2 & (W & A & B) & (S1 & S2 & S3)). split; [exact F1|]. split; [exact F2|].
    assert (Lo : forall p, left x p -> left (with_alt r x) p) by (intros p [H|(f & l & H)]; [left; right; exact H|right; exists f, l; right; exact H]).
    split; [split; [exact W|split]|split; [exact S1|split; [exact S2|intro Z; discriminate Z]]].
    + intros z [<-|I].
      * destruct r; try contradiction; cbn [way_to rway]; subst; [split; [apply le_n|left; reflexivity]|apply le_n].
      * pose proof (A z I) as H. destruct z; cbn [way_to] in *; cbn [with_alt falt fpos fnblk In]; tauto.
    + intros z [<-|I].
      * destruct r; try contradiction; cbn [way_fro rway]; subst; exists (fpos x); (split; [apply le_n|]; split; [exact La|]; split; [reflexivity|]);
          [right; eexists; eexists; left; reflexivity|left; left; reflexivity].
      * pose proof (B z I) as H. destruct z; cbn [way_fro] in *; try exact Logic.I; cbn [with_alt fpos].
        -- destruct H as (p0 & q0 & H1 & H2 & H3 & H4). exists p0, q0. repeat (split; [assumption|]). right. exact H4.
        -- destruct H as (p0 & H1 & H2 & H3 & H4). exists p0. repeat (split; [assumption|]). apply Lo. exact H4.
        -- destruct H as (p0 & H1 & H2 & H3 & H4). exists p0. repeat (split; [assumption|]). apply Lo. exact H4.
        -- destruct H as (p0 & H1 & H2 & H3 & H4). exists p0. repeat (split; [assumption|]). right. exact H4.
  - lia.
  - assert (Q : bnd (1 + fpos x) x) by (apply (@bnd_le (k + fpos x)); [exact P18|lia]). destruct Q. constructor; assumption. Qed.

(* ====================== 3. the frames ====================== *)
(** [ob]: the names that objects have *)
Variable ob : nat -> Prop.
(** [V]: the variables declared (all of a group at once) *)
Record FR (pos:nat->nat) (x:facts) (F' F:frame) : Prop := {
  f_id : ffid F' = 0 /\ ffid F = 0;
  f_call : fcall F = tm (fcall F');
  f_R : fR F' = fR F /\ fR F = Some HRet;
  f_dflt : fdflt F' = (0,0) /\ fdflt F = (0,0);
  f_var : forall v, valid v -> alook_ (fvar F) (mv v) = option_map (pe pos) (alook_ (fvar F') v);
  f_varb : forall v b s, alook_ (fvar F') v = Some (b,s) -> s <= fpos x;
  f_def : forall v, valid v -> smem_ v (fdefd F') = true -> smem_ (mv v) (fdefd F) = true;
  f_obj : forall o, alook_ (fobj F) o = option_map (pe pos) (alook_ (fobj F') o);
  f_objb : forall o b s, alook_ (fobj F') o = Some (b,s) -> s <= fpos x /\ stp pos s;
  f_ob : forall o, alook_ (fobj F') o <> None -> ob o }.
Lemma FR_le : forall pos x x' F' F, FR pos x F' F -> fpos x <= fpos x' -> FR pos x' F' F.
Proof. intros pos x x' F' F [A B C D E G H I J OB] L. constructor; auto.
  - intros v b s Q. specialize (G v b s Q). lia.
  - intros o b s Q. destruct (J o b s Q). split; [lia|assumption]. Qed.
Lemma FR_lower : forall pos x F' F, FR pos x F' F -> FR (lower (fpos x) pos) x F' F.
Proof. intros pos x F' F [A B C D E G H I J OB]. constructor; auto.
  - intros v Vv. rewrite (E v Vv). destruct (alook_ (fvar F') v) as [[b s]|] eqn:Q; [|reflexivity]. specialize (G v b s Q).
    cbn. unfold pe. cbn. rewrite lower_low by exact G. reflexivity.
  - intros o. rewrite (I o). destruct (alook_ (fobj F') o) as [[b s]|] eqn:Q; [|reflexivity]. destruct (J o b s Q) as [K _].
    cbn. unfold pe. cbn. rewrite lower_low by exact K. reflexivity.
  - intros o b s Q. destruct (J o b s Q) as [K S0]. split; [exact K|]. destruct S0 as [->|S0]; [left; reflexivity|right]. rewrite !lower_low by lia. exact S0. Qed.

(* ====================== 4. the edges of the instance are images ====================== *)
Definition img := Images.img phi.
Lemma img_dep : forall e f F a b, img e f -> incl f F -> In (a,b) e -> depends F (nm a) (nm b).
Proof. exact (Images.img_dep (hm:=phi)). Qed.
Lemma img_copy : forall xs ys, img (s3_copy xs ys) (s3_copy (map nm xs) (map nm ys)).
Proof. exact (Images.img_copy phi). Qed.
Lemma img_store : forall xs cell, img (s3_store xs cell) (s3_store (map nm xs) (nm cell)).
Proof. exact (Images.img_store phi). Qed.
Lemma img_through : forall t v, img (s3_through t v) (s3_through (map nm t) (nm v)).
Proof. exact (Images.img_through phi). Qed.
Lemma map_nodes : forall h, map nm (nodes h) = nodes (phi h). Proof. reflexivity. Qed.
Lemma map_view : forall c, map nm (view c) = view (nm c). Proof. reflexivity. Qed.
End Names.

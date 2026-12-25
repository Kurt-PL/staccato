(** Resolve.v -- a function and its resolved form ([Syntax.resolve_fn]: every binding has a number of its own, no local binding a static one).
    No checker is imported.  Proved: resolving a function twice is resolving it once ([resolve_fn_idem]); the bridge theorem
    [bridge_run]: a lowered programme and its resolved form have the same runs, hence the same violations of the text, dangling and unsafety. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- induction over the nested statement type ---------- *)
Section StmtInd.
  Variable Q : stmt -> Prop.
  Hypothesis Hif : forall a b, Forall Q a -> Forall Q b -> Q (SIf a b).
  Hypothesis Hloop : forall b, Forall Q b -> Q (SLoop b).
  Hypothesis Hblk : forall b, Forall Q b -> Q (SBlk b).
  Hypothesis Hleaf : forall s, match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end -> Q s.
  Hypothesis Hlab : forall l b, Q (SBlk b) -> Q (SLab l b).
  Fixpoint stmt_ind2 (s:stmt) : Q s :=
    let go := fix go (l:list stmt) : Forall Q l :=
      match l with [] => Forall_nil _ | x :: r => Forall_cons x (stmt_ind2 x) (go r) end in
    match s as s0 return Q s0 with
    | SIf a b => Hif a b (go a) (go b)
    | SLoop b => Hloop b (go b)
    | SBlk b => Hblk b (go b)
    | SLab l b => Hlab l b (Hblk b (go b))
    | SExit x0 => Hleaf (SExit x0) I
    | SObj x0 x1 => Hleaf (SObj x0 x1) I
    | SSetk x0 => Hleaf (SSetk x0) I
    | SRead x0 => Hleaf (SRead x0) I
    | SRef x0 x1 x2 => Hleaf (SRef x0 x1 x2) I
    | SCopy x0 x1 => Hleaf (SCopy x0 x1) I
    | SLoad x0 x1 => Hleaf (SLoad x0 x1) I
    | SStore x0 x1 => Hleaf (SStore x0 x1) I
    | SGst x0 => Hleaf (SGst x0) I
    | SGld x0 => Hleaf (SGld x0) I
    | SLit x0 => Hleaf (SLit x0) I
    | SUnm x0 x1 => Hleaf (SUnm x0 x1) I
    | SRaw x0 x1 => Hleaf (SRaw x0 x1) I
    | SMng x0 x1 x2 => Hleaf (SMng x0 x1 x2) I
    | SRSet x0 x1 => Hleaf (SRSet x0 x1) I
    | SRPut x0 x1 x2 => Hleaf (SRPut x0 x1 x2) I
    | SRTake x0 x1 x2 x3 => Hleaf (SRTake x0 x1 x2 x3) I
    | SAcc x0 x1 => Hleaf (SAcc x0 x1) I
    | SRet x0 => Hleaf (SRet x0) I
    | SCall x0 x1 x2 => Hleaf (SCall x0 x1 x2) I
    | SKill x0 => Hleaf (SKill x0) I
    | SDecl x0 x1 => Hleaf (SDecl x0 x1) I
    end.
End StmtInd.

(** the numbers that the declarations of a statement carry *)
Fixpoint dnums (s:stmt) : list nat :=
  let go := fix go (l:list stmt) : list nat := match l with [] => [] | x :: r => dnums x ++ go r end in
  match s with SObj v _ | SDecl v _ => [v] | SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b | _ => [] end.
Definition dnl (l:list stmt) : list nat := flat_map dnums l.
Fixpoint nolet (s:stmt) : Prop :=
  let go := fix go (l:list stmt) : Prop := match l with [] => True | x :: r => nolet x /\ go r end in
  match s with SIf a b => go a /\ go b | SLoop b | SBlk b | SLab _ b => go b | _ => True end.
Definition nolet_l (l:list stmt) : Prop := Forall nolet l.
Lemma nolet_go : forall l, (fix go (l:list stmt) : Prop := match l with [] => True | x :: r => nolet x /\ go r end) l <-> nolet_l l.
Proof. induction l as [|x r IH]; [split; [constructor|exact (fun _ => I)]|]. split.
  - intros [H1 H2]. constructor; [exact H1|apply IH; exact H2].
  - intro H. inversion H; subst. split; [assumption|apply IH; assumption]. Qed.
Lemma dn_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | x :: r => dnums x ++ go r end) l = dnl l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [dnl flat_map]. rewrite IH. reflexivity. Qed.
Lemma dnums_blk : forall b, dnums (SBlk b) = dnl b. Proof. intro b. exact (dn_go b). Qed.
Lemma dnums_loop : forall b, dnums (SLoop b) = dnl b. Proof. intro b. exact (dn_go b). Qed.
Lemma dnums_if : forall a b, dnums (SIf a b) = dnl a ++ dnl b.
Proof. intros a b. cbn [dnums]. rewrite !dn_go. reflexivity. Qed.
Lemma nolet_blk : forall b, nolet (SBlk b) <-> nolet_l b. Proof. intro b. exact (nolet_go b). Qed.
Lemma nolet_loop : forall b, nolet (SLoop b) <-> nolet_l b. Proof. intro b. exact (nolet_go b). Qed.
Lemma nolet_if : forall a b, nolet (SIf a b) <-> nolet_l a /\ nolet_l b.
Proof. intros a b. cbn [nolet]. rewrite !nolet_go. reflexivity. Qed.

(* ---------- compound statements ([b_block] = the loop of [b_stmt]) ---------- *)
Lemma b_blk : forall m b vis cnt, b_stmt m (SBlk b) vis cnt = (let '(b', c) := b_block m b vis cnt in ([SBlk b'], vis, c)).
Proof. reflexivity. Qed.
Lemma b_loop : forall m b vis cnt, b_stmt m (SLoop b) vis cnt = (let '(b', c) := b_block m b vis cnt in ([SLoop b'], vis, c)).
Proof. reflexivity. Qed.
Lemma b_if : forall m a b vis cnt, b_stmt m (SIf a b) vis cnt =
  (let '(a', c1) := b_block m a vis cnt in let '(b', c2) := b_block m b vis c1 in ([SIf a' b'], vis, c2)).
Proof. reflexivity. Qed.
Lemma b_cons : forall m s r vis cnt, b_block m (s :: r) vis cnt =
  (let '(s', vis1, cnt1) := b_stmt m s vis cnt in let '(r', cnt2) := b_block m r vis1 cnt1 in (s' ++ r', cnt2)).
Proof. reflexivity. Qed.

(* ---------- maps ---------- *)
Lemma aget_aput : forall l k x n, aget (aput l k x) n = if Nat.eqb k n then Some x else aget l n.
Proof. induction l as [|[a y] r IH]; intros k x n; cbn [aput aget].
  - reflexivity.
  - destruct (Nat.eqb a k) eqn:E; cbn [aget].
    + apply Nat.eqb_eq in E. subst a. destruct (Nat.eqb k n); reflexivity.
    + rewrite IH. destruct (Nat.eqb a n) eqn:F; [|reflexivity]. destruct (Nat.eqb k n) eqn:G; [|reflexivity].
      apply Nat.eqb_eq in F, G. subst. rewrite Nat.eqb_refl in E. discriminate. Qed.
Lemma cnt_of_aput : forall c k x n, cnt_of (aput c k x) n = if Nat.eqb k n then x else cnt_of c n.
Proof. intros. unfold cnt_of. rewrite aget_aput. destruct (Nat.eqb k n); reflexivity. Qed.

(* ---------- the numbers of the bindings ---------- *)
Definition bnum (m v k:nat) : nat := bslot m v + (m+m)*k.
Lemma bobj_eq : forall m vis cnt v, bobj m vis cnt v = (bnum m v (cnt_of cnt v), aput vis v (bnum m v (cnt_of cnt v)), aput cnt v (S (cnt_of cnt v))).
Proof. reflexivity. Qed.
Lemma bslot_lt : forall m v, v < m -> bslot m v < m + m.
Proof. intros m v H. unfold bslot. destruct (isstatn v) eqn:E; [|lia]. pose proof (stn_statk _ E) as S. unfold stn in S. lia. Qed.
Lemma bslot_inj : forall m v w, v < m -> w < m -> bslot m v = bslot m w -> v = w.
Proof. intros m v w Hv Hw H. unfold bslot in H. destruct (isstatn v) eqn:E, (isstatn w) eqn:F; try lia.
  apply statk_inj; try assumption. lia. Qed.
Lemma bnum_inj : forall m v k w j, v < m -> w < m -> bnum m v k = bnum m w j -> v = w /\ k = j.
Proof. intros m v k w j Hv Hw H. unfold bnum in H.
  assert (A : forall a i, a < m + m -> (a + (m+m)*i) mod (m+m) = a).
  { intros a i Ha. rewrite (Nat.mul_comm (m+m) i), Nat.Div0.mod_add. apply Nat.mod_small. exact Ha. }
  pose proof (bslot_lt m v Hv) as Lv. pose proof (bslot_lt m w Hw) as Lw.
  assert (E : bslot m v = bslot m w) by (rewrite <- (A _ k Lv), <- (A _ j Lw), H; reflexivity).
  split; [apply (bslot_inj m); assumption|]. rewrite E in H. assert (Q : (m+m)*k = (m+m)*j) by lia. apply Nat.mul_cancel_l in Q; [exact Q|lia]. Qed.
Lemma mod1000 : forall a c, (a + 1000 * c) mod 1000 = a mod 1000.
Proof. intros a c. rewrite (Nat.mul_comm 1000 c). apply Nat.Div0.mod_add. Qed.
(** no local binding has a static number *)
Lemma bnum_nonstat : forall m v k, Nat.divide 1000 m -> isstatn (bnum m v k) = false.
Proof. intros m v k [c Hm]. unfold bnum, bslot. destruct (isstatn v) eqn:E; unfold isstatn; apply Nat.eqb_neq.
  - replace (m + 1000 * statk v + (m + m) * k) with (0 + 1000 * (c + statk v + 2*c*k)) by nia. rewrite mod1000. cbv. discriminate.
  - replace (v + (m + m) * k) with (v + 1000 * (2*c*k)) by nia. rewrite mod1000. apply Nat.eqb_neq. exact E. Qed.
Lemma bnum_zero : forall m v, isstatn v = false -> bnum m v 0 = v.
Proof. intros m v H. unfold bnum, bslot. rewrite H. lia. Qed.
Definition cpos (c:amap) : Prop := forall v n, aget c v = Some n -> 0 < n.

(* ---------- pass 1: the declarations of the resolved form carry distinct numbers [bnum m v k], none of them static ---------- *)
Definition rng (m:nat) (c c':amap) (l:list nat) : Prop :=
  forall b, In b l -> exists v k, v < m /\ b = bnum m v k /\ cnt_of c v <= k < cnt_of c' v /\ isstatn b = false.
Definition mono (c c':amap) : Prop := (forall u, cnt_of c u <= cnt_of c' u) /\ (cpos c -> cpos c').
Definition good (m:nat) (c:amap) (out:list stmt) (c':amap) : Prop :=
  mono c c' /\ (cpos c -> rng m c c' (dnl out)) /\ (cpos c -> NoDup (dnl out)) /\ nolet_l out.
Lemma mono_refl : forall c, mono c c. Proof. intro c. split; [intro; lia|auto]. Qed.
Lemma mono_trans : forall a b c, mono a b -> mono b c -> mono a c.
Proof. intros a b c [A1 A2] [B1 B2]. split; [intro u; specialize (A1 u); specialize (B1 u); lia|auto]. Qed.
Lemma nodup_app : forall (A:Type) (l1 l2:list A), NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof. induction l1 as [|x r IH]; intros l2 H1 H2 H; [exact H2|]. inversion H1; subst. cbn. constructor.
  - rewrite in_app_iff. intros [F|F]; [contradiction|]. exact (H x (or_introl eq_refl) F).
  - apply IH; auto. intros y Hy. apply H. right. exact Hy. Qed.
Lemma good_nil : forall m c c', mono c c' -> good m c [] c'.
Proof. intros. repeat split; try apply H; try intros ? b []; try (intros; constructor); constructor. Qed.
Lemma rng_disj : forall m c1 c2 c3 l1 l2, mono c1 c2 -> rng m c1 c2 l1 -> rng m c2 c3 l2 -> forall x, In x l1 -> ~ In x l2.
Proof. intros m c1 c2 c3 l1 l2 _ R1 R2 x H1 H2. destruct (R1 x H1) as (v & k & A & B & C & _). destruct (R2 x H2) as (w & j & A' & B' & C' & _).
  destruct (bnum_inj m v k w j A A' ltac:(congruence)) as [-> ->]. lia. Qed.
Lemma good_app : forall m c o1 c1 o2 c2, good m c o1 c1 -> good m c1 o2 c2 -> good m c (o1 ++ o2) c2.
Proof. intros m c o1 c1 o2 c2 (M1 & R1 & N1 & L1) (M2 & R2 & N2 & L2). unfold good, dnl in *. rewrite flat_map_app.
  split; [exact (mono_trans _ _ _ M1 M2)|]. split; [|split].
  - intros P b Hb. apply in_app_iff in Hb as [Hb|Hb].
    + destruct (R1 P b Hb) as (u & k & A & B & C & D). exists u, k. pose proof (proj1 M2 u). repeat split; auto; lia.
    + destruct (R2 (proj2 M1 P) b Hb) as (u & k & A & B & C & D). exists u, k. pose proof (proj1 M1 u). repeat split; auto; lia.
  - intro P. apply nodup_app; [auto|exact (N2 (proj2 M1 P))|]. exact (rng_disj m c c1 c2 _ _ M1 (R1 P) (R2 (proj2 M1 P))).
  - apply Forall_app. split; assumption. Qed.
Lemma good_one : forall m c c' s, mono c c' -> (cpos c -> rng m c c' (dnums s)) -> (cpos c -> NoDup (dnums s)) -> nolet s -> good m c [s] c'.
Proof. intros m c c' s H1 H2 H3 H4. unfold good, dnl. cbn [flat_map]. rewrite app_nil_r. split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. constructor; [assumption|constructor]. Qed.
Lemma good_leaf : forall m c s, dnums s = [] -> nolet s -> good m c [s] c.
Proof. intros. apply good_one; [apply mono_refl|rewrite H; intros _ b []|rewrite H; intros; constructor|assumption]. Qed.

(** every identifier of a statement is below [m] *)
Definition low (m:nat) (s:stmt) : Prop := bmx s < m.
Definition low_l (m:nat) (l:list stmt) : Prop := Forall (low m) l.
Lemma fr_max : forall m (l:list stmt), 0 < m -> fold_right (fun s r => Nat.max (bmx s) r) 0 l < m -> low_l m l.
Proof. induction l as [|x r IH]; intros Hm H; [constructor|]. cbn [fold_right] in H. constructor; [unfold low; lia|apply IH; lia]. Qed.
Lemma low_if : forall m a b, 0 < m -> low m (SIf a b) -> low_l m a /\ low_l m b.
Proof. intros m a b Hm L. unfold low in L. change (Nat.max (fold_right (fun s r => Nat.max (bmx s) r) 0 a) (fold_right (fun s r => Nat.max (bmx s) r) 0 b) < m) in L. split; apply fr_max; lia. Qed.
Lemma low_loop : forall m b, 0 < m -> low m (SLoop b) -> low_l m b.
Proof. intros m b Hm L. unfold low in L. change (fold_right (fun s r => Nat.max (bmx s) r) 0 b < m) in L. apply fr_max; lia. Qed.
Lemma low_blk : forall m b, 0 < m -> low m (SBlk b) -> low_l m b.
Proof. intros m b Hm L. unfold low in L. change (fold_right (fun s r => Nat.max (bmx s) r) 0 b < m) in L. apply fr_max; lia. Qed.

Lemma aput_mono : forall c v, mono c (aput c v (S (cnt_of c v))).
Proof. intros c v. split.
  - intro u. rewrite cnt_of_aput. destruct (Nat.eqb v u) eqn:E; [|lia]. apply Nat.eqb_eq in E. subst. lia.
  - intros P x n. rewrite aget_aput. destruct (Nat.eqb v x); [intro H; injection H as <-; lia|apply P]. Qed.
Lemma bnum_rng : forall m c v, Nat.divide 1000 m -> v < m -> cpos c -> rng m c (aput c v (S (cnt_of c v))) [bnum m v (cnt_of c v)].
Proof. intros m c v Hd Hv P b [<-|[]]. exists v, (cnt_of c v). rewrite cnt_of_aput, Nat.eqb_refl. repeat split; auto; try lia.
  apply bnum_nonstat; exact Hd. Qed.

Lemma block_good_of : forall m b, Forall (fun s => low m s -> forall vis cnt out vis' cnt', b_stmt m s vis cnt = (out, vis', cnt') -> good m cnt out cnt') b ->
  low_l m b -> forall vis cnt out cnt', b_block m b vis cnt = (out, cnt') -> good m cnt out cnt'.
Proof. intros m b F. induction F as [|s r Hs Hr IH]; intros L vis cnt out cnt' H.
  - injection H as <- <-. apply good_nil. apply mono_refl.
  - rewrite b_cons in H. inversion L; subst. destruct (b_stmt m s vis cnt) as [[o1 v1] c1] eqn:E1. destruct (b_block m r v1 c1) as [o2 c2] eqn:E2.
    injection H as <- <-. eapply good_app; [eapply Hs; eauto|eapply IH; eauto]. Qed.
Lemma stmt_good : forall m s, 0 < m -> Nat.divide 1000 m -> low m s -> forall vis cnt out vis' cnt', b_stmt m s vis cnt = (out, vis', cnt') -> good m cnt out cnt'.
Proof. intros m s Hm Hd. revert s. refine (stmt_ind2 (fun s => low m s -> forall vis cnt out vis' cnt', b_stmt m s vis cnt = (out, vis', cnt') -> good m cnt out cnt') _ _ _ _ _).
  - intros a b Ha Hb L vis cnt out vis' cnt' H. rewrite b_if in H. destruct (low_if m a b Hm L) as [La Lb].
    destruct (b_block m a vis cnt) as [a' c1] eqn:Ea. destruct (b_block m b vis c1) as [b' c2] eqn:Eb. injection H as <- <- <-.
    pose proof (good_app m cnt a' c1 b' c2 (block_good_of m a Ha La _ _ _ _ Ea) (block_good_of m b Hb Lb _ _ _ _ Eb)) as (M3 & R3 & N3 & L3).
    unfold dnl in R3, N3. rewrite flat_map_app in R3, N3. apply Forall_app in L3.
    apply good_one; [exact M3|rewrite dnums_if; exact R3|rewrite dnums_if; exact N3|apply nolet_if; exact L3].
  - intros b Hb L vis cnt out vis' cnt' H. rewrite b_loop in H.
    destruct (b_block m b vis cnt) as [b' c1] eqn:Eb. injection H as <- <- <-.
    destruct (block_good_of m b Hb (low_loop m b Hm L) _ _ _ _ Eb) as (M1 & R1 & N1 & L1).
    apply good_one; [exact M1|rewrite dnums_loop; exact R1|rewrite dnums_loop; exact N1|apply nolet_loop; exact L1].
  - intros b Hb L vis cnt out vis' cnt' H. rewrite b_blk in H.
    destruct (b_block m b vis cnt) as [b' c1] eqn:Eb. injection H as <- <- <-.
    destruct (block_good_of m b Hb (low_blk m b Hm L) _ _ _ _ Eb) as (M1 & R1 & N1 & L1).
    apply good_one; [exact M1|rewrite dnums_blk; exact R1|rewrite dnums_blk; exact N1|apply nolet_blk; exact L1].
  - intros s Hs L vis cnt out vis' cnt' H. destruct s; try contradiction; cbn [b_stmt] in H;
      try (injection H as <- <- <-; apply good_leaf; [reflexivity|exact I]).
    all: try (destruct v as [x|]; injection H as <- <- <-; apply good_leaf; solve [reflexivity|exact I]).
    + (* SObj *) rewrite bobj_eq in H. injection H as <- <- <-.
      apply good_one; [apply aput_mono|intro P; apply bnum_rng; [exact Hd|exact L|exact P]|intros _; constructor; [intros []|constructor]|exact I].
    + (* SDecl *) rewrite bobj_eq in H. injection H as <- <- <-.
      apply good_one; [apply aput_mono|intro P; apply bnum_rng; [exact Hd|exact L|exact P]|intros _; constructor; [intros []|constructor]|exact I].
  - intros l b Hb L vis cnt out vis' cnt' H. specialize (Hb L vis cnt). change (b_stmt m (SLab l b) vis cnt) with (let '(b', c) := b_block m b vis cnt in ([SLab l b'], vis, c)) in H.
    rewrite b_blk in Hb. destruct (b_block m b vis cnt) as [b' c1]. injection H as <- <- <-.
    destruct (Hb _ _ _ eq_refl) as (M1 & R1 & N1 & L1). split; [exact M1|]. split; [exact R1|]. split; [exact N1|]. inversion L1; subst. constructor; assumption.
Qed.
Lemma block_good : forall m b, 0 < m -> Nat.divide 1000 m -> low_l m b -> forall vis cnt out cnt', b_block m b vis cnt = (out, cnt') -> good m cnt out cnt'.
Proof. intros m b Hm Hd. apply block_good_of. apply Forall_forall. intros s _ L. apply stmt_good; assumption. Qed.
(** the parameters are bindings like any other *)
Lemma params_good : forall m ps vis cnt rps vis' cnt', Nat.divide 1000 m -> (forall p, In p (map fst ps) -> p < m) -> cpos cnt ->
  b_params m ps vis cnt = (rps, vis', cnt') -> mono cnt cnt' /\ rng m cnt cnt' (map fst rps) /\ NoDup (map fst rps) /\ map snd rps = map snd ps.
Proof. intros m ps. induction ps as [|p r IH]; intros vis cnt rps vis' cnt' Hd Hl P H; cbn [b_params] in H.
  - injection H as <- <- <-. split; [apply mono_refl|split; [intros b []|split; [constructor|reflexivity]]].
  - rewrite bobj_eq in H. set (v := fst p) in *. set (c1 := aput cnt v (S (cnt_of cnt v))) in *.
    destruct (b_params m r (aput vis v (bnum m v (cnt_of cnt v))) c1) as [[r' v2] c2] eqn:E. injection H as <- <- <-.
    assert (Hv : v < m) by (apply Hl; left; reflexivity).
    pose proof (aput_mono cnt v) as M1. fold c1 in M1.
    destruct (IH _ _ _ _ _ Hd (fun q Hq => Hl q (or_intror Hq)) (proj2 M1 P) E) as (M2 & R2 & N2 & T2).
    pose proof (bnum_rng m cnt v Hd Hv P) as R1. fold c1 in R1.
    split; [exact (mono_trans _ _ _ M1 M2)|]. split; [|split].
    + intros b [<-|Hb].
      * destruct (R1 _ (or_introl eq_refl)) as (u & k & A & B & C & D). exists u, k. pose proof (proj1 M2 u). repeat split; auto; lia.
      * destruct (R2 b Hb) as (u & k & A & B & C & D). exists u, k. pose proof (proj1 M1 u). repeat split; auto; lia.
    + cbn [map fst]. constructor; [|exact N2]. intro F. exact (rng_disj m cnt c1 c2 _ _ M1 R1 R2 _ (or_introl eq_refl) F).
    + cbn [map snd]. rewrite T2. reflexivity. Qed.

(* ---------- pass 2: on a resolved form the resolver changes nothing ---------- *)
Definition idm (vis:amap) : Prop := forall n x, aget vis n = Some x -> x = n.
Definition clean (cnt:amap) (l:list nat) : Prop := forall b, In b l -> cnt_of cnt b = 0.
Lemma idm_buse : forall vis v, idm vis -> buse vis v = v.
Proof. intros vis v H. unfold buse. destruct (aget vis v) eqn:E; [exact (H _ _ E)|reflexivity]. Qed.
Lemma idm_busep : forall vis p, idm vis -> busep vis p = p.
Proof. intros vis pl H. induction pl as [o p|v p|c IH p]; cbn [busep]; rewrite ?idm_buse by exact H; rewrite ?IH; reflexivity. Qed.
Lemma idm_map : forall vis l, idm vis -> map (buse vis) l = l.
Proof. intros vis l H. induction l as [|x r IH]; [reflexivity|]. cbn. rewrite idm_buse by exact H. rewrite IH. reflexivity. Qed.
Lemma cnt_zero_nonstat : forall c b, cpos c -> cnt_of c b = 0 -> isstatn b = false.
Proof. intros c b P H. unfold cnt_of in H. destruct (aget c b) eqn:E; [pose proof (P _ _ E); lia|]. destruct (isstatn b); [discriminate|reflexivity]. Qed.
(** declaring a number that no binding has: it keeps it *)
Lemma bobj_clean : forall m vis cnt v, idm vis -> cpos cnt -> cnt_of cnt v = 0 ->
  bobj m vis cnt v = (v, aput vis v v, aput cnt v 1) /\ idm (aput vis v v) /\ cpos (aput cnt v 1) /\ (forall x, x <> v -> cnt_of cnt x = 0 -> cnt_of (aput cnt v 1) x = 0).
Proof. intros m vis cnt v Iv P Z. rewrite bobj_eq, Z, (bnum_zero m v (cnt_zero_nonstat _ _ P Z)). split; [reflexivity|]. split; [|split].
  - intros n x H. rewrite aget_aput in H. destruct (Nat.eqb v n) eqn:E; [|exact (Iv _ _ H)]. apply Nat.eqb_eq in E. congruence.
  - intros x n. rewrite aget_aput. destruct (Nat.eqb v x); [intro H; injection H as <-; lia|apply P].
  - intros x Hx H0. rewrite cnt_of_aput. destruct (Nat.eqb v x) eqn:E; [|exact H0]. apply Nat.eqb_eq in E. congruence. Qed.
Definition kept (s:stmt) : Prop := forall m vis cnt, idm vis -> cpos cnt -> NoDup (dnums s) -> clean cnt (dnums s) -> nolet s ->
  exists vis' cnt', b_stmt m s vis cnt = ([s], vis', cnt') /\ idm vis' /\ cpos cnt' /\ (forall x, ~ In x (dnums s) -> cnt_of cnt x = 0 -> cnt_of cnt' x = 0).
Lemma nodup_split : forall (A:Type) (l1 l2:list A), NoDup (l1 ++ l2) -> NoDup l1 /\ NoDup l2 /\ (forall x, In x l1 -> ~ In x l2).
Proof. induction l1 as [|x r IH]; intros l2 H; [split; [constructor|split; [exact H|intros ? []]]|].
  cbn in H. inversion H; subst. destruct (IH _ H3) as (A1 & A2 & A3). rewrite in_app_iff in H2. split; [|split; [exact A2|]].
  - constructor; [tauto|exact A1].
  - intros y [<-|Hy]; [tauto|apply A3; exact Hy]. Qed.
Lemma block_kept_of : forall b, Forall kept b -> forall m vis cnt, idm vis -> cpos cnt -> NoDup (dnl b) -> clean cnt (dnl b) -> nolet_l b ->
  exists cnt', b_block m b vis cnt = (b, cnt') /\ cpos cnt' /\ (forall x, ~ In x (dnl b) -> cnt_of cnt x = 0 -> cnt_of cnt' x = 0).
Proof. intros b F. induction F as [|s r Hs Hr IH]; intros m vis cnt Iv P N C L.
  - exists cnt. split; [reflexivity|auto].
  - cbn [dnl flat_map] in N, C. inversion L; subst. destruct (nodup_split _ _ _ N) as (N1 & N2 & D).
    destruct (Hs m vis cnt Iv P N1) as (v1 & c1 & E1 & I1 & P1 & K1); [intros x Hx; apply C; apply in_app_iff; left; exact Hx|assumption|].
    destruct (IH m v1 c1 I1 P1 N2) as (c2 & E2 & P2 & K2); [|assumption|].
    { intros x Hx. apply K1; [intro F1; exact (D x F1 Hx)|apply C; apply in_app_iff; right; exact Hx]. }
    exists c2. split; [rewrite b_cons, E1, E2; reflexivity|]. split; [exact P2|].
    intros x Hx H0. cbn [dnl flat_map] in Hx. rewrite in_app_iff in Hx. apply K2; [tauto|apply K1; [tauto|exact H0]]. Qed.
Lemma stmt_kept : forall s, kept s.
Proof. refine (stmt_ind2 kept _ _ _ _ _).
  - intros a b Ha Hb m vis cnt Iv P N C L. rewrite dnums_if in N, C. apply nolet_if in L as [La Lb].
    destruct (nodup_split _ _ _ N) as (N1 & N2 & D).
    destruct (block_kept_of a Ha m vis cnt Iv P N1) as (c1 & E1 & P1 & K1); [intros x Hx; apply C; apply in_app_iff; left; exact Hx|assumption|].
    destruct (block_kept_of b Hb m vis c1 Iv P1 N2) as (c2 & E2 & P2 & K2); [|assumption|].
    { intros x Hx. apply K1; [intro F1; exact (D x F1 Hx)|apply C; apply in_app_iff; right; exact Hx]. }
    exists vis, c2. split; [rewrite b_if, E1, E2; reflexivity|]. split; [exact Iv|]. split; [exact P2|].
    intros x Hx H0. rewrite dnums_if, in_app_iff in Hx. apply K2; [tauto|apply K1; [tauto|exact H0]].
  - intros b Hb m vis cnt Iv P N C L. rewrite dnums_loop in N, C. apply nolet_loop in L.
    destruct (block_kept_of b Hb m vis cnt Iv P N C L) as (c1 & E1 & P1 & K1). exists vis, c1. split; [rewrite b_loop, E1; reflexivity|].
    split; [exact Iv|]. split; [exact P1|rewrite dnums_loop; exact K1].
  - intros b Hb m vis cnt Iv P N C L. rewrite dnums_blk in N, C. apply nolet_blk in L.
    destruct (block_kept_of b Hb m vis cnt Iv P N C L) as (c1 & E1 & P1 & K1). exists vis, c1. split; [rewrite b_blk, E1; reflexivity|].
    split; [exact Iv|]. split; [exact P1|rewrite dnums_blk; exact K1].
  - intros s Hs m vis cnt Iv P N C L.
    destruct s; try contradiction;
      try (exists vis, cnt; cbn [b_stmt]; rewrite ?idm_busep, ?idm_buse, ?idm_map by exact Iv; split; [reflexivity|split; [exact Iv|split; [exact P|auto]]]).
    + destruct (bobj_clean m vis cnt v Iv P) as (E & I1 & P1 & K); [apply C; left; reflexivity|].
      exists (aput vis v v), (aput cnt v 1). cbn [b_stmt]. rewrite E. split; [reflexivity|]. split; [exact I1|]. split; [exact P1|].
      intros x Hx. apply K. intro F. apply Hx. left. symmetry. exact F.
    + destruct (bobj_clean m vis cnt v Iv P) as (E & I1 & P1 & K); [apply C; left; reflexivity|].
      exists (aput vis v v), (aput cnt v 1). cbn [b_stmt]. rewrite E. split; [reflexivity|]. split; [exact I1|]. split; [exact P1|].
      intros x Hx. apply K. intro F. apply Hx. left. symmetry. exact F.
  - intros l b Hb m vis cnt Iv P N C L. destruct (Hb m vis cnt Iv P N C L) as (v1 & c1 & E1 & K). exists v1, c1. split; [|exact K].
    change (b_stmt m (SLab l b) vis cnt) with (let '(b', c) := b_block m b vis cnt in ([SLab l b'], vis, c)). rewrite b_blk in E1.
    destruct (b_block m b vis cnt) as [b' c]. injection E1 as -> <- <-. reflexivity.
Qed.
Lemma params_clean : forall m rps vis cnt, idm vis -> cpos cnt -> NoDup (map fst rps) -> clean cnt (map fst rps) ->
  exists vis' cnt', b_params m rps vis cnt = (rps, vis', cnt') /\ idm vis' /\ cpos cnt' /\ (forall x, ~ In x (map fst rps) -> cnt_of cnt x = 0 -> cnt_of cnt' x = 0).
Proof. intros m rps. induction rps as [|[p t] r IH]; intros vis cnt Iv P N C.
  - exists vis, cnt. repeat split; auto.
  - cbn [map fst] in N, C. inversion N; subst. destruct (bobj_clean m vis cnt p Iv P) as (E & I1 & P1 & K); [apply C; left; reflexivity|].
    destruct (IH (aput vis p p) (aput cnt p 1) I1 P1 H2) as (v2 & c2 & E2 & I2 & P2 & K2).
    { intros b Hb. apply K; [intros ->; contradiction|apply C; right; exact Hb]. }
    exists v2, c2. cbn [b_params fst snd]. rewrite E, E2. split; [reflexivity|]. split; [exact I2|]. split; [exact P2|].
    intros x Hx H0. apply K2; [intro F; apply Hx; right; exact F|apply K; [intros ->; apply Hx; left; reflexivity|exact H0]]. Qed.

(* ---------- idempotence ---------- *)
Lemma param_le : forall (ps:list (nat*ty)) x, In x (map fst ps) -> x <= fold_right (fun p r => Nat.max (fst p) r) 0 ps.
Proof. induction ps as [|[a t] r IH]; intros x H; [destruct H|]. cbn [fold_right fst map] in *. destruct H as [<-|H]; [lia|]. specialize (IH x H). lia. Qed.
Lemma bstride_big : forall g, Nat.max (fold_right (fun p r => Nat.max (fst p) r) 0 (params g)) (fold_right (fun s r => Nat.max (bmx s) r) 0 (body g)) < bstride g.
Proof. intro g. unfold bstride. set (M := Nat.max _ _). pose proof (Nat.div_mod (M + 2) 1000 ltac:(lia)). pose proof (Nat.mod_upper_bound (M + 2) 1000 ltac:(lia)). lia. Qed.
Lemma bstride_div : forall g, Nat.divide 1000 (bstride g).
Proof. intro g. unfold bstride. eexists. apply Nat.mul_comm. Qed.
Lemma bstride_pos : forall g, 0 < bstride g.
Proof. intro g. pose proof (bstride_big g). lia. Qed.
Lemma body_low : forall g, low_l (bstride g) (body g).
Proof. intro g. pose proof (bstride_big g). apply fr_max; [apply bstride_pos|lia]. Qed.
Lemma params_low : forall g p, In p (map fst (params g)) -> p < bstride g.
Proof. intros g p H. pose proof (bstride_big g). pose proof (param_le _ _ H). lia. Qed.
Lemma cpos_nil : cpos []. Proof. intros v n H. discriminate. Qed.
(** what resolution gives for one function *)
Lemma resolve_facts : forall g, exists out c', b_block (bstride g) (body g) (pvis g) (pcnt g) = (out, c') /\ resolve_body g = out
  /\ cpos (pcnt g) /\ rng (bstride g) [] (pcnt g) (map fst (rparams g)) /\ NoDup (map fst (rparams g)) /\ map snd (rparams g) = map snd (params g)
  /\ rng (bstride g) (pcnt g) c' (dnl out) /\ NoDup (dnl out) /\ nolet_l out.
Proof. intro g. unfold resolve_body, rparams, pvis, pcnt.
  destruct (b_params (bstride g) (params g) [] []) as [[rps vis] c0] eqn:E. cbn [fst snd].
  destruct (params_good _ _ _ _ _ _ _ (bstride_div g) (params_low g) cpos_nil E) as (M0 & R0 & N0 & T0).
  destruct (b_block (bstride g) (body g) vis c0) as [out c'] eqn:Eb. exists out, c'. cbn [fst].
  destruct (block_good _ _ (bstride_pos g) (bstride_div g) (body_low g) _ _ _ _ Eb) as (M1 & R1 & N1 & L1).
  pose proof (proj2 M0 cpos_nil) as P0. repeat split; auto. Qed.
Theorem resolve_body_idem : forall g, resolve_body (resolve_fn g) = resolve_body g /\ rparams (resolve_fn g) = rparams g /\ rroutes (resolve_fn g) = rroutes g.
Proof. intro g. destruct (resolve_facts g) as (out & c' & E & Eo & P0 & R0 & N0 & T0 & R1 & N1 & L1).
  set (m2 := bstride (resolve_fn g)).
  destruct (params_clean m2 (rparams g) [] []) as (v2 & c2 & E2 & I2 & P2 & K2);
    [intros n x H; discriminate|apply cpos_nil|exact N0| |].
  { intros b Hb. destruct (R0 b Hb) as (v & k & _ & _ & _ & D). unfold cnt_of. cbn [aget]. rewrite D. reflexivity. }
  assert (EP : b_params m2 (params (resolve_fn g)) [] [] = (rparams g, v2, c2)) by exact E2.
  assert (Erp : rparams (resolve_fn g) = rparams g) by (unfold rparams at 1; fold m2; rewrite EP; reflexivity).
  split; [|split; [exact Erp|]].
  - unfold resolve_body at 1. unfold pvis, pcnt. fold m2. rewrite EP. cbn [fst snd].
    change (body (resolve_fn g)) with (resolve_body g). rewrite Eo.
    destruct (block_kept_of out (proj2 (Forall_forall _ _) (fun s _ => stmt_kept s)) m2 v2 c2 I2 P2 N1) as (c3 & E3 & _); [|exact L1|rewrite E3; reflexivity].
    intros b Hb. destruct (R1 b Hb) as (v & k & Hv & Ev & Hk & D). apply K2; [|unfold cnt_of; cbn [aget]; rewrite D; reflexivity].
    intro F. destruct (R0 b F) as (w & j & Hw & Ew & Hj & _). destruct (bnum_inj (bstride g) v k w j Hv Hw) as [-> ->]; [congruence|lia].
  - unfold rroutes at 1. change (routes (resolve_fn g)) with (rroutes g).
    assert (Ev : pvis (resolve_fn g) = v2) by (unfold pvis; fold m2; rewrite EP; reflexivity). rewrite Ev.
    destruct (rroutes g) as [r|]; [|reflexivity]. cbn [option_map]. f_equal.
    assert (Q : forall s, r_slot v2 s = s) by (intros [p l|l|]; cbn [r_slot]; rewrite ?idm_buse by exact I2; reflexivity).
    rewrite <- (map_id r) at 2. apply map_ext. intros [a b]. cbn [fst snd]. rewrite !Q. reflexivity.
Qed.
Corollary resolve_fn_idem : forall g, resolve_fn (resolve_fn g) = resolve_fn g.
Proof. intro g. destruct (resolve_body_idem g) as (A & B & C). unfold resolve_fn at 1. rewrite A, B, C. reflexivity. Qed.

(* ---------- the bridge theorem: statement ---------- *)
(** a lowered programme and its resolved form have the same runs: the same choice stream and fuel give the same final state (uses, writes, leases, dangling, premise, objects,
    choices left), and one run completes iff the other does *)
Definition bridge_run_stmt : Prop := forall P entry fuel chs, lowered P = true ->
  snd (run (map resolve_fn P) entry fuel chs) = snd (run P entry fuel chs) /\
  (fst (run (map resolve_fn P) entry fuel chs) = None <-> fst (run P entry fuel chs) = None).
(** what it gives for the violation notions *)
Lemma bridge_viol : bridge_run_stmt -> forall P entry, lowered P = true ->
  (forall fuel chs, ViolX (map resolve_fn P) entry fuel chs <-> ViolX P entry fuel chs) /\
  (forall fuel chs, Dangling (map resolve_fn P) entry fuel chs <-> Dangling P entry fuel chs) /\
  (forall fuel chs, mng_alive (map resolve_fn P) entry fuel chs <-> mng_alive P entry fuel chs).
Proof. intros B P entry H.
  assert (V : forall fuel chs, ViolX (map resolve_fn P) entry fuel chs <-> ViolX P entry fuel chs).
  { intros fuel chs. unfold ViolX. rewrite (proj1 (B P entry fuel chs H)). reflexivity. }
  assert (D : forall fuel chs, Dangling (map resolve_fn P) entry fuel chs <-> Dangling P entry fuel chs).
  { intros fuel chs. unfold Dangling. rewrite (proj1 (B P entry fuel chs H)). reflexivity. }
  split; [exact V|split; [exact D|]].
  intros fuel chs. unfold mng_alive. rewrite (proj1 (B P entry fuel chs H)). reflexivity. Qed.

(* ---------- the resolved form of a well-scoped function is well-scoped ---------- *)
Definition sc_list (l:list stmt) (s:scst) : scst := fold_left (fun s x => sc_stmt x s) l s.
Definition sc_scope (b:list stmt) (s:scst) : scst :=
  let s1 := sc_list b (mkSC [] (sc_inf s) (sc_used s) (sc_fresh s) (sc_ok s)) in
  mkSC (sc_cur s) (sc_inf s) (sc_used s1) (sc_fresh s1) (sc_ok s1).
Lemma sc_blk : forall b s, sc_stmt (SBlk b) s = sc_scope b s. Proof. reflexivity. Qed.
Lemma sc_loop : forall b s, sc_stmt (SLoop b) s = sc_scope b s. Proof. reflexivity. Qed.
Lemma sc_if : forall a b s, sc_stmt (SIf a b) s = sc_scope b (sc_scope a s). Proof. reflexivity. Qed.
Lemma smem_in : forall v l, smem v l = true <-> In v l.
Proof. intros v l. unfold smem. rewrite existsb_exists. split.
  - intros (x & H & E). apply Nat.eqb_eq in E. subst. exact H.
  - intro H. exists v. split; [exact H|apply Nat.eqb_refl]. Qed.
Lemma smem_nin : forall v l, smem v l = false <-> ~ In v l.
Proof. intros v l. rewrite <- smem_in. destruct (smem v l); split; intro H; try discriminate; auto. exfalso. apply H. reflexivity. Qed.
Lemma sc_list_ok_of : forall l, Forall (fun x => forall s, sc_ok (sc_stmt x s) = true -> sc_ok s = true) l ->
  forall s, sc_ok (sc_list l s) = true -> sc_ok s = true.
Proof. intros l F. induction F as [|x r Hx Hr IH]; intros s H; [exact H|]. cbn [sc_list fold_left] in H. apply Hx. apply IH. exact H. Qed.
Lemma sdefs_back : forall l s, sc_ok (fold_left (fun s v => sdef v s) l s) = true -> sc_ok s = true.
Proof. induction l as [|v r IH]; intros s H; [exact H|]. cbn [fold_left] in H. apply IH in H. unfold sdef in H. cbn [sc_ok] in H. apply andb_true_iff in H. exact (proj1 H). Qed.
Lemma sc_ok_back : forall x s, sc_ok (sc_stmt x s) = true -> sc_ok s = true.
Proof. refine (stmt_ind2 (fun x => forall s, sc_ok (sc_stmt x s) = true -> sc_ok s = true) _ _ _ _ _).
  - intros a b Ha Hb s H. rewrite sc_if in H. cbn [sc_scope sc_ok] in H. apply (sc_list_ok_of _ Hb) in H. cbn [sc_ok] in H.
    apply (sc_list_ok_of _ Ha) in H. exact H.
  - intros b Hb s H. rewrite sc_loop in H. cbn [sc_scope sc_ok] in H. apply (sc_list_ok_of _ Hb) in H. exact H.
  - intros b Hb s H. rewrite sc_blk in H. cbn [sc_scope sc_ok] in H. apply (sc_list_ok_of _ Hb) in H. exact H.
  - intros x Hx s H. destruct x; try contradiction; cbn [sc_stmt] in H; try exact H;
      try (exact (sdefs_back _ _ H));
      unfold sdef, sdecl_new in H; cbn [sc_ok] in H; apply andb_true_iff in H; exact (proj1 H).
  - intros l b Hb. exact Hb.
Qed.
Lemma sc_list_ok : forall l s, sc_ok (sc_list l s) = true -> sc_ok s = true.
Proof. intro l. apply sc_list_ok_of. apply Forall_forall. intros x _. apply sc_ok_back. Qed.

Definition alloc (m:nat) (c:amap) (x:nat) : Prop := exists v k, v < m /\ x = bnum m v k /\ k < cnt_of c v.
Lemma alloc_mono : forall m c c' x, mono c c' -> alloc m c x -> alloc m c' x.
Proof. intros m c c' x M (u & k & A & B & C). exists u, k. pose proof (proj1 M u). repeat split; auto; lia. Qed.
Lemma nodupb_iff : forall l, nodupb l = true <-> NoDup l.
Proof. induction l as [|x r IH]; [split; [constructor|reflexivity]|]. cbn [nodupb]. rewrite andb_true_iff, negb_true_iff, smem_nin, IH. split.
  - intros [A B]. constructor; assumption.
  - intro H. inversion H; subst. auto. Qed.
(** under distinct parameters, what [b_params] gives, identifier by identifier *)
Definition ren (m p:nat) : nat := bnum m p (cnt_of [] p).
Lemma b_params_spec : forall m ps vis cnt, NoDup (map fst ps) -> (forall p, In p (map fst ps) -> cnt_of cnt p = cnt_of [] p) ->
  exists vis' cnt', b_params m ps vis cnt = (map (fun pt => (ren m (fst pt), snd pt)) ps, vis', cnt')
  /\ (forall y, aget vis' y = if smem y (map fst ps) then Some (ren m y) else aget vis y)
  /\ (forall y, cnt_of cnt' y = if smem y (map fst ps) then S (cnt_of [] y) else cnt_of cnt y).
Proof. intros m ps. induction ps as [|[p t] r IH]; intros vis cnt N C.
  - exists vis, cnt. repeat split; auto.
  - cbn [map fst] in N, C. inversion N; subst.
    assert (Cp : cnt_of cnt p = cnt_of [] p) by (apply C; left; reflexivity).
    destruct (IH (aput vis p (ren m p)) (aput cnt p (S (cnt_of [] p))) H2) as (v2 & c2 & E2 & V & K).
    { intros q Hq. rewrite cnt_of_aput. destruct (Nat.eqb p q) eqn:F; [apply Nat.eqb_eq in F; subst; contradiction|]. apply C. right. exact Hq. }
    exists v2, c2. split; [|split].
    + cbn [b_params map fst snd]. rewrite bobj_eq, Cp. fold (ren m p). rewrite E2. reflexivity.
    + intro y. rewrite V. cbn [map fst smem existsb]. destruct (Nat.eqb y p) eqn:F; cbn [orb].
      * apply Nat.eqb_eq in F. subst y. assert (A : smem p (map fst r) = false) by (apply smem_nin; exact H1). unfold smem in A |- *. rewrite A, aget_aput, Nat.eqb_refl. reflexivity.
      * unfold smem. destruct (existsb (Nat.eqb y) (map fst r)); [reflexivity|]. rewrite aget_aput, Nat.eqb_sym, F. reflexivity.
    + intro y. rewrite K. cbn [map fst smem existsb]. destruct (Nat.eqb y p) eqn:F; cbn [orb].
      * apply Nat.eqb_eq in F. subst y. assert (A : smem p (map fst r) = false) by (apply smem_nin; exact H1). unfold smem in A |- *. rewrite A, cnt_of_aput, Nat.eqb_refl. reflexivity.
      * unfold smem. destruct (existsb (Nat.eqb y) (map fst r)); [reflexivity|]. rewrite cnt_of_aput, Nat.eqb_sym, F. reflexivity. Qed.
Lemma param_facts : forall g, NoDup (map fst (params g)) ->
  rparams g = map (fun pt => (ren (bstride g) (fst pt), snd pt)) (params g)
  /\ (forall y, aget (pvis g) y = if smem y (map fst (params g)) then Some (ren (bstride g) y) else None)
  /\ (forall y, cnt_of (pcnt g) y = if smem y (map fst (params g)) then S (cnt_of [] y) else cnt_of [] y).
Proof. intros g N. destruct (b_params_spec (bstride g) (params g) [] [] N (fun p _ => eq_refl)) as (v & c & E & V & K).
  unfold rparams, pvis, pcnt. rewrite E. repeat split; auto. Qed.

(* ====================================================================================================================================== *)
(* the simulation *)
(* ---------- association lists ---------- *)
Lemma alook_aset : forall (A:Type) (l:list (nat*A)) k x y, alook (aset l k x) y = if Nat.eqb k y then Some x else alook l y.
Proof. induction l as [|[a z] r IH]; intros k x y; cbn [aset alook].
  - reflexivity.
  - destruct (Nat.eqb a k) eqn:E; cbn [alook].
    + apply Nat.eqb_eq in E. subst a. destruct (Nat.eqb k y); reflexivity.
    + rewrite IH. destruct (Nat.eqb a y) eqn:F; [|reflexivity]. destruct (Nat.eqb k y) eqn:G; [|reflexivity].
      apply Nat.eqb_eq in F, G. subst. rewrite Nat.eqb_refl in E. discriminate. Qed.
Lemma alook_none : forall (A:Type) (l:list (nat*A)) k, ~ In k (map fst l) -> alook l k = None.
Proof. induction l as [|[a z] r IH]; intros k H; [reflexivity|]. cbn [map fst alook] in *.
  destruct (Nat.eqb a k) eqn:E; [apply Nat.eqb_eq in E; exfalso; apply H; left; exact E|]. apply IH. intro F. apply H. right. exact F. Qed.
Lemma alook_in : forall (A:Type) (l:list (nat*A)) k x, alook l k = Some x -> In (k,x) l.
Proof. induction l as [|[a z] r IH]; intros k x H; [discriminate|]. cbn [alook] in H. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. injection H as ->. subst. left. reflexivity.
  - right. apply IH. exact H. Qed.
Lemma in_alook : forall (A:Type) (l:list (nat*A)) k x, NoDup (map fst l) -> In (k,x) l -> alook l k = Some x.
Proof. induction l as [|[a z] r IH]; intros k x N H; [destruct H|]. cbn [map fst] in N. inversion N; subst. cbn [alook]. destruct H as [H|H].
  - injection H as -> ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb a k) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply H2; change k with (fst (k,x)); apply in_map; exact H|]. apply IH; assumption. Qed.
Lemma aset_keys : forall (A:Type) (l:list (nat*A)) k x y, In y (map fst (aset l k x)) <-> y = k \/ In y (map fst l).
Proof. induction l as [|[a z] r IH]; intros k x y; cbn [aset map fst].
  - cbn. intuition congruence.
  - destruct (Nat.eqb a k) eqn:E; cbn [map fst In].
    + apply Nat.eqb_eq in E. subst. intuition congruence.
    + rewrite IH. intuition congruence. Qed.
Lemma aset_nd : forall (A:Type) (l:list (nat*A)) k x, NoDup (map fst l) -> NoDup (map fst (aset l k x)).
Proof. induction l as [|[a z] r IH]; intros k x N; cbn [aset map fst].
  - constructor; [intros []|constructor].
  - cbn [map fst] in N. inversion N; subst. destruct (Nat.eqb a k) eqn:E; cbn [map fst].
    + constructor; assumption.
    + constructor; [|apply IH; assumption]. rewrite aset_keys. apply Nat.eqb_neq in E. intros [F|F]; [congruence|contradiction]. Qed.
Lemma adel_keys : forall (A:Type) (l:list (nat*A)) k y, In y (map fst (adel l k)) -> In y (map fst l).
Proof. induction l as [|[a z] r IH]; intros k y H; [exact H|]. cbn [adel] in H. destruct (Nat.eqb a k); cbn [map fst In] in *; [right; exact H|].
  destruct H as [H|H]; [left; exact H|right; exact (IH _ _ H)]. Qed.
Lemma adel_nd : forall (A:Type) (l:list (nat*A)) k, NoDup (map fst l) -> NoDup (map fst (adel l k)).
Proof. induction l as [|[a z] r IH]; intros k N; [constructor|]. cbn [map fst] in N. inversion N; subst. cbn [adel]. destruct (Nat.eqb a k); [assumption|].
  cbn [map fst]. constructor; [|apply IH; assumption]. intro F. apply H1. exact (adel_keys _ _ _ _ F). Qed.
Lemma alook_adel : forall (A:Type) (l:list (nat*A)) k y, NoDup (map fst l) -> alook (adel l k) y = if Nat.eqb k y then None else alook l y.
Proof. induction l as [|[a z] r IH]; intros k y N; cbn [adel alook].
  - destruct (Nat.eqb k y); reflexivity.
  - cbn [map fst] in N. inversion N; subst. destruct (Nat.eqb a k) eqn:E.
    + apply Nat.eqb_eq in E. subst a. destruct (Nat.eqb k y) eqn:F; [|reflexivity]. apply Nat.eqb_eq in F. subst. apply alook_none. exact H1.
    + cbn [alook]. rewrite IH by assumption. destruct (Nat.eqb a y) eqn:F; [|reflexivity]. apply Nat.eqb_eq in F. subst. rewrite Nat.eqb_sym, E. reflexivity. Qed.
Lemma alook_restore : forall (A:Type) (l:list (nat*A)) k o y, NoDup (map fst l) -> alook (restore l k o) y = if Nat.eqb k y then o else alook l y.
Proof. intros A l k o y N. destruct o as [x|]; cbn [restore]; [apply alook_aset|apply alook_adel; exact N]. Qed.
Lemma restore_nd : forall (A:Type) (l:list (nat*A)) k o, NoDup (map fst l) -> NoDup (map fst (restore l k o)).
Proof. intros A l k [x|] N; cbn [restore]; [apply aset_nd|apply adel_nd]; exact N. Qed.
Lemma tlookup_tput : forall l v o y, tlookup (tput l v o) y = if Nat.eqb v y then o else tlookup l y.
Proof. induction l as [|[a t] r IH]; intros v o y; cbn [tput].
  - destruct o as [t'|]; cbn [tlookup]; destruct (Nat.eqb v y); reflexivity.
  - destruct (Nat.eqb a v) eqn:E.
    + apply Nat.eqb_eq in E. subst a. destruct o as [t'|].
      * cbn [tlookup]. destruct (Nat.eqb v y); reflexivity.
      * rewrite IH. cbn [tlookup]. destruct (Nat.eqb v y); reflexivity.
    + cbn [tlookup]. rewrite IH. destruct (Nat.eqb a y) eqn:F; [|reflexivity]. apply Nat.eqb_eq in F. subst. rewrite Nat.eqb_sym, E. reflexivity. Qed.

(* ---------- what an identifier means in an environment ---------- *)
Record V := mkV { vi : bool; vv : option val; vo : option nat; vtv : option ty; vto : option ty; vts : option ty }.
Definition view := nat -> V.
Definition names (l:list dent) : list nat := map dn l.
Definition view_of (e:env) : view := fun y =>
  mkV (smem y (names (decl e))) (alook (ev e) y) (alook (eo e) y) (tlookup (vars (eti e)) y) (tlookup (objs (eti e)) y) (tlookup (sres (eti e)) y).
Definition upd (f:view) (y:nat) (a:V) : view := fun z => if Nat.eqb y z then a else f z.
Definition setv (a:V) (x:val) : V := mkV (vi a) (Some x) (vo a) (vtv a) (vto a) (vts a).
Lemma in_decl_names : forall e y, in_decl e y = smem y (names (decl e)).
Proof. intros e y. unfold in_decl, smem, names. induction (decl e) as [|d r IH]; [reflexivity|]. cbn [existsb map]. rewrite IH, Nat.eqb_sym. reflexivity. Qed.
Lemma in_force_view : forall e y, in_force e y = vi (view_of e y) || (match vv (view_of e y) with Some _ => true | None => false end) || (match vo (view_of e y) with Some _ => true | None => false end).
Proof. intros. unfold in_force. rewrite in_decl_names. reflexivity. Qed.
Lemma smem_app : forall y a b, smem y (a ++ b) = smem y a || smem y b.
Proof. intros. unfold smem. apply existsb_app. Qed.

(* ---------- state: objects are never removed ---------- *)
Definition has (s:st) (o:nat) : Prop := alook (objt s) o <> None.
Definition keepo (s s':st) : Prop := forall o, has s o -> has s' o.
Lemma keepo_refl : forall s, keepo s s. Proof. intros s o H. exact H. Qed.
Lemma keepo_trans : forall a b c, keepo a b -> keepo b c -> keepo a c. Proof. intros a b c A B o H. auto. Qed.
Definition Mon {A} (m:M A) : Prop := forall s, keepo s (snd (m s)).
Lemma mon_ret : forall A (x:A), Mon (mret x). Proof. intros A x s o H. exact H. Qed.
Lemma mon_abort : forall A, Mon (@mabort A). Proof. intros A s o H. exact H. Qed.
Lemma mon_bind : forall A B (m:M A) (k:A -> M B), Mon m -> (forall a, Mon (k a)) -> Mon (mbind m k).
Proof. intros A B m k H1 H2 s. unfold mbind. specialize (H1 s). destruct (m s) as [[a|] s1]; [|exact H1].
  exact (keepo_trans _ _ _ H1 (H2 a s1)). Qed.
Lemma has_aset : forall (l:list (nat*obj)) k x o, alook l o <> None -> alook (aset l k x) o <> None.
Proof. intros. rewrite alook_aset. destruct (Nat.eqb k o); [discriminate|exact H]. Qed.
End WithTable.
Ltac monp := intros s0 o0 H0; unfold has in *; cbn; solve [exact H0 | apply has_aset; exact H0].
Section WithTable.
Context {TB:Table}.
Lemma mon_tick : Mon tick. Proof. monp. Qed.
Lemma mon_mget : Mon mget. Proof. monp. Qed.
Lemma mon_add_use : forall b t l, Mon (add_use b t l). Proof. intros. monp. Qed.
Lemma mon_add_write : forall t l a f, Mon (add_write t l a f). Proof. intros. monp. Qed.
Lemma mon_set_prem : Mon set_prem. Proof. monp. Qed.
Lemma mon_choose_any : Mon choose_any. Proof. intros s o H. unfold choose_any. destruct (ch s); exact H. Qed.
Lemma mon_any_place : forall l, Mon (any_place l).
Proof. intros l s o H. destruct (any_place_run l s) as (p&c&->). exact H. Qed.
Lemma mon_choose : forall n, Mon (choose n). Proof. intros n s o H. unfold choose. destruct (ch s); exact H. Qed.
Lemma mon_freshM : Mon freshM. Proof. monp. Qed.
Lemma mon_mkobj : forall b t, Mon (mkobj b t). Proof. intros b t. monp. Qed.
Lemma mon_newlease : forall l f, Mon (newlease l f). Proof. intros. unfold newlease. apply mon_bind; [apply mon_tick|intro]. monp. Qed.
Lemma mon_getobj : forall i, Mon (getobj i). Proof. intros i s o H. unfold getobj. destruct (alook (objt s) i); exact H. Qed.
Lemma mon_modobj : forall i f, Mon (modobj i f).
Proof. intros i f s o H. unfold modobj. destruct (alook (objt s) i); [|exact H]. unfold has in *. cbn. apply has_aset. exact H. Qed.
Lemma mon_kill : forall i, Mon (kill i). Proof. intro. apply mon_modobj. Qed.
Lemma mon_bump : forall i, Mon (bump_mng i). Proof. intro. apply mon_modobj. Qed.
Lemma mon_store_cell : forall i k v f, Mon (store_cell i k v f). Proof. intros. apply mon_modobj. Qed.
Lemma mon_del_cell : forall i k, Mon (del_cell i k). Proof. intros. apply mon_modobj. Qed.
Lemma mon_deadderef : forall A, Mon (@deadderef A).
Proof. intros A s o H. exact H. Qed.
Lemma mon_thru : forall q p, Mon (thru q p).
Proof. intros q p. unfold thru. destruct q as [|k [oid p0] lam f]; [apply mon_abort|].
  destruct k; try apply mon_abort; (apply mon_bind; [apply mon_getobj|intro ob]; destruct (alive ob); [apply mon_ret|apply mon_deadderef]). Qed.
Lemma mon_elems : forall p, Mon (elems p).
Proof. induction p as [|f r IH]; cbn [elems]; [apply mon_ret|]. destruct (Nat.eqb f fE).
  - apply mon_bind; [apply mon_choose_any|intro]. apply mon_bind; [exact IH|intro; apply mon_ret].
  - apply mon_bind; [exact IH|intro; apply mon_ret]. Qed.
(* ---------- two runs side by side ---------- *)
Definition R2 {A B} (m:M A) (m':M B) (Q:A -> B -> st -> Prop) (s:st) : Prop :=
  snd (m s) = snd (m' s) /\ keepo s (snd (m s)) /\
  match fst (m s), fst (m' s) with Some a, Some b => Q a b (snd (m s)) | None, None => True | _, _ => False end.
Lemma r2_bind : forall A B C D (m:M A) (m':M B) (k:A -> M C) (k':B -> M D) (Q:A -> B -> st -> Prop) (S:C -> D -> st -> Prop) s,
  R2 m m' Q s -> (forall a b s1, Q a b s1 -> keepo s s1 -> R2 (k a) (k' b) S s1) -> R2 (mbind m k) (mbind m' k') S s.
Proof. intros A B C D m m' k k' Q S s (E & K & H) F. unfold R2, mbind. destruct (m s) as [[a|] s1], (m' s) as [[b|] s1']; cbn [fst snd] in *; try contradiction; subst s1'.
  - destruct (F a b s1 H K) as (E2 & K2 & H2). split; [exact E2|]. split; [exact (keepo_trans _ _ _ K K2)|exact H2].
  - split; [reflexivity|split; [exact K|exact I]]. Qed.
(** the same action on both sides (it does not read the environment) *)
Lemma r2_same : forall A C D (m:M A) (k:A -> M C) (k':A -> M D) (S:C -> D -> st -> Prop) s,
  Mon m -> (forall a s1, keepo s s1 -> R2 (k a) (k' a) S s1) -> R2 (mbind m k) (mbind m k') S s.
Proof. intros A C D m k k' S s Hm F. apply r2_bind with (Q := fun a b _ => a = b).
  - split; [reflexivity|]. split; [apply Hm|]. destruct (fst (m s)); [reflexivity|exact I].
  - intros a b s1 <- K. apply F. exact K. Qed.
Lemma r2_ret : forall A B (a:A) (b:B) (Q:A -> B -> st -> Prop) s, Q a b s -> R2 (mret a) (mret b) Q s.
Proof. intros. split; [reflexivity|]. split; [apply keepo_refl|exact H]. Qed.
Lemma r2_abort : forall A B (Q:A -> B -> st -> Prop) s, R2 mabort mabort Q s.
Proof. intros. split; [reflexivity|]. split; [apply keepo_refl|exact I]. Qed.
Lemma r2_refl : forall A (m:M A) (Q:A -> A -> st -> Prop) s, Mon m -> (forall a s1, keepo s s1 -> Q a a s1) -> R2 m m Q s.
Proof. intros A m Q s Hm H. split; [reflexivity|]. split; [apply Hm|]. specialize (Hm s). destruct (m s) as [[a|] s1]; cbn [fst snd] in *; [apply H; exact Hm|exact I]. Qed.
Lemma r2_wk : forall A B (m:M A) (m':M B) (Q S:A -> B -> st -> Prop) s, R2 m m' Q s -> (forall a b s1, Q a b s1 -> keepo s s1 -> S a b s1) -> R2 m m' S s.
Proof. intros A B m m' Q S s (E & K & H) F. split; [exact E|]. split; [exact K|]. destruct (fst (m s)), (fst (m' s)); auto. Qed.

(* ---------- the invariant ---------- *)
(** one scope in force: what the resolver had when it began ([l_vis0], [l_cnt0], [l_D0]) and the declarations made in it, by both runs *)
Record lvl := mkL { l_vis0 : amap; l_cnt0 : amap; l_D0 : list nat; l_d : list dent; l_d' : list dent }.
Fixpoint below (K:list lvl) : list dent := match K with [] => [] | l :: r => below r ++ l_d l end.
Fixpoint below' (K:list lvl) : list dent := match K with [] => [] | l :: r => below' r ++ l_d' l end.
(** the meanings after the declarations [lv] (above [bel]) have gone out of extent *)
Definition popv (lv bel:list dent) (f:view) : view := fun y =>
  match find (fun d => Nat.eqb (dn d) y) lv with
  | Some d => mkV (smem y (names bel)) (dsv d) (dso d) (dtv d) (dto d) (dts d)
  | None => f y end.
Definition legit (m y:nat) : Prop := y < m \/ isstatn y = true.
(** [D]: identifiers that are left out of the relation (they mean nothing) *)
Record Base (m:nat) (vis cnt:amap) (D:list nat) (f f':view) (s:st) : Prop := mkBase {
  b_rel : forall y, legit m y -> ~ In y D -> f y = f' (buse vis y);
  b_inj : forall y z, legit m y -> legit m z -> ~ In y D -> ~ In z D -> buse vis y = buse vis z -> y = z;
  b_alloc : forall y b, aget vis y = Some b -> alloc m cnt b;
  b_force : forall y b, aget vis y = Some b -> isstatn y = true -> ~ In y D -> vi (f y) = true \/ vv (f y) <> None \/ vo (f y) <> None;
  b_obj : forall y o, vo (f y) = Some o -> has s o;
  b_cpos : cpos cnt }.
Record Lev (m:nat) (l:lvl) (vis:amap) (D:list nat) (f:view) : Prop := mkLev {
  v_nd : NoDup (names (l_d l));
  v_nd' : NoDup (names (l_d' l));
  v_dom : forall y, In y (names (l_d l)) -> y < m /\ ~ In y (l_D0 l);
  v_vis : forall y, ~ In y (names (l_d l)) -> aget vis y = aget (l_vis0 l) y;
  v_D0 : incl (l_D0 l) D;
  v_D : forall y, In y D -> In y (l_D0 l) \/ In y (names (l_d l));
  v_to : forall y, In y (names (l_d l)) -> ~ In y D -> In (buse vis y) (names (l_d' l)) /\ aget vis y <> None;
  v_from : forall b, In b (names (l_d' l)) -> exists y, In y (names (l_d l)) /\ ~ In y D /\ buse vis y = b;
  v_dead : forall y, In y (names (l_d l)) -> In y D -> vo (f y) = None }.
Fixpoint Inv (m:nat) (K:list lvl) (vis cnt:amap) (D:list nat) (f f':view) (s:st) {struct K} : Prop :=
  Base m vis cnt D f f' s /\
  match K with
  | [] => (forall y, vo (f y) = None) /\ (forall y, vo (f' y) = None)
  | l :: r => Lev m l vis D f /\ Inv m r (l_vis0 l) (l_cnt0 l) (l_D0 l) (popv (l_d l) (below r) f) (popv (l_d' l) (below' r) f') s
  end.
Lemma inv_base : forall m K vis cnt D f f' s, Inv m K vis cnt D f f' s -> Base m vis cnt D f f' s.
Proof. intros m [|l r] vis cnt D f f' s H; exact (proj1 H). Qed.
Lemma popv_ext : forall lv bel f g, (forall y, f y = g y) -> forall y, popv lv bel f y = popv lv bel g y.
Proof. intros lv bel f g H y. unfold popv. destruct (find _ lv); auto. Qed.
Lemma base_ext : forall m vis cnt D f f' g g' s s', (forall y, f y = g y) -> (forall y, f' y = g' y) -> keepo s s' ->
  Base m vis cnt D f f' s -> Base m vis cnt D g g' s'.
Proof. intros m vis cnt D f f' g g' s s' H H' K [A B C E F G]. constructor.
  - intros y L N. rewrite <- H, <- H'. apply A; assumption.
  - exact B. - exact C.
  - intros y b V S N. rewrite <- H. eapply E; eauto.
  - intros y o V. rewrite <- H in V. apply K. eapply F; eauto.
  - exact G. Qed.
Lemma inv_ext : forall m K vis cnt D f f' g g' s s', (forall y, f y = g y) -> (forall y, f' y = g' y) -> keepo s s' ->
  Inv m K vis cnt D f f' s -> Inv m K vis cnt D g g' s'.
Proof. intros m K. induction K as [|l r IH]; intros vis cnt D f f' g g' s s' H H' Ko [B R]; (split; [eapply base_ext; eauto|]).
  - destruct R as [R R']. split; intro y; [rewrite <- H; apply R|rewrite <- H'; apply R'].
  - destruct R as [[a b c d e0 f0 g0 h0 i0] R]. split.
    + constructor; auto. intros y Hy HD. rewrite <- H. apply i0; assumption.
    + eapply IH; [| |exact Ko|exact R]; apply popv_ext; assumption. Qed.
Lemma inv_cnt : forall m K vis cnt cnt' D f f' s, mono cnt cnt' -> Inv m K vis cnt D f f' s -> Inv m K vis cnt' D f f' s.
Proof. intros m K vis cnt cnt' D f f' s M H. assert (B := inv_base _ _ _ _ _ _ _ _ H).
  assert (B' : Base m vis cnt' D f f' s).
  { destruct B as [A Bi C E F G]. constructor; [exact A|exact Bi|intros y b V; exact (alloc_mono _ _ _ _ M (C y b V))|exact E|exact F|exact (proj2 M G)]. }
  destruct K; (split; [exact B'|exact (proj2 H)]). Qed.

(* ---------- lookups in a list of declarations ---------- *)
Lemma find_none_iff : forall lv y, find (fun d => Nat.eqb (dn d) y) lv = None <-> ~ In y (names lv).
Proof. induction lv as [|d r IH]; intro y; [split; [intros _ []|reflexivity]|]. cbn [find names map In]. destruct (Nat.eqb (dn d) y) eqn:E.
  - apply Nat.eqb_eq in E. split; [discriminate|intro H; exfalso; apply H; left; exact E].
  - apply Nat.eqb_neq in E. fold (names r). rewrite IH. tauto. Qed.
Lemma find_some_in : forall lv y d, find (fun d => Nat.eqb (dn d) y) lv = Some d -> In d lv /\ dn d = y.
Proof. intros lv y d H. apply find_some in H as [A B]. apply Nat.eqb_eq in B. auto. Qed.
Lemma popv_out : forall lv bel f y, ~ In y (names lv) -> popv lv bel f y = f y.
Proof. intros lv bel f y H. unfold popv. apply find_none_iff in H. rewrite H. reflexivity. Qed.
Lemma popv_in_indep : forall lv bel f g y, In y (names lv) -> popv lv bel f y = popv lv bel g y.
Proof. intros lv bel f g y H. unfold popv. destruct (find _ lv) eqn:E; [reflexivity|]. apply find_none_iff in E. contradiction. Qed.
Lemma popv_agree : forall lv bel f g, (forall y, ~ In y (names lv) -> f y = g y) -> forall y, popv lv bel f y = popv lv bel g y.
Proof. intros lv bel f g H y. destruct (in_dec Nat.eq_dec y (names lv)) as [I|N]; [apply popv_in_indep; exact I|]. rewrite !popv_out by exact N. apply H. exact N. Qed.

(* ---------- an assignment ---------- *)
Lemma nm_other : forall m vis cnt D f f' s y w, Base m vis cnt D f f' s -> legit m y -> legit m w -> ~ In y D -> ~ In w D -> Nat.eqb w y = false ->
  Nat.eqb (buse vis w) (buse vis y) = false.
Proof. intros m vis cnt D f f' s y w B Ly Lw Ny Nw E. apply Nat.eqb_neq. intro F. apply (b_inj _ _ _ _ _ _ _ B) in F; auto. apply Nat.eqb_neq in E. contradiction. Qed.
Lemma base_upd : forall m vis cnt D f f' s w x, Base m vis cnt D f f' s -> legit m w -> ~ In w D ->
  Base m vis cnt D (upd f w (setv (f w) x)) (upd f' (buse vis w) (setv (f' (buse vis w)) x)) s.
Proof. intros m vis cnt D f f' s w x B Lw Nw. pose proof B as B0. destruct B as [A Bi C E F G]. constructor; auto.
  - intros y Ly Ny. unfold upd. destruct (Nat.eqb w y) eqn:Q.
    + apply Nat.eqb_eq in Q. subst y. rewrite Nat.eqb_refl. rewrite <- (A w Lw Nw). reflexivity.
    + rewrite (nm_other _ _ _ _ _ _ _ y w B0 Ly Lw Ny Nw Q). apply A; assumption.
  - intros y b V S N. unfold upd. destruct (Nat.eqb w y) eqn:Q; [right; left; discriminate|]. eapply E; eauto.
  - intros y o. unfold upd. destruct (Nat.eqb w y) eqn:Q; [apply Nat.eqb_eq in Q; subst; cbn [setv vo]; apply F|apply F]. Qed.
Lemma popv_upd_out : forall lv bel f w x, ~ In w (names lv) -> forall y, popv lv bel (upd f w (setv (f w) x)) y = upd (popv lv bel f) w (setv (popv lv bel f w) x) y.
Proof. intros lv bel f w x H y. unfold upd at 2. destruct (Nat.eqb w y) eqn:Q.
  - apply Nat.eqb_eq in Q. subst y. rewrite !popv_out by exact H. unfold upd. rewrite Nat.eqb_refl. reflexivity.
  - destruct (in_dec Nat.eq_dec y (names lv)) as [I|N]; [apply popv_in_indep; exact I|]. rewrite !popv_out by exact N. unfold upd. rewrite Q. reflexivity. Qed.
Lemma popv_upd_in : forall lv bel f w a, In w (names lv) -> forall y, popv lv bel (upd f w a) y = popv lv bel f y.
Proof. intros lv bel f w a H. apply popv_agree. intros y N. unfold upd. destruct (Nat.eqb w y) eqn:Q; [apply Nat.eqb_eq in Q; subst; contradiction|reflexivity]. Qed.
Lemma inv_upd : forall m K vis cnt D f f' s w x, Inv m K vis cnt D f f' s -> legit m w -> ~ In w D ->
  Inv m K vis cnt D (upd f w (setv (f w) x)) (upd f' (buse vis w) (setv (f' (buse vis w)) x)) s.
Proof. intros m K. induction K as [|l r IH]; intros vis cnt D f f' s w x [B R] Lw Nw; (split; [apply base_upd; assumption|]).
  - destruct R as [R R']. split; intro y; unfold upd.
    + destruct (Nat.eqb w y); [cbn [setv vo]|]; apply R.
    + destruct (Nat.eqb (buse vis w) y); [cbn [setv vo]|]; apply R'.
  - destruct R as [Lv R]. split.
    + destruct Lv as [a b c d e0 f0 g0 h0 i0]. constructor; auto. intros y Hy HD. unfold upd. destruct (Nat.eqb w y) eqn:Q; [|apply i0; assumption].
      apply Nat.eqb_eq in Q. subst. contradiction.
    + destruct (in_dec Nat.eq_dec w (names (l_d l))) as [I|N].
      * destruct (v_to _ _ _ _ _ Lv w I Nw) as [I' _].
        eapply inv_ext; [| |apply keepo_refl|exact R]; intro y; symmetry; apply popv_upd_in; assumption.
      * assert (N' : ~ In (buse vis w) (names (l_d' l))).
        { intro F. destruct (v_from _ _ _ _ _ Lv _ F) as (y & Iy & Ny & Ey). assert (Ly : legit m y) by (left; apply (v_dom _ _ _ _ _ Lv y Iy)).
          apply (b_inj _ _ _ _ _ _ _ B) in Ey; auto. subst. contradiction. }
        assert (N0 : ~ In w (l_D0 l)) by (intro F; apply Nw; exact (v_D0 _ _ _ _ _ Lv w F)).
        assert (E0 : buse (l_vis0 l) w = buse vis w) by (unfold buse; rewrite (v_vis _ _ _ _ _ Lv w N); reflexivity).
        pose proof (IH _ _ _ _ _ _ w x R Lw N0) as Q. rewrite E0 in Q.
        eapply inv_ext; [| |apply keepo_refl|exact Q]; intro y; symmetry; apply popv_upd_out; assumption. Qed.
Lemma inv_push : forall m K vis cnt D f f' s, Inv m K vis cnt D f f' s -> Inv m (mkL vis cnt D [] [] :: K) vis cnt D f f' s.
Proof. intros m K vis cnt D f f' s H. split; [exact (inv_base _ _ _ _ _ _ _ _ H)|]. split.
  - constructor; cbn [l_d l_d' l_vis0 l_D0 names map].
    + constructor. + constructor. + intros y []. + reflexivity. + apply incl_refl. + intros y I. left. exact I. + intros y []. + intros b []. + intros y [].
  - cbn [l_d l_d' l_vis0 l_cnt0 l_D0]. eapply inv_ext; [| |apply keepo_refl|exact H]; reflexivity. Qed.

(* ---------- environments of the two runs ---------- *)
Definition nd (e:env) : Prop := NoDup (map fst (ev e)) /\ NoDup (map fst (eo e)).
Record Env (K:list lvl) (e e':env) : Prop := mkEnvr {
  n_decl : decl e = below K; n_decl' : decl e' = below' K; n_nd : nd e; n_nd' : nd e';
  n_eret : ewhy e = ewhy e'; n_ert : ert e = ert e'; }.
Definition G (m:nat) (K:list lvl) (vis cnt:amap) (D:list nat) (e e':env) (s:st) : Prop :=
  Env K e e' /\ Inv m K vis cnt D (view_of e) (view_of e') s.
Lemma g_keep : forall m K vis cnt D e e' s s', keepo s s' -> G m K vis cnt D e e' s -> G m K vis cnt D e e' s'.
Proof. intros m K vis cnt D e e' s s' Ko [A B]. split; [exact A|]. eapply inv_ext; [| |exact Ko|exact B]; reflexivity. Qed.
Lemma g_base : forall m K vis cnt D e e' s, G m K vis cnt D e e' s -> Base m vis cnt D (view_of e) (view_of e') s.
Proof. intros m K vis cnt D e e' s [_ H]. exact (inv_base _ _ _ _ _ _ _ _ H). Qed.
Definition ok (m:nat) (D:list nat) (y:nat) : Prop := legit m y /\ ~ In y D.
(** the six things an identifier means are equal on the two sides *)
Lemma rel6 : forall m K vis cnt D e e' s y, G m K vis cnt D e e' s -> ok m D y ->
  in_decl e y = in_decl e' (buse vis y) /\ alook (ev e) y = alook (ev e') (buse vis y) /\ alook (eo e) y = alook (eo e') (buse vis y)
  /\ tlookup (vars (eti e)) y = tlookup (vars (eti e')) (buse vis y) /\ tlookup (objs (eti e)) y = tlookup (objs (eti e')) (buse vis y)
  /\ tlookup (sres (eti e)) y = tlookup (sres (eti e')) (buse vis y).
Proof. intros m K vis cnt D e e' s y H [L N]. pose proof (b_rel _ _ _ _ _ _ _ (g_base _ _ _ _ _ _ _ _ H) y L N) as R. unfold view_of in R.
  injection R as R1 R2 R3 R4 R5 R6. rewrite !in_decl_names. repeat split; assumption. Qed.
Lemma rel_force : forall m K vis cnt D e e' s y, G m K vis cnt D e e' s -> ok m D y -> in_force e y = in_force e' (buse vis y).
Proof. intros m K vis cnt D e e' s y H O. destruct (rel6 _ _ _ _ _ _ _ _ _ H O) as (A & B & C & _). unfold in_force. rewrite A, B, C. reflexivity. Qed.

Lemma view_env_set : forall e y x z, view_of (env_set e y x) z = upd (view_of e) y (setv (view_of e y) x) z.
Proof. intros. unfold view_of, env_set, upd. cbn [decl ev eo eti]. rewrite alook_aset. destruct (Nat.eqb y z) eqn:Q; [|reflexivity].
  apply Nat.eqb_eq in Q. subst. reflexivity. Qed.
Lemma g_set : forall m K vis cnt D e e' s y x, G m K vis cnt D e e' s -> ok m D y -> G m K vis cnt D (env_set e y x) (env_set e' (buse vis y) x) s.
Proof. intros m K vis cnt D e e' s y x [A B] [L N]. split.
  - destruct A as [a b [c1 c2] [d1 d2] f g h]. constructor; cbn [env_set decl eret ewhy ert]; auto; split; cbn [env_set ev eo]; auto using aset_nd.
  - eapply inv_ext; [| |apply keepo_refl|exact (inv_upd _ _ _ _ _ _ _ _ y x B L N)]; intro z; symmetry; apply view_env_set. Qed.

(* ---------- reading a variable, defining one ---------- *)
Lemma r2_rd : forall m K vis cnt D e e' s v mv, G m K vis cnt D e e' s -> ok m D v ->
  R2 (rd e v mv) (rd e' (buse vis v) mv) (fun a a' s1 => fst a = fst a' /\ G m K vis cnt D (snd a) (snd a') s1) s.
Proof. intros m K vis cnt D e e' s v mv H O. destruct (rel6 _ _ _ _ _ _ _ _ _ H O) as (_ & B & _). unfold rd. rewrite <- B.
  destruct (alook (ev e) v) as [[|k l lam f]|]; try apply r2_abort.
  apply r2_same; [apply mon_tick|intros t s1 K1]. apply r2_same; [apply mon_add_use|intros _ s2 K2]. apply r2_ret. split; [reflexivity|]. cbn [snd].
  apply (g_keep _ _ _ _ _ _ _ s); [exact (keepo_trans _ _ _ K1 K2)|]. destruct (mv && isX (VRef k l lam f)); [exact (g_set _ _ _ _ _ _ _ _ v VDead H O)|exact H]. Qed.
Lemma r2_rdt : forall m K vis cnt D e e' s v tk, G m K vis cnt D e e' s -> ok m D v ->
  R2 (rdt e v tk) (rdt e' (buse vis v) tk) (fun a a' s1 => fst a = fst a' /\ G m K vis cnt D (snd a) (snd a') s1) s.
Proof. intros m K vis cnt D e e' s v tk H O. destruct (rel6 _ _ _ _ _ _ _ _ _ H O) as (_ & B & _). unfold rdt. rewrite <- B.
  destruct (alook (ev e) v) as [[|k l lam f]|]; try apply r2_abort.
  apply r2_same; [apply mon_tick|intros t s1 K1]. apply r2_same; [apply mon_add_use|intros _ s2 K2]. apply r2_ret. split; [reflexivity|]. cbn [snd].
  apply (g_keep _ _ _ _ _ _ _ s); [exact (keepo_trans _ _ _ K1 K2)|]. destruct (xfer tk (VRef k l lam f)); [exact (g_set _ _ _ _ _ _ _ _ v VDead H O)|exact H]. Qed.
Lemma r2_define : forall m K vis cnt D e e' s v x, G m K vis cnt D e e' s -> ok m D v ->
  R2 (define e v x) (define e' (buse vis v) x) (fun a a' s1 => G m K vis cnt D a a' s1) s.
Proof. intros m K vis cnt D e e' s v x H O. unfold define. rewrite <- (rel_force _ _ _ _ _ _ _ _ _ H O).
  destruct (in_force e v); [|apply r2_abort]. apply r2_ret. destruct (rel6 _ _ _ _ _ _ _ _ _ H O) as (_ & _ & _ & T & _). unfold vtk. rewrite <- T.
  apply g_set; assumption. Qed.
(** a definition ends a statement *)
Lemma r2_end_define : forall m K vis cnt D e e' s v x s0, G m K vis cnt D e e' s0 -> keepo s0 s -> ok m D v ->
  R2 (define e v x) (define e' (buse vis v) x) (fun a a' s1 => G m K vis cnt D a a' s1) s.
Proof. intros. apply r2_define; [eapply g_keep; eauto|assumption]. Qed.

(* ---------- places ---------- *)
Fixpoint okpl (m:nat) (D:list nat) (pl:place) : Prop := match pl with PObj o _ => ok m D o | PThru v _ => ok m D v | PCell c _ => okpl m D c end.
Lemma res_name : forall m K vis cnt D e e' s o, Nat.divide 1000 m -> G m K vis cnt D e e' s -> ok m D o -> in_force e o = false ->
  isstatn o = isstatn (buse vis o) /\ (isstatn o = true -> buse vis o = o).
Proof. intros m K vis cnt D e e' s o Hd H [L N] F. pose proof (g_base _ _ _ _ _ _ _ _ H) as B. unfold buse.
  destruct (aget vis o) as [b|] eqn:E; [|split; auto].
  assert (So : isstatn o = false).
  { destruct (isstatn o) eqn:S; [|reflexivity]. exfalso. rewrite in_force_view in F.
    apply orb_false_iff in F as [F F3]. apply orb_false_iff in F as [F1 F2].
    destruct (b_force _ _ _ _ _ _ _ B o b E S N) as [Q|[Q|Q]]; [congruence| |];
      [destruct (vv (view_of e o)); [discriminate|apply Q; reflexivity]|destruct (vo (view_of e o)); [discriminate|apply Q; reflexivity]]. }
  split; [|congruence]. rewrite So. destruct (b_alloc _ _ _ _ _ _ _ B o b E) as (u & k & Hu & -> & Hk). symmetry. apply bnum_nonstat; exact Hd. Qed.
Lemma okpl_names : forall m D pl, (forall y, In y (lw_pl pl) -> ok m D y) -> okpl m D pl.
Proof. intros m D pl. induction pl as [o p|v p|c IH p]; intros H; cbn [okpl lw_pl] in *; [apply H; left; reflexivity|apply H; left; reflexivity|apply IH; exact H]. Qed.
Lemma r2_thru : forall q p s, R2 (thru q p) (thru q p) (fun a a' _ => a = a') s.
Proof. intros. apply r2_refl; [apply mon_thru|reflexivity]. Qed.
Lemma r2_res_old : forall m K vis cnt D e e' pl s, Nat.divide 1000 m -> G m K vis cnt D e e' s -> okpl m D pl ->
  R2 (res_old e pl) (res_old e' (busep vis pl)) (fun a a' _ => a = a') s.
Proof. intros m K vis cnt D e e' pl. induction pl as [o p|v p|c IH p]; intros s Hd H Oq; cbn [busep res_old okpl] in *.
  - rewrite <- (rel_force _ _ _ _ _ _ _ _ _ H Oq). destruct (in_force e o) eqn:F.
    + destruct (rel6 _ _ _ _ _ _ _ _ _ H Oq) as (_ & _ & C & _). rewrite <- C. destruct (alook (eo e) o); [apply r2_refl; [apply mon_ret|reflexivity]|apply r2_abort].
    + destruct (res_name _ _ _ _ _ _ _ _ _ Hd H Oq F) as [Q1 Q2]. rewrite <- Q1. destruct (isstatn o); [|apply r2_abort].
      rewrite (Q2 eq_refl). apply r2_refl; [|reflexivity]. apply mon_bind; [apply mon_mget|intro sg]. destruct (Nat.ltb (stid o) (litid sg)); [apply mon_ret|apply mon_abort].
  - apply r2_bind with (Q := fun a a' s2 => fst a = fst a' /\ G m K vis cnt D (snd a) (snd a') s2).
    + apply r2_rd; assumption.
    + intros a a' s2 [E _] _. rewrite <- E. apply r2_thru.
  - apply r2_bind with (Q := fun a a' _ => a = a'); [apply IH; assumption|]. intros a a' s1 <- K1.
    apply r2_same; [apply mon_getobj|intros ob s2 K2]. destruct (negb (alive ob)); [apply r2_refl; [apply mon_deadderef|reflexivity]|].
    destruct (plook (cells ob) (snd (fst (fst a)))) as [[|k0 l0 lam f0]|]; try apply r2_abort.
    apply r2_same; [apply mon_tick|intros t s3 K3]. apply r2_same; [apply mon_add_use|intros _ s4 K4].
    apply r2_refl; [|reflexivity]. apply mon_bind; [apply mon_thru|intro; apply mon_ret]. Qed.
Lemma elems_pl_busep : forall vis pl s, elems_pl (busep vis pl) s = (option_map (busep vis) (fst (elems_pl pl s)), snd (elems_pl pl s)).
Proof. intros vis pl. induction pl as [o p|v p|c IH p]; intros s; cbn [busep elems_pl]; unfold mbind, mret.
  - destruct (elems p s) as [[?|] ?]; reflexivity.
  - destruct (elems p s) as [[?|] ?]; reflexivity.
  - rewrite IH. destruct (elems_pl c s) as [[c'|] s1]; cbn [fst snd option_map]; [|reflexivity]. destruct (elems p s1) as [[?|] ?]; reflexivity. Qed.
Lemma mon_elems_pl : forall pl, Mon (elems_pl pl).
Proof. induction pl as [o p|v p|c IH p]; cbn [elems_pl].
  - apply mon_bind; [apply mon_elems|intro; apply mon_ret].
  - apply mon_bind; [apply mon_elems|intro; apply mon_ret].
  - apply mon_bind; [exact IH|intro]. apply mon_bind; [apply mon_elems|intro; apply mon_ret]. Qed.
Lemma elems_pl_okpl : forall m D pl s q s1, elems_pl pl s = (Some q, s1) -> okpl m D pl -> okpl m D q.
Proof. intros m D pl. induction pl as [o p|v p|c IH p]; intros s q s1 E O; cbn [elems_pl] in E; unfold mbind, mret in E.
  - destruct (elems p s) as [[?|] ?]; [|discriminate]. injection E as <- <-. exact O.
  - destruct (elems p s) as [[?|] ?]; [|discriminate]. injection E as <- <-. exact O.
  - destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|discriminate]. destruct (elems p s2) as [[?|] ?]; [|discriminate]. injection E as <- <-. exact (IH _ _ _ Ec O). Qed.
Lemma r2_res : forall m K vis cnt D e e' s pl, Nat.divide 1000 m -> G m K vis cnt D e e' s -> okpl m D pl ->
  R2 (res e pl) (res e' (busep vis pl)) (fun a a' _ => a = a') s.
Proof. intros m K vis cnt D e e' s pl Hd H O. unfold res.
  apply r2_bind with (Q := fun q q' _ => q' = busep vis q /\ okpl m D q).
  - unfold R2. rewrite elems_pl_busep. cbn [fst snd]. split; [reflexivity|]. split; [apply mon_elems_pl|].
    destruct (elems_pl pl s) as [[q|] s1] eqn:E; cbn [fst snd option_map]; [|exact Logic.I]. split; [reflexivity|exact (elems_pl_okpl _ _ _ _ _ _ E O)].
  - intros q q' s1 [-> Oq] K1. apply (r2_res_old m K vis cnt D e e' q s1 Hd); [eapply g_keep; [exact K1|exact H]|exact Oq]. Qed.
Lemma ety_rel : forall m K vis cnt D e e' s pl, Nat.divide 1000 m -> G m K vis cnt D e e' s -> okpl m D pl -> ety e pl = ety e' (busep vis pl).
Proof. intros m K vis cnt D e e' s pl Hd H. induction pl as [o p|v p|c IH p]; intros O; cbn [busep ety okpl] in *.
  - rewrite <- (rel_force _ _ _ _ _ _ _ _ _ H O). destruct (rel6 _ _ _ _ _ _ _ _ _ H O) as (_ & _ & _ & _ & T & _). destruct (in_force e o) eqn:F.
    + rewrite T. reflexivity.
    + destruct (res_name _ _ _ _ _ _ _ _ _ Hd H O F) as [Q1 Q2]. cbn [place_ty]. rewrite <- Q1. destruct (isstatn o); [rewrite (Q2 eq_refl); reflexivity|rewrite T; reflexivity].
  - destruct (rel6 _ _ _ _ _ _ _ _ _ H O) as (_ & _ & _ & T & _). cbn [place_ty]. rewrite T. reflexivity.
  - rewrite <- (IH O). reflexivity. Qed.
Lemma ptk_rel : forall m K vis cnt D e e' s pl, Nat.divide 1000 m -> G m K vis cnt D e e' s -> okpl m D pl -> ptk e pl = ptk e' (busep vis pl).
Proof. intros. unfold ptk. f_equal. eapply ety_rel; eauto. Qed.

(* ---------- declarations ---------- *)
(** [d] records what the identifier [y] meant *)
Definition records (bel:list dent) (f:view) (y:nat) (d:dent) : Prop :=
  dn d = y /\ f y = mkV (smem y (names bel)) (dsv d) (dso d) (dtv d) (dto d) (dts d).
Lemma popv_snoc : forall lv d bel f y a, ~ In y (names lv) -> records bel f y d -> forall z, popv (lv ++ [d]) bel (upd f y a) z = popv lv bel f z.
Proof. intros lv d bel f y a N [Ed Ev] z. unfold popv.
  assert (Q : find (fun d0 => Nat.eqb (dn d0) z) (lv ++ [d]) = match find (fun d0 => Nat.eqb (dn d0) z) lv with Some d0 => Some d0 | None => if Nat.eqb (dn d) z then Some d else None end).
  { clear. induction lv as [|x r IH]; [reflexivity|]. cbn [app find]. destruct (Nat.eqb (dn x) z); [reflexivity|exact IH]. }
  rewrite Q. destruct (find _ lv) eqn:F; [reflexivity|]. rewrite Ed. unfold upd. destruct (Nat.eqb y z) eqn:R; [|reflexivity].
  apply Nat.eqb_eq in R. subst z. symmetry. exact Ev. Qed.
Lemma names_app : forall a b, names (a ++ b) = names a ++ names b. Proof. intros. apply map_app. Qed.
Lemma nodup_snoc : forall (l:list nat) x, NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros l x A B. apply nodup_app; [exact A|constructor; [intros []|constructor]|]. intros y Hy [->|[]]. contradiction. Qed.
Lemma in_snoc : forall (l:list nat) x y, In y (l ++ [x]) <-> In y l \/ y = x.
Proof. intros. rewrite in_app_iff. cbn. intuition congruence. Qed.
(** the number of a new binding is that of no name in force *)
Lemma fresh_bnum : forall m vis cnt D f f' s v y, Nat.divide 1000 m -> Base m vis cnt D f f' s -> v < m -> legit m y -> y <> v -> buse vis y <> bnum m v (cnt_of cnt v).
Proof. intros m vis cnt D f f' s v y Hd B Hv Ly Ne. unfold buse. destruct (aget vis y) as [b|] eqn:E.
  - destruct (b_alloc _ _ _ _ _ _ _ B y b E) as (u & k & Hu & -> & Hk). intro Q. destruct (bnum_inj _ _ _ _ _ Hu Hv Q) as [-> ->]. lia.
  - intro Q. destruct Ly as [Ly|Sy].
    + unfold bnum in Q. assert (Z : cnt_of cnt v = 0) by nia. rewrite Z, Nat.mul_0_r, Nat.add_0_r in Q.
      unfold bslot in Q. destruct (isstatn v); [lia|congruence].
    + rewrite Q, (bnum_nonstat m v _ Hd) in Sy. discriminate. Qed.
Lemma inv_decl : forall m l r vis cnt D f f' s v d d' a, Nat.divide 1000 m -> Inv m (l :: r) vis cnt D f f' s ->
  v < m -> ~ In v (names (l_d l)) -> ~ In v D ->
  records (below r) f v d -> records (below' r) f' (bnum m v (cnt_of cnt v)) d' ->
  vi a = true -> (forall o, vo a = Some o -> has s o) ->
  Inv m (mkL (l_vis0 l) (l_cnt0 l) (l_D0 l) (l_d l ++ [d]) (l_d' l ++ [d']) :: r)
    (aput vis v (bnum m v (cnt_of cnt v))) (aput cnt v (S (cnt_of cnt v))) D (upd f v a) (upd f' (bnum m v (cnt_of cnt v)) a) s.
Proof. intros m l r vis cnt D f f' s v d d' a Hd [B [Lv R]] Hv Nl Nv Rd Rd' Ai Ao.
  set (b := bnum m v (cnt_of cnt v)) in *.
  assert (Lv0 : legit m v) by (left; exact Hv).
  assert (Fr : forall y, legit m y -> y <> v -> buse vis y <> b) by (intros y Ly Ne; exact (fresh_bnum _ _ _ _ _ _ _ v y Hd B Hv Ly Ne)).
  assert (NM : forall y, buse (aput vis v b) y = if Nat.eqb v y then b else buse vis y).
  { intro y. unfold buse. rewrite aget_aput. destruct (Nat.eqb v y); reflexivity. }
  assert (Nb : ~ In b (names (l_d' l))).
  { intro F. destruct (v_from _ _ _ _ _ Lv _ F) as (y & Iy & Ny & Ey). apply (Fr y); [left; apply (v_dom _ _ _ _ _ Lv y Iy)|intros ->; contradiction|exact Ey]. }
  pose proof B as B0. destruct B as [A Bi C E F Cp]. split.
  - constructor.
    + intros y Ly Ny. rewrite NM. unfold upd. destruct (Nat.eqb v y) eqn:Q; [rewrite Nat.eqb_refl; reflexivity|]. apply Nat.eqb_neq in Q.
      assert (Z : Nat.eqb b (buse vis y) = false) by (apply Nat.eqb_neq; intro W; exact (Fr y Ly (not_eq_sym Q) (eq_sym W))). rewrite Z. apply A; assumption.
    + intros y z Ly Lz Ny Nz. rewrite !NM. destruct (Nat.eqb v y) eqn:Q, (Nat.eqb v z) eqn:Q'; intro W.
      * apply Nat.eqb_eq in Q, Q'. congruence.
      * apply Nat.eqb_neq in Q'. exfalso. exact (Fr z Lz (not_eq_sym Q') (eq_sym W)).
      * apply Nat.eqb_neq in Q. exfalso. exact (Fr y Ly (not_eq_sym Q) W).
      * apply Bi; assumption.
    + intros y c V. rewrite aget_aput in V. destruct (Nat.eqb v y).
      * injection V as <-. exists v, (cnt_of cnt v). rewrite cnt_of_aput, Nat.eqb_refl. repeat split; auto.
      * exact (alloc_mono _ _ _ _ (aput_mono cnt v) (C y c V)).
    + intros y c V S N. unfold upd. rewrite aget_aput in V. destruct (Nat.eqb v y); [left; exact Ai|]. eapply E; eauto.
    + intros y o. unfold upd. destruct (Nat.eqb v y); [apply Ao|apply F].
    + exact (proj2 (aput_mono cnt v) Cp).
  - split.
    + constructor; cbn [l_d l_d' l_vis0 l_D0]; rewrite ?names_app; cbn [names map]; rewrite ?(proj1 Rd), ?(proj1 Rd').
      * apply nodup_snoc; [exact (v_nd _ _ _ _ _ Lv)|exact Nl].
      * apply nodup_snoc; [exact (v_nd' _ _ _ _ _ Lv)|exact Nb].
      * intros y Hy. apply in_snoc in Hy as [Hy| ->]; [exact (v_dom _ _ _ _ _ Lv y Hy)|]. split; [exact Hv|]. intro W. apply Nv. exact (v_D0 _ _ _ _ _ Lv v W).
      * intros y Hy. rewrite in_snoc in Hy. rewrite aget_aput. destruct (Nat.eqb v y) eqn:Q; [apply Nat.eqb_eq in Q; exfalso; apply Hy; right; congruence|].
        apply (v_vis _ _ _ _ _ Lv). tauto.
      * exact (v_D0 _ _ _ _ _ Lv).
      * intros y Hy. destruct (v_D _ _ _ _ _ Lv y Hy); [left; assumption|right; apply in_snoc; left; assumption].
      * intros y Hy Ny. rewrite NM, aget_aput. destruct (Nat.eqb v y) eqn:Q.
        { split; [apply in_snoc; right; reflexivity|discriminate]. }
        apply in_snoc in Hy as [Hy| ->]; [|rewrite Nat.eqb_refl in Q; discriminate].
        destruct (v_to _ _ _ _ _ Lv y Hy Ny) as [A1 A2]. split; [apply in_snoc; left; exact A1|exact A2].
      * intros c Hc. apply in_snoc in Hc as [Hc| ->].
        { destruct (v_from _ _ _ _ _ Lv c Hc) as (y & Iy & Ny & Ey). exists y. split; [apply in_snoc; left; exact Iy|]. split; [exact Ny|].
          rewrite NM. destruct (Nat.eqb v y) eqn:Q; [apply Nat.eqb_eq in Q; subst; contradiction|exact Ey]. }
        exists v. split; [apply in_snoc; right; reflexivity|]. split; [exact Nv|]. rewrite NM, Nat.eqb_refl. reflexivity.
      * intros y Hy HD. unfold upd. destruct (Nat.eqb v y) eqn:Q; [apply Nat.eqb_eq in Q; subst; contradiction|].
        apply in_snoc in Hy as [Hy| ->]; [exact (v_dead _ _ _ _ _ Lv y Hy HD)|rewrite Nat.eqb_refl in Q; discriminate].
    + cbn [l_d l_d' l_vis0 l_cnt0 l_D0]. eapply inv_ext; [| |apply keepo_refl|exact R]; intro z; symmetry; apply popv_snoc; assumption. Qed.

(* ---------- leaving a scope ---------- *)
Definition killst (s:st) (o:nat) : st := snd (kill o s).
Definition deadobj (ob:obj) : obj := mkObj false (cells ob) (mngc ob) (named ob) (sby ob).
Lemma killst_eq : forall s o, killst s o = match alook (objt s) o with
  | Some ob => {| clk := clk s; objt := aset (objt s) o (deadobj ob); nid := nid s; gid := gid s; litid := litid s; leases := leases s; nl := nl s;
                  uses := uses s; writes := writes s; dang := dang s; prem := prem s; ch := ch s; nm := nm s; dangx := dangx s; otys := otys s |}
  | None => s end.
Proof. intros. unfold killst, kill, modobj, deadobj. destruct (alook (objt s) o); reflexivity. Qed.
Lemma aset_comm : forall (A:Type) (l:list (nat*A)) i j x y, i <> j -> alook l i <> None -> alook l j <> None -> aset (aset l i x) j y = aset (aset l j y) i x.
Proof. induction l as [|[a z] r IH]; intros i j x y N Hi Hj; [exfalso; apply Hi; reflexivity|]. cbn [alook] in Hi, Hj. cbn [aset].
  destruct (Nat.eqb a i) eqn:E, (Nat.eqb a j) eqn:F; cbn [aset]; rewrite ?E, ?F.
  - apply Nat.eqb_eq in E, F. congruence.
  - reflexivity.
  - reflexivity.
  - f_equal. apply IH; assumption. Qed.
Lemma aset_aset : forall (A:Type) (l:list (nat*A)) i x y, aset (aset l i x) i y = aset l i y.
Proof. induction l as [|[a z] r IH]; intros i x y; cbn [aset].
  - rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb a i) eqn:E; cbn [aset]; rewrite E; [reflexivity|]. f_equal. apply IH. Qed.
Lemma killst_comm : forall s a b, killst (killst s a) b = killst (killst s b) a.
Proof. intros s a b. destruct (Nat.eq_dec a b) as [->|N]; [reflexivity|]. rewrite (killst_eq s a), (killst_eq s b).
  destruct (alook (objt s) a) as [oa|] eqn:Ea, (alook (objt s) b) as [ob|] eqn:Eb; rewrite !killst_eq; cbn [objt clk nid gid litid leases nl uses writes dang prem ch nm dangx];
    rewrite ?alook_aset, ?Ea, ?Eb.
  - assert (Q1 : Nat.eqb a b = false) by (apply Nat.eqb_neq; exact N). assert (Q2 : Nat.eqb b a = false) by (apply Nat.eqb_neq; congruence).
    rewrite Q1, Q2. f_equal. apply aset_comm; congruence.
  - destruct (Nat.eqb a b) eqn:Q; [apply Nat.eqb_eq in Q; contradiction|reflexivity].
  - destruct (Nat.eqb b a) eqn:Q; [apply Nat.eqb_eq in Q; congruence|reflexivity].
  - reflexivity. Qed.
Lemma killst_idem : forall s a, killst (killst s a) a = killst s a.
Proof. intros s a. rewrite (killst_eq s a). destruct (alook (objt s) a) as [oa|] eqn:E; rewrite killst_eq; cbn [objt clk nid gid litid leases nl uses writes dang prem ch nm dangx].
  - rewrite alook_aset, Nat.eqb_refl, aset_aset. reflexivity.
  - rewrite E. reflexivity. Qed.
Definition kills (l:list nat) (s:st) : st := fold_left killst l s.
Lemma kills_killst : forall l s a, kills l (killst s a) = killst (kills l s) a.
Proof. induction l as [|b r IH]; intros s a; [reflexivity|]. unfold kills in *. cbn [fold_left]. rewrite killst_comm. apply IH. Qed.
Lemma kills_absorb : forall l s a, In a l -> kills l (killst s a) = kills l s.
Proof. induction l as [|b r IH]; intros s a H; [destruct H|]. unfold kills in *. cbn [fold_left]. destruct H as [->|H].
  - rewrite killst_idem. reflexivity.
  - rewrite killst_comm. apply IH. exact H. Qed.
Lemma kills_incl : forall l l' s, incl l' l -> kills l (kills l' s) = kills l s.
Proof. intros l l'. induction l' as [|a r IH]; intros s H; [reflexivity|]. change (kills (a::r) s) with (kills r (killst s a)).
  rewrite IH by (intros x Hx; apply H; right; exact Hx). apply kills_absorb. apply H. left. reflexivity. Qed.
Lemma kills_comm : forall l l' s, kills l (kills l' s) = kills l' (kills l s).
Proof. intros l l'. revert l. induction l' as [|a r IH]; intros l s; [reflexivity|]. change (kills (a::r) s) with (kills r (killst s a)).
  change (kills (a::r) (kills l s)) with (kills r (killst (kills l s) a)). rewrite IH, kills_killst. reflexivity. Qed.
Lemma kills_set : forall a b s, (forall o, In o a <-> In o b) -> kills a s = kills b s.
Proof. intros a b s H. rewrite <- (kills_incl a b s) by (intros x Hx; apply H; exact Hx). rewrite kills_comm. apply kills_incl. intros x Hx. apply H. exact Hx. Qed.
Lemma kills_keepo : forall l s, keepo s (kills l s).
Proof. induction l as [|a r IH]; intros s; [apply keepo_refl|]. change (kills (a::r) s) with (kills r (killst s a)).
  eapply keepo_trans; [apply mon_kill|apply IH]. Qed.
Lemma kill_has : forall o s, has s o -> kill o s = (Some tt, killst s o).
Proof. intros o s H. unfold killst, kill, modobj, has in *. destruct (alook (objt s) o); [reflexivity|contradiction]. Qed.

Definition oids (e:env) (l:list dent) : list nat := flat_map (fun d => match alook (eo e) (dn d) with Some o => [o] | None => [] end) l.
Definition unbinds (l:list dent) (e:env) : env := fold_left unbind l e.
Lemma oids_ext : forall e e2 l, (forall d, In d l -> alook (eo e2) (dn d) = alook (eo e) (dn d)) -> oids e2 l = oids e l.
Proof. intros e e2 l. induction l as [|d r IH]; intro H; [reflexivity|]. unfold oids in *. cbn [flat_map]. rewrite (H d (or_introl eq_refl)), IH; [reflexivity|].
  intros x Hx. apply H. right. exact Hx. Qed.
Lemma unbind_nd : forall e d, nd e -> nd (unbind e d).
Proof. intros e d [A B]. split; cbn [unbind ev eo]; apply restore_nd; assumption. Qed.
Lemma kill_fold : forall l e s, NoDup (names l) -> nd e -> (forall o, In o (oids e l) -> has s o) ->
  mfold (fun d e => match alook (eo e) (dn d) with Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) l e s
  = (Some (unbinds l e), kills (oids e l) s).
Proof. induction l as [|d r IH]; intros e s N Nd H; [reflexivity|]. cbn [names map] in N. inversion N; subst.
  assert (Q : oids (unbind e d) r = oids e r).
  { apply oids_ext. intros x Hx. cbn [unbind eo]. rewrite alook_restore by exact (proj2 Nd). destruct (Nat.eqb (dn d) (dn x)) eqn:E; [|reflexivity].
    apply Nat.eqb_eq in E. exfalso. apply H2. rewrite E. apply in_map. exact Hx. }
  change (unbinds (d::r) e) with (unbinds r (unbind e d)).
  change (oids e (d::r)) with ((match alook (eo e) (dn d) with Some o => [o] | None => [] end) ++ oids e r). cbn [mfold]. unfold mbind at 1.
  destruct (alook (eo e) (dn d)) as [o|] eqn:E.
  - unfold mbind. rewrite kill_has by (apply H; unfold oids; cbn [flat_map]; rewrite E; left; reflexivity). unfold mret at 1.
    rewrite IH; [rewrite Q; reflexivity|exact H3|apply unbind_nd; exact Nd|]. rewrite Q. intros x Hx. apply (mon_kill o s). apply H.
    unfold oids. cbn [flat_map]. rewrite E. right. exact Hx.
  - unfold mret at 1. rewrite IH; [rewrite Q; reflexivity|exact H3|apply unbind_nd; exact Nd|]. rewrite Q. intros x Hx. apply H. unfold oids. cbn [flat_map]. rewrite E. exact Hx. Qed.
Lemma unbinds_spec : forall l e, NoDup (names l) -> nd e ->
  nd (unbinds l e) /\ decl (unbinds l e) = decl e /\ ewhy (unbinds l e) = ewhy e /\ ert (unbinds l e) = ert e /\
  forall y, alook (ev (unbinds l e)) y = (match find (fun d => Nat.eqb (dn d) y) l with Some d => dsv d | None => alook (ev e) y end)
    /\ alook (eo (unbinds l e)) y = (match find (fun d => Nat.eqb (dn d) y) l with Some d => dso d | None => alook (eo e) y end)
    /\ tlookup (vars (eti (unbinds l e))) y = (match find (fun d => Nat.eqb (dn d) y) l with Some d => dtv d | None => tlookup (vars (eti e)) y end)
    /\ tlookup (objs (eti (unbinds l e))) y = (match find (fun d => Nat.eqb (dn d) y) l with Some d => dto d | None => tlookup (objs (eti e)) y end)
    /\ tlookup (sres (eti (unbinds l e))) y = (match find (fun d => Nat.eqb (dn d) y) l with Some d => dts d | None => tlookup (sres (eti e)) y end).
Proof. induction l as [|d r IH]; intros e N Nd; [repeat split; apply Nd|]. cbn [names map] in N. inversion N; subst.
  destruct (IH (unbind e d) H2 (unbind_nd _ _ Nd)) as (A & B & C & E & K).
  change (unbinds (d::r) e) with (unbinds r (unbind e d)). split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact E|].
  intro y. destruct (K y) as (K1 & K2 & K3 & K4 & K5). cbn [find]. rewrite K1, K2, K3, K4, K5. cbn [unbind ev eo eti ti_put vars objs sres].
  rewrite !tlookup_tput, !alook_restore by apply Nd. destruct (Nat.eqb (dn d) y) eqn:Q; [|repeat split; reflexivity].
  apply Nat.eqb_eq in Q. assert (Z : find (fun d0 => Nat.eqb (dn d0) y) r = None) by (apply find_none_iff; rewrite <- Q; exact H1). rewrite Z. repeat split; reflexivity. Qed.
Lemma find_rev : forall l y, NoDup (names l) -> find (fun d => Nat.eqb (dn d) y) (rev l) = find (fun d => Nat.eqb (dn d) y) l.
Proof. intros l y N. assert (Nr : NoDup (names (rev l))) by (unfold names; rewrite map_rev; apply NoDup_rev; exact N).
  assert (U : forall l0, NoDup (names l0) -> forall d, In d l0 -> dn d = y -> find (fun d => Nat.eqb (dn d) y) l0 = Some d).
  { induction l0 as [|x r IH]; intros N0 d Hd E; [destruct Hd|]. cbn [names map] in N0. inversion N0; subst. cbn [find]. destruct Hd as [->|Hd].
    - rewrite Nat.eqb_refl. reflexivity.
    - destruct (Nat.eqb (dn x) (dn d)) eqn:Q; [apply Nat.eqb_eq in Q; exfalso; apply H1; rewrite Q; apply in_map; exact Hd|]. apply IH; auto. }
  destruct (find (fun d => Nat.eqb (dn d) y) l) as [d|] eqn:F.
  - destruct (find_some_in _ _ _ F) as [I E]. apply U; [exact Nr|apply in_rev; rewrite rev_involutive; exact I|exact E].
  - apply find_none_iff. apply find_none_iff in F. intro G0. apply F. unfold names in *. rewrite map_rev in G0. apply in_rev in G0. exact G0. Qed.
Lemma kill_decl_eq : forall e bel lv s, decl e = bel ++ lv -> NoDup (names lv) -> nd e -> (forall o, In o (oids e (rev lv)) -> has s o) ->
  exists e2, kill_decl e (length bel) s = (Some e2, kills (oids e (rev lv)) s) /\ decl e2 = bel /\ nd e2 /\ ewhy e2 = ewhy e /\ ert e2 = ert e 
    /\ forall y, view_of e2 y = popv lv bel (view_of e) y.
Proof. intros e bel lv s Hd N Nd H.
  assert (Nr : NoDup (names (rev lv))) by (unfold names; rewrite map_rev; apply NoDup_rev; exact N).
  destruct (unbinds_spec (rev lv) e Nr Nd) as (A & B & C & E & K).
  set (e' := unbinds (rev lv) e) in *.
  exists (mkEnv7 (ev e') (eo e') (firstn (length bel) (decl e')) (ewhy e') (eti e') (ert e')).
  assert (Sk : skipn (length bel) (decl e) = lv) by (rewrite Hd, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  assert (Fi : firstn (length bel) (decl e') = bel) by (rewrite B, Hd, firstn_app, firstn_all, Nat.sub_diag; cbn [firstn]; apply app_nil_r).
  split; [|cbn [decl nd eret ewhy ert ev eo]; rewrite Fi; split; [reflexivity|split; [exact A|split; [exact C|split; [exact E|]]]]].
  - unfold kill_decl. rewrite Sk. unfold mbind at 1. rewrite (kill_fold (rev lv) e s Nr Nd H). reflexivity.
  - intro y. unfold view_of, popv. cbn [decl ev eo eti]. destruct (K y) as (K1 & K2 & K3 & K4 & K5). rewrite K1, K2, K3, K4, K5, (find_rev lv y N).
    destruct (find (fun d => Nat.eqb (dn d) y) lv) eqn:Q; [reflexivity|]. apply find_none_iff in Q.
    f_equal. rewrite Hd, names_app, smem_app. assert (Z : smem y (names lv) = false) by (apply smem_nin; exact Q). rewrite Z, orb_false_r. reflexivity. Qed.
Lemma in_oids : forall e l o, In o (oids e l) <-> exists y, In y (names l) /\ alook (eo e) y = Some o.
Proof. intros e l o. unfold oids, names. rewrite in_flat_map. split.
  - intros (d & Hd & H). destruct (alook (eo e) (dn d)) eqn:E; [|destruct H]. destruct H as [->|[]]. exists (dn d). split; [apply in_map; exact Hd|exact E].
  - intros (y & Hy & H). apply in_map_iff in Hy as (d & <- & Hd). exists d. split; [exact Hd|]. rewrite H. left. reflexivity. Qed.
(** the two runs end the same objects *)
Lemma level_objs : forall m l r vis cnt D e e' s, Inv m (l :: r) vis cnt D (view_of e) (view_of e') s ->
  forall o, (exists y, In y (names (l_d l)) /\ alook (eo e) y = Some o) <-> (exists b, In b (names (l_d' l)) /\ alook (eo e') b = Some o).
Proof. intros m l r vis cnt D e e' s [B [Lv R]] o.
  assert (Q : forall y, In y (names (l_d l)) -> ~ In y D -> alook (eo e) y = alook (eo e') (buse vis y)).
  { intros y Iy Ny. assert (L : legit m y) by (left; apply (v_dom _ _ _ _ _ Lv y Iy)). pose proof (b_rel _ _ _ _ _ _ _ B y L Ny) as E. exact (f_equal vo E). }
  split.
  - intros (y & Iy & E). assert (Ny : ~ In y D).
    { intro W. pose proof (v_dead _ _ _ _ _ Lv y Iy W) as Z. unfold view_of in Z. cbn [vo] in Z. congruence. }
    exists (buse vis y). split; [exact (proj1 (v_to _ _ _ _ _ Lv y Iy Ny))|]. rewrite <- Q; assumption.
  - intros (b & Ib & E). destruct (v_from _ _ _ _ _ Lv b Ib) as (y & Iy & Ny & <-). exists y. split; [exact Iy|]. rewrite Q; assumption. Qed.
Lemma r2_kill_decl : forall m l r vis cnt D e e' s, G m (l :: r) vis cnt D e e' s ->
  R2 (kill_decl e (length (below r))) (kill_decl e' (length (below' r)))
     (fun a a' s1 => G m r (l_vis0 l) (l_cnt0 l) (l_D0 l) a a' s1) s.
Proof. intros m l r vis cnt D e e' s [En I]. pose proof I as I0. destruct I0 as [B [Lv R]].
  assert (Hd : decl e = below r ++ l_d l) by exact (n_decl _ _ _ En). assert (Hd' : decl e' = below' r ++ l_d' l) by exact (n_decl' _ _ _ En).
  assert (Same : forall o, In o (oids e (rev (l_d l))) <-> In o (oids e' (rev (l_d' l)))).
  { intro o. rewrite !in_oids. unfold names. rewrite !map_rev. setoid_rewrite <- in_rev. apply (level_objs _ _ _ _ _ _ _ _ _ I). }
  assert (Has : forall o, In o (oids e (rev (l_d l))) -> has s o).
  { intros o Ho. apply in_oids in Ho as (y & _ & E). exact (b_obj _ _ _ _ _ _ _ B y o E). }
  destruct (kill_decl_eq e _ _ s Hd (v_nd _ _ _ _ _ Lv) (n_nd _ _ _ En) Has) as (e2 & K & A1 & A2 & A3 & A4 & A6).
  destruct (kill_decl_eq e' _ _ s Hd' (v_nd' _ _ _ _ _ Lv) (n_nd' _ _ _ En)) as (e2' & K' & B1 & B2 & B3 & B4 & B6).
  { intros o Ho. apply Has. apply Same. exact Ho. }
  unfold R2. rewrite K, K'. cbn [fst snd]. split; [apply kills_set; exact Same|]. split; [apply kills_keepo|]. split.
  - constructor; [exact A1|exact B1|exact A2|exact B2|rewrite A3, B3; exact (n_eret _ _ _ En)|rewrite A4, B4; exact (n_ert _ _ _ En)].
  - eapply inv_ext; [| |apply kills_keepo|exact R]; intro y; symmetry; [apply A6|apply B6]. Qed.
(** the end of an invoked frame ends the objects of its bindings *)
Lemma exit_fold : forall (l:list (nat*nat)) s, (forall po, In po l -> has s (snd po)) ->
  mfold (fun po (_:unit) => kill (snd po)) l tt s = (Some tt, kills (map snd l) s).
Proof. induction l as [|p r IH]; intros s H; [reflexivity|]. cbn [mfold]. unfold mbind. rewrite kill_has by (apply H; left; reflexivity).
  rewrite IH; [reflexivity|]. intros po Hp. apply (mon_kill (snd p) s). apply H. right. exact Hp. Qed.
Lemma r2_exit : forall m l vis cnt D e e' s, G m [l] vis cnt D e e' s ->
  R2 (mfold (fun po (_:unit) => kill (snd po)) (eo e) tt) (mfold (fun po (_:unit) => kill (snd po)) (eo e') tt) (fun _ _ _ => True) s.
Proof. intros m l vis cnt D e e' s [En I]. pose proof I as I0. destruct I0 as [B [Lv [B0 [Z Z']]]].
  assert (All : forall (x:env) lv (bel:list dent), nd x -> (forall y, vo (popv lv bel (view_of x) y) = None) ->
      forall o, In o (map snd (eo x)) <-> exists y, In y (names lv) /\ alook (eo x) y = Some o).
  { intros x lv bel Nd Zx o. split.
    - intro H. apply in_map_iff in H as ([y o'] & E & H). cbn in E. subst o'. apply (in_alook _ _ _ _ (proj2 Nd)) in H. exists y. split; [|exact H].
      destruct (in_dec Nat.eq_dec y (names lv)) as [Iy|Ny]; [exact Iy|]. pose proof (Zx y) as Q. rewrite popv_out in Q by exact Ny. unfold view_of in Q. cbn [vo] in Q. congruence.
    - intros (y & _ & H). apply alook_in in H. change o with (snd (y,o)). apply in_map. exact H. }
  assert (Same : forall o, In o (map snd (eo e)) <-> In o (map snd (eo e'))).
  { intro o. rewrite (All e _ _ (n_nd _ _ _ En) Z), (All e' _ _ (n_nd' _ _ _ En) Z'). apply (level_objs _ _ _ _ _ _ _ _ _ I). }
  assert (Has : forall o, In o (map snd (eo e)) -> has s o).
  { intros o Ho. apply (All e _ _ (n_nd _ _ _ En) Z) in Ho as (y & _ & E). exact (b_obj _ _ _ _ _ _ _ B y o E). }
  unfold R2. rewrite (exit_fold (eo e) s), (exit_fold (eo e') s).
  - cbn [fst snd]. split; [apply kills_set; exact Same|]. split; [apply kills_keepo|exact Logic.I].
  - intros po Hp. apply Has. apply Same. apply in_map. exact Hp.
  - intros po Hp. apply Has. apply in_map. exact Hp. Qed.

(* ---------- declaring, on environments ---------- *)
Lemma records_hidden : forall e bel lv v, decl e = bel ++ lv -> ~ In v (names lv) -> records bel (view_of e) v (hidden_of e v).
Proof. intros e bel lv v Hd N. split; [reflexivity|]. unfold view_of, hidden_of. cbn [dsv dso dtv dto dts]. f_equal.
  rewrite Hd, names_app, smem_app. assert (Z : smem v (names lv) = false) by (apply smem_nin; exact N). rewrite Z, orb_false_r. reflexivity. Qed.
Lemma smem_snoc : forall z l v, smem z (l ++ [v]) = smem z l || Nat.eqb v z.
Proof. intros. rewrite smem_app. unfold smem at 2. cbn [existsb]. rewrite orb_false_r, Nat.eqb_sym. reflexivity. Qed.
Lemma view_decl_obj : forall e v i t z, nd e -> view_of (decl_obj e v i t) z = upd (view_of e) v (mkV true None (Some i) None (Some t) None) z.
Proof. intros e v i t z [A B]. unfold view_of, decl_obj, upd, ti_put. cbn [decl ev eo eti vars objs sres].
  rewrite names_app, (alook_adel _ _ _ _ A), alook_aset, !tlookup_tput. cbn [names map hidden_of dn]. rewrite smem_snoc.
  destruct (Nat.eqb v z); [rewrite orb_true_r; reflexivity|rewrite orb_false_r; reflexivity]. Qed.
Lemma view_decl_var : forall e v t z, nd e -> view_of (decl_var e v t) z = upd (view_of e) v (mkV true None None (Some (res_ty t)) None (match t with TSt _ => Some t | _ => None end)) z.
Proof. intros e v t z [A B]. unfold view_of, decl_var, upd, ti_put. cbn [decl ev eo eti vars objs sres].
  rewrite names_app, (alook_adel _ _ _ _ A), (alook_adel _ _ _ _ B), !tlookup_tput. cbn [names map hidden_of dn]. rewrite smem_snoc.
  destruct (Nat.eqb v z); [rewrite orb_true_r; reflexivity|rewrite orb_false_r; reflexivity]. Qed.

(* ---------- what the text of a lowered function gives, statement by statement ---------- *)
Definition okcd := (list nat * list nat)%type.    (* (declared in the current scope, names that no statement may mention) *)
Fixpoint okst (P:prog) (st:stmt) (cd:okcd) {struct st} : option okcd :=
  let go := fix go (l:list stmt) (cd:okcd) {struct l} : option okcd :=
      match l with [] => Some cd | x :: r => match okst P x cd with Some cd' => go r cd' | None => None end end in
  if existsb (fun v => smem v (snd cd)) (st_names st) then None else
  match st with
  | SObj v _ | SDecl v _ => if smem v (fst cd) then None else Some (v :: fst cd, snd cd)
  | SIf a b => match go a ([], snd cd) with
               | Some (_, d1) => match go b ([], d1) with Some (_, d2) => Some (fst cd, d2) | None => None end
               | None => None end
  | SLoop b | SBlk b | SLab _ b => match go b ([], snd cd) with Some (_, d1) => Some (fst cd, d1) | None => None end
  | SCall _ f args => match find_fn P f with Some h => if Nat.eqb (length args) (length (params h)) then Some cd else None | None => Some cd end
  | _ => Some cd end.
Definition okl (P:prog) := fix go (l:list stmt) (cd:okcd) {struct l} : option okcd :=
  match l with [] => Some cd | x :: r => match okst P x cd with Some cd' => go r cd' | None => None end end.
Definition arity_st (P:prog) (st:stmt) : bool :=
  match st with SCall _ f args => match find_fn P f with Some h => Nat.eqb (length args) (length (params h)) | None => true end | _ => true end.
Definition okgood (P:prog) (st:stmt) : Prop := forall s, sc_ok (sc_stmt st s) = true -> forallb (arity_st P) (st_all st) = true ->
  okst P st (sc_cur s, []) = Some (sc_cur (sc_stmt st s), []).
Lemma st_all_blk : forall b, st_all (SBlk b) = SBlk b :: body_all b. Proof. reflexivity. Qed.
Lemma st_all_loop : forall b, st_all (SLoop b) = SLoop b :: body_all b. Proof. reflexivity. Qed.
Lemma st_all_if : forall a b, st_all (SIf a b) = SIf a b :: body_all a ++ body_all b. Proof. reflexivity. Qed.
Lemma okl_good : forall P l, Forall (okgood P) l -> forall s, sc_ok (sc_list l s) = true -> forallb (arity_st P) (body_all l) = true ->
  okl P l (sc_cur s, []) = Some (sc_cur (sc_list l s), []).
Proof. intros P l F. induction F as [|x r Hx Hr IH]; intros s O A; [reflexivity|]. cbn [body_all flat_map] in A. fold (body_all r) in *.
  rewrite forallb_app in A. apply andb_true_iff in A as [A1 A2].
  change (sc_list (x::r) s) with (sc_list r (sc_stmt x s)) in *.
  cbn [okl]. rewrite (Hx s (sc_list_ok _ _ O) A1). fold (okl P). exact (IH _ O A2). Qed.
Lemma okst_good : forall P x, okgood P x.
Proof. intro P. refine (stmt_ind2 (okgood P) _ _ _ _ _).
  - intros a b Ha Hb s O A. rewrite st_all_if in A. cbn [forallb arity_st andb] in A.
    rewrite forallb_app in A. apply andb_true_iff in A as [A1 A2].
    rewrite sc_if in O |- *.
    assert (O1 : sc_ok (sc_scope a s) = true). { rewrite <- sc_blk. apply (sc_ok_back (SBlk b)). rewrite sc_blk. exact O. }
    pose proof (okl_good P a Ha (mkSC [] (sc_inf s) (sc_used s) (sc_fresh s) (sc_ok s)) O1 A1) as E1. cbn [sc_cur] in E1.
    pose proof (okl_good P b Hb (mkSC [] (sc_inf (sc_scope a s)) (sc_used (sc_scope a s)) (sc_fresh (sc_scope a s)) (sc_ok (sc_scope a s))) O A2) as E2. cbn [sc_cur] in E2.
    cbn [okst st_names existsb fst snd]. fold (okl P). rewrite E1, E2. reflexivity.
  - intros b Hb s O A. rewrite st_all_loop in A. cbn [forallb arity_st andb] in A. rewrite sc_loop in O |- *.
    pose proof (okl_good P b Hb (mkSC [] (sc_inf s) (sc_used s) (sc_fresh s) (sc_ok s)) O A) as E1. cbn [sc_cur] in E1.
    cbn [okst st_names existsb fst snd]. fold (okl P). rewrite E1. reflexivity.
  - intros b Hb s O A. rewrite st_all_blk in A. cbn [forallb arity_st andb] in A. rewrite sc_blk in O |- *.
    pose proof (okl_good P b Hb (mkSC [] (sc_inf s) (sc_used s) (sc_fresh s) (sc_ok s)) O A) as E1. cbn [sc_cur] in E1.
    cbn [okst st_names existsb fst snd]. fold (okl P). rewrite E1. reflexivity.
  - intros x Hx s O A.
    assert (Al : st_all x = [x]) by (destruct x; try contradiction; reflexivity). rewrite Al in A.
    cbn [forallb] in A. apply andb_true_iff in A as [A _].
    assert (E : existsb (fun v => smem v []) (st_names x) = false) by (induction (st_names x) as [|v n IH]; [reflexivity|exact IH]).
    destruct x; try contradiction; cbn [okst snd fst]; rewrite E; cbn [sc_stmt] in O |- *; try reflexivity.
    all: try (unfold sdef; cbn [sc_cur]; reflexivity).
    + unfold sdecl_new in O |- *. cbn [sc_ok sc_cur] in O |- *. apply andb_true_iff in O as [_ O]. apply negb_true_iff in O. rewrite O. reflexivity.
    + cbn [arity_st] in A.
      assert (C : forall l s0, sc_cur (fold_left (fun s v => sdef v s) l s0) = sc_cur s0) by (induction l as [|z l IH]; intro s0; [reflexivity|]; cbn [fold_left]; rewrite IH; reflexivity).
      rewrite ?C. destruct (find_fn P f); [rewrite A|]; reflexivity.
    + unfold sdecl_new in O |- *. cbn [sc_ok sc_cur] in O |- *. apply andb_true_iff in O as [_ O]. apply negb_true_iff in O. rewrite O. reflexivity.
  - intros l b Hb s O A. exact (Hb s O A).
Qed.
Lemma lowered_fn : forall P g, lowered P = true -> In g P -> NoDup (map fst (params g)) /\ exists cur dt, okl P (body g) ([], []) = Some (cur, dt).
Proof. intros P g H I. unfold lowered in H. apply andb_true_iff in H as [Hs Hl]. rewrite forallb_forall in Hs, Hl. specialize (Hs g I). specialize (Hl g I).
  unfold scope_fn in Hs. apply andb_true_iff in Hs as [N O]. apply nodupb_iff in N. split; [exact N|].
  unfold lower_fn in Hl. apply andb_true_iff in Hl as [_ Ar].
  pose proof (okl_good P (body g) (proj2 (Forall_forall _ _) (fun x _ => okst_good P x)) (mkSC [] (map fst (params g)) (map fst (params g)) [] true) O Ar) as E.
  cbn [sc_cur] in E. eauto. Qed.
Lemma st_legit : forall m st, low m st -> forall y, In y (st_names st) -> legit m y.
Proof. intros m st L y H. unfold low in L. unfold legit.
  assert (Pl : forall pl z, In z (lw_pl pl) -> bmx_pl pl < m -> z < m \/ isstatn z = true).
  { intros pl z. induction pl as [o p|v p|c IH p]; cbn [lw_pl bmx_pl]; intros Hz Lp; [destruct Hz as [<-|[]]|destruct Hz as [<-|[]]|exact (IH Hz Lp)];
      [destruct (isstatn o) eqn:E; [right; reflexivity|left; exact Lp]|left; exact Lp]. }
  destruct st; cbn [st_names bmx] in H, L; try contradiction.
  all: try (destruct H as [<-|H]; [left; lia|]).
  all: try (destruct H as [<-|H]; [left; lia|]).
  all: try contradiction.
  all: try (apply (Pl p); [exact H|lia]).
  all: assert (Mx : forall l z, In z l -> z <= fold_right Nat.max 0 l)
         by (clear; induction l as [|a r IH]; [intros z []|intros z [<-|Hz]; cbn [fold_right]; [lia|specialize (IH z Hz); lia]]).
  all: left; repeat match goal with H : In _ (_ ++ _) |- _ => apply in_app_or in H as [H|H] end; match type of H with In _ ?l => specialize (Mx l y H); lia end.
Qed.
Lemma okst_names : forall P st cd r, okst P st cd = Some r -> forall y, In y (st_names st) -> ~ In y (snd cd).
Proof. intros P st cd r H y Hy F. assert (E : existsb (fun v => smem v (snd cd)) (st_names st) = true).
  { apply existsb_exists. exists y. split; [exact Hy|]. apply smem_in. exact F. }
  destruct st; cbn [okst] in H; rewrite E in H; discriminate. Qed.

(* ---------- the type tables of the two runs ---------- *)
Lemma find_fn_res : forall P f, find_fn (map resolve_fn P) f = option_map resolve_fn (find_fn P f).
Proof. intros P f. unfold find_fn. induction P as [|g r IH]; [reflexivity|]. cbn [map find]. change (fname (resolve_fn g)) with (fname g).
  destruct (Nat.eqb (fname g) f); [reflexivity|exact IH]. Qed.
Lemma infer_leaf_res : forall P st ti, infer_leaf (map resolve_fn P) st ti = infer_leaf P st ti.
Proof. intros P st ti. destruct st; try reflexivity. destruct dsts; [reflexivity|]. cbn [infer_leaf]. rewrite find_fn_res. destruct (find_fn P f); reflexivity. Qed.
Lemma infer_s_res : forall P st ti, infer_s (map resolve_fn P) st ti = infer_s P st ti.
Proof. intro P.
  assert (L : forall l, Forall (fun st => forall ti, infer_s (map resolve_fn P) st ti = infer_s P st ti) l -> forall ti,
    (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | s::r => go r (infer_s (map resolve_fn P) s ti) end) l ti
    = (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) l ti).
  { intros l F. induction F as [|x r Hx Hr IH]; intro ti; [reflexivity|]. rewrite Hx. apply IH. }
  refine (stmt_ind2 (fun st => forall ti, infer_s (map resolve_fn P) st ti = infer_s P st ti) _ _ _ _ _).
  - intros a b Ha Hb ti. cbn [infer_s]. rewrite (L a Ha). apply (L b Hb).
  - intros b Hb ti. cbn [infer_s]. apply (L b Hb).
  - intros b Hb ti. cbn [infer_s]. apply (L b Hb).
  - intros s Hs ti. destruct s; try contradiction; cbn [infer_s]; apply infer_leaf_res.
  - intros l b Hb. exact Hb. Qed.
Lemma infer_b_res : forall P b ti, infer_b (map resolve_fn P) b ti = infer_b P b ti.
Proof. intros P b. induction b as [|x r IH]; intro ti; [reflexivity|]. cbn [infer_b]. rewrite infer_s_res. apply IH. Qed.
Lemma infer_resolved : forall P g, infer (map resolve_fn P) (resolve_fn (resolve_fn g)) = infer P (resolve_fn g).
Proof. intros P g. rewrite resolve_fn_idem. unfold infer. rewrite infer_b_res. reflexivity. Qed.
Lemma frame_put_spec : forall I ids bs ti y, NoDup ids -> length ids = length bs ->
  let T := frame_put I ti ids bs in
  match find (fun pb => Nat.eqb (fst pb) y) (combine ids bs) with
  | Some pb => tlookup (vars T) y = tlookup (vars I) (snd pb) /\ tlookup (objs T) y = tlookup (objs I) (snd pb) /\ tlookup (sres T) y = tlookup (sres I) (snd pb)
  | None => tlookup (vars T) y = tlookup (vars ti) y /\ tlookup (objs T) y = tlookup (objs ti) y /\ tlookup (sres T) y = tlookup (sres ti) y end.
Proof. intros I ids. induction ids as [|p r IH]; intros bs ti y N Len; cbv zeta; [repeat split; reflexivity|]. destruct bs as [|b r']; [discriminate|].
  inversion N; subst. injection Len as Len. cbn [frame_put combine find fst snd].
  specialize (IH r' (ti_put ti p (tlookup (vars I) b) (tlookup (objs I) b) (tlookup (sres I) b)) y H2 Len). cbv zeta in IH.
  destruct (Nat.eqb p y) eqn:Q.
  - apply Nat.eqb_eq in Q. subst y.
    assert (Z : find (fun pb => Nat.eqb (fst pb) p) (combine r r') = None).
    { destruct (find _ (combine r r')) as [[a c]|] eqn:F; [|reflexivity]. apply find_some in F as [F E]. apply Nat.eqb_eq in E. cbn in E. subst a. apply in_combine_l in F. contradiction. }
    rewrite Z in IH. destruct IH as (A & B & C). rewrite A, B, C. cbn [ti_put vars objs sres]. rewrite !tlookup_tput, Nat.eqb_refl. cbn [snd]. repeat split; reflexivity.
  - destruct (find _ (combine r r')) as [pb|]; [exact IH|]. destruct IH as (A & B & C). rewrite A, B, C. cbn [ti_put vars objs sres]. rewrite !tlookup_tput, Q. repeat split; reflexivity. Qed.
Lemma find_combine_map : forall (h:nat->nat) ids y, find (fun pb => Nat.eqb (fst pb) y) (combine ids (map h ids)) = if smem y ids then Some (y, h y) else None.
Proof. intros h ids y. induction ids as [|p r IH]; [reflexivity|]. cbn [map combine find fst smem existsb]. rewrite (Nat.eqb_sym y p). destruct (Nat.eqb p y) eqn:Q.
  - apply Nat.eqb_eq in Q. subst. reflexivity.
  - cbn [orb]. exact IH. Qed.

(* ---------- entering a frame ---------- *)
Definition rnm (h:nat->nat) (l:list (nat*val)) : list (nat*val) := map (fun kv => (h (fst kv), snd kv)) l.
Lemma rnm_keys : forall h l, map fst (rnm h l) = map h (map fst l).
Proof. intros. unfold rnm. rewrite !map_map. reflexivity. Qed.
Definition inj_on (h:nat->nat) (S:list nat) : Prop := forall a b, In a S -> In b S -> h a = h b -> a = b.
Lemma nodup_map_on : forall h l, inj_on h l -> NoDup l -> NoDup (map h l).
Proof. intros h l I N. induction N as [|x r H N IH]; [constructor|]. cbn [map]. constructor.
  - intro F. apply in_map_iff in F as (y & E & Hy). apply I in E; [|right; exact Hy|left; reflexivity]. subst. contradiction.
  - apply IH. intros a b Ha Hb. apply I; right; assumption. Qed.
Lemma alook_rnm : forall h l y S, inj_on h S -> incl (map fst l) S -> In y S -> alook (rnm h l) (h y) = alook l y.
Proof. intros h l y S I Sl Sy. induction l as [|[k x] r IH]; [reflexivity|]. cbn [rnm map alook fst snd]. fold (rnm h r).
  assert (Sk : In k S) by (apply Sl; left; reflexivity). rewrite IH by (intros z Hz; apply Sl; right; exact Hz).
  destruct (Nat.eqb k y) eqn:Q.
  - apply Nat.eqb_eq in Q. subst. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb (h k) (h y)) eqn:R; [|reflexivity]. apply Nat.eqb_eq in R. apply I in R; auto. apply Nat.eqb_neq in Q. contradiction. Qed.
Lemma ren_nonstat : forall g p, isstatn (ren (bstride g) p) = false.
Proof. intros. apply bnum_nonstat. apply bstride_div. Qed.
Lemma ren_inj : forall g, inj_on (ren (bstride g)) (map fst (params g)).
Proof. intros g a b Ha Hb E. apply (bnum_inj (bstride g) a (cnt_of [] a) b (cnt_of [] b)); [apply params_low; exact Ha|apply params_low; exact Hb|exact E]. Qed.
(** the number of a parameter is that of no other name *)
Lemma ren_other : forall g p y, In p (map fst (params g)) -> legit (bstride g) y -> ren (bstride g) p = y -> p = y.
Proof. intros g p y Hp Ly E. pose proof (params_low g p Hp) as Lp. destruct Ly as [Ly|Sy].
  - unfold ren, bnum in E. assert (Z : cnt_of [] p = 0) by nia. rewrite Z, Nat.mul_0_r, Nat.add_0_r in E. unfold bslot in E. destruct (isstatn p); [lia|exact E].
  - rewrite <- E, ren_nonstat in Sy. discriminate. Qed.
Definition lvl0 (g:fn) : lvl := mkL (pvis g) (pcnt g) [] [] [].
Lemma frame_good : forall P g nv s, NoDup (map fst (params g)) -> map fst nv = map fst (params g) ->
  G (bstride g) [lvl0 g] (pvis g) (pcnt g) []
    (mkEnv nv [] [] None (frame_ti P g) (ret g))
    (mkEnv (rnm (ren (bstride g)) nv) [] [] None (frame_ti (map resolve_fn P) (resolve_fn g)) (ret g)) s.
Proof. intros P g nv s Nd Kv. set (m := bstride g) in *. set (ps := map fst (params g)) in *.
  destruct (param_facts g Nd) as (Er & Ev & Ec). fold m in Er, Ev, Ec. fold ps in Ev, Ec.
  destruct (resolve_facts g) as (out & c' & _ & _ & P0 & _).
  assert (Ep : map fst (rparams g) = map (ren m) ps) by (rewrite Er; unfold ps; rewrite !map_map; reflexivity).
  assert (Ndv : NoDup (map fst nv)) by (rewrite Kv; exact Nd).
  assert (Nd' : NoDup (map fst (rnm (ren m) nv))) by (rewrite rnm_keys, Kv; apply nodup_map_on; [apply ren_inj|exact Nd]).
  split.
  - constructor; try reflexivity; split; cbn [ev eo]; [exact Ndv|constructor|exact Nd'|constructor].
  - set (I := infer P (resolve_fn g)).
    assert (T : forall y, tlookup (vars (frame_ti P g)) y = tlookup (vars I) (if smem y ps then ren m y else y)
                       /\ tlookup (objs (frame_ti P g)) y = tlookup (objs I) (if smem y ps then ren m y else y)
                       /\ tlookup (sres (frame_ti P g)) y = tlookup (sres I) (if smem y ps then ren m y else y)).
    { intro y. unfold frame_ti. fold I. rewrite Ep. fold ps.
      pose proof (frame_put_spec I ps (map (ren m) ps) I y Nd (eq_sym (length_map _ _))) as F. cbv zeta in F. rewrite find_combine_map in F.
      destruct (smem y ps); cbn [snd] in F; exact F. }
    assert (T' : forall y, tlookup (vars (frame_ti (map resolve_fn P) (resolve_fn g))) y = tlookup (vars I) y
                       /\ tlookup (objs (frame_ti (map resolve_fn P) (resolve_fn g))) y = tlookup (objs I) y
                       /\ tlookup (sres (frame_ti (map resolve_fn P) (resolve_fn g))) y = tlookup (sres I) y).
    { intro y. unfold frame_ti. rewrite infer_resolved. fold I. change (params (resolve_fn g)) with (rparams g).
      destruct (resolve_body_idem g) as (_ & Ri & _). rewrite Ri.
      assert (Nr : NoDup (map fst (rparams g))) by (rewrite Ep; apply nodup_map_on; [apply ren_inj|exact Nd]).
      pose proof (frame_put_spec I _ (map fst (rparams g)) I y Nr eq_refl) as F. cbv zeta in F.
      pose proof (find_combine_map (fun x => x) (map fst (rparams g)) y) as Q. rewrite map_id in Q. rewrite Q in F.
      destruct (smem y (map fst (rparams g))); cbn [snd] in F; exact F. }
    assert (B : Base m (pvis g) (pcnt g) []
       (view_of (mkEnv nv [] [] None (frame_ti P g) (ret g)))
       (view_of (mkEnv (rnm (ren m) nv) [] [] None (frame_ti (map resolve_fn P) (resolve_fn g)) (ret g))) s).
    { assert (NM : forall y, buse (pvis g) y = if smem y ps then ren m y else y).
      { intro y. unfold buse. rewrite Ev. destruct (smem y ps); reflexivity. }
      constructor.
      - intros y Ly _. rewrite NM. unfold view_of. cbn [decl ev eo eti names map smem existsb alook].
        destruct (T y) as (A1 & A2 & A3). rewrite A1, A2, A3. destruct (T' (if smem y ps then ren m y else y)) as (B1 & B2 & B3). rewrite B1, B2, B3. f_equal.
        destruct (smem y ps) eqn:S.
        + apply smem_in in S. symmetry. apply (alook_rnm _ _ _ ps); [apply ren_inj|rewrite Kv; apply incl_refl|exact S].
        + apply smem_nin in S. rewrite (alook_none _ nv) by (rewrite Kv; exact S). symmetry. apply alook_none. rewrite rnm_keys, Kv. intro F.
          apply in_map_iff in F as (p & E & Hp). apply (ren_other g p y Hp Ly) in E. subst. contradiction.
      - intros y z Ly Lz _ _ E. rewrite !NM in E. destruct (smem y ps) eqn:Sy, (smem z ps) eqn:Sz.
        + apply (ren_inj g); [apply smem_in; exact Sy|apply smem_in; exact Sz|exact E].
        + apply smem_in in Sy. apply smem_nin in Sz. apply (ren_other g y z Sy Lz) in E. subst. contradiction.
        + apply smem_in in Sz. apply smem_nin in Sy. symmetry in E. apply (ren_other g z y Sz Ly) in E. subst. contradiction.
        + exact E.
      - intros y b V. rewrite Ev in V. destruct (smem y ps) eqn:S; [|discriminate]. injection V as <-. exists y, (cnt_of [] y). rewrite Ec, S.
        split; [apply params_low; apply smem_in; exact S|]. split; [reflexivity|lia].
      - intros y b V _ _. rewrite Ev in V. destruct (smem y ps) eqn:S; [|discriminate]. apply smem_in in S. right. left.
        unfold view_of. cbn [vv ev]. rewrite <- Kv in S. apply in_map_iff in S as ([k x] & E & Hk). cbn in E. subst k. rewrite (in_alook _ _ _ _ Ndv Hk). discriminate.
      - intros y o V. discriminate.
      - exact P0. }
    split; [exact B|]. split.
    + constructor; cbn [lvl0 l_d l_d' l_vis0 l_D0 names map].
      * constructor. * constructor. * intros y []. * reflexivity. * apply incl_refl. * intros y []. * intros y []. * intros b []. * intros y [].
    + cbn [lvl0 l_vis0 l_cnt0 l_D0 l_d l_d' below below']. split; [|split; intro y; reflexivity].
      eapply base_ext; [| |apply keepo_refl|exact B]; reflexivity. Qed.

(* ---------- the list loop, the argument reads and the parameter binding of [exec_s] ---------- *)
Definition execl (P:prog) (f:nat) := fix go (l:list stmt) (e:env) {struct l} : M env :=
  match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end.
Definition rdargs := fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
  match l with [] => mret ([],e)
  | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end.
Lemma exec_blk : forall P f b e, exec_s P (S f) (SBlk b) e = (e1 <- execl P f b e ;; kill_decl e1 (length (decl e))).
Proof. reflexivity. Qed.
Lemma exec_if : forall P f a b e, exec_s P (S f) (SIf a b) e = (c <- choose 2 ;; e1 <- (if Nat.eqb c 0 then execl P f a e else execl P f b e) ;; kill_decl e1 (length (decl e))).
Proof. reflexivity. Qed.
Lemma exec_loop : forall P f b e, exec_s P (S f) (SLoop b) e =
  (c <- choose 2 ;; if Nat.eqb c 1 then e1 <- exec_s P f (SBlk b) e ;; if retstop (SBlk b) e1 then mret e1 else exec_s P f (SLoop b) e1 else mret e).
Proof. reflexivity. Qed.
Lemma exec_call : forall P f v g args e, exec_s P (S f) (SCall v g args) e =
  match find_fn P g with None => mabort | Some callee =>
  ae <- rdargs args (params callee) e ;;
  let e1 := snd ae in
  let nv := bind_params (combine (params callee) (fst ae)) [] in
  ne <- execl P f (body callee) (mkEnv nv [] [] None (frame_ti P callee) (ret callee)) ;;
  _ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
  match v with
  | [] => mret e1
  | _ :: _ => match eret ne with None => mabort | Some rs => recvs e1 v rs end end
  end.
Proof. reflexivity. Qed.
Lemma execl_one : forall P f x e s, execl P f [x] e s = exec_s P f x e s.
Proof. intros. cbn [execl]. unfold mbind. destruct (exec_s P f x e s) as [[a|] s1]; [destruct (retstop x a)|]; reflexivity. Qed.
Lemma r2_one : forall A (m:M A) P f x e (Q:A -> env -> st -> Prop) s, R2 m (exec_s P f x e) Q s -> R2 m (execl P f [x] e) Q s.
Proof. intros. unfold R2 in *. rewrite execl_one. exact H. Qed.

Lemma r2_rdrets : forall m K vis cnt D vs k e e' s, (forall a, In a vs -> ok m D a) -> G m K vis cnt D e e' s ->
  R2 (rdrets e k vs) (rdrets e' k (map (buse vis) vs)) (fun a a' s1 => fst a = fst a' /\ G m K vis cnt D (snd a) (snd a') s1) s.
Proof. intros m K vis cnt D vs. induction vs as [|v r IH]; intros k e e' s Ok H; [apply r2_ret; auto|]. cbn [map rdrets].
  assert (T : ert e = ert e') by exact (n_ert _ _ _ (proj1 H)). rewrite <- T.
  apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ G m K vis cnt D (snd a) (snd a') s1); [apply r2_rdt; [exact H|apply Ok; left; reflexivity]|].
  intros a a' s1 [E H1] _. apply r2_bind with (Q := fun x x' s2 => fst x = fst x' /\ G m K vis cnt D (snd x) (snd x') s2); [apply IH; [intros z Z; apply Ok; right; exact Z|exact H1]|].
  intros x x' s2 [E2 H2] _. apply r2_ret. cbn [fst snd]. rewrite E, E2. auto. Qed.
Lemma r2_recvs : forall m K vis cnt D xs rs e e' s, (forall a, In a xs -> ok m D a) -> G m K vis cnt D e e' s ->
  R2 (recvs e xs rs) (recvs e' (map (buse vis) xs) rs) (fun a a' s1 => G m K vis cnt D a a' s1) s.
Proof. intros m K vis cnt D xs. induction xs as [|x r IH]; intros rs e e' s Ok H; [apply r2_ret; exact H|]. destruct rs as [|y rs]; [apply r2_ret; exact H|]. cbn [map recvs].
  apply r2_bind with (Q := fun a a' s1 => G m K vis cnt D a a' s1); [apply r2_define; [exact H|apply Ok; left; reflexivity]|].
  intros a a' s1 H1 _. apply IH; [intros z Z; apply Ok; right; exact Z|exact H1]. Qed.

(* ---------- argument reads, parameter binding ---------- *)
Lemma r2_rdargs : forall m K vis cnt D args ps ps' e e' s, map snd ps = map snd ps' -> (forall a, In a args -> ok m D a) -> G m K vis cnt D e e' s ->
  R2 (rdargs args ps e) (rdargs (map (buse vis) args) ps' e')
     (fun a a' s1 => fst a = fst a' /\ length (fst a) = length args /\ G m K vis cnt D (snd a) (snd a') s1) s.
Proof. intros m K vis cnt D args. induction args as [|a r IH]; intros ps ps' e e' s Ep Ok H.
  - apply r2_ret. auto.
  - cbn [rdargs map]. assert (Eh : option_map snd (hd_error ps) = option_map snd (hd_error ps') /\ map snd (tl ps) = map snd (tl ps')).
    { destruct ps, ps'; try discriminate; [auto|]. cbn in Ep. injection Ep as E1 E2. cbn. rewrite E1. auto. }
    destruct Eh as [Eh Et]. rewrite <- Eh.
    apply r2_bind with (Q := fun a0 a' s1 => fst a0 = fst a' /\ G m K vis cnt D (snd a0) (snd a') s1).
    { apply r2_rdt; [exact H|apply Ok; left; reflexivity]. }
    intros x x' s1 [E H1] _.
    apply r2_bind with (Q := fun a0 a' s2 => fst a0 = fst a' /\ length (fst a0) = length r /\ G m K vis cnt D (snd a0) (snd a') s2).
    { apply IH; [exact Et|intros z Hz; apply Ok; right; exact Hz|exact H1]. }
    intros y y' s2 (E2 & L2 & H2) _. apply r2_ret. cbn [fst snd length]. rewrite E, E2. split; [reflexivity|]. split; [congruence|exact H2]. Qed.
Lemma aset_rnm : forall h S acc k x, inj_on h S -> incl (map fst acc) S -> In k S -> rnm h (aset acc k x) = aset (rnm h acc) (h k) x.
Proof. intros h S acc k x I. induction acc as [|[a y] r IH]; intros Sl Sk; [reflexivity|]. cbn [aset rnm map fst snd]. fold (rnm h r).
  assert (Sa : In a S) by (apply Sl; left; reflexivity).
  destruct (Nat.eqb a k) eqn:Q.
  - apply Nat.eqb_eq in Q. subst. rewrite Nat.eqb_refl. reflexivity.
  - assert (R : Nat.eqb (h a) (h k) = false). { apply Nat.eqb_neq. intro F. apply I in F; auto. apply Nat.eqb_neq in Q. contradiction. }
    rewrite R. cbn [rnm map fst snd]. fold (rnm h (aset r k x)). rewrite IH; [reflexivity|intros z Hz; apply Sl; right; exact Hz|exact Sk]. Qed.
Definition hpv (h:nat->nat) (pv:(nat*ty)*val) : (nat*ty)*val := ((h (fst (fst pv)), snd (fst pv)), snd pv).
Lemma combine_ren : forall h (ps:list (nat*ty)) (vals:list val), combine (map (fun pt => (h (fst pt), snd pt)) ps) vals = map (hpv h) (combine ps vals).
Proof. intros h ps. induction ps as [|p r IH]; intros [|v vs]; try reflexivity. cbn [map combine]. rewrite IH. reflexivity. Qed.
Lemma keys_combine : forall (ps:list (nat*ty)) (vals:list val), length vals = length ps -> map (fun pv => fst (fst pv)) (combine ps vals) = map fst ps.
Proof. induction ps as [|p r IH]; intros [|v vs] H; try discriminate; [reflexivity|]. cbn [combine map fst]. rewrite IH; [reflexivity|]. cbn in H. lia. Qed.

Lemma bind_ren : forall h S l acc, inj_on h S -> incl (map fst acc) S -> incl (map (fun pv => fst (fst pv)) l) S ->
  bind_params (map (hpv h) l) (rnm h acc) = rnm h (bind_params l acc).
Proof. intros h S l. induction l as [|pv r IH]; intros acc I Sa Sl; [reflexivity|]. unfold bind_params. cbn [map fold_left].
  assert (Sp : In (fst (fst pv)) S) by (apply Sl; left; reflexivity).
  destruct pv as [[p t] x]. unfold hpv at 2 3. cbn [fst snd] in *.
  assert (Q : aset (rnm h acc) (h p) x = rnm h (aset acc p x)) by (symmetry; apply (aset_rnm h S); assumption).
  rewrite Q. apply IH; [exact I| |intros z Hz; apply Sl; right; exact Hz].
  intros z Hz. apply aset_keys in Hz as [->|Hz]; [exact Sp|apply Sa; exact Hz]. Qed.
Lemma aset_new : forall (A:Type) (l:list (nat*A)) k x, ~ In k (map fst l) -> aset l k x = l ++ [(k,x)].
Proof. intros A l k x. induction l as [|[a y] r IH]; intros N; [reflexivity|]. cbn [aset app]. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. subst. exfalso. apply N. left. reflexivity.
  - rewrite IH; [reflexivity|]. intro F. apply N. right. exact F. Qed.
Lemma bind_keys : forall l acc, NoDup (map fst acc ++ map (fun pv => fst (fst pv)) l) ->
  map fst (bind_params l acc) = map fst acc ++ map (fun pv => fst (fst pv)) l.
Proof. induction l as [|pv r IH]; intros acc N; unfold bind_params; cbn [fold_left map]; [rewrite app_nil_r; reflexivity|].
  assert (F : ~ In (fst (fst pv)) (map fst acc)). { intro F. apply NoDup_remove_2 in N. apply N. apply in_app_iff. left. exact F. }
  rewrite (aset_new _ _ _ (snd pv) F). fold (bind_params r (acc ++ [(fst (fst pv), snd pv)])). rewrite IH.
  - rewrite map_app. cbn [map fst]. rewrite <- app_assoc. reflexivity.
  - rewrite map_app. cbn [map fst]. rewrite <- app_assoc. exact N. Qed.

(* ---------- the simulation ---------- *)
Definition Good (m:nat) (l:lvl) (r:list lvl) (vis cnt:amap) (D cur dt:list nat) (e e':env) (s:st) : Prop :=
  G m (l::r) vis cnt D e e' s /\ (forall y, In y (names (l_d l)) -> In y cur \/ In y dt) /\ (forall y, In y cur -> In y (names (l_d l)) /\ ~ In y D) /\ incl D dt.
Definition sameb (l l1:lvl) : Prop := l_vis0 l1 = l_vis0 l /\ l_cnt0 l1 = l_cnt0 l /\ l_D0 l1 = l_D0 l.
Lemma sameb_refl : forall l, sameb l l. Proof. intro l. repeat split. Qed.
Lemma sameb_trans : forall a b c, sameb a b -> sameb b c -> sameb a c.
Proof. intros a b c (A1 & A2 & A3) (B1 & B2 & B3). repeat split; congruence. Qed.
Lemma good_keep : forall m l r vis cnt D cur dt e e' s s', keepo s s' -> Good m l r vis cnt D cur dt e e' s -> Good m l r vis cnt D cur dt e e' s'.
Proof. intros m l r vis cnt D cur dt e e' s s' K (A & B). split; [exact (g_keep _ _ _ _ _ _ _ _ _ K A)|exact B]. Qed.
Lemma good_weaken : forall m l r vis cnt cnt' D cur dt dt' e e' s, mono cnt cnt' -> incl dt dt' -> Good m l r vis cnt D cur dt e e' s -> Good m l r vis cnt' D cur dt' e e' s.
Proof. intros m l r vis cnt cnt' D cur dt dt' e e' s M I ((En & Iv) & A & B & C). split; [split; [exact En|exact (inv_cnt _ _ _ _ _ _ _ _ _ M Iv)]|].
  split; [|split; [exact B|intros y Hy; apply I; apply C; exact Hy]]. intros y Hy. destruct (A y Hy); [left; assumption|right; apply I; assumption]. Qed.
Definition Post (m:nat) (l:lvl) (r:list lvl) (vis cnt:amap) (cur dt:list nat) (e1 e1':env) (s1:st) : Prop :=
  exists l1 D1, sameb l l1 /\ Good m l1 r vis cnt D1 cur dt e1 e1' s1.
Definition SimS (P:prog) (fu:nat) (st:stmt) : Prop :=
  forall m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s, Nat.divide 1000 m -> 0 < m -> low m st -> okst P st (cur,dt) = Some (cur1,dt1) ->
    b_stmt m st vis cnt = (out,vis1,cnt1) -> Good m l r vis cnt D cur dt e e' s ->
    R2 (exec_s P fu st e) (execl (map resolve_fn P) fu out e') (Post m l r vis1 cnt1 cur1 dt1) s.

Lemma okst_dt : forall P st cur dt cur1 dt1, okst P st (cur,dt) = Some (cur1,dt1) -> incl dt dt1.
Proof. intros P. assert (L : forall b, Forall (fun st => forall cur dt cur1 dt1, okst P st (cur,dt) = Some (cur1,dt1) -> incl dt dt1) b ->
     forall cur dt cur1 dt1, okl P b (cur,dt) = Some (cur1,dt1) -> incl dt dt1).
  { intros b F. induction F as [|x r Hx Hr IH]; intros cur dt cur1 dt1 H; cbn [okl] in H.
    - injection H as _ <-. apply incl_refl.
    - fold (okl P) in H. destruct (okst P x (cur,dt)) as [[c d]|] eqn:E; [|discriminate]. exact (incl_tran (Hx _ _ _ _ E) (IH _ _ _ _ H)). }
  refine (stmt_ind2 (fun st => forall cur dt cur1 dt1, okst P st (cur,dt) = Some (cur1,dt1) -> incl dt dt1) _ _ _ _ _).
  - intros a b Ha Hb cur dt cur1 dt1 H. cbn [okst st_names existsb fst snd] in H. fold (okl P) in H.
    destruct (okl P a ([],dt)) as [[c1 d1]|] eqn:E1; [|discriminate]. destruct (okl P b ([],d1)) as [[c2 d2]|] eqn:E2; [|discriminate]. injection H as _ <-.
    exact (incl_tran (L a Ha _ _ _ _ E1) (L b Hb _ _ _ _ E2)).
  - intros b Hb cur dt cur1 dt1 H. cbn [okst st_names existsb fst snd] in H. fold (okl P) in H. destruct (okl P b ([],dt)) as [[c1 d1]|] eqn:E1; [|discriminate]. injection H as _ <-. exact (L b Hb _ _ _ _ E1).
  - intros b Hb cur dt cur1 dt1 H. cbn [okst st_names existsb fst snd] in H. fold (okl P) in H. destruct (okl P b ([],dt)) as [[c1 d1]|] eqn:E1; [|discriminate]. injection H as _ <-. exact (L b Hb _ _ _ _ E1).
  - intros st Hs cur dt cur1 dt1 H. destruct st; try contradiction; cbn [okst fst snd] in H; destruct (existsb _ _); try discriminate H;
      try (injection H as _ <-; apply incl_refl).
    + destruct (smem v cur); [discriminate|]. injection H as _ <-. apply incl_refl.
    + destruct (find_fn P f) as [h|]; [destruct (Nat.eqb _ _); [|discriminate]|]; injection H as _ <-; apply incl_refl.
    + destruct (smem v cur); [discriminate|]. injection H as _ <-. apply incl_refl.
  - intros l b Hb. exact Hb.
Qed.
Lemma okl_dt : forall P b cur dt cur1 dt1, okl P b (cur,dt) = Some (cur1,dt1) -> incl dt dt1.
Proof. intros P b. induction b as [|x r IH]; intros cur dt cur1 dt1 H; cbn [okl] in H.
  - injection H as _ <-. apply incl_refl.
  - fold (okl P) in H. destruct (okst P x (cur,dt)) as [[c d]|] eqn:E; [|discriminate]. exact (incl_tran (okst_dt _ _ _ _ _ _ E) (IH _ _ _ _ H)). Qed.
Definition is_let (x:stmt) : bool := false.
Lemma b_shape : forall m x vis cnt out vis1 cnt1, b_stmt m x vis cnt = (out,vis1,cnt1) ->
  if is_let x then out = [] else exists y, out = [y] /\ forall e, retstop y e = retstop x e.
Proof. intros m x vis cnt out vis1 cnt1 H. destruct x; cbn [is_let].
  all: try (rewrite b_if in H; destruct (b_block m a vis cnt) as [a' c1]; destruct (b_block m b vis c1) as [b' c2]; injection H as <- <- <-; eexists; split; reflexivity).
  all: try (rewrite b_loop in H; destruct (b_block m b vis cnt) as [b' c1]; injection H as <- <- <-; eexists; split; reflexivity).
  all: try (rewrite b_blk in H; destruct (b_block m b vis cnt) as [b' c1]; injection H as <- <- <-; eexists; split; reflexivity).
  all: try (cbn [b_stmt] in H; fold (b_block m) in H; match type of H with (let '(_, _) := ?x in _) = _ => destruct x as [b' c1] end; injection H as <- <- <-; eexists; split; reflexivity).
  all: cbn [b_stmt] in H; try (destruct v as [w|]); try rewrite bobj_eq in H; injection H as <- <- <-; try reflexivity; eexists; split; reflexivity. Qed.

(** a list of statements, from the beginning of a scope or in it *)
Lemma list_sim : forall P f b, (0 < f -> Forall (SimS P f) b) ->
  forall m l r vis cnt D cur dt curE dtE out cntE e e' s, Nat.divide 1000 m -> 0 < m -> low_l m b -> okl P b (cur,dt) = Some (curE,dtE) ->
    b_block m b vis cnt = (out,cntE) -> Good m l r vis cnt D cur dt e e' s -> (f = 0 -> cur = []) ->
    R2 (execl P f b e) (execl (map resolve_fn P) f out e')
       (fun e1 e1' s1 => exists l1 vis2 cnt2 D2 cur2 dt2, sameb l l1 /\ Good m l1 r vis2 cnt2 D2 cur2 dt2 e1 e1' s1 /\ mono cnt2 cntE /\ incl dt2 dtE) s.
Proof. intros P f b Sm m l r vis cnt D cur dt curE dtE out cntE e e' s Hd Hm L Ok Eb Gd Z.
  destruct f as [|f0].
  - destruct b as [|x b'].
    + injection Eb as <- <-. cbn [okl] in Ok. injection Ok as <- <-. apply r2_ret. exists l, vis, cnt, D, cur, dt. split; [apply sameb_refl|]. split; [exact Gd|]. split; [apply mono_refl|apply incl_refl].
    + rewrite (Z eq_refl) in Ok. rewrite b_cons in Eb. destruct (b_stmt m x vis cnt) as [[o1 v1] c1] eqn:E1. destruct (b_block m b' v1 c1) as [o2 c2]. injection Eb as <- <-.
      pose proof (b_shape _ _ _ _ _ _ _ E1) as Sh. destruct (is_let x) eqn:Lx.
      { discriminate Lx. }
      destruct Sh as (y & -> & _). cbn [app execl]. apply r2_abort.
  - specialize (Sm (Nat.lt_0_succ _)). revert vis cnt D cur dt out e e' s Ok Eb Gd Z. induction Sm as [|x b' Hx Hr IH]; intros vis cnt D cur dt out e e' s Ok Eb Gd Z.
    + injection Eb as <- <-. cbn [okl] in Ok. injection Ok as <- <-. apply r2_ret. exists l, vis, cnt, D, cur, dt. split; [apply sameb_refl|]. split; [exact Gd|]. split; [apply mono_refl|apply incl_refl].
    + (* the level changes along the list: state the induction for every level with the same base *)
      clear IH Z.
      assert (Gen : forall b0, Forall (SimS P (S f0)) b0 -> forall l0 vis cnt D cur dt out e e' s, sameb l l0 -> low_l m b0 -> okl P b0 (cur,dt) = Some (curE,dtE) ->
                b_block m b0 vis cnt = (out,cntE) -> Good m l0 r vis cnt D cur dt e e' s ->
                R2 (execl P (S f0) b0 e) (execl (map resolve_fn P) (S f0) out e')
                   (fun e1 e1' s1 => exists l1 vis2 cnt2 D2 cur2 dt2, sameb l l1 /\ Good m l1 r vis2 cnt2 D2 cur2 dt2 e1 e1' s1 /\ mono cnt2 cntE /\ incl dt2 dtE) s).
      { clear -Hd Hm. intros b0 F. induction F as [|x b' Hx Hr IH]; intros l0 vis cnt D cur dt out e e' s Sb L Ok Eb Gd.
        - injection Eb as <- <-. cbn [okl] in Ok. injection Ok as <- <-. apply r2_ret. exists l0, vis, cnt, D, cur, dt. split; [exact Sb|]. split; [exact Gd|]. split; [apply mono_refl|apply incl_refl].
        - rewrite b_cons in Eb. destruct (b_stmt m x vis cnt) as [[o1 v1] c1] eqn:E1. destruct (b_block m b' v1 c1) as [o2 c2] eqn:E2. injection Eb as <- <-.
          inversion L as [|x0 r0 Lx Lr E0]; subst. cbn [okl] in Ok. fold (okl P) in Ok. destruct (okst P x (cur,dt)) as [[c d]|] eqn:Ox; [|discriminate].
          pose proof (Hx m l0 r vis cnt D cur dt c d o1 v1 c1 e e' s Hd Hm Lx Ox E1 Gd) as Sx.
          pose proof (b_shape _ _ _ _ _ _ _ E1) as Sh. destruct (is_let x) eqn:Il.
          + subst o1. cbn [app].
            change (execl P (S f0) (x :: b') e) with (e1 <- exec_s P (S f0) x e ;; if retstop x e1 then mret e1 else execl P (S f0) b' e1).
            assert (Rs : forall a, retstop x a = false) by (intro a; destruct x; try discriminate Il; reflexivity).
            destruct Sx as (E & K & H). cbn [execl mret fst snd] in E, K, H. unfold R2, mbind.
            destruct (exec_s P (S f0) x e s) as [[a|] s1] eqn:Ex; cbn [fst snd] in E, K, H.
            * rewrite (Rs a). destruct H as (l1 & D1 & Sb1 & Gd1).
              destruct (IH l1 v1 c1 D1 c d o2 a e' s1 (sameb_trans _ _ _ Sb Sb1) Lr Ok E2 Gd1) as (A & B & C).
              subst s1. split; [exact A|split; [exact B|exact C]].
            * destruct (execl (map resolve_fn P) (S f0) o2 e' s) as [r' s2] eqn:Eq. contradiction.
          + destruct Sh as (y & -> & Ry). cbn [app]. change (execl (map resolve_fn P) (S f0) (y :: o2) e')
              with (e1 <- exec_s (map resolve_fn P) (S f0) y e' ;; if retstop y e1 then mret e1 else execl (map resolve_fn P) (S f0) o2 e1).
            change (execl P (S f0) (x :: b') e) with (e1 <- exec_s P (S f0) x e ;; if retstop x e1 then mret e1 else execl P (S f0) b' e1).
            assert (Sx' : R2 (exec_s P (S f0) x e) (exec_s (map resolve_fn P) (S f0) y e') (Post m l0 r v1 c1 c d) s).
            { destruct Sx as (A & B & C). rewrite execl_one in A, C. split; [exact A|]. split; [exact B|exact C]. }
            apply r2_bind with (Q := Post m l0 r v1 c1 c d); [exact Sx'|].
            intros a a' s1 (l1 & D1 & Sb1 & Gd1) _. rewrite (Ry a').
            assert (Er : retstop x a' = retstop x a). { destruct Gd1 as ((En & _) & _). unfold retstop. rewrite (n_eret _ _ _ En). reflexivity. }
            rewrite Er. destruct (retstop x a).
            * apply r2_ret. exists l1, v1, c1, D1, c, d. split; [exact (sameb_trans _ _ _ Sb Sb1)|]. split; [exact Gd1|]. split.
              { exact (proj1 (block_good m b' Hm Hd Lr _ _ _ _ E2)). } { exact (okl_dt _ _ _ _ _ _ Ok). }
            * exact (IH l1 v1 c1 D1 c d o2 a a' s1 (sameb_trans _ _ _ Sb Sb1) Lr Ok E2 Gd1). }
      exact (Gen (x :: b') (Forall_cons _ Hx Hr) l vis cnt D cur dt out e e' s (sameb_refl l) L Ok Eb Gd). Qed.

(** a scope: a block from its beginning to the end of its objects' extent *)
Lemma scope_sim : forall P f b, (0 < f -> Forall (SimS P f) b) ->
  forall m l r vis cnt D cur dt curb dt1 b' cntb e e' s, Nat.divide 1000 m -> 0 < m -> low_l m b -> okl P b ([],dt) = Some (curb,dt1) ->
    b_block m b vis cnt = (b',cntb) -> Good m l r vis cnt D cur dt e e' s ->
    R2 (e1 <- execl P f b e ;; kill_decl e1 (length (decl e))) (e1' <- execl (map resolve_fn P) f b' e' ;; kill_decl e1' (length (decl e')))
       (fun e2 e2' s2 => Good m l r vis cnt D cur dt e2 e2' s2) s.
Proof. intros P f b Sm m l r vis cnt D cur dt curb dt1 b' cntb e e' s Hd Hm L Ok Eb ((En & Iv) & A & B & C).
  set (l0 := mkL vis cnt D [] []).
  assert (G0 : Good m l0 (l::r) vis cnt D [] dt e e' s).
  { split; [split|].
    - destruct En as [a a' n n' x y z]. constructor; auto; cbn [below below' l0 l_d l_d']; rewrite app_nil_r; assumption.
    - apply inv_push. exact Iv.
    - split; [intros y []|]. split; [intros y []|exact C]. }
  assert (Ln : length (decl e) = length (below (l::r))) by (rewrite (n_decl _ _ _ En); reflexivity).
  assert (Ln' : length (decl e') = length (below' (l::r))) by (rewrite (n_decl' _ _ _ En); reflexivity).
  rewrite Ln, Ln'.
  apply r2_bind with (Q := fun e1 e1' s1 => exists l1 vis2 cnt2 D2 cur2 dt2, sameb l0 l1 /\ Good m l1 (l::r) vis2 cnt2 D2 cur2 dt2 e1 e1' s1 /\ mono cnt2 cntb /\ incl dt2 dt1).
  { apply (list_sim P f b Sm m l0 (l::r) vis cnt D [] dt curb dt1 b' cntb e e' s Hd Hm L Ok Eb G0). reflexivity. }
  intros e1 e1' s1 (l1 & v2 & c2 & D2 & cu2 & d2 & (S1 & S2 & S3) & (Gd1 & _) & _) _.
  apply (r2_wk _ _ _ _ (fun a a' s2 => G m (l::r) (l_vis0 l1) (l_cnt0 l1) (l_D0 l1) a a' s2)); [exact (r2_kill_decl _ _ _ _ _ _ _ _ _ Gd1)|].
  intros a a' s2 H _. rewrite S1, S2, S3 in H. cbn [l0 l_vis0 l_cnt0 l_D0] in H. split; [exact H|]. split; [exact A|split; [exact B|exact C]]. Qed.

(* ---------- statements ---------- *)
Lemma post_leaf : forall (m0 m1:M env) m l r vis cnt D cur dt e e' s,
  Good m l r vis cnt D cur dt e e' s -> R2 m0 m1 (fun a a' s1 => G m (l::r) vis cnt D a a' s1) s -> R2 m0 m1 (Post m l r vis cnt cur dt) s.
Proof. intros m0 m1 m l r vis cnt D cur dt e e' s (_ & A) H. eapply r2_wk; [exact H|]. intros a a' s1 Q _. exists l, D. split; [apply sameb_refl|]. split; [exact Q|exact A]. Qed.

Lemma sim_decl : forall P f st m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s,
  match st with SObj _ _ | SDecl _ _ => True | _ => False end ->
  Nat.divide 1000 m -> low m st -> okst P st (cur,dt) = Some (cur1,dt1) -> b_stmt m st vis cnt = (out,vis1,cnt1) -> Good m l r vis cnt D cur dt e e' s ->
  R2 (exec_s P (S f) st e) (execl (map resolve_fn P) (S f) out e') (Post m l r vis1 cnt1 cur1 dt1) s.
Proof. intros P f st m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Sh Hd Lw Ok Eb Gd.
  pose proof (okst_names P st (cur,dt) _ Ok) as Nm. cbn [snd] in Nm.
  destruct Gd as ((En & Iv) & A & B & C). pose proof Iv as Iv0. destruct Iv0 as [Bs [Lv _]].
  assert (Hd0 : decl e = below r ++ l_d l) by exact (n_decl _ _ _ En). assert (Hd0' : decl e' = below' r ++ l_d' l) by exact (n_decl' _ _ _ En).
  assert (Fresh : forall v, smem v cur = false -> ~ In v dt -> ~ In v (names (l_d l)) /\ ~ In v D).
  { intros v Sc Nd. apply smem_nin in Sc. split; [|intro F; apply Nd; apply C; exact F]. intro F. destruct (A v F); contradiction. }
  unfold low in Lw.
  destruct st; try contradiction; clear Sh; cbn [okst fst snd st_names] in Ok, Nm; destruct (existsb (fun v0 => smem v0 dt) _) in Ok; try discriminate Ok; cbn [bmx] in Lw.
  - (* SObj *)
    destruct (smem v cur) eqn:Sc; [discriminate|]. injection Ok as <- <-. cbn [b_stmt] in Eb. rewrite bobj_eq in Eb. injection Eb as <- <- <-.
    destruct (Fresh v Sc (Nm v (or_introl eq_refl))) as [Nl Nv]. set (b := bnum m v (cnt_of cnt v)).
    apply r2_one. cbn [exec_s].
    apply r2_bind with (Q := fun i i' s1 => i = i' /\ has s1 i).
    { split; [reflexivity|]. split; [apply mon_mkobj|]. cbn [mkobj fst snd]. split; [reflexivity|]. unfold has. cbn [objt]. rewrite alook_aset, Nat.eqb_refl. discriminate. }
    intros i i' s1 [<- Hi] K1. apply r2_ret.
    set (l1 := mkL (l_vis0 l) (l_cnt0 l) (l_D0 l) (l_d l ++ [hidden_of e v]) (l_d' l ++ [hidden_of e' b])).
    exists l1, D. split; [repeat split|].
    assert (Iv1 : Inv m (l::r) vis cnt D (view_of e) (view_of e') s1) by (eapply inv_ext; [| |exact K1|exact Iv]; reflexivity).
    split; [split|].
    + destruct En as [a a' [n1 n2] [n1' n2'] x y z]. constructor; cbn [decl_obj decl eret ewhy ert]; auto.
      * cbn [below l1 l_d]. rewrite a, app_assoc. reflexivity.
      * cbn [below' l1 l_d']. rewrite a', app_assoc. reflexivity.
      * split; cbn [decl_obj ev eo]; [apply adel_nd; exact n1|apply aset_nd; exact n2].
      * split; cbn [decl_obj ev eo]; [apply adel_nd; exact n1'|apply aset_nd; exact n2'].
    + eapply inv_ext; [| |apply keepo_refl|].
      * intro y. symmetry. apply view_decl_obj. exact (n_nd _ _ _ En).
      * intro y. symmetry. apply view_decl_obj. exact (n_nd' _ _ _ En).
      * apply (inv_decl m l r vis cnt D _ _ _ v (hidden_of e v) (hidden_of e' b) (mkV true None (Some i) None (Some t) None) Hd Iv1); [lia|exact Nl|exact Nv| | |reflexivity|].
        { apply (records_hidden e _ _ _ Hd0 Nl). }
        { apply (records_hidden e' _ _ _ Hd0'). intro F. destruct (v_from _ _ _ _ _ Lv _ F) as (y & Iy & Ny & Ey).
          apply (fresh_bnum _ _ _ _ _ _ _ v y Hd Bs); [lia|left; apply (v_dom _ _ _ _ _ Lv y Iy)|intros ->; contradiction|exact Ey]. }
        { intros o Ho. cbn [vo] in Ho. injection Ho as <-. exact Hi. }
    + cbn [l1 l_d]. rewrite names_app. cbn [names map hidden_of dn]. split; [|split; [|exact C]].
      * intros y Hy. apply in_snoc in Hy as [Hy| ->]; [destruct (A y Hy); [left; right; assumption|right; assumption]|left; left; reflexivity].
      * intros y [<-|Hy]; [split; [apply in_snoc; right; reflexivity|exact Nv]|]. destruct (B y Hy) as [B1 B2]. split; [apply in_snoc; left; exact B1|exact B2].
  - (* SDecl *)
    destruct (smem v cur) eqn:Sc; [discriminate|]. injection Ok as <- <-. cbn [b_stmt] in Eb. rewrite bobj_eq in Eb. injection Eb as <- <- <-.
    destruct (Fresh v Sc (Nm v (or_introl eq_refl))) as [Nl Nv]. set (b := bnum m v (cnt_of cnt v)).
    apply r2_one. cbn [exec_s]. apply r2_ret.
    set (l1 := mkL (l_vis0 l) (l_cnt0 l) (l_D0 l) (l_d l ++ [hidden_of e v]) (l_d' l ++ [hidden_of e' b])).
    exists l1, D. split; [repeat split|]. split; [split|].
    + destruct En as [a a' [n1 n2] [n1' n2'] x y z]. constructor; cbn [decl_var decl eret ewhy ert]; auto.
      * cbn [below l1 l_d]. rewrite a, app_assoc. reflexivity.
      * cbn [below' l1 l_d']. rewrite a', app_assoc. reflexivity.
      * split; cbn [decl_var ev eo]; apply adel_nd; assumption.
      * split; cbn [decl_var ev eo]; apply adel_nd; assumption.
    + eapply inv_ext; [| |apply keepo_refl|].
      * intro y. symmetry. apply view_decl_var. exact (n_nd _ _ _ En).
      * intro y. symmetry. apply view_decl_var. exact (n_nd' _ _ _ En).
      * apply (inv_decl m l r vis cnt D _ _ _ v (hidden_of e v) (hidden_of e' b) (mkV true None None (Some (res_ty t)) None (match t with TSt _ => Some t | _ => None end)) Hd Iv); [lia|exact Nl|exact Nv| | |reflexivity|].
        { apply (records_hidden e _ _ _ Hd0 Nl). }
        { apply (records_hidden e' _ _ _ Hd0'). intro F. destruct (v_from _ _ _ _ _ Lv _ F) as (y & Iy & Ny & Ey).
          apply (fresh_bnum _ _ _ _ _ _ _ v y Hd Bs); [lia|left; apply (v_dom _ _ _ _ _ Lv y Iy)|intros ->; contradiction|exact Ey]. }
        { intros o Ho. discriminate Ho. }
    + cbn [l1 l_d]. rewrite names_app. cbn [names map hidden_of dn]. split; [|split; [|exact C]].
      * intros y Hy. apply in_snoc in Hy as [Hy| ->]; [destruct (A y Hy); [left; right; assumption|right; assumption]|left; left; reflexivity].
      * intros y [<-|Hy]; [split; [apply in_snoc; right; reflexivity|exact Nv]|]. destruct (B y Hy) as [B1 B2]. split; [apply in_snoc; left; exact B1|exact B2].
Qed.

(* ---------- the leaf statements ---------- *)
Lemma r2_dead : forall A (Q:A -> A -> st -> Prop) s, R2 deadderef deadderef Q s.
Proof. intros A Q s. split; [reflexivity|]. split; [apply mon_deadderef|exact Logic.I]. Qed.
End WithTable.
Ltac mon := repeat first [ apply mon_bind; [|intro] | apply mon_ret | apply mon_abort | apply mon_mget | apply mon_tick | apply mon_newlease | apply mon_getobj
  | apply mon_freshM | apply mon_mkobj | apply mon_add_write | apply mon_add_use | apply mon_store_cell | apply mon_del_cell | apply mon_kill | apply mon_bump | apply mon_deadderef ].
Ltac same := apply r2_same; [solve [mon]|intros ? ? ?].
Section WithTable.
Context {TB:Table}.
Lemma sim_leaf : forall P f st m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s,
  match st with SObj _ _ | SDecl _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ => False | _ => True end ->
  Nat.divide 1000 m -> low m st -> okst P st (cur,dt) = Some (cur1,dt1) -> b_stmt m st vis cnt = (out,vis1,cnt1) -> Good m l r vis cnt D cur dt e e' s ->
  R2 (exec_s P (S f) st e) (execl (map resolve_fn P) (S f) out e') (Post m l r vis1 cnt1 cur1 dt1) s.
Proof. intros P f st m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Sh Hd Lw Ok Eb Gd.
  pose proof (okst_names P st (cur,dt) _ Ok) as Nm. cbn [snd] in Nm.
  assert (Al : forall y, In y (st_names st) -> ok m D y).
  { intros y Hy. split; [exact (st_legit m st Lw y Hy)|]. intro F. destruct Gd as (_ & _ & _ & C). apply (Nm y Hy). apply C. exact F. }
  destruct st; try contradiction; clear Sh; cbn [okst fst snd] in Ok; destruct (existsb _ _) in Ok; try discriminate Ok; injection Ok as <- <-;
    cbn [b_stmt] in Eb; injection Eb as <- <- <-; apply r2_one; apply (post_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ Gd); destruct Gd as (H & _); cbn [exec_s st_names] in Al |- *.
  - (* SSetk *)
    assert (O : okpl m D p) by (apply (okpl_names m D p); intros y Hy; apply Al; cbn [st_names]; repeat (apply in_or_app); first [exact Hy|right; exact Hy|idtac]).
    apply r2_bind with (Q := fun a a' _ => a = a'); [apply (r2_res _ _ _ _ _ _ _ _ _ Hd H O)|]. intros a a' s1 <- K1. same. same. apply r2_ret. eapply g_keep; [|exact H]. eauto using keepo_trans.
  - (* SRead *)
    assert (O : okpl m D p) by (apply (okpl_names m D p); intros y Hy; apply Al; cbn [st_names]; repeat (apply in_or_app); first [exact Hy|right; exact Hy|idtac]).
    apply r2_bind with (Q := fun a a' _ => a = a'); [apply (r2_res _ _ _ _ _ _ _ _ _ Hd H O)|]. intros a a' s1 <- K1. apply r2_ret. eapply g_keep; eauto.
  - (* SRef *)
    assert (O : okpl m D p) by (apply (okpl_names m D p); intros y Hy; apply Al; cbn [st_names]; right; first [exact Hy|apply in_or_app; left; exact Hy]). assert (Ov : ok m D v) by (apply Al; left; reflexivity).
    apply r2_bind with (Q := fun a a' _ => a = a'); [apply (r2_res _ _ _ _ _ _ _ _ _ Hd H O)|]. intros a a' s1 <- K1. apply r2_same; [apply mon_getobj|intros ob s2 K2].
    destruct (negb (alive ob)); [apply r2_dead|].
    apply r2_same; [destruct k; mon|intros lam s3 K3]. apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto using keepo_trans|exact Ov].
  - (* SCopy *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). assert (Ow : ok m D w) by (apply Al; right; left; reflexivity).
    assert (T : vtk e v = vtk e' (buse vis v)). { destruct (rel6 _ _ _ _ _ _ _ _ _ H Ov) as (_ & _ & _ & T & _). unfold vtk. rewrite T. reflexivity. }
    rewrite <- T. apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ G m (l::r) vis cnt D (snd a) (snd a') s1); [apply r2_rdt; assumption|].
    intros a a' s1 [E H1] _. rewrite <- E. apply r2_define; assumption.
  - (* SLoad *)
    assert (O : okpl m D p) by (apply (okpl_names m D p); intros y Hy; apply Al; cbn [st_names]; right; first [exact Hy|apply in_or_app; left; exact Hy]). assert (Ov : ok m D v) by (apply Al; left; reflexivity).
    assert (T : vtk e v = vtk e' (buse vis v)). { destruct (rel6 _ _ _ _ _ _ _ _ _ H Ov) as (_ & _ & _ & T & _). unfold vtk. rewrite T. reflexivity. }
    apply r2_bind with (Q := fun a a' _ => a = a'); [apply (r2_res _ _ _ _ _ _ _ _ _ Hd H O)|]. intros a a' s1 <- K1. apply r2_same; [apply mon_getobj|intros ob s2 K2].
    destruct (negb (alive ob)); [apply r2_dead|].
    destruct (plook (cells ob) (snd (fst (fst a)))) as [[|k0 l0 lam f0]|]; try apply r2_abort.
    apply r2_same; [apply mon_tick|intros t s3 K3]. rewrite <- T.
    apply r2_same; [destruct (conv (vtk e v) (VRef k0 l0 lam f0)) as [|[] ? ? ?]; destruct (xfer (vtk e v) (VRef k0 l0 lam f0)); mon|intros cell s5 K5].
    apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto 8 using keepo_trans|exact Ov].
  - (* SStore *)
    assert (O : okpl m D p) by (apply (okpl_names m D p); intros y Hy; apply Al; cbn [st_names]; right; first [exact Hy|apply in_or_app; left; exact Hy]). assert (Ow : ok m D w) by (apply Al; left; reflexivity).
    rewrite <- (ptk_rel _ _ _ _ _ _ _ _ _ Hd H O).
    apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ G m (l::r) vis cnt D (snd a) (snd a') s1); [apply r2_rdt; assumption|].
    intros a a' s1 [E H1] _. apply r2_bind with (Q := fun x x' _ => x = x'); [apply (r2_res _ _ _ _ _ _ _ _ _ Hd H1 O)|]. intros x x' s2 <- K2. same. same. rewrite <- E. same.
    apply r2_ret. eapply g_keep; [|exact H1]. eauto using keepo_trans.
  - (* SGst *)
    assert (Ow : ok m D w) by (apply Al; left; reflexivity).
    apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ G m (l::r) vis cnt D (snd a) (snd a') s1); [apply r2_rdt; assumption|].
    intros a a' s1 [E H1] _. same. same. same. rewrite <- E. same. apply r2_ret. eapply g_keep; [|exact H1]. eauto using keepo_trans.
  - (* SGld *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). apply r2_same; [apply mon_mget|intros sg s1 K1]. apply r2_same; [apply mon_getobj|intros ob s2 K2].
    destruct (negb (alive ob)); [apply r2_dead|].
    destruct (plook (cells ob) []) as [[|k0 l0 lam f0]|]; try apply r2_abort.
    apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto using keepo_trans|exact Ov].
  - (* SLit *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). same. apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto using keepo_trans|exact Ov].
  - (* SUnm *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). assert (Ow : ok m D w) by (apply Al; right; left; reflexivity).
    apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ G m (l::r) vis cnt D (snd a) (snd a') s1); [apply r2_rd; assumption|].
    intros a a' s1 [E H1] _. rewrite <- E. apply r2_same; [apply mon_any_place|intros pl0 s2 K2]. same.
    apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s1); eauto using keepo_trans.
  - (* SRaw *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). apply r2_same; [apply mon_choose_any|intros ty0 s2 K2]. same. apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto using keepo_trans|exact Ov].
  - (* SMng *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). assert (Or : ok m D r0) by (apply Al; right; left; reflexivity).
    destruct (rel6 _ _ _ _ _ _ _ _ _ H Or) as (_ & Q & _ & T & _). rewrite <- Q. destruct (alook (ev e) r0) as [[|k0 l0 lam f0]|]; try apply r2_abort.
    assert (Vq : forall s0 l1, vouches e' (buse vis r0) s0 l1 = vouches e r0 s0 l1) by (intros; unfold vouches; rewrite T; reflexivity).
    apply r2_same; [apply mon_getobj|intros ob s1 K1]. apply r2_same; [match goal with |- Mon (if ?c then _ else _) => destruct c end; [apply mon_set_prem|apply mon_ret]|intros ? s2 K2].
    apply r2_same; [apply mon_mget|intros sg s6 K6]. rewrite ?Vq.
    apply r2_same; [destruct k; try apply mon_ret; match goal with |- Mon (if ?c then _ else _) => destruct c end;
                    first [apply mon_ret|apply mon_bind; [apply mon_set_prem|intro; apply mon_abort]]|intros ? s7 K7].
    same. same. apply r2_same; [destruct k; mon|intros lam1 s5 K5].
    apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto 12 using keepo_trans|exact Ov].
  - (* SAcc *)
    assert (O : okpl m D p) by (apply (okpl_names m D p); intros y Hy; apply Al; cbn [st_names]; repeat (apply in_or_app); first [exact Hy|right; exact Hy|idtac]).
    apply r2_bind with (Q := fun a a' _ => a = a'); [apply (r2_res _ _ _ _ _ _ _ _ _ Hd H O)|]. intros a a' s1 <- K1.
    match goal with x : Syntax.amode |- _ => destruct x end.
    + apply r2_ret. eapply g_keep; eauto.
    + same. same. apply r2_ret. eapply g_keep; [|exact H]. eauto using keepo_trans.
    + same. same. apply r2_ret. eapply g_keep; [|exact H]. eauto using keepo_trans.
  - (* SRet *)
    assert (Ov : forall a, In a vs -> ok m D a) by (intros a Ha; apply Al; exact Ha).
    apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ G m (l::r) vis cnt D (snd a) (snd a') s1); [apply r2_rdrets; assumption|].
    intros a a' s1 [E [En H1]] _. apply r2_ret. split.
    + destruct En as [x y n n' z1 z2 z3]. constructor; cbn [decl eret ewhy ert]; auto. rewrite E. reflexivity.
    + eapply inv_ext; [| |apply keepo_refl|exact H1]; reflexivity.
  - (* SRSet *)
    assert (Or : ok m D r0) by (apply Al; left; reflexivity). destruct (rel6 _ _ _ _ _ _ _ _ _ H Or) as (_ & Q & _).
    assert (Qb : raw_base e' (buse vis r0) = raw_base e r0) by (unfold raw_base; rewrite Q; reflexivity). rewrite Qb.
    apply r2_same; [unfold raw_loc_; destruct (raw_base e r0); [apply mon_bind; [apply mon_elems|intro; apply mon_ret]|apply mon_abort]|intros lc s1 K1].
    apply r2_same; [apply mon_getobj|intros ob s2 K2].
    destruct (alive ob && negb (hits_ref (fst lc) (cells ob) (snd lc))); [apply r2_ret; eapply g_keep; [|exact H]; eauto using keepo_trans|].
    apply r2_same; [apply mon_set_prem|intros ? s3 K3; apply r2_abort].
  - (* SRPut *)
    assert (Or : ok m D r0) by (apply Al; left; reflexivity). assert (Ow : ok m D w) by (apply Al; right; left; reflexivity).
    destruct (rel6 _ _ _ _ _ _ _ _ _ H Or) as (_ & Q & _ & T & _).
    assert (Qb : raw_base e' (buse vis r0) = raw_base e r0) by (unfold raw_base; rewrite Q; reflexivity). rewrite Qb.
    assert (Ty : forall q0, raw_ty e' (buse vis r0) q0 = raw_ty e r0 q0) by (intro; unfold raw_ty; rewrite <- T; reflexivity).
    assert (Tk : forall q0, raw_tk e' (buse vis r0) q0 = raw_tk e r0 q0) by (intro; unfold raw_tk; rewrite Ty; reflexivity). rewrite ?Ty, ?Tk.
    apply r2_same; [unfold raw_loc_; destruct (raw_base e r0); [apply mon_bind; [apply mon_elems|intro; apply mon_ret]|apply mon_abort]|intros lc s1 K1].
    assert (H1 : G m (l::r) vis cnt D e e' s1) by (eapply g_keep; [|exact H]; eauto using keepo_trans).
    apply r2_bind with (Q := fun a a' s2 => fst a = fst a' /\ G m (l::r) vis cnt D (snd a) (snd a') s2); [apply r2_rdt; assumption|].
    intros a a' s2 [E H2] _. apply r2_same; [apply mon_getobj|intros ob s3 K3]. apply r2_same; [apply mon_mget|intros sg s4 K4].
    destruct (alive ob && typed_cell sg lc (raw_ty e r0 q) && Trace.viewfree (snd lc)); [|apply r2_same; [apply mon_set_prem|intros ? s5 K5; apply r2_abort]].
    apply r2_same; [apply mon_freshM|intros m0 s5 K5]. rewrite <- E. apply r2_same; [apply mon_store_cell|intros ? s6 K6].
    apply r2_ret. eapply g_keep; [|exact H2]. eauto 8 using keepo_trans.
  - (* SRTake *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). assert (Or : ok m D r0) by (apply Al; right; left; reflexivity).
    destruct (rel6 _ _ _ _ _ _ _ _ _ H Or) as (_ & Q & _). destruct (rel6 _ _ _ _ _ _ _ _ _ H Ov) as (_ & _ & _ & T & _).
    assert (Qb : raw_base e' (buse vis r0) = raw_base e r0) by (unfold raw_base; rewrite Q; reflexivity). rewrite Qb.
    assert (Vq : forall s0 l1, vouches e' (buse vis v) s0 l1 = vouches e v s0 l1) by (intros; unfold vouches; rewrite T; reflexivity).
    apply r2_same; [unfold raw_loc_; destruct (raw_base e r0); [apply mon_bind; [apply mon_elems|intro; apply mon_ret]|apply mon_abort]|intros lc s1 K1].
    apply r2_same; [apply mon_getobj|intros ob s2 K2].
    destruct (negb (alive ob)); [apply r2_same; [apply mon_set_prem|intros ? s3 K3; apply r2_abort]|].
    destruct (plook (cells ob) (snd lc)) as [[|k0 cl lam cf]|]; try apply r2_abort.
    destruct (match k0 with KR => true | _ => false end); [apply r2_abort|].
    apply r2_same; [apply mon_getobj|intros ob2 s3 K3].
    apply r2_same; [match goal with |- Mon (if ?c then _ else _) => destruct c end; [apply mon_set_prem|apply mon_ret]|intros ? s4 K4].
    apply r2_same; [apply mon_mget|intros sg s5 K5]. rewrite ?Vq.
    apply r2_same; [match goal with |- Mon (if ?c then _ else _) => destruct c end; [apply mon_ret|apply mon_bind; [apply mon_set_prem|intro; apply mon_abort]]|intros ? s6 K6].
    same. same. apply (r2_end_define _ _ _ _ _ _ _ _ _ _ s); [exact H|eauto 12 using keepo_trans|exact Ov].
  - (* SKill *)
    assert (Ov : ok m D v) by (apply Al; left; reflexivity). destruct (rel6 _ _ _ _ _ _ _ _ _ H Ov) as (_ & Q & _). rewrite <- Q.
    destruct (alook (ev e) v); apply r2_ret; [apply g_set; assumption|exact H].
  - (* SExit *)
    match goal with |- context [Nat.eqb ?x never_lab] => destruct (Nat.eqb x never_lab) end; [apply r2_abort|]. destruct H as [En H1]. apply r2_ret. split; [|eapply inv_ext; [| |apply keepo_refl|exact H1]; reflexivity].
    destruct En as [x y n n' z1 z2 z3]. constructor; cbn [decl ewhy ert]; auto.
Qed.

(* ---------- compound statements ---------- *)
Lemma post_scope : forall m l r vis cnt cnt' D cur dt dt' e e' s, mono cnt cnt' -> incl dt dt' -> Good m l r vis cnt D cur dt e e' s -> Post m l r vis cnt' cur dt' e e' s.
Proof. intros. exists l, D. split; [apply sameb_refl|]. eapply good_weaken; eauto. Qed.
Lemma sim_blk : forall P f b, (0 < f -> Forall (SimS P f) b) -> SimS P (S f) (SBlk b).
Proof. intros P f b Sm m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Hd Hm Lw Ok Eb Gd.
  cbn [okst st_names existsb fst snd] in Ok. fold (okl P) in Ok. destruct (okl P b ([],dt)) as [[c1 d1]|] eqn:E1; [|discriminate]. injection Ok as <- <-.
  rewrite b_blk in Eb. destruct (b_block m b vis cnt) as [b' c2] eqn:E2. injection Eb as <- <- <-. apply r2_one. rewrite !exec_blk.
  eapply r2_wk; [apply (scope_sim P f b Sm m l r vis cnt D cur dt c1 d1 b' c2 e e' s Hd Hm (low_blk _ _ Hm Lw) E1 E2 Gd)|].
  intros a a' s1 H _. apply (post_scope _ _ _ _ cnt _ D _ dt); [|exact (okl_dt _ _ _ _ _ _ E1)|exact H].
  exact (proj1 (block_good m b Hm Hd (low_blk _ _ Hm Lw) _ _ _ _ E2)). Qed.
Lemma sim_if : forall P f a b, (0 < f -> Forall (SimS P f) a) -> (0 < f -> Forall (SimS P f) b) -> SimS P (S f) (SIf a b).
Proof. intros P f a b Sa Sb m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Hd Hm Lw Ok Eb Gd.
  cbn [okst st_names existsb fst snd] in Ok. fold (okl P) in Ok. destruct (okl P a ([],dt)) as [[c1 d1]|] eqn:E1; [|discriminate].
  destruct (okl P b ([],d1)) as [[c2 d2]|] eqn:E2; [|discriminate]. injection Ok as <- <-.
  rewrite b_if in Eb. destruct (b_block m a vis cnt) as [a' n1] eqn:B1. destruct (b_block m b vis n1) as [b' n2] eqn:B2. injection Eb as <- <- <-.
  destruct (low_if _ _ _ Hm Lw) as [La Lb].
  pose proof (proj1 (block_good m a Hm Hd La _ _ _ _ B1)) as M1. pose proof (proj1 (block_good m b Hm Hd Lb _ _ _ _ B2)) as M2.
  pose proof (okl_dt _ _ _ _ _ _ E1) as I1. pose proof (okl_dt _ _ _ _ _ _ E2) as I2.
  apply r2_one. rewrite !exec_if. apply r2_same; [apply mon_choose|intros c s1 K1]. apply (good_keep _ _ _ _ _ _ _ _ _ _ _ _ K1) in Gd.
  destruct (Nat.eqb c 0).
  - eapply r2_wk; [apply (scope_sim P f a Sa m l r vis cnt D cur dt c1 d1 a' n1 e e' s1 Hd Hm La E1 B1 Gd)|].
    intros x x' s2 H _. apply (post_scope _ _ _ _ cnt _ D _ dt); [exact (mono_trans _ _ _ M1 M2)|exact (incl_tran I1 I2)|exact H].
  - assert (Gd1 : Good m l r vis n1 D cur d1 e e' s1) by exact (good_weaken _ _ _ _ _ _ _ _ _ _ _ _ _ M1 I1 Gd).
    eapply r2_wk; [apply (scope_sim P f b Sb m l r vis n1 D cur d1 c2 d2 b' n2 e e' s1 Hd Hm Lb E2 B2 Gd1)|].
    intros x x' s2 H _. apply (post_scope _ _ _ _ n1 _ D _ d1); [exact M2|exact I2|exact H]. Qed.
Lemma sim_loop : forall P f b, (forall f0, f = S f0 -> (0 < f0 -> Forall (SimS P f0) b) /\ SimS P f (SLoop b)) -> SimS P (S f) (SLoop b).
Proof. intros P f b Sm m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Hd Hm Lw Ok Eb Gd.
  pose proof Ok as Ok0. pose proof Eb as Eb0.
  cbn [okst st_names existsb fst snd] in Ok. fold (okl P) in Ok. destruct (okl P b ([],dt)) as [[c1 d1]|] eqn:E1; [|discriminate]. injection Ok as <- <-.
  rewrite b_loop in Eb. destruct (b_block m b vis cnt) as [b' n1] eqn:B1. injection Eb as <- <- <-.
  pose proof (low_loop _ _ Hm Lw) as Lb. pose proof (proj1 (block_good m b Hm Hd Lb _ _ _ _ B1)) as M1. pose proof (okl_dt _ _ _ _ _ _ E1) as I1.
  apply r2_one. rewrite !exec_loop. apply r2_same; [apply mon_choose|intros c s1 K1]. apply (good_keep _ _ _ _ _ _ _ _ _ _ _ _ K1) in Gd.
  destruct (Nat.eqb c 1); [|apply r2_ret; exact (post_scope _ _ _ _ _ _ _ _ _ _ _ _ _ M1 I1 Gd)].
  destruct f as [|f0]; [apply r2_abort|]. destruct (Sm f0 eq_refl) as [Sb Sl]. rewrite !exec_blk.
  apply r2_bind with (Q := fun x x' s2 => Good m l r vis cnt D cur dt x x' s2).
  { exact (scope_sim P f0 b Sb m l r vis cnt D cur dt c1 d1 b' n1 e e' s1 Hd Hm Lb E1 B1 Gd). }
  intros x x' s2 H _.
  assert (Er : retstop (SBlk b') x' = retstop (SBlk b) x). { destruct H as ((En & _) & _). unfold retstop. rewrite (n_eret _ _ _ En). reflexivity. }
  rewrite Er. destruct (retstop (SBlk b) x); [apply r2_ret; exact (post_scope _ _ _ _ _ _ _ _ _ _ _ _ _ M1 I1 H)|].
  pose proof (Sl m l r vis cnt D cur dt cur d1 [SLoop b'] vis n1 x x' s2 Hd Hm Lw Ok0 Eb0 H) as R.
  destruct R as (A & B & C). rewrite execl_one in A, C. split; [exact A|]. split; [exact B|exact C]. Qed.

Lemma good_label : forall k m l r vis cnt D cur dt e e' s, Good m l r vis cnt D cur dt e e' s -> Good m l r vis cnt D cur dt (at_label k e) (at_label k e') s.
Proof. intros k m l r vis cnt D cur dt e e' s [[En H1] K]. split; [|exact K]. split; [|eapply inv_ext; [| |apply keepo_refl|exact H1]; reflexivity].
  destruct En as [x y [n1 n2] [n1' n2'] z1 z2]. constructor; cbn [at_label decl ewhy ert]; auto; try (split; assumption). rewrite z1. reflexivity. Qed.
Lemma sim_lab : forall P f k b, (forall f0, f = S f0 -> SimS P f (SBlk b)) -> SimS P (S f) (SLab k b).
Proof. intros P f k b Sm m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Hd Hm Lw Ok Eb Gd.
  change (b_stmt m (SLab k b) vis cnt) with (let '(b', c) := b_block m b vis cnt in ([SLab k b'], vis, c)) in Eb.
  destruct (b_block m b vis cnt) as [b' c2] eqn:E2. injection Eb as <- <- <-. apply r2_one.
  change (R2 (e1 <- exec_s P f (SBlk b) e ;; mret (at_label k e1)) (e1 <- exec_s (map resolve_fn P) f (SBlk b') e' ;; mret (at_label k e1)) (Post m l r vis c2 cur1 dt1) s).
  destruct f as [|f0]; [apply r2_abort|].
  assert (Eb : b_stmt m (SBlk b) vis cnt = ([SBlk b'], vis, c2)) by (rewrite b_blk, E2; reflexivity).
  pose proof (Sm f0 eq_refl m l r vis cnt D cur dt cur1 dt1 _ _ _ e e' s Hd Hm Lw Ok Eb Gd) as (A & B & C). rewrite execl_one in A, C.
  apply r2_bind with (Q := Post m l r vis c2 cur1 dt1); [split; [exact A|split; [exact B|exact C]]|].
  intros a a' s1 (l1 & D1 & Sb & Gd1) _. apply r2_ret. exists l1, D1. split; [exact Sb|]. apply good_label. exact Gd1. Qed.

(* ---------- invocations ---------- *)
Lemma sim_call : forall P f v g args, lowered P = true -> (forall callee, In callee P -> 0 < f -> Forall (SimS P f) (body callee)) -> SimS P (S f) (SCall v g args).
Proof. intros P f v g args Lo Sm m l r vis cnt D cur dt cur1 dt1 out vis1 cnt1 e e' s Hd Hm Lw Ok Eb Gd.
  pose proof (okst_names P (SCall v g args) (cur,dt) _ Ok) as Nm. cbn [snd] in Nm.
  assert (Al : forall y, In y (st_names (SCall v g args)) -> ok m D y).
  { intros y Hy. split; [exact (st_legit m _ Lw y Hy)|]. intro F. destruct Gd as (_ & _ & _ & C). apply (Nm y Hy). apply C. exact F. }
  assert (Aa : forall a, In a args -> ok m D a). { intros a Ha. apply Al. cbn [st_names]. apply in_or_app. right. exact Ha. }
  assert (Av : forall x, In x v -> ok m D x). { intros x Hx. apply Al. cbn [st_names]. apply in_or_app. left. exact Hx. }
  cbn [okst fst snd] in Ok. destruct (existsb _ _) in Ok; [discriminate|].
  assert (Q : cur1 = cur /\ dt1 = dt /\ (forall h, find_fn P g = Some h -> length args = length (params h))).
  { destruct (find_fn P g) as [h|]; [destruct (Nat.eqb (length args) (length (params h))) eqn:Ln; [|discriminate]|]; injection Ok as <- <-; (split; [reflexivity|split; [reflexivity|]]);
      intros h0 Hh; [injection Hh as <-; apply Nat.eqb_eq; exact Ln|discriminate]. }
  destruct Q as (-> & -> & Ar). clear Ok.
  set (v' := map (buse vis) v).
  assert (Eo : out = [SCall v' g (map (buse vis) args)] /\ vis1 = vis /\ cnt1 = cnt).
  { cbn [b_stmt] in Eb. injection Eb as <- <- <-; repeat split. }
  destruct Eo as (-> & -> & ->). clear Eb. apply r2_one. apply (post_leaf _ _ _ _ _ _ _ _ _ _ _ _ _ Gd). destruct Gd as (H & _).
  rewrite !exec_call, find_fn_res. destruct (find_fn P g) as [callee|] eqn:Fg; cbn [option_map]; [|apply r2_abort]. specialize (Ar callee eq_refl).
  assert (Ic : In callee P). { unfold find_fn in Fg. apply find_some in Fg. exact (proj1 Fg). }
  destruct (lowered_fn P callee Lo Ic) as (Nd & ccur & cdt & Okb).
  change (params (resolve_fn callee)) with (rparams callee). change (ret (resolve_fn callee)) with (ret callee). change (body (resolve_fn callee)) with (resolve_body callee).
  destruct (param_facts callee Nd) as (Er & _). set (m2 := bstride callee) in *. set (h := ren m2) in *.
  apply r2_bind with (Q := fun a a' s1 => fst a = fst a' /\ length (fst a) = length args /\ G m (l::r) vis cnt D (snd a) (snd a') s1).
  { apply r2_rdargs; [|exact Aa|exact H]. rewrite Er, map_map. reflexivity. }
  intros [vals e1] [vals' e1'] s1 (Ev & Ln & H1) _. cbn [fst snd] in Ev, Ln, H1 |- *. subst vals'. cbv zeta.
  assert (Lv : length vals = length (params callee)) by congruence.
  rewrite Er, combine_ren. fold h.
  assert (Bn : bind_params (map (hpv h) (combine (params callee) vals)) [] = rnm h (bind_params (combine (params callee) vals) [])).
  { apply (bind_ren h (map fst (params callee)) (combine (params callee) vals) []); [apply ren_inj|apply incl_nil_l|rewrite (keys_combine _ _ Lv); apply incl_refl]. }
  rewrite Bn. set (nv := bind_params (combine (params callee) vals) []).
  assert (Kv : map fst nv = map fst (params callee)).
  { unfold nv. rewrite bind_keys; cbn [map app]; rewrite (keys_combine _ _ Lv); [reflexivity|exact Nd]. }
  assert (F : G m2 [lvl0 callee] (pvis callee) (pcnt callee) [] (mkEnv nv [] [] None (frame_ti P callee) (ret callee))
                (mkEnv (rnm h nv) [] [] None (frame_ti (map resolve_fn P) (resolve_fn callee)) (ret callee)) s1) by exact (frame_good P callee nv s1 Nd Kv).
  destruct (resolve_facts callee) as (cout & c' & Eb' & Eo' & _). fold m2 in Eb'. rewrite <- Eo' in Eb'.
  assert (Gd0 : Good m2 (lvl0 callee) [] (pvis callee) (pcnt callee) [] [] [] (mkEnv nv [] [] None (frame_ti P callee) (ret callee))
                  (mkEnv (rnm h nv) [] [] None (frame_ti (map resolve_fn P) (resolve_fn callee)) (ret callee)) s1).
  { split; [exact F|]. split; [intros y []|]. split; [intros y []|apply incl_refl]. }
  apply r2_bind with (Q := fun x x' s7 => exists l1 vis2 cnt2 D2 cur2 dt2, sameb (lvl0 callee) l1 /\ Good m2 l1 [] vis2 cnt2 D2 cur2 dt2 x x' s7 /\ mono cnt2 c' /\ incl dt2 cdt).
  { exact (list_sim P f (body callee) (Sm callee Ic) m2 (lvl0 callee) [] (pvis callee) (pcnt callee) [] [] [] ccur cdt (resolve_body callee) c' _ _ s1
             (bstride_div callee) (bstride_pos callee) (body_low callee) Okb Eb' Gd0 (fun _ => eq_refl)). }
  intros ne ne' s7 (l1 & v2 & c2 & D2 & cu2 & d2 & _ & (Gn & _) & _) K7. cbv beta.
  apply r2_bind with (Q := fun _ _ _ => True).
  { apply (r2_exit m2 l1 v2 c2 D2). exact Gn. }
  intros [] [] s12 _ K12.
  assert (Ge : G m (l::r) vis cnt D e1 e1' s12). { eapply g_keep; [|exact H1]. eauto 20 using keepo_trans. }
  destruct Gn as [En _].
  unfold v'. destruct v as [|x xr]; [apply r2_ret; exact Ge|]. cbn [map].
  replace (eret ne') with (eret ne) by (unfold eret; rewrite (n_eret _ _ _ En); reflexivity). destruct (eret ne) as [rv|]; [|apply r2_abort].
  apply (r2_recvs m (l::r) vis cnt D (x::xr) rv e1 e1' s12 Av Ge).
Qed.

(* ---------- all statements ---------- *)
Theorem sim : forall P, lowered P = true -> forall fu st, 0 < fu -> SimS P fu st.
Proof. intros P Lo fu. induction fu as [fu IH] using lt_wf_ind. intros st Hf. destruct fu as [|f]; [lia|].
  assert (El : forall b, 0 < f -> Forall (SimS P f) b) by (intros b Pf; apply Forall_forall; intros x _; apply IH; [lia|exact Pf]).
  assert (Leaf : match st with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ => True | _ => SimS P (S f) st end).
  { destruct st; try exact Logic.I; intros m0 l0 r1 vis0 cnt0 D0 cur0 dt0 cur2 dt2 out0 vis2 cnt2 e0 e0' sg Hd Hm Lw Ok Eb Gd;
      match type of Ok with okst _ ?x _ = _ =>
        first [ exact (sim_decl P f x m0 l0 r1 vis0 cnt0 D0 cur0 dt0 cur2 dt2 out0 vis2 cnt2 e0 e0' sg Logic.I Hd Lw Ok Eb Gd)
              | exact (sim_leaf P f x m0 l0 r1 vis0 cnt0 D0 cur0 dt0 cur2 dt2 out0 vis2 cnt2 e0 e0' sg Logic.I Hd Lw Ok Eb Gd) ] end. }
  destruct st; try exact Leaf.
  - apply sim_if; apply El.
  - apply sim_loop. intros f0 ->. split; [intros P0; apply Forall_forall; intros x _; apply IH; [lia|exact P0]|apply IH; lia].
  - apply sim_blk. apply El.
  - apply sim_call; [exact Lo|]. intros callee _. apply El.
  - apply sim_lab. intros f0 ->. apply IH; lia. Qed.

(* ---------- the bridge theorem ---------- *)
Lemma snum_res : forall P, snum_prog (map resolve_fn P) = snum_prog P.
Proof. intro P. unfold snum_prog. induction P as [|g r IH]; [reflexivity|]. cbn [map fold_right]. rewrite IH.
  change (resolve_body (resolve_fn g)) with (resolve_body (resolve_fn g)). rewrite (proj1 (resolve_body_idem g)). reflexivity. Qed.
Theorem bridge_run : bridge_run_stmt.
Proof. intros P entry fuel chs Lo. unfold run. rewrite find_fn_res, snum_res. destruct (find_fn P entry) as [g|] eqn:Fg; cbn [option_map]; [|split; reflexivity].
  assert (Ig : In g P). { unfold find_fn in Fg. apply find_some in Fg. exact (proj1 Fg). }
  change (body (resolve_fn g)) with (resolve_body g). destruct fuel as [|f]; [split; reflexivity|].
  destruct (lowered_fn P g Lo Ig) as (Nd & ccur & cdt & Okb). destruct (resolve_facts g) as (cout & c' & Eb & Eo & _). rewrite <- Eo in Eb.
  set (s0 := init_stn (snum_prog P) chs). set (nv := map (fun p : nat * ty => (fst p, VDead)) (params g)).
  assert (Kv : map fst nv = map fst (params g)) by (unfold nv; rewrite map_map; reflexivity).
  assert (E' : env_for (map resolve_fn P) (resolve_fn g) = mkEnv (rnm (ren (bstride g)) nv) [] [] None (frame_ti (map resolve_fn P) (resolve_fn g)) (ret g)).
  { unfold env_for. change (params (resolve_fn g)) with (rparams g). change (ret (resolve_fn g)) with (ret g). destruct (param_facts g Nd) as (Er & _).
    rewrite Er. unfold nv, rnm. rewrite !map_map. reflexivity. }
  change (env_for P g) with (mkEnv nv [] [] None (frame_ti P g) (ret g)). rewrite E'.
  assert (Gd : Good (bstride g) (lvl0 g) [] (pvis g) (pcnt g) [] [] [] (mkEnv nv [] [] None (frame_ti P g) (ret g))
                 (mkEnv (rnm (ren (bstride g)) nv) [] [] None (frame_ti (map resolve_fn P) (resolve_fn g)) (ret g)) s0).
  { split; [exact (frame_good P g nv s0 Nd Kv)|]. split; [intros y []|]. split; [intros y []|apply incl_refl]. }
  assert (Ok : okst P (SBlk (body g)) ([],[]) = Some ([],cdt)).
  { cbn [okst st_names existsb fst snd]. fold (okl P). rewrite Okb. reflexivity. }
  assert (Bb : b_stmt (bstride g) (SBlk (body g)) (pvis g) (pcnt g) = ([SBlk (resolve_body g)], pvis g, c')).
  { rewrite b_blk, Eb. reflexivity. }
  assert (Lw : low (bstride g) (SBlk (body g))).
  { unfold low. change (fold_right (fun s r => Nat.max (bmx s) r) 0 (body g) < bstride g). pose proof (bstride_big g). lia. }
  pose proof (sim P Lo (S f) (SBlk (body g)) (Nat.lt_0_succ f) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (bstride_div g) (bstride_pos g) Lw Ok Bb Gd) as (A & _ & C).
  rewrite execl_one in A, C. split; [symmetry; exact A|].
  destruct (fst (exec_s P (S f) (SBlk (body g)) _ s0)), (fst (exec_s (map resolve_fn P) (S f) (SBlk (resolve_body g)) _ s0)); try contradiction; split; intro; congruence. Qed.
(** what follows for the violation notions, without assumption *)
Theorem bridge_verdicts : forall P entry, lowered P = true ->
  (forall fuel chs, ViolX (map resolve_fn P) entry fuel chs <-> ViolX P entry fuel chs) /\
  (forall fuel chs, Dangling (map resolve_fn P) entry fuel chs <-> Dangling P entry fuel chs) /\
  (forall fuel chs, mng_alive (map resolve_fn P) entry fuel chs <-> mng_alive P entry fuel chs).
Proof. exact (bridge_viol bridge_run). Qed.
End WithTable.

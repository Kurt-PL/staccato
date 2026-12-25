(** TraceTests.v -- the boolean forms of [Trace.v] imply the hypotheses of the theorem (so a trace that passes the tests satisfies them),
    and instances: a trace that satisfies everything, traces that violate. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Trace TraceProof.
Import ListNotations.
Section WithTable.
Context {LY:Layout}.

Lemma eval_tokens : forall tr i sp p ds q ds', eval (st tr i) sp p ds = Some (q,ds') ->
  (forall z, In z ds -> z < i) -> forall z, In z ds' -> z < i.
Proof. induction sp as [|x sp IH]; intros p ds q ds' H A z Hz; cbn in H.
  - injection H as _ <-. auto.
  - destruct x.
    + eapply IH; eauto.
    + destruct (look (sm (st tr i)) p) as [t|] eqn:L; [|discriminate].
      eapply IH; [exact H| |exact Hz]. intros w [<-|W]; [|auto]. exact (proj1 (mem_tok _ _ _ _ L)). Qed.
Lemma derefs_bound : forall tr i l z, In z (derefs_l (st tr i) l) -> z < i.
Proof. intros tr i l z H. unfold derefs_l, evl in H. destruct (eval _ _ _ _) as [[q ds]|] eqn:E; [|contradiction].
  eapply eval_tokens; [exact E| |exact H]. intros w []. Qed.
Lemma via_bound : forall tr t u, In u (via tr t) -> u < t.
Proof. intros tr t u H. unfold via in H. destruct (lc tr t); [|contradiction]. eapply derefs_bound; eauto. Qed.
Lemma before_bound : forall tr n l i u, In u (before tr n l i) -> u < i.
Proof. intros tr. induction n as [|n IH]; intros l i u H; [destruct H|]. cbn [before] in H. destruct (on_own l); [|destruct H].
  destruct (look (sm (st tr i)) (fst l, [0])) as [v|] eqn:L; [|destruct H]. destruct (excl tr v); [|destruct H].
  assert (Lv : v < i) by exact (proj1 (mem_tok _ _ _ _ L)).
  destruct (nth_error tr (v - 2)) as [[]|]; try destruct H. apply in_app_or in H as [H|H]; [apply derefs_bound in H; lia|apply IH in H; lia]. Qed.
Lemma made_bound : forall tr t u, In u (made tr t) -> u < t.
Proof. intros tr t u H. unfold made in H. apply in_app_or in H as [H|H]; [exact (via_bound _ _ _ H)|]. destruct (lc tr t); [|destruct H]. exact (before_bound _ _ _ _ _ H). Qed.
Lemma made_out : forall tr t, length tr <= t -> made tr t = [].
Proof. intros tr t H. unfold made, via, lc. apply nth_error_None in H. rewrite H. reflexivity. Qed.
Lemma via_out : forall tr t, length tr <= t -> via tr t = [].
Proof. intros tr t H. unfold via, lc. apply nth_error_None in H. rewrite H. reflexivity. Qed.
Lemma anc_b_complete : forall tr a t, anc tr a t -> forall f, t <= f -> anc_b tr f a t = true.
Proof. induction 1 as [t|a t u I _ IH]; intros f Hf.
  - destruct f; cbn; rewrite Nat.eqb_refl; reflexivity.
  - pose proof (made_bound _ _ _ I) as B. destruct f as [|f]; [lia|]. cbn. apply orb_true_iff. right.
    apply existsb_exists. exists u. split; [exact I|]. apply IH. lia. Qed.
Lemma live_complete : forall tr X t i, live tr X t i -> live_b tr X t i = true.
Proof. intros tr X t i (j&u&A&B&C&D). unfold live_b. apply existsb_exists. exists j. split; [apply in_seq; lia|].
  apply existsb_exists. exists u. split; [apply in_or_app; exact C|].
  destruct (le_lt_dec (length tr) u) as [L|L].
  - inversion D; subst.
    + destruct (length tr); cbn; rewrite Nat.eqb_refl; reflexivity.
    + rewrite made_out in H by exact L. destruct H.
  - apply anc_b_complete; [exact D|lia]. Qed.

Lemma in_all : forall (tr:trace) i, i < length tr -> In i (all tr).
Proof. intros. apply in_seq. lia. Qed.
Lemma loci_bound : forall tr i l, In l (loci tr i) -> i < length tr.
Proof. intros tr i l H. apply nth_error_Some. unfold loci in H. destruct (nth_error tr i); [congruence|contradiction]. Qed.
Lemma nth_bound : forall (tr:trace) i e, nth_error tr i = Some e -> i < length tr.
Proof. intros. apply nth_error_Some. congruence. Qed.
Lemma look_in : forall m q y, look m q = Some y -> exists p, In (p,y) m /\ p = q.
Proof. induction m as [|[p t] r IH]; intros q y H; cbn in H; [discriminate|]. destruct (pleqb p q) eqn:E.
  - injection H as <-. apply pleqb_eq in E. exists p. split; [left; reflexivity|exact E].
  - destruct (IH _ _ H) as (p'&I&Q). exists p'. split; [right; exact I|exact Q]. Qed.

End WithTable.
Ltac allb H i := first [rewrite all_of_forall in H | rewrite forallb_forall in H]; specialize (H i).
Section WithTable.
Context {LY:Layout}.

Lemma Valid_ok : forall tr, Valid_b tr = true -> Valid tr.
Proof. intros tr H i l I. unfold Valid_b in H. allb H i. specialize (H (in_all _ _ (loci_bound _ _ _ I))).
  allb H l. specialize (H I). destruct (evl (st tr i) l); [discriminate|discriminate]. Qed.
Lemma T1_ok : forall tr, T1_b tr = true -> T1 tr.
Proof. intros tr H i src dst E y L. unfold T1_b in H. allb H i. specialize (H (in_all _ _ (nth_bound _ _ _ E))). rewrite E, L in H.
  apply negb_true_iff in H. exact H. Qed.
Lemma T2_ok : forall tr, T2_b tr = true -> T2 tr.
Proof. intros tr H i l I. unfold T2_b in H. allb H i. specialize (H (in_all _ _ (loci_bound _ _ _ I))). allb H l. exact (H I). Qed.
Lemma lc_len : forall tr t l, lc tr t = Some l -> t < length tr.
Proof. intros tr t l H. apply nth_error_Some. unfold lc in H. destruct (nth_error tr t); [congruence|discriminate]. Qed.
Lemma T3_ok : forall tr, T3_b tr = true -> T3 tr.
Proof. intros tr H t b L Xt B. destruct (lc tr t) as [l|] eqn:E; [|congruence]. unfold T3_b in H. allb H t.
  specialize (H (in_all _ _ (lc_len _ _ _ E))). rewrite E, B, Xt in H. exact H. Qed.
Lemma T4_ok : forall tr, T4_b tr = true -> T4 tr.
Proof. intros tr H i src dst E. unfold T4_b in H. allb H (EMove src dst). exact (H (nth_error_In _ _ E)). Qed.
Lemma storing_way_ok : forall tr ds, storing_way_b tr ds = true -> storing_way tr ds.
Proof. intros tr. induction ds as [|u r IH]; intros H; [exact I|]. cbn [storing_way_b] in H. apply andb_prop in H as [A B]. split; [exact A|].
  intros X. rewrite X in B. exact (IH B). Qed.
Lemma W_ok : forall tr, W_b tr = true -> W tr.
Proof. intros tr H i l k q ds A Wk E. unfold W_b in H. allb H i. specialize (H (in_all _ _ (acc_bound _ _ _ _ A))).
  allb H (l,k). specialize (H A). cbn [fst snd] in H. rewrite Wk, E in H. exact (storing_way_ok _ _ H). Qed.
Lemma D7_ok : forall tr X, D7_b tr X = true -> D7 tr X.
Proof. intros tr X H t i lt l k L Lt Lv A. unfold D7_b in H. allb H t. specialize (H (in_all _ _ (lc_len _ _ _ L))). rewrite L in H.
  allb H i. specialize (H (in_all _ _ (acc_bound _ _ _ _ A))). rewrite (proj2 (Nat.ltb_lt _ _) Lt), (live_complete _ _ _ _ Lv) in H.
  match type of H with (if ?c then _ else _) = true => destruct c eqn:E; [|discriminate H] end. rewrite all_of_forall in E. apply negb_true_iff. exact (E (l,k) A). Qed.
Lemma Hname_ok : forall tr X, Hname_b tr X = true -> Hname tr X.
Proof. intros tr X H w i l k Wd Xw N Lv A Ak Nm. unfold Hname_b in H. allb H w.
  assert (Lw : w < length tr). { apply nth_error_Some. unfold wild in Wd. destruct (nth_error tr w); [congruence|discriminate]. }
  specialize (H (in_all _ _ Lw)). rewrite Wd, Xw in H. cbn [negb] in H. allb H i. specialize (H (in_all _ _ (acc_bound _ _ _ _ A))).
  rewrite (proj2 (Nat.ltb_lt _ _) N), (live_complete _ _ _ _ Lv) in H. cbv zeta in H.
  match type of H with (if ?c then _ else _) = true => destruct c eqn:E; [|discriminate H] end. rewrite all_of_forall in E. specialize (E (l,k) A). cbn [fst snd] in E.
  rewrite Ak, Nm in E. apply negb_true_iff in E. exact E. Qed.
Lemma tok_len : forall tr t, tok tr t = true -> t < length tr.
Proof. intros tr t H. apply nth_error_Some. unfold tok in H. destruct (nth_error tr t); [congruence|discriminate]. Qed.
Lemma Hroot_ok : forall tr X, Hroot_b tr X = true -> Hroot tr X.
Proof. intros tr X H a b L Ta Tb Ba Bb Wd Xx Va Vb. unfold Hroot_b in H. allb H a. specialize (H (in_all _ _ (tok_len _ _ Ta))).
  allb H b. specialize (H (in_all _ _ (tok_len _ _ Tb))).
  change (if wild tr a then true else wild tr b) with (wild tr a || wild tr b) in H.
  rewrite (proj2 (Nat.ltb_lt _ _) L), Ta, Tb, Ba, Bb, Wd, Xx, (live_complete _ _ _ _ Va), (live_complete _ _ _ _ Vb) in H. cbn [isNone negb] in H.
  destruct (overlap (des tr a) (des tr b)); [discriminate H|reflexivity]. Qed.
Lemma Hlive_ok : forall tr X, Hlive_b tr X = true -> Hlive tr X.
Proof. intros tr X H w i Wd E Lv. unfold Hlive_b in H. allb H w.
  assert (Lw : w < length tr). { apply nth_error_Some. unfold wild in Wd. destruct (nth_error tr w); [discriminate|discriminate Wd]. }
  specialize (H (in_all _ _ Lw)). rewrite Wd in H. cbn [negb] in H. allb H i. specialize (H (in_all _ _ (nth_bound _ _ _ E))).
  rewrite E, Nat.eqb_refl, (live_complete _ _ _ _ Lv) in H. discriminate H. Qed.
(** the three conditions of honesty, by computation *)
Lemma honest_ok : forall tr X, Hname_b tr X = true -> Hlive_b tr X = true -> Hroot_b tr X = true -> Hname tr X /\ Hlive tr X /\ Hroot tr X.
Proof. intros tr X A B C. split; [apply Hname_ok, A|]. split; [apply Hlive_ok, B|apply Hroot_ok, C]. Qed.
Lemma T5_ok : forall tr, T5_b tr = true -> T5 tr.
Proof. intros tr H i l I. unfold T5_b in H. rewrite forallb_forall in H.
  assert (Li : i < length tr). { unfold loci in I. destruct (nth_error tr i) eqn:E; [|destruct I]. apply nth_error_Some. congruence. }
  specialize (H i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Li))). rewrite forallb_forall in H. exact (H l I). Qed.
Definition hyps_b (tr:trace) (X:uses) : bool :=
  Valid_b tr && T1_b tr && T2_b tr && T3_b tr && T4_b tr && T5_b tr && W_b tr && Hname_b tr X && Hroot_b tr X && D7_b tr X.
Theorem staccato_runs_b : forall tr X, hyps_b tr X = true -> Hvouch tr -> XOR tr X /\ S2 tr X.
Proof. intros tr X H HV. unfold hyps_b in H. repeat (apply andb_prop in H; destruct H as [H ?]).
  apply staccato_runs; auto using Valid_ok, T1_ok, T2_ok, T3_ok, T4_ok, T5_ok, W_ok, Hname_ok, Hroot_ok, D7_ok. Qed.

Lemma Hvouch_nowild : forall tr, forallb (fun w => negb (wild tr w)) (all tr) = true -> Hvouch tr.
Proof. intros tr H w i q y l k z ds W _ _ _ _ _ _ _ _. rewrite forallb_forall in H.
  assert (Lw : w < length tr). { apply nth_error_Some. unfold wild in W. destruct (nth_error tr w); [congruence|discriminate]. }
  specialize (H w (in_all _ _ Lw)). rewrite W in H. discriminate. Qed.

End WithTable.
#[local] Existing Instance no_layout.

(* ---------- instances ---------- *)
Definition x_ (o:nat) : locus := (o,[]).
Definition noX : uses := fun _ => [].
(** positive: y = `$ x1` stored in x0.0; h = `$ x0`; c = `&mut` of y's referent through h and y; then h's sibling `&` by name of x0.0
    (a read, allowed beside the exclusive y and h) *)
Definition good : trace :=
  [ EMake (0,[F 0]) (x_ 1) TX; EMake (x_ 2) (x_ 0) TX; EMake (x_ 3) (2,[Dr;F 0;Dr]) TM;
    EMake (x_ 4) (0,[F 0;Dr]) TS; ERead (3,[Dr]); ERead (4,[Dr]) ].
Example good_hyps : hyps_b good noX = true. Proof. vm_compute. reflexivity. Qed.
(** the conclusion says something here: y and c are live, one exclusive, both permit stores, referents overlap -- and c is made from y *)
Example good_nontrivial : live good noX 0 2 /\ live good noX 2 2 /\ xm good 0 2 = true /\ overlap (des good 0) (des good 2) = true /\ ch good 0 2.
Proof.
  assert (A : anc good 0 2) by (apply anc_via with 0; [vm_compute; left; reflexivity|constructor]).
  assert (L2 : live good noX 2 4).
  { exists 4, 2. split; [lia|]. split; [cbn; lia|]. split; [left; vm_compute; left; reflexivity|constructor]. }
  assert (L22 : live good noX 2 2) by (eapply live_le; [exact L2|lia]).
  split; [eapply live_anc; eauto|]. split; [exact L22|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  apply ch_base with 0; [vm_compute; reflexivity|constructor].
Qed.
(** negative: `&mut x0` while `$ x0` is live *)
Definition bad : trace := [ EMake (x_ 2) (x_ 0) TX; EMake (x_ 3) (x_ 0) TM; ERead (2,[Dr]); ERead (3,[Dr]) ].
Lemma bad_live : forall t, t = 0 \/ t = 1 -> live bad noX t 1.
Proof. intros t [->| ->]; [exists 2, 0|exists 3, 1].
  - split; [lia|]. split; [cbn; lia|]. split; [left; vm_compute; left; reflexivity|constructor].
  - split; [lia|]. split; [cbn; lia|]. split; [left; vm_compute; left; reflexivity|constructor]. Qed.
Example bad_D7 : ~ D7 bad noX.
Proof. intros H.
  specialize (H 0 1 (x_ 0) (x_ 0) KMkM eq_refl ltac:(lia) (bad_live 0 (or_introl eq_refl))). vm_compute in H.
  assert (B : true = false) by (apply H; left; reflexivity). discriminate. Qed.
Example bad_XOR : ~ XOR bad noX.
Proof. intros H. assert (C : ch bad 0 1).
  { apply H; try lia; try reflexivity; apply bad_live; auto. }
  inversion C; subst. vm_compute in H0. discriminate. Qed.
(** why "a live exclusive reference and any live reference to an overlapping place are on one chain" is not true:
    a `&` beside a `$` satisfies everything *)
Definition reader : trace := [ EMake (x_ 2) (x_ 0) TX; EMake (x_ 3) (x_ 0) TS; ERead (2,[Dr]); ERead (3,[Dr]) ].
Example reader_hyps : hyps_b reader noX = true /\ excl reader 0 = true /\ overlap (des reader 0) (des reader 1) = true /\ ~ ch reader 0 1.
Proof. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. intros C. inversion C; subst. vm_compute in H. discriminate. Qed.

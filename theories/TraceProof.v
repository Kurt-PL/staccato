(** TraceProof.v -- on the abstract machine of [Trace.v]: D7 (protection from writes) and the hypotheses give XOR and S2. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Trace.
Import ListNotations.

Section WithLayout.
Context {LY:Layout}.

(* ---------- paths, places ---------- *)
Lemma peqb_eq : forall a b, peqb a b = true <-> a = b.
Proof. induction a as [|x a IH]; destruct b as [|y b]; cbn; try (split; congruence).
  rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; reflexivity|intros H; inversion H; auto]. Qed.
Lemma pleqb_eq : forall p q, pleqb p q = true <-> p = q.
Proof. intros [a x] [b y]. unfold pleqb. cbn. rewrite andb_true_iff, Nat.eqb_eq, peqb_eq. split; [intros [-> ->]; reflexivity|intros H; inversion H; auto]. Qed.
Lemma strip_spec : forall a q s, strip a q = Some s <-> q = a ++ s.
Proof. induction a as [|x a IH]; intros q s; cbn.
  - split; [intros H; inversion H; auto|intros ->; reflexivity].
  - destruct q as [|y q]; [split; discriminate|]. destruct (Nat.eqb x y) eqn:E.
    + apply Nat.eqb_eq in E. subst y. rewrite IH. split; [intros ->; reflexivity|intros H; inversion H; auto].
    + split; [discriminate|]. intros H. inversion H. subst. rewrite Nat.eqb_refl in E. discriminate. Qed.
Lemma under_spec : forall a q s, under a q = Some s <-> q = papp a s.
Proof. intros [o x] [o' y] s. unfold under, papp. cbn. destruct (Nat.eqb o o') eqn:E.
  - apply Nat.eqb_eq in E. subst o'. rewrite strip_spec. split; [intros ->; reflexivity|intros H; inversion H; auto].
  - split; [discriminate|]. intros H. inversion H. subst. rewrite Nat.eqb_refl in E. discriminate. Qed.
Lemma papp_nil : forall p, papp p [] = p.
Proof. intros [o x]. unfold papp. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma papp_papp : forall p a b, papp (papp p a) b = papp p (a ++ b).
Proof. intros [o x] a b. unfold papp. cbn. rewrite app_assoc. reflexivity. Qed.
Lemma papp_inj : forall p a b, papp p a = papp p b -> a = b.
Proof. intros [o x] a b H. unfold papp in H. cbn in H. inversion H as [H1]. apply app_inv_head in H1. exact H1. Qed.
Definition comp (a b:list nat) : Prop := (exists r, b = a ++ r) \/ (exists r, a = b ++ r).
Lemma comp_of_common : forall a b c d, a ++ c = b ++ d -> comp a b.
Proof. induction a as [|x a IH]; intros b c d H.
  - left. exists b. reflexivity.
  - destruct b as [|y b].
    + right. exists (x::a). reflexivity.
    + cbn in H. injection H as H1 H2. subst y. destruct (IH _ _ _ H2) as [[r ->]|[r ->]]; [left|right]; exists r; reflexivity. Qed.
Lemma comp_sym : forall a b, comp a b -> comp b a.
Proof. intros a b [H|H]; [right|left]; exact H. Qed.
(** two places that are both above a third one *)
Lemma above_comp : forall p q a b, papp p a = papp q b -> fst p = fst q /\ comp (snd p) (snd q).
Proof. intros [o x] [o' y] a b H. unfold papp in H. cbn in *. injection H as H1 H2. split; [exact H1|]. eapply comp_of_common; eauto. Qed.
Lemma meets_sym : forall a b, meets a b = meets b a.
Proof. intros. unfold meets. rewrite Nat.max_comm, Nat.min_comm. reflexivity. Qed.
Lemma overlap_sym : forall p q, overlap p q = overlap q p.
Proof. intros p q. unfold overlap. rewrite (orb_comm (isunder q p)), (Nat.eqb_sym (fst q)), (meets_sym (lcells (fst q) (snd q))). reflexivity. Qed.
Lemma overlap_l : forall p q s, q = papp p s -> overlap p q = true.
Proof. intros p q s H. unfold overlap, isunder. apply under_spec in H. rewrite H. reflexivity. Qed.
Lemma overlap_r : forall p q s, p = papp q s -> overlap p q = true.
Proof. intros p q s H. rewrite overlap_sym. exact (overlap_l _ _ _ H). Qed.
Lemma overlap_cases : forall p q, overlap p q = true ->
  (exists s, q = papp p s) \/ (exists s, p = papp q s) \/ (fst p = fst q /\ meets (lcells (fst p) (snd p)) (lcells (fst q) (snd q)) = true).
Proof. intros p q H. unfold overlap, isunder in H. apply orb_true_iff in H. destruct H as [H|H]; [apply orb_true_iff in H; destruct H as [H|H]|].
  - destruct (under p q) eqn:E; [|discriminate]. apply under_spec in E. left. eauto.
  - destruct (under q p) eqn:E; [|discriminate]. apply under_spec in E. right. left. eauto.
  - apply andb_prop in H. destruct H as [A B]. apply Nat.eqb_eq in A. right. right. auto. Qed.
Lemma meets_below : forall o p a q b, meets (lcells o (p ++ a)) (lcells o (q ++ b)) = true -> meets (lcells o p) (lcells o q) = true.
Proof. intros o p a q b H. apply lcells_in in H. rewrite meets_sym in H. apply lcells_in in H. rewrite meets_sym. exact H. Qed.
(** places below two places overlap only where those do *)
Lemma overlap_mono : forall p q a b, overlap (papp p a) (papp q b) = true -> overlap p q = true.
Proof. intros [o x] [o' y] a b H. destruct (overlap_cases _ _ H) as [[w W]|[[w W]|[Ho M]]]; unfold papp in *; cbn [fst snd] in *.
  - injection W as W1 W2. subst o'. destruct (comp_of_common _ _ _ _ (eq_trans (app_assoc x a w) (eq_sym W2))) as [[r R]|[r R]].
    + apply overlap_l with r. unfold papp. cbn. rewrite R. reflexivity.
    + apply overlap_r with r. unfold papp. cbn. rewrite R. reflexivity.
  - injection W as W1 W2. subst o. destruct (comp_of_common _ _ _ _ (eq_trans W2 (eq_sym (app_assoc y b w)))) as [[r R]|[r R]].
    + apply overlap_l with r. unfold papp. cbn. rewrite R. reflexivity.
    + apply overlap_r with r. unfold papp. cbn. rewrite R. reflexivity.
  - subst o'. unfold overlap. cbn [fst snd]. rewrite Nat.eqb_refl, (meets_below _ _ _ _ _ M). apply orb_true_r. Qed.
Lemma overlap_common : forall p q a b, papp p a = papp q b -> overlap p q = true.
Proof. intros p q a b H. apply (overlap_mono p q a b). rewrite H. apply overlap_l with []. rewrite papp_nil. reflexivity. Qed.
(** two paths are comparable, or part at two steps *)
Lemma parting : forall a b, comp a b \/ exists c f a' g b', a = c ++ f :: a' /\ b = c ++ g :: b' /\ f <> g.
Proof. induction a as [|x a IH]; intros b; [left; left; exists b; reflexivity|].
  destruct b as [|y b]; [left; right; exists (x::a); reflexivity|]. destruct (Nat.eq_dec x y) as [->|N].
  - destruct (IH b) as [[[r ->]|[r ->]]|(c&f&a'&g&b'&->&->&D)]; [left; left; exists r; reflexivity|left; right; exists r; reflexivity|].
    right. exists (y::c), f, a', g, b'. auto.
  - right. exists [], x, a, y, b. auto. Qed.
Lemma viewfree_part : forall c f a, viewfree (c ++ f :: a) = true -> isview f = false.
Proof. intros c f a H. unfold viewfree in H. rewrite forallb_app in H. apply andb_prop in H. destruct H as [_ H]. cbn [forallb] in H.
  apply andb_prop in H. apply negb_true_iff. exact (proj1 H). Qed.
(** steps under one place that name no view and share a cell are comparable *)
Lemma comp_cells : forall o p a b, viewfree a = true -> viewfree b = true -> meets (lcells o (p ++ a)) (lcells o (p ++ b)) = true -> comp a b.
Proof. intros o p a b A B M. destruct (parting a b) as [C|(c&f&a'&g&b'&->&->&D)]; [exact C|].
  rewrite !app_assoc in M. rewrite lcells_apart in M; [discriminate|exact D|exact (viewfree_part _ _ _ A)|exact (viewfree_part _ _ _ B)]. Qed.
(** places that no view lies in overlap as paths do *)
Lemma overlap_spec : forall p q, viewfree (snd p) = true -> viewfree (snd q) = true -> overlap p q = true ->
  (exists s, q = papp p s) \/ (exists s, p = papp q s).
Proof. intros [o x] [o' y] A B H. destruct (overlap_cases _ _ H) as [C|[C|[Ho M]]]; auto. cbn [fst snd] in *. subst o'.
  destruct (comp_cells o [] x y A B M) as [[r ->]|[r ->]]; [left|right]; exists r; reflexivity. Qed.
(** ... and so do the steps under one place *)
Lemma comp_under : forall p a b, viewfree a = true -> viewfree b = true -> overlap (papp p a) (papp p b) = true -> comp a b.
Proof. intros [o x] a b A B H. destruct (overlap_cases _ _ H) as [[w W]|[[w W]|[_ M]]]; unfold papp in *; cbn [fst snd] in *.
  - injection W as W. rewrite <- app_assoc in W. apply app_inv_head in W. left. eauto.
  - injection W as W. rewrite <- app_assoc in W. apply app_inv_head in W. right. eauto.
  - exact (comp_cells _ _ _ _ A B M). Qed.

(* ---------- memory ---------- *)
Lemma look_wipe : forall m a q, look (wipe m a) q = if isunder a q then None else look m q.
Proof. unfold wipe. induction m as [|[p t] r IH]; intros a q; cbn; [destruct (isunder a q); reflexivity|].
  destruct (isunder a p) eqn:E; cbn; rewrite ?IH.
  - destruct (pleqb p q) eqn:F; [apply pleqb_eq in F; subst; rewrite E|]; reflexivity.
  - destruct (pleqb p q) eqn:F; [apply pleqb_eq in F; subst; rewrite E|]; reflexivity. Qed.
Lemma look_del : forall m a q, look (del m a) q = if pleqb a q then None else look m q.
Proof. unfold del. induction m as [|[p t] r IH]; intros a q; cbn; [destruct (pleqb a q); reflexivity|].
  destruct (pleqb a p) eqn:E; cbn; rewrite ?IH.
  - destruct (pleqb p q) eqn:F; [apply pleqb_eq in F; subst; rewrite E|]; reflexivity.
  - destruct (pleqb p q) eqn:F; [apply pleqb_eq in F; subst; rewrite E|]; reflexivity. Qed.
Lemma look_put : forall m a o q, look (put m a o) q = if pleqb a q then o else look m q.
Proof. intros m a [t|] q; cbn [put look].
  - destruct (pleqb a q) eqn:E; [reflexivity|]. rewrite look_del, E. reflexivity.
  - apply look_del. Qed.

(* ---------- states along the trace ---------- *)
Lemma run_from_app : forall a b i s, run_from i (a ++ b) s = run_from (i + length a) b (run_from i a s).
Proof. induction a as [|e a IH]; intros; cbn; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH. f_equal. lia. Qed.
Lemma firstn_S : forall (tr:trace) i e, nth_error tr i = Some e -> firstn (S i) tr = firstn i tr ++ [e].
Proof. intros tr i. revert tr. induction i as [|i IH]; intros [|x tr] e H; cbn in H; try discriminate.
  - injection H as ->. reflexivity.
  - change (firstn (S (S i)) (x::tr)) with (x :: firstn (S i) tr). rewrite (IH tr e H). reflexivity. Qed.
Lemma st_S : forall tr i e, nth_error tr i = Some e -> st tr (S i) = exec1 i e (st tr i).
Proof. intros tr i e H. unfold st. rewrite (firstn_S _ _ _ H), run_from_app. cbn [run_from].
  rewrite firstn_length_le; [reflexivity|]. apply Nat.lt_le_incl, nth_error_Some. congruence. Qed.
Lemma st_end : forall tr i, nth_error tr i = None -> st tr (S i) = st tr i.
Proof. intros tr i H. apply nth_error_None in H. unfold st. rewrite !firstn_all2 by lia. reflexivity. Qed.

(* ---------- evaluation ---------- *)
Lemma eval_app : forall s a b p ds, eval s (a ++ b) p ds = match eval s a p ds with Some (p',ds') => eval s b p' ds' | None => None end.
Proof. induction a as [|x a IH]; intros; cbn; [reflexivity|]. destruct x; [apply IH|]. destruct (look (sm s) p); [apply IH|reflexivity]. Qed.
Lemma eval_F : forall s fs p ds, eval s (map F fs) p ds = Some (papp p fs, ds).
Proof. induction fs as [|f fs IH]; intros; cbn; [rewrite papp_nil; reflexivity|]. rewrite IH, papp_papp. reflexivity. Qed.
Lemma eval_suffix : forall s sp p ds q ds', eval s sp p ds = Some (q,ds') -> exists ext, ds' = ext ++ ds.
Proof. induction sp as [|x sp IH]; intros p ds q ds' H; cbn in H.
  - injection H as _ H. exists []. auto.
  - destruct x; [eapply IH; eauto|]. destruct (look (sm s) p) as [t|]; [|discriminate]. destruct (IH _ _ _ _ H) as [ext ->].
    exists (ext ++ [t]). rewrite <- app_assoc. reflexivity. Qed.
(** the shape of an evaluation: either no deref at all, or a last deref followed by fields *)
Lemma eval_shape : forall s sp p q ds, eval s sp p [] = Some (q,ds) ->
  (ds = [] /\ exists fs, sp = map F fs /\ q = papp p fs) \/
  (exists z ds' pre fs p0, ds = z :: ds' /\ sp = pre ++ Dr :: map F fs /\ eval s pre p [] = Some (p0,ds')
      /\ look (sm s) p0 = Some z /\ q = papp (dsm s z) fs).
Proof. intros s sp. induction sp as [|x sp IH] using rev_ind; intros p q ds H.
  - cbn in H. injection H as <- <-. left. split; [reflexivity|]. exists []. rewrite papp_nil. auto.
  - rewrite eval_app in H. destruct (eval s sp p []) as [[p' ds']|] eqn:E; [|discriminate]. destruct x as [f|].
    + cbn in H. injection H as <- <-. destruct (IH _ _ _ E) as [[-> [fs [-> ->]]]|(z&dz&pre&fs&p0&->&->&E0&L&->)].
      * left. split; [reflexivity|]. exists (fs ++ [f]). rewrite map_app, papp_papp. auto.
      * right. exists z, dz, pre, (fs ++ [f]), p0. rewrite map_app, papp_papp, <- app_assoc. auto.
    + cbn in H. destruct (look (sm s) p') as [t|] eqn:L; [|discriminate]. injection H as <- <-.
      right. exists t, ds', sp, [], p'. cbn. rewrite papp_nil. auto. Qed.
Lemma t2_ok_app : forall x a b, t2_ok x (a ++ b) = true -> t2_ok x b = true.
Proof. induction a as [|y a IH]; intros b H; cbn in H; [exact H|]. apply andb_prop in H. destruct H. auto. Qed.
Lemma dprefs_in : forall a r, In a (dprefs (a ++ Dr :: r)).
Proof. induction a as [|x a IH]; intros r; cbn; [left; reflexivity|]. apply in_or_app. right. apply in_map. apply IH. Qed.
Lemma dprefs_pref : forall sp a, In a (dprefs sp) -> exists r, sp = a ++ r.
Proof. induction sp as [|x sp IH]; intros a H; cbn in H; [contradiction|]. apply in_app_or in H. destruct H as [H|H].
  - destruct x; cbn in H; [contradiction|]. destruct H as [<-|[]]. exists (Dr :: sp). reflexivity.
  - apply in_map_iff in H. destruct H as [b [<- H]]. destruct (IH _ H) as [r ->]. exists r. reflexivity. Qed.

(* ---------- comparisons of loci ---------- *)
Lemma seqb_refl : forall x, seqb x x = true. Proof. intros [f|]; cbn; [apply Nat.eqb_refl|reflexivity]. Qed.
Lemma sstrip_app : forall a r, sstrip a (a ++ r) = Some r.
Proof. induction a; intros; cbn; [destruct r; reflexivity|]. rewrite seqb_refl. apply IHa. Qed.
Lemma lpref_app : forall o a r, lpref (o,a) (o,a ++ r) = true.
Proof. intros. unfold lpref. cbn. rewrite Nat.eqb_refl, sstrip_app. reflexivity. Qed.
Lemma lpref_under : forall o a x y z, lpref (o, a ++ Dr :: x) (o, a ++ Dr :: (x ++ y) ++ z) = true.
Proof. intros. rewrite <- (app_assoc x). change (Dr :: x ++ y ++ z) with ((Dr :: x) ++ (y ++ z)). rewrite (app_assoc a). apply lpref_app. Qed.
Lemma names_F : forall fs, names (map F fs) = true.
Proof. induction fs; cbn; auto. Qed.
Lemma fpref_app : forall o a fs, fpref (o,a) (o,a ++ map F fs) = true.
Proof. intros. unfold fpref. cbn. rewrite Nat.eqb_refl, sstrip_app. apply names_F. Qed.
(** loci that differ only by trailing fields, one way or the other *)
Definition fcomp (a b:locus) : Prop := exists o pre g h, a = (o, pre ++ map F g) /\ b = (o, pre ++ map F h) /\ comp g h.
Lemma fcomp_fpref : forall a b, fcomp a b -> fpref a b = true \/ fpref b a = true.
Proof. intros a b (o&pre&g&h&->&->&[[r ->]|[r ->]]); [left|right]; rewrite map_app, app_assoc; apply fpref_app. Qed.
Arguments fcomp_fpref [a b] H.
Lemma fpref_lpref : forall a b, fpref a b = true -> lpref a b = true.
Proof. intros a b H. unfold fpref in H. unfold lpref. apply andb_prop in H. destruct H as [-> H]. destruct (sstrip (snd a) (snd b)); [reflexivity|discriminate]. Qed.
Arguments fpref_lpref [a b] H.
Lemma breaks_fcomp : forall m lt l k, writes k = true -> fcomp l lt -> breaks true m lt l k = true.
Proof. intros m lt l k Hk H. unfold breaks. apply orb_true_iff. right. rewrite Hk. cbn. apply orb_true_iff.
  destruct (fcomp_fpref H) as [K|K]; [right; exact K|left; apply fpref_lpref; exact K]. Qed.
Lemma breaks_strong : forall x lt l k, is_strong k = true -> (lpref l lt = true \/ lpref lt l = true) -> breaks x true lt l k = true.
Proof. intros x lt l k Hk H. unfold breaks. rewrite Hk. cbn. destruct H as [->| ->]; rewrite ?orb_true_r; reflexivity. Qed.
Lemma breaks_below : forall m lt l k, writes k = true -> lpref lt l = true -> breaks true m lt l k = true.
Proof. intros m lt l k Hk H. unfold breaks. rewrite Hk, H. cbn. apply orb_true_r. Qed.
Lemma writes_mk : forall b, tx b || tm b = true -> writes (mk b) = true.
Proof. intros [] H; try reflexivity. discriminate. Qed.

Section Sound.
Variables (tr:trace) (X:uses).
Hypothesis HV : Valid tr.
Hypothesis H1 : T1 tr.
Hypothesis H2 : T2 tr.
Hypothesis H3 : T3 tr.
Hypothesis H4 : T4 tr.
Hypothesis H5 : T5 tr.
Hypothesis HW : W tr.
Hypothesis HN : Hname tr X.
Hypothesis HH : Hvouch tr.
Hypothesis HR : Hroot tr X.
Hypothesis HD : D7 tr X.

Notation mm i := (sm (st tr i)).

(* ---------- the memory invariant ---------- *)
Lemma dsm_step : forall i t, t <> i -> dsm (st tr (S i)) t = dsm (st tr i) t.
Proof. intros i t H. destruct (nth_error tr i) as [e|] eqn:E; [|rewrite (st_end _ _ E); reflexivity].
  rewrite (st_S _ _ _ E). destruct e; cbn; try reflexivity; unfold upd; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.
Lemma dsm_des : forall i t, t < i -> dsm (st tr i) t = des tr t.
Proof. induction i as [|i IH]; intros t H; [lia|]. destruct (Nat.eq_dec t i) as [->|N]; [reflexivity|].
  rewrite dsm_step by assumption. apply IH. lia. Qed.
(** how a token can be at a place after the event [i] *)
Lemma look_step : forall i q y, look (mm (S i)) q = Some y ->
  (y = i /\ tok tr i = true) \/ look (mm i) q = Some y \/
  (exists src dst, nth_error tr i = Some (ECopy src dst) /\ look (mm i) (plc (st tr i) src) = Some y) \/
  (exists src dst s, nth_error tr i = Some (EMove src dst) /\ look (mm i) (papp (plc (st tr i) src) s) = Some y).
Proof.
  intros i q y H. destruct (nth_error tr i) as [e|] eqn:E; [|rewrite (st_end _ _ E) in H; right; left; exact H].
  rewrite (st_S _ _ _ E) in H. unfold tok. rewrite E.
  destruct e as [dst src x|dst x p|src dst|src dst|dst|l|aq ax ap av|epq epx epp|tc|o]; cbn [exec1 sm] in H; rewrite ?look_put, ?look_del, ?look_wipe in H.
  - destruct (pleqb _ q); [injection H as <-; left; auto|right; left; exact H].
  - destruct (pleqb _ q); [injection H as <-; left; auto|right; left; exact H].
  - destruct (pleqb _ q).
    + right; right; left. exists src, dst. auto.
    + right; left; exact H.
  - destruct (pleqb _ q).
    + right; right; right. exists src, dst, []. rewrite papp_nil. auto.
    + destruct (pleqb _ q); [discriminate|]. right; left; exact H.
  - destruct (pleqb _ q); [discriminate|]. right; left; exact H.
  - right; left; exact H.
  - destruct (pleqb _ q); [injection H as <-; left; auto|right; left; exact H].
  - destruct (pleqb _ q); [injection H as <-; left; auto|right; left; exact H].
  - right; left; exact H.
  - destruct (isunder _ q); [discriminate|]. right; left; exact H.
Qed.
Lemma mem_tok : forall i q y, look (mm i) q = Some y -> y < i /\ tok tr y = true.
Proof. induction i as [|i IH]; intros q y H.
  - cbn in H. discriminate.
  - destruct (look_step _ _ _ H) as [[-> T]|[K|[(a&d&_&K)|(a&d&s&_&K)]]]; [split; [lia|exact T]| | |];
      apply IH in K; destruct K; split; auto; lia. Qed.
(** an exclusive token is at one place only *)
Lemma excl_one : forall i p p' y, excl tr y = true -> look (mm i) p = Some y -> look (mm i) p' = Some y -> p = p'.
Proof.
  induction i as [|i IH]; intros p p' y Hx K K'; [cbn in K; discriminate|].
  destruct (nth_error tr i) as [e|] eqn:E; [|rewrite (st_end _ _ E) in K, K'; eauto].
  rewrite (st_S _ _ _ E) in K, K'.
  assert (Old : forall q, look (mm i) q = Some i -> False) by (intros q M; apply mem_tok in M; lia).
  assert (New : forall a q q', pleqb a q = true -> pleqb a q' = true -> q = q') by (intros a q q' A B; apply pleqb_eq in A, B; congruence).
  destruct e as [dst src x|dst x p0|src dst|src dst|dst|l|aq ax ap av|epq epx epp|tc|o]; cbn [exec1 sm] in K, K';
    rewrite ?look_put, ?look_del, ?look_wipe in K; rewrite ?look_put, ?look_del, ?look_wipe in K'.
  - destruct (pleqb _ p) eqn:F; destruct (pleqb _ p') eqn:F'.
    + eauto.
    + injection K as <-. destruct (Old _ K').
    + injection K' as <-. destruct (Old _ K).
    + eauto.
  - destruct (pleqb _ p) eqn:F; destruct (pleqb _ p') eqn:F'.
    + eauto.
    + injection K as <-. destruct (Old _ K').
    + injection K' as <-. destruct (Old _ K).
    + eauto.
  - destruct (pleqb (plc (st tr i) dst) p) eqn:F.
    { rewrite (H1 _ _ _ E _ K) in Hx. discriminate. }
    destruct (pleqb (plc (st tr i) dst) p') eqn:F'.
    { rewrite (H1 _ _ _ E _ K') in Hx. discriminate. }
    eauto.
  - assert (Rest : forall q, pleqb (plc (st tr i) src) q = false -> look (mm i) q = Some y -> look (mm i) (plc (st tr i) src) = Some y -> False).
    { intros q N R M. rewrite (IH _ _ _ Hx M R) in N. rewrite (proj2 (pleqb_eq _ _) eq_refl) in N. discriminate. }
    destruct (pleqb (plc (st tr i) dst) p) eqn:F; destruct (pleqb (plc (st tr i) dst) p') eqn:F'.
    + eauto.
    + destruct (pleqb (plc (st tr i) src) p') eqn:G; [discriminate|]. destruct (Rest _ G K' K).
    + destruct (pleqb (plc (st tr i) src) p) eqn:G; [discriminate|]. destruct (Rest _ G K K').
    + destruct (pleqb (plc (st tr i) src) p); [discriminate|]. destruct (pleqb (plc (st tr i) src) p'); [discriminate|]. eauto.
  - destruct (pleqb _ p); [discriminate|]. destruct (pleqb _ p'); [discriminate|]. eauto.
  - eauto.
  - destruct (pleqb _ p) eqn:F; destruct (pleqb _ p') eqn:F'.
    + eauto.
    + injection K as <-. destruct (Old _ K').
    + injection K' as <-. destruct (Old _ K).
    + eauto.
  - destruct (pleqb _ p) eqn:F; destruct (pleqb _ p') eqn:F'.
    + eauto.
    + injection K as <-. destruct (Old _ K').
    + injection K' as <-. destruct (Old _ K).
    + eauto.
  - eauto.
  - destruct (isunder _ p); [discriminate|]. destruct (isunder _ p'); [discriminate|]. eauto.
Qed.
(** y did not move: between two times at which the exclusive [y] is in memory, it stays or it is transferred out of where it was *)
Lemma moved : forall i1 n p1 p2 y, excl tr y = true -> y < i1 -> look (mm i1) p1 = Some y -> look (mm (i1 + n)) p2 = Some y ->
  p1 = p2 \/ exists j src dst s, i1 <= j /\ j < i1 + n /\ nth_error tr j = Some (EMove src dst)
      /\ p1 = papp (plc (st tr j) src) s /\ look (mm j) p1 = Some y.
Proof.
  intros i1 n p1 p2 y Hx Hy K1. revert p2. induction n as [|n IH]; intros p2 K2.
  - rewrite Nat.add_0_r in K2. left. eapply excl_one; eauto.
  - rewrite Nat.add_succ_r in K2.
    assert (Via : forall q, look (mm (i1+n)) q = Some y ->
       (p1 = q -> p1 = p2 \/ exists j src dst s, i1 <= j /\ j < S (i1 + n) /\ nth_error tr j = Some (EMove src dst) /\ p1 = papp (plc (st tr j) src) s /\ look (mm j) p1 = Some y) ->
       p1 = p2 \/ exists j src dst s, i1 <= j /\ j < i1 + S n /\ nth_error tr j = Some (EMove src dst) /\ p1 = papp (plc (st tr j) src) s /\ look (mm j) p1 = Some y).
    { intros q Kq Last. rewrite Nat.add_succ_r. destruct (IH q Kq) as [E|(j&a&d&s&A&B&C&D&G)]; [exact (Last E)|]. right. exists j, a, d, s. repeat split; auto; lia. }
    destruct (look_step _ _ _ K2) as [[-> _]|[K|[(a&d&E&K)|(a&d&s&E&K)]]].
    + lia.
    + apply (Via _ K). intros ->. left. reflexivity.
    + rewrite (H1 _ _ _ E _ K) in Hx. discriminate.
    + apply (Via _ K). intros ->. right. exists (i1+n), a, d, s. repeat split; auto; lia.
Qed.

(** an exclusive token that is in memory was in memory at every time since it was made *)
Lemma present : forall j n y q, excl tr y = true -> y < j -> look (mm (j + n)) q = Some y -> exists p, look (mm j) p = Some y.
Proof. intros j. induction n as [|n IH]; intros y q Hx Hy K; [rewrite Nat.add_0_r in K; eauto|].
  rewrite Nat.add_succ_r in K. destruct (look_step _ _ _ K) as [[-> _]|[K'|[(a&d&_&K')|(a&d&s&_&K')]]]; [lia| | |]; eapply IH; eauto. Qed.

(* ---------- accesses ---------- *)
Lemma pref_in_accs : forall i L pre r, In L (loci tr i) -> snd L = pre ++ Dr :: r -> In ((fst L, pre), KRead) (accs tr i).
Proof. intros i L pre r H E. unfold loci in H. unfold accs. destruct (nth_error tr i) as [e|]; [|contradiction].
  apply in_map_iff in H. destruct H as [[l k] [<- H]]. unfold accs_e. apply in_flat_map. exists (l,k). split; [exact H|].
  right. apply in_map_iff. exists pre. split; [reflexivity|]. cbn in *. rewrite E. apply dprefs_in. Qed.
Lemma accs_main : forall i l k, In (l,k) (accs tr i) -> exists L r, In L (loci tr i) /\ fst L = fst l /\ snd L = snd l ++ r.
Proof. intros i l k H. unfold accs in H. unfold loci. destruct (nth_error tr i) as [e|]; [|contradiction].
  unfold accs_e in H. apply in_flat_map in H. destruct H as [[L k'] [M H]].
  exists L. assert (M' : In L (map fst (main_accs e))) by (apply in_map_iff; exists (L,k'); auto).
  destruct H as [H|H].
  - injection H as -> ->. exists []. rewrite app_nil_r. auto.
  - apply in_map_iff in H. destruct H as [pre [H P]]. injection H as <- _. cbn in *. destruct (dprefs_pref _ _ P) as [r R]. exists r. auto. Qed.
(** what an access reads on the way is read by the event, and nothing exclusive behind something shared *)
Lemma accs_derefs : forall i l k q ds, In (l,k) (accs tr i) -> evl (st tr i) l = Some (q,ds) ->
  t2_ok (excl tr) ds = true /\ (forall z, In z ds -> In z (derefs tr i)) /\
  (forall y r L, In L (loci tr i) -> fst L = fst l -> snd L = snd l ++ Dr :: r -> look (mm i) q = Some y ->
    t2_ok (excl tr) (y :: ds) = true /\ In y (derefs tr i)).
Proof.
  intros i l k q ds H E. destruct (accs_main _ _ _ H) as (L&r&M&Ef&Es).
  destruct (evl (st tr i) L) as [[qL dsL]|] eqn:EL; [|destruct (HV _ _ M EL)].
  pose proof (H2 _ _ M) as T. unfold derefs_l in T. rewrite EL in T.
  pose proof EL as EL0. unfold evl in EL0, E. rewrite Es, eval_app, Ef, E in EL0. destruct (eval_suffix _ _ _ _ _ _ EL0) as [ext ->].
  split; [eapply t2_ok_app; eauto|]. split.
  - intros z Hz. unfold derefs. apply in_flat_map. exists L. split; [exact M|]. unfold derefs_l. rewrite EL. apply in_or_app. auto.
  - intros y r0 L' M' Ef' Es' Ly.
    destruct (evl (st tr i) L') as [[qL' dsL']|] eqn:EL'; [|destruct (HV _ _ M' EL')].
    pose proof (H2 _ _ M') as T'. unfold derefs_l in T'. rewrite EL' in T'.
    pose proof EL' as G. unfold evl in G. rewrite Es', eval_app, Ef', E in G. cbn in G. rewrite Ly in G.
    destruct (eval_suffix _ _ _ _ _ _ G) as [ext' ->]. split; [eapply t2_ok_app; eauto|].
    unfold derefs. apply in_flat_map. exists L'. split; [exact M'|]. unfold derefs_l. rewrite EL'. apply in_or_app. right. left. reflexivity.
Qed.

(* ---------- tokens ---------- *)
Lemma lc_nth : forall t L, lc tr t = Some L -> exists dst b, nth_error tr t = Some (EMake dst L b) /\ excl tr t = tx b /\ stor tr t = tm b.
Proof. intros t L H. unfold lc in H. unfold excl, stor. destruct (nth_error tr t) as [[]|]; try discriminate. injection H as ->. eauto. Qed.
Lemma lc_loci : forall t L, lc tr t = Some L -> In L (loci tr t).
Proof. intros t L H. destruct (lc_nth _ _ H) as (d&b&E&_). unfold loci. rewrite E. left. reflexivity. Qed.
(** the making of a reference that permits stores is a write of its operand *)
Lemma lc_acc : forall t L, lc tr t = Some L -> wide tr t = true -> exists k, In (L,k) (accs tr t) /\ writes k = true /\ (excl tr t = true -> is_strong k = true).
Proof. intros t L H S. destruct (lc_nth _ _ H) as (d&b&E&Ex&Es). exists (mk b). unfold accs. rewrite E. unfold accs_e. cbn.
  unfold wide in S. rewrite Ex, Es in S. split; [left; reflexivity|]. split; [apply writes_mk; exact S|]. rewrite Ex. destruct b; cbn; congruence. Qed.
Lemma tok_cases : forall t, tok tr t = true -> (exists L, lc tr t = Some L /\ wild tr t = false) \/ (wild tr t = true /\ lc tr t = None).
Proof. intros t H. unfold tok in H. unfold lc, wild. destruct (nth_error tr t) as [[]|]; try discriminate; eauto. Qed.
Lemma des_lc : forall t L q ds, lc tr t = Some L -> evl (st tr t) L = Some (q,ds) -> des tr t = q /\ via tr t = ds.
Proof. intros t L q ds H E. split.
  - unfold des. destruct (lc_nth _ _ H) as (d&b&N&_). rewrite (st_S _ _ _ N). cbn. unfold upd. rewrite Nat.eqb_refl. unfold plc. rewrite E. reflexivity.
  - unfold via. rewrite H. unfold derefs_l. rewrite E. reflexivity. Qed.
Lemma lc_eval : forall t L, lc tr t = Some L -> exists q ds, evl (st tr t) L = Some (q,ds) /\ des tr t = q /\ via tr t = ds /\ t2_ok (excl tr) ds = true.
Proof. intros t L H. pose proof (lc_loci _ _ H) as M. destruct (evl (st tr t) L) as [[q ds]|] eqn:E; [|destruct (HV _ _ M E)].
  exists q, ds. destruct (des_lc _ _ _ _ H E). repeat split; auto. pose proof (H2 _ _ M) as T. unfold derefs_l in T. rewrite E in T. exact T. Qed.
(** a token made through a reference *)
Lemma base_shape : forall t b, base tr t = Some b ->
  exists o pre fs p0 ds', lc tr t = Some (o, pre ++ Dr :: map F fs) /\ evl (st tr t) (o,pre) = Some (p0,ds') /\
    look (mm t) p0 = Some b /\ des tr t = papp (des tr b) fs /\ b < t /\ tok tr b = true /\ In b (via tr t).
Proof.
  intros t b H. unfold base in H. destruct (lc tr t) as [[o sp]|] eqn:L; [|unfold via in H; rewrite L in H; discriminate].
  destruct (lc_eval _ _ L) as (q&ds&E&Ed&Ev&_). rewrite Ev in H. destruct ds as [|z ds]; [discriminate|]. injection H as ->.
  destruct (eval_shape _ _ _ _ _ E) as [[C _]|(z&ds'&pre&fs&p0&C&Es&E0&Lk&Eq)]; [discriminate|]. injection C as <- <-.
  destruct (mem_tok _ _ _ Lk) as [Lt Tk]. exists o, pre, fs, p0, ds. cbn in Es. subst sp.
  repeat split; auto.
  - rewrite Ed, Eq, dsm_des by exact Lt. reflexivity.
  - rewrite Ev. left. reflexivity. Qed.
(** a root made by name: its locus has fields only and is its referent *)
Lemma root_name : forall t L, lc tr t = Some L -> base tr t = None -> L = (fst (des tr t), map F (snd (des tr t))).
Proof. intros t [o sp] L B. destruct (lc_eval _ _ L) as (q&ds&E&Ed&Ev&_). unfold base in B. rewrite Ev in B. destruct ds; [|discriminate].
  destruct (eval_shape _ _ _ _ _ E) as [[_ [fs [Es Eq]]]|(z&ds'&pre&fs&p0&C&_)]; [|discriminate].
  cbn in Es, Eq. rewrite Ed, Eq. unfold papp. cbn. rewrite Es. reflexivity. Qed.

(* ---------- what a programme's loci say of views ---------- *)
Lemma lc_lfree : forall t L, lc tr t = Some L -> lfree L = true.
Proof. intros t L H. apply (H5 t). unfold loci. unfold lc in H. destruct (nth_error tr t) as [[]|]; try discriminate H. injection H as ->. left. reflexivity. Qed.
Lemma viewfree_F : forall fs, forallb (fun x => match x with F f => negb (isview f) | Dr => true end) (map F fs) = viewfree fs.
Proof. induction fs as [|f fs IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
(** the fields of a locus that follow its last deref name no view *)
Lemma lc_vf : forall t o fs, lc tr t = Some (o, map F fs) -> viewfree fs = true.
Proof. intros t o fs H. apply lc_lfree in H. unfold lfree in H. cbn [snd] in H. rewrite viewfree_F in H. exact H. Qed.
Lemma lc_vf_mid : forall t o pre h r, lc tr t = Some (o, pre ++ Dr :: map F h ++ r) -> viewfree h = true.
Proof. intros t o pre h r H. apply lc_lfree in H. unfold lfree in H. cbn [snd] in H. rewrite forallb_app in H. apply andb_prop in H. destruct H as [_ H].
  cbn [forallb] in H. apply andb_prop in H. destruct H as [_ H]. rewrite forallb_app, viewfree_F in H. apply andb_prop in H. exact (proj1 H). Qed.
Lemma lc_vf_end : forall t o pre h, lc tr t = Some (o, pre ++ Dr :: map F h) -> viewfree h = true.
Proof. intros t o pre h H. apply (lc_vf_mid t o pre h []). rewrite app_nil_r. exact H. Qed.
Lemma root_vf : forall t L, lc tr t = Some L -> base tr t = None -> viewfree (snd (des tr t)) = true.
Proof. intros t L H B. pose proof (root_name _ _ H B) as E. rewrite E in H. exact (lc_vf _ _ _ H). Qed.
Lemma main_lfree : forall i l k, In (l,k) (accs tr i) -> forall o fs, l = (o, map F fs) -> viewfree fs = true.
Proof. intros i l k A o fs ->. unfold accs in A. destruct (nth_error tr i) as [e|] eqn:E; [|destruct A].
  unfold accs_e in A. apply in_flat_map in A. destruct A as ([l0 k0]&J&K). unfold expand in K. destruct K as [K|K].
  - injection K as -> ->. assert (lfree (o, map F fs) = true) as H.
    { apply (H5 i). unfold loci. rewrite E. apply in_map_iff. exists ((o, map F fs), k). auto. }
    unfold lfree in H. cbn [snd] in H. rewrite viewfree_F in H. exact H.
  - apply in_map_iff in K. destruct K as (p&K&Ip). injection K as <- Q _. cbn [fst snd] in Ip, Q. subst p.
    destruct (dprefs_pref _ _ Ip) as [r R].
    assert (lfree l0 = true) as H. { apply (H5 i). unfold loci. rewrite E. apply in_map_iff. exists (l0, k0). auto. }
    unfold lfree in H. rewrite R, forallb_app, viewfree_F in H. apply andb_prop in H. exact (proj1 H). Qed.

(* ---------- chains ---------- *)
Lemma ch_le : forall a t, ch tr a t -> a <= t.
Proof. induction 1; [lia|]. destruct (base_shape _ _ H) as (o&pre&fs&p0&ds'&_&_&_&_&Lt&_). lia. Qed.
Lemma ch_des : forall a t, ch tr a t -> exists s, des tr t = papp (des tr a) s.
Proof. induction 1 as [t|a t b B _ [s IH]]; [exists []; rewrite papp_nil; reflexivity|].
  destruct (base_shape _ _ B) as (o&pre&fs&p0&ds'&_&_&_&D&_). exists (s ++ fs). rewrite D, IH, papp_papp. reflexivity. Qed.
Lemma ch_tok : forall a t, ch tr a t -> tok tr t = true -> tok tr a = true.
Proof. induction 1; intros T; [exact T|]. destruct (base_shape _ _ H) as (o&pre&fs&p0&ds'&_&_&_&_&_&Tb&_). auto. Qed.
Lemma ch_excl : forall a t, ch tr a t -> excl tr t = true -> excl tr a = true.
Proof. induction 1; intros T; [exact T|]. destruct (base_shape _ _ H) as (o&pre&fs&p0&ds'&L&_).
  apply IHch. eapply H3; eauto. congruence. Qed.
Lemma excl_wide : forall t, excl tr t = true -> wide tr t = true.
Proof. intros t H. unfold wide. rewrite H. reflexivity. Qed.
Lemma stor_wide : forall t, stor tr t = true -> wide tr t = true.
Proof. intros t H. unfold wide. rewrite H. apply orb_true_r. Qed.
Lemma wide_mk : forall t b, nth_error tr t = Some b -> wide tr t = match b with EMake _ _ x | EWild _ x _ | EAdopt _ x _ _ | EPut _ x _ => tx x || tm x | _ => false end.
Proof. intros t b H. unfold wide, excl, stor. rewrite H. destruct b; reflexivity. Qed.
(** the way of the making of a reference that permits stores *)
Lemma way_ps : forall t L, lc tr t = Some L -> stor tr t = true -> storing_way tr (via tr t).
Proof. intros t L Lc P. destruct (lc_nth _ _ Lc) as (d&b&E&Ex&Es). rewrite Es in P.
  destruct (lc_eval _ _ Lc) as (q&ds&Ev&_&Vi&_). rewrite Vi. apply (HW t L (mk b) q ds); [|destruct b; try discriminate P; reflexivity|exact Ev].
  unfold accs. rewrite E. left. reflexivity. Qed.
Lemma base_wide : forall t b, base tr t = Some b -> wide tr t = true -> wide tr b = true.
Proof. intros t b B S. destruct (base_shape _ _ B) as (o&pre&fs&p0&ds'&L&_). unfold wide in S. apply orb_prop in S as [S|S].
  - apply excl_wide. eapply H3; eauto. congruence.
  - apply stor_wide. pose proof (way_ps _ _ L S) as W0. unfold base in B. destruct (via tr t) as [|u du]; [discriminate B|]. injection B as ->. exact (proj1 W0). Qed.
Lemma ch_wide : forall a t, ch tr a t -> wide tr t = true -> wide tr a = true.
Proof. induction 1; intros S; [exact S|]. apply IHch. eapply base_wide; eauto. Qed.
Lemma ch_anc : forall a t, ch tr a t -> anc tr a t.
Proof. induction 1; [constructor|]. destruct (base_shape _ _ H) as (o&pre&fs&p0&ds'&_&_&_&_&_&_&I). eapply anc_via; [apply in_or_app; left; exact I|assumption]. Qed.
Lemma ch_child : forall a t, ch tr a t -> a <> t -> exists e, base tr e = Some a /\ ch tr e t.
Proof. induction 1 as [|a t b B C IH]; intros N; [congruence|]. destruct (Nat.eq_dec a b) as [->|N'].
  - exists t. split; [exact B|constructor].
  - destruct (IH N') as (e&Be&Ce). exists e. split; [exact Be|]. eapply ch_base; eauto. Qed.
Lemma ch_root : forall t, exists r, ch tr r t /\ base tr r = None.
Proof. induction t as [t IH] using (well_founded_induction lt_wf). destruct (base tr t) as [b|] eqn:B.
  - destruct (base_shape _ _ B) as (o&pre&fs&p0&ds'&_&_&_&_&Lt&_). destruct (IH b Lt) as (r&C&Br). exists r. split; [eapply ch_base; eauto|exact Br].
  - exists t. split; [constructor|exact B]. Qed.
(** two tokens: on one chain, or forking at a common one, or with different roots *)
Lemma fork : forall n c d, c + d <= n ->
  ch tr c d \/ ch tr d c \/
  (exists z c1 d1, base tr c1 = Some z /\ base tr d1 = Some z /\ ch tr c1 c /\ ch tr d1 d /\ c1 <> d1) \/
  (exists r1 r2, base tr r1 = None /\ base tr r2 = None /\ ch tr r1 c /\ ch tr r2 d /\ r1 <> r2).
Proof.
  induction n as [n IH] using (well_founded_induction lt_wf). intros c d Hn.
  destruct (Nat.eq_dec c d) as [->|N]; [left; constructor|].
  assert (Up : forall c d, c + d <= n -> c < d ->
    ch tr c d \/ ch tr d c \/
    (exists z c1 d1, base tr c1 = Some z /\ base tr d1 = Some z /\ ch tr c1 c /\ ch tr d1 d /\ c1 <> d1) \/
    (exists r1 r2, base tr r1 = None /\ base tr r2 = None /\ ch tr r1 c /\ ch tr r2 d /\ r1 <> r2)).
  { clear c d Hn N. intros c d Hn Lt. destruct (base tr d) as [b|] eqn:B.
    - destruct (base_shape _ _ B) as (o&pre&fs&p0&ds'&_&_&_&_&Lb&_).
      destruct (IH (c + b) ltac:(lia) c b (le_n _)) as [C|[C|[(z&c1&d1&A1&A2&C1&C2&Ne)|(r1&r2&A1&A2&C1&C2&Ne)]]].
      + left. eapply ch_base; eauto.
      + destruct (Nat.eq_dec b c) as [->|Nbc]; [left; eapply ch_base; [exact B|constructor]|].
        destruct (ch_child _ _ C Nbc) as (e&Be&Ce). destruct (Nat.eq_dec e d) as [->|Ned]; [right; left; exact Ce|].
        right; right; left. exists b, e, d. repeat split; auto. constructor.
      + right; right; left. exists z, c1, d1. repeat split; auto. eapply ch_base; eauto.
      + right; right; right. exists r1, r2. repeat split; auto. eapply ch_base; eauto.
    - destruct (ch_root c) as (r&C&Br). right; right; right. exists r, d. repeat split; auto. constructor.
      intros ->. apply ch_le in C. lia. }
  destruct (Nat.lt_total c d) as [L|[E|L]]; [apply Up; assumption|congruence|].
  destruct (Up d c ltac:(lia) L) as [C|[C|[(z&c1&d1&A1&A2&C1&C2&Ne)|(r1&r2&A1&A2&C1&C2&Ne)]]].
  - right; left; exact C.
  - left; exact C.
  - right; right; left. exists z, d1, c1. repeat split; auto.
  - right; right; right. exists r2, r1. repeat split; auto.
Qed.

(* ---------- liveness ---------- *)
Lemma anc_trans : forall a b c, anc tr a b -> anc tr b c -> anc tr a c.
Proof. intros a b c H K. induction K; [exact H|]. eapply anc_via; eauto. Qed.
Lemma live_le : forall t i j, live tr X t i -> j <= i -> live tr X t j.
Proof. intros t i j (k&u&A&B&C&D) H. exists k, u. repeat split; auto; lia. Qed.
Lemma live_anc : forall a t i, anc tr a t -> live tr X t i -> live tr X a i.
Proof. intros a t i H (k&u&A&B&C&D). exists k, u. repeat split; auto. eapply anc_trans; eauto. Qed.
Lemma live_deref : forall z i, In z (derefs tr i) -> i < length tr -> live tr X z i.
Proof. intros z i H L. exists i, z. repeat split; auto. constructor. Qed.
Lemma acc_bound : forall i l k, In (l,k) (accs tr i) -> i < length tr.
Proof. intros i l k H. apply nth_error_Some. unfold accs in H. destruct (nth_error tr i); [congruence|contradiction]. Qed.

(** D7 between two references that permit stores, one exclusive: the loci comparable as needed *)
Lemma interfere : forall l m Ll Lm, lc tr l = Some Ll -> lc tr m = Some Lm -> l <> m -> live tr X l (Nat.max l m) -> live tr X m (Nat.max l m) ->
  wide tr l = true -> wide tr m = true ->
  (excl tr l = true /\ (lpref Ll Lm = true \/ fpref Lm Ll = true)) \/ (excl tr m = true /\ (lpref Lm Ll = true \/ fpref Ll Lm = true)) -> False.
Proof.
  assert (Go : forall l m Ll Lm, lc tr l = Some Ll -> lc tr m = Some Lm -> l < m -> live tr X l m -> wide tr l = true -> wide tr m = true ->
    (excl tr l = true /\ (lpref Ll Lm = true \/ fpref Lm Ll = true)) \/ (excl tr m = true /\ (lpref Lm Ll = true \/ fpref Ll Lm = true)) -> False).
  { intros l m Ll Lm Kl Km Lt Lv Sl Sm C. destruct (lc_acc _ _ Km Sm) as (k&A&Wk&Str).
    pose proof (@HD l m Ll Lm k Kl Lt Lv A) as B.
    enough (breaks (excl tr l) (wide tr l) Ll Lm k = true) by congruence. rewrite Sl.
    destruct C as [[Xl C]|[Xm C]].
    - rewrite Xl. unfold breaks. apply orb_true_iff. right. rewrite Wk. cbn. destruct C as [->| ->]; rewrite ?orb_true_r; reflexivity.
    - apply breaks_strong; [auto|]. destruct C as [C|C]; auto using fpref_lpref. }
  intros l m Ll Lm Kl Km N Vl Vm Sl Sm C. destruct (Nat.lt_total l m) as [L|[E|L]]; [|congruence|].
  - rewrite Nat.max_r in Vl by lia. apply (Go l m Ll Lm); auto.
  - rewrite Nat.max_l in Vm by lia. apply (Go m l Lm Ll); auto. tauto. Qed.

(* ---------- (N) and (XOR) ---------- *)
(** how a write at [i] uses the locus [l]: [l] is itself written (a transfer's source), or the write reads the token [y] at [l] and goes on *)
Definition wpath (i:nat) (l:locus) (ds:list nat) (y:nat) (s:list nat) : Prop :=
  (ds = [] /\ exists k, In (l,k) (accs tr i) /\ writes k = true /\ access_kind k = true) \/
  (s = [] /\ (exists r k, In ((fst l, snd l ++ Dr :: r),k) (accs tr i) /\ writes k = true)
   /\ (exists kd, In (l,kd) (accs tr i) /\ access_kind kd = true) /\ t2_ok (excl tr) (y :: ds) = true /\ In y (derefs tr i)).
(** (N), generalised: the reference [i1], which permits stores, was made through the exclusive [y], read at the locus [(o1,s1)]; at [i2] a write
    goes through the locus [k2], which reaches a place that holds [y] ([s] further fields down).  Then the two loci are the same. *)
Definition N_at (i2 n:nat) : Prop :=
  forall i1 o1 s1 r1 p1 ds1 y k2 p2 ds2 s,
    lc tr i1 = Some (o1, s1 ++ Dr :: r1) -> wide tr i1 = true -> i1 <= i2 -> live tr X i1 i2 ->
    evl (st tr i1) (o1,s1) = Some (p1,ds1) -> look (mm i1) p1 = Some y -> excl tr y = true ->
    evl (st tr i2) k2 = Some (p2,ds2) -> look (mm i2) (papp p2 s) = Some y ->
    wpath i2 k2 ds2 y s ->
    storing_way tr (y :: ds1) \/ storing_way tr (y :: ds2) ->
    length (snd k2) <= n -> (i1 = i2 -> length s1 <= n) ->
    (o1,s1) = (fst k2, snd k2 ++ map F s).
Definition XOR_at (d:nat) : Prop :=
  forall c, c < d -> tok tr c = true -> tok tr d = true -> live tr X c d -> live tr X d d ->
    xm tr c d = true -> overlap (des tr c) (des tr d) = true -> ch tr c d.

(** the way of a making through the reference [z] read at [(o,pre)] *)
Lemma way_through : forall e o pre fs q ds z, lc tr e = Some (o, pre ++ Dr :: map F fs) -> evl (st tr e) (o,pre) = Some (q,ds) ->
  look (mm e) q = Some z -> stor tr e = true -> storing_way tr (z :: ds).
Proof. intros e o pre fs q ds z L E K P. pose proof (way_ps _ _ L P) as W0. unfold via in W0. rewrite L in W0. unfold derefs_l, evl in W0.
  cbn [fst snd] in W0. unfold evl in E. cbn [fst snd] in E. rewrite eval_app, E in W0. cbn [eval] in W0. rewrite K, eval_F in W0. exact W0. Qed.
Lemma base_ps : forall t b, base tr t = Some b -> stor tr t = true -> stor tr b = true.
Proof. intros t b B P. destruct (base_shape _ _ B) as (o&pre&fs&p0&ds'&L&_).
  pose proof (way_ps _ _ L P) as W0. unfold base in B. destruct (via tr t) as [|u du]; [discriminate B|]. injection B as ->. exact (proj1 W0). Qed.
Lemma ch_ps : forall a t, ch tr a t -> stor tr t = true -> stor tr a = true.
Proof. induction 1; intros P; [exact P|]. apply IHch. eapply base_ps; eauto. Qed.
Definition xw (a b:nat) : bool := (excl tr a && wide tr b) || (wide tr a && excl tr b).
Lemma xm_xw : forall a b, xm tr a b = true -> xw a b = true.
Proof. intros a b H. unfold xm, xw in *. apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [H|H]; apply andb_prop in H; destruct H as [A B]; [left; rewrite A, (stor_wide _ B)|right; rewrite (stor_wide _ A), B]; reflexivity. Qed.
Lemma xm_sym : forall a b, xm tr a b = xm tr b a.
Proof. intros. unfold xm. rewrite orb_comm, (andb_comm (excl tr b)), (andb_comm (stor tr b)). reflexivity. Qed.

Lemma xor_any : forall a b, tok tr a = true -> tok tr b = true -> XOR_at (Nat.max a b) -> live tr X a (Nat.max a b) -> live tr X b (Nat.max a b) ->
  xm tr a b = true -> overlap (des tr a) (des tr b) = true -> ch tr a b \/ ch tr b a.
Proof. intros a b Ta Tb H La Lb E O. destruct (Nat.lt_total a b) as [L|[->|L]]; [|left; constructor|].
  - rewrite Nat.max_r in * by lia. left. apply H; auto.
  - rewrite Nat.max_l in * by lia. right. apply H; auto. rewrite xm_sym; exact E.
    rewrite overlap_sym; exact O. Qed.

Lemma wpath_of : forall i L k pre r q ds z, In (L,k) (accs tr i) -> writes k = true -> snd L = pre ++ Dr :: r ->
  evl (st tr i) (fst L, pre) = Some (q,ds) -> look (mm i) q = Some z -> wpath i (fst L, pre) ds z [].
Proof.
  intros i L k pre r q ds z A Wk Es E K. right. split; [reflexivity|].
  destruct (accs_main _ _ _ A) as (L'&rr&ML&Fo&Fs). rewrite Es, <- app_assoc in Fs. cbn in Fs.
  pose proof (pref_in_accs _ _ _ _ ML Fs) as Acc. rewrite Fo in Acc.
  split. { exists r, k. cbn [fst snd]. rewrite <- Es, <- surjective_pairing. auto. }
  split; [eauto|].
  destruct (accs_derefs _ _ _ _ _ Acc E) as (_&_&Th). cbn [fst snd] in Th.
  exact (Th z _ L' ML Fo Fs K).
Qed.
(** a making that permits stores writes through everything its operand reads *)
Lemma wpath_make : forall i L pre r q ds z, lc tr i = Some L -> wide tr i = true -> snd L = pre ++ Dr :: r ->
  evl (st tr i) (fst L, pre) = Some (q,ds) -> look (mm i) q = Some z -> wpath i (fst L, pre) ds z [].
Proof. intros i L pre r q ds z Lc S Es E K. destruct (lc_acc _ _ Lc S) as (k&A&Wk&_). eapply wpath_of; eauto. Qed.

(** two references made through the exclusive [z], both still live: [z] was read at one locus *)
Lemma same_locus : forall M, (forall j n, j <= M -> N_at j n) ->
  forall a b oa sa ra ob sb rb pa da pb db z,
    lc tr a = Some (oa, sa ++ Dr :: ra) -> lc tr b = Some (ob, sb ++ Dr :: rb) -> wide tr a = true -> wide tr b = true ->
    Nat.max a b <= M -> live tr X a (Nat.max a b) -> live tr X b (Nat.max a b) ->
    evl (st tr a) (oa,sa) = Some (pa,da) -> look (mm a) pa = Some z ->
    evl (st tr b) (ob,sb) = Some (pb,db) -> look (mm b) pb = Some z -> excl tr z = true ->
    storing_way tr (z :: da) \/ storing_way tr (z :: db) ->
    (oa,sa) = (ob,sb).
Proof.
  intros M HNt.
  assert (Go : forall a b oa sa ra ob sb rb pa da pb db z,
    lc tr a = Some (oa, sa ++ Dr :: ra) -> lc tr b = Some (ob, sb ++ Dr :: rb) -> wide tr a = true -> wide tr b = true -> a <= b -> b <= M -> live tr X a b ->
    evl (st tr a) (oa,sa) = Some (pa,da) -> look (mm a) pa = Some z ->
    evl (st tr b) (ob,sb) = Some (pb,db) -> look (mm b) pb = Some z -> excl tr z = true ->
    storing_way tr (z :: da) \/ storing_way tr (z :: db) -> (oa,sa) = (ob,sb)).
  { intros a b oa sa ra ob sb rb pa da pb db z La Lb Sa Sb Le LM Lv Ea Ka Eb Kb Xz Wz.
    pose proof (@wpath_make b (ob, sb ++ Dr :: rb) sb rb pb db z Lb Sb eq_refl Eb Kb) as P. cbn [fst] in P.
    pose proof (@HNt b (length sa + length sb) LM a oa sa ra pa da z (ob,sb) pb db []) as R.
    rewrite papp_nil in R. specialize (R La Sa Le Lv Ea Ka Xz Eb Kb P Wz). cbn [fst snd map] in R. rewrite app_nil_r in R.
    apply R; [lia|lia]. }
  intros a b oa sa ra ob sb rb pa da pb db z La Lb Sa Sb LM Va Vb Ea Ka Eb Kb Xz Wz.
  destruct (Nat.le_ge_cases a b) as [L|L].
  - rewrite Nat.max_r in * by lia. eapply Go; eauto.
  - rewrite Nat.max_l in * by lia. symmetry. eapply (Go b a); eauto. apply or_comm. exact Wz. Qed.

(** [e] is the child of [y] on the chain of [t]: its locus is [y]'s read locus, a deref and the fields to its referent *)
Lemma child_of : forall y t, ch tr y t -> y <> t -> exists e o pre fs p0 ds', base tr e = Some y /\ ch tr e t /\
  lc tr e = Some (o, pre ++ Dr :: map F fs) /\ evl (st tr e) (o,pre) = Some (p0,ds') /\ look (mm e) p0 = Some y /\ des tr e = papp (des tr y) fs /\ y < e.
Proof. intros y t C N. destruct (ch_child _ _ C N) as (e&B&Ce). destruct (base_shape _ _ B) as (o&pre&fs&p0&ds'&L&E&K&D&Lt&_).
  exists e, o, pre, fs, p0, ds'. repeat split; auto. Qed.

Lemma N_step : forall i2, (forall j, j < i2 -> (forall n, N_at j n) /\ XOR_at j) -> forall n, N_at i2 n.
Proof.
  intros i2 IH. induction n as [n IHn] using (well_founded_induction lt_wf).
  intros i1 o1 s1 r1 p1 ds1 y [o2 s2] p2 ds2 s Lc Sc Le Lv E1 K1 Xy E2 K2 Cond Wy Ln Ls. cbn [fst snd] in *.
  assert (Acc : exists kd, In ((o2,s2),kd) (accs tr i2) /\ access_kind kd = true).
  { destruct Cond as [[_ (k&A&_&Ak)]|(_&_&A&_)]; eauto. }
  destruct Acc as (kd&Acc&Ak).
  pose proof (lc_loci _ _ Lc) as McL.
  destruct (lc_eval _ _ Lc) as (qc&dsc&Ec&Dc&Vc&T2c).
  pose proof Ec as Ec'. pose proof E1 as E1u. unfold evl in Ec', E1u. cbn [fst snd] in Ec', E1u. rewrite eval_app, E1u in Ec'. cbn in Ec'. rewrite K1 in Ec'.
  destruct (eval_suffix _ _ _ _ _ _ Ec') as [ext Eds]. subst dsc.
  assert (T2y : t2_ok (excl tr) (y :: ds1) = true) by (rewrite Eds in T2c; eapply t2_ok_app; exact T2c).
  assert (Vds1 : forall z, In z ds1 -> anc tr z i1).
  { intros z Hz. eapply anc_via; [|constructor]. apply in_or_app. left. rewrite Eds. apply in_or_app. right. right. exact Hz. }
  destruct (mem_tok _ _ _ K1) as [Ly Ty].
  (* 1. y did not move *)
  assert (Stay : forall t pt, i1 <= t -> t <= i2 -> look (mm t) pt = Some y -> p1 = pt).
  { intros t pt At Bt Kt. replace t with (i1 + (t - i1)) in Kt by lia.
    destruct (@moved i1 (t - i1) p1 pt y Xy Ly K1 Kt) as [Q|(j&src&dst&sm'&Aj&Bj&Ej&Pj&Kj)]; [exact Q|exfalso].
    assert (Bj' : j < i2) by lia. clear Bj. rename Bj' into Bj.
    assert (Nm : names (snd src) = true) by (eapply H4; eauto).
    assert (Sacc : In (src, KXfer) (accs tr j)) by (unfold accs; rewrite Ej; cbn; left; reflexivity).
    destruct (evl (st tr j) src) as [[qs dss]|] eqn:Es.
    2: { exfalso. eapply (HV j src); [unfold loci; rewrite Ej; left; reflexivity|exact Es]. }
    assert (Fs : exists fs, snd src = map F fs).
    { clear - Nm. induction (snd src) as [|a l IHl]; [exists []; reflexivity|]. unfold names in Nm. cbn in Nm.
      destruct a; [|discriminate]. destruct (IHl Nm) as [fs ->]. exists (f::fs). reflexivity. }
    destruct Fs as [fsr Fr].
    assert (dss = []) as ->. { unfold evl in Es. rewrite Fr, eval_F in Es. injection Es as _ <-. reflexivity. }
    assert (Kj' : look (mm j) (papp qs sm') = Some y).
    { replace (papp qs sm') with p1; [exact Kj|]. rewrite Pj. unfold plc. rewrite Es. reflexivity. }
    assert (Lj : i1 < j).
    { destruct (Nat.eq_dec i1 j) as [<-|]; [|lia]. destruct (lc_nth _ _ Lc) as (d0&b0&C&_). congruence. }
    destruct (IH j Bj) as [Nj _].
    assert (P : wpath j src [] y sm') by (left; split; [reflexivity|]; exists KXfer; auto).
    assert (Wj : storing_way tr (y :: ds1) \/ storing_way tr (y :: [])).
    { destruct Wy as [Q|Q]; [left; exact Q|right; split; [exact (proj1 Q)|intros _; exact I]]. }
    pose proof (@Nj (length (snd src)) i1 o1 s1 r1 p1 ds1 y src qs [] sm' Lc Sc ltac:(lia) (live_le i1 i2 j Lv (Nat.lt_le_incl _ _ Bj)) E1 K1 Xy Es Kj' P Wj (le_n _) ltac:(intros; lia)) as R.
    injection R as Ro Rs.
    pose proof (@HD i1 j _ src KXfer Lc Lj (live_le i1 i2 j Lv (Nat.lt_le_incl _ _ Bj)) Sacc) as B.
    rewrite Sc, breaks_strong in B; [discriminate|reflexivity|]. left. destruct src as [os ss]. cbn [fst snd] in *.
    subst o1 s1. rewrite <- app_assoc. apply lpref_app. }
  assert (Same : p1 = papp p2 s) by (apply (Stay i2); [lia|lia|exact K2]).
  assert (K2' : look (mm i2) p1 = Some y) by (rewrite Same; exact K2).
  (* 2. the shapes of the two loci *)
  pose proof E2 as E2u. unfold evl in E2u. cbn [fst snd] in E2u.
  pose proof E1 as E1w. unfold evl in E1w. cbn [fst snd] in E1w.
  destruct (eval_shape _ _ _ _ _ E1w) as [[D1 [fs1 [Es1 Ep1]]]|(z1&d1&pre1&h1&q1&C1&Es1&E1'&Kz1&Ep1)];
  destruct (eval_shape _ _ _ _ _ E2u) as [[D2 [fs2 [Es2 Ep2]]]|(z2&d2&pre2&h2&q2&C2&Es2&E2'&Kz2&Ep2)].
  - (* (a) both by name *)
    rewrite Ep1, Ep2, papp_papp in Same. unfold papp in Same. cbn in Same. injection Same as Ho Hp.
    rewrite Es1, Es2, Hp, map_app. congruence.
  - (* (b) i1 by name, k2 through z2 *)
    exfalso. destruct Cond as [[C _]|(Es0 & (rr0 & kk0 & Arr & _) & _ & T2y2 & Dy)]; [congruence|]. subst ds2 s.
    cbn in T2y2. rewrite Xy in T2y2. cbn in T2y2. apply andb_prop in T2y2. destruct T2y2 as [All _].
    apply andb_prop in All. destruct All as [Xz2 _].
    destruct (mem_tok _ _ _ Kz2) as [Lz Tz].
    assert (Dz : In z2 (derefs tr i2)).
    { destruct (accs_derefs _ _ _ _ _ Acc E2) as (_&I&_). apply I. left. reflexivity. }
    pose proof (live_deref _ _ Dz (acc_bound _ _ _ Acc)) as Vz.
    destruct (ch_root z2) as (r&Cr&Br). pose proof (ch_le _ _ Cr) as Lr. pose proof (ch_excl _ _ Cr Xz2) as Xr.
    pose proof (live_anc _ _ _ (ch_anc _ _ Cr) Vz) as Vr. destruct (ch_des _ _ Cr) as [sr Sr].
    assert (Above : p1 = papp (des tr r) (sr ++ h2)).
    { rewrite Same, papp_nil, Ep2, dsm_des, Sr, papp_papp by exact Lz. reflexivity. }
    assert (Nm : names s1 = true) by (rewrite Es1; apply names_F).
    pose proof (pref_in_accs _ _ _ _ McL eq_refl) as A1. cbn [fst] in A1.
    destruct (tok_cases _ (ch_tok _ _ Cr Tz)) as [[Lr' [Kr _]]|[Wr _]].
    + pose proof (root_name _ _ Kr Br) as Er.
      assert (Pre : exists v, fs1 = snd (des tr r) ++ v /\ o1 = fst (des tr r)).
      { pose proof Above as Q. rewrite Ep1 in Q. unfold papp in Q. cbn in Q. injection Q as Qo Qp.
        destruct (comp_of_common _ _ [] _ (eq_trans (app_nil_r fs1) Qp)) as [[w Wp]|[w Wp]].
        - exists []. rewrite app_nil_r. split; [|exact Qo]. rewrite Wp in Qp. rewrite <- (app_nil_r fs1) in Qp at 1.
          rewrite <- app_assoc in Qp. apply app_inv_head in Qp. symmetry in Qp. apply app_eq_nil in Qp. destruct Qp as [-> _]. rewrite app_nil_r in Wp. auto.
        - exists w. auto. }
      destruct Pre as (v&Pv&Po).
      assert (Lp : lpref Lr' (o1,s1) = true).
      { rewrite Er, Es1, Pv, Po, map_app. apply lpref_app. }
      assert (Nr : r <> i1).
      { intros ->. rewrite Lc in Kr. injection Kr as Kr'. rewrite Er in Kr'. injection Kr' as _ Q.
        assert (Wn : names (s1 ++ Dr :: r1) = true) by (rewrite Q; apply names_F).
        clear - Wn. unfold names in Wn. rewrite existsb_app in Wn. cbn in Wn. rewrite orb_true_r in Wn. discriminate. }
      apply (@interfere r i1 Lr' _ Kr Lc Nr).
      * apply live_le with i2; [exact Vr|lia].
      * apply live_le with i2; [exact Lv|lia].
      * apply excl_wide; exact Xr.
      * exact Sc.
      * left. split; [exact Xr|]. left. destruct Lr' as [ol sl]. unfold lpref in *. cbn [fst snd] in *.
        apply andb_prop in Lp. destruct Lp as [Lo Ls']. rewrite Lo. cbn.
        destruct (sstrip sl s1) eqn:Q; [|discriminate].
        assert (S : forall a b c d, sstrip a b = Some c -> sstrip a (b ++ d) = Some (c ++ d)).
        { induction a as [|x a IHa]; intros b c d H; cbn in *; [destruct b; cbn; injection H as <-; reflexivity|].
          destruct b as [|x' b]; [discriminate|]. cbn. destruct (seqb x x'); [|discriminate]. auto. }
        rewrite (S _ _ _ (Dr :: r1) Q). reflexivity.
    + assert (Nr : i1 <> r).
      { intros <-. unfold wild in Wr. destruct (lc_nth _ _ Lc) as (d0&b0&C&_). rewrite C in Wr. discriminate. }
      destruct (Nat.lt_total r i1) as [Lri|[Q|Lri]]; [|congruence|].
      * pose proof (@HN r i1 (o1,s1) KRead Wr Xr Lri (live_le _ _ _ Vr Le) A1 eq_refl Nm) as O.
        assert (plc (st tr i1) (o1,s1) = p1) as Pl by (unfold plc; rewrite E1; reflexivity).
        rewrite Pl, (overlap_r _ _ _ Above) in O. discriminate.
      * (* r is made after i1: at that moment y is still where it was, inside r's memory *)
        assert (Lri2 : r < i2) by lia.
        apply (@HH r i2 p1 y (o2,s2) kd z2 d2 Wr Xr Xy Lri2); auto.
        3: exists rr0, kk0; exact Arr.
        -- intros j Aj Bj. assert (Lv2 : look (mm (j + (i2 - j))) (papp p2 []) = Some y) by (replace (j + (i2 - j)) with i2 by lia; exact K2).
           destruct (present j (i2 - j) y _ Xy ltac:(lia) Lv2) as [pj Kj0].
           assert (pj = p1) as -> by (symmetry; apply (Stay j); [lia|exact Bj|exact Kj0]). exact Kj0.
        -- rewrite Same, papp_nil. exact E2.
  - (* (b') i1 through z1, k2 by name *)
    exfalso. subst ds1 ds2.
    cbn in T2y. rewrite Xy in T2y. cbn in T2y. apply andb_prop in T2y. destruct T2y as [All _].
    apply andb_prop in All. destruct All as [Xz1 _].
    destruct (mem_tok _ _ _ Kz1) as [Lz Tz].
    assert (Vz : live tr X z1 i2) by (eapply live_anc; [apply Vds1; left; reflexivity|exact Lv]).
    destruct (ch_root z1) as (r&Cr&Br). pose proof (ch_le _ _ Cr) as Lr. pose proof (ch_excl _ _ Cr Xz1) as Xr.
    pose proof (live_anc _ _ _ (ch_anc _ _ Cr) Vz) as Vr. destruct (ch_des _ _ Cr) as [sr Sr].
    assert (Above : papp p2 s = papp (des tr r) (sr ++ h1)).
    { rewrite <- Same, Ep1, dsm_des, Sr, papp_papp by exact Lz. reflexivity. }
    assert (Nm : names s2 = true) by (rewrite Es2; apply names_F).
    destruct (above_comp _ _ _ _ Above) as [Ho Hc].
    assert (WA : exists L2 k2, In (L2,k2) (accs tr i2) /\ writes k2 = true /\ fst L2 = o2 /\ exists rr, snd L2 = s2 ++ rr /\ (s <> [] -> rr = [])).
    { destruct Cond as [[_ (k&A&Wk&_)]|(Es0&(rr&k&A&Wk)&_)].
      - exists (o2,s2), k. repeat split; auto. exists []. rewrite app_nil_r. auto.
      - exists (o2, s2 ++ Dr :: rr), k. repeat split; auto. exists (Dr :: rr). split; [reflexivity|]. intros; congruence. }
    destruct WA as (L2&k2&A2&Wk2&Fo&rr&Fs&Frr).
    destruct (tok_cases _ (ch_tok _ _ Cr Tz)) as [[Lr' [Kr _]]|[Wr _]].
    + pose proof (root_name _ _ Kr Br) as Er.
      assert (Lri : r < i2) by lia.
      pose proof (@HD r i2 _ L2 k2 Kr Lri Vr A2) as B. rewrite Xr in B.
      enough (breaks true (wide tr r) Lr' L2 k2 = true) by congruence.
      rewrite Ep2 in Ho, Hc. cbn in Ho, Hc.
      assert (HsF : Lr' = (o2, map F (snd (des tr r)))) by (rewrite Er, Ho; reflexivity).
      destruct L2 as [oL sL]. cbn [fst snd] in Fo, Fs. subst oL sL.
      destruct Hc as [[w Hw]|[w Hw]].
      * destruct s as [|f s'].
        -- apply breaks_below; [exact Wk2|]. rewrite HsF, Es2.
           assert (Pre : exists v, fs2 = snd (des tr r) ++ v).
           { rewrite papp_nil, Ep2 in Above. unfold papp in Above. cbn in Above. injection Above as _ Q. eauto. }
           destruct Pre as [v ->]. rewrite map_app, <- app_assoc. apply lpref_app.
        -- rewrite (Frr ltac:(discriminate)), app_nil_r. apply breaks_fcomp; [exact Wk2|].
           exists o2, [], fs2, (snd (des tr r)). cbn [app]. rewrite HsF, Es2. repeat split; auto. left; eauto.
      * apply breaks_below; [exact Wk2|]. rewrite HsF, Es2, Hw, map_app, <- app_assoc. apply lpref_app.
    + assert (Nr : r < i2) by lia.
      pose proof (@HN r i2 (o2,s2) kd Wr Xr Nr Vr Acc Ak Nm) as O.
      assert (plc (st tr i2) (o2,s2) = p2) as Pl by (unfold plc; rewrite E2; reflexivity).
      rewrite Pl in O. destruct Hc as [[w Hw]|[w Hw]].
      * rewrite (@overlap_l p2 (des tr r) w) in O; [discriminate|].
        rewrite (surjective_pairing (des tr r)). unfold papp. rewrite Ho, Hw. reflexivity.
      * rewrite (@overlap_r p2 (des tr r) w) in O; [discriminate|].
        rewrite (surjective_pairing p2). unfold papp. rewrite Ho, Hw. reflexivity.
  - (* (c) both through references *)
    subst ds1 ds2. destruct Cond as [[C _]|(Es0 & (rr&kw&Aw&Wkw) & _ & T2y2 & Dy)]; [discriminate|]. cbn [fst snd] in Aw. subst s. rewrite papp_nil in *.
    cbn in T2y. rewrite Xy in T2y. cbn in T2y. apply andb_prop in T2y. destruct T2y as [All _].
    apply andb_prop in All. destruct All as [Xz1 _].
    cbn in T2y2. rewrite Xy in T2y2. cbn in T2y2. apply andb_prop in T2y2. destruct T2y2 as [All2 T2z2].
    apply andb_prop in All2. destruct All2 as [Xz2 _].
    destruct (mem_tok _ _ _ Kz1) as [Lz1 Tz1]. destruct (mem_tok _ _ _ Kz2) as [Lz2 Tz2].
    assert (Vz1 : live tr X z1 i2) by (eapply live_anc; [apply Vds1; left; reflexivity|exact Lv]).
    assert (Dz2 : In z2 (derefs tr i2)).
    { destruct (accs_derefs _ _ _ _ _ Acc E2) as (_&I&_). apply I. left. reflexivity. }
    pose proof (live_deref _ _ Dz2 (acc_bound _ _ _ Acc)) as Vz2.
    assert (P1 : p1 = papp (des tr z1) h1) by (rewrite Ep1, dsm_des by exact Lz1; reflexivity).
    assert (P2 : p1 = papp (des tr z2) h2) by (rewrite Same, Ep2, dsm_des by exact Lz2; reflexivity).
    assert (Ov : overlap (des tr z1) (des tr z2) = true) by (rewrite P1 in P2; eapply overlap_common; eauto).
    assert (Wz : storing_way tr (z1 :: d1) \/ storing_way tr (z2 :: d2)).
    { destruct Wy as [Q|Q]; [left|right]; exact (proj2 Q Xy). }
    assert (Chain : ch tr z1 z2 \/ ch tr z2 z1).
    { assert (M : Nat.max z1 z2 < i2) by lia. apply xor_any; auto.
      - exact (proj2 (IH _ M)).
      - apply live_le with i2; [exact Vz1|lia].
      - apply live_le with i2; [exact Vz2|lia].
      - unfold xm. destruct Wz as [Q|Q]; rewrite (proj1 Q), ?Xz1, ?Xz2, ?orb_true_r; reflexivity. }
    assert (P2w : wpath i2 (o2,pre2) d2 z2 []).
    { apply (@wpath_of i2 (o2, s2 ++ Dr :: rr) kw pre2 (map F h2 ++ Dr :: rr) q2 d2 z2 Aw Wkw); cbn [fst snd]; auto.
      rewrite Es2, <- app_assoc. reflexivity. }
    assert (Len2 : length pre2 < length s2) by (rewrite Es2, app_length; cbn; lia).
    assert (Len1 : length pre1 < length s1) by (rewrite Es1, app_length; cbn; lia).
    assert (LcI : forall h, h = h1 -> lc tr i1 = Some (o1, pre1 ++ Dr :: (map F h ++ Dr :: r1))).
    { intros h ->. rewrite Lc, Es1, <- app_assoc. reflexivity. }
    destruct (Nat.eq_dec z1 z2) as [Q|Nz].
    + subst z2.
      assert (h1 = h2) as Hh by (rewrite P1 in P2; eapply papp_inj; eauto). subst h2.
      assert (R : (o1,pre1) = (o2,pre2)).
      { pose proof (@IHn (n-1) ltac:(lia) i1 o1 pre1 _ q1 d1 z1 (o2,pre2) q2 d2 [] (LcI _ eq_refl) Sc Le Lv E1' Kz1 Xz1 E2') as R.
        rewrite papp_nil in R. cbn [fst snd map] in R. rewrite app_nil_r in R.
        apply R; [exact Kz2|exact P2w|exact Wz|lia|intros Q; specialize (Ls Q); lia]. }
      injection R as -> ->. rewrite Es1, Es2, app_nil_r. reflexivity.
    + exfalso.
      destruct Chain as [C|C].
      * (* z1 above z2 *)
        destruct (child_of _ _ C Nz) as (e&oe&pe&he&q0&de&Be&Ce&Ke&Ee&Ze&Des&Lze).
        assert (Xe : excl tr e = true) by (exact (ch_excl _ _ Ce Xz2)).
        assert (Le2 : e <= z2) by (apply ch_le; exact Ce).
        assert (Ve : live tr X e i2) by (eapply live_anc; [exact (ch_anc _ _ Ce)|exact Vz2]).
        assert (Se : wide tr e = true) by (apply excl_wide; exact Xe).
        assert (We : storing_way tr (z1 :: de) \/ storing_way tr (z1 :: d1)).
        { destruct Wz as [Q|Q]; [right; exact Q|left].
          exact (way_through _ _ _ _ _ _ _ Ke Ee Ze (ch_ps _ _ Ce (proj1 Q))). }
        assert (R : (oe,pe) = (o1,pre1)).
        { destruct (Nat.eq_dec i1 i2) as [Q|Q].
          - (* same event: the earlier one is e *)
            assert (P1w : wpath i1 (o1,pre1) d1 z1 []).
            { apply (@wpath_make i1 (o1, pre1 ++ Dr :: (map F h1 ++ Dr :: r1)) pre1 (map F h1 ++ Dr :: r1) q1 d1 z1 (LcI _ eq_refl) Sc eq_refl E1' Kz1). }
            assert (Lei : e <= i1) by lia.
            pose proof (@IHn (n-1) ltac:(lia) e oe pe _ q0 de z1 (o1,pre1) q1 d1 [] Ke Se) as R. rewrite <- Q in R.
            rewrite papp_nil in R. cbn [fst snd map] in R. rewrite app_nil_r in R.
            apply R; [lia|apply live_le with i2; [exact Ve|lia]|exact Ee|exact Ze|exact Xz1|exact E1'|exact Kz1|exact P1w|exact We|specialize (Ls Q); lia|intros; lia].
          - assert (Li : i1 < i2) by lia.
            eapply (@same_locus (Nat.max e i1)) with (a:=e) (b:=i1).
            + intros j m Lj. exact (proj1 (IH j ltac:(lia)) m).
            + exact Ke.
            + exact (LcI _ eq_refl).
            + exact Se.
            + exact Sc.
            + lia.
            + apply live_le with i2; [exact Ve|lia].
            + apply live_le with i2; [exact Lv|lia].
            + exact Ee.
            + exact Ze.
            + exact E1'.
            + exact Kz1.
            + exact Xz1.
            + exact We. }
        injection R as -> ->.
        assert (Pre : exists w, h1 = he ++ w).
        { destruct (ch_des _ _ Ce) as [sz Sz]. rewrite Des, papp_papp in Sz.
          assert (Q : papp (des tr z1) h1 = papp (des tr z1) ((he ++ sz) ++ h2)).
          { rewrite <- P1, P2, Sz, papp_papp. reflexivity. }
          apply papp_inj in Q. rewrite <- app_assoc in Q. eauto. }
        destruct Pre as [w Hw].
        assert (Ne : e <> i1).
        { intros ->. assert (K : s1 ++ Dr :: r1 = pre1 ++ Dr :: map F he) by congruence. rewrite Es1, <- app_assoc in K. apply app_inv_head in K. cbn in K. injection K as K.
          assert (Wn : names (map F h1 ++ Dr :: r1) = true) by (rewrite K; apply names_F).
          unfold names in Wn. rewrite existsb_app in Wn. cbn in Wn. rewrite orb_true_r in Wn. discriminate. }
        apply (@interfere e i1 _ _ Ke Lc Ne).
        -- apply live_le with i2; [exact Ve|lia].
        -- apply live_le with i2; [exact Lv|lia].
        -- exact Se.
        -- exact Sc.
        -- left. split; [exact Xe|]. left. rewrite Es1, Hw, map_app, <- app_assoc. cbn [app]. apply lpref_under.
      * (* z2 above z1 *)
        assert (Nz' : z2 <> z1) by congruence.
        destruct (child_of _ _ C Nz') as (e&oe&pe&he&q0&de&Be&Ce&Ke&Ee&Ze&Des&Lze).
        assert (Xe : excl tr e = true) by (exact (ch_excl _ _ Ce Xz1)).
        assert (Le1 : e <= z1) by (apply ch_le; exact Ce).
        assert (Ve : live tr X e i2) by (eapply live_anc; [exact (ch_anc _ _ Ce)|exact Vz1]).
        assert (Se : wide tr e = true) by (apply excl_wide; exact Xe).
        assert (We : storing_way tr (z2 :: de) \/ storing_way tr (z2 :: d2)).
        { destruct Wz as [Q|Q]; [left|right; exact Q].
          exact (way_through _ _ _ _ _ _ _ Ke Ee Ze (ch_ps _ _ Ce (proj1 Q))). }
        assert (R : (oe,pe) = (o2,pre2)).
        { assert (Lei : e <= i2) by lia.
          pose proof (@IHn (n-1) ltac:(lia) e oe pe _ q0 de z2 (o2,pre2) q2 d2 [] Ke Se Lei Ve Ee Ze Xz2 E2') as R.
          rewrite papp_nil in R. cbn [fst snd map] in R. rewrite app_nil_r in R.
          apply R; [exact Kz2|exact P2w|exact We|lia|intros; lia]. }
        injection R as -> ->.
        assert (Pre : exists w, h2 = he ++ w).
        { destruct (ch_des _ _ Ce) as [sz Sz]. rewrite Des, papp_papp in Sz.
          assert (Q : papp (des tr z2) h2 = papp (des tr z2) ((he ++ sz) ++ h1)).
          { rewrite <- P2, P1, Sz, papp_papp. reflexivity. }
          apply papp_inj in Q. rewrite <- app_assoc in Q. eauto. }
        destruct Pre as [w Hw].
        assert (Lei : e < i2) by lia.
        pose proof (@HD e i2 _ (o2, s2 ++ Dr :: rr) kw Ke Lei Ve Aw) as B. rewrite Xe, breaks_below in B; [discriminate|exact Wkw|].
        rewrite Es2, Hw, map_app, <- app_assoc. cbn [app]. apply lpref_under.
Qed.

Lemma XOR_step : forall d, (forall j n, j <= d -> N_at j n) -> XOR_at d.
Proof.
  intros d HNt c Lt Tc Td Vc Vd Ex Ov.
  assert (Both : forall a b, ch tr a c -> ch tr b d -> overlap (des tr a) (des tr b) = true).
  { intros a b A B. destruct (ch_des _ _ A) as [sa Sa]. destruct (ch_des _ _ B) as [sb Sb].
    rewrite Sa, Sb in Ov. exact (overlap_mono _ _ _ _ Ov). }
  destruct (@fork (c+d) c d (le_n _)) as [C|[C|[(z&c1&d1&B1&B2&C1&C2&Ne)|(r1&r2&B1&B2&C1&C2&Ne)]]].
  - exact C.
  - apply ch_le in C. lia.
  - exfalso.
    assert (Pcd : stor tr c1 = true \/ stor tr d1 = true).
    { unfold xm in Ex. apply orb_true_iff in Ex. destruct Ex as [E|E]; apply andb_prop in E; destruct E as [E E'];
        [right; exact (ch_ps _ _ C2 E')|left; exact (ch_ps _ _ C1 E)]. }
    pose proof (xm_xw _ _ Ex) as Ex0.
    assert (Sb : wide tr c1 = true /\ wide tr d1 = true /\ (excl tr c1 = true \/ excl tr d1 = true)).
    { unfold xw in Ex0. rename Ex into ExN. rename Ex0 into Ex. apply orb_true_iff in Ex. destruct Ex as [E|E]; apply andb_prop in E; destruct E as [E E'].
      - repeat split; [exact (ch_wide _ _ C1 (excl_wide _ E))|exact (ch_wide _ _ C2 E')|left; exact (ch_excl _ _ C1 E)].
      - repeat split; [exact (ch_wide _ _ C1 E)|exact (ch_wide _ _ C2 (excl_wide _ E'))|right; exact (ch_excl _ _ C2 E')]. }
    destruct Sb as (Sc1&Sd1&Xx).
    destruct (base_shape _ _ B1) as (o1&pre1&h1&q1&s1'&L1&E1&K1&D1&Lz1&Tz&_).
    destruct (base_shape _ _ B2) as (o2&pre2&h2&q2&s2'&L2&E2&K2&D2&Lz2&_).
    assert (Xz : excl tr z = true).
    { destruct Xx as [E|E]; [eapply H3 with (t:=c1)|eapply H3 with (t:=d1)]; eauto; congruence. }
    assert (V1 : live tr X c1 d) by (eapply live_anc; [exact (ch_anc _ _ C1)|exact Vc]).
    assert (V2 : live tr X d1 d) by (eapply live_anc; [exact (ch_anc _ _ C2)|exact Vd]).
    assert (M1 : c1 <= d) by (apply ch_le in C1; lia).
    assert (M2 : d1 <= d) by (apply ch_le in C2; lia).
    assert (R : (o1,pre1) = (o2,pre2)).
    { eapply (@same_locus d HNt) with (a:=c1) (b:=d1); [exact L1|exact L2|exact Sc1|exact Sd1|lia|apply live_le with d; [exact V1|lia]
        |apply live_le with d; [exact V2|lia]|exact E1|exact K1|exact E2|exact K2|exact Xz|].
      destruct Pcd as [P|P]; [left; exact (way_through _ _ _ _ _ _ _ L1 E1 K1 P)|right; exact (way_through _ _ _ _ _ _ _ L2 E2 K2 P)]. }
    injection R as -> ->.
    assert (Cp : comp h1 h2).
    { pose proof (Both c1 d1 C1 C2) as O. rewrite D1, D2 in O.
      exact (comp_under _ _ _ (lc_vf_end _ _ _ _ L1) (lc_vf_end _ _ _ _ L2) O). }
    assert (FC : fcomp (o2, pre2 ++ Dr :: map F h1) (o2, pre2 ++ Dr :: map F h2)).
    { exists o2, (pre2 ++ [Dr]), h1, h2. rewrite <- !app_assoc. cbn. auto. }
    apply (@interfere c1 d1 _ _ L1 L2 Ne).
    + apply live_le with d; [exact V1|lia].
    + apply live_le with d; [exact V2|lia].
    + exact Sc1.
    + exact Sd1.
    + destruct (fcomp_fpref FC) as [G|G]; destruct Xx as [E|E]; [left|right|left|right]; split; auto using fpref_lpref.
  - exfalso.
    assert (V1 : live tr X r1 d) by (eapply live_anc; [exact (ch_anc _ _ C1)|exact Vc]).
    assert (V2 : live tr X r2 d) by (eapply live_anc; [exact (ch_anc _ _ C2)|exact Vd]).
    assert (M1 : r1 <= d) by (apply ch_le in C1; lia).
    assert (M2 : r2 <= d) by (apply ch_le in C2; lia).
    assert (Xn : xm tr r1 r2 = true).
    { unfold xm in Ex |- *. apply orb_true_iff in Ex. apply orb_true_iff. destruct Ex as [E|E]; apply andb_prop in E; destruct E as [E E'];
        [left; rewrite (ch_excl _ _ C1 E), (ch_ps _ _ C2 E')|right; rewrite (ch_ps _ _ C1 E), (ch_excl _ _ C2 E')]; reflexivity. }
    pose proof (xm_xw _ _ Ex) as Ex0.
    assert (Sb : wide tr r1 = true /\ wide tr r2 = true /\ (excl tr r1 = true \/ excl tr r2 = true)).
    { unfold xw in Ex0. rename Ex into ExN. rename Ex0 into Ex. apply orb_true_iff in Ex. destruct Ex as [E|E]; apply andb_prop in E; destruct E as [E E'].
      - repeat split; [exact (ch_wide _ _ C1 (excl_wide _ E))|exact (ch_wide _ _ C2 E')|left; exact (ch_excl _ _ C1 E)].
      - repeat split; [exact (ch_wide _ _ C1 E)|exact (ch_wide _ _ C2 (excl_wide _ E'))|right; exact (ch_excl _ _ C2 E')]. }
    destruct Sb as (Sr1&Sr2&Xx).
    assert (Xm : xw r1 r2 = true).
    { unfold xw. rewrite Sr1, Sr2. destruct Xx as [->| ->]; rewrite ?orb_true_r; reflexivity. }
    assert (T1' : tok tr r1 = true) by (exact (ch_tok _ _ C1 Tc)).
    assert (T2' : tok tr r2 = true) by (exact (ch_tok _ _ C2 Td)).
    pose proof (Both r1 r2 C1 C2) as Ov'.
    assert (Wo : wild tr r1 || wild tr r2 = true -> False).
    { intros Wd.
      assert (Go : forall a b, a < b -> tok tr a = true -> tok tr b = true -> base tr a = None -> base tr b = None ->
        wild tr a || wild tr b = true -> xm tr a b = true -> live tr X a d -> live tr X b d -> b <= d ->
        overlap (des tr a) (des tr b) = true -> False).
      { intros a b L Ta Tb Ba Bb Wab Xab Va Vb Mb O. rewrite (@HR a b L Ta Tb Ba Bb Wab Xab) in O; [discriminate| |];
          apply live_le with d; auto. }
      destruct (Nat.lt_total r1 r2) as [L|[E|L]]; [|congruence|].
      - exact (Go r1 r2 L T1' T2' B1 B2 Wd Xn V1 V2 M2 Ov').
      - apply (Go r2 r1 L T2' T1' B2 B1); [rewrite orb_comm; exact Wd|rewrite xm_sym; exact Xn|exact V2|exact V1|exact M1|].
        rewrite overlap_sym. exact Ov'. }
    destruct (tok_cases _ T1') as [[L1 [K1 _]]|[Wd _]]; [|apply Wo; rewrite Wd; reflexivity].
    destruct (tok_cases _ T2') as [[L2 [K2 _]]|[Wd _]]; [|apply Wo; rewrite Wd; apply orb_true_r].
    pose proof (root_name _ _ K1 B1) as R1. pose proof (root_name _ _ K2 B2) as R2.
    pose proof (overlap_spec _ _ (root_vf _ _ K1 B1) (root_vf _ _ K2 B2) Ov') as Pre.
    assert (FC : fcomp L1 L2).
    { destruct Pre as [[w Ww]|[w Ww]]; rewrite R1, R2, Ww; unfold papp; cbn [fst snd].
      - exists (fst (des tr r1)), [], (snd (des tr r1)), (snd (des tr r1) ++ w). cbn [app]. repeat split; auto. left; eauto.
      - exists (fst (des tr r2)), [], (snd (des tr r2) ++ w), (snd (des tr r2)). cbn [app]. repeat split; auto. right; eauto. }
    apply (@interfere r1 r2 _ _ K1 K2 Ne).
    + apply live_le with d; [exact V1|lia].
    + apply live_le with d; [exact V2|lia].
    + exact Sr1.
    + exact Sr2.
    + destruct (fcomp_fpref FC) as [G|G]; destruct Xx as [E|E]; [left|right|left|right]; split; auto using fpref_lpref.
Qed.

(** the one strong induction: at every time, (N) for every length, and (XOR) for the token made then *)
Theorem N_XOR : forall i, (forall n, N_at i n) /\ XOR_at i.
Proof.
  induction i as [i IH] using (well_founded_induction lt_wf).
  assert (A : forall n, N_at i n) by (apply N_step; exact IH).
  split; [exact A|]. apply XOR_step. intros j n L.
  destruct (Nat.eq_dec j i) as [->|N]; [apply A|]. apply IH. lia.
Qed.

Theorem xor_holds : XOR tr X.
Proof. intros a b L Ta Tb Va Vb E O. exact (proj2 (N_XOR b) a L Ta Tb Va Vb E O). Qed.

Theorem s2_holds : S2 tr X.
Proof.
  intros t i l kd q ds Tt Xt Lt Lv Acc Sk E Ov. assert (Wk : writes kd = true) by (destruct kd; try discriminate Sk; reflexivity).
  pose proof (acc_bound _ _ _ Acc) as Bi.
  destruct l as [o sp]. pose proof E as E'. unfold evl in E'. cbn [fst snd] in E'.
  destruct (eval_shape _ _ _ _ _ E') as [[D0 [fs [Es Eq]]]|(u&du&pre&g&q0&Ed&Es&E0&Ku&Eq)].
  - (* by name: the root of t is disturbed *)
    exfalso. destruct (ch_root t) as (r&Cr&Br). pose proof (ch_le _ _ Cr) as Lr. pose proof (ch_excl _ _ Cr Xt) as Xr.
    pose proof (live_anc _ _ _ (ch_anc _ _ Cr) Lv) as Vr.
    assert (Ovr : overlap q (des tr r) = true).
    { destruct (ch_des _ _ Cr) as [sr S]. rewrite S in Ov. apply (overlap_mono q (des tr r) [] sr). rewrite papp_nil. exact Ov. }
    assert (Nm : names sp = true) by (rewrite Es; apply names_F).
    destruct (tok_cases _ (ch_tok _ _ Cr Tt)) as [[Lr' [Kr _]]|[Wr _]].
    + pose proof (root_name _ _ Kr Br) as Er.
      assert (Vq : viewfree (snd q) = true -> exists a b, papp (des tr r) a = papp q b).
      { intros Vq. rewrite overlap_sym in Ovr. destruct (overlap_spec _ _ (root_vf _ _ Kr Br) Vq Ovr) as [[w Ww]|[w Ww]].
        - exists w, []. rewrite papp_nil. symmetry; exact Ww.
        - exists [], w. rewrite papp_nil. exact Ww. }
      destruct Vq as (a&b&Q).
      { rewrite Eq. unfold papp. cbn. exact (main_lfree _ _ _ Acc o fs (f_equal (pair o) Es)). }
      destruct (above_comp _ _ _ _ Q) as [Ho Hc].
      assert (FC : fcomp (o,sp) Lr').
      { rewrite Es, Er. rewrite Eq in Ho, Hc. cbn in Ho, Hc. exists o, [], fs, (snd (des tr r)). cbn [app]. rewrite Ho.
        repeat split; auto. apply comp_sym; exact Hc. }
      assert (Lri : r < i) by lia.
      pose proof (@HD r i _ (o,sp) kd Kr Lri Vr Acc) as B. rewrite Xr, breaks_fcomp in B; [discriminate|exact Wk|exact FC].
    + assert (Nr : r < i) by lia.
      pose proof (@HN r i (o,sp) kd Wr Xr Nr Vr Acc ltac:(destruct kd; try discriminate Sk; reflexivity) Nm) as O.
      assert (plc (st tr i) (o,sp) = q) as Pl by (unfold plc; rewrite E; reflexivity). rewrite Pl in O.
      rewrite Ovr in O. discriminate.
  - (* through u *)
    subst ds. exists u, du. split; [reflexivity|].
    destruct (mem_tok _ _ _ Ku) as [Lu Tu].
    destruct (accs_derefs _ _ _ _ _ Acc E) as (T2u&Der&_).
    pose proof (Der u (or_introl eq_refl)) as Du. pose proof (live_deref _ _ Du Bi) as Vu.
    pose proof (HW _ _ _ _ _ Acc ltac:(destruct kd; try discriminate Sk; reflexivity) E) as Wu. cbn in Wu. pose proof (stor_wide _ (proj1 Wu)) as Su.
    assert (Q : q = papp (des tr u) g) by (rewrite Eq, dsm_des by exact Lu; reflexivity).
    assert (Ov' : overlap (des tr t) (des tr u) = true).
    { rewrite Q in Ov. rewrite overlap_sym. apply (overlap_mono (des tr u) (des tr t) g []). rewrite papp_nil. exact Ov. }
    assert (Chain : ch tr t u \/ ch tr u t).
    { assert (Bm : Nat.max t u <= i) by lia. apply xor_any; auto.
      - exact (proj2 (N_XOR _)).
      - apply live_le with i; [exact Lv|lia].
      - apply live_le with i; [exact Vu|lia].
      - unfold xm. rewrite Xt, (proj1 Wu). reflexivity. }
    destruct Chain as [C|C]; [exact C|].
    destruct (Nat.eq_dec u t) as [->|Nu]; [constructor|].
    exfalso.
    destruct (child_of _ _ C Nu) as (a&oa&pa&ha&q1&da&Ba&Ca&Ka&Ea&Za&Desa&Lza).
    assert (Xa : excl tr a = true) by (exact (ch_excl _ _ Ca Xt)).
    assert (Sa : wide tr a = true) by (apply excl_wide; exact Xa).
    assert (Xu : excl tr u = true) by (eapply H3 with (t:=a); eauto; congruence).
    assert (Le : a <= t) by (apply ch_le; exact Ca).
    assert (Va : live tr X a i) by (eapply live_anc; [exact (ch_anc _ _ Ca)|exact Lv]).
    assert (R : (oa,pa) = (o,pre)).
    { assert (Lai : a <= i) by lia.
      pose proof (@wpath_of i (o,sp) kd pre (map F g) q0 du u Acc Wk Es E0 Ku) as P. cbn [fst] in P.
      pose proof (proj1 (N_XOR i) (length pre) a oa pa _ q1 da u (o,pre) q0 du [] Ka Sa Lai Va Ea Za Xu E0) as R.
      rewrite papp_nil in R. cbn [fst snd map] in R. rewrite app_nil_r in R.
      apply R; [exact Ku|exact P|right; exact Wu|cbn; lia|intros; lia]. }
    injection R as -> ->.
    assert (Cp : comp g ha).
    { destruct (ch_des _ _ Ca) as [sa S]. rewrite Desa, papp_papp in S. rewrite Q, S in Ov.
      assert (Ov2 : overlap (papp (des tr u) g) (papp (des tr u) ha) = true).
      { apply (overlap_mono (papp (des tr u) g) (papp (des tr u) ha) [] sa). rewrite papp_nil, papp_papp. exact Ov. }
      refine (comp_under _ _ _ _ (lc_vf_end _ _ _ _ Ka) Ov2).
      unfold accs in Acc. destruct (nth_error tr i) as [e|] eqn:Ei; [|destruct Acc].
      assert (A : forall l0, In l0 (loci tr i) -> lfree l0 = true) by exact (H5 i).
      unfold accs_e in Acc. apply in_flat_map in Acc. destruct Acc as ([l0 k0]&J&K). unfold expand in K.
      assert (lfree l0 = true) as F0. { apply A. unfold loci. rewrite Ei. apply in_map_iff. exists (l0,k0). auto. }
      assert (exists r, snd l0 = sp ++ r) as [r R].
      { destruct K as [K|K]; [injection K as -> _; exists []; cbn; rewrite app_nil_r; reflexivity|].
        apply in_map_iff in K. destruct K as (p&K&Ip). injection K as _ <- _. exact (dprefs_pref _ _ Ip). }
      unfold lfree in F0. rewrite R, Es, forallb_app, forallb_app in F0. apply andb_prop in F0. destruct F0 as [F0 _].
      apply andb_prop in F0. destruct F0 as [_ F0]. cbn [forallb] in F0. rewrite viewfree_F in F0. exact F0. }
    assert (Lai : a < i) by lia.
    pose proof (@HD a i _ (o,sp) kd Ka Lai Va Acc) as B. rewrite Xa, breaks_fcomp in B; [discriminate|exact Wk|].
    exists o, (pre ++ [Dr]), g, ha. rewrite Es, <- !app_assoc. cbn. auto.
Qed.
End Sound.

(** the theorem *)
Theorem staccato_runs : forall tr X,
  Valid tr -> T1 tr -> T2 tr -> T3 tr -> T4 tr -> T5 tr -> W tr -> Hname tr X -> Hvouch tr -> Hroot tr X -> D7 tr X -> XOR tr X /\ S2 tr X.
Proof. intros. split; [eapply xor_holds|eapply s2_holds]; eauto. Qed.
End WithLayout.

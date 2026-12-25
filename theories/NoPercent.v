(** NoPercent.v -- soundness without any mention of honesty, for programmes that make no managed reference from `%`.
    [no_percent]: no statement of the programme is [SMng] (a making of a managed reference from `%`), [SRSet], [SRPut] or [SRTake] (the
    stores and loads through `%`).  Then no run has [EWild], and none has [EAdopt] either: every cell that holds a token was stored by the
    origin of its own object, so no load is by another origin. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest RunToTrace.
From Staccato Require Import Prefix TameRuns.

From Staccato Require VouchedEvents.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ====================== the syntactic check ====================== *)
Fixpoint no_mng (s:stmt) : bool :=
  match s with
  | SMng _ _ _ | SRSet _ _ | SRPut _ _ _ | SRTake _ _ _ _ => false
  | SIf a b => forallb no_mng a && forallb no_mng b
  | SLoop b | SBlk b | SLab _ b => forallb no_mng b
  | _ => true end.
Definition no_percent (P:prog) : bool := forallb (fun g => forallb no_mng (body g)) P.

Definition Keeps (m:nat) (x:stmt) : Prop :=
  no_mng x = true -> forall vis cnt, forallb no_mng (fst (fst (b_stmt m x vis cnt))) = true.
Lemma b_list_keeps : forall m l, Forall (Keeps m) l -> forallb no_mng l = true -> forall vis cnt, forallb no_mng (fst (b_list (b_stmt m) l vis cnt)) = true.
Proof. intros m l F. induction F as [|x r Hx _ IH]; intros H vis cnt; [reflexivity|].
  cbn [forallb] in H. apply andb_prop in H as [X R]. cbn [b_list]. specialize (Hx X vis cnt).
  destruct (b_stmt m x vis cnt) as [[s' v1] c1]. cbn [fst] in Hx. fold (b_list (b_stmt m)). specialize (IH R v1 c1).
  destruct (b_list (b_stmt m) r v1 c1) as [r' c2]. cbn [fst] in *. rewrite forallb_app, Hx, IH. reflexivity. Qed.
Lemma no_mng_b : forall m s, Keeps m s.
Proof.
  intros m. fix IH 1. intros s.
  assert (L : forall l:list stmt, Forall (Keeps m) l -> forallb no_mng l = true -> forall vis cnt,
              forallb no_mng (fst (b_list (b_stmt m) l vis cnt)) = true) by exact (b_list_keeps m).
  destruct s; intros H vis cnt; cbn [b_stmt]; try (unfold bobj; reflexivity); try discriminate H.
  - cbn [no_mng] in H. apply andb_prop in H as [H1 H2].
    assert (Fa : Forall (Keeps m) a) by (induction a; constructor; [apply IH|apply IHa; cbn [forallb] in H1; apply andb_prop in H1; tauto]).
    assert (Fb : Forall (Keeps m) b) by (induction b; constructor; [apply IH|apply IHb; cbn [forallb] in H2; apply andb_prop in H2; tauto]).
    pose proof (L a Fa H1 vis cnt) as A. destruct (b_list (b_stmt m) a vis cnt) as [a' c1].
    pose proof (L b Fb H2 vis c1) as B. destruct (b_list (b_stmt m) b vis c1) as [b' c2]. cbn [fst] in *. cbn [forallb no_mng]. rewrite A, B. reflexivity.
  - cbn [no_mng] in H.
    assert (Fb : Forall (Keeps m) b) by (induction b; constructor; [apply IH|apply IHb; cbn [forallb] in H; apply andb_prop in H; tauto]).
    pose proof (L b Fb H vis cnt) as B. destruct (b_list (b_stmt m) b vis cnt) as [b' c1]. cbn [fst] in *. cbn [forallb no_mng]. rewrite B. reflexivity.
  - cbn [no_mng] in H.
    assert (Fb : Forall (Keeps m) b) by (induction b; constructor; [apply IH|apply IHb; cbn [forallb] in H; apply andb_prop in H; tauto]).
    pose proof (L b Fb H vis cnt) as B. destruct (b_list (b_stmt m) b vis cnt) as [b' c1]. cbn [fst] in *. cbn [forallb no_mng]. rewrite B. reflexivity.
  - cbn [no_mng] in H.
    assert (Fb : Forall (Keeps m) b) by (induction b; constructor; [apply IH|apply IHb; cbn [forallb] in H; apply andb_prop in H; tauto]).
    pose proof (L b Fb H vis cnt) as B. destruct (b_list (b_stmt m) b vis cnt) as [b' c1]. cbn [fst] in *. cbn [forallb no_mng]. rewrite B. reflexivity.
Qed.
Lemma no_percent_res : forall P, no_percent P = true -> forall g, In g (map resolve_fn P) -> forallb no_mng (body g) = true.
Proof. intros P H g I. apply in_map_iff in I as (h & <- & I). unfold no_percent in H. rewrite forallb_forall in H. specialize (H _ I).
  cbn [resolve_fn body]. unfold resolve_body, b_block. apply b_list_keeps; [|exact H]. apply Forall_forall. intros x _. apply no_mng_b. Qed.

(* ====================== the books of a tame valid trace ====================== *)
Definition core (b:books) := (tst b, tn b, torig b, marks b).
Lemma core_book : forall b b' e, core b = core b' -> core (book b e) = core (book b' e).
Proof. intros [a1 a2 a3 a4 a5 a6 a7 a8] [c1 c2 c3 c4 c5 c6 c7 c8] e H. unfold core in H. cbn in H. injection H as -> -> -> ->. destruct e; reflexivity. Qed.
Lemma core_fold : forall l b b', core b = core b' -> core (fold_left book l b) = core (fold_left book l b').
Proof. induction l as [|e l IH]; intros b b' H; [exact H|]. cbn [fold_left]. apply IH. apply core_book. exact H. Qed.

Record Inv (b:books) : Prop := {
  i_orig : forall u o, alook (torig b) u = Some o -> u < tn b /\ o = ON (fst (dsm (tst b) u));
  i_mark : forall q m, mlook (marks b) q = Some m -> m = ON (fst q);
  i_held : forall q t, In (q,t) (sm (tst b)) -> mlook (marks b) q <> None }.
Lemma Inv_b0 : Inv b0.
Proof. constructor; cbn; [discriminate|discriminate|intros q t []]. Qed.

Lemma eval_obj : forall s sp p ds q ds', eval s sp p ds = Some (q,ds') ->
  (forall u r, ds = u :: r -> fst p = fst (dsm s u)) -> forall u r, ds' = u :: r -> fst q = fst (dsm s u).
Proof. intros s. induction sp as [|x sp IH]; intros p ds q ds' E H; cbn [eval] in E.
  - injection E as <- <-. exact H.
  - destruct x.
    + apply (IH _ _ _ _ E). intros u r X. exact (H u r X).
    + destruct (look (sm s) p) as [t|]; [|discriminate]. apply (IH _ _ _ _ E). intros u r X. injection X as <- _. reflexivity. Qed.
(** the origin of any way that can be followed is the origin of the object it reaches *)
Lemma porig_ok : forall b l p ds, Inv b -> evl (tst b) l = Some (p,ds) -> path_orig b l = ON (fst p) /\ plc (tst b) l = p.
Proof. intros b l p ds I E. unfold path_orig, plc. rewrite E. split; [|reflexivity]. destruct ds as [|u r]; [reflexivity|].
  destruct (alook (torig b) u) as [o|] eqn:A; [|reflexivity]. destruct (i_orig _ I _ _ A) as [_ ->]. f_equal. symmetry.
  unfold evl in E. eapply eval_obj with (u:=u) (r:=r) in E; [exact E| |reflexivity]. intros ? ? X. discriminate X. Qed.

Lemma pleqb_eq : forall p q, pleqb p q = true -> p = q.
Proof. intros [a p] [b q] H. unfold pleqb in H. cbn [fst snd] in H. apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst b. f_equal.
  revert q H2. induction p as [|x p IH]; intros [|y q] H; cbn [peqb] in H; try discriminate H; [reflexivity|].
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. subst y. f_equal. apply IH. exact H2. Qed.
Lemma pleqb_refl : forall p, pleqb p p = true.
Proof. intros [a p]. unfold pleqb. cbn [fst snd]. rewrite Nat.eqb_refl. induction p as [|x p IH]; [reflexivity|]. cbn [peqb]. rewrite Nat.eqb_refl. exact IH. Qed.
Lemma look_In : forall m q t, look m q = Some t -> In (q,t) m.
Proof. induction m as [|[p u] m IH]; intros q t H; [discriminate|]. cbn [look] in H. destruct (pleqb p q) eqn:E.
  - injection H as ->. apply pleqb_eq in E. subst p. left. reflexivity.
  - right. apply IH. exact H. Qed.
Lemma put_In : forall m q o p u, In (p,u) (put m q o) -> p = q \/ In (p,u) m.
Proof. intros m q [t|] p u H; cbn [put] in H.
  - destruct H as [H|H]; [injection H as <- _; left; reflexivity|]. right. unfold del in H. apply filter_In in H. tauto.
  - right. unfold del in H. apply filter_In in H. tauto. Qed.
Lemma del_In : forall m q p u, In (p,u) (del m q) -> In (p,u) m.
Proof. intros m q p u H. unfold del in H. apply filter_In in H. tauto. Qed.
Lemma mlook_cons_some : forall d o M q, mlook M q <> None -> mlook ((d,o)::M) q <> None.
Proof. intros d o M q H. cbn [mlook]. destruct (pleqb d q); [discriminate|exact H]. Qed.

(** one mark added, the memory changed at that cell only (or emptied) *)
Lemma marked : forall (M:list (Trace.place*origin)) (d:Trace.place) (m m':mem) ,
  (forall q m0, mlook M q = Some m0 -> m0 = ON (fst q)) ->
  (forall q t, In (q,t) m -> mlook M q <> None) ->
  (forall q t, In (q,t) m' -> q = d \/ In (q,t) m) ->
  (forall q m0, mlook ((d, ON (fst d))::M) q = Some m0 -> m0 = ON (fst q)) /\
  (forall q t, In (q,t) m' -> mlook ((d, ON (fst d))::M) q <> None).
Proof. intros M d m m' Mk Hd Sub. split.
  - intros q m0 H. cbn [mlook] in H. destruct (pleqb d q) eqn:E; [|apply Mk; exact H]. injection H as <-. apply pleqb_eq in E. subst. reflexivity.
  - intros q t H. destruct (Sub _ _ H) as [->|H']; [cbn [mlook]; rewrite pleqb_refl; discriminate|]. apply mlook_cons_some. eapply Hd; eauto. Qed.

(** a new token [tn b], designating a place of the object [ob] that is its origin *)
Lemma orig_new : forall b (p:Trace.place), Inv b -> forall u o,
  alook ((tn b, ON (fst p)) :: torig b) u = Some o -> u < S (tn b) /\ o = ON (fst (upd (dsm (tst b)) (tn b) p u)).
Proof. intros b p I u o H. cbn [alook] in H. unfold upd. destruct (Nat.eqb (tn b) u) eqn:E.
  - apply Nat.eqb_eq in E. subst u. rewrite Nat.eqb_refl. injection H as <-. split; [lia|reflexivity].
  - destruct (i_orig _ I _ _ H) as [L ->]. rewrite (proj2 (Nat.eqb_neq u (tn b))) by lia. split; [lia|reflexivity]. Qed.
Lemma orig_old : forall b, Inv b -> forall u o, alook (torig b) u = Some o -> u < S (tn b) /\ o = ON (fst (dsm (tst b) u)).
Proof. intros b I u o H. destruct (i_orig _ I _ _ H) as [L ->]. split; [lia|reflexivity]. Qed.

Lemma Inv_book : forall b e, Inv b -> tame e = true -> (forall l, In l (map fst (main_accs e)) -> evl (tst b) l <> None) -> Inv (book b e).
Proof.
  intros b e I T V. pose proof (i_mark _ I) as Mk. pose proof (i_held _ I) as Hd.
  assert (Ev : forall l, In l (map fst (main_accs e)) -> exists p, path_orig b l = ON (fst p) /\ plc (tst b) l = p).
  { intros l H. specialize (V _ H). destruct (evl (tst b) l) as [[p ds]|] eqn:E; [|congruence]. exists p. exact (porig_ok _ _ _ _ I E). }
  destruct e as [dst src x|dst x p|src dst|src dst|dst|l|q x p v|epq epx epp|dst|o]; try discriminate T.
  - destruct (Ev src (or_introl eq_refl)) as (ps & Os & Ps). destruct (Ev dst (or_intror (or_introl eq_refl))) as (pd & Od & Pd).
    destruct (marked (marks b) pd (sm (tst b)) (put (sm (tst b)) pd (Some (tn b))) Mk Hd (fun q t H => put_In _ _ _ _ _ H)) as [A B].
    unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm]; rewrite ?Os, ?Od, ?Ps, ?Pd.
    + apply orig_new. exact I. + exact A. + exact B.
  - destruct (Ev src (or_introl eq_refl)) as (ps & Os & Ps). destruct (Ev dst (or_intror (or_introl eq_refl))) as (pd & Od & Pd).
    destruct (marked (marks b) pd (sm (tst b)) (put (sm (tst b)) pd (look (sm (tst b)) ps)) Mk Hd (fun q t H => put_In _ _ _ _ _ H)) as [A B].
    unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm]; rewrite ?Os, ?Od, ?Ps, ?Pd.
    + apply orig_old. exact I. + exact A. + exact B.
  - destruct (Ev src (or_introl eq_refl)) as (ps & Os & Ps). destruct (Ev dst (or_intror (or_introl eq_refl))) as (pd & Od & Pd).
    assert (Sub : forall q t, In (q,t) (put (del (sm (tst b)) ps) pd (look (sm (tst b)) ps)) -> q = pd \/ In (q,t) (sm (tst b))).
    { intros q t H. apply put_In in H as [H|H]; [left; exact H|right; exact (del_In _ _ _ _ H)]. }
    destruct (marked (marks b) pd (sm (tst b)) _ Mk Hd Sub) as [A B].
    unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm]; rewrite ?Os, ?Od, ?Ps, ?Pd.
    + apply orig_old. exact I. + exact A. + exact B.
  - unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm].
    + apply orig_old. exact I. + exact Mk. + intros q t H. eapply Hd. exact (del_In _ _ _ _ H).
  - unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm]. + apply orig_old. exact I. + exact Mk. + exact Hd.
  - unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm]. + apply orig_old. exact I. + exact Mk. + exact Hd.
  - unfold book. constructor; cbn [torig tst tn marks exec1 sm dsm].
    + apply orig_old. exact I. + exact Mk. + intros q t H. unfold wipe in H. apply filter_In in H as [H _]. eapply Hd. exact H.
Qed.

(* ====================== the run ====================== *)
Definition tr (g:ghost) : trace := rev (evs g).
(** where the trace so far is valid, it is tame and the books satisfy [Inv] *)
Definition Q (g:ghost) : Prop :=
  core (bks g) = core (VouchedEvents.obk (tr g)) /\ (Valid (tr g) -> forallb tame (tr g) = true /\ Inv (bks g)).
Definition Steps (g g':ghost) : Prop := Q g -> Q g'.

Lemma Valid_prefix : forall a l, Valid (a ++ l) -> Valid a.
Proof. intros a l V i x H.
  assert (Li : i < length a). { unfold loci in H. destruct (nth_error a i) eqn:N; [|destruct H]. apply nth_error_Some. congruence. }
  assert (E : loci (a ++ l) i = loci a i) by (unfold loci; rewrite nth_error_app1 by exact Li; reflexivity).
  assert (F : st (a ++ l) i = st a i).
  { unfold st. rewrite firstn_app. replace (i - length a) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  rewrite <- F. apply V. rewrite E. exact H. Qed.
Lemma Valid_last : forall a e, Valid (a ++ [e]) -> forall l, In l (map fst (main_accs e)) -> evl (tst (VouchedEvents.obk a)) l <> None.
Proof. intros a e V l H. destruct (VouchedEvents.obk_st a) as [S _]. rewrite S.
  assert (N : nth_error (a ++ [e]) (length a) = Some e) by (rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity).
  assert (F : st (a ++ [e]) (length a) = st a (length a)).
  { unfold st. rewrite firstn_app, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  assert (W : evl (st (a ++ [e]) (length a)) l <> None) by (apply V; unfold loci; rewrite N; exact H).
  rewrite F in W. exact W. Qed.

Lemma Steps_refl : forall g, Steps g g. Proof. intros g H. exact H. Qed.
(** whatever leaves the events and the core of the books alone *)
Lemma Steps_same : forall g g1 g2, Steps g g1 -> evs g2 = evs g1 -> core (bks g2) = core (bks g1) -> Steps g g2.
Proof. intros g g1 g2 S E C H. destruct (S H) as [R G]. unfold Q, tr. rewrite E. split; [rewrite C; exact R|].
  intros V. destruct (G V) as [T I]. split; [exact T|]. unfold core in C. injection C as C1 C2 C3 C4.
  destruct I. constructor; rewrite ?C1, ?C2, ?C3, ?C4; assumption. Qed.
Lemma Q_emit1 : forall g e, tame e = true -> Steps g (emit g [e]).
Proof. intros g e T [R G]. assert (Et : tr (emit g [e]) = tr g ++ [e]) by (unfold tr, emit; cbn [evs]; rewrite rev_app_distr, rev_involutive; reflexivity).
  unfold Q. rewrite Et. cbn [emit bks fold_left]. rewrite VouchedEvents.obk_snoc. split; [apply core_book; exact R|].
  intros V. destruct (G (Valid_prefix _ _ V)) as [Tm I]. split.
  - rewrite forallb_app, Tm. cbn [forallb]. rewrite T. reflexivity.
  - apply Inv_book; [exact I|exact T|]. intros l H. assert (C : tst (bks g) = tst (VouchedEvents.obk (tr g))) by (unfold core in R; congruence).
    rewrite C. exact (Valid_last _ _ V l H). Qed.
Lemma emit_cons : forall g e l, emit g (e :: l) = emit (emit g [e]) l.
Proof. intros g e l. unfold emit. cbn [evs vm vstack nv rslot bks rev app fold_left]. rewrite <- app_assoc. reflexivity. Qed.
Lemma emit_nil : forall g, emit g [] = g.
Proof. intros [a b c d e f]. reflexivity. Qed.
Lemma Steps_emit : forall l g g1, Steps g g1 -> forallb tame l = true -> Steps g (emit g1 l).
Proof. induction l as [|e l IH]; intros g g1 S T; [rewrite emit_nil; exact S|]. cbn [forallb] in T. apply andb_prop in T as [T1 T2].
  rewrite emit_cons. apply IH; [|exact T2]. intros H. apply Q_emit1; [exact T1|]. apply S. exact H. Qed.
Lemma Steps_fresh : forall g g1 c g2, Steps g g1 -> gfresh g1 = (c, g2) -> Steps g g2.
Proof. intros g g1 c g2 S E. unfold gfresh in E. injection E as _ <-. eapply Steps_same; [exact S|reflexivity|reflexivity]. Qed.

(** the load: in a valid trace so far no load is by another origin *)
Lemma Steps_tload : forall g g1 lc g2 lc2, Steps g g1 -> tload g1 lc = (g2, lc2) -> Steps g g2.
Proof.
  intros g g1 lc g2 lc2 S E H. specialize (S H). destruct S as [R G]. unfold tload in E.
  destruct (evl (tst (bks g1)) lc) as [[q ds]|] eqn:Ev; [|injection E as <- _; split; assumption].
  destruct (look (sm (tst (bks g1))) q) as [y|] eqn:Lk; [|injection E as <- _; split; assumption].
  destruct (match mlook (marks (bks g1)) q with Some m => orig_eqb m (path_orig (bks g1) lc) | None => false end) eqn:C.
  { injection E as <- _. split; assumption. }
  assert (NV : forall a, Valid (tr g1 ++ a) -> False).
  { intros a V. destruct (G (Valid_prefix _ _ V)) as [_ I]. pose proof (i_held _ I _ _ (look_In _ _ _ Lk)) as Hh.
    destruct (mlook (marks (bks g1)) q) as [m|] eqn:M; [|congruence].
    rewrite (i_mark _ I _ _ M), (proj1 (porig_ok _ _ _ _ I Ev)) in C. cbn [orig_eqb] in C. rewrite Nat.eqb_refl in C. discriminate. }
  (* so the trace is already invalid, and stays so *)
  assert (Dead : forall g3 a, core (bks g3) = core (VouchedEvents.obk (tr g3)) -> tr g3 = tr g1 ++ a -> Q g3).
  { intros g3 a C3 E3. split; [exact C3|]. intros V. rewrite E3 in V. destruct (NV _ V). }
  assert (Grow : forall h l, core (bks h) = core (VouchedEvents.obk (tr h)) ->
             core (bks (emit h l)) = core (VouchedEvents.obk (tr (emit h l))) /\ tr (emit h l) = tr h ++ l).
  { intros h l Ch. assert (Et : tr (emit h l) = tr h ++ l) by (unfold tr, emit; cbn [evs]; rewrite rev_app_distr, rev_involutive; reflexivity).
    split; [|exact Et]. rewrite Et. cbn [emit bks]. unfold VouchedEvents.obk. rewrite fold_left_app. apply core_fold. exact Ch. }
  set (x := match nth_error (rev (evs g1)) y with Some (EMake _ _ x) | Some (EWild _ x _) | Some (EAdopt _ x _ _) | Some (EPut _ x _) => x | _ => TS end) in E.
  match type of E with (if ?c then _ else _) = _ => destruct c end.
  - injection E as <- _. unfold adopt. destruct (Grow g1 [EAdopt q x (dsm (tst (bks g1)) y) lc] R) as [A B]. eapply Dead; [exact A|exact B].
  - destruct (gfresh g1) as [c h] eqn:F. injection E as <- _. unfold adopt. unfold gfresh in F. injection F as _ <-.
    set (h := mkG (evs g1) (vm g1) (vstack g1) (Datatypes.S (nv g1)) (rslot g1) (bks g1)).
    set (cut := cut_evs lc q x (dsm (tst (bks g1)) y)). destruct (Grow h cut R) as [A B].
    destruct (Grow (emit h cut) [EAdopt (own_p c) x (dsm (tst (bks g1)) y) (if tx x then own_l c else lc)] A) as [A2 B2].
    eapply Dead; [exact A2|]. rewrite B2, B. change (tr h) with (tr g1). rewrite <- app_assoc. reflexivity.
Qed.

Lemma Steps_tres : forall e pl g g1 sg g2 lc r sg2, Steps g g1 -> tres e g1 pl sg = (g2, lc, r, sg2) -> Steps g g2.
Proof. intros e. induction pl as [o p|v p|c IH p]; intros g g1 sg g2 lc r sg2 S E; cbn [tres] in E.
  - injection E as <- _ _ _. exact S.
  - injection E as <- _ _ _. exact S.
  - destruct (tres e g1 c sg) as [[[h l0] r0] s0'] eqn:F. pose proof (IH _ _ _ _ _ _ _ S F) as S1.
    destruct r0 as [[l orig]|]; [|injection E as <- _ _ _; exact S1].
    destruct (cellv s0' l) as [[|k [o p0] lam f]|]; [injection E as <- _ _ _; exact S1| |injection E as <- _ _ _; exact S1].
    destruct k; try (destruct (tload h l0) as [h2 l2] eqn:L; injection E as <- _ _ _; exact (Steps_tload _ _ _ _ _ S1 L)).
    injection E as <- _ _ _. exact S1. Qed.
Lemma Steps_tplace : forall e pl g g1 sg g2 lc r sg2, Steps g g1 -> tplace e g1 pl sg = (g2, lc, r, sg2) -> Steps g g2.
Proof. intros. unfold tplace in *. eapply Steps_tres; eauto. Qed.

Lemma tame_move : forall a b k tk, forallb tame (move_ev a b k tk) = true.
Proof. intros a b k [k'|]; unfold move_ev; [destruct k, k'; reflexivity|destruct k; reflexivity]. Qed.
Lemma tame_mv : forall e g w d tk, forallb tame (mv_var e g w d tk) = true.
Proof. intros. unfold mv_var. destruct (vkd e w); [apply tame_move|reflexivity]. Qed.
Lemma Steps_def_new : forall g g1 v k tk mk, Steps g g1 -> (forall d, forallb tame (mk d) = true) -> Steps g (def_new g1 v k tk mk).
Proof. intros g g1 v k tk mk S T. unfold def_new. destruct tk as [k'|]; [|apply Steps_emit; [exact S|apply T]].
  destruct (kd_decays k k'); [|apply Steps_emit; [exact S|apply T]].
  destruct (gfresh g1) as [c h] eqn:F. apply Steps_emit; [exact (Steps_fresh _ _ _ _ S F)|]. rewrite forallb_app, T, tame_move. reflexivity. Qed.
Lemma Steps_load_ev : forall g g1 lc v k tk, Steps g g1 -> Steps g (load_ev g1 lc v k tk).
Proof. intros g g1 lc v k tk S.
  assert (A : Steps g (emit g1 (move_ev lc (vloc_ (vc g1 v)) k tk))) by (apply Steps_emit; [exact S|apply tame_move]).
  unfold load_ev. destruct k; try exact A. destruct tk as [[]|]; try exact A.
  destruct (gfresh g1) as [c h] eqn:F. apply Steps_emit; [exact (Steps_fresh _ _ _ _ S F)|]. cbn [forallb tame]. apply tame_move. Qed.
Lemma Steps_add_w : forall g g1, Steps g g1 -> Steps g (add_w g1).
Proof. intros g g1 S. eapply Steps_same; [exact S|reflexivity|reflexivity]. Qed.
Lemma Steps_add_lease : forall g g1 i t, Steps g g1 -> Steps g (add_lease g1 i t).
Proof. intros g g1 i t S. eapply Steps_same; [exact S|reflexivity|reflexivity]. Qed.
Lemma Steps_gset : forall g g1 m s, Steps g g1 -> Steps g (gset g1 m s).
Proof. intros g g1 m s S. eapply Steps_same; [exact S|reflexivity|reflexivity]. Qed.
Lemma Steps_snapshot : forall g g1 e sg, Steps g g1 -> Steps g (snapshot e sg g1).
Proof. intros g g1 e sg S. eapply Steps_same; [exact S|reflexivity|reflexivity]. Qed.

Lemma Steps_rets : forall vs i e g g0 sg, Steps g0 g -> Steps g0 (ret_evs e g i vs sg).
Proof. induction vs as [|v r IH]; intros i e g g0 sg S; cbn [ret_evs]; [exact S|].
  assert (A : Steps g0 (emit g (mv_var e g v (rloc (rslot g) i) (tkind (ret_ty (ert e) i))))) by (apply Steps_emit; [exact S|apply tame_mv]).
  destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] s1]; [apply IH|]; exact A. Qed.
Lemma Steps_recvs : forall xs i vals back e1 rs g0, Steps g0 back -> Steps g0 (recv_evs back e1 rs i xs vals).
Proof. induction xs as [|x r IH]; intros i [|y rr] back e1 rs g0 S; cbn [recv_evs]; try exact S.
  apply IH. destruct y; [exact S|apply Steps_emit; [exact S|apply tame_move]]. Qed.
Lemma Steps_freshn : forall n g g1 c g2, Steps g g1 -> gfreshn n g1 = (c, g2) -> Steps g g2.
Proof. intros n g g1 c g2 S E. unfold gfreshn in E. injection E as _ <-. eapply Steps_same; [exact S|reflexivity|reflexivity]. Qed.
Lemma Steps_atom : forall s e g g0 sg e' sg', Steps g0 g -> no_mng s = true -> Steps g0 (atom s e g sg e' sg').
Proof.
  intros s e g g0 sg e' sg' S N. destruct s; cbn [atom]; try discriminate N; try exact S.
  - destruct (tplace e g _ sg) as [[[g1 lc] r] s1] eqn:T. apply Steps_add_w. apply Steps_emit; [exact (Steps_tplace _ _ _ _ _ _ _ _ _ S T)|reflexivity].
  - destruct (tplace e g _ sg) as [[[g1 lc] r] s1] eqn:T. apply Steps_emit; [exact (Steps_tplace _ _ _ _ _ _ _ _ _ S T)|reflexivity].
  - destruct (tplace e g _ sg) as [[[g1 lc] r] s1] eqn:T. pose proof (Steps_tplace _ _ _ _ _ _ _ _ _ S T) as S1.
    match goal with |- context[match ?k with KX => _ | KM => _ | KS => _ | KR => _ | KN => _ end] => destruct k end;
      try (apply Steps_def_new; [first [apply Steps_add_lease; exact S1 | exact S1] | intro; reflexivity]).
    apply Steps_emit; [exact S1|reflexivity].
  - apply Steps_emit; [exact S|apply tame_mv].
  - destruct (tplace e g _ sg) as [[[g1 lc] r] s1] eqn:T. pose proof (Steps_tplace _ _ _ _ _ _ _ _ _ S T) as S1.
    destruct r as [[l orig]|]; [|exact S1]. destruct (tload g1 lc) as [g2 lc2] eqn:L. pose proof (Steps_tload _ _ _ _ _ S1 L) as S2.
    destruct (cellv s1 l) as [[|k cl lam f]|]; try exact S2.
    pose proof (Steps_load_ev _ _ lc2 v k (vtk e v) S2) as S3. match goal with |- context [if ?c then _ else _] => destruct c end; [apply Steps_add_w|]; exact S3.
  - destruct (rdt e _ _ sg) as [[xe|] s1]; [|exact S]. destruct (tplace (snd xe) g _ s1) as [[[g1 lc] r] s2] eqn:T.
    apply Steps_add_w. apply Steps_emit; [exact (Steps_tplace _ _ _ _ _ _ _ _ _ S T)|apply tame_mv].
  - apply Steps_add_w. apply Steps_emit; [exact S|apply tame_mv].
  - destruct (tload g _) as [g2 lc2] eqn:L. pose proof (Steps_tload _ _ _ _ _ S L) as S2.
    destruct (cellv sg _) as [[|k cl lam f]|]; try exact S2. apply Steps_load_ev; exact S2.
  - apply Steps_def_new; [exact S|intro; reflexivity].
  - apply Steps_emit; [exact S|reflexivity].
  - apply Steps_emit; [exact S|reflexivity].
  - (* SAcc *) destruct (tplace e g _ sg) as [[[g1 lc] r] s1] eqn:T. pose proof (Steps_tplace _ _ _ _ _ _ _ _ _ S T) as S1.
    match goal with |- context [match ?x with AR => _ | _ => _ end] => destruct x end; [|apply Steps_add_w|apply Steps_add_w]; (apply Steps_emit; [exact S1|reflexivity]).
  - apply Steps_rets. exact S.
  - destruct (alook (ev e) v) as [[|]|]; try exact S; apply Steps_emit; [exact S|reflexivity].
Qed.

Lemma Steps_stuck : forall s e g g0 sg, Steps g0 g -> Steps g0 (tstuck s e g sg).
Proof.
  intros s e g g0 sg S. unfold tstuck. destruct (stuck_loci s e g sg) as [g1 l] eqn:E.
  assert (S1 : Steps g0 g1).
  { destruct s; cbn [stuck_loci] in E;
      try (injection E as <- _; exact S);
      destruct (tplace e g _ sg) as [[[h lc] r] s1] eqn:T; injection E as <- _; exact (Steps_tplace _ _ _ _ _ _ _ _ _ S T). }
  apply Steps_emit; [exact S1|]. clear. induction l as [|x l IH]; [reflexivity|]. cbn [map forallb]. exact IH. Qed.

Lemma Steps_gunbind : forall g g1 v, Steps g g1 -> Steps g (gunbind g1 v).
Proof. intros g g1 v S. unfold gunbind. destruct (rev (vstack g1)); [exact S|eapply Steps_gset; exact S]. Qed.
Lemma Steps_gkill : forall e n0 g g0, Steps g0 g -> Steps g0 (gkill e n0 g).
Proof. intros e n0 g g0 S. unfold gkill. generalize (rev (skipn n0 (decl e))). intros l. revert e g S.
  induction l as [|d l IH]; intros e g S; cbn [fold_left]; [exact S|]. apply IH. apply Steps_gunbind.
  assert (S2 : Steps g0 (match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end)).
  { destruct (alook (eo e) (dn d)); [apply Steps_emit; [exact S|reflexivity]|exact S]. }
  destruct (alook (vm _) (dn d)); [apply Steps_emit; [exact S2|reflexivity]|exact S2]. Qed.
Lemma tame_ends : forall (A:Type) (f:A -> event) l, (forall x, tame (f x) = true) -> forallb tame (map f l) = true.
Proof. intros A f l H. induction l as [|x l IH]; [reflexivity|]. cbn [map forallb]. rewrite H. exact IH. Qed.
Lemma Steps_gtemps : forall n0 g g0, Steps g0 g -> Steps g0 (gtemps n0 g).
Proof. intros. unfold gtemps. apply Steps_emit; [assumption|]. apply tame_ends. reflexivity. Qed.
Lemma Steps_targs : forall l ps e g sg acc g' pm g0, Steps g0 g -> targs l ps e g sg acc = (g', pm) -> Steps g0 g'.
Proof. induction l as [|a l IH]; intros ps e g sg acc g' pm g0 S E; cbn [targs] in E; [injection E as <- _; exact S|].
  destruct ps as [|p ps]; [injection E as <- _; exact S|]. destruct (gfresh g) as [c h] eqn:F.
  set (tk := tkind (Some (snd p))) in E.
  assert (S2 : Steps g0 (emit h (mv_var e g a (vloc_ c) tk))) by (apply Steps_emit; [exact (Steps_fresh _ _ _ _ S F)|apply tame_mv]).
  destruct (rdt e a tk sg) as [[xe|] s1]; [|injection E as <- _; exact S2]. eapply IH; [exact S2|exact E]. Qed.

Theorem Steps_texec : forall P, (forall g, In g P -> forallb no_mng (body g) = true) ->
  forall fu s e g sg r g' g0, no_mng s = true -> Steps g0 g -> texec P fu s e g sg = (r, g') -> Steps g0 g'.
Proof.
  intros P HP. induction fu as [|f IH]; intros s e g sg r g' g0 N S E; [cbn [texec] in E; injection E as _ <-; exact S|].
  set (go := fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
      match l with
      | [] => ((Some e, sg), g)
      | s :: r => match texec P f s e g sg with
                  | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                  | bad => bad end
      end).
  assert (Go : forall l e g sg r g', forallb no_mng l = true -> Steps g0 g -> go l e g sg = (r,g') -> Steps g0 g').
  { induction l as [|x l IHl]; intros e1 h sg1 r1 h' Nl Sh E1; cbn [go] in E1; [injection E1 as _ <-; exact Sh|].
    cbn [forallb] in Nl. apply andb_prop in Nl as [Nx Nl]. destruct (texec P f x e1 h sg1) as [[[e2|] sg2] h2] eqn:T.
    - pose proof (IH _ _ _ _ _ _ _ Nx Sh T) as S2. destruct (retstop x e2); [injection E1 as _ <-; exact S2|]. exact (IHl _ _ _ _ _ Nl S2 E1).
    - injection E1 as _ <-. exact (IH _ _ _ _ _ _ _ Nx Sh T). }
  assert (Atom : forall s0, no_mng s0 = true -> forall rr gg,
     match exec_s P (Datatypes.S f) s0 e sg with
     | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom s0 e g sg e1 sg1)))
     | (None, sg1) => ((None, sg1), tstuck s0 e g sg) end = (rr, gg) -> Steps g0 gg).
  { intros s0 N0 rr gg E0. destruct (exec_s P (Datatypes.S f) s0 e sg) as [[e1|] sg1]; injection E0 as _ <-.
    - apply Steps_snapshot. apply Steps_gtemps. apply Steps_atom; assumption.
    - apply Steps_stuck. exact S. }
  destruct s; try (cbn [texec] in E; exact (Atom _ N _ _ E)).
  - (* if *) cbn [texec] in E. fold go in E. cbn [no_mng] in N. apply andb_prop in N as [Na Nb].
    destruct (choose 2 sg) as [[c|] sg0]; [|injection E as _ <-; exact S].
    destruct (if Nat.eqb c 0 then go a e g sg0 else go b e g sg0) as [[[e1|] sg1] g1] eqn:G.
    + assert (S1 : Steps g0 g1). { destruct (Nat.eqb c 0); [exact (Go _ _ _ _ _ _ Na S G)|exact (Go _ _ _ _ _ _ Nb S G)]. }
      destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; injection E as _ <-; [apply Steps_snapshot|]; apply Steps_gkill; exact S1.
    + injection E as _ <-. destruct (Nat.eqb c 0); [exact (Go _ _ _ _ _ _ Na S G)|exact (Go _ _ _ _ _ _ Nb S G)].
  - (* loop *) cbn [texec] in E. destruct (choose 2 sg) as [[c|] sg0]; [|injection E as _ <-; exact S].
    destruct (Nat.eqb c 1); [|injection E as _ <-; exact S].
    destruct (texec P f (SBlk b) e g sg0) as [[[e1|] sg1] g1] eqn:T.
    + assert (S1 : Steps g0 g1) by (eapply IH; [|exact S|exact T]; exact N).
      destruct (retstop (SBlk b) e1); [injection E as _ <-; exact S1|]. eapply IH; [|exact S1|exact E]; exact N.
    + injection E as _ <-. eapply IH; [|exact S|exact T]; exact N.
  - (* block *) cbn [texec] in E. fold go in E. cbn [no_mng] in N.
    destruct (go b e g sg) as [[[e1|] sg1] g1] eqn:G.
    + pose proof (Go _ _ _ _ _ _ N S G) as S1.
      destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; injection E as _ <-; [apply Steps_snapshot|]; apply Steps_gkill; exact S1.
    + injection E as _ <-. exact (Go _ _ _ _ _ _ N S G).
  - (* call *) cbn [texec] in E. fold go in E. match type of E with context[find_fn P ?fname_] => destruct (find_fn P fname_) as [callee|] eqn:F end; [|injection E as _ <-; exact S].
    destruct (targs args (params callee) e g sg []) as [h pm] eqn:Ta. pose proof (Steps_targs _ _ _ _ _ _ _ _ _ S Ta) as Sa.
    match type of E with context[?R_ args (params callee) e sg] => destruct (R_ args (params callee) e sg) as [[ae|] sg1] end;
      [|injection E as _ <-; apply Steps_stuck; exact S].
    destruct (gfreshn (length (ret_tys (ret callee))) h) as [rs g2] eqn:Fr. pose proof (Steps_freshn _ _ _ _ _ Sa Fr) as S2.
    assert (Nb : forallb no_mng (body callee) = true). { apply HP. unfold find_fn in F. apply find_some in F. tauto. }
    set (gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((snd ae, frame_of g) :: stk (bks g))) in E.
    assert (Sin : Steps g0 gin). { eapply Steps_same; [exact S2|reflexivity|reflexivity]. }
    match type of E with context[go (body callee) ?en gin sg1] => destruct (go (body callee) en gin sg1) as [[[ne|] sg2] g3] eqn:G end.
    2:{ injection E as _ <-. pose proof (Go _ _ _ _ _ _ Nb Sin G) as S3. eapply Steps_same; [exact S3|reflexivity|reflexivity]. }
    pose proof (Go _ _ _ _ _ _ Nb Sin G) as S3.
    set (g4 := emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3))) in E.
    assert (S4 : Steps g0 g4).
    { apply Steps_emit; [exact S3|]. rewrite forallb_app. apply andb_true_intro. split; apply tame_ends; reflexivity. }
    set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))) in E.
    assert (Sb : Steps g0 back). { eapply Steps_same; [exact S4|reflexivity|reflexivity]. }
    match type of E with context[mbind ?A ?B sg2] => destruct (mbind A B sg2) as [[e3|] sg3] end;
      [|injection E as _ <-; exact Sb].
    injection E as _ <-. apply Steps_snapshot. apply Steps_emit.
    2:{ assert (G9 : forall l, forallb tame (map (fun c => EEnd (vobj c)) l) = true) by (induction l as [|a l IHl]; [reflexivity|exact IHl]). apply G9. }
    destruct (eret ne); [apply Steps_recvs|]; exact Sb.
  - (* label *) cbn [texec] in E. destruct (texec P f (SBlk b) e g sg) as [[[e1|] sg1] g1] eqn:T; injection E as _ <-; (eapply IH; [|exact S|exact T]; exact N).
Qed.

(* ====================== the theorems ====================== *)
Lemma Q_groot : forall m, Q (groot m).
Proof. intro m. split; [reflexivity|]. intros _. split; [reflexivity|exact Inv_b0]. Qed.

(** every run of a well-formed programme without [SMng] is tame: no [EWild], no [EAdopt].  The checker plays no part. *)
Theorem no_percent_tame : forall P entry fuel chs, no_percent P = true -> wf P entry = true -> forallb tame (tr_of P entry fuel chs) = true.
Proof.
  intros P entry fuel chs N W. pose proof (no_percent_res P N) as NR.
  destruct (run_hyps P entry fuel chs W) as (Va & _). revert Va. unfold tr_of, trace_of, trun.
  set (R := map resolve_fn P) in *. destruct (find_fn R entry) as [m|] eqn:F; [|intros _; reflexivity].
  destruct (texec R fuel (SBlk (body m)) (env_for R m) (groot m) (init_stn (snum_prog R) chs)) as [r g'] eqn:T. cbn [snd]. intros Va.
  assert (Nm : no_mng (SBlk (body m)) = true). { cbn [no_mng]. apply NR. unfold find_fn in F. apply find_some in F. tauto. }
  assert (S : Steps (groot m) g') by (eapply Steps_texec; [exact NR|exact Nm|apply Steps_refl|exact T]).
  destruct (S (Q_groot m)) as [_ G]. exact (proj1 (G Va)). Qed.
Corollary no_percent_honest : forall P entry fuel chs, no_percent P = true -> wf P entry = true -> honest P entry fuel chs.
Proof. intros. apply tame_honest. apply no_percent_tame; assumption. Qed.

Theorem no_percent_soundness : forall P entry,
  no_percent P = true -> wf P entry = true -> check_module P no_dtor entry = None ->
  forall fuel chs, S2 (tr_of P entry fuel chs) (xs_of P entry fuel chs) /\ ~ Dangling P entry fuel chs.
Proof.
  intros P entry N W A fuel chs. exact (run_safety P entry fuel chs W A (no_percent_honest P entry fuel chs N W)). Qed.

End WithTable.

(** NoDisturbRun.v -- [run_D7_from]: D7 of the trace for the uses before the event [bnd], from bridge A, bridge B, [LifetimeCover.run_covered], [AccessCheck.accepted_no_breaks] and two named
    hypotheses:
      [H_use]  a usable holder at a settled entry while a descendant is still to be used ([UseCells.H_use], proved in
               [EndedUse.use_all])
      [H_lap]  an access of a later entry to which the first does not lead: a loop block around both, left in between (proved in [LoopLemma.h_lap]) *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require WayStart.
From Staccato Require Import Syntax Sem Rule Wf CallContract UnfoldedFacts Trace TraceSem Custody ScopeSurvivors LifetimeCover OriginGhost OriginInvEdges OriginInv GhostTraceRel LoggedRun NoDangling LockstepLog ObjectEnd CustodyAtUse RecordDefs RecordPlaces RecordStatement AccessCheck.
From Staccato Require NodeAgreement GhostTraceRel RecordLog RecordBridge AccessOrder CellNames WritesLogged.
From Staccato Require Import Temporaries RecordEventsOk ScopeInv.
From Staccato Require Import UseCells.
From Staccato Require Check.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- custody on the way to a use of any kind ([derefs], [vuses], a copy: [UseCells.used]) ---------- *)
Lemma reads_used : forall tr k q v, reads tr k q v -> used tr k q v.
Proof. intros tr k q v [H D]. split; [exact H|]. destruct D as [D|D]; [left; exact D|right; right; exact D]. Qed.
Lemma used_of : forall tr j u, In u (derefs tr j) \/ In u (vuses tr j) -> exists q, used tr j q u.
Proof. intros tr j u U.
  destruct U as [U|U].
  - destruct (derefs_reads _ _ _ U) as (q & R & _). exists q. split; [exact R|left; exact U].
  - pose proof U as U0. unfold vuses in U. destruct (nth_error tr j) as [e|]; [|destruct U].
    destruct e; try (destruct U; fail); apply in_map_iff in U as ([c v] & Q & I); cbn in Q; subst v;
      apply filter_In in I as [I _]; exists c; (split; [exact I|right; left; exact U0]). Qed.

(* ---------- the log and its segments ---------- *)
(** [x] is the first entry after the event [t] *)
Definition first_past (L:list lentry) (t:nat) (L1:list lentry) (x:lentry) (L2:list lentry) : Prop :=
  L = L1 ++ x :: L2 /\ Forall (fun y => en y <= t) L1 /\ t < en x.
Lemma first_split : forall L t x, In x L -> t < en x -> exists L1 y L2, first_past L t L1 y L2.
Proof. induction L as [|y r IH]; intros t x I Lt; [destruct I|]. destruct (le_lt_dec (en y) t) as [H|H].
  - destruct I as [->|I]; [lia|]. destruct (IH t x I Lt) as (L1 & z & L2 & E & F & G). exists (y :: L1), z, L2.
    split; [rewrite E; reflexivity|]. split; [constructor; assumption|exact G].
  - exists [], y, r. split; [reflexivity|]. split; [constructor|exact H]. Qed.
Lemma first_order : forall L t i L1 x L2 M1 y M2, t < i -> first_past L t L1 x L2 -> first_past L i M1 y M2 ->
  (L1 = M1 /\ x = y /\ L2 = M2) \/ (exists N, M1 = L1 ++ x :: N).
Proof. intros L t i L1 x L2 M1 y M2 Lt (E1 & F1 & G1) (E2 & F2 & G2). rewrite E1 in E2. clear E1.
  revert M1 E2 F2. induction L1 as [|a L1 IH]; intros M1 E2 F2.
  - destruct M1 as [|b M1]; cbn [app] in E2.
    + injection E2 as <- <-. left. auto.
    + injection E2 as <- E2. right. exists M1. reflexivity.
  - inversion F1 as [|? ? Fa F1']; subst. destruct M1 as [|b M1]; cbn [app] in E2.
    + injection E2 as <- _. exfalso. lia.
    + injection E2 as <- E2. inversion F2; subst. destruct (IH F1' M1 E2 ltac:(assumption)) as [(-> & -> & ->)|(N & ->)]; [left; auto|right; exists N; reflexivity]. Qed.
Lemma lasten_le : forall L t n0, Forall (fun y => en y <= t) L -> n0 <= t -> RecordLog.lasten n0 L <= t.
Proof. induction L as [|y r IH]; intros t n0 F H; [exact H|]. inversion F; subst. cbn [RecordLog.lasten]. apply IH; assumption. Qed.
Lemma A_log_split : forall w lit sn sig tr L1 x L2 n0, A_log w lit sn sig tr n0 (L1 ++ x :: L2) ->
  let n := RecordLog.lasten n0 L1 in
  Just w lit sn (epos x) (efr x) (evms x) sig (ntok (firstn n tr)) 0 (firstn (en x - n) (skipn n tr)).
Proof. intros w lit sn sig tr. induction L1 as [|a L1 IH]; intros x L2 n0 H; cbn [app A_log RecordLog.lasten] in *; cbv zeta in *.
  - exact (proj1 (proj2 H)).
  - apply IH with (L2 := L2). exact (proj2 (proj2 H)). Qed.

(** the records of one event of a segment, and of two, in their order *)
Lemma just_one : forall w lit sn q fs vms sig seg k lo a e, Just w lit sn q fs vms sig k lo seg -> nth_error seg a = Some e ->
  exists l h, lo <= l /\ ev_rec w lit sn q fs vms sig (k + ntok (firstn a seg)) l h e.
Proof. intros w lit sn q fs vms sig. induction seg as [|x r IH]; intros k lo a e J E; [destruct a; discriminate E|].
  cbn [Just] in J. destruct J as (m & L & R & J). destruct a as [|a].
  - injection E as <-. exists lo, m. split; [apply le_n|]. cbn [firstn]. unfold ntok at 1. cbn. rewrite Nat.add_0_r. exact R.
  - cbn [nth_error] in E. destruct (IH _ _ _ _ J E) as (l & h & L' & R'). exists l, h. split; [lia|].
    replace (k + ntok (firstn (S a) (x :: r))) with (k + ntok [x] + ntok (firstn a r)); [exact R'|].
    cbn [firstn]. change (x :: firstn a r) with ([x] ++ firstn a r). rewrite RecordLog.ntok_app. lia. Qed.
#[global] Arguments just_one : clear implicits.
Lemma just_two : forall w lit sn q fs vms sig seg k lo a b e f, Just w lit sn q fs vms sig k lo seg -> a < b ->
  nth_error seg a = Some e -> nth_error seg b = Some f ->
  exists la ha lb hb, ha <= lb /\ ev_rec w lit sn q fs vms sig (k + ntok (firstn a seg)) la ha e
                              /\ ev_rec w lit sn q fs vms sig (k + ntok (firstn b seg)) lb hb f.
Proof. intros w lit sn q fs vms sig. induction seg as [|x r IH]; intros k lo a b e f J Lab E F; [destruct a; discriminate E|].
  cbn [Just] in J. destruct J as (m & L & R & J). destruct b as [|b]; [lia|]. cbn [nth_error] in F.
  assert (Sh : forall c, k + ntok (firstn (S c) (x :: r)) = k + ntok [x] + ntok (firstn c r)).
  { intro c. cbn [firstn]. change (x :: firstn c r) with ([x] ++ firstn c r). rewrite RecordLog.ntok_app. lia. }
  destruct a as [|a].
  - injection E as <-. destruct (just_one _ _ _ _ _ _ _ _ _ _ _ _ J F) as (lb & hb & Lb & Rb). exists lo, m, lb, hb.
    split; [exact Lb|]. split; [cbn [firstn]; unfold ntok at 1; cbn; rewrite Nat.add_0_r; exact R|]. rewrite Sh. exact Rb.
  - cbn [nth_error] in E. destruct (IH _ _ a b e f J ltac:(lia) E F) as (la & ha & lb & hb & H1 & H2 & H3). exists la, ha, lb, hb.
    split; [exact H1|]. rewrite !Sh. split; assumption. Qed.

#[global] Arguments just_two : clear implicits.
Lemma seg_nth : forall (tr:trace) n m i e, n <= i -> i < m -> nth_error tr i = Some e -> nth_error (firstn (m - n) (skipn n tr)) (i - n) = Some e.
Proof. intros tr n m i e A B E. rewrite nth_error_firstn. replace (i - n <? m - n) with true by (symmetry; apply Nat.ltb_lt; lia).
  rewrite nth_error_skipn. replace (n + (i - n)) with i by lia. exact E. Qed.
Lemma seg_ntok : forall (tr:trace) n m i, n <= i -> i <= m ->
  ntok (firstn n tr) + ntok (firstn (i - n) (firstn (m - n) (skipn n tr))) = ntok (firstn i tr).
Proof. intros tr n m i A B. rewrite firstn_firstn. replace (Nat.min (i - n) (m - n)) with (i - n) by lia.
  rewrite <- RecordLog.ntok_app. f_equal.
  assert (C : forall (l:trace) a b, firstn (a + b) l = firstn a l ++ firstn b (skipn a l)).
  { induction l as [|x r IH]; intros a b; [rewrite skipn_nil, !firstn_nil; reflexivity|].
    destruct a as [|a]; [reflexivity|]. cbn [Nat.add firstn skipn app]. f_equal. apply IH. }
  rewrite <- C. f_equal. lia. Qed.

(* ---------- the number of a making ---------- *)
Lemma mks_split : forall (tr:trace) t, t < length tr -> Trace.tok tr t = true ->
  mk tr (S (ntok (firstn t tr))) = t /\ S (ntok (firstn t tr)) <= length (mks tr).
Proof. intros tr t L T.
  assert (C : forall r, r <= length tr -> length (filter (Trace.tok tr) (seq 0 r)) = ntok (firstn r tr)).
  { induction r as [|r IH]; intro Lr; [reflexivity|]. destruct (nth_error tr r) as [e|] eqn:E.
    2:{ apply nth_error_None in E. lia. }
    rewrite seq_S, filter_app, length_app, IH by lia. rewrite (@firstn_S tr r e E), RecordLog.ntok_app. f_equal. cbn [Nat.add filter].
    unfold Trace.tok at 1. rewrite E. unfold ntok. destruct e; reflexivity. }
  assert (S0 : mks tr = filter (Trace.tok tr) (seq 0 t) ++ t :: filter (Trace.tok tr) (seq (S t) (length tr - S t))).
  { unfold mks. replace (length tr) with (t + S (length tr - S t)) at 1 by lia. rewrite seq_app, filter_app. cbn [seq Nat.add filter]. rewrite T. reflexivity. }
  split.
  - unfold mk. cbn [pred]. rewrite S0, app_nth2 by (rewrite C by lia; lia). rewrite C by lia. rewrite Nat.sub_diag. reflexivity.
  - rewrite S0, length_app, (C t) by lia. cbn [length]. lia. Qed.

(* ---------- loci ---------- *)
Lemma sstrip_prefix : forall a b r, sstrip a b = Some r -> is_prefix (map tstep a) (map tstep b) = true.
Proof. induction a as [|x a IH]; intros b r H; [reflexivity|]. destruct b as [|y b]; [discriminate H|]. cbn [sstrip] in H.
  destruct (seqb x y) eqn:E; [|discriminate H]. cbn [map is_prefix].
  assert (x = y). { destruct x, y; cbn in E; try discriminate E; try reflexivity; f_equal; apply Nat.eqb_eq, E. }
  subst y. rewrite Nat.eqb_refl. exact (IH _ _ H). Qed.
Lemma breaks_loci : forall x m lt l k, breaks x m lt l k = true ->
  fst l = fst lt /\ (is_prefix (map tstep (snd l)) (map tstep (snd lt)) || is_prefix (map tstep (snd lt)) (map tstep (snd l))) = true
  /\ writes k = true /\ (x = true \/ m = true).
Proof. intros x m lt l k H. unfold breaks in H.
  assert (P : forall a b, lpref a b = true -> fst a = fst b /\ is_prefix (map tstep (snd a)) (map tstep (snd b)) = true).
  { intros a b Q. unfold lpref in Q. apply andb_prop in Q as [E S]. apply Nat.eqb_eq in E. split; [exact E|].
    destruct (sstrip (snd a) (snd b)) eqn:Z; [exact (sstrip_prefix _ _ Z)|discriminate S]. }
  assert (F : forall a b, fpref a b = true -> fst a = fst b /\ is_prefix (map tstep (snd a)) (map tstep (snd b)) = true).
  { intros a b Q. unfold fpref in Q. apply andb_prop in Q as [E S]. apply Nat.eqb_eq in E. split; [exact E|].
    destruct (sstrip (snd a) (snd b)) eqn:Z; [exact (sstrip_prefix _ _ Z)|discriminate S]. }
  apply orb_true_iff in H as [H|H]; apply andb_prop in H as [H1 H2]; apply andb_prop in H1 as [H0 H1].
  - assert (W : writes k = true) by (destruct k; try discriminate H1; reflexivity).
    apply orb_true_iff in H2 as [H2|H2]; apply P in H2 as [E Q]; repeat split; auto; rewrite Q; rewrite ?orb_true_r; reflexivity.
  - apply orb_true_iff in H2 as [H2|H2]; [apply P in H2 as [E Q]|apply F in H2 as [E Q]]; repeat split; auto; rewrite Q; rewrite ?orb_true_r; reflexivity. Qed.
Lemma mode_of_is : forall k m, writes k = true -> mode_is k m = true -> m = mode_of k \/ (k = KWrite /\ m = MV).
Proof. intros [] [] W H; try discriminate W; try discriminate H; auto. Qed.

(* ====================================================================================================================================
   the named hypotheses
   ==================================================================================================================================== *)
Section D.
  Variables (P:prog) (entry fuel:nat) (chs:list nat) (m:fn) (bnd:nat).
  Let Q := res_prog P.
  Let full := full_tr Q entry fuel chs.
  Let L := log_of Q entry fuel chs.
  Let W := facts_u Q no_dtor fuel m.
  Let sn := snum_prog Q.
  Let lit := 2 * (2 + sn).

  (** no result slot of the entry is filled (as [ObjectEndLog.settled]) *)
  Definition settled (t:trace) (x:lentry) : Prop := forall rs, In rs (esl x) -> look (tmem t) (vobj rs, []) = None.
  (** of the data of the log entry itself ([UseCells.Entry_at]) *)
  Definition liveB (t i:nat) : Prop := exists j u, i <= j /\ j < bnd /\ j < length full /\ (In u (derefs full j) \/ In u (vuses full j)) /\ anc full t u.
  Lemma liveB_live : forall t i, liveB t i -> live full (vuses full) t i.
  Proof. intros t i (j & u & A & _ & B & C & D). exists j, u. auto. Qed.

  (** a breaking pair: a making [t] and a later access [i] of its locus *)
  Record pair_ (t i:nat) (dst lt:locus) (x:tribe) (l:locus) (k:Trace.kind) : Prop := {
    pr_t : nth_error full t = Some (EMake dst lt x); pr_lt : t < i; pr_live : live full (vuses full) t i;
    pr_acc : In (l,k) (accs full i); pr_br : breaks (Trace.tx x) (Trace.tw x) lt l k = true }.
  Definition H_lap : Prop := forall t i dst lt x l k L1 xt L2 M1 xi M2 h, pair_ t i dst lt x l k ->
    first_past L t L1 xt L2 -> first_past L i M1 xi M2 -> en xt <= i -> (epos xi <= epos xt \/ ~ leads W (hpos h) (epos xi)) ->
    In h (fH W) -> hpos h = epos xt -> loc_is sn (efr xt) (evms xt) lt (hbase h) (hpath h) = true -> born_at W (epos xt) h ->
    (exists p, loc_is sn (efr xi) (evms xi) l (hbase h) p = true) ->
    exists b z, In z L /\ settled (firstn (en z) full) z /\ en xt <= en z /\ en z <= i /\ epos z = S (be (blook W b)) /\ In b (blocks_of W (hblk h)) /\
      bloop (blook W b) = true /\ born_within W h b = false /\ bs (blook W b) <= epos xi <= be (blook W b) /\
      leads W (hpos h) (be (blook W b)) /\ ~ left W (be (blook W b)).
  (* ==================================================================================================================================== *)
  Hypothesis Wfp : wf P entry = true.
  Hypothesis Fm : find_fn (res_prog P) entry = Some m.

  (** the entries do not go back *)
  Lemma chain_mono : forall w sn0 sig tr C u D v, RecordLog.chain w sn0 sig tr (C ++ u :: D) -> In v D -> en v <= en u.
  Proof. intros w sn0 sig tr. induction C as [|c C IH]; intros u D v H I; cbn [app RecordLog.chain] in H.
    - destruct H as (_ & Le & _ & _ & _ & _ & _ & H). revert u v Le H I. induction D as [|d D IHD]; intros u v Le H I; [destruct I|].
      cbn [RecordLog.last_en] in Le. cbn [RecordLog.chain] in H. destruct H as (_ & Le2 & _ & _ & _ & _ & _ & H). destruct I as [<-|I]; [exact Le|].
      apply (IHD u v); [lia|exact H|exact I].
    - exact (IH u D v (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))) I). Qed.
  Lemma log_mono : forall A u B v, L = A ++ u :: B -> In v A -> en v <= en u.
  Proof. intros A u B v E I. pose proof (@RecordBridge.chain_run _ P entry m fuel chs Wfp Fm) as C.
    assert (S : snd (urun Q entry fuel chs) = rev B ++ u :: rev A).
    { unfold L, log_of in E. apply (f_equal (@rev lentry)) in E. rewrite rev_involutive, rev_app_distr in E. cbn [rev] in E.
      rewrite <- app_assoc in E. exact E. }
    change (res_prog P) with Q in C. rewrite S in C. refine (@chain_mono _ _ _ _ _ _ _ _ C _). apply -> in_rev. exact I. Qed.

  (** the events of a writing statement lie after an entry at the same position *)
  Lemma chain_seg : forall w sn0 sig tr C x D, RecordLog.chain w sn0 sig tr (C ++ x :: D) ->
    Forall (RecordLog.cold (evms x)) (firstn (en x - RecordLog.last_en D) (skipn (RecordLog.last_en D) tr)) \/ RecordLog.hdpos tr D (epos x).
  Proof. intros w sn0 sig tr. induction C as [|c C IH]; intros x D H; cbn [app RecordLog.chain] in H.
    - exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))).
    - exact (IH x D (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H)))))))). Qed.
  Lemma pre_pos : forall i l k A y z B, L = A ++ y :: z :: B -> en y <= i -> i < en z -> In (l,k) (accs full i) ->
    writes k = true -> rooted (evms z) l = true -> bare_write l k = false -> epos y = epos z /\ settled (firstn (en y) full) y.
  Proof. intros i l k A y z B E Ly Lz Ac Wk Ro Nb. pose proof (@RecordBridge.chain_run _ P entry m fuel chs Wfp Fm) as C.
    assert (S : snd (urun Q entry fuel chs) = rev B ++ z :: y :: rev A).
    { unfold L, log_of in E. apply (f_equal (@rev lentry)) in E. rewrite rev_involutive, rev_app_distr in E. cbn [rev] in E.
      rewrite <- !app_assoc in E. exact E. }
    change (res_prog P) with Q in C. rewrite S in C. apply chain_seg in C. cbn [RecordLog.last_en] in C.
    destruct C as [C|(y0 & r & Q0 & Pos & St)].
    2:{ injection Q0 as <- _. split; [exact Pos|exact St]. }
    exfalso. change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in C.
    unfold accs in Ac. destruct (nth_error full i) as [e|] eqn:Ne; [|destruct Ac].
    pose proof (@seg_nth full (en y) (en z) i e Ly Lz Ne) as Sn. apply nth_error_In in Sn. rewrite Forall_forall in C.
    pose proof (C e Sn (l,k) Ac) as As. unfold asks in As. cbn [fst snd] in As. rewrite Wk, Ro, Nb in As. discriminate As. Qed.

  (* ---------- temporaries ---------- *)
  Lemma two_split : forall (l:list event) a b e f, a < b -> nth_error l a = Some e -> nth_error l b = Some f ->
    exists l1 l2 l3, l = l1 ++ e :: l2 ++ f :: l3.
  Proof. intros l a b e f Lt A B. apply nth_error_split in A as (l1 & r & -> & La).
    rewrite nth_error_app2 in B by lia. destruct (b - length l1) as [|k] eqn:K; [lia|]. cbn [nth_error] in B.
    apply nth_error_split in B as (l2 & l3 & -> & _). exists l1, l2, l3. reflexivity. Qed.
  Lemma fp_old : forall (A:list lentry) x t L1 y L2, first_past (A ++ [x]) t L1 y L2 ->
    (exists w, In w A /\ t < en w) -> exists L2', first_past A t L1 y L2'.
  Proof. intros A x t L1 y L2 (E & F & G) (w & Iw & Lw). destruct L2 as [|z L2].
    - apply app_inj_tail in E as [-> ->]. rewrite Forall_forall in F. specialize (F w Iw). lia.
    - destruct (@exists_last _ (z :: L2) ltac:(discriminate)) as (L2' & u & Qq). rewrite Qq in E.
      change (L1 ++ y :: L2' ++ [u]) with (L1 ++ (y :: L2') ++ [u]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _].
      exists L2'. split; [exact E|split; assumption]. Qed.
  Lemma fp_new : forall (A:list lentry) x t L1 y L2, first_past (A ++ [x]) t L1 y L2 -> (forall w, In w A -> en w <= t) -> y = x.
  Proof. intros A x t L1 y L2 (E & F & G) H. destruct L2 as [|z L2].
    - apply app_inj_tail in E as [_ ->]. reflexivity.
    - destruct (@exists_last _ (z :: L2) ltac:(discriminate)) as (L2' & u & Qq). rewrite Qq in E.
      change (L1 ++ y :: L2' ++ [u]) with (L1 ++ (y :: L2') ++ [u]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _].
      assert (I : In y A) by (rewrite E; apply in_or_app; right; left; reflexivity). specialize (H y I). lia. Qed.

  Lemma temp_cells : forall w sn0 sig r n, RecordLog.chain w sn0 sig full r -> RecordLog.tlk full r n ->
    (forall y, In y r -> en y <= RecordLog.last_en r) /\
    (forall t c e, t < RecordLog.last_en r -> nth_error full t = Some e -> mkc e c ->
       c < n /\ (In c (RecordLog.hdv r) -> forall L1 xt L2, first_past (rev r) t L1 xt L2 -> In c (RecordLog.cv (evms xt)))) /\
    (forall t i c e f, t < i -> i < RecordLog.last_en r -> nth_error full t = Some e -> mkc e c -> nth_error full i = Some f -> hotc f c ->
       forall L1 xt L2 M1 xi M2, first_past (rev r) t L1 xt L2 -> first_past (rev r) i M1 xi M2 ->
       In c (RecordLog.cv (evms xt)) /\ In c (RecordLog.cv (evms xi))).
  Proof.
    intros w sn0 sig. induction r as [|x r IH]; intros n Ch T.
    { split; [intros y []|]. split; cbn [RecordLog.last_en]; intros; lia. }
    cbn [RecordLog.tlk] in T. destruct T as (m0 & n1 & n' & T & N1 & N2 & N3 & (Sa & Sn & Sc & Sd)).
    cbn [RecordLog.chain] in Ch. destruct Ch as (_ & Le & Lx & _ & _ & _ & _ & Ch).
    destruct (IH n' Ch T) as (Mono & Sm & Pr). clear IH. cbn [RecordLog.last_en rev].
    set (q := RecordLog.last_en r) in *. set (seg := firstn (en x - q) (skipn q full)) in *.
    assert (Old : forall t, t < q -> exists w0, In w0 (rev r) /\ t < en w0).
    { intros t Lt. unfold q in Lt. destruct r as [|y r']; [cbn in Lt; lia|]. exists y. split; [apply -> in_rev; left; reflexivity|exact Lt]. }
    assert (New : forall t, q <= t -> forall w0, In w0 (rev r) -> en w0 <= t).
    { intros t Ge w0 I0. apply in_rev in I0. pose proof (Mono _ I0). lia. }
    assert (Seg : forall t e, q <= t -> t < en x -> nth_error full t = Some e -> nth_error seg (t - q) = Some e /\ In e seg).
    { intros t e A B E. pose proof (@seg_nth full q (en x) t e A B E) as F. split; [exact F|exact (nth_error_In _ _ F)]. }
    assert (Pre : forall t e, t < q -> nth_error full t = Some e -> In e (firstn q full)).
    { intros t e A E. apply (@nth_error_In _ _ t). rewrite nth_error_firstn. replace (t <? q) with true by (symmetry; apply Nat.ltb_lt; exact A). exact E. }
    split.
    { intros y [<-|I0]; [apply le_n|]. pose proof (Mono _ I0). lia. }
    split.
    - intros t c e Lt E Mk. destruct (le_lt_dec q t) as [G|G].
      + destruct (Seg t e G Lt E) as [_ I0]. destruct (Sa e c I0 (or_intror Mk)) as [Lc _]. split; [lia|]. intros Hd L1 xt L2 Fp.
        rewrite (@fp_new _ _ _ _ _ _ Fp (New t G)). exact Hd.
      + destruct (Sm t c e G E Mk) as [Lc Vt]. split; [lia|]. intros Hd L1 xt L2 Fp. destruct (@fp_old _ _ _ _ _ _ Fp (Old t G)) as (L2' & Fp').
        apply (Vt ltac:(destruct (Sd c Hd) as [H|H]; [exact H|lia]) L1 xt L2' Fp').
    - intros t i c e f Lt Li E Mk F Ho L1 xt L2 M1 xi M2 Ft Fi. destruct (le_lt_dec q i) as [Gi|Gi].
      2:{ destruct (@fp_old _ _ _ _ _ _ Ft (Old t ltac:(lia))) as (L2' & Ft'). destruct (@fp_old _ _ _ _ _ _ Fi (Old i Gi)) as (M2' & Fi').
          exact (Pr t i c e f Lt Gi E Mk F Ho _ _ _ _ _ _ Ft' Fi'). }
      destruct (Seg i f Gi Li F) as [Ni If]. rewrite (@fp_new _ _ _ _ _ _ Fi (New i Gi)).
      destruct (le_lt_dec q t) as [Gt|Gt].
      + destruct (Seg t e Gt ltac:(lia) E) as [Nt _]. rewrite (@fp_new _ _ _ _ _ _ Ft (New t Gt)).
        destruct (@two_split seg (t - q) (i - q) e f ltac:(lia) Nt Ni) as (l1 & l2 & l3 & Sp).
        pose proof (Sn _ _ _ _ _ _ Sp Mk Ho) as H. split; exact H.
      + destruct (Sm t c e Gt E Mk) as [Lc Vt]. destruct (@fp_old _ _ _ _ _ _ Ft (Old t Gt)) as (L2' & Ft').
        destruct (Sa f c If (or_introl Ho)) as [_ [Hv|[Hm|No]]]; [|lia|exfalso; exact (No e (Pre t e Gt E) Mk)].
        split; [|exact Hv]. apply (Vt ltac:(destruct (Sd c Hv) as [H|H]; [exact H|lia]) L1 xt L2' Ft'). Qed.

  Lemma rooted_of : forall t i dst lt x l k L1 xt L2 M1 xi M2, pair_ t i dst lt x l k ->
    first_past L t L1 xt L2 -> first_past L i M1 xi M2 ->
    rooted (evms xt) lt = true /\ rooted (evms xi) l = true /\ bare_write l k = false.
  Proof. intros t i dst lt x l k L1 xt L2 M1 xi M2 Pr Ft Fi.
    destruct (breaks_loci _ _ _ _ _ (pr_br Pr)) as (Fst & _ & Wk & _).
    destruct (Nat.even (fst lt)) eqn:Ev.
    { unfold rooted. rewrite Fst, Ev. split; [reflexivity|]. split; [reflexivity|]. unfold bare_write. destruct k; try reflexivity.
      destruct (snd l); [|reflexivity]. rewrite Fst, <- Nat.negb_even, Ev. reflexivity. }
    assert (Od : exists c, fst lt = vobj c).
    { assert (O : Nat.odd (fst lt) = true) by (rewrite <- Nat.negb_even, Ev; reflexivity). apply Nat.odd_spec in O as (c & E). exists c. unfold vobj. exact E. }
    destruct Od as (c & Ec).
    (* a making from a variable cell goes through a dereference *)
    assert (Dr_ : negb (names (snd lt)) = true).
    { pose proof (pr_t Pr) as Nt. assert (O0 : okl 0 full s0) by exact (@run_ok _ Q entry fuel chs).
      destruct (@okl_at _ _ _ O0 Nt) as [Okk _]. cbn [ev_ok] in Okk. destruct Okk as [Q0|Q0]; [congruence|exact Q0]. }
    assert (Nb : bare_write l k = false).
    { destruct (bare_write l k) eqn:B; [|reflexivity]. exfalso. unfold bare_write in B. destruct k; try discriminate B.
      destruct (snd l) eqn:Sl; [|discriminate B]. pose proof (pr_br Pr) as Br. unfold breaks in Br.
      change (is_strong KWrite) with false in Br. rewrite !andb_false_r in Br. cbn [orb andb writes] in Br.
      apply andb_prop in Br as [_ Br]. apply orb_true_iff in Br as [Br|Br].
      - unfold lpref in Br. apply andb_prop in Br as [_ Br]. rewrite Sl in Br. destruct (snd lt); [discriminate Dr_|discriminate Br].
      - unfold fpref in Br. apply andb_prop in Br as [_ Br]. rewrite Sl in Br. cbn [sstrip] in Br. rewrite Br in Dr_. discriminate Dr_. }
    pose proof (@RecordBridge.chain_run _ P entry m fuel chs Wfp Fm) as C.
    assert (Ix : In xi L) by (rewrite (proj1 Fi); apply in_or_app; right; left; reflexivity).
    set (r := snd (urun Q entry fuel chs)). change (res_prog P) with Q in C. fold r in C.
    assert (Lr : L = rev r) by reflexivity.
    change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in C.
    assert (Tk : exists n, RecordLog.tlk full r n).
    { destruct r as [|y r']; [exists 0; exact I|]. cbn [RecordLog.chain] in C. destruct C as (_ & _ & _ & _ & _ & Tk & _). exact Tk. }
    destruct Tk as (n & Tk). destruct (@temp_cells _ _ _ _ _ C Tk) as (Mono & _ & Pairs).
    assert (Li : i < RecordLog.last_en r).
    { destruct Fi as (E & _ & G). assert (I0 : In xi r) by (apply in_rev; rewrite <- Lr; exact Ix). pose proof (Mono _ I0). lia. }
    assert (Ai : exists ei, nth_error full i = Some ei /\ In (l,k) (accs_e ei)).
    { pose proof (pr_acc Pr) as Ac. unfold accs in Ac. destruct (nth_error full i) as [ei|]; [eauto|destruct Ac]. }
    destruct Ai as (ei & Ni & Aei).
    assert (Ho : hotc ei c). { exists (l,k). cbn [fst snd]. split; [exact Aei|]. split; [exact Wk|]. split; [exact Nb|congruence]. }
    assert (Mk : mkc (EMake dst lt x) c) by (exists dst, lt, x; split; [reflexivity|exact Ec]).
    rewrite Lr in Ft, Fi.
    destruct (Pairs t i c _ ei (pr_lt Pr) Li (pr_t Pr) Mk Ni Ho _ _ _ _ _ _ Ft Fi) as [Vt Vi].
    assert (Ro : forall vms (lo:locus), fst lo = vobj c -> In c (RecordLog.cv vms) -> rooted vms lo = true).
    { intros vms lo El I0. unfold RecordLog.cv in I0. apply in_flat_map in I0 as (mm & Im & I0). apply in_map_iff in I0 as ((v,c') & E0 & I0). cbn [snd] in E0. subst c'.
      unfold rooted. apply orb_true_iff. right. apply existsb_exists. exists mm. split; [exact Im|]. apply existsb_exists. exists (v,c).
      split; [exact I0|]. cbn [snd]. rewrite El. apply Nat.eqb_refl. }
    split; [exact (Ro _ _ Ec Vt)|]. split; [apply Ro; [congruence|exact Vi]|exact Nb]. Qed.

  (** J1 of a holder, for the node of the making [t] *)
  Lemma jf_sig : forall E t dst lt x n u, nth_error full t = Some (EMake dst lt x) -> anc full t u ->
    Jf E full (OriginGhost.ig (ghost_of Q entry fuel chs m)) n u ->
    depends E (nth (ntok (firstn t full)) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) n.
  Proof. intros E t dst lt x n u Nt An (k & T & _ & _ & _ & _ & C).
    assert (At_ : Trace.tok full t = true) by (unfold Trace.tok; rewrite Nt; reflexivity).
    destruct (C t At_ An) as (j & R & J1 & Lj & Gj & Mj & Lr & D).
    assert (Lt : t < length full) by (apply nth_error_Some; congruence).
    destruct (@mks_split full t Lt At_) as (M1 & M2).
    assert (Ej : j = S (ntok (firstn t full))) by (apply (@GhostTraceRel.mk_inj full); [lia|lia|congruence]).
    assert (F' : find_fn Q entry = Some m) by exact Fm.
    pose proof (@tsig_sigs _ Q entry m fuel chs j R F' (conj J1 Gj) Lr) as Ts.
    change (LockstepLog.sigs_of Q entry fuel chs) with (RecordDefs.sigs_of Q entry fuel chs) in Ts.
    rewrite Ej in Ts. cbn [pred] in Ts. rewrite Ts. exact D. Qed.

  (** the holder at an entry, while a descendant of the making [t] is still to be used *)
  Lemma holder : forall t dst lt x z j q u, H_use_at P entry fuel chs bnd z -> nth_error full t = Some (EMake dst lt x) -> In z L -> settled (firstn (en z) full) z -> t < en z -> en z <= j ->
    anc full t u -> used full j q u -> j < bnd ->
    exists hh n, covered W hh (epos z) = true /\ In n (nodes hh) /\
      depends (fE_ W) (nth (ntok (firstn t full)) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) n.
  Proof.
    intros t dst lt x z j q u Hu Nt Iz Stl Tz Zj An Us Jb.
    assert (Wq : run_facts Q entry fuel = W) by (unfold run_facts, Q; rewrite Fm; reflexivity).
    set (E := OriginGhost.body_edges Q entry fuel). set (gf := OriginGhost.ig (ghost_of Q entry fuel chs m)).
    assert (Ee : E = fE_ W). { unfold E, OriginGhost.body_edges, W. assert (F' : find_fn Q entry = Some m) by exact Fm. rewrite F'. reflexivity. }
    pose proof (@log_entries _ P entry m fuel chs Wfp Fm) as En. cbv zeta in En. unfold entries in En. rewrite Forall_forall in En.
    destruct (En z Iz) as (Fs1 & fr & R & e & s & gh & vm0 & rs0 & K & Le & Ef & Ev_ & Er & Rl & Iv & Fc & Hd_ & Kp & Sg & Ps & _ & Sl). rewrite app_nil_r in *.
    change (full_tr (map resolve_fn P) entry fuel chs) with full in Le, Rl, Kp.
    change (OriginGhost.body_edges (map resolve_fn P) entry fuel) with E in Iv, Sg.
    destruct (@custody_use _ (used _) (@reads_used _) (fun _ _ _ H => proj1 H) _ _ (@WayStart.ways_from_log _ P entry m fuel chs z Wfp Fm Iz) _ _ _ An Us Tz Zj) as (q' & u' & k' & An' & Lk & Kj & Hd & Us').
    assert (Kb : k' < bnd) by lia.
    assert (Ea : UseCells.Entry_at E full z fr R e s gh vm0 rs0 Fs1 K).
    { unfold UseCells.Entry_at. cbv zeta. repeat (split; [assumption|]). assumption. }
    destruct (Hu Stl fr R e s gh vm0 rs0 Fs1 K Ea t Tz (ex_intro _ q' (ex_intro _ u' (ex_intro _ k' (conj An' (conj Lk (conj Kb (conj Hd Us'))))))))
      as (qh & uh & Ah & Lh & Where).
    change (OriginGhost.body_edges Q entry fuel) with E in Where. change (run_facts (res_prog P) entry fuel) with (run_facts Q entry fuel) in Where. rewrite Wq in Where.
    assert (G : exists hh n, sv_of W z hh /\ In n (nodes hh) /\
                  depends E (nth (ntok (firstn t full)) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) n).
    { destruct Where as [(fr1 & e1 & vm1 & v & y & l & c & In_ & Hv & Mg & Vc & ->)|(n & k & y & l & Usb & Dk & Gd & Mg & Ho)].
      - pose proof (@bridge_B _ P entry m fuel chs z Wfp Fm Iz) as BB. cbv zeta in BB. destruct BB as (B1_ & _ & _).
        pose proof (B1_ fr1 e1 vm1 v y l c uh In_ Hv Mg Vc Lh) as J.
        change (OriginGhost.body_edges (map resolve_fn P) entry fuel) with E in J.
        exists (HVar fr1 v), (Rule.V (HVar fr1 v) 0). split.
        { right. exists fr1, e1. split; [exact (in_combine_l _ _ _ _ In_)|]. right. exists v. split; [reflexivity|exact (managed_holds _ _ Hv Mg)]. }
        split; [left; reflexivity|]. exact (@jf_sig E t dst lt x _ uh Nt Ah J).
      - assert (J : Jf E full gf n uh).
        { exact (@jf_of E full gf (en z) gh e s n y l k qh Le (rl_tab Rl) (OriginInv.ifr Iv) (OriginInv.marked_old Iv) Ps Gd Mg Ho uh Lh). }
        pose proof (@jf_sig E t dst lt x n uh Nt Ah J) as D.
        destruct Dk as [Dn Tg].
        assert (Lv : OriginInvEdges.lev 0 n = n).
        { unfold OriginInvEdges.lev. rewrite Nat.add_0_r, Nat.min_l by exact Dn. destruct n as [h d g]. cbn in *. subst g. reflexivity. }
        assert (Us9 : exists b9 j2, sv_of W z b9 /\ j2 <= 2 /\ depends E (nth (ntok (firstn t full)) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) (Rule.V b9 j2)).
        { apply (@usable_reaches E gh (sv_of W z) n Usb _ 0). rewrite Lv. exact D. }
        destruct Us9 as (b9 & j2 & Sv9 & J2_ & D2_).
        exists b9, (Rule.V b9 j2). split; [exact Sv9|]. split; [|exact D2_].
        destruct j2 as [|[|[|j2]]]; [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity|lia]. }
    destruct G as (hh & n & Sv & In_n & D). exists hh, n. split.
    { destruct Sv as [->|(fr1 & e1 & I1 & Sv)]; [apply existsb_exists; exists (mkC HStat 0 (inr None) None); split; [exact (@static_cover _ P entry m fuel Wfp Fm)|reflexivity]|]. pose proof (@run_covered _ P entry m fuel chs Wfp Fm) as Cv.
      assert (Iz' : In z (snd (urun Q entry fuel chs))). { unfold L, log_of in Iz. apply in_rev. exact Iz. }
      apply in_split in Iz' as (A0 & r0 & E0). change (res_prog P) with Q in Cv. rewrite E0 in Cv. apply goodL_at in Cv. unfold good_ in Cv. rewrite Forall_forall in Cv. destruct (Cv _ I1) as [_ Ch].
      destruct Sv as [(v & o & -> & _ & Hc)|(v & -> & Ho)]; [exact Hc|exact (Ch v Ho)]. }
    split; [exact In_n|]. rewrite <- Ee. exact D.
  Qed.

  (** D7 *)
  Theorem run_D7_from : ok_u P entry fuel ->
    H_use P entry fuel chs bnd -> H_lap ->
    forall t i lt l k, lc full t = Some lt -> t < i -> liveB t i -> In (l,k) (accs full i) -> breaks (excl full t) (wide full t) lt l k = false.
  Proof.
    intros Ok Hu Hl t i lt l k Lc Ti Lv Ac.
    unfold lc in Lc. unfold wide, excl, stor.
    destruct (nth_error full t) as [[dst src x| | | | | | | | |]|] eqn:Nt; try discriminate Lc. injection Lc as ->.
    change (Trace.tx x || Trace.tm x) with (Trace.tw x). destruct (breaks (Trace.tx x) (Trace.tw x) lt l k) eqn:Br; [exfalso|reflexivity].
    assert (Pr : pair_ t i dst lt x l k) by (constructor; try assumption; apply liveB_live; assumption).
    destruct (breaks_loci _ _ _ _ _ Br) as (Fst & Pre & Wk & XM).
    assert (Tm : Trace.tw x = true). { destruct XM as [X|X]; [unfold Trace.tw; rewrite X; reflexivity|exact X]. }
    (* the entries after the two events *)
    assert (Ma : In (l,k) (accs full i)) by exact Ac.
    assert (Ti_ : exists xi, In xi L /\ i < en xi) by exact (@WritesLogged.tail_of _ Q entry fuel chs i l k Ma Wk).
    destruct Ti_ as (x9 & I9 & E9).
    destruct (@first_split L i x9 I9 E9) as (M1 & xi & M2 & Fi).
    destruct (@first_split L t x9 I9 ltac:(lia)) as (L1 & xt & L2 & Ft).
    destruct (@rooted_of t i dst lt x l k L1 xt L2 M1 xi M2 Pr Ft Fi) as (Rt & Ri & Nb).
    pose proof (@NodeAgreement.a_bridge _ P entry m fuel chs Wfp Fm) as A. cbv zeta in A. fold Q in A. fold W in A. fold sn in A. fold lit in A.
    change (run_tr Q entry fuel chs) with full in A. fold L in A.
    change (fun k0 => nth k0 (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) with (fun k0 => nth k0 (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) in A.
    set (sig := fun k0 => nth k0 (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) in A.
    destruct Ft as (Et & Ft1 & Ft2). destruct Fi as (Ei & Fi1 & Fi2).
    set (nt_ := RecordLog.lasten 0 L1). set (ni := RecordLog.lasten 0 M1).
    assert (Nt_ : nt_ <= t) by (apply lasten_le; [exact Ft1|lia]).
    assert (Ni : ni <= i) by (apply lasten_le; [exact Fi1|lia]).
    assert (Jt : Just W lit sn (epos xt) (efr xt) (evms xt) sig (ntok (firstn nt_ full)) 0 (firstn (en xt - nt_) (skipn nt_ full))).
    { rewrite Et in A. exact (A_log_split _ _ _ _ _ _ _ _ _ A). }
    assert (Ji : Just W lit sn (epos xi) (efr xi) (evms xi) sig (ntok (firstn ni full)) 0 (firstn (en xi - ni) (skipn ni full))).
    { rewrite Ei in A. exact (A_log_split _ _ _ _ _ _ _ _ _ A). }
    assert (Ixt : In xt L) by (rewrite Et; apply in_or_app; right; left; reflexivity).
    assert (Ixi : In xi L) by (rewrite Ei; apply in_or_app; right; left; reflexivity).
    (* the access *)
    assert (Ei_ : exists ei, nth_error full i = Some ei /\ In (l,k) (accs_e ei)).
    { unfold accs in Ac. destruct (nth_error full i) as [ei|]; [eauto|destruct Ac]. }
    destruct Ei_ as (ei & Ni_ & Aei).
    assert (Asks : asks (evms xi) (l,k) = true). { unfold asks. cbn [fst snd]. rewrite Wk, Ri, Nb. reflexivity. }
    assert (Nh : needs_hold lit lt x && rooted (evms xt) lt = true). { rewrite Rt. unfold needs_hold. change (Trace.tx x || Trace.tm x) with (Trace.tw x). rewrite Tm. reflexivity. }
    pose proof (@seg_nth full nt_ (en xt) t _ Nt_ Ft2 Nt) as St.
    pose proof (@seg_nth full ni (en xi) i _ Ni Fi2 Ni_) as Si.
    assert (Kt : ntok (firstn nt_ full) + ntok (firstn (t - nt_) (firstn (en xt - nt_) (skipn nt_ full))) = ntok (firstn t full))
      by (apply seg_ntok; lia).
    (* the hold and the access record *)
    assert (Rec : exists h xa ja, In h (fH W) /\ hpos h = epos xt /\ loc_is sn (efr xt) (evms xt) lt (hbase h) (hpath h) = true /\
        hnode h = sig (ntok (firstn t full)) /\ kd_tr (htr h) x = true /\ born_at W (epos xt) h /\
        (exists ha, nth_error (fA W) (hown h) = Some ha /\ apos ha = epos xt) /\
        nth_error (fA W) ja = Some xa /\ apos xa = epos xi /\ mode_is k (amode xa) = true /\
        loc_is sn (efr xi) (evms xi) l (abase xa) (apath xa) = true /\ alook_ (fend W) ja = None /\
        ((L1 = M1 /\ xt = xi /\ L2 = M2) -> hown h < ja)).
    { destruct (@first_order L t i L1 xt L2 M1 xi M2 Ti (conj Et (conj Ft1 Ft2)) (conj Ei (conj Fi1 Fi2))) as [(Q1 & Q2 & Q3)|(N & QN)].
      - subst M1 xi M2. fold nt_ in ni. change ni with nt_ in *.
        assert (Lab : t - nt_ < i - nt_) by lia. destruct (just_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ Jt Lab St Si) as (la & ha & lb & hb & Hab & [_ Mt] & [Ai _]).
        rewrite Kt in Mt. destruct (Mt dst lt x eq_refl Nh) as (h & xh & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _).
        destruct (Ai (l,k) Aei Asks) as (ja & xa & J1 & J2 & J3 & J4 & J5 & J6).
        exists h, xa, ja. repeat (split; [assumption|]). split; [exists xh; split; assumption|]. repeat (split; [assumption|]). intros _. lia.
      - destruct (just_one _ _ _ _ _ _ _ _ _ _ _ _ Jt St) as (la & ha & _ & [_ Mt]).
        destruct (just_one _ _ _ _ _ _ _ _ _ _ _ _ Ji Si) as (lb & hb & _ & [Ai _]).
        rewrite Kt in Mt. destruct (Mt dst lt x eq_refl Nh) as (h & xh & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & _).
        destruct (Ai (l,k) Aei Asks) as (ja & xa & J1 & J2 & J3 & J4 & J5 & J6).
        exists h, xa, ja. repeat (split; [assumption|]). split; [exists xh; split; assumption|]. repeat (split; [assumption|]).
        intros (_ & Q2 & _). exfalso. rewrite QN in Ei. rewrite Et in Ei. rewrite <- app_assoc in Ei. apply app_inv_head in Ei.
        cbn [app] in Ei. subst xi. injection Ei as Ei.
        (* an entry does not come again after itself: [en] would not be past [i] *)
        assert (En_ : en xt <= i).
        { assert (Iin : In xt M1) by (rewrite QN; apply in_or_app; right; left; reflexivity).
          rewrite Forall_forall in Fi1. exact (Fi1 _ Iin). }
        lia. }
    destruct Rec as (h & xa & ja & Ih & Hpos & Hloc & Hnode & Hkd & Hborn & (ho & Ho1 & Ho2) & Na & Pa & Ka & La & Fe & Same).
    (* one base, a prefix *)
    assert (Base : abase xa = hbase h) by exact (@CellNames.name_of _ P entry m fuel chs Wfp Fm xi xt l lt (abase xa) (hbase h) (apath xa) (hpath h) Ixi Ixt La Hloc Fst).
    assert (Ov : s4_overlap (abase xa) (apath xa) (hbase h) (hpath h) = true).
    { unfold s4_overlap. rewrite Base. assert (Bb : base_eqb (hbase h) (hbase h) = true) by (destruct (hbase h); cbn; rewrite ?Nat.eqb_refl; reflexivity).
      rewrite Bb. cbn [andb]. unfold loc_is in La, Hloc. apply andb_prop in La as [P1 _]. apply andb_prop in Hloc as [P2 _].
      apply nl_eqb_eq in P1, P2. rewrite <- P1, <- P2. exact Pre. }
    (* still used, and the own access *)
    assert (Use : still_used W h (apos xa) /\ (hown h < ja \/ exists b, s6_carried W h b)).
    { rewrite Pa.
      destruct (@first_order L t i L1 xt L2 M1 xi M2 Ti (conj Et (conj Ft1 Ft2)) (conj Ei (conj Fi1 Fi2))) as [Same_|(N & QN)].
      { pose proof (Same Same_) as Lt_. destruct Same_ as (_ & <- & _). split; [|left; exact Lt_].
        left. split; [split; [rewrite Hpos; apply le_n|left; rewrite Hpos; apply le_n]|].
        rewrite Hpos. apply Relation_Operators.rt_refl. }
      (* the entry before the access *)
      assert (Ny : exists y M0, M1 = M0 ++ [y] /\ en y = ni /\ en xt <= en y /\ In y L).
      { assert (M1 <> []) by (rewrite QN; destruct L1; discriminate).
        destruct (exists_last H) as (M0 & y & E). exists y, M0. split; [exact E|]. split.
        { unfold ni. rewrite E. symmetry. apply RecordLog.lasten_snoc. }
        split.
        2:{ rewrite Ei, E, <- app_assoc. apply in_or_app. right. left. reflexivity. }
        assert (Ix : In xt M1) by (rewrite QN; apply in_or_app; right; left; reflexivity).
        rewrite E in Ix. apply in_app_or in Ix as [Ix|[<-|[]]]; [|apply le_n].
        apply (@log_mono M0 y (xi :: M2) xt); [rewrite Ei, E, <- app_assoc; reflexivity|exact Ix]. }
      destruct Ny as (y & M0 & EM & Ey & Xy & Iy).
      assert (Ty : t < en y) by lia.
      assert (PS : epos y = epos xi /\ settled (firstn (en y) full) y).
      { apply (@pre_pos i l k M0 y xi M2); [rewrite Ei, EM, <- app_assoc; reflexivity|lia|exact Fi2|exact Ac|exact Wk|exact Ri|exact Nb]. }
      destruct PS as [Pos Sy].
      (* a holder at [y] *)
      assert (Us : exists j q u, i <= j /\ j < bnd /\ anc full t u /\ used full j q u).
      { destruct Lv as (j & u & J1 & Jb & J2 & J3 & J4).
        destruct (used_of full j u J3) as (q & Uq). exists j, q, u. auto. }
      destruct Us as (j & q & u & Ij & Jb & Au & Uj).
      assert (Yj : en y <= j) by lia.
      destruct (@holder t dst lt x y j q u (Hu y Iy) Nt Iy Sy Ty Yj Au Uj Jb) as (hh & n & Cv & In_n & Dp).
      change (nth (ntok (firstn t full)) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) with (sig (ntok (firstn t full))) in Dp.
      rewrite <- Hnode in Dp. rewrite Pos in Cv.
      assert (Dec : (epos xi <= epos xt \/ ~ leads W (hpos h) (epos xi)) \/ (epos xt < epos xi /\ leads W (hpos h) (epos xi))).
      { destruct (le_lt_dec (epos xi) (epos xt)) as [Ale|Alt]; [left; left; exact Ale|].
        destruct (Check.leads_b W (hpos h) (epos xi)) eqn:Ab; [right; split; [exact Alt|apply Check.leads_spec; exact Ab]|left; right].
        intro X. apply Check.leads_spec in X. congruence. }
      destruct Dec as [Lap|[Fwd Nap]].
      - (* a lap *)
        destruct (Hl t i dst lt x l k L1 xt L2 M1 xi M2 h Pr (conj Et (conj Ft1 Ft2)) (conj Ei (conj Fi1 Fi2)) ltac:(lia) Lap Ih Hpos Hloc Hborn
                    ltac:(exists (apath xa); rewrite <- Base; exact La))
          as (b & z & Iz & Sz & Z1 & Z2 & Zp & Bl & Lp & Bw & R & Ldb & Nbr).
        assert (Tz : t < en z) by lia.
        assert (Zj : en z <= j) by lia.
        destruct (@holder t dst lt x z j q u (Hu z Iz) Nt Iz Sz Tz Zj Au Uj Jb) as (hh2 & n2 & Cv2 & In2 & Dp2).
        change (nth (ntok (firstn t full)) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) with (sig (ntok (firstn t full))) in Dp2.
        rewrite <- Hnode in Dp2. rewrite Zp in Cv2.
        pose proof (@carried_by_holder W h hh2 n2 b Cv2 In2 Dp2 Bl Lp Bw Ldb Nbr) as Car.
        split; [right; exists b; split; [exact Car|split; [exact R|exact (@holds_of_cover W h hh n (epos xi) Cv In_n Dp)]]|right; exists b; exact Car].
      - split.
        + left. split; [|exact Nap]. apply (@used_at_holder W h hh n (epos xi) Cv In_n Dp). lia.
        + left. apply (proj2 (@AccessOrder.facts_sorted _ (res_prog P) fuel m) (hown h) ja ho xa Ho1 Na). lia. }
    destruct Use as [Su Own].
    assert (Md : amode xa = mode_of k \/ (k = KWrite /\ amode xa = MV)) by exact (mode_of_is _ _ Wk Ka).
    assert (Ex : Trace.tx x = kx (htr h) /\ Trace.tw x = storing (htr h)).
    { destruct (htr h), x; try discriminate Hkd; split; reflexivity. }
    destruct Ex as [Ex Em]. rewrite Ex, Em in Br.
    refine (@accepted_no_breaks W h ja xa lt l k (Ok m Fm) Ih Na _ Md Br).
    split; [exact Ov|]. split; [exact Su|]. split; [exact Own|]. intros o Ho. rewrite Fe in Ho. discriminate Ho.
  Qed.
End D.
End WithTable.

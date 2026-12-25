(** RecordSteps.v -- bridge A, one theorem per statement that is not compound and no call: what [gtemps (atom ..)] adds is justified by the
    records of the walk that the hypotheses name ([Has], [Holds]: facts of [W] only). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Trace TraceSem RecordDefs RecordPlaces RecordStatement RecordLeaf.

Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Section S.
  Variables (F:Rule.frame) (w W:facts) (sn q:nat) (e:env) (fsK:list (nat*env)) (vmsK:list (list (nat*nat))) (sig:nat -> node).
  Variables (g:ghost) (k m:nat).
  Let lit := 2 * (2 + sn).
  Let fs := (ffid F, e) :: fsK.
  Let vms := vm g :: vmsK.
  Hypothesis Bl : below (nv g) vms.
  Abbreviation J := (Jd W lit sn q fs vms sig g).

  (** the walk has the access [(b,p,md)] with the index [j] at the position of the statement, and it is no destructor's *)
  Definition Has (j:nat) (b:Rule.base) (p:list nat) (md:mode) : Prop :=
    j < m /\ nth_error (fA W) j = Some (mkA q b p md) /\ alook_ (fend W) j = None.
  (** the walk has a hold on [(b,p)] at the node [n], of the kind [kk] *)
  Definition Holds (b:Rule.base) (p:list nat) (n:node) (kk:kd) : Prop :=
    exists h, In h (fH W) /\ hpos h = q /\ hbase h = b /\ hpath h = p /\ hnode h = n /\ htr h = kk /\ born_at W q h /\ Has (hown h) b p (md_of kk).

  Lemma rec_of : forall j b p md l kk, Has j b p md -> mode_is kk md = true -> (rooted vms l = true -> loc_is sn fs vms l b p = true) ->
    rec_if W sn q fs vms 0 m (l, kk).
  Proof. intros j b p md l kk (Lt & N & E) M L As. unfold asks in As. apply andb_prop in As as [_ Ro]. cbn [fst] in Ro.
    exists j, (mkA q b p md). split; [split; [apply Nat.le_0_l|exact Lt]|]. repeat split; try assumption. exact (L Ro). Qed.
  Lemma rec_bare : forall c, rec_if W sn q fs vms 0 m (vloc_ c, KWrite).
  Proof. intros c As. rewrite asks_bare in As. discriminate As. Qed.
  Lemma rec_quiet : forall l kk, writes kk = false -> rec_if W sn q fs vms 0 m (l, kk).
  Proof. intros l kk H As. unfold asks in As. cbn [snd] in As. rewrite H in As. discriminate As. Qed.
  Lemma make_of : forall b p kk l i, Holds b p (sig i) kk -> kk <> KR -> (rooted vms l = true -> loc_is sn fs vms l b p = true) ->
    make_if W lit sn q fs vms sig i 0 m l (tribe_of kk).
  Proof. intros b p kk l i (h & I & P & B & Pa & N & T & Bo & Ha) Nk L H. apply andb_prop in H as [_ Ro]. destruct Ha as (Lt & Na & Fe).
    exists h, (mkA q b p (md_of kk)). split; [exact I|]. split; [exact P|]. split; [rewrite B, Pa; exact (L Ro)|]. split; [exact N|].
    split; [rewrite T; destruct kk; try reflexivity; contradiction|]. split; [exact Bo|]. split; [split; [apply Nat.le_0_l|exact Lt]|].
    repeat split; try assumption; cbn [abase apath amode]; try (symmetry; assumption); rewrite T; reflexivity. Qed.
  Lemma make_none : forall x l i, x = TS -> Nat.odd (fst l) = true \/ fst l = lit -> make_if W lit sn q fs vms sig i 0 m l x.
  Proof. intros x l i -> H N. exfalso. apply andb_prop in N as [N _]. unfold needs_hold in N. cbn [tx tm orb] in N.
    apply andb_prop in N as [Ev Li]. destruct H as [O|H]; [rewrite <- Nat.negb_odd, O in Ev; discriminate|].
    rewrite H, Nat.eqb_refl in Li. discriminate. Qed.

  Lemma var_loc : forall v c, alook (vm g) v = Some c -> loc_is sn fs vms (vloc_ c) (BVar (ffid F) v) [] = true.
  Proof. intros v c H. unfold loc_is, fs, vms. cbn [vloc_ fst snd map nl_eqb andb combine existsb]. rewrite Nat.eqb_refl, H, Nat.eqb_refl. reflexivity. Qed.
  Lemma loc_dr : forall l b p, loc_is sn fs vms l b p = true -> loc_is sn fs vms (fst l, snd l ++ [Dr]) b (p ++ [star]) = true.
  Proof. intros l b p H. unfold loc_is in *. cbn [fst snd]. apply andb_prop in H as [P B]. apply andb_true_iff. split; [|exact B].
    apply nl_eqb_eq in P. apply nl_eqb_eq. rewrite map_app, P. reflexivity. Qed.
  Lemma odd_vobj : forall c, Nat.odd (vobj c) = true.
  Proof. intro c. unfold vobj. replace (2*c+1) with (1 + 2*c) by lia. rewrite Nat.odd_add_mul_2. reflexivity. Qed.

  (* ---------- the value of the variable [u] goes to [dst] ---------- *)
  (** what the walk has for it: a transfer, or the decay of a [$] *)
  Definition SrcRec (i u:nat) (k0:kd) (tk:option kd) : Prop :=
    (is_xfer k0 tk = true -> exists j, Has j (BVar (ffid F) u) [] MV) /\
    (is_decay k0 tk = true -> kx k0 = true -> Holds (BVar (ffid F) u) [star] (sig i) (arrives k0 tk) /\ exists j, Has j (BVar (ffid F) u) [star] (md_of (arrives k0 tk))).
  Lemma var_move : forall g1 u dst k0 tk pre, adds g g1 pre -> Forall (free lit vms) pre ->
    (exists c, alook (vm g) u = Some c) -> SrcRec (k + ntok pre) u k0 tk -> rec_if W sn q fs vms 0 m (dst, KWrite) ->
    J (emit g1 (move_ev (vloc_ (vc g u)) dst k0 tk)) k.
  Proof.
    intros g1 u dst k0 tk pre A Fr (c & Hc) (X & D) Wd. unfold vc. rewrite Hc.
    eapply jd_move with (pre := pre) (m := m); try eassumption.
    - intro Xf. destruct (X Xf) as (j & H). eapply rec_of; [exact H|reflexivity|]. intros _. apply var_loc, Hc.
    - intro Dk. cbn [fst snd vloc_ app].
      assert (L : loc_is sn fs vms (vobj c, [Dr]) (BVar (ffid F) u) [star] = true) by exact (@loc_dr _ _ _ (var_loc _ Hc)).
      assert (K : kx k0 = true \/ arrives k0 tk = KS).
      { destruct k0; destruct tk as [[]|]; try discriminate Dk; cbn; auto. }
      assert (Nk : arrives k0 tk <> KR) by (destruct k0; destruct tk as [[]|]; discriminate).
      destruct K as [K0|K].
      + destruct (D Dk K0) as (Ho & j & Ha). split.
        * eapply rec_of; [exact Ha|revert Nk; clear; destruct (arrives k0 tk); intro Nk; try reflexivity; congruence|]. intros _. exact L.
        * apply (@make_of (BVar (ffid F) u) [star] (arrives k0 tk)); [exact Ho|exact Nk|intros _; exact L].
      + rewrite K. split; [apply rec_quiet; reflexivity|apply make_none; [reflexivity|left; apply odd_vobj]]. Qed.

  (* ---------- a value that lies at [l] (a place or the static cell), whose record is [(b,p)], goes into the variable [v] ---------- *)
  Lemma load_move : forall g1 g2 l b p v c k0 tk pre pre2, adds g g1 pre -> Forall (free lit vms) pre ->
    adds g1 g2 pre2 -> Forall (free lit vms) pre2 -> vm g2 = vm g -> nv g <= nv g2 ->
    alook (vm g) v = Some c -> (rooted vms l = true -> loc_is sn fs vms l b p = true) ->
    (is_xfer k0 tk = true -> exists j, Has j b p MV) ->
    (is_decay k0 tk = true -> kx k0 = true -> Holds b (p ++ [star]) (sig (k + ntok (pre ++ pre2))) (arrives k0 tk) /\ exists j, Has j b (p ++ [star]) (md_of (arrives k0 tk))) ->
    J (load_ev g2 l v k0 tk) k.
  Proof.
    intros g1 g2 l b p v c k0 tk pre pre2 A Fr A2 Fr2 Vm Nv Hc Lc X D.
    assert (A0 : adds g g2 (pre ++ pre2)) by exact (adds_trans A A2).
    assert (Fr0 : Forall (free lit vms) (pre ++ pre2)) by (apply Forall_app; split; assumption).
    assert (Vc : vc g2 v = c) by (unfold vc; rewrite Vm, Hc; reflexivity).
    assert (L : rooted vms (fst l, snd l ++ [Dr]) = true -> loc_is sn fs vms (fst l, snd l ++ [Dr]) b (p ++ [star]) = true).
    { intro Ro. apply loc_dr, Lc. exact Ro. }
    assert (Gen : (k0 = KM -> tk <> Some KS) -> J (emit g2 (move_ev l (vloc_ c) k0 tk)) k).
    { intro NT. eapply jd_move with (pre := pre ++ pre2) (m := m); try eassumption.
      - intro Xf. destruct (X Xf) as (j & H). eapply rec_of; [exact H|reflexivity|exact Lc].
      - apply rec_bare.
      - intro Dk.
        assert (K0 : kx k0 = true) by (destruct k0; destruct tk as [[]|]; try discriminate Dk; try reflexivity; exfalso; apply NT; reflexivity).
        assert (Nk : arrives k0 tk <> KR) by (destruct k0; destruct tk as [[]|]; discriminate).
        destruct (D Dk K0) as (Ho & j & Ha). split.
        + eapply rec_of; [exact Ha|revert Nk; clear; destruct (arrives k0 tk); intro Nk; try reflexivity; congruence|exact L].
        + apply (@make_of b (p ++ [star])); [exact Ho|exact Nk|exact L]. }
    unfold load_ev. rewrite Vc. destruct k0; try (apply Gen; discriminate).
    destruct tk as [[]|]; try (apply Gen; intros _; discriminate).
    (* a [&mut] that decays where it is loaded goes through a binding of its own *)
    cbn [gfresh]. set (g3 := mkG (evs g2) (vm g2) (vstack g2) (S (nv g2)) (rslot g2) (bks g2)).
    assert (Vc3 : vc g3 v = c) by exact Vc. rewrite Vc3.
    assert (U : forall sp, rooted vms (vobj (nv g2), sp) = false) by (intro sp; apply (@fresh_unrooted vms (nv g)); assumption).
    set (x1 := ECopy l (vloc_ (nv g2))).
    assert (F1 : free lit vms x1).
    { split; [|discriminate]. intros a I. unfold x1, accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I. apply in_app_or in I.
      destruct I as [I|I]; destruct I as [<-|I]; try (apply in_map_iff in I as (? & <- & _); reflexivity); try reflexivity.
      apply asks_bare. }
    eapply jd_one with (pre := (pre ++ pre2) ++ [x1]) (g1 := emit g3 [x1]) (post := []) (m := 0)
      (x := EMake (vloc_ c) (vobj (nv g2), [Dr]) TS) (g2 := emit g3 [x1; EMake (vloc_ c) (vobj (nv g2), [Dr]) TS]).
    - unfold adds, emit. cbn [evs rev app g3]. rewrite A0. rewrite !rev_app_distr. reflexivity.
    - apply Forall_app. split; [exact Fr0|constructor; [exact F1|constructor]].
    - reflexivity.
    - apply adds_refl.
    - constructor.
    - split; [apply accs_recs|].
      + intros a I As. cbn [main_accs] in I. destruct I as [<-|[<-|[]]]; [discriminate As|]. rewrite asks_bare in As. discriminate As.
      + intros d s x E H. injection E as <- <- <-. rewrite U, andb_false_r in H. discriminate H. Qed.

  (* ---------- the places ---------- *)
  (** the way runs in an environment [e0] that binds the same objects (a statement may have read a variable before it takes the way) *)
  Section Way.
    Variables (e0:env) (pl:Syntax.place) (sg:Sem.st) (g1:ghost) (lc:locus) (rr:loc*fam) (s1:Sem.st).
    Hypothesis Way : tplace e0 g pl sg = (g1, lc, Some rr, s1).
    Hypothesis Ok : pl_ok sn e0 g (chosen pl sg).
    Hypothesis Eo : eo e0 = eo e.
    Let b := rbase (s4_resolve F w pl).
    Let p := rpath (s4_resolve F w pl).
    Lemma way_loc : rooted vms lc = true -> loc_is sn fs vms lc b p = true.
    Proof. intro Ro. pose proof Way as W0. unfold tplace in W0.
      pose proof (@place_loc F w sn e0 fsK vmsK _ _ _ _ _ _ _ Ok Bl W0 Ro) as H.
      assert (E : rbase (s4_resolve F w (chosen pl sg)) = b /\ rpath (s4_resolve F w (chosen pl sg)) = p).
      { unfold b, p, chosen. destruct (elems_pl pl sg) as [[p'|] s'] eqn:E; [|split; reflexivity].
        destruct (elems_resolve F w _ _ E) as (A0 & B0 & _). split; assumption. }
      destruct E as [E1 E2]. rewrite E1, E2 in H. unfold loc_is, fs, vms in *. cbn [combine existsb fst snd] in *.
      rewrite <- Eo. exact H. Qed.
    Lemma way_free : exists pre, adds g g1 pre /\ Forall (free lit vms) pre /\ ntok pre = ntok pre /\ Forall silent pre.
    Proof. pose proof Way as W0. unfold tplace in W0. destruct (tres_quiet _ _ _ _ W0) as (l & E & S).
      exists l. split; [exact E|]. split; [eapply Forall_impl; [|exact S]; intros x; apply silent_free|]. split; [reflexivity|exact S]. Qed.
    Lemma way_maps : vm g1 = vm g /\ nv g <= nv g1.
    Proof. pose proof Way as W0. unfold tplace in W0. destruct (tres_gmono _ _ _ _ W0) as (A0 & B0 & _). split; assumption. Qed.
  End Way.

  (** the tokens that the way makes (vouched loads) *)
  Definition way_toks (g1:ghost) : nat := ntok (rev (firstn (length (evs g1) - length (evs g)) (evs g1))).
  Lemma way_toks_eq : forall g1 pre, adds g g1 pre -> way_toks g1 = ntok pre.
  Proof. intros g1 pre A. unfold way_toks. rewrite A, length_app, length_rev.
    replace (length pre + length (evs g) - length (evs g)) with (length (rev pre)) by (rewrite length_rev; lia).
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, rev_involutive. reflexivity. Qed.

  (* ---------- the statements ---------- *)
  Notation J' := (fun g' => J g' k).
  Lemma j_free1 : forall g1 pre x g2, adds g g1 pre -> Forall (free lit vms) pre -> adds g1 g2 [x] -> free lit vms x -> J g2 k.
  Proof. intros g1 pre x g2 A Fr B Fx. eapply jd_free with (l := pre ++ [x]); [exact (adds_trans A B)|].
    apply Forall_app. split; [exact Fr|constructor; [exact Fx|constructor]]. Qed.
  Lemma free_write : forall c, free lit vms (EWrite (vloc_ c)).
  Proof. intro c. split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I.
    destruct I as [<-|I]; [apply asks_bare|]. apply in_map_iff in I as (? & <- & _). reflexivity. Qed.
  Lemma free_wild : forall c x0 p0, free lit vms (EWild (vloc_ c) x0 p0).
  Proof. intros c x0 p0. split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I.
    destruct I as [<-|I]; [apply asks_bare|]. apply in_map_iff in I as (? & <- & _). reflexivity. Qed.

  Theorem a_SRead : forall e0 pl sg g1 lc rr s1, tplace e0 g pl sg = (g1, lc, Some rr, s1) -> J (emit g1 [ERead lc]) k.
  Proof. intros e0 pl sg g1 lc rr s1 Way. destruct (@way_free _ _ _ _ _ _ _ Way) as (pre & A & Fr & _). eapply j_free1; try eassumption.
    - apply adds_emit.
    - apply silent_free, reads_silent. Qed.

  Theorem a_SSetk : forall e0 pl sg g1 lc rr s1 j md, tplace e0 g pl sg = (g1, lc, Some rr, s1) -> pl_ok sn e0 g (chosen pl sg) -> eo e0 = eo e ->
    mode_is KWrite md = true -> Has j (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) md -> J (add_w (emit g1 [ETouch lc])) k.
  Proof. intros e0 pl sg g1 lc rr s1 j md Way Ok Eo Hm H. destruct (@way_free _ _ _ _ _ _ _ Way) as (pre & A & Fr & _).
    eapply jd_one with (g1 := g1) (pre := pre) (post := []) (x := ETouch lc) (m := m) (g2 := emit g1 [ETouch lc]); [exact A|exact Fr|reflexivity|reflexivity|constructor|].
    apply ev_write. eapply rec_of; [exact H|exact Hm|]. exact (@way_loc _ _ _ _ _ _ _ Way Ok Eo). Qed.

  (** a new reference on a place goes into [v]; [n]: the node of the hold, [sig] of this making *)
  Theorem a_SRef : forall e0 pl sg g1 lc rr s1 v kk tk j c, tplace e0 g pl sg = (g1, lc, Some rr, s1) -> pl_ok sn e0 g (chosen pl sg) ->
    eo e0 = eo e -> kk <> KR -> (forall k', tk = Some k' -> kd_decays kk k' = false) -> alook (vm g) v = Some c ->
    Has j (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) (md_of kk) ->
    Holds (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) (sig (k + way_toks g1)) kk ->
    forall g2, evs g2 = evs g1 -> vm g2 = vm g1 -> J (def_new g2 v kk tk (fun d => [EMake d lc (tribe_of kk)])) k.
  Proof. intros e0 pl sg g1 lc rr s1 v kk tk j c Way Ok Eo Nk Nd Hc H Ho g2 E2 V2. destruct (@way_free _ _ _ _ _ _ _ Way) as (pre & A & Fr & _).
    destruct (@way_maps _ _ _ _ _ _ _ Way) as [Vm _].
    assert (Ec : vc g2 v = c) by (unfold vc; rewrite V2, Vm, Hc; reflexivity).
    assert (D : def_new g2 v kk tk (fun d => [EMake d lc (tribe_of kk)]) = emit g2 [EMake (vloc_ c) lc (tribe_of kk)]).
    { unfold def_new. rewrite Ec. destruct tk as [k'|]; [rewrite (Nd k' eq_refl)|]; reflexivity. }
    rewrite D. eapply jd_one with (g1 := g1) (pre := pre) (post := []) (x := EMake (vloc_ c) lc (tribe_of kk)) (m := m)
      (g2 := emit g2 [EMake (vloc_ c) lc (tribe_of kk)]);
      [exact A|exact Fr| |apply adds_refl|constructor|].
    - unfold adds, emit. cbn [evs rev app]. rewrite E2. reflexivity.
    - apply ev_make.
      + eapply rec_of; [exact H|destruct kk; try reflexivity; contradiction|]. exact (@way_loc _ _ _ _ _ _ _ Way Ok Eo).
      + apply rec_bare.
      + rewrite <- (way_toks_eq A). eapply make_of; [exact Ho|exact Nk|]. exact (@way_loc _ _ _ _ _ _ _ Way Ok Eo). Qed.
  (** ... a [%] one: no record *)
  Theorem a_SRef_raw : forall e0 pl sg g1 lc rr s1 c, tplace e0 g pl sg = (g1, lc, Some rr, s1) -> J (emit g1 [ERead lc; EWrite (vloc_ c)]) k.
  Proof. intros e0 pl sg g1 lc rr s1 c Way. destruct (@way_free _ _ _ _ _ _ _ Way) as (pre & A & Fr & _).
    eapply jd_free with (l := pre ++ [ERead lc; EWrite (vloc_ c)]); [exact (adds_trans A (adds_emit _ _))|].
    apply Forall_app. split; [exact Fr|]. constructor; [apply silent_free, reads_silent|constructor; [apply free_write|constructor]]. Qed.

  (** a value from the variable [u] into a binding, the result slot, or the static cell *)
  Theorem a_SCopy : forall e0 u tk, (exists c, alook (vm g) u = Some c) -> (forall k0, vkd e0 u = Some k0 -> SrcRec k u k0 tk) ->
    forall c', J (emit g (mv_var e0 g u (vloc_ c') tk)) k.
  Proof. intros e0 u tk Hu R c'. unfold mv_var. destruct (vkd e0 u) as [k0|] eqn:Vk.
    - eapply var_move with (pre := []); [apply adds_refl|constructor|exact Hu|change (ntok []) with 0; rewrite Nat.add_0_r; exact (R k0 eq_refl)|apply rec_bare].
    - eapply jd_free with (l := []); [reflexivity|constructor]. Qed.
  Theorem a_SGst : forall e0 u tk j, (exists c, alook (vm g) u = Some c) -> (forall k0, vkd e0 u = Some k0 -> SrcRec k u k0 tk) ->
    Has j BStat [] MW -> forall o, o <= 2 + sn -> J (add_w (emit g (mv_var e0 g u (oobj o, []) tk))) k.
  Proof. intros e0 u tk j Hu R H o Lo. assert (G : J (emit g (mv_var e0 g u (oobj o, []) tk)) k).
    { unfold mv_var. destruct (vkd e0 u) as [k0|] eqn:Vk.
      - eapply var_move with (pre := []); [apply adds_refl|constructor|exact Hu|change (ntok []) with 0; rewrite Nat.add_0_r; exact (R k0 eq_refl)|].
        eapply rec_of; [exact H|reflexivity|]. intros _. unfold loc_is. cbn [fst snd map nl_eqb andb]. unfold oobj.
        rewrite Nat.even_mul. cbn [Nat.even orb andb]. apply Nat.leb_le. lia.
      - eapply jd_free with (l := []); [reflexivity|constructor]. }
    exact G. Qed.

  (** a load: from a place, or from the static cell *)
  Definition LoadRec (b:Rule.base) (p:list nat) (i:nat) (k0:kd) (tk:option kd) : Prop :=
    (is_xfer k0 tk = true -> exists j, Has j b p MV) /\
    (is_decay k0 tk = true -> kx k0 = true -> Holds b (p ++ [star]) (sig i) (arrives k0 tk) /\ exists j, Has j b (p ++ [star]) (md_of (arrives k0 tk))).
  Theorem a_load : forall g1 lc g2 lc2 v k0 tk b p pre c, adds g g1 pre -> Forall (free lit vms) pre ->
    vm g1 = vm g -> nv g <= nv g1 -> tload g1 lc = (g2, lc2) -> alook (vm g) v = Some c ->
    (rooted vms lc = true -> loc_is sn fs vms lc b p = true) -> (forall pre2, adds g1 g2 pre2 -> LoadRec b p (k + ntok (pre ++ pre2)) k0 tk) ->
    J (load_ev g2 lc2 v k0 tk) k.
  Proof. intros g1 lc g2 lc2 v k0 tk b p pre c A Fr Vm Nv T Hc Lc R.
    destruct (tload_quiet _ _ T) as (pre2 & E2 & S2). destruct (tload_spec _ _ T) as ((V2 & N2 & _) & Sh).
    destruct (R pre2 E2) as (X & D).
    assert (Fr2 : Forall (free lit vms) pre2) by (eapply Forall_impl; [|exact S2]; intros x; apply silent_free).
    eapply load_move with (g1 := g1) (pre := pre) (pre2 := pre2) (b := b) (p := p) (c := c); try eassumption.
    - rewrite V2. exact Vm.
    - lia.
    - intro Ro. destruct Sh as [->|(t & Lt & ->)]; [exact (Lc Ro)|].
      exfalso. unfold own_l in Ro. rewrite (@fresh_unrooted vms (nv g)) in Ro; [discriminate|exact Bl|lia]. Qed.

  Theorem a_SStore : forall e0 e1 pl sg g1 lc rr s1 u tk j, tplace e0 g pl sg = (g1, lc, Some rr, s1) -> pl_ok sn e0 g (chosen pl sg) ->
    eo e0 = eo e -> (exists c, alook (vm g) u = Some c) -> (forall k0, vkd e1 u = Some k0 -> SrcRec (k + way_toks g1) u k0 tk) ->
    Has j (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) MW -> J (add_w (emit g1 (mv_var e1 g1 u lc tk))) k.
  Proof. intros e0 e1 pl sg g1 lc rr s1 u tk j Way Ok Eo Hu R H. destruct (@way_free _ _ _ _ _ _ _ Way) as (pre & A & Fr & _).
    destruct (@way_maps _ _ _ _ _ _ _ Way) as [Vm _].
    assert (G : J (emit g1 (mv_var e1 g1 u lc tk)) k).
    { unfold mv_var. destruct (vkd e1 u) as [k0|] eqn:Vk.
      - assert (Ec : vc g1 u = vc g u) by (unfold vc; rewrite Vm; reflexivity). rewrite Ec.
        eapply var_move; [exact A|exact Fr|exact Hu|rewrite <- (way_toks_eq A); exact (R k0 eq_refl)|].
        eapply rec_of; [exact H|reflexivity|]. exact (@way_loc _ _ _ _ _ _ _ Way Ok Eo).
      - eapply jd_free with (l := pre); [exact A|exact Fr]. }
    exact G. Qed.

  (** the statements that ask for nothing *)
  Lemma j_quiet : forall l, Forall (free lit vms) l -> J (emit g l) k.
  Proof. intros l H. eapply jd_free with (l := l); [apply adds_emit|exact H]. Qed.
  Lemma j_none : forall g1, evs g1 = evs g -> J g1 k.
  Proof. intros g1 E. eapply jd_free with (l := []); [exact E|constructor]. Qed.
  Lemma free_put : forall qa x0 p0, free lit vms (EPut qa x0 p0).
  Proof. intros qa x0 p0. split; [intros a []|discriminate]. Qed.
  Theorem a_SKill : forall c, J (emit g [EWrite (vloc_ c)]) k.
  Proof. intro c. apply j_quiet. constructor; [apply free_write|constructor]. Qed.
  Theorem a_SUnm : forall l c, J (emit g [ERead l; EWrite (vloc_ c)]) k.
  Proof. intros l c. apply j_quiet. constructor; [apply silent_free, reads_silent|constructor; [apply free_write|constructor]]. Qed.
  (** [SLit] (the literals' object is [2 + sn]) and [SMng] (a making from [%]): a new token in a binding of its own kind *)
  Lemma def_plain : forall g2 v kk tk mk0 c, (forall k', tk = Some k' -> kd_decays kk k' = false) -> alook (vm g) v = Some c ->
    vm g2 = vm g -> def_new g2 v kk tk mk0 = emit g2 (mk0 (vloc_ c)).
  Proof. intros g2 v kk tk mk0 c Nd Hc Vm. assert (Ec : vc g2 v = c) by (unfold vc; rewrite Vm, Hc; reflexivity).
    unfold def_new. rewrite Ec. destruct tk as [k'|]; [rewrite (Nd k' eq_refl)|]; reflexivity. Qed.
  Theorem a_SLit : forall v tk c, (forall k', tk = Some k' -> kd_decays KS k' = false) -> alook (vm g) v = Some c ->
    J (def_new g v KS tk (fun d => [EMake d (oobj (2 + sn), []) TS])) k.
  Proof. intros v tk c Nd Hc. rewrite (@def_plain g v KS tk _ c Nd Hc eq_refl). apply j_quiet. constructor; [|constructor]. split.
    - intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I. apply in_app_or in I.
      destruct I as [[<-|I]|[<-|I]]; try (apply in_map_iff in I as (? & <- & _); reflexivity); [reflexivity|apply asks_bare].
    - intros d s x E. injection E as <- <- <-. apply not_true_iff_false. intro H. apply andb_prop in H as [H _]. unfold needs_hold, lit, oobj in H. cbn [tx tm orb fst] in H.
      rewrite Nat.eqb_refl, andb_false_r in H. discriminate H. Qed.
  Theorem a_SMng : forall g2 v kk tk c l0, (forall k', tk = Some k' -> kd_decays kk k' = false) -> alook (vm g) v = Some c ->
    vm g2 = vm g -> evs g2 = evs g -> J (def_new g2 v kk tk (fun d => [EWild d (tribe_of kk) l0])) k.
  Proof. intros g2 v kk tk c l0 Nd Hc Vm E. rewrite (@def_plain g2 v kk tk _ c Nd Hc Vm).
    eapply jd_free with (l := [EWild (vloc_ c) (tribe_of kk) l0]).
    - unfold adds, emit. cbn [evs rev app]. rewrite E. reflexivity.
    - constructor; [apply free_wild|constructor]. Qed.

  Theorem a_SLoad : forall e0 pl sg g1 lc rr s1 g2 lc2 v k0 tk c, tplace e0 g pl sg = (g1, lc, Some rr, s1) -> pl_ok sn e0 g (chosen pl sg) ->
    eo e0 = eo e -> tload g1 lc = (g2, lc2) -> alook (vm g) v = Some c ->
    (forall pre2, adds g1 g2 pre2 -> LoadRec (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) (k + way_toks g1 + ntok pre2) k0 tk) ->
    J (load_ev g2 lc2 v k0 tk) k.
  Proof. intros e0 pl sg g1 lc rr s1 g2 lc2 v k0 tk c Way Ok Eo T Hc R. destruct (@way_free _ _ _ _ _ _ _ Way) as (pre & A & Fr & _).
    destruct (@way_maps _ _ _ _ _ _ _ Way) as [Vm Nv].
    eapply a_load with (pre := pre) (c := c); try eassumption.
    - exact (@way_loc _ _ _ _ _ _ _ Way Ok Eo).
    - intros pre2 E2. assert (N : k + ntok (pre ++ pre2) = k + way_toks g1 + ntok pre2).
      { rewrite (way_toks_eq A). unfold ntok. rewrite filter_app, length_app. lia. }
      rewrite N. exact (R pre2 E2). Qed.
  Theorem a_SGld : forall gid0 g2 lc2 v k0 tk c, gid0 <= 2 + sn -> tload g (oobj gid0, []) = (g2, lc2) -> alook (vm g) v = Some c ->
    (forall pre2, adds g g2 pre2 -> LoadRec BStat [] (k + ntok pre2) k0 tk) -> J (load_ev g2 lc2 v k0 tk) k.
  Proof. intros gid0 g2 lc2 v k0 tk c Le T Hc R. eapply a_load with (pre := []) (g1 := g) (c := c); try eassumption; try reflexivity; [constructor|].
    intros _. unfold loc_is. cbn [fst snd map nl_eqb andb]. unfold oobj. rewrite Nat.even_mul. cbn [Nat.even orb andb]. apply Nat.leb_le. lia. Qed.
End S.
End WithTable.

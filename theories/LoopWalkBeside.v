(** LoopWalkBeside.v -- the walk that stands beside the run: what [Inc] says of a sub-statement, of a block, of a callee body, of a loop. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check CallContract TokenGhost UnfoldedFacts WalkCounters Resolve Branches LoopWalk LoopRun.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition tri (f v:nat) : Prop := True.
Lemma tri_b : forall f v, 0 < f -> tri f v. Proof. intros; exact I. Qed.
(** a state of the walk: the frame names only blocks that exist; no hold is at a later position *)
Definition WG (F:frame) (w:facts) (b:nat) : Prop :=
  Below F (fnblk w) /\ b < fnblk w /\ WFb w /\ (forall h, In h (fH w) -> hpos h <= fpos w) /\ (forall f o a, In (Ends f o a) (falt w) -> a <= fpos w).
Lemma wg_good : forall F w b, WG F w b -> Good (fnblk w) tri 0 F w b.
Proof. intros F w b (B & L & Wf & _ & _). split; [exact B|]. split.
  - destruct B as (B1 & B2 & B3). split; [|split].
    + intros v b0 s H Le. specialize (B1 v b0 s H). lia.
    + intros o b0 s H Le. specialize (B2 o b0 s H). lia.
    + intros Le. lia.
  - split; [exact L|]. split; [apply le_n|]. split; [apply Nat.le_0_l|exact Wf]. Qed.
Lemma wg_quiet : forall F F1 w w1 b, WG F w b -> Quiet w w1 -> Below F1 (fnblk w) -> WG F1 w1 b.
Proof. intros F F1 w w1 b (Bl & L & Wf & Hp & He_) Qw Bl1. pose proof Qw as (A & B & C & Dd & Bk & Al).
  split; [rewrite C; exact Bl1|]. split; [lia|]. split; [exact (q_wfb Qw Wf)|]. rewrite A, B, Al. split; assumption. Qed.
(** what a walk from [w] to [w'] adds lies at positions from [lo] on *)
Definition Adds (lo:nat) (w w':facts) : Prop :=
  (forall h, In h (fH w') -> In h (fH w) \/ lo <= hpos h) /\ (forall h, In h (fH w) -> In h (fH w')) /\
  (forall f o a, In (Ends f o a) (falt w') -> In (Ends f o a) (falt w) \/ lo <= a).
Lemma res_wg : forall i0 Nm0 base0 eb F w b lo x, Res i0 Nm0 base0 eb b lo F w x -> WG F w b ->
  WG (fst x) (snd x) b /\ ffid (fst x) = ffid F /\ Adds lo w (snd x).
Proof. intros i0 Nm0 base0 eb F w b lo [F' w'] (S & G & I) (B & L & Wf & Hp & He_). cbn [fst snd] in *.
  destruct S as ((new & E & Fn) & P & Nb & _ & _ & W' & (na & Ena & Fa)). destruct G as (B' & _ & L' & _ & _ & Wf').
  split; [|split; [exact I|]].
  - split; [exact B'|]. split; [exact L'|]. split; [exact Wf'|]. split.
    + intros h Hh. rewrite E in Hh. apply in_app_or in Hh as [Hh|Hh].
      * specialize (Hp h Hh). lia.
      * rewrite Forall_forall in Fn. destruct (Fn h Hh) as (A & _). lia.
    + intros f o a Ha. rewrite Ena in Ha. apply in_app_or in Ha as [Ha|Ha].
      * rewrite Forall_forall in Fa. destruct (Fa _ Ha) as (A & _). lia.
      * specialize (He_ f o a Ha). lia.
  - split.
    + intros h Hh. rewrite E in Hh. apply in_app_or in Hh as [Hh|Hh]; [left; exact Hh|right].
      rewrite Forall_forall in Fn. destruct (Fn h Hh) as (A & _). lia.
    + split; [intros h Hh; rewrite E; apply in_or_app; left; exact Hh|].
      intros f o a Ha. rewrite Ena in Ha. apply in_app_or in Ha as [Ha|Ha]; [right|left; exact Ha].
      rewrite Forall_forall in Fa. destruct (Fa _ Ha) as (A & _). lia. Qed.

Section D.
  Variables (Q:prog) (ws:facts).
  Definition Inc (w w':facts) : Prop :=
    fnblk w' <= fnblk ws /\ (forall j, fnblk w <= j < fnblk w' -> blook ws j = blook w' j) /\
    (forall h, In h (fH ws) -> fpos w < hpos h <= fpos w' -> In h (fH w')) /\ incl (falt w') (falt ws) /\
    (forall f o a, In (Ends f o a) (falt ws) -> fpos w < a <= fpos w' -> In (Ends f o a) (falt w')) /\ (fbad w' = true -> fbad ws = true).
  Lemma inc_sub : forall w w3 w1 w2, Inc w w3 -> fnblk w <= fnblk w1 -> fpos w <= fpos w1 -> fnblk w2 <= fnblk w3 -> fpos w2 <= fpos w3 ->
    (forall j, fnblk w1 <= j < fnblk w2 -> blook w3 j = blook w2 j) -> (forall h, In h (fH w3) -> hpos h <= fpos w2 -> In h (fH w2)) ->
    incl (falt w2) (falt w3) -> (forall f o a, In (Ends f o a) (falt w3) -> a <= fpos w2 -> In (Ends f o a) (falt w2)) -> (fbad w2 = true -> fbad w3 = true) -> Inc w1 w2.
  Proof. intros w w3 w1 w2 (A & B & C & D & E & Bd) N1 P1 N2 P2 Bk Hh Al He_ Bd2. split; [lia|]. split; [|split; [|split; [exact (incl_tran Al D)|split; [|auto]]]].
    3:{ intros f o a I R. apply He_; [apply E; [exact I|lia]|lia]. }
    - intros j Hj. rewrite B by lia. apply Bk, Hj.
    - intros h I R. apply Hh; [apply C; [exact I|lia]|lia]. Qed.

  Lemma bad_ended : forall F w b st rest D, fbad (s5_ended Q F w b st rest D) = fbad w.
  Proof. intros. unfold s5_ended.  match goal with |- fbad (fold_left ?f ?l w) = _ => assert (X : forall l0 u, fbad (fold_left f l0 u) = fbad u); [|apply X] end.
    induction l0 as [|v l0 IH]; intro u; [reflexivity|]. cbn [fold_left]. rewrite IH. destruct (ends_here Q F st rest v); reflexivity. Qed.
  Definition WL (d:nat) := walk_list Q no_dtor (call_u Q no_dtor d) (walk_s Q no_dtor (call_u Q no_dtor d)).
  Definition WS (d:nat) := walk_s Q no_dtor (call_u Q no_dtor d).
  Lemma wl_alt : forall d l b D F w, incl (falt w) (falt (snd (WL d l b D F w))).
  Proof. intros. exact (alts_incl (walk_known Q no_dtor d l b D F w)). Qed.
  Lemma ws_alt : forall d s b F w, compound s = true -> incl (falt w) (falt (snd (WS d s b F w))).
  Proof. intros d s b F w C. pose proof (walk_alts Q no_dtor d s) as H. unfold alts_s in H. rewrite C in H. exact (alts_incl (H b F w)). Qed.
  Lemma lf_alt : forall d s rest b F w, compound s = false -> (forall v t, s <> SDecl v t) -> 1 <= fpos w ->
    incl (falt w) (falt (snd (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w))).
  Proof. intros d s rest b F w C N P. pose proof (walk_alts Q no_dtor d s) as H. unfold alts_s in H. rewrite C in H.
    refine (alts_incl (H rest b F w _ P)). destruct s; try exact Logic.I. exact (N _ _ eq_refl). Qed.
  Lemma callok : forall i0 Nm0 base0, (forall f v, base0 < f -> Nm0 f v) -> forall d eb F w v g args b, Good i0 Nm0 base0 F w b ->
    Res i0 Nm0 base0 eb b (fpos w) F w (call_u Q no_dtor d F w v g args b).
  Proof. intros. apply call_R; assumption. Qed.
  Lemma wl_res : forall d l b D F w, WG F w b ->
    Res (fnblk w) tri 0 b b (S (fpos w)) F w (WL d l b D F w).
  Proof. intros d l b D F w G. unfold WL.
    apply (list_R (@all_R _ (fnblk w) tri 0 Q no_dtor (call_u Q no_dtor d) (@callok (fnblk w) tri 0 tri_b d) l)); [apply wg_good, G|intros; exact I]. Qed.
  Lemma wl_walk : forall d l b D F w, WalkCounters.ext (nposl Q d l) (nframesl Q d l) w (snd (WL d l b D F w)).
  Proof. intros. apply (walk_body_ok no_dtor (call_u_ok Q no_dtor d)). Qed.
  Lemma ws_walk : forall d s b F w, compound s = true -> WalkCounters.ext (npos Q d s) (nframes Q d s) w (snd (WS d s b F w)).
  Proof. intros d s b F w C. pose proof (proj2 (walk_all no_dtor (call_u_ok Q no_dtor d) s)) as H. unfold walk_ext in H. rewrite C in H. apply H. Qed.
  Lemma lf_walk : forall d s rest b F w, compound s = false -> (forall v t, s <> SDecl v t) ->
    WalkCounters.ext (npos Q d s - 1) (nframes Q d s) w (snd (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w)).
  Proof. intros d s rest b F w C N. pose proof (proj1 (walk_all no_dtor (call_u_ok Q no_dtor d) s) C rest b F w C) as H.
    destruct s; try exact (proj2 H). exfalso. eapply N. reflexivity. Qed.
  Lemma ws_res : forall d s b F w, compound s = true -> WG F w b -> Res (fnblk w) tri 0 b b (S (fpos w)) F w (WS d s b F w).
  Proof. intros d s b F w C G.
    pose proof (@stmt_R _ (fnblk w) tri 0 Q no_dtor (call_u Q no_dtor d) (@callok (fnblk w) tri 0 tri_b d) s) as H.
    apply (proj2 H C); [apply wg_good, G|intros; exact I]. Qed.

  (** what the sub-statement [s] of a list needs of the walk *)
  Definition SubW (d:nat) (s:stmt) (b:nat) (F:frame) (w:facts) : Prop :=
    match s with
    | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => Inc w (snd (WS d s b F w))
    | SRet _ => In (Leave (S (fpos w)) (ffid F) None) (falt ws)
    | SExit l => l <> never_lab -> In (Leave (S (fpos w)) (ffid F) (Some l)) (falt ws)
    | _ => True end.
  Lemma walk_cons : forall d s r b D F w, WG F w b -> Inc w (snd (WL d (s :: r) b D F w)) ->
    SubW d s b F w /\
    (forall v g args, s = SCall v g args -> exists w0, WG F w0 b /\ fpos w0 = S (fpos w) /\ fnf w0 = fnf w /\
       Inc w0 (snd (call_u Q no_dtor d F w0 v g args b))) /\
    exists F1 w1 D1, WG F1 w1 b /\ ffid F1 = ffid F /\ fpos w1 = fpos w + npos Q d s /\ fnf w1 = fnf w + nframes Q d s /\
      Inc w1 (snd (WL d r b D1 F1 w1)).
  Proof. intros d s r b D F w G H.
    destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
    { destruct s; try discriminate Ds. split; [exact I|]. split; [intros ? ? ? E; discriminate E|].
      assert (E : WL d (SDecl v t :: r) b D F w =
                  let '(F1,w1) := s5_declare F w b (decl_seq w b r v) v (s5_early Q F r v) in WL d r b (v :: D) F1 w1) by reflexivity.
      rewrite E in H. unfold s5_declare in H.
      set (F1 := fr_var F v (b, decl_seq w b r v)) in *.
      set (w1 := if s5_early Q F r v then w else with_C (mkC (vhid F v) (bs (blook w b)) (inl b) (Some (decl_seq w b r v))) w) in *.
      assert (Qw : Quiet w w1) by (unfold w1; destruct (s5_early Q F r v); [apply qr|apply q_C]).
      pose proof Qw as (A & B & C & Dd & Bk & Af). pose proof G as (Bl & L & Wf & Hp & He_).
      assert (G1 : WG F1 w1 b).
      { apply (wg_quiet G Qw). destruct Bl as (B1 & B2 & B3). split; [|split; assumption]. cbn [F1 fr_var fvar]. intros u b0 s0. rewrite alook_cons.
        destruct (Nat.eqb v u); intro X; [injection X as <- <-; exact L|exact (B1 u b0 s0 X)]. }
      exists F1, w1, (v :: D). split; [exact G1|]. split; [reflexivity|].
      assert (Np : npos Q d (SDecl v t) = 0) by (destruct d; reflexivity).
      assert (Nf : nframes Q d (SDecl v t) = 0) by (destruct d; reflexivity).
      rewrite Np, Nf, !Nat.add_0_r. split; [exact B|]. split; [exact Dd|].
      pose proof (wl_walk d r b (v :: D) F1 w1) as Ex.
      eapply inc_sub; [exact H|lia|lia|apply le_n|apply le_n|intros; reflexivity|auto|apply incl_refl|auto|auto]. }
    assert (Nd : forall v t, s <> SDecl v t) by (intros v t ->; discriminate Ds).
    destruct (compound s) eqn:C.
    - assert (E : WL d (s :: r) b D F w = let '(F1,w1) := WS d s b F w in WL d r b D F1 (s5_ended Q F1 w1 b s r D)).
      { destruct s; try discriminate C; reflexivity. }
      rewrite E in H. pose proof (@ws_res d s b F w C G) as R. pose proof (@ws_walk d s b F w C) as Ew.
      destruct (WS d s b F w) as [F1 wb] eqn:Wq. cbn [fst snd] in *.
      destruct (res_wg R G) as (Gb & I1 & _). cbn [fst snd] in Gb, I1.
      set (wc := s5_ended Q F1 wb b s r D) in *.
      assert (Qc : Quiet wb wc) by apply q_ended. pose proof Qc as (A & B & Cc & Dd & Bk & Af).
      assert (Gc : WG F1 wc b).
      { exact (wg_quiet Gb Qc (proj1 Gb)). }
      pose proof (wl_walk d r b D F1 wc) as Er. pose proof (@wl_res d r b D F1 wc Gc) as Rr.
      destruct (res_wg Rr Gc) as (_ & _ & (Ad & _ & Ade)). set (w3 := snd (WL d r b D F1 wc)) in *.
      pose proof (ext_nb Ew) as N1. pose proof (ext_pos Ew) as P1. pose proof (ext_nb Er) as N2. pose proof (ext_pos Er) as P2.
      assert (Ib : Inc w wb).
      { eapply inc_sub; [exact H|apply le_n|apply le_n|lia|lia| | | |intros f o a Hh Le; destruct (Ade f o a Hh) as [X|X]; [rewrite Af in X; exact X|lia]|intro X; apply (ext_bad Er); unfold wc; rewrite bad_ended; exact X].
        - intros j Hj. rewrite (ext_B Er) by lia. apply q_blook, Qc.
        - intros h Hh Le. destruct (Ad h Hh) as [X|X]; [rewrite A in X; exact X|lia].
        - pose proof (wl_alt d r b D F1 wc) as I3. fold w3 in I3. replace (falt wb) with (falt wc) by exact (proj1 (sa_ended Q F1 wb b s r D)). exact I3. }
      split. { destruct s; try discriminate C; cbn [SubW]; rewrite Wq; exact Ib. }
      split. { intros v g args ->. discriminate C. }
      exists F1, wc, D. split; [exact Gc|]. split; [exact I1|]. split; [lia|]. split; [rewrite Dd; exact (ext_nf Ew)|].
      eapply inc_sub; [exact H|lia|lia|apply le_n|apply le_n|intros; reflexivity|auto|apply incl_refl|auto|auto].
    - assert (E : WL d (s :: r) b D F w =
                  let '(F1,w1) := s_leaf no_dtor (call_u Q no_dtor d) s r b F (s5_ended Q F (tickw w) b s r D) in WL d r b D F1 w1).
      { destruct s; try discriminate C; try reflexivity. discriminate Ds. }
      rewrite E in H. set (w0 := s5_ended Q F (tickw w) b s r D) in *.
      assert (Q0 : Quiet (tickw w) w0) by apply q_ended. pose proof Q0 as (A & B & Cc & Dd & Bk & Af).
      cbn [tickw fH fpos fnblk fnf fblk falt] in A, B, Cc, Dd, Bk, Af.
      assert (B0 : forall j, blook w0 j = blook w j) by (intro j; unfold blook; rewrite Bk; reflexivity).
      assert (G0 : WG F w0 b).
      { destruct G as (Bl & L & Wf & Hp & He_). split; [rewrite Cc; exact Bl|]. split; [lia|]. split; [|split].
        - intros j p Hj. rewrite B0 in Hj. exact (Wf j p Hj).
        - intros h Hh. rewrite A in Hh. rewrite B. specialize (Hp h Hh). lia.
        - intros f o a Ha. rewrite Af in Ha. rewrite B. specialize (He_ f o a Ha). lia. }
      pose proof (@leaf_R _ (fnblk w0) tri 0 no_dtor (call_u Q no_dtor d) (@callok (fnblk w0) tri 0 tri_b d) s C r b F w0 Nd (wg_good G0)
                    (fun _ _ => Logic.I)) as R.
      pose proof (@lf_walk d s r b F w0 C Nd) as Ew.
      destruct (s_leaf no_dtor (call_u Q no_dtor d) s r b F w0) as [F1 w1] eqn:Lq. cbn [fst snd] in *.
      destruct (res_wg R G0) as (G1 & I1 & _). cbn [fst snd] in G1, I1.
      pose proof (wl_walk d r b D F1 w1) as Er. pose proof (@wl_res d r b D F1 w1 G1) as Rr.
      destruct (res_wg Rr G1) as (_ & _ & (Ad & _ & Ade)). set (w3 := snd (WL d r b D F1 w1)) in *.
      assert (Np : 1 <= npos Q d s).
      { destruct s; try discriminate C; try discriminate Ds; destruct d; cbn [npos]; try lia;
          match goal with |- context [find_fn Q ?gg] => destruct (find_fn Q gg) end; lia. }
      pose proof (ext_nb Ew) as N1. pose proof (ext_pos Ew) as P1. pose proof (ext_nb Er) as N2. pose proof (ext_pos Er) as P2.
      assert (I3 : incl (falt w1) (falt ws)) by (apply (incl_tran (wl_alt d r b D F1 w1)); exact (proj1 (proj2 (proj2 (proj2 H))))).
      split. { destruct s; try discriminate C; try exact I; cbn [SubW s_leaf] in *; injection Lq as _ <-; try intros Nv; apply I3; cbn [with_alt falt]; left;
        rewrite B; [reflexivity|]. destruct (Nat.eqb_spec l never_lab); [contradiction|reflexivity]. }
      split.
      { intros v g args ->. exists w0. split; [exact G0|]. split; [exact B|]. split; [exact Dd|].
        cbn [s_leaf] in Lq. rewrite Lq. cbn [snd].
        eapply inc_sub; [exact H|lia|lia|lia|lia| | |exact (wl_alt d r b D F1 w1)|intros f o a Hh Le; destruct (Ade f o a Hh) as [X|X]; [exact X|lia]|exact (ext_bad Er)].
        - intros j Hj. apply (ext_B Er). lia.
        - intros h Hh Le. destruct (Ad h Hh) as [X|X]; [exact X|lia]. }
      exists F1, w1, D. split; [exact G1|]. split; [exact I1|]. split; [lia|]. split; [rewrite (ext_nf Ew), Dd; reflexivity|].
      eapply inc_sub; [exact H|lia|lia|apply le_n|apply le_n|intros; reflexivity|auto|apply incl_refl|auto|auto]. Qed.

  (* ---------- a block ---------- *)
  Definition SUB (d:nat) (lp:bool) (l:list stmt) (b:nat) (F:frame) (w:facts) : frame * facts :=
    subR Q no_dtor (call_u Q no_dtor d) lp l b F w.
  Lemma sub_walk : forall d lp l b F w, WalkCounters.ext (nposl Q d l + 1) (nframesl Q d l) w (snd (SUB d lp l b F w)).
  Proof. intros d lp l b F w. unfold SUB, subR. cbv zeta. pose proof (wl_walk d l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as E. unfold WL in E.
    destruct (walk_list _ _ _ _ l (fnblk w) [] F _) as [F2 w2]. exact (e_block E). Qed.
  Lemma ws_sblk : forall d l b F w, WS d (SBlk l) b F w = SUB d false l b F w. Proof. reflexivity. Qed.
  Lemma ws_sloop : forall d l b F w, WS d (SLoop l) b F w = let '(F1,w1) := SUB d true l b F w in (F1, with_alt (Also (fpos w) (fpos w1)) w1).
  Proof. reflexivity. Qed.
  Lemma ws_slab : forall d m l b F w, WS d (SLab m l) b F w =
    let '(F1,w1) := SUB d false l b F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some m) (fpos w1)) w1).
  Proof. reflexivity. Qed.
  Lemma ws_sif : forall d x y b F w, WS d (SIf x y) b F w =
    let '(F1,w1) := SUB d false x b F w in let '(F2,w2) := SUB d false y b F1 w1 in (F2, with_alt (Also (fpos w) (fpos w1)) (with_alt (Goto (pred (fpos w1)) (fpos w2)) w2)).
  Proof. reflexivity. Qed.
  Lemma open_wg : forall F w b lp, WG F w b -> WG F (open_blk (Some b) lp (S (fpos w)) w) (fnblk w).
  Proof. intros F w b lp (Bl & L & Wf & Hp & He_). split; [eapply below_le; [exact Bl|cbn; lia]|]. split; [cbn; lia|]. split; [|split; [exact Hp|exact He_]].
    intros j p H. destruct (Nat.eq_dec j (fnblk w)) as [->|N].
    - unfold blook, alook_ in H. cbn [open_blk fblk find fst snd] in H. rewrite Nat.eqb_refl in H. injection H as <-. exact L.
    - rewrite (@blook_cons w (open_blk (Some b) lp (S (fpos w)) w) j (fnblk w) _ eq_refl N) in H. exact (Wf j p H). Qed.
  (** what a block gives: the walk of its list, and its record in the final facts *)
  Lemma sub_parts : forall d lp l b F w, WG F w b -> Inc w (snd (SUB d lp l b F w)) ->
    let i := fnblk w in let wo := open_blk (Some b) lp (S (fpos w)) w in
    WG F wo i /\ Inc wo (snd (WL d l i [] F wo)) /\
    blook ws i = Rule.mkB (Some b) lp (S (fpos w)) (fpos w + nposl Q d l) /\
    fnblk (snd (WL d l i [] F wo)) <= fnblk ws.
  Proof. intros d lp l b F w G H i wo. unfold SUB, subR in H. cbv zeta in H. fold i in H. fold wo in H. fold (WL d) in H.
    pose proof (wl_walk d l i [] F wo) as E. pose proof (@open_wg F w b lp G) as Go. fold i in Go. fold wo in Go.
    pose proof (@wl_res d l i [] F wo Go) as R. destruct (res_wg R Go) as (G2 & _ & _).
    destruct (WL d l i [] F wo) as [F2 w2] eqn:Wq. cbn [fst snd] in *.
    set (w3 := w2). assert (Qd : Quiet w2 w3) by apply qr. pose proof Qd as (A & B & C & Dd & Bk & _).
    assert (B3 : forall j, blook w3 j = blook w2 j) by (apply q_blook, Qd).
    pose proof (ext_nb E) as N1. pose proof (ext_pos E) as P1.
    change (fnblk wo) with (S i) in N1. change (fpos wo) with (fpos w) in P1.
    destruct H as (H1 & H2 & H3 & H4 & H5 & H6). cbn [close_blk fnblk] in H1.
    split; [exact Go|]. split; [|split].
    - split; [lia|]. split.
      + intros j Hj. change (fnblk wo) with (S i) in Hj. rewrite H2 by (cbn [close_blk fnblk]; fold i; lia).
        rewrite (@blook_cons w2 (close_blk i w2) j i _ eq_refl) by lia. reflexivity.
      + split; [|split; [exact H4|split; [|exact H6]]].
        2:{ intros f o a Ha R2. change (fpos wo) with (fpos w) in R2. apply (H5 f o a Ha). cbn [close_blk fpos]. lia. }
        intros h Ih R2. change (fpos wo) with (fpos w) in R2.
        apply (H3 h Ih). cbn [close_blk fpos]. lia.
    - rewrite H2 by (cbn [close_blk fnblk]; fold i; lia). unfold close_blk. cbv zeta. unfold blook at 1, alook_. cbn [fblk find fst snd].
      rewrite Nat.eqb_refl. cbn [snd]. rewrite (ext_B E) by (change (fnblk wo) with (S i); lia).
      unfold blook, wo, alook_, i. cbn [open_blk fblk find fst snd]. rewrite Nat.eqb_refl. cbn [bpar bloop bs]. rewrite P1. reflexivity.
    - lia. Qed.

  (* ---------- the loop: its record and its holds ---------- *)
  Lemma desc_in : forall w2 i j, Desc w2 i j -> WFb ws -> (forall k, i <= k < fnblk w2 -> bpar (blook ws k) = bpar (blook w2 k)) -> WFb w2 ->
    i <= j /\ forall n, j < n -> In i (ancestors ws n j).
  Proof. intros w2 i j H Wf Bk Wf2. induction H as [H|j p H P D IH].
    - split; [apply le_n|]. intros n Hn. destruct n; [lia|]. left. reflexivity.
    - destruct IH as [Le IH]. pose proof (Wf2 j p P) as Lt. split; [lia|]. intros n Hn. destruct n; [lia|]. cbn [ancestors]. right.
      rewrite Bk by lia. rewrite P. apply IH. lia. Qed.
  Lemma anc_le : forall (Wf:WFb ws) n j i, In i (ancestors ws n j) -> i <= j.
  Proof. intros Wf. induction n as [|n IH]; intros j i H; [destruct H|]. cbn [ancestors] in H. destruct H as [->|H]; [apply le_n|].
    destruct (bpar (blook ws j)) as [p|] eqn:P; [|destruct H]. specialize (IH p i H). pose proof (Wf j p P). lia. Qed.
  (** the notes of a loop and of a labelled block *)
  Lemma inc_alt : forall w r w1, Inc w (with_alt r w1) -> (forall f o a, r <> Ends f o a) -> Inc w w1 /\ In r (falt ws).
  Proof. intros w r w1 (A & B & C & D & E & Bd) Nr. split; [|apply D; left; reflexivity]. split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [|split; [|exact Bd]].
    - intros x I. apply D. right. exact I.
    - intros f o a I R. destruct (E f o a I R) as [X|X]; [exfalso; exact (Nr _ _ _ X)|exact X]. Qed.
  Lemma inc_loop : forall d l b F w, Inc w (snd (WS d (SLoop l) b F w)) ->
    Inc w (snd (SUB d true l b F w)) /\ In (Also (fpos w) (fpos w + nposl Q d l + 1)) (falt ws).
  Proof. intros d l b F w H. rewrite ws_sloop in H. pose proof (@ws_walk d (SBlk l) b F w eq_refl) as E. rewrite ws_sblk in E. rewrite npos_sblk in E.
    assert (P1 : fpos (snd (SUB d true l b F w)) = fpos (snd (SUB d false l b F w))).
    { rewrite (ext_pos E). unfold SUB, subR. cbv zeta. pose proof (wl_walk d l (fnblk w) [] F (open_blk (Some b) true (S (fpos w)) w)) as X. fold (WL d).
      destruct (WL d l (fnblk w) [] F _) as [F2 w2]. cbn [snd close_blk fpos] in *. rewrite (ext_pos X). cbn [open_blk fpos]. lia. }
    rewrite (ext_pos E) in P1. destruct (SUB d true l b F w) as [F1 w1]. cbn [snd] in *. apply inc_alt in H; [|intros; discriminate]. rewrite P1, Nat.add_assoc in H. exact H. Qed.
  Lemma loop_at : forall d l b F w, WG F w b -> WFb ws -> Inc w (snd (WS d (SLoop l) b F w)) ->
    LoopAt ws (fpos w) (nposl Q d l) (ffid F) (fnf w) (dnl l).
  Proof. intros d l b F w G Wfw H0. pose proof (@inc_loop d l b F w H0) as [H _]. clear H0.
    destruct (@sub_parts d true l b F w G H) as (Go & Io & Bi & Nb). set (i := fnblk w) in *. set (wo := open_blk (Some b) true (S (fpos w)) w) in *.
    exists i, (Some b). split; [exact Bi|].
    (* the walk of the body with the names of the loop *)
    assert (Nmb : forall f v, fnf w < f -> (fun f v => fnf w < f \/ (f = ffid F /\ In v (dnl l))) f v) by (intros; left; assumption).
    assert (Gn : Good i (fun f v => fnf w < f \/ (f = ffid F /\ In v (dnl l))) (fnf w) F wo i).
    { destruct Go as (Bl & L & Wf & _ & _). split; [exact Bl|]. split.
      - destruct G as ((B1 & B2 & B3) & _). fold i in B1, B2, B3. split; [|split].
        + intros v b0 s0 X Le. specialize (B1 v b0 s0 X). lia.
        + intros o b0 s0 X Le. specialize (B2 o b0 s0 X). lia.
        + intro Le. lia.
      - split; [exact L|]. split; [cbn; fold i; lia|]. split; [apply le_n|exact Wf]. }
    pose proof (list_R (@all_R _ i _ (fnf w) Q no_dtor (call_u Q no_dtor d) (@callok i _ (fnf w) Nmb d) l) [] Gn
                  (fun v I0 => or_intror (conj eq_refl I0))) as R.
    fold (WL d) in R. pose proof (wl_walk d l i [] F wo) as E.
    destruct (WL d l i [] F wo) as [F2 w2] eqn:Wq. destruct R as (St & Gd & _). cbn [fst snd] in *.
    destruct St as ((new & En & Fn) & _ & _ & _ & _ & _ & (na & Ena & Fa)). change (falt wo) with (falt w) in Ena. change (fH wo) with (fH w) in En. change (fpos wo) with (fpos w) in Fn.
    pose proof (ext_pos E) as P1. change (fpos wo) with (fpos w) in P1. pose proof (ext_nb E) as N1. change (fnblk wo) with (S i) in N1.
    split.
    2:{ intros f o a Ha Ra. unfold SUB, subR in H. cbv zeta in H. fold i in H. fold wo in H. fold (WL d) in H. rewrite Wq in H. cbn [snd] in H.
      destruct H as (_ & _ & _ & _ & H5 & _). specialize (H5 f o a Ha). cbn [close_blk fpos falt] in H5. specialize (H5 ltac:(lia)). rewrite Ena in H5. apply in_app_or in H5 as [H5|H5].
      - rewrite Forall_forall in Fa. destruct (Fa _ H5) as [A1 A2]. split; [lia|]. exact (A2 (le_n _)).
      - destruct G as (_ & _ & _ & _ & He_). specialize (He_ f o a H5). lia. }
    intros h Ih Rh.
    assert (I2 : In h (fH w2)).
    { unfold SUB, subR in H. cbv zeta in H. fold i in H. fold wo in H. fold (WL d) in H. rewrite Wq in H. cbn [snd] in H.
      destruct H as (_ & _ & H4 & _).
      apply (H4 h Ih). cbn [close_blk fpos]. lia. }
    rewrite En in I2. apply in_app_or in I2 as [I2|I2].
    { destruct G as (_ & _ & _ & Hp & _). specialize (Hp h I2). lia. }
    rewrite Forall_forall in Fn. destruct (Fn h I2) as (A & D & Bo).
    split; [lia|].
    assert (Bk : forall k, i <= k < fnblk w2 -> bpar (blook ws k) = bpar (blook w2 k)).
    { intros k Hk. destruct (Nat.eq_dec k i) as [->|N].
      - rewrite Bi. destruct E as [_ _ _ _ _ _ _ _ EB _].
        rewrite EB by (change (fnblk wo) with (S i); lia). unfold blook, wo, alook_, i. cbn [open_blk fblk find fst snd].
        rewrite Nat.eqb_refl. reflexivity.
      - destruct Io as (_ & H2 & _). change (fnblk wo) with (S i) in H2. rewrite H2 by (cbn [snd]; lia). reflexivity. }
    assert (Wf2 : WFb w2) by apply Gd.
    destruct (@desc_in w2 i (hblk h) D Wfw Bk Wf2) as [Le In_].
    assert (Lt : hblk h < fnblk ws) by (pose proof (desc_lt D); cbn [snd] in Nb; lia).
    split; [apply In_; lia|].
    destruct (born_within ws h i) eqn:Bw; [right|left; reflexivity].
    unfold born_within in Bw. destruct (hborn h) as [[bo so]|] eqn:Hb; [|discriminate Bw].
    unfold within_, smem_ in Bw. apply existsb_exists in Bw as (x & Ix & Ex). apply Nat.eqb_eq in Ex. subst x.
    pose proof (@anc_le Wfw _ _ _ Ix) as Le2. specialize (Bo bo so eq_refl Le2).
    unfold Nm. destruct (hbase h); [destruct Bo|exact Bo|exact Bo]. Qed.
  (* ---------- where objects end ---------- *)
  (** the end of an object written in a block names an object declared in the block *)
  Definition Ins (p n fr base:nat) (N:list nat) : Prop := forall f o a, In (Ends f o a) (falt ws) -> p < a <= p + n -> Nm fr base N (BObj f o).
  Lemma ins_app : forall p n m fr base N N1 N2, Ins p n fr base N1 -> Ins (p + n) m fr base N2 -> incl N1 N -> incl N2 N -> Ins p (n + m) fr base N.
  Proof. intros p n m fr base N N1 N2 A B I1 I2 f o a Ia Ra. destruct (le_lt_dec a (p + n)) as [L|L].
    - destruct (A f o a Ia ltac:(lia)) as [X|[X Y]]; [left; exact X|right; auto].
    - destruct (B f o a Ia ltac:(lia)) as [X|[X Y]]; [left; exact X|right; auto]. Qed.
  Lemma ends_new : forall i0 Nm0 base0 eb F w b lo F1 w1, Res i0 Nm0 base0 eb b lo F w (F1,w1) -> i0 <= eb -> WG F w b -> Inc w w1 ->
    forall f o a, In (Ends f o a) (falt ws) -> fpos w < a <= fpos w1 -> Nm0 f o.
  Proof. intros i0 Nm0 base0 eb F w b lo F1 w1 (S0 & _) Le G (_ & _ & _ & _ & H5 & _) f o a Ia Ra. cbn [snd] in S0.
    destruct S0 as (_ & _ & _ & _ & _ & _ & (na & Ena & Fa)). specialize (H5 f o a Ia Ra). rewrite Ena in H5. apply in_app_or in H5 as [H5|H5].
    - rewrite Forall_forall in Fa. exact (proj2 (Fa _ H5) Le).
    - destruct G as (_ & _ & _ & _ & He_). specialize (He_ f o a H5). lia. Qed.
  Lemma good_new : forall F w b (Nm0:nat -> nat -> Prop), WG F w b -> Good (fnblk w) Nm0 (fnf w) F w b.
  Proof. intros F w b Nm0 (B & L & Wf & _). split; [exact B|]. split; [|split; [exact L|split; [apply le_n|split; [apply le_n|exact Wf]]]].
    destruct B as (B1 & B2 & B3). split; [|split].
    - intros v b0 s H Le. specialize (B1 v b0 s H). lia.
    - intros o b0 s H Le. specialize (B2 o b0 s H). lia.
    - intros Le. lia. Qed.
  Lemma sub_ins : forall d lp l b F w, WG F w b -> Inc w (snd (SUB d lp l b F w)) -> Ins (fpos w) (nposl Q d l + 1) (ffid F) (fnf w) (dnl l).
  Proof. intros d lp l b F w G H f o a Ia Ra.
    pose proof (@sub_R _ (fnblk w) (fun f v => fnf w < f \/ (f = ffid F /\ In v (dnl l))) (fnf w) Q no_dtor (call_u Q no_dtor d) l
                  (@all_R _ (fnblk w) _ (fnf w) Q no_dtor (call_u Q no_dtor d) (@callok (fnblk w) _ (fnf w) (fun f v X => or_introl X) d) l)
                  lp (fnblk w) b F w (good_new _ G) (fun v I0 => or_intror (conj eq_refl I0))) as R.
    fold (SUB d lp l b F w) in R. pose proof (@sub_walk d lp l b F w) as E. destruct (SUB d lp l b F w) as [F1 w1]. cbn [snd] in *.
    exact (ends_new R (le_n _) G H f o Ia ltac:(rewrite (ext_pos E); lia)). Qed.
  Lemma call_ins : forall d F w v g args b, WG F w b -> Inc w (snd (call_u Q no_dtor d F w v g args b)) ->
    forall f o a, In (Ends f o a) (falt ws) -> fpos w < a <= fpos (snd (call_u Q no_dtor d F w v g args b)) -> fnf w < f.
  Proof. intros d F w v g args b G H f o a Ia Ra.
    pose proof (@callok (fnblk w) (fun f _ => fnf w < f) (fnf w) (fun f v X => X) d (fnblk w) F w v g args b (good_new _ G)) as R.
    destruct (call_u Q no_dtor d F w v g args b) as [F1 w1]. cbn [snd] in *. exact (ends_new R (le_n _) G H f o Ia Ra). Qed.
  (** the end of an object that is an item of a list: nothing behind it names the object *)
  Lemma walk_kill : forall d u r b D F w, WG F w b -> Inc w (snd (WL d (SKill u :: r) b D F w)) -> fbad ws = false ->
    forall f v, In (Ends f v (S (fpos w))) (falt ws) -> f = ffid F /\ v = u /\ existsb (fun s => Rule.names s u) r = false.
  Proof. intros d u r b D F w G H Bd f v Ia.
    assert (E : WL d (SKill u :: r) b D F w =
                let '(F1,w1) := s_leaf no_dtor (call_u Q no_dtor d) (SKill u) r b F (s5_ended Q F (tickw w) b (SKill u) r D) in WL d r b D F1 w1) by reflexivity.
    rewrite E in H. cbn [s_leaf] in H. set (w0 := s5_ended Q F (tickw w) b (SKill u) r D) in *.
    assert (Q0 : Quiet (tickw w) w0) by apply q_ended.
    assert (G0 : WG F w0 b).
    { destruct G as (Bl & L & Wf & Hp & He_). refine (@wg_quiet F F (tickw w) w0 b _ Q0 Bl). split; [exact Bl|]. split; [exact L|]. split; [exact Wf|]. split.
      - intros h I0. specialize (Hp h I0). cbn. lia.
      - intros f0 o0 a0 I0. specialize (He_ f0 o0 a0 I0). cbn. lia. }
    pose proof (@leaf_R _ (fnblk w0) tri 0 no_dtor (call_u Q no_dtor d) (@callok (fnblk w0) tri 0 tri_b d) (SKill u) eq_refl r b F w0
                  ltac:(intros; discriminate) (wg_good G0) (fun _ _ => Logic.I)) as R.
    cbn [s_leaf] in R. set (w1 := end_obj F w0 u b r) in *. destruct (res_wg R G0) as (G1 & _ & _). cbn [fst snd] in G1.
    assert (P0 : fpos w0 = S (fpos w)) by (destruct Q0 as (_ & X & _); exact X).
    assert (P1 : fpos w1 = fpos w0). { unfold w1. apply (end_obj_inv (fun x => fpos x = fpos w0)); auto. }
    pose proof (@wl_res d r b D F w1 G1) as Rr. destruct (res_wg Rr G1) as (_ & _ & (_ & _ & Ade)). pose proof (wl_walk d r b D F w1) as Er.
    destruct H as (_ & _ & _ & _ & H5 & H6). specialize (H5 f v _ Ia ltac:(rewrite (ext_pos Er); lia)).
    destruct (Ade f v _ H5) as [X|X]; [|lia].
    assert (Old : ~ In (Ends f v (S (fpos w))) (falt w0)).
    { destruct Q0 as (_ & _ & _ & _ & _ & Al). rewrite Al. cbn [tickw falt]. intro Y. destruct G as (_ & _ & _ & _ & He_). specialize (He_ _ _ _ Y). lia. }
    assert (Nb : fbad w1 = false).
    { destruct (fbad w1) eqn:B1; [|reflexivity]. pose proof (H6 (ext_bad Er B1)). congruence. }
    unfold w1, end_obj in X, Nb. destruct (alook_ (fobj F) u) as [[bo so]|]; [|contradiction]. destruct (Nat.eqb bo b); [|contradiction]. cbv zeta in X, Nb.
    destruct (existsb (fun s => Rule.names s u) r); [discriminate Nb|]. destruct X as [X|X]; [injection X as <- <- _; auto|contradiction]. Qed.
  (* ---------- the body of a callee ---------- *)
  Definition WPl (d:nat) (l:list stmt) (fr p base:nat) : Prop :=
    exists F b D w, ffid F = fr /\ WG F w b /\ fpos w = p /\ fnf w = base /\ Inc w (snd (WL d l b D F w)).
  (** what leaves for the label [l] of the frame [fr] at a point behind [p], up to [e], goes on behind [e] *)
  Definition Caught (p e fr:nat) (l:option nat) : Prop :=
    exists i, In (Catch i fr l (S e)) (falt ws) /\ forall z, p < z <= e -> within_b ws i z.
  Definition args_ (F:frame) (w:facts) (b:nat) (l:list (nat*ty*nat)) (u:facts) : facts :=
    fold_left (fun w0 pa0 => let '((p,pt),a) := pa0 in
                 let ha := HArg (ffid F) (fcall F) p in
                 let w0 := s9_moveread F w0 a (Some pt) in
                 let w0 := with_C (mkC ha (fpos w) (inr (Some (fpos w))) None) w0 in
                 s3_put F w0 a (Some pt) (Rule.V ha 0) b) l u.
  Definition Argy (w u:facts) : Prop :=
    fpos u = fpos w /\ fnblk u = fnblk w /\ fnf u = fnf w /\ fblk u = fblk w /\ falt u = falt w /\ (forall h, In h (fH u) -> In h (fH w) \/ hpos h = fpos w).
  Lemma args_argy : forall F w b l u, Argy w u -> Argy w (args_ F w b l u).
  Proof. intros F w b. induction l as [|[[p pt] a] r IH]; intros u A; [exact A|]. unfold args_. cbn [fold_left]. fold (args_ F w b). apply IH.
    set (u2 := with_C _ (s9_moveread F u a (Some pt))). assert (A2 : Argy w u2) by exact A.
    destruct A2 as (B & C & D & E & Ef & H). unfold s3_put, s1_decay.
    destruct (vtype F a) as [[| |k s]|]; try (repeat split; assumption). destruct k; try (repeat split; assumption);
    (destruct pt as [| |k' s']; try (repeat split; assumption)); destruct k'; try (repeat split; assumption); cbv zeta;
      (split; [exact B|]; split; [exact C|]; split; [exact D|]; split; [exact E|]; split; [exact Ef|]; intros h Hh;
       cbn [s4_hold with_H fH with_E acc with_A] in Hh; apply in_app_or in Hh as [Hh|[<-|[]]]; [exact (H h Hh)|right; exact B]). Qed.

  Lemma walk_call : forall d F w v g args b h, WG F w b -> find_fn Q g = Some h ->
    Inc w (snd (call_u Q no_dtor (S d) F w v g args b)) -> WPl d (body h) (S (fnf w)) (fpos w) (S (fnf w)) /\
      Caught (fpos w) (fpos w + nposl Q d (body h)) (S (fnf w)) None.
  Proof. intros d F w v g args b h G Eh H. cbn [call_s] in H. rewrite Eh in H. cbv zeta in H.
    change (st_never g (fstack F)) with false in H. cbv iota in H.
    match type of H with context [new_frame (fold_left _ (combine (params h) args) ?X)] => set (w1 := X) in H end.
    assert (Q1 : Quiet w w1) by (unfold w1; match goal with |- Quiet _ (if ?c then _ else _) => destruct c end; [apply qr|apply q_bad]).
    change (fold_left _ (combine (params h) args) w1) with (args_ F w b (combine (params h) args) w1) in H.
    set (w2 := args_ F w b (combine (params h) args) w1) in *.
    assert (A2 : Argy w w2).
    { apply args_argy. destruct Q1 as (A & B & C & D & E & Ef). split; [exact B|]. split; [exact C|]. split; [exact D|]. split; [exact E|]. split; [exact Ef|].
      intros x Hx. rewrite A in Hx. left. exact Hx. }
    destruct A2 as (P2 & N2 & F2 & K2 & L2 & H2).
    set (w3 := new_frame w2) in *. set (i := fnblk w3) in *. set (w4 := open_blk (Some b) false (fpos w3) w3) in *.
    match type of H with context [declare_params Q h ?a ?G0' ?c] => set (G0 := G0') in H;
      change (declare_params Q h a G0 c) with (declare_params Q h i G0 w4) in H end.
    destruct G as (Bl & L & Wf & Hp & He_).
    assert (Ei : i = fnblk w) by (unfold i, w3; cbn; exact N2).
    assert (Id : ffid G0 = S (fnf w)) by (unfold G0, new_fr; cbn [ffid fnf open_blk new_frame w4 w3]; rewrite F2; reflexivity).
    assert (B0 : Below G0 (fnblk w4)).
    { split; [intros ? ? ? X; discriminate X|]. split; [intros ? ? ? X; discriminate X|]. cbn. unfold i. cbn. lia. }
    assert (J0 : FI (fnblk w4) tri G0).
    { split; [intros ? ? ? X; discriminate X|]. split; [intros ? ? ? X; discriminate X|]. intros; exact I. }
    assert (Li4 : i < fnblk w4) by (cbn; unfold i; cbn; lia).
    destruct (@params_R _ (fnblk w4) tri 0 tri_b Q h i G0 w4 Li4 B0 J0 ltac:(lia)) as (Q45 & B5 & _ & Id5).
    destruct (declare_params Q h i G0 w4) as [G5 w5]. cbn [fst snd] in *.
    match type of H with context [fold_left ?fc (params h) w5] => set (w6 := fold_left fc (params h) w5) in H end.
    assert (Q56 : Quiet w5 w6).
    { apply q_fold. intros u p. match goal with |- context [alook_ ?A0 (fst p)] => destruct (alook_ A0 (fst p)) end; [apply q_E|apply qr]. }
    assert (Q46 : Quiet w4 w6) by exact (qtr Q45 Q56). pose proof Q46 as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6).
    assert (G6 : WG G5 w6 i).
    { split; [rewrite Z3; exact B5|]. split; [lia|]. split; [|split].
      - apply (@q_wfb w4 w6 Q46). intros j p Hj. destruct (Nat.eq_dec j i) as [->|Nj].
        + unfold blook, w4, alook_, i in Hj. cbn [open_blk fblk find fst snd] in Hj. rewrite Nat.eqb_refl in Hj. injection Hj as <-.
          fold i. rewrite Ei. exact L.
        + rewrite (@blook_cons w3 w4 j i _ eq_refl Nj) in Hj. unfold blook, w3 in Hj. cbn [new_frame fblk] in Hj. rewrite K2 in Hj. exact (Wf j p Hj).
      - intros x Hx. rewrite Z1 in Hx. rewrite Z2. change (fH w4) with (fH w2) in Hx. change (fpos w4) with (fpos w2).
        rewrite P2. destruct (H2 x Hx) as [X|X]; [exact (Hp x X)|lia].
      - intros f o a Ha. rewrite Z6 in Ha. rewrite Z2. change (falt w4) with (falt w2) in Ha. change (fpos w4) with (fpos w2). rewrite L2 in Ha. specialize (He_ f o a Ha). lia. }
    match type of H with context [walk_body ?a ?b0 ?c ?d0 ?e ?f ?g0 ?k] =>
      change (walk_body a b0 c d0 e f g0 k) with (WL d (body h) i (map fst (params h)) G5 w6) in H end.
    assert (P6 : fpos w6 = fpos w) by (rewrite Z2; exact P2).
    assert (F6 : fnf w6 = S (fnf w)) by (rewrite Z4; cbn; rewrite F2; reflexivity).
    pose proof (wl_walk d (body h) i (map fst (params h)) G5 w6) as E.
    destruct (res_wg (@wl_res d (body h) i (map fst (params h)) G5 w6 G6) G6) as (_ & Id7 & _).
    destruct (WL d (body h) i (map fst (params h)) G5 w6) as [G7 w7] eqn:Wq. cbn [fst snd] in *.
    set (wc := with_alt _ (close_blk i w7)) in *.
    match type of H with Inc _ (snd ?X) => assert (Fin : fnblk (snd X) = fnblk w7 /\ fH (snd X) = fH w7 /\ fpos (snd X) = S (S (fpos w7)) /\ fblk (snd X) = fblk wc /\ falt (snd X) = falt wc /\ fbad (snd X) = fbad w7) end.
    { assert (Fc : fnblk wc = fnblk w7 /\ fH wc = fH w7 /\ fpos wc = S (fpos w7)).
      { unfold wc. cbn [with_alt close_blk fnblk fH fpos]. auto. }
      destruct Fc as (C1 & C2 & C3).
      match goal with |- context [fold_left (recv_one ?R0) ?l0 (?Fa, ?wa)] =>
        apply (recvs_inv (fun Y => fnblk (snd Y) = fnblk w7 /\ fH (snd Y) = fH w7 /\ fpos (snd Y) = S (S (fpos w7)) /\ fblk (snd Y) = fblk wc /\ falt (snd Y) = falt wc /\ fbad (snd Y) = fbad w7) R0) end.
      - intros [F0 u0] x (K1 & K2_ & K3 & K4 & K5 & K6). unfold recv_one. assert (Bdf : fbad (snd (s1_define F0 u0 x)) = fbad u0) by (unfold s1_define; destruct (smem_ x (fdefd F0)); reflexivity). destruct (freq_define F0 u0 x) as [_ Qd]. destruct (sa_define F0 u0 x) as (Al & _).
        destruct (s1_define F0 u0 x) as [F9 w9].
        cbn [fst snd] in *. destruct Qd as (A & B & C & _ & Ek & _). cbn [with_E fnblk fH fpos fblk falt fbad]. rewrite A, B, C, Ek, Al, Bdf. auto 8.
      - cbn [snd with_C tickw fnblk fH fpos fblk falt fbad]. rewrite C1, C2, C3. auto 8. }
    destruct Fin as (Fn & Fh & Fp & Fk & Fa & Fb).
    split.
    - exists G5, i, (map fst (params h)), w6. split; [rewrite Id5; exact Id|]. split; [exact G6|]. split; [exact P6|]. split; [exact F6|]. rewrite Wq. cbn [snd].
      eapply inc_sub; [exact H| | | | | | | | |].
      + rewrite Z3. cbn. lia.
      + lia.
      + lia.
      + rewrite Fp. lia.
      + intros j Hj. assert (Nj : j <> i) by (rewrite Z3 in Hj; cbn in Hj; unfold i; cbn; lia).
        match goal with |- blook ?W _ = _ => assert (Bk : blook W j = blook wc j) by (unfold blook; rewrite Fk; reflexivity) end.
        rewrite Bk. unfold wc. change (blook (with_alt ?r ?x) j) with (blook x j). exact (@blook_cons w7 (close_blk i w7) j i _ eq_refl Nj).
      + intros x Hx _. rewrite Fh in Hx. exact Hx.
      + rewrite Fa. intros x Hx. right. exact Hx.
      + intros f o a Ha _. rewrite Fa in Ha. destruct Ha as [Ha|Ha]; [discriminate Ha|exact Ha].
      + rewrite Fb. intro X. exact X.
    - exists i. destruct H as (_ & H2' & _ & H4' & _). pose proof (ext_pos E) as P7. split.
      + apply H4'. rewrite Fa. left. rewrite Id7, Id5, Id. cbn [close_blk fpos]. rewrite P7, P6. reflexivity.
      + intros z Rz. pose proof (ext_nb E) as N7. rewrite Z3 in N7. unfold within_b.
        rewrite (H2' i) by (rewrite Fn; lia).
        match goal with |- context [blook ?W i] => assert (Bk : blook W i = blook (close_blk i w7) i) by (unfold blook; rewrite Fk; reflexivity) end.
        rewrite Bk. unfold close_blk. cbv zeta. unfold blook at 1 3, alook_. cbn [fblk find fst snd]. rewrite Nat.eqb_refl. cbn [bs be].
        rewrite (ext_B E) by lia. rewrite (q_blook Q46). unfold blook, w4, alook_, i. cbn [open_blk fblk find fst snd]. rewrite Nat.eqb_refl. cbn [bs].
        change (fpos w3) with (fpos w2). cbn [snd bs be]. lia. Qed.
  Lemma walk_blk : forall d lp l b F w, WG F w b -> Inc w (snd (SUB d lp l b F w)) -> WPl d l (ffid F) (fpos w) (fnf w).
  Proof. intros d lp l b F w G H. destruct (@sub_parts d lp l b F w G H) as (Go & Io & _ & _).
    exists F, (fnblk w), [], (open_blk (Some b) lp (S (fpos w)) w). exact (conj eq_refl (conj Go (conj eq_refl (conj eq_refl Io)))). Qed.

  Lemma walk_lab : forall d m l b F w, WG F w b -> Inc w (snd (WS d (SLab m l) b F w)) ->
    Inc w (snd (SUB d false l b F w)) /\ Caught (fpos w) (fpos w + nposl Q d l) (ffid F) (Some m).
  Proof. intros d m l b F w G H. rewrite ws_slab in H.
    pose proof (@ws_res d (SBlk l) b F w eq_refl G) as R. pose proof (@ws_walk d (SBlk l) b F w eq_refl) as E. rewrite ws_sblk in R, E. rewrite npos_sblk in E.
    destruct (res_wg R G) as (_ & Id & _).
    assert (X : Inc w (snd (SUB d false l b F w)) /\ In (Catch (fnblk w) (ffid (fst (SUB d false l b F w))) (Some m) (fpos (snd (SUB d false l b F w)))) (falt ws)).
    { destruct (SUB d false l b F w) as [F1 w1]. cbn [fst snd] in *. apply (inc_alt H). intros; discriminate. }
    destruct X as [X Y]. split; [exact X|]. destruct (@sub_parts d false l b F w G X) as (_ & _ & Bi & _). exists (fnblk w). split.
    - rewrite Id in Y. replace (S (fpos w + nposl Q d l)) with (fpos (snd (SUB d false l b F w))) by (rewrite (ext_pos E); lia). exact Y.
    - intros z Rz. unfold within_b. rewrite Bi. cbn [bs be]. lia. Qed.

  Lemma walk_if : forall d x y b F w, WG F w b -> Inc w (snd (WS d (SIf x y) b F w)) ->
    WPl d x (ffid F) (fpos w) (fnf w) /\ WPl d y (ffid F) (fpos w + nposl Q d x + 1) (fnf w + nframesl Q d x) /\
    In (Also (fpos w) (fpos w + nposl Q d x + 1)) (falt ws) /\ In (Goto (fpos w + nposl Q d x) (fpos w + nposl Q d x + 1 + nposl Q d y + 1)) (falt ws) /\
    Ins (fpos w) (npos Q d (SIf x y)) (ffid F) (fnf w) (dnums (SIf x y)).
  Proof. intros d x y b F w G H. rewrite ws_sif in H.
    pose proof (@ws_res d (SBlk x) b F w eq_refl G) as R1. pose proof (@ws_walk d (SBlk x) b F w eq_refl) as E1.
    rewrite ws_sblk in R1, E1. rewrite npos_sblk, nframes_sblk in E1.
    destruct (SUB d false x b F w) as [F1 w1] eqn:S1. cbn [snd] in E1.
    destruct (res_wg R1 G) as (G1 & I1 & _). cbn [fst snd] in G1, I1.
    pose proof (@ws_res d (SBlk y) b F1 w1 eq_refl G1) as R2. pose proof (@ws_walk d (SBlk y) b F1 w1 eq_refl) as E2.
    rewrite ws_sblk in R2, E2. rewrite npos_sblk, nframes_sblk in E2.
    assert (H0 : Inc w (snd (SUB d false y b F1 w1)) /\ In (Also (fpos w) (fpos w1)) (falt ws) /\ In (Goto (pred (fpos w1)) (fpos (snd (SUB d false y b F1 w1)))) (falt ws)).
    { destruct (SUB d false y b F1 w1) as [F2 w2]. cbn [snd] in *. apply inc_alt in H as [H I1']; [|intros; discriminate]. apply inc_alt in H as [H I2']; [|intros; discriminate]. auto. }
    clear H. destruct H0 as (H & Ga & Gg).
    destruct (res_wg R2 G1) as (_ & _ & (Ad & _ & Ade)).
    pose proof (ext_nb E1) as N1. pose proof (ext_pos E1) as P1. pose proof (ext_nb E2) as N2. pose proof (ext_pos E2) as P2.
    assert (Ia : Inc w w1).
    { eapply inc_sub; [exact H|apply le_n|apply le_n|lia|lia| | | |intros f o a Hh Le; destruct (Ade f o a Hh) as [X|X]; [exact X|lia]|exact (ext_bad E2)].
      - intros j Hj. apply (ext_B E2). lia.
      - intros h Hh Le. destruct (Ad h Hh) as [X|X]; [exact X|lia].
      - pose proof (@ws_alt d (SBlk y) b F1 w1 eq_refl) as X. rewrite ws_sblk in X. exact X. }
    assert (Ib : Inc w1 (snd (SUB d false y b F1 w1))).
    { eapply inc_sub; [exact H|lia|lia|apply le_n|apply le_n|intros; reflexivity|auto|apply incl_refl|auto|auto]. }
    split; [|split; [|split; [|split]]].
    3:{ replace (fpos w + nposl Q d x + 1) with (fpos w1) by lia. exact Ga. }
    4:{ rewrite npos_sif, dnums_if.
        apply (@ins_app (fpos w) (nposl Q d x + 1) (nposl Q d y + 1) _ _ _ (dnl x) (dnl y)); [| |apply incl_appl, incl_refl|apply incl_appr, incl_refl].
        - apply (@sub_ins d false x b F w G). rewrite S1. exact Ia.
        - pose proof (@sub_ins d false y b F1 w1 G1 Ib) as Z. rewrite P1 in Z. intros f o a X Y. destruct (Z f o a X Y) as [K|[K1 K2]]; [left; rewrite (ext_nf E1) in K; lia|right; split; [congruence|exact K2]]. }
    3:{ replace (fpos w + nposl Q d x) with (pred (fpos w1)) by lia.
        replace (pred (fpos w1) + 1 + nposl Q d y + 1) with (fpos (snd (SUB d false y b F1 w1))) by lia. exact Gg. }
    - apply (@walk_blk d false x b F w G). rewrite S1. exact Ia.
    - pose proof (@walk_blk d false y b F1 w1 G1 Ib) as W2.
      replace (ffid F) with (ffid F1) by exact I1.
      replace (fpos w + nposl Q d x + 1) with (fpos w1) by lia.
      replace (fnf w + nframesl Q d x) with (fnf w1) by (rewrite (ext_nf E1); reflexivity). exact W2. Qed.
End D.
End WithTable.

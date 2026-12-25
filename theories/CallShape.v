(** CallShape.v -- the call keeps the shape of the walk state; the shape of K and of the placed callees. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline DepthClosure PathLemma WalkShape WalkKeepsShape AuxNodes.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Section Calls.
  Variable en : env.
  Variable w0 : facts.
  Notation SG := (Sg en w0).

  (** same counters but for the accesses *)
  Definition same3 (w w':facts) : Prop := fpos w' = fpos w /\ fnf w' = fnf w /\ fnblk w' = fnblk w.
  Lemma same3_refl : forall w, same3 w w. Proof. intro w. repeat split. Qed.
  Lemma same3_trans : forall a b c, same3 a b -> same3 b c -> same3 a c.
  Proof. unfold same3. intros a b c (A & B & C) (D & E & F). repeat split; congruence. Qed.
  Lemma s1_decay_same : forall F w u d n b, same3 w (s1_decay F w u d n b).
  Proof. intros. unfold s1_decay. destruct (vtype F u) as [[| |k s]|]; try apply same3_refl. destruct k; try apply same3_refl;
    (destruct d as [[| |k2 s2]|]; try apply same3_refl); destruct k2; try apply same3_refl; repeat split. Qed.
  Lemma s3_put_same : forall F w u d c b, same3 w (s3_put F w u d c b).
  Proof. intros. unfold s3_put. eapply same3_trans; [|apply s1_decay_same]. repeat split. Qed.

  Definition argc (F:frame) (t:nat) (p:nat) : cover := mkC (HArg (ffid F) (fcall F) p) t (inr (Some t)) None.

  Lemma pre_keeps : forall F w h args b, fblk (call_pre F w h args b) = fblk w /\ falt (call_pre F w h args b) = falt w.
  Proof. intros F w h args b. unfold call_pre. match goal with |- context [fold_left ?f _ ?u] => set (step := f); set (w' := u) end.
    assert (H : fblk w' = fblk w /\ falt w' = falt w) by (unfold w'; match goal with |- context [if ?t then _ else _] => destruct t end; split; reflexivity).
    destruct H as [H1 H2]. rewrite <- H1, <- H2. clear H1 H2. clearbody w'. revert w'. induction (combine (params h) args) as [|[[p pt] a] l IH]; intro u; [split; reflexivity|].
    cbn [fold_left]. destruct (IH (step u (p, pt, a))) as [A B]. rewrite A, B. unfold step.
    split; [rewrite put_blk; reflexivity|]. unfold s3_put, s1_decay. destruct (vtype F a) as [[| |[] ?]|]; try reflexivity; destruct pt as [| |[] ?]; reflexivity. Qed.
  Lemma post_keeps : forall F w t R h v, fblk (snd (call_post F w t R h v)) = fblk w.
  Proof. intros F w t R h v. unfold call_post. cbv zeta. change (fblk w) with (fblk (with_C (mkC R t (inr (Some (fpos (tickw w)))) None) (tickw w))).
    generalize (with_C (mkC R t (inr (Some (fpos (tickw w)))) None) (tickw w)) (fr_call F). induction v as [|x l IH]; intros u G; [reflexivity|]. cbn [fold_left]. unfold recv_one at 2.
    pose proof (define_blk G u x) as D. destruct (s1_define G u x) as [G1 u1]. rewrite IH. exact D. Qed.
  Lemma pre_ok : forall rs O F w h args b, SG rs O w -> Fok en w0 rs w F -> pb en w0 rs w b ->
    let w1 := call_pre F w h args b in
    St en w0 rs O w w1 /\ same3 w w1 /\ (forall pa, In pa (combine (params h) args) -> In (argc F (fpos w) (fst (fst pa))) (fC w1)).
  Proof. intros rs O F w h args b S K B. cbv zeta. unfold call_pre.
    match goal with |- context [fold_left ?f _ ?u] => set (step := f); set (w' := u) end.
    assert (H : St en w0 rs O w w' /\ same3 w w').
    { unfold w'. match goal with |- context [if ?t then _ else _] => destruct t end; (split; [|repeat split]).
      - apply St0. exact S.
      - apply Sm_bad, St0. exact S. }
    destruct H as [H T]. clearbody w'.
    assert (Fold : forall l u, St en w0 rs O w u -> same3 w u ->
              St en w0 rs O w (fold_left step l u) /\ same3 w (fold_left step l u) /\
              incl (fC u) (fC (fold_left step l u)) /\ (forall pa, In pa l -> In (argc F (fpos w) (fst (fst pa))) (fC (fold_left step l u)))).
    { induction l as [|[[p pt] a] r IH]; intros u Hu Tu; [split; [exact Hu|split; [exact Tu|split; [apply incl_refl|intros pa []]]]|].
      cbn [fold_left]. set (u' := step u (p, pt, a)).
      assert (Hu' : St en w0 rs O w u' /\ same3 w u' /\ incl (fC u) (fC u') /\ In (argc F (fpos w) p) (fC u')).
      { unfold u', step. set (u1 := s9_moveread F u a (Some pt)). set (u2 := with_C _ u1).
        assert (H1 : St en w0 rs O w u1) by (apply moveread_ok; assumption).
        assert (T1 : same3 w u1) by (eapply same3_trans; [exact Tu|repeat split]).
        pose proof (Sm_le _ _ _ _ _ _ _ H1 K) as K1.
        assert (H2 : St en w0 rs O w u2).
        { apply Sm_C; [exact H1|]. destruct H1 as (L1 & _ & S1). split.
          - cbn [clo]. pose proof (g_fl _ _ _ _ _ S). pose proof (g_cnt _ _ _ _ _ S). lia.
          - split; [exists (ffid F); split; [reflexivity|exact (fk_id _ _ _ _ _ K1)]|]. cbn [chi_blk]. destruct T1 as [Tf _]. unfold u1 in *. lia. }
        assert (T2 : same3 w u2) by (eapply same3_trans; [exact T1|repeat split]).
        pose proof (Sm_le _ _ _ _ _ _ _ H2 K) as K2.
        assert (H3 : St en w0 rs O w (s3_put F u2 a (Some pt) (V (HArg (ffid F) (fcall F) p) 0) b)).
        { apply put_ok; [exact H2|exact K| |exact B]. apply fn_slot, fn_V; [lia|]. apply (own_free _ _ _ _ _ K). reflexivity. }
        assert (IC : incl (fC u2) (fC (s3_put F u2 a (Some pt) (V (HArg (ffid F) (fcall F) p) 0) b))).
        { destruct (put_ok en w0 rs O u2 u2 F a (Some pt) (V (HArg (ffid F) (fcall F) p) 0) b (St0 _ _ _ _ _ (proj2 (proj2 H2))) K2) as (_ & I & _);
            [apply fn_slot, fn_V; [lia|apply (own_free _ _ _ _ _ K2); reflexivity]|exact (pb_le _ _ _ _ _ _ (proj1 H2) B)|exact I]. }
        split; [exact H3|]. split; [eapply same3_trans; [exact T2|apply s3_put_same]|]. split.
        - intros c I. apply IC. unfold u2. cbn [fC with_C]. apply in_app_iff. left. exact I.
        - apply IC. unfold u2. cbn [fC with_C]. apply in_app_iff. right. left. unfold argc. reflexivity. }
      destruct Hu' as (A1 & A2 & A3 & A4). destruct (IH u' A1 A2) as (C1 & C2 & C3 & C4). split; [exact C1|]. split; [exact C2|].
      split; [eapply incl_tran; eauto|]. intros pa [<-|I]; [apply C3; exact A4|apply C4; exact I]. }
    destruct (Fold (combine (params h) args) w' H T) as (C1 & C2 & _ & C4). auto. Qed.

  Lemma call_A_free : forall rs w F h args, Fok en w0 rs w F -> forall x, In x (call_A F w h args) -> free en w0 rs w (snd x).
  Proof. intros rs w F h args K x I. unfold call_A in I. apply in_map_iff in I as (pa & <- & _). cbn [snd].
    apply (own_free _ _ _ _ _ K). reflexivity. Qed.
  Lemma routes_ok : forall rs O w w' h A R, St en w0 rs O w w' -> (forall x, In x A -> free en w0 rs w' (snd x)) -> free en w0 rs w' R ->
    St en w0 rs O w (with_E (call_routes h A R) w').
  Proof. intros rs O w w' h A R H FA FR. apply Sm_E; [exact H|]. unfold call_routes. split; [apply s10_closed|split; [apply ED_s10; assumption|apply ld_s10]]. Qed.

  Definition post_R (R:hid) (t:nat) (w:facts) : cover := mkC R t (inr (Some (S (fpos w)))) None.
  Lemma post_ok : forall rs O F w t R h v, SG rs O w -> Fok en w0 rs w F -> e_fl en <= t -> t <= fpos w -> fr R = Some (ffid F) ->
    let x := call_post F w t R h v in
    Post en w0 rs O w x /\ In (post_R R t w) (fC (snd x)).
  Proof. intros rs O F w t R h v S K Lt Le ER. cbv zeta. unfold call_post.
    set (w2 := with_C (mkC R t (inr (Some (fpos (tickw w)))) None) (tickw w)).
    assert (H : St en w0 rs O w w2).
    { apply Sm_C; [apply Sm_tick, St0; exact S|]. split; [exact Lt|]. split; [exists (ffid F); split; [exact ER|]|cbn [chi_blk tickw fpos]; lia].
      apply (pf_le _ _ _ w); [unfold le; cbn; lia|exact (fk_id _ _ _ _ _ K)]. }
    assert (Ic : In (post_R R t w) (fC w2)) by (unfold w2, post_R; cbn [fC with_C tickw fpos]; apply in_app_iff; right; left; reflexivity).
    assert (Kc : Fok en w0 rs w (fr_call F)) by (destruct K; constructor; assumption).
    assert (Go : forall l F0 w3, St en w0 rs O w w3 -> Fok en w0 rs w F0 -> In (post_R R t w) (fC w3) ->
      let y := fold_left (recv_one R) l (F0, w3) in Post en w0 rs O w y /\ In (post_R R t w) (fC (snd y))).
    { induction l as [|x r IH]; intros F0 w3 H0 K0 I0.
      - cbn [fold_left]. split; [|exact I0]. pose proof (Sm_le _ _ _ _ _ _ _ H0 K0) as K2. destruct H0 as (L & I & S2). split; [exact L|]. split; [exact I|]. split; [exact S2|exact K2].
      - cbn [fold_left]. unfold recv_one at 2 4. destruct (define_then en w0 rs O w w3 F0 x H0 K0) as (L & I & S3 & K3).
        pose proof (define_ok en w0 rs O w3 F0 x (proj2 (proj2 H0)) (Sm_le _ _ _ _ _ _ _ H0 K0)) as (L' & I' & _ & _).
        assert (K4 : Fok en w0 rs w (fst (s1_define F0 w3 x))).
        { unfold s1_define. destruct (smem_ x (fdefd F0)); cbn [fst]; destruct K0; constructor; assumption. }
        destruct (s1_define F0 w3 x) as [F3 w4]; cbn [fst snd] in *.
        assert (H3 : St en w0 rs O w w4) by (split; [exact L|split; assumption]).
        apply IH; [|exact K4|cbn [with_E fC]; apply I'; exact I0].
        apply Sm_E; [exact H3|]. apply eg_of. apply eg_copy; [apply shifted_nodes|apply shifted_nodes| |apply var_fn; exact K3].
        apply nodes_fn. right. exists (ffid F). split; [exact ER|]. eapply pf_le; [exact L|exact (fk_id _ _ _ _ _ K)]. }
    apply Go; [exact H|exact Kc|exact Ic]. Qed.

  (* ---------- the pasted callee ---------- *)
  Definition slots (rs:list reg) (w:facts) (h:hid) : Prop := free en w0 rs w h \/ In h (e_ifc en).
  Definition plain_ok (c:caller) : Prop := call_ok en w0 (plain c).
  Lemma bind_keeps : forall (A:list (nat*hid)) G (l:list (nat*ty)) u,
    fblk (fold_left (fun w p => match alook_ A (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end) l u) = fblk u.
  Proof. intros A G. induction l as [|p l IH]; intro u; [reflexivity|]. cbn [fold_left]. rewrite IH. destruct (alook_ A (fst p)); reflexivity. Qed.

  Lemma eg_bind : forall rs w ha G p, slots rs w ha -> Fok en w0 rs w G -> eg en w0 rs w (s3_copy (nodes ha) (vnodes G p)).
  Proof. intros rs w ha G p A K. split; [apply copy_closed; apply shifted_nodes|]. split; [|apply ld_copy; apply shifted_content, shifted_nodes]. apply ED_copy. intros x y I.
    assert (Ox : forall d, d <= 2 -> okn en w0 rs w (V ha d)).
    { intros d Ld. split; [reflexivity|]. split; [exact Ld|]. destruct A as [A|A]; [left; exact A|right; split; [exact A|left; reflexivity]]. }
    assert (Oy : forall d, d <= 2 -> okn en w0 rs w (V (vhid G p) d)).
    { intros d Ld. apply fn_okn. apply fn_V; [exact Ld|apply (own_free _ _ _ _ _ K); reflexivity]. }
    cbn in I. destruct I as [I|[I|[I|[]]]]; injection I as <- <-; (split; [apply Ox; lia|split; [apply Oy; lia|]]); intro N;
      unfold aux_ok, V; cbn [nd nh]; try (right; lia). cbn in N. congruence. Qed.

  Lemma paste_ok : forall P dt stop d, plain_ok (call_s P dt stop d) ->
    forall rs O F w A R h g b L, J en w0 rs O w L -> (pb en w0 rs w b \/ (fnblk w = fnblk w0 /\ b = e_par en)) -> b < fnblk w ->
    (forall x, In x A -> slots rs w (snd x)) -> slots rs w R ->
    let w' := call_paste P dt stop d F A R h g b w in
    exists rs', J en w0 rs' O w' L /\ Ext en w0 rs w rs' w' /\ fpos w < fpos w' /\
      exists w2 rs2 O2, SG rs2 O2 w2 /\ fC w' = fC w2 /\ fpos w' = S (fpos w2) /\ exists i f q, falt w' = Catch i f None q :: falt w2.
  Proof. intros P dt stop d Hc rs O F w A R h g b L HJ Pb Lb FA FR. cbv zeta. unfold call_paste.
    set (wn := new_frame w). pose proof HJ as [Sg0 In0 Or0].
    assert (Sn : SG rs O wn) by (apply G_new; exact Sg0).
    assert (Ln : le w wn) by (unfold le, wn; cbn; lia).
    change (fnblk wn) with (fnblk w).
    set (w1 := open_blk (Some b) false (fpos wn) wn).
    destruct (G_open en w0 rs O wn b false (fpos wn) Sn Lb) as (S1 & B1 & L1 & Kp1).
    { destruct Pb as [Pb|Pb]; [left; eapply pb_le; eauto|right; exact Pb]. }
    { apply Nat.le_refl. }
    change (fnblk wn) with (fnblk w) in *. fold w1 in S1, B1, L1.
    pose proof (le_trans_ _ _ _ Ln L1) as L01.
    set (G := new_fr P h (fnf w1) (Some R) (g :: fstack F) (fnblk w, Init.Nat.pred (fpos w1))).
    assert (KG : Fok en w0 rs w1 G).
    { constructor.
      - right. cbn [ffid new_fr G]. pose proof (g_cnt _ _ _ _ _ Sg0) as (_ & C2 & _ & _). split; [unfold w1, wn; cbn; lia|].
        intros r I. right. pose proof (g_reg _ _ _ _ _ Sg0 r I). unfold w1, wn; cbn; lia.
      - intros v k s [].
      - intros o k s [].
      - exact B1.
      - intros R' E. injection E as <-. destruct FR as [FR|FR]; [left; eapply free_le; [exact L01|exact FR]|right; exact FR]. }
    pose proof (params_ok en w0 rs (fnblk w :: O) P h (fnblk w) G w1 S1 KG B1) as Po.
    pose proof (params_blk P h (fnblk w) G w1) as Kp2.
    destruct (declare_params P h (fnblk w) G w1) as [G2 w2]. destruct Po as (L2 & I2 & S2 & K2). cbn [fst snd] in *.
    assert (H2 : St en w0 rs (fnblk w :: O) w1 w2) by (split; [exact L2|split; assumption]).
    (* the arguments become the parameters *)
    match goal with |- context [fold_left ?f (params h) w2] => set (bind := f) end.
    assert (Bd : forall l u, St en w0 rs (fnblk w :: O) w1 u -> le w2 u ->
              St en w0 rs (fnblk w :: O) w1 (fold_left bind l u) /\ le w2 (fold_left bind l u)).
    { induction l as [|p r IH]; intros u Hu Lu; [split; assumption|]. cbn [fold_left]. unfold bind at 2 4.
      destruct (alook_ A (fst p)) as [ha|] eqn:Q; [|exact (IH u Hu Lu)]. apply IH.
      - apply Sm_E; [exact Hu|]. apply eg_bind; [|eapply Fok_le; [exact Lu|exact K2]].
        pose proof (FA _ (alook_in _ _ _ _ Q)) as F0. cbn [snd] in F0. destruct F0 as [F0|F0]; [left|right; exact F0].
        eapply free_le; [|exact F0]. exact (le_trans_ _ _ _ L01 (proj1 Hu)).
      - exact Lu. }
    destruct (Bd (params h) w2 H2 (le_refl_ _)) as [H3 L3]. pose proof (bind_keeps A G2 (params h) w2) as Kp3. fold bind in Kp3. set (w3 := fold_left bind (params h) w2) in *. rewrite Kp2 in Kp3.
    pose proof (Fok_le _ _ _ _ _ _ L3 K2) as K3.
    assert (B3 : pb en w0 rs w3 (fnblk w)) by (eapply pb_le; [exact (proj1 H3)|exact B1]).
    assert (J3 : J en w0 rs (fnblk w :: O) w3 L).
    { constructor; [exact (proj2 (proj2 H3))| |exact Or0]. eapply Insts_mono; [|exact In0]. exact (proj1 (proj2 H3)). }
    pose proof (body_ok en w0 P dt (plain (call_s P dt stop d)) Hc (body h) rs (fnblk w :: O) (fnblk w) (map fst (params h)) G2 w3 L J3 K3 B3) as W.
    rewrite walk_plain in W. destruct (walk_body P dt (call_s P dt stop d) (body h) (fnblk w) (map fst (params h)) G2 w3) as [G4 w4].
    destruct W as (rs4 & J4 & E4 & K4 & N4). cbn [fst snd] in *.
    pose proof (x_pb _ _ _ _ _ _ E4 _ B3) as B4.
    assert (Ki : fnblk w0 <= fnblk w < fnblk w4).
    { split; [pose proof (g_cnt _ _ _ _ _ Sg0); lia|exact (pb_lt _ _ _ _ _ _ (j_sg _ _ _ _ _ _ J4) B4)]. }
    assert (P3 : fpos w <= fpos w3 /\ fnblk w1 <= fnblk w3) by (pose proof (proj1 H3) as M3; clear - L01 M3; unfold le in *; lia).
    assert (P4 : fpos w3 <= fpos w4) by (destruct (x_le _ _ _ _ _ _ E4) as (Q & _); exact Q).
    assert (Bs : bs (blook w4 (fnblk w)) = fpos w).
    { rewrite (x_keep _ _ _ _ _ _ E4) by (change (fnblk w1) with (S (fnblk w)) in P3; lia). unfold blook. rewrite Kp3. unfold w1. cbn [open_blk fblk]. rewrite alook_cons, Nat.eqb_refl. reflexivity. }
    assert (Oa : outA rs4 (bs (blook w4 (fnblk w)))).
    { rewrite Bs. intros r I. destruct (N4 r I) as [I'|Q]; [right|left; lia]. pose proof (g_reg _ _ _ _ _ Sg0 r I'). lia. }
    destruct (G_close en w0 rs4 O w4 (fnblk w) (j_sg _ _ _ _ _ _ J4) Ki (proj2 B4) ltac:(rewrite Bs; lia) Oa) as [S6 L6].
    set (w6 := close_blk (fnblk w) w4) in *.
    assert (Wy : wayok en w0 rs4 w6 O (Catch (fnblk w) (ffid G4) None (fpos w6))).
    { split; [split; [exact Ki|exact (proj2 B4)]|]. split; [eapply pf_le; [exact L6|exact (fk_id _ _ _ _ _ K4)]|].
      split; [intro Q; pose proof (g_O _ _ _ _ _ Sg0 _ Q); lia|]. split; [unfold blook, w6; cbn [close_blk fblk fpos]; rewrite alook_cons, Nat.eqb_refl; cbn; lia|].
      split; [lia|exact (now_out en w0 rs4 O w6 S6)]. }
    assert (Lu : le w6 (with_alt (Catch (fnblk w) (ffid G4) None (fpos w6)) w6)) by (unfold le; cbn; lia).
    exists rs4. split; [constructor; [apply G_alt; [exact S6|exact Wy]|exact (j_inst _ _ _ _ _ _ J4)|exact (j_ord _ _ _ _ _ _ J4)]|].
    assert (E : Ext en w0 rs w rs4 (with_alt (Catch (fnblk w) (ffid G4) None (fpos w6)) w6)).
    { constructor.
      - eapply le_trans_; [exact L01|]. eapply le_trans_; [exact (proj1 H3)|]. eapply le_trans_; [exact (x_le _ _ _ _ _ _ E4)|]. eapply le_trans_; [exact L6|exact Lu].
      - intros F1 H. eapply Fok_le; [exact (le_trans_ _ _ _ L6 Lu)|]. apply (x_fok _ _ _ _ _ _ E4). eapply Fok_le; [exact (proj1 H3)|]. eapply Fok_le; [exact L01|exact H].
      - intros k H. eapply pb_le; [exact (le_trans_ _ _ _ L6 Lu)|]. apply (x_pb _ _ _ _ _ _ E4). eapply pb_le; [exact (proj1 H3)|]. eapply pb_le; [exact L01|exact H].
      - intros r I. destruct (N4 r I) as [I'|Q]; [left; exact I'|right; lia].
      - intros k Hk. change (blook w6 k = blook w k). unfold blook at 1, w6. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb (fnblk w) k) eqn:Q; [apply Nat.eqb_eq in Q; lia|].
        change (blook w4 k = blook w k). rewrite (x_keep _ _ _ _ _ _ E4) by (change (fnblk w1) with (S (fnblk w)) in P3; lia).
        unfold blook at 1. rewrite Kp3. exact (Kp1 k Hk). }
    split; [exact E|]. split; [cbn [with_alt fpos w6 close_blk]; lia|].
    exists w4, rs4, (fnblk w :: O). split; [exact (j_sg _ _ _ _ _ _ J4)|]. split; [reflexivity|]. split; [reflexivity|]. exists (fnblk w), (ffid G4), (fpos w6). reflexivity. Qed.

  (* ---------- the plain call, at every depth ---------- *)
  Lemma call_ok_plain : forall P dt stop d, plain_ok (call_s P dt stop d).
  Proof. intros P dt stop d. unfold plain_ok, call_ok, plain.
    induction d as [|d IH]; intros rs O w L F v g args b HJ K B _; rewrite app_nil_r.
    all: destruct (find_fn P g) as [h|] eqn:E;
      [|cbn [call_s]; rewrite E; apply Res_Post; [exact HJ|apply Post_of; [apply Sm_bad, St0; exact (j_sg _ _ _ _ _ _ HJ)|exact K]|intros k _; reflexivity]].
    all: pose proof HJ as [Sg0 In0 Or0]; destruct (pre_ok rs O F w h args b Sg0 K B) as (H1 & T1 & _);
      set (w1 := call_pre F w h args b) in *; destruct (J_St _ _ _ _ _ _ _ HJ H1 (keeps_same _ _ (proj1 (pre_keeps F w h args b)))) as [J1 E1];
      pose proof (x_fok _ _ _ _ _ _ E1 _ K) as K1; pose proof (x_pb _ _ _ _ _ _ E1 _ B) as B1.
    all: assert (FA : forall x, In x (call_A F w h args) -> free en w0 rs w1 (snd x)) by (apply (call_A_free _ _ _ _ _ K1)).
    all: assert (FR : free en w0 rs w1 (call_R F w)) by (apply (own_free _ _ _ _ _ K1); reflexivity).
    all: assert (Fin : forall rs' mid, J en w0 rs' O mid L -> Ext en w0 rs w rs' mid ->
           Res en w0 rs O w L (call_post F mid (fpos w) (call_R F w) h v)).
    1,3: intros rs' mid Jm Em; pose proof (x_fok _ _ _ _ _ _ Em _ K) as Km; pose proof (j_sg _ _ _ _ _ _ Jm) as Sm;
      destruct (post_ok rs' O F mid (fpos w) (call_R F w) h v Sm Km) as [Po _];
      [pose proof (g_fl _ _ _ _ _ Sg0); pose proof (g_cnt _ _ _ _ _ Sg0); lia|exact (proj1 (x_le _ _ _ _ _ _ Em))|reflexivity|];
      eapply Res_from; [exact Em|exact (Res_Post _ _ _ _ _ _ _ Jm Po (keeps_same _ _ (post_keeps _ _ _ _ _ _)))].
    all: assert (Rt : forall (_:unit), J en w0 rs O (with_E (call_routes h (call_A F w h args) (call_R F w)) w1) L /\
                        Ext en w0 rs w rs (with_E (call_routes h (call_A F w h args) (call_R F w)) w1)).
    1,3: intros _; destruct (J_St _ _ _ _ _ _ _ J1 (routes_ok rs O w1 w1 h _ _ (St0 _ _ _ _ _ (j_sg _ _ _ _ _ _ J1)) FA FR) (keeps_same _ _ eq_refl)) as [J2 E2];
      split; [exact J2|eapply Ext_trans; eauto].
    - rewrite (call_depth0 P dt stop 0 F w v g args b). rewrite (@call_f_sig _ P dt 0 F w v g args b h E).
      destruct (Rt tt) as [J2 E2]. apply (Fin rs _ J2 E2).
    - rewrite (@call_f_unf _ P dt stop d F w v g args b h E). fold w1. destruct (stop g (fstack F)).
      + destruct (Rt tt) as [J2 E2]. apply (Fin rs _ J2 E2).
      + destruct (paste_ok P dt stop d IH rs O F w1 (call_A F w h args) (call_R F w) h g b L J1 (or_introl B1)) as (rs' & J2 & E2 & _).
        * exact (pb_lt _ _ _ _ _ _ (j_sg _ _ _ _ _ _ J1) B1).
        * intros x Hx. left. apply FA. exact Hx.
        * left. exact FR.
        * eapply Fin; [exact J2|]. eapply Ext_trans; [exact E1|exact E2]. Qed.
End Calls.
End WithTable.

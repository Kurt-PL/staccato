(** SummaryShape.v -- the shape of K: the places of the placed callees are apart, what K has lives outside them, each callee lives inside its own. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline DepthClosure PathLemma WalkShape WalkKeepsShape CallShape AuxNodes.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Lemma dumb_999 : forall f, dumb (abase (dummy f)).
Proof. intro f. exists f, 999. split; reflexivity. Qed.

Section Skip.
  Variable en : env.
  Variable w0 : facts.
  Notation SG := (Sg en w0).
  Variables (rs:list reg) (O:list nat) (w P:facts) (par:nat).
  Hypothesis S : SG rs O w.
  Hypothesis Hp : fpos w <= fpos P.
  Hypothesis Hf : fnf w <= fnf P.
  Hypothesis Hb : fnblk w <= fnblk P.
  Hypothesis Ha : length (fA w) <= length (fA P).
  Hypothesis Tk : ticked w.
  Definition rg : reg := mkRg (fpos w) (fpos P) (length (fA w)) (length (fA P)) (fnblk w) (fnblk P) (fnf w) (fnf P) par.
  Let rs' := rs ++ [rg].
  Let w' := skip w P.
  Lemma skip_cnt : fpos w' = fpos P /\ fnf w' = fnf P /\ fnblk w' = fnblk P /\ length (fA w') = length (fA P).
  Proof. unfold w', skip. cbn [fpos fnf fnblk fA]. rewrite length_app, repeat_length. lia. Qed.
  Lemma skip_le : le w w'.
  Proof. pose proof skip_cnt as (A & B & C & D). unfold le. lia. Qed.
  Lemma outF_skip : forall f, f <= fnf w -> outF rs f -> outF rs' f.
  Proof. intros f L H r I. apply in_app_iff in I as [I|[<-|[]]]; [exact (H r I)|left; exact L]. Qed.
  Lemma pf_skip : forall f, pf en w0 rs w f -> pf en w0 rs' w' f.
  Proof. intros f [H|[H K]]; [left; exact H|right]. pose proof skip_cnt as (_ & B & _). split; [lia|]. apply outF_skip; [lia|exact K]. Qed.
  Lemma outB_skip : forall k, k < fnblk w -> outB rs k -> outB rs' k.
  Proof. intros k L H r I. apply in_app_iff in I as [I|[<-|[]]]; [exact (H r I)|left; exact L]. Qed.
  Lemma pb_skip : forall k, pb en w0 rs w k -> pb en w0 rs' w' k.
  Proof. intros k H. pose proof (pb_lt _ _ _ _ _ _ S H) as L. destruct H as [H K]. split; [|apply outB_skip; assumption].
    destruct H as [H|H]; [left; exact H|right]. pose proof skip_cnt as (_ & _ & C & _). lia. Qed.
  Lemma free_skip : forall h, free en w0 rs w h -> free en w0 rs' w' h.
  Proof. intros h [H|(f & E & H)]; [left; exact H|right; exists f; split; [exact E|apply pf_skip; exact H]]. Qed.
  Lemma pN_skip : forall n, pN en w0 rs w n -> pN en w0 rs' w' n.
  Proof. intros n [D [H|H]]; (split; [exact D|]); [left; apply free_skip; exact H|right; exact H]. Qed.
  Lemma base_skip : forall b, baseok en w0 rs w b -> baseok en w0 rs' w' b.
  Proof. intros b [H|[(f & v & E & H)|(f & o & E & H)]]; [left; exact H|right; left|right; right].
    - exists f, v. split; [exact E|apply pf_skip; exact H].
    - exists f, o. split; [exact E|apply pf_skip; exact H]. Qed.
  Lemma Fok_skip : forall F, Fok en w0 rs w F -> Fok en w0 rs' w' F.
  Proof. intros F [A B C D E]. constructor.
    - apply pf_skip; exact A.
    - intros v k s H. apply pb_skip. eapply B; eauto.
    - intros o k s H. apply pb_skip. eapply C; eauto.
    - apply pb_skip; exact D.
    - intros R H. destruct (E R H) as [Q|Q]; [left; apply free_skip; exact Q|right; exact Q]. Qed.

  Lemma G_skip : SG rs' O w'.
  Proof. pose proof skip_cnt as (Cp & Cf & Cb & Ca). pose proof (g_cnt _ _ _ _ _ S) as (C1 & C2 & C3 & C4).
    assert (OA : forall p, p <= fpos w -> outA rs p -> outA rs' p).
    { intros p L H r I. apply in_app_iff in I as [I|[<-|[]]]; [exact (H r I)|left; exact L]. }
    assert (OP : forall p, p < fpos w -> outP rs p -> outP rs' p).
    { intros p L H r I. apply in_app_iff in I as [I|[<-|[]]]; [exact (H r I)|left; exact L]. }
    assert (OI : forall i, i < length (fA w) -> outI rs i -> outI rs' i).
    { intros i L H r I. apply in_app_iff in I as [I|[<-|[]]]; [exact (H r I)|left; exact L]. }
    constructor.
    - lia.
    - destruct (g_E _ _ _ _ _ S) as (n & E & [G1 [[G2 G3] G4]]). exists n. split; [exact E|]. split; [exact G1|]. split; [|exact G4]. split; [|exact G3].
      intros a b I. destruct (G2 a b I) as (X & Y & Z). split; [apply pN_skip; exact X|split; [apply pN_skip; exact Y|exact Z]].
    - destruct (g_C _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros c I. destruct (G c I) as (X & (f & Y & Z) & T).
      split; [exact X|]. split; [exists f; split; [exact Y|apply pf_skip; exact Z]|].
      destruct (chi_blk c) as [k|[e|]]; [apply pb_skip; exact T|pose proof (proj1 skip_cnt); lia|exact T].
    - destruct (g_A _ _ _ _ _ S) as (n & E & G).
      exists (n ++ repeat (dummy (Datatypes.S (fnf w))) (length (fA P) - length (fA w))). split.
      { unfold w', skip. cbn [fA]. rewrite E, app_assoc. reflexivity. }
      intros j a Hj. destruct (Nat.lt_ge_cases j (length n)) as [Q|Q].
      + rewrite nth_error_app1 in Hj by exact Q. destruct (G _ _ Hj) as [D|(A & B & D & E' & F' & H)]; [left; exact D|right].
        split; [apply OI; assumption|]. split; [lia|]. split; [exact D|]. split; [lia|]. split; [apply OA; assumption|apply base_skip; exact H].
      + rewrite nth_error_app2 in Hj by exact Q. apply nth_error_In in Hj. apply repeat_spec in Hj. subst a. left. apply dumb_999.
    - destruct (g_H _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros h I. destruct (G h I) as (A & B & C & D & F & H & U1 & U2 & U3).
      split; [apply pb_skip; exact A|]. split; [apply pN_skip; exact B|]. split; [apply base_skip; exact C|]. split; [exact D|].
      split; [intros bo so Q; apply pb_skip; eapply F; eauto|]. split; [exact H|]. split; [exact U1|]. split; [lia|apply OA; assumption].
    - destruct (g_D _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros x I. destruct (G x I) as (A & B & C).
      split; [apply OI; [lia|exact A]|]. split; [lia|apply pb_skip; exact C].
    - intros x I. change (falt w') with (falt w) in I. pose proof (g_T _ _ _ _ _ S x I) as H. pose proof (Tk x I) as T.
      destruct x as [p q|p q|p f l|p|i f l q|b0 s0|f9 o9 b9 s9|f9 o9 p9]; cbn [wayok] in *; try exact Logic.I.
      + destruct H as (A & B & C & D & D'). repeat split; try lia; apply OP; try assumption; lia.
      + destruct H as (A & B & C & D & D'). repeat split; try lia; apply OP; try assumption; lia.
      + destruct H as (A & B & C & D). repeat split; try lia; [apply OP; assumption|apply pf_skip; exact D].
      + destruct H as (A & B & C). repeat split; try lia. apply OP; assumption.
      + destruct H as ((A & A') & B & C & D & D' & G). change (blook w' i) with (blook w i).
        split; [split; [lia|apply outB_skip; [lia|exact A']]|]. split; [apply pf_skip; exact B|]. split; [exact C|]. split; [exact D|]. split; [lia|apply OP; assumption].
    - intros k K. pose proof (g_O _ _ _ _ _ S k K). lia.
    - destruct (g_B _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros k bl I. destruct (G k bl I) as [A B].
      split; [lia|apply outB_skip; [lia|exact B]].
    - intros k K R.
      assert (Lk : k < fnblk w).
      { destruct (Nat.lt_ge_cases k (fnblk w)) as [Q|Q]; [exact Q|]. exfalso.
        destruct (R rg) as [X|X]; [apply in_app_iff; right; left; reflexivity| |]; cbn [rg b0 b1] in X; lia. }
      assert (R0 : outB rs k). { intros r I. apply R. apply in_app_iff. left. exact I. }
      destruct (g_blk _ _ _ _ _ S k (conj (proj1 K) Lk) R0) as (A & (p & P1 & P2 & P3) & Fl & T).
      unfold blkok. change (blook w' k) with (blook w k). change (fblk w') with (fblk w).
      split; [exact A|]. split; [exists p; split; [exact P1|split; [exact P2|]]|].
      { destruct P3 as [P3|P3]; [left; apply pb_skip; exact P3|right; exact P3]. }
      split; [exact Fl|]. destruct T as [T|(T1 & T2 & T3 & T4 & T5)]; [left; exact T|right; split; [lia|split; [apply OP; assumption|split; [lia|split; [apply OA; assumption|exact T5]]]]].
    - exact (g_B0 _ _ _ _ _ S).
    - exact (g_P0 _ _ _ _ _ S).
    - exact (g_fl _ _ _ _ _ S).
    - intros r I. apply in_app_iff in I as [I|[<-|[]]].
      + pose proof (g_reg _ _ _ _ _ S r I). lia.
      + cbn [rg p0 p1 m0 m1 b0 b1 c0 c1]. lia. Qed.
  Lemma ord_skip : outB rs par -> ForallOrdPairs before rs -> ForallOrdPairs before rs'.
  Proof. intros Op H. unfold rs'. assert (A : Forall (fun r => before r rg) rs).
    { apply Forall_forall. intros r I. pose proof (g_reg _ _ _ _ _ S r I). pose proof (Op r I). unfold before, rg. cbn. lia. }
    clear S. revert A. induction H as [|a l Ha' Hl IH]; intro A; cbn [app].
    - constructor; [constructor|constructor].
    - inversion A as [|? ? X Y]; subst. constructor; [|apply IH; [intros rr I; apply Op; right; exact I|exact Y]]. apply Forall_app. split; [exact Ha'|constructor; [exact X|constructor]]. Qed.
End Skip.

Lemma Sg_refl : forall en w, (forall k, ~ e_b en k) -> (forall f, ~ e_f en f) -> e_fl en <= fpos w -> falt w = [] -> Sg en w [] [] w.
Proof. intros en w Nb Nf Fl Na. constructor; try (exists []; rewrite ?app_nil_r; split; [reflexivity|]).
  - lia.
  - split; [apply closed_nil|split; [apply ED_nil|apply AuxNodes.ld_nil]].
  - intros c [].
  - intros j a H. destruct j; discriminate H.
  - intros h [].
  - intros x [].
  - intros x I. rewrite Na in I. destruct I.
  - intros k [].
  - intros k bl [].
  - intros k K. lia.
  - intros k K. destruct (Nb k K).
  - intros f K. destruct (Nf f K).
  - exact Fl.
  - intros r []. Qed.

Section Kcall.
  Variable en : env.
  Variable w0 : facts.
  Notation SG := (Sg en w0).
  Hypothesis pos : 0 < fpos w0.

  Lemma call_ok_K : forall P dt stop d, call_ok en w0 (call_K P dt stop d).
  Proof. intros P dt stop d rs O w L F v g args b HJ K B Tk. unfold call_K.
    destruct (find_fn P g) as [h|] eqn:E.
    2:{ rewrite app_nil_r. apply Res_Post; [exact HJ|apply Post_of; [apply Sm_bad, St0; exact (j_sg _ _ _ _ _ _ HJ)|exact K]|intros k _; reflexivity]. }
    cbv zeta. pose proof HJ as [Sg0 In0 Or0].
    destruct (pre_ok en w0 rs O F w h args b Sg0 K B) as (H1 & T1 & AC).
    set (w1 := call_pre F w h args b) in *. destruct (pre_keeps F w h args b) as [Kb Ka]. fold w1 in Kb, Ka. destruct (J_St _ _ _ _ _ _ _ HJ H1 (keeps_same _ _ Kb)) as [J1 E1].
    pose proof (x_fok _ _ _ _ _ _ E1 _ K) as K1. pose proof (x_pb _ _ _ _ _ _ E1 _ B) as B1.
    set (A := call_A F w h args). set (R := call_R F w).
    assert (FA : forall x, In x A -> free en w0 rs w1 (snd x)) by (apply (call_A_free _ _ _ _ _ _ _ K1)).
    assert (FR : free en w0 rs w1 R) by (apply (own_free _ _ _ _ _ K1); reflexivity).
    set (wk := with_E (call_routes h A R) w1).
    destruct (J_St _ _ _ _ _ _ _ J1 (routes_ok en w0 rs O w1 w1 h _ _ (St0 _ _ _ _ _ (j_sg _ _ _ _ _ _ J1)) FA FR) (keeps_same _ _ eq_refl)) as [J2 E2].
    fold wk in J2, E2.
    pose proof (x_fok _ _ _ _ _ _ E2 _ K1) as Kk. pose proof (j_sg _ _ _ _ _ _ J2) as Sk.
    assert (Tf : e_fl en <= fpos w) by (pose proof (g_fl _ _ _ _ _ Sg0); pose proof (g_cnt _ _ _ _ _ Sg0); lia).
    destruct (stop g (fstack F)).
    { rewrite app_nil_r. destruct (post_ok en w0 rs O F wk (fpos w) R h v Sk Kk Tf) as [Po _]; [change (fpos wk) with (fpos w1); destruct T1; lia|reflexivity|].
      eapply Res_from; [eapply Ext_trans; [exact E1|exact E2]|exact (Res_Post _ _ _ _ _ _ _ J2 Po (keeps_same _ _ (post_keeps _ _ _ _ _ _)))]. }
    set (Pf := call_paste P dt stop d F A R h g b w1).
    set (x := place P dt stop d F A R h g b w1).
    assert (Iw : iw x = call_paste P dt stop d F A R h g b (strip w1)) by reflexivity.
    assert (Ls : length (fA (strip w1)) = length (fA w1)) by (unfold strip; cbn [fA]; apply repeat_length).
    destruct (@paste_frames _ P dt stop d F A R h g b w1 (strip w1)) as [Fr Ln]; [lia|].
    rewrite glue_strip, <- Iw in Fr. rewrite <- Iw in Ln. fold Pf in Fr.
    assert (Cn : fpos Pf = fpos (iw x) /\ fnf Pf = fnf (iw x) /\ fnblk Pf = fnblk (iw x) /\ length (fA Pf) = length (fA (iw x))).
    { rewrite Fr. repeat split. apply glue_len. lia. }
    (* the callee, judged in its place *)
    set (ex := envx w1 x b).
    assert (Sr : Sg ex (strip w1) [] [] (strip w1)).
    { apply Sg_refl; [intros k []|intros f []|apply Nat.le_refl|reflexivity]. }
    assert (Lb : b < fnblk w1) by exact (pb_lt _ _ _ _ _ _ (j_sg _ _ _ _ _ _ J1) B1).
    destruct (paste_ok ex (strip w1) P dt stop d (call_ok_plain ex (strip w1) P dt stop d) [] [] F (strip w1) A R h g b []) as (rs0 & Jx & _ & Lt & w2 & rs2 & O2 & S2 & C2 & P2 & W2).
    { constructor; [exact Sr|constructor|constructor]. }
    { right. split; reflexivity. }
    { exact Lb. }
    { intros z Hz. right. cbn [ex envx e_ifc x place iA iR]. apply in_app_iff. left. apply in_map. exact Hz. }
    { right. cbn [ex envx e_ifc x place iA iR]. apply in_app_iff. right. left. reflexivity. }
    rewrite <- Iw in Jx, Lt, C2, P2, W2.
    assert (rs0 = []) as -> by (pose proof (j_inst _ _ _ _ _ _ Jx) as Z; inversion Z; reflexivity).
    pose proof (j_sg _ _ _ _ _ _ Jx) as Sx.
    pose proof (g_cnt _ _ _ _ _ Sx) as (X1 & X2 & X3 & X4). change (fpos (strip w1)) with (fpos w1) in *.
    change (fnf (strip w1)) with (fnf w1) in *. change (fnblk (strip w1)) with (fnblk w1) in *.
    (* K goes past the place *)
    assert (Q1 : fpos wk <= fpos Pf) by (change (fpos wk) with (fpos w1); lia).
    assert (Q2 : fnf wk <= fnf Pf) by (change (fnf wk) with (fnf w1); lia).
    assert (Q3 : fnblk wk <= fnblk Pf) by (change (fnblk wk) with (fnblk w1); lia).
    assert (Q4 : length (fA wk) <= length (fA Pf)) by (change (fA wk) with (fA w1); lia).
    assert (Tw : ticked wk).
    { intros z Iz. change (falt wk) with (falt w1) in Iz. rewrite Ka in Iz. pose proof (Tk z Iz) as Q. change (fpos wk) with (fpos w1). destruct T1 as [-> _]. exact Q. }
    set (r := rg wk Pf b). set (mid := skip wk Pf).
    pose proof (G_skip en w0 rs O wk Pf b Sk Q1 Q2 Q3 Q4 Tw) as Ss. fold r mid in Ss.
    pose proof (Fok_skip en w0 rs O wk Pf b Sk Q1 Q2 Q3 Q4 _ Kk) as Ks. fold r mid in Ks.
    pose proof (skip_cnt wk Pf Q1 Q2 Q3 Q4) as (Mp & _ & _ & _). fold mid in Mp.
    pose proof (skip_le wk Pf Q1 Q2 Q3 Q4) as Ml. fold mid in Ml.
    assert (Tm : fpos w <= fpos mid). { rewrite Mp. destruct T1 as [T1 _]. change (fpos wk) with (fpos w1) in Q1. lia. }
    destruct (post_ok en w0 (rs ++ [r]) O F mid (fpos w) R h v Ss Ks Tf Tm eq_refl) as [Po Pr].
    pose proof (post_keeps F mid (fpos w) R h v) as Kq.
    destruct Po as (Pl & Pi & Ps & Pk). destruct (call_post F mid (fpos w) R h v) as [F5 w5]. cbn [fst snd] in *.
    exists (rs ++ [r]). cbn [fst snd].
    assert (Mc : incl (fC w) (fC w5)).
    { eapply incl_tran; [exact (proj1 (proj2 H1))|]. change (fC w1) with (fC mid). exact Pi. }
    assert (Ix : Inst (fC w5) r x).
    { destruct T1 as [T1 _]. constructor.
      - exists w1, b. split; [exact Sx|]. split; [exact Lb|]. split; [reflexivity|]. cbn [r rg p0 p1 c0 c1 b0 b1 m0 m1]. change (fpos wk) with (fpos w1).
        change (fnf wk) with (fnf w1). change (fnblk wk) with (fnblk w1). change (fA wk) with (fA w1).
        destruct Cn as (N1 & N2 & N3 & N4). repeat split; try assumption.
      - cbn [r rg p0 p1]. change (fpos wk) with (fpos w1). destruct Cn as (N1 & _). lia.
      - cbn [r rg rpar b0]. change (fnblk wk) with (fnblk w1). exact Lb.
      - intros c e I Ec. rewrite C2 in I. destruct (g_C _ _ _ _ _ S2) as (n & En & G).
        cbn [r rg p1]. destruct Cn as (N1 & _). rewrite N1, P2. rewrite En in I. apply in_app_iff in I as [I|I]; [destruct I|].
        destruct (G c I) as (_ & _ & T). rewrite Ec in T. lia.
      - intros y Iy. cbn [r rg p1]. destruct Cn as (N1 & _). rewrite N1, P2. destruct W2 as (i0 & f0 & q0 & W2). rewrite W2 in Iy. destruct Iy as [<-|Iy]; [exact Logic.I|].
        pose proof (g_T _ _ _ _ _ S2 y Iy) as H. destruct y; cbn [wayok] in H; try exact Logic.I; lia.
      - intros u Hu. cbn [x place iA iR] in Hu. apply in_app_iff in Hu as [Hu|[<-|[]]].
        + apply in_map_iff in Hu as (z & <- & Hz). unfold A, call_A in Hz. apply in_map_iff in Hz as (pa & <- & Hz). cbn [snd].
          apply filter_In in Hz as [Hz _]. split.
          * exists (ffid F). split; [reflexivity|]. cbn [r rg m0]. change (fnf wk) with (fnf w1).
            destruct (fk_id _ _ _ _ _ K1) as [Z|[Z _]]; [pose proof (g_P0 _ _ _ _ _ Sg0 _ Z); pose proof (g_cnt _ _ _ _ _ (j_sg _ _ _ _ _ _ J1)); lia|lia].
          * exists (argc F (fpos w) (fst (fst pa))), (fpos w). split.
            { apply Pi. change (fC mid) with (fC w1). apply AC. exact Hz. }
            cbn [argc chid clo cseq chi_blk r rg p0 p1]. change (fpos wk) with (fpos w1). repeat split; try lia.
        + split.
          * exists (ffid F). split; [reflexivity|]. cbn [r rg m0]. change (fnf wk) with (fnf w1).
            destruct (fk_id _ _ _ _ _ K1) as [Z|[Z _]]; [pose proof (g_P0 _ _ _ _ _ Sg0 _ Z); pose proof (g_cnt _ _ _ _ _ (j_sg _ _ _ _ _ _ J1)); lia|lia].
          * exists (post_R R (fpos w) mid), (S (fpos mid)). split; [exact Pr|]. cbn [post_R chid clo cseq chi_blk r rg p0 p1].
            change (fpos wk) with (fpos w1). repeat split; try lia. }
    split.
    { constructor; [exact Ps| |apply (ord_skip en w0 rs O wk Pf b Sk Q1 Q2 Q3 Q4); [exact (proj2 (x_pb _ _ _ _ _ _ E2 _ B1))|exact Or0]].
      apply Forall2_app; [eapply Insts_mono; [exact Mc|exact In0]|constructor; [exact Ix|constructor]]. }
    split.
    { constructor.
      - eapply le_trans_; [exact (proj1 H1)|]. eapply le_trans_; [exact Ml|exact Pl].
      - intros F0 K0. eapply Fok_le; [exact Pl|]. apply (Fok_skip en w0 rs O wk Pf b Sk Q1 Q2 Q3 Q4).
        apply (x_fok _ _ _ _ _ _ E2). exact (x_fok _ _ _ _ _ _ E1 _ K0).
      - intros k Hk. eapply pb_le; [exact Pl|]. apply (pb_skip en w0 rs O wk Pf b Sk Q1 Q2 Q3 Q4).
        apply (x_pb _ _ _ _ _ _ E2). exact (x_pb _ _ _ _ _ _ E1 _ Hk).
      - intros r0 I. apply in_app_iff in I as [I|[<-|[]]]; [left; exact I|right]. cbn [r rg p0]. change (fpos wk) with (fpos w1). destruct T1 as [-> _]. apply Nat.le_refl.
      - apply keeps_same. rewrite Kq. exact Kb. }
    exact Pk. Qed.
End Kcall.

(** the callee in its place, wherever that is *)
Lemma placed_shape : forall P dt stop d F w1 A R h g b, b < fnblk w1 -> let x := place P dt stop d F A R h g b w1 in Sg (envx w1 x b) (strip w1) [] [] (iw x).
Proof. intros P dt stop d F w1 A R h g b Lb. cbv zeta. set (x := place P dt stop d F A R h g b w1). set (ex := envx w1 x b).
  assert (Sr : Sg ex (strip w1) [] [] (strip w1)) by (apply Sg_refl; [intros k []|intros f []|apply Nat.le_refl|reflexivity]).
  destruct (paste_ok ex (strip w1) P dt stop d (call_ok_plain ex (strip w1) P dt stop d) [] [] F (strip w1) A R h g b []) as (rs0 & Jx & _).
  - constructor; [exact Sr|constructor|constructor].
  - right. split; reflexivity.
  - exact Lb.
  - intros z Hz. right. cbn [ex envx e_ifc x place iA iR]. apply in_app_iff. left. apply in_map. exact Hz.
  - right. cbn [ex envx e_ifc x place iA iR]. apply in_app_iff. right. left. reflexivity.
  - assert (rs0 = []) as -> by (pose proof (j_inst _ _ _ _ _ _ Jx) as Z; inversion Z; reflexivity). exact (j_sg _ _ _ _ _ _ Jx). Qed.

(* ---------- the body as a whole ---------- *)
Definition env0 : env := mkEnv (fun f => f = 0) (fun k => k = 0) [HRet] 0 0.
Definition base0 : facts := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0)).

Theorem shape_K : forall P dt stop d S0 g wk Ar R L, facts_K P dt stop d S0 g = ((wk,Ar,R),L) ->
  exists rs w3, J env0 base0 rs [] w3 L /\ wk = close_blk 0 w3 /\ R = HRet /\
    (forall x, In x Ar -> exists p, snd x = HArg 0 0 p).
Proof. intros P dt stop d S0 g wk Ar R L. unfold facts_K. cbv zeta. fold base0.
  set (F := new_fr P g 0 (Some HRet) S0 (0, 0)).
  assert (S00 : Sg env0 base0 [] [] base0).
  { constructor; try (exists []; rewrite ?app_nil_r; split; [reflexivity|]).
    - lia.
    - split; [apply closed_nil|split; [apply ED_nil|apply AuxNodes.ld_nil]].
    - intros c [].
    - intros j a H. destruct j; discriminate H.
    - intros h [].
    - intros x [].
    - intros x [].
    - intros k [].
    - intros k bl [].
    - intros k K. unfold base0 in K. cbn in K. lia.
    - intros k ->. cbn. split; [lia|lia].
    - intros f ->. cbn. lia.
    - cbn. lia.
    - intros r []. }
  assert (K0 : Fok env0 base0 [] base0 F).
  { constructor.
    - left. reflexivity.
    - intros v k s [].
    - intros o k s [].
    - split; [left; reflexivity|intros r []].
    - intros R' E. injection E as <-. right. left. reflexivity. }
  assert (B0 : pb env0 base0 [] base0 0) by (split; [left; reflexivity|intros r []]).
  pose proof (params_ok env0 base0 [] [] P g 0 F base0 S00 K0 B0) as Po.
  destruct (declare_params P g 0 F base0) as [F1 w1]. destruct Po as (L1 & I1 & S1 & K1). cbn [fst snd] in *.
  set (AA := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g))).
  match goal with |- context [fold_left ?f AA w1] => set (bind := f) end.
  assert (FA : forall x, In x AA -> exists p, snd x = HArg 0 0 p).
  { intros x I. unfold AA in I. apply in_map_iff in I as (p & <- & _). exists (fst p). reflexivity. }
  assert (Bd : forall l, (forall x, In x l -> exists p, snd x = HArg 0 0 p) -> forall u, St env0 base0 [] [] base0 u -> le w1 u ->
            St env0 base0 [] [] base0 (fold_left bind l u) /\ le w1 (fold_left bind l u)).
  { induction l as [|x r IH]; intros Hl u Hu Lu; [split; assumption|]. cbn [fold_left]. unfold bind at 2 4.
    destruct (Hl x (or_introl eq_refl)) as (p & Ep).
    assert (Fa : forall z, le w1 z -> free env0 base0 [] z (snd x)).
    { intros z Lz. rewrite Ep. right. exists 0. split; [reflexivity|left; reflexivity]. }
    apply IH; [intros z Hz; apply Hl; right; exact Hz| |].
    - apply Sm_E; [apply Sm_C; [exact Hu|]|].
      + split; [cbn; lia|]. split; [rewrite Ep; exists 0; split; [reflexivity|left; reflexivity]|reflexivity].
      + apply eg_bind; [left; apply Fa|eapply Fok_le; [|exact K1]]; (eapply le_trans_; [exact Lu|unfold le; cbn; lia]).
    - eapply le_trans_; [exact Lu|unfold le; cbn; lia]. }
  destruct (Bd AA FA w1) as [H2 L2]; [split; [exact L1|split; assumption]|apply le_refl_|].
  set (w2 := fold_left bind AA w1) in *.
  assert (J2 : J env0 base0 [] [] w2 []) by (constructor; [exact (proj2 (proj2 H2))|constructor|constructor]).
  pose proof (Fok_le _ _ _ _ _ _ L2 K1) as K2.
  assert (B2 : pb env0 base0 [] w2 0) by (split; [left; reflexivity|intros r []]).
  assert (Pos : 0 < fpos base0) by (cbn; lia).
  pose proof (body_ok env0 base0 P dt (call_K P dt stop d) (call_ok_K env0 base0 Pos P dt stop d) (body g) [] [] 0 (map fst (params g)) F1 w2 [] J2 K2 B2) as W.
  destruct (walk_list_L P dt (call_K P dt stop d) (walk_s_L P dt (call_K P dt stop d)) (body g) 0 (map fst (params g)) F1 w2 []) as [[F3 w3] L3].
  destruct W as (rs & J3 & _). cbn [fst snd] in *.
  intro Q. injection Q as <- <- <- <-. exists rs, w3. split; [exact J3|]. split; [reflexivity|]. split; [reflexivity|exact FA]. Qed.
End WithTable.

(** WalkShape.v -- where the items that a walk appends live: positions, access indices, blocks, frames, holders.  This file unfolds the functions of the
    walk ([s_leaf], the call, the routes): a change of them is re-proved here and nowhere else. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline DepthClosure PathLemma AuxNodes.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Definition fr (h:hid) : option nat :=
  match h with HVar f _ | HObj f _ | HArg f _ _ | HRes f _ => Some f | HStat | HRet => None end.
Definition dumb (b:base) : Prop := exists f o, b = BObj f o /\ isstatn o = true.

(* ---------- the places of the placed callees ---------- *)
Record reg := mkRg { p0 : nat; p1 : nat; c0 : nat; c1 : nat; b0 : nat; b1 : nat; m0 : nat; m1 : nat; rpar : nat }.
Definition outP (rs:list reg) (p:nat) := forall r, In r rs -> p < p0 r \/ p1 r <= p.
Definition outA (rs:list reg) (p:nat) := forall r, In r rs -> p <= p0 r \/ p1 r <= p.
Definition outI (rs:list reg) (i:nat) := forall r, In r rs -> i < c0 r \/ c1 r <= i.
Definition outB (rs:list reg) (k:nat) := forall r, In r rs -> k < b0 r \/ b1 r <= k.
Definition outF (rs:list reg) (f:nat) := forall r, In r rs -> f <= m0 r \/ m1 r < f.
(** the last clause: the block that the call of [r'] stands in is not of the callee at [r] *)
Definition before (r r':reg) := p1 r <= p0 r' /\ c1 r <= c0 r' /\ b1 r <= b0 r' /\ m1 r <= m0 r' /\ (rpar r' < b0 r \/ b1 r <= rpar r').

(** [e_f]: the frames that are own at the start; [e_b]: the blocks that are named at the start; [e_ifc]: holders of the interface, whose auxiliary
    nodes of depth 0 nothing touches; [e_par]: the parent of the first new block where it is not in [e_b]; [e_fl]: no lifetime begins before it *)
Record env := mkEnv { e_f : nat -> Prop; e_b : nat -> Prop; e_ifc : list hid; e_par : nat; e_fl : nat }.

Section Env.
  Variable en : env.
  Variable w0 : facts.
  Variable rs : list reg.

  Definition pf (w:facts) (f:nat) : Prop := e_f en f \/ (fnf w0 < f <= fnf w /\ outF rs f).
  Definition pb (w:facts) (k:nat) : Prop := (e_b en k \/ fnblk w0 <= k < fnblk w) /\ outB rs k.
  Definition free (w:facts) (h:hid) : Prop := h = HStat \/ exists f, fr h = Some f /\ pf w f.
  Definition pN (w:facts) (n:node) : Prop :=
    nd n <= 2 /\ (free w (nh n) \/ (In (nh n) (e_ifc en) /\ (ng n = TV \/ nd n <> 0))).

  (** the edges *)
  Definition shp (a b:node) : Prop := (a = ins_ s0 -> b = s0 \/ b = down_ s0) /\ (b = down_ s0 -> a = ins_ s0).
  Record ED (w:facts) (l:list edge) : Prop := mkED {
    ed_edge : forall a b, In (a,b) l -> pN w a /\ pN w b /\ shp a b;
    ed_ins : forall a, In (a, ins_ s0) l -> In (ins_ s0, s0) l }.
  Definition eg (w:facts) (l:list edge) : Prop := closed l /\ ED w l /\ landed l.

  Definition baseok (w:facts) (b:base) : Prop :=
    b = BStat \/ (exists f v, b = BVar f v /\ pf w f) \/ (exists f o, b = BObj f o /\ pf w f).
  Definition covok (w:facts) (c:cover) : Prop :=
    e_fl en <= clo c /\ (exists f, fr (chid c) = Some f /\ pf w f) /\
    match chi_blk c with inl k => pb w k | inr (Some e) => e <= fpos w | inr None => e_fl en = 0 end.
  Definition accok (w:facts) (i:nat) (a:access) : Prop :=
    dumb (abase a) \/
    (outI rs i /\ i < length (fA w) /\ fpos w0 <= apos a /\ apos a <= fpos w /\ outA rs (apos a) /\ baseok w (abase a)).
  Definition holdok (w:facts) (h:hold) : Prop :=
    pb w (hblk h) /\ pN w (hnode h) /\ baseok w (hbase h) /\ ~ dumb (hbase h) /\ (forall bo so, hborn h = Some (bo,so) -> pb w bo) /\
    (ng (hnode h) = TV \/ (nd (hnode h) <> 0 /\ In (hnode h, at_tag TV (hnode h)) (fE_ w))) /\ fpos w0 <= hpos h /\ hpos h <= fpos w /\ outA rs (hpos h).
  Definition endok (w:facts) (x:nat * (nat*nat)) : Prop :=
    outI rs (fst x) /\ length (fA w0) <= fst x < length (fA w) /\ pb w (fst (snd x)).
  Definition blkok (w:facts) (O:list nat) (k:nat) : Prop :=
    alook_ (fblk w) k <> None /\
    (exists p, bpar (blook w k) = Some p /\ p < k /\ (pb w p \/ (k = fnblk w0 /\ p = e_par en))) /\
    e_fl en <= bs (blook w k) /\ (In k O \/ (be (blook w k) < fpos w /\ outP rs (be (blook w k)) /\ bs (blook w k) <= fpos w /\ outA rs (bs (blook w k)) /\ fpos w0 <= be (blook w k))).
  (** where control does not simply go on: from places and to places that no placed callee has *)
  Definition wayok (w:facts) (O:list nat) (x:way) : Prop :=
    match x with
    | Also p q | Goto p q => fpos w0 <= p /\ p <= q /\ q <= fpos w /\ outP rs p /\ outP rs q
    | Leave p f _ => fpos w0 <= p /\ p <= fpos w /\ outP rs p /\ pf w f
    | Stop p => fpos w0 <= p /\ p <= fpos w /\ outP rs p
    | Catch i f _ q => (fnblk w0 <= i < fnblk w /\ outB rs i) /\ pf w f /\ ~ In i O /\ be (blook w i) <= q /\ q <= fpos w /\ outP rs q
    | Stay _ _ | Born _ _ _ _ | Ends _ _ _ => True end.

  Record Sg (O:list nat) (w:facts) : Prop := mkSg {
    g_cnt : fpos w0 <= fpos w /\ fnf w0 <= fnf w /\ fnblk w0 <= fnblk w /\ length (fA w0) <= length (fA w);
    g_E : exists n, fE_ w = fE_ w0 ++ n /\ eg w n;
    g_C : exists n, fC w = fC w0 ++ n /\ forall c, In c n -> covok w c;
    g_A : exists n, fA w = fA w0 ++ n /\ forall j a, nth_error n j = Some a -> accok w (length (fA w0) + j) a;
    g_H : exists n, fH w = fH w0 ++ n /\ forall h, In h n -> holdok w h;
    g_D : exists n, fend w = n ++ fend w0 /\ forall x, In x n -> endok w x;
    g_T : forall x, In x (falt w) -> wayok w O x;
    g_O : forall k, In k O -> k < fnblk w;
    g_B : exists n, fblk w = n ++ fblk w0 /\ forall k bl, In (k,bl) n -> (fnblk w0 <= k < fnblk w) /\ outB rs k;
    g_blk : forall k, fnblk w0 <= k < fnblk w -> outB rs k -> blkok w O k;
    g_B0 : forall k, e_b en k -> k < fnblk w0 /\ e_fl en <= bs (blook w0 k);
    g_P0 : forall f, e_f en f -> f <= fnf w0;
    g_fl : e_fl en <= fpos w0;
    g_reg : forall r, In r rs -> (fpos w0 <= p0 r /\ p0 r <= p1 r /\ p1 r <= fpos w) /\ (fnf w0 <= m0 r /\ m1 r <= fnf w) /\
                       (fnblk w0 <= b0 r /\ b1 r <= fnblk w) /\ (length (fA w0) <= c0 r /\ c1 r <= length (fA w)) }.
End Env.

(** [w'] has all that [w] has, and its counters are not smaller: the predicates on items only grow *)
Definition le (w w':facts) : Prop :=
  fpos w <= fpos w' /\ fnf w <= fnf w' /\ fnblk w <= fnblk w' /\ length (fA w) <= length (fA w').

Lemma pf_le : forall en w0 rs w w' f, le w w' -> pf en w0 rs w f -> pf en w0 rs w' f.
Proof. intros en w0 rs w w' f L [H|[H K]]; [left; exact H|right; split; [destruct L; lia|exact K]]. Qed.
Lemma pb_le : forall en w0 rs w w' k, le w w' -> pb en w0 rs w k -> pb en w0 rs w' k.
Proof. intros en w0 rs w w' k L [[H|H] K]; (split; [|exact K]); [left; exact H|right; destruct L; lia]. Qed.
Lemma free_le : forall en w0 rs w w' h, le w w' -> free en w0 rs w h -> free en w0 rs w' h.
Proof. intros en w0 rs w w' h L [H|(f & E & H)]; [left; exact H|right; exists f; split; [exact E|eapply pf_le; eauto]]. Qed.
Lemma pN_le : forall en w0 rs w w' n, le w w' -> pN en w0 rs w n -> pN en w0 rs w' n.
Proof. intros en w0 rs w w' n L [D [H|H]]; (split; [exact D|]); [left; eapply free_le; eauto|right; exact H]. Qed.
Lemma eg_le : forall en w0 rs w w' l, le w w' -> eg en w0 rs w l -> eg en w0 rs w' l.
Proof. intros en w0 rs w w' l L [C [[A B] D]]. split; [exact C|]. split; [|exact D]. split; [|exact B]. intros a b H. destruct (A a b H) as (X & Y & Z).
  split; [eapply pN_le; eauto|split; [eapply pN_le; eauto|exact Z]]. Qed.
Lemma baseok_le : forall en w0 rs w w' b, le w w' -> baseok en w0 rs w b -> baseok en w0 rs w' b.
Proof. intros en w0 rs w w' b L [H|[(f & v & E & H)|(f & o & E & H)]].
  - left; exact H.
  - right; left; exists f, v; split; [exact E|eapply pf_le; eauto].
  - right; right; exists f, o; split; [exact E|eapply pf_le; eauto]. Qed.
Lemma covok_le : forall en w0 rs w w' c, le w w' -> covok en w0 rs w c -> covok en w0 rs w' c.
Proof. intros en w0 rs w w' c L (A & (f & E & B) & C). split; [exact A|]. split; [exists f; split; [exact E|eapply pf_le; eauto]|].
  destruct (chi_blk c) as [k|[e|]]; [eapply pb_le; eauto|destruct L; lia|exact C]. Qed.
Lemma accok_le : forall en w0 rs w w' i a, le w w' -> accok en w0 rs w i a -> accok en w0 rs w' i a.
Proof. intros en w0 rs w w' i a L [H|(A & B & C & D & E & F)]; [left; exact H|right].
  pose proof L as (L1 & _ & _ & L4). repeat split; try assumption; try lia. eapply baseok_le; eauto. Qed.
Lemma holdok_le : forall en w0 rs w w' h, le w w' -> incl (fE_ w) (fE_ w') -> holdok en w0 rs w h -> holdok en w0 rs w' h.
Proof. intros en w0 rs w w' h L Ie (A & B & C & D & E & F & G1 & G2 & G3). split; [eapply pb_le; eauto|]. split; [eapply pN_le; eauto|]. split; [eapply baseok_le; eauto|].
  split; [exact D|]. split; [intros bo so Q; eapply pb_le; eauto|]. split; [destruct F as [F|[F1 F2]]; [left; exact F|right; split; [exact F1|apply Ie; exact F2]]|]. split; [exact G1|]. split; [destruct L; lia|exact G3]. Qed.
Lemma endok_le : forall en w0 rs w w' x, le w w' -> endok en w0 rs w x -> endok en w0 rs w' x.
Proof. intros en w0 rs w w' x L (A & B & C). split; [exact A|]. split; [destruct L as (_ & _ & _ & L); lia|eapply pb_le; eauto]. Qed.

Lemma wayok_le : forall en w0 rs O w w' x, le w w' -> (forall k, k < fnblk w -> blook w' k = blook w k) -> wayok en w0 rs w O x -> wayok en w0 rs w' O x.
Proof. intros en w0 rs O w w' x L Bk. pose proof L as (L1 & L2 & L3 & _). destruct x as [p q|p q|p f l|p|i f l q|b s|f o b s|f o p]; cbn [wayok].
  - intros (A & B & C & D). repeat split; try lia; apply D.
  - intros (A & B & C & D). repeat split; try lia; apply D.
  - intros (A & B & C & D). repeat split; try lia; try exact C. eapply pf_le; eauto.
  - intros (A & B & C). repeat split; try lia; exact C.
  - intros ((A & A') & B & C & D & E & G). rewrite Bk by lia. repeat split; try lia; try assumption. eapply pf_le; eauto.
  - auto.
  - auto.
  - auto. Qed.

(* ---------- the edge lists ---------- *)
Section Edges.
  Variable en : env.
  Variable w0 : facts.
  Variable rs : list reg.
  Variable w : facts.
  Notation PN := (pN en w0 rs w).
  Notation FREE := (free en w0 rs w).
  Notation ED' := (ED en w0 rs w).

  Definition EA (l:list edge) : Prop := forall a b, In (a,b) l -> PN a /\ PN b /\ shp a b.
  Definition noI (l:list edge) : Prop := forall a, ~ In (a, ins_ s0) l.
  Lemma ED_split : forall l, ED' l <-> EA l /\ (forall a, In (a, ins_ s0) l -> In (ins_ s0, s0) l).
  Proof. intro l. split; [intros [A B]; split; assumption|intros [A B]; split; assumption]. Qed.
  Lemma ED_of : forall l, EA l -> noI l -> ED' l.
  Proof. intros l A N. split; [exact A|]. intros a H. destruct (N a H). Qed.
  Lemma EA_nil : EA []. Proof. intros a b []. Qed.
  Lemma EA_app : forall l l', EA l -> EA l' -> EA (l ++ l').
  Proof. intros l l' A B a b H. apply in_app_iff in H as [H|H]; [exact (A _ _ H)|exact (B _ _ H)]. Qed.
  Lemma noI_nil : noI []. Proof. intros a []. Qed.
  Lemma ED_nil : ED' []. Proof. apply ED_of; [apply EA_nil|apply noI_nil]. Qed.
  Lemma ED_app : forall l l', ED' l -> ED' l' -> ED' (l ++ l').
  Proof. intros l l' [A B] [C D]. split; [apply EA_app; assumption|].
    intros a H. apply in_app_iff. apply in_app_iff in H as [H|H]; [left; exact (B _ H)|right; exact (D _ H)]. Qed.
  Lemma ED_flat : forall X (f:X -> list edge) l, (forall x, In x l -> ED' (f x)) -> ED' (flat_map f l).
  Proof. intros X f l. induction l as [|x r IH]; intro H; [apply ED_nil|]. cbn [flat_map]. apply ED_app; [apply H; left; reflexivity|].
    apply IH. intros y I. apply H. right. exact I. Qed.

  Lemma EA_mk : forall a b, PN a -> PN b -> shp a b -> EA (mk_edge a b).
  Proof. intros a b A B C x y H. unfold mk_edge in H. destruct (node_eqb a b); [destruct H|]. destruct H as [H|[]]. injection H as <- <-. auto. Qed.
  Lemma noI_mk : forall a b, b <> ins_ s0 -> noI (mk_edge a b).
  Proof. intros a b N x H. unfold mk_edge in H. destruct (node_eqb a b); [destruct H|]. destruct H as [H|[]]. injection H as _ H. contradiction. Qed.
  Lemma shp_of : forall a b, a <> ins_ s0 -> b <> down_ s0 -> shp a b.
  Proof. intros a b A B. split; intro; contradiction. Qed.

  (** content nodes, and when the auxiliary nodes of one may be touched *)
  Definition okn (n:node) : Prop := content n /\ PN n.
  Definition aux_ok (n:node) : Prop := FREE (nh n) \/ nd n <> 0.
  Lemma aux_pN : forall n t, okn n -> aux_ok n -> PN (mkN (nh n) (nd n) t).
  Proof. intros n t [C [D H]] A. split; [exact D|]. cbn [nh nd ng]. destruct A as [A|A]; [left; exact A|].
    destruct H as [H|[H _]]; [left; exact H|right; split; [exact H|right; exact A]]. Qed.
  Lemma ins_of : forall n, content n -> ins_ n = mkN (nh n) (nd n) TI.
  Proof. intros n C. unfold ins_, isI. rewrite C. reflexivity. Qed.
  Lemma Iok : forall n, okn n -> aux_ok n -> PN (ins_ n).
  Proof. intros n H A. rewrite (ins_of n (proj1 H)). exact (aux_pN n TI H A). Qed.
  Lemma Dok : forall n, okn n -> aux_ok n -> PN (down_ n).
  Proof. intros n H A. exact (aux_pN n TD H A). Qed.
  Lemma content_ne : forall n, content n -> n <> ins_ s0 /\ n <> down_ s0.
  Proof. intros n C. split; intro Q; rewrite Q in C; discriminate C. Qed.
  Lemma ins_ne_down : forall x y, content x -> ins_ x <> down_ y.
  Proof. intros x y C Q. rewrite (ins_of x C) in Q. discriminate Q. Qed.

  Lemma ED_down : forall n, okn n -> aux_ok n -> ED' (down_edges n).
  Proof. intros n H A. destruct (content_ne n (proj1 H)) as [N1 N2].
    assert (P : PN (down_ n)) by (apply Dok; assumption). apply ED_of.
    - intros a b [Q|[]]. injection Q as <- <-. split; [exact P|]. split; [exact (proj2 H)|]. apply shp_of; [|exact N2].
      intro Q. destruct n. discriminate Q.
    - intros a [Q|[]]. injection Q as _ Q. contradiction. Qed.
  Lemma ED_ins : forall n, okn n -> aux_ok n -> ED' (ins_edges n).
  Proof. intros n H A. pose proof H as [C P]. assert (N : isI n = false) by (unfold isI; rewrite C; reflexivity).
    unfold ins_edges. rewrite N.
    assert (I : PN (ins_ n)) by (apply Iok; assumption). assert (D : PN (down_ n)) by (apply Dok; assumption).
    destruct (content_ne n C) as [N1 N2].
    assert (E : ins_ n = ins_ s0 -> n = s0 /\ down_ n = down_ s0).
    { rewrite (ins_of n C). destruct n as [h d g]. unfold content in C. cbn in C. subst g. intro Q. injection Q as -> ->. split; reflexivity. }
    apply ED_of.
    - intros a b [Q|[Q|[Q|[]]]]; injection Q as <- <-; (split; [assumption|split; [assumption|]]); split; intro R.
      + left. exact (proj1 (E R)).
      + contradiction.
      + right. exact (proj2 (E R)).
      + apply (f_equal nd) in R as R1. apply (f_equal nh) in R as R2. destruct n as [h d g]. unfold content in C. cbn in *. subst. reflexivity.
      + exfalso. destruct n. discriminate R.
      + contradiction.
    - intros a [Q|[Q|[Q|[]]]]; apply (f_equal snd) in Q; cbn [snd] in Q; [contradiction| |contradiction].
      apply (f_equal ng) in Q. discriminate Q. Qed.

  Lemma ED_copy1 : forall x y, okn x -> okn y -> (nd y <> 0 -> aux_ok x) -> ED' (copy1 x y).
  Proof. intros x y X Y A. pose proof X as [Cx Px]. pose proof Y as [Cy Py].
    destruct (content_ne x Cx) as [Xi Xd]. destruct (content_ne y Cy) as [Yi Yd].
    unfold copy1. assert (M : ED' (mk_edge x y)).
    { apply ED_of; [apply EA_mk; try assumption; apply shp_of; assumption|apply noI_mk; exact Yi]. }
    apply ED_app; [exact M|]. destruct (Nat.ltb 0 (nd y)) eqn:L; [|apply ED_nil]. apply Nat.ltb_lt in L.
    assert (Ay : aux_ok y) by (right; lia). assert (Ax : aux_ok x) by (apply A; lia).
    pose proof (ED_ins x X Ax) as Ix_. pose proof (ED_ins y Y Ay) as Iy_.
    assert (Iy : PN (ins_ y)) by (apply Iok; assumption). assert (Ix : PN (ins_ x)) by (apply Iok; assumption).
    assert (Dy : PN (down_ y)) by (apply Dok; assumption). assert (Dx : PN (down_ x)) by (apply Dok; assumption).
    assert (Ny : ins_ y <> ins_ s0 /\ down_ y <> down_ s0).
    { rewrite (ins_of y Cy). split; intro Q; apply (f_equal nd) in Q; cbn in Q; lia. }
    set (m := mk_edge (ins_ y) (ins_ x)). set (rest := down_edges x ++ down_edges y ++ mk_edge (down_ x) (down_ y)).
    assert (Er : ED' rest).
    { apply ED_app; [apply ED_down; assumption|]. apply ED_app; [apply ED_down; assumption|]. apply ED_of.
      - apply EA_mk; try assumption. split; intro R; [destruct x; discriminate R|destruct (proj2 Ny R)].
      - apply noI_mk. destruct y. discriminate. }
    assert (Em : EA m).
    { apply EA_mk; try assumption. split; intro R; [destruct (proj1 Ny R)|]. destruct (ins_ne_down x s0 Cx R). }
    split.
    - apply EA_app; [exact (proj1 (proj1 (ED_split _) Iy_))|]. apply EA_app; [exact (proj1 (proj1 (ED_split _) Ix_))|].
      apply EA_app; [exact Em|exact (proj1 (proj1 (ED_split _) Er))].
    - intros a H. apply in_app_iff in H as [H|H]; [apply in_app_iff; left; exact (ed_ins _ _ _ _ _ Iy_ a H)|].
      apply in_app_iff; right. apply in_app_iff in H as [H|H]; [apply in_app_iff; left; exact (ed_ins _ _ _ _ _ Ix_ a H)|].
      apply in_app_iff in H as [H|H].
      + apply in_app_iff; left.
        unfold m, mk_edge in H. destruct (node_eqb (ins_ y) (ins_ x)); [destruct H|]. destruct H as [H|[]].
        apply (f_equal snd) in H. cbn [snd] in H.
        assert (Ex : x = s0).
        { rewrite (ins_of x Cx) in H. destruct x as [h d g]. unfold content in Cx. cbn in Cx. subst g. apply (f_equal nh) in H as H1. apply (f_equal nd) in H as H2.
          cbn in H1, H2. subst. reflexivity. }
        rewrite Ex. left. reflexivity.
      + apply in_app_iff; right. apply in_app_iff; right. exact (ed_ins _ _ _ _ _ Er a H). Qed.

  (** the lists that [s3_copy] takes: content nodes, and the condition on the auxiliary nodes of each pair *)
  Lemma ED_copy : forall xs ys, (forall x y, In (x,y) (combine xs ys) -> okn x /\ okn y /\ (nd y <> 0 -> aux_ok x)) -> ED' (s3_copy xs ys).
  Proof. intros xs ys H. unfold s3_copy. apply ED_flat. intros [x y] I. destruct (H x y I) as (A & B & C). apply ED_copy1; assumption. Qed.
  (** all of the sources are free: nothing to ask *)
  Definition fn (n:node) : Prop := content n /\ nd n <= 2 /\ FREE (nh n).
  Lemma fn_okn : forall n, fn n -> okn n.
  Proof. intros n (A & B & C). split; [exact A|]. split; [exact B|left; exact C]. Qed.
  Lemma ED_copy_fx : forall xs ys, Forall fn xs -> Forall okn ys -> ED' (s3_copy xs ys).
  Proof. intros xs ys A B. apply ED_copy. intros x y I. rewrite Forall_forall in A, B.
    pose proof (A x (in_combine_l _ _ _ _ I)) as F. split; [exact (fn_okn x F)|]. split; [exact (B y (in_combine_r _ _ _ _ I))|].
    intros _. left. exact (proj2 (proj2 F)). Qed.

  (** the lists that are stored are one thing at successive depths: what is below the first is not at depth 0 *)
  Definition deeper (k:nat) (xs:list node) : Prop := forall j x, nth_error xs j = Some x -> 0 < k + j -> nd x <> 0.
  Lemma ED_store_from : forall xs k cell, Forall okn xs -> FREE (nh cell) \/ In (nh cell) (e_ifc en) -> nd cell <> 0 -> deeper k xs ->
    ED' (store_from k xs cell).
  Proof. intros xs. induction xs as [|x r IH]; intros k cell C Fc Nd Kd; [apply ED_nil|]. inversion C as [|? ? Cx Cr]; subst.
    cbn [store_from]. set (y := V (nh cell) (Nat.min (nd cell + k) 2)).
    assert (Ny : nd y <> 0) by (unfold y; cbn [nd V]; lia).
    assert (Y : okn y).
    { split; [reflexivity|]. split; [unfold y; cbn [nd V]; lia|]. destruct Fc as [F|F]; [left; exact F|right; split; [exact F|left; reflexivity]]. }
    assert (Ay : aux_ok y) by (right; exact Ny).
    assert (Iy : PN (ins_ y)) by (apply Iok; assumption).
    destruct (content_ne x (proj1 Cx)) as [Xi Xd].
    assert (Iyn : ins_ y <> ins_ s0) by (intro Q; apply (f_equal nd) in Q; cbn in Q; unfold y in Ny; cbn in Ny; lia).
    apply ED_app; [apply ED_ins; assumption|]. apply ED_app.
    { apply ED_of; [apply EA_mk; [exact (proj2 Cx)|exact Iy|apply shp_of; [exact Xi|]]|apply noI_mk; exact Iyn]. discriminate. }
    apply ED_app; [|apply IH; [assumption|assumption|assumption|intros j z Hz Lz; apply (Kd (S j) z Hz); lia]].
    destruct (Nat.ltb 0 k) eqn:L; [|apply ED_nil]. apply Nat.ltb_lt in L. assert (Ax : aux_ok x) by (right; apply (Kd 0 x eq_refl); lia).
    apply ED_app; [apply ED_ins; assumption|]. apply ED_app; [apply ED_down; assumption|].
    assert (Ix : PN (ins_ x)) by (apply Iok; assumption).
    assert (Ixn : ins_ x <> ins_ s0).
    { intro Q. rewrite (ins_of x (proj1 Cx)) in Q. apply (f_equal nd) in Q. cbn in Q. apply (Kd 0 x eq_refl); [lia|exact Q]. }
    apply ED_of; [apply EA_mk; [apply Dok; assumption|exact Ix|split]|apply noI_mk; exact Ixn].
    - intro Q. discriminate Q.
    - intro Q. destruct (ins_ne_down x s0 (proj1 Cx) Q). Qed.
  Lemma ED_dest : forall xs h l, Forall okn xs -> FREE h -> deeper 0 xs -> ED' (dest_store xs h l).
  Proof. intros xs h l A F K. unfold dest_store, s3_store. apply ED_app; [destruct (Nat.eqb l 3); [apply ED_nil|]|destruct (Nat.leb 2 l); [|apply ED_nil]];
    (apply ED_store_from; [exact A|left; exact F|discriminate|exact K]). Qed.
  Lemma deeper_nodes : forall h, deeper 0 (nodes h).
  Proof. intros h [|[|[|j]]] x H L; try (cbn in H; injection H as <-; cbn; lia); try lia. cbn in H. destruct j; discriminate H. Qed.
  Lemma ED_through : forall thru v0, Forall okn thru -> okn v0 -> ED' (s3_through thru v0).
  Proof. intros thru v0 A B. unfold s3_through. apply ED_flat. intros a Ha. rewrite Forall_forall in A. pose proof (A a Ha) as C.
    destruct (content_ne a (proj1 C)) as [Ai _]. destruct (content_ne v0 (proj1 B)) as [Vi Vd].
    apply ED_of; [apply EA_mk; [exact (proj2 C)|exact (proj2 B)|apply shp_of; assumption]|apply noI_mk; exact Vi]. Qed.

  Lemma nodes_fn : forall h, FREE h -> Forall fn (nodes h).
  Proof. intros h F. repeat (apply Forall_cons || apply Forall_nil); (split; [reflexivity|split; [cbn; lia|exact F]]). Qed.
  Lemma view_fn : forall c, nd c <= 2 -> FREE (nh c) -> Forall fn (view c).
  Proof. intros c D F. repeat (apply Forall_cons || apply Forall_nil); (split; [reflexivity|split; [cbn; lia|exact F]]). Qed.
  Lemma fn_okns : forall l, Forall fn l -> Forall okn l.
  Proof. intros l H. eapply Forall_impl; [|exact H]. apply fn_okn. Qed.

  Lemma ED_nearer : forall h, FREE h -> ED' (nearer h).
  Proof. intros h F. unfold nearer. set (b1 := V h 1). set (b2 := V h 2).
    assert (O1 : okn b1) by (split; [reflexivity|split; [cbn; lia|left; exact F]]).
    assert (O2 : okn b2) by (split; [reflexivity|split; [cbn; lia|left; exact F]]).
    assert (A1 : aux_ok b1) by (left; exact F). assert (A2 : aux_ok b2) by (left; exact F).
    assert (M : forall a b, PN a -> PN b -> a <> ins_ s0 -> b <> down_ s0 -> b <> ins_ s0 -> ED' (mk_edge a b)).
    { intros a b Pa Pb N1 N2 N3. apply ED_of; [apply EA_mk; [exact Pa|exact Pb|apply shp_of; assumption]|apply noI_mk; exact N3]. }
    assert (Ne : forall t d d', d <> 0 -> mkN h d t <> mkN HStat 0 d').
    { intros t d d' N Q. injection Q as _ Q _. contradiction. }
    apply ED_app. { apply M; [exact (proj2 O2)|exact (proj2 O1)| | |]; apply Ne; lia. }
    apply ED_app; [apply ED_down; assumption|]. apply ED_app; [apply ED_down; assumption|].
    apply ED_app. { apply M; [apply Dok; assumption|apply Dok; assumption| | |]; apply Ne; cbn; lia. }
    apply ED_app; [apply ED_ins; assumption|]. apply ED_app; [apply ED_ins; assumption|].
    apply ED_app. { apply M; [apply Iok; assumption|apply Iok; assumption| | |]; apply Ne; cbn; lia. }
    apply ED_app. { apply M; [exact (proj2 O1)|apply Iok; assumption| | |]; apply Ne; cbn; lia. }
    apply ED_app. { apply M; [exact (proj2 O2)|apply Iok; assumption| | |]; apply Ne; cbn; lia. }
    apply M; [exact (proj2 O2)|apply Iok; assumption| | |]; apply Ne; cbn; lia. Qed.

  Lemma ED_route : forall (A:list (nat*hid)) R st, (forall x, In x A -> FREE (snd x)) -> FREE R -> ED' (route_edges A R st).
  Proof. intros A R [s t] FA FR. unfold route_edges.
    assert (FS : FREE HStat) by (left; reflexivity).
    set (src := match s with SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
    assert (AL : forall p h, alook_ A p = Some h -> FREE h).
    { intros p h Q. unfold alook_ in Q. destruct (find _ A) as [z|] eqn:E; [|discriminate Q]. injection Q as <-.
      apply FA. exact (proj1 (find_some _ _ E)). }
    assert (Q : src = None \/ exists h f, src = Some (nodes h, f) /\ FREE h /\ f <= 2).
    { unfold src. destruct s as [p l|l|]; [destruct (alook_ A p) as [h|] eqn:E; [right; exists h, (Nat.min l 2); split; [reflexivity|]; split; [eapply AL; eauto|lia]|left; reflexivity]|left; reflexivity|right; exists HStat, 0; repeat split; auto]. }
    destruct Q as [->|(h & f & -> & Fh & Lf)]; [apply ED_nil|]. cbv zeta.
    assert (Nn : forall k, k <= 2 -> fn (nth_node (nodes h) k)).
    { intros k Hk. assert (B : Forall fn (nodes h)) by (apply nodes_fn; exact Fh). rewrite Forall_forall in B. apply B.
      apply nth_In. cbn. lia. }
    apply ED_flat. intros k Hk. apply in_seq in Hk. cbv zeta.
    assert (Y : Forall fn [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k+1) 2); nth_node (nodes h) 2]).
    { repeat (apply Forall_cons || apply Forall_nil); apply Nn; lia. }
    assert (Dy : deeper 0 [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k+1) 2); nth_node (nodes h) 2]).
    { intros j z Hz Lj. destruct j as [|[|[|j]]]; [lia| | |cbn in Hz; destruct j; discriminate Hz];
        (destruct k as [|[|[|k]]]; [| | |lia]); cbn in Hz; injection Hz as <-; cbn; lia. }
    destruct t as [p l|l|].
    - destruct (alook_ A p) as [h'|] eqn:E; [|apply ED_nil]. apply ED_dest; [apply fn_okns; exact Y|eapply AL; eauto|exact Dy].
    - destruct (Nat.eqb l 0); [apply ED_copy_fx; [exact Y|apply fn_okns, nodes_fn; exact FR]|apply ED_dest; [apply fn_okns; exact Y|exact FR|exact Dy]].
    - apply ED_copy_fx; [exact Y|]. apply fn_okns, nodes_fn. exact FS. Qed.

  Lemma ED_s10 : forall routes (A:list (nat*hid)) R, (forall x, In x A -> FREE (snd x)) -> FREE R -> ED' (s10_routes routes A R).
  Proof. intros routes A R FA FR. unfold s10_routes. assert (FS : FREE HStat) by (left; reflexivity).
    assert (O1 : okn (V R 1)) by (split; [reflexivity|split; [cbn; lia|left; exact FR]]).
    assert (O2 : okn (V R 2)) by (split; [reflexivity|split; [cbn; lia|left; exact FR]]).
    assert (A1 : aux_ok (V R 1)) by (left; exact FR). assert (A2 : aux_ok (V R 2)) by (left; exact FR).
    assert (M : forall a b, PN a -> PN b -> a <> ins_ s0 -> b <> down_ s0 -> b <> ins_ s0 -> ED' (mk_edge a b)).
    { intros a b Pa Pb N1 N2 N3. apply ED_of; [apply EA_mk; [exact Pa|exact Pb|apply shp_of; assumption]|apply noI_mk; exact N3]. }
    assert (Ne : forall h t d d', d <> 0 -> mkN h d t <> mkN HStat 0 d').
    { intros h t d d' N Q. injection Q as _ Q _. contradiction. }
    apply ED_app. { apply ED_flat. intros x Hx. pose proof (FA _ Hx) as F. unfold aux_edges.
      assert (B1 : aux_ok (V (snd x) 1)) by (left; exact F). assert (B2 : aux_ok (V (snd x) 2)) by (left; exact F).
      assert (K1 : okn (V (snd x) 1)) by (split; [reflexivity|split; [cbn; lia|left; exact F]]).
      assert (K2 : okn (V (snd x) 2)) by (split; [reflexivity|split; [cbn; lia|left; exact F]]).
      apply ED_app; [apply ED_ins; assumption|]. apply ED_app; [apply ED_down; assumption|]. apply ED_app; [apply ED_ins; assumption|apply ED_down; assumption]. }
    apply ED_app. { unfold unless_; destruct (further_ret routes); [apply ED_nil|]. apply M; [exact (proj2 O2)|exact (proj2 O1)| | |]; apply Ne; lia. }
    apply ED_app; [apply ED_down; assumption|]. apply ED_app; [apply ED_down; assumption|].
    apply ED_app. { unfold unless_; destruct (further_ret routes); [apply ED_nil|]. apply M; [apply Dok; assumption|apply Dok; assumption| | |]; apply Ne; cbn; lia. }
    apply ED_app; [apply ED_ins; assumption|]. apply ED_app; [apply ED_ins; assumption|].
    apply ED_app. { unfold unless_; destruct (further_ret routes); [apply ED_nil|]. apply M; [apply Iok; assumption|apply Iok; assumption| | |]; apply Ne; cbn; lia. }
    apply ED_app; [apply ED_nearer; exact FS|].
    apply ED_app; [|apply ED_flat; intros x _; apply ED_route; assumption].
    apply ED_flat. intros x Hx. apply ED_flat. intros y Hy.
    assert (S : forall z, In z STAT -> okn z /\ z <> down_ s0 /\ z <> ins_ s0).
    { intros z Hz. assert (B : Forall fn STAT) by (apply nodes_fn; exact FS). rewrite Forall_forall in B. pose proof (B z Hz) as F.
      split; [exact (fn_okn z F)|]. destruct (content_ne z (proj1 F)). auto. }
    destruct (S x Hx) as (Ox & _ & Xi). destruct (S y Hy) as (Oy & Yd & Yi).
    apply M; [exact (proj2 Ox)|exact (proj2 Oy)|exact Xi|exact Yd|exact Yi]. Qed.
End Edges.

(* ====================================================================================================================================
   the state of the walk
   ==================================================================================================================================== *)
Lemma alook_in : forall X (l:list (nat*X)) k x, alook_ l k = Some x -> In (k,x) l.
Proof. intros X l k x. unfold alook_. destruct (find _ l) as [z|] eqn:E; [|discriminate]. intro Q. injection Q as <-.
  apply find_some in E as [I K]. apply Nat.eqb_eq in K. destruct z. cbn in *. subst. exact I. Qed.
Lemma alook_none : forall X (l:list (nat*X)) k, (forall x, ~ In (k,x) l) -> alook_ l k = None.
Proof. intros X l k H. destruct (alook_ l k) eqn:E; [|reflexivity]. destruct (H _ (alook_in _ _ _ _ E)). Qed.

Section State.
  Variable en : env.
  Variable w0 : facts.
  Notation SG := (Sg en w0).

  Lemma blook_base : forall rs O w k, SG rs O w -> k < fnblk w0 -> blook w k = blook w0 k.
  Proof. intros rs O w k S L. destruct (g_B _ _ _ _ _ S) as (n & E & H). unfold blook. rewrite E, alook_app.
    rewrite alook_none; [reflexivity|]. intros x I. destruct (H _ _ I). lia. Qed.
  Lemma floor : forall rs O w k, SG rs O w -> pb en w0 rs w k -> e_fl en <= bs (blook w k).
  Proof. intros rs O w k S [[B|B] R].
    - destruct (g_B0 _ _ _ _ _ S k B) as [L F]. rewrite (blook_base _ _ _ _ S L). exact F.
    - destruct (g_blk _ _ _ _ _ S k B R) as (_ & _ & F & _). exact F. Qed.
  Lemma pb_lt : forall rs O w k, SG rs O w -> pb en w0 rs w k -> k < fnblk w.
  Proof. intros rs O w k S [[B|B] _]; [|lia]. destruct (g_B0 _ _ _ _ _ S k B) as [L _]. pose proof (g_cnt _ _ _ _ _ S). lia. Qed.

  (** one step that leaves the blocks alone *)
  Lemma G_app : forall rs O w w' nE nC nA nH nD, SG rs O w -> le w w' ->
    fnblk w' = fnblk w -> fblk w' = fblk w ->
    fE_ w' = fE_ w ++ nE -> eg en w0 rs w' nE ->
    fC w' = fC w ++ nC -> (forall c, In c nC -> covok en w0 rs w' c) ->
    fA w' = fA w ++ nA -> (forall j a, nth_error nA j = Some a -> accok en w0 rs w' (length (fA w) + j) a) ->
    fH w' = fH w ++ nH -> (forall h, In h nH -> holdok en w0 rs w' h) ->
    fend w' = nD ++ fend w -> (forall x, In x nD -> endok en w0 rs w' x) ->
    (forall x, In x (falt w') -> In x (falt w) \/ wayok en w0 rs w' O x) ->
    SG rs O w'.
  Proof. intros rs O w w' nE nC nA nH nD S L Bn Bb Ee Ge Ec Gc Ea Ga Eh Gh Ed Gd Gt.
    pose proof (g_cnt _ _ _ _ _ S) as (C1 & C2 & C3 & C4). pose proof L as (L1 & L2 & L3 & L4).
    constructor.
    - lia.
    - destruct (g_E _ _ _ _ _ S) as (n & E & G). exists (n ++ nE). split; [rewrite Ee, E, app_assoc; reflexivity|].
      destruct (eg_le _ _ _ _ _ _ L G) as (A & B & C). destruct Ge as (A' & B' & C'). split; [apply closed_app; assumption|split; [apply ED_app; assumption|apply ld_app; assumption]].
    - destruct (g_C _ _ _ _ _ S) as (n & E & G). exists (n ++ nC). split; [rewrite Ec, E, app_assoc; reflexivity|].
      intros c I. apply in_app_iff in I as [I|I]; [eapply covok_le; eauto|apply Gc; exact I].
    - destruct (g_A _ _ _ _ _ S) as (n & E & G). exists (n ++ nA). split; [rewrite Ea, E, app_assoc; reflexivity|].
      intros j a Hj. destruct (Nat.lt_ge_cases j (length n)) as [Q|Q].
      + rewrite nth_error_app1 in Hj by exact Q. eapply accok_le; eauto.
      + rewrite nth_error_app2 in Hj by exact Q. apply Ga in Hj. rewrite E, length_app in Hj.
        replace (length (fA w0) + length n + (j - length n)) with (length (fA w0) + j) in Hj by lia. exact Hj.
    - destruct (g_H _ _ _ _ _ S) as (n & E & G). exists (n ++ nH). split; [rewrite Eh, E, app_assoc; reflexivity|].
      intros h I. apply in_app_iff in I as [I|I]; [eapply holdok_le; [exact L|rewrite Ee; apply incl_appl, incl_refl|apply G; exact I]|apply Gh; exact I].
    - destruct (g_D _ _ _ _ _ S) as (n & E & G). exists (nD ++ n). split; [rewrite Ed, E, app_assoc; reflexivity|].
      intros x I. apply in_app_iff in I as [I|I]; [apply Gd; exact I|eapply endok_le; eauto].
    - intros x I. destruct (Gt x I) as [I'|H]; [|exact H]. eapply wayok_le; [exact L| |exact (g_T _ _ _ _ _ S x I')].
      intros k _. unfold blook. rewrite Bb. reflexivity.
    - rewrite Bn. exact (g_O _ _ _ _ _ S).
    - destruct (g_B _ _ _ _ _ S) as (n & E & G). exists n. split; [rewrite Bb; exact E|]. rewrite Bn. exact G.
    - intros k K R. rewrite Bn in K. destruct (g_blk _ _ _ _ _ S k K R) as (A & (p & P1 & P2 & P3) & F & T).
      assert (Eb : blook w' k = blook w k) by (unfold blook; rewrite Bb; reflexivity).
      unfold blkok. rewrite Eb, Bb. split; [exact A|]. split; [exists p; split; [exact P1|split; [exact P2|]]|].
      + destruct P3 as [P3|P3]; [left; eapply pb_le; eauto|right; exact P3].
      + split; [exact F|]. destruct T as [T|(T1 & T2 & T3 & T4 & T5)]; [left; exact T|right; repeat split; [lia|exact T2|lia|exact T4|exact T5]].
    - exact (g_B0 _ _ _ _ _ S).
    - exact (g_P0 _ _ _ _ _ S).
    - exact (g_fl _ _ _ _ _ S).
    - intros r I. pose proof (g_reg _ _ _ _ _ S r I). lia. Qed.
  Lemma le_refl_ : forall w, le w w. Proof. intro w. unfold le. lia. Qed.

  Variable rs : list reg.
  Variable O : list nat.
  Notation G w := (SG rs O w).

  Ltac le0 := unfold le; cbn [fpos fnf fnblk fA with_E with_C with_A with_H with_end with_bad with_alt tickw new_frame]; rewrite ?length_app; cbn [length]; lia.
  Ltac step n1 n2 n3 n4 n5 S :=
    apply (G_app rs O _ _ n1 n2 n3 n4 n5 S); [le0|reflexivity|reflexivity|cbn [fE_ with_E with_C with_A with_H with_end with_bad with_alt tickw new_frame]; rewrite ?app_nil_r; reflexivity|
      |cbn [fC with_E with_C with_A with_H with_end with_bad with_alt tickw new_frame]; rewrite ?app_nil_r; reflexivity|
      |cbn [fA with_E with_C with_A with_H with_end with_bad with_alt tickw new_frame]; rewrite ?app_nil_r; reflexivity|
      |cbn [fH with_E with_C with_A with_H with_end with_bad with_alt tickw new_frame]; rewrite ?app_nil_r; reflexivity|
      |cbn [fend with_E with_C with_A with_H with_end with_bad with_alt tickw new_frame app]; reflexivity| |try (intros ? ?; left; assumption)].
  Ltac nil := try solve [split; [apply closed_nil|split; [apply ED_nil|apply ld_nil]]]; try solve [intros [|?] ? Q; discriminate Q]; try solve [intros ? []].
  Lemma G_E : forall w e, G w -> eg en w0 rs w e -> G (with_E e w).
  Proof. intros w e S H. step e (@nil cover) (@nil access) (@nil hold) (@nil (nat*(nat*nat))) S; nil.
    eapply eg_le; [|exact H]. le0. Qed.
  Lemma G_C : forall w c, G w -> covok en w0 rs w c -> G (with_C c w).
  Proof. intros w c S H. step (@nil edge) [c] (@nil access) (@nil hold) (@nil (nat*(nat*nat))) S; nil.
    intros x [<-|[]]. eapply covok_le; [|exact H]. le0. Qed.
  Lemma G_H : forall w h, G w -> holdok en w0 rs w h -> G (with_H h w).
  Proof. intros w h S H. step (@nil edge) (@nil cover) (@nil access) [h] (@nil (nat*(nat*nat))) S; nil.
    intros x [<-|[]]. eapply holdok_le; [| |exact H]; [le0|apply incl_refl]. Qed.
  Lemma G_bad : forall w, G w -> G (with_bad w).
  Proof. intros w S. step (@nil edge) (@nil cover) (@nil access) (@nil hold) (@nil (nat*(nat*nat))) S; nil. Qed.
  Lemma G_alt : forall w ij, G w -> wayok en w0 rs w O ij -> G (with_alt ij w).
  Proof. intros w ij S H. step (@nil edge) (@nil cover) (@nil access) (@nil hold) (@nil (nat*(nat*nat))) S; nil.
    intros x [<-|I]; [right; exact H|left; exact I]. Qed.
  Lemma G_tick : forall w, G w -> G (tickw w).
  Proof. intros w S. step (@nil edge) (@nil cover) (@nil access) (@nil hold) (@nil (nat*(nat*nat))) S; nil. Qed.
  Lemma G_new : forall w, G w -> G (new_frame w).
  Proof. intros w S. step (@nil edge) (@nil cover) (@nil access) (@nil hold) (@nil (nat*(nat*nat))) S; nil. Qed.
  Lemma G_acc : forall w b p m, G w -> (dumb b \/ baseok en w0 rs w b) -> G (acc w b p m).
  Proof. intros w b p m S H. unfold acc. step (@nil edge) (@nil cover) [mkA (fpos w) b p m] (@nil hold) (@nil (nat*(nat*nat))) S; nil.
    intros [|[|j]] a Q; try discriminate Q. injection Q as <-. rewrite Nat.add_0_r.
    destruct H as [H|H]; [left; exact H|right]. cbn [abase apos].
    pose proof (g_cnt _ _ _ _ _ S) as (C1 & _ & _ & C4).
    split; [intros r I; pose proof (g_reg _ _ _ _ _ S r I); lia|]. split; [cbn [with_A fA]; rewrite length_app; cbn; lia|].
    split; [exact C1|]. split; [cbn; lia|]. split; [intros r I; pose proof (g_reg _ _ _ _ _ S r I); cbn; lia|].
    eapply baseok_le; [|exact H]. le0. Qed.

  (* ---------- the frame ---------- *)
  Record Fok (w:facts) (F:frame) : Prop := mkFok {
    fk_id : pf en w0 rs w (ffid F);
    fk_var : forall v k s, In (v,(k,s)) (fvar F) -> pb en w0 rs w k;
    fk_obj : forall o k s, In (o,(k,s)) (fobj F) -> pb en w0 rs w k;
    fk_dflt : pb en w0 rs w (fst (fdflt F));
    fk_R : forall R, fR F = Some R -> free en w0 rs w R \/ In R (e_ifc en) }.
  Lemma Fok_le : forall w w' F, le w w' -> Fok w F -> Fok w' F.
  Proof. intros w w' F L [A B C D E]. constructor.
    - eapply pf_le; eauto.
    - intros v k s H. eapply pb_le; eauto.
    - intros o k s H. eapply pb_le; eauto.
    - eapply pb_le; eauto.
    - intros R H. destruct (E R H) as [Q|Q]; [left; eapply free_le; eauto|right; exact Q]. Qed.
  Lemma born_pb : forall w F v, Fok w F -> pb en w0 rs w (fst (born_var F w v)).
  Proof. intros w F v K. unfold born_var. destruct (alook_ (fvar F) v) as [[k s]|] eqn:E; [|exact (fk_dflt _ _ K)].
    exact (fk_var _ _ K _ _ _ (alook_in _ _ _ _ E)). Qed.
  Lemma own_free : forall w F, Fok w F -> forall h, fr h = Some (ffid F) -> free en w0 rs w h.
  Proof. intros w F K h E. right. exists (ffid F). split; [exact E|exact (fk_id _ _ K)]. Qed.
  Lemma var_fn : forall w F v, Fok w F -> Forall (fn en w0 rs w) (vnodes F v).
  Proof. intros w F v K. unfold vnodes. apply nodes_fn. apply (own_free w F K). reflexivity. Qed.
  Lemma fn_V : forall w h d, d <= 2 -> free en w0 rs w h -> fn en w0 rs w (V h d).
  Proof. intros w h d D H. split; [reflexivity|split; [exact D|exact H]]. Qed.
  Lemma fn_le : forall w w' n, le w w' -> fn en w0 rs w n -> fn en w0 rs w' n.
  Proof. intros w w' n L (A & B & C). split; [exact A|split; [exact B|eapply free_le; eauto]]. Qed.
  Lemma var_base : forall w F v, Fok w F -> baseok en w0 rs w (BVar (ffid F) v).
  Proof. intros w F v K. right. left. exists (ffid F), v. split; [reflexivity|exact (fk_id _ _ K)]. Qed.

  Record rok (w:facts) (r:rplace) : Prop := mkRok {
    rk_base : baseok en w0 rs w (rbase r);
    rk_nd : ~ dumb (rbase r);
    rk_cont : fn en w0 rs w (rcont r);
    rk_thru : Forall (fn en w0 rs w) (rthru r);
    rk_born : forall bo so, rborn r = Some (bo,so) -> pb en w0 rs w bo }.
  Lemma resolve_ok : forall w F pl, Fok w F -> rok w (s4_resolve F w pl).
  Proof. intros w F pl K. induction pl as [o p|v p|c IH p]; cbn [s4_resolve].
    - destruct (isstatn o) eqn:Q; constructor; cbn [rbase rcont rthru rborn].
      + left; reflexivity.
      + intros (f & x & E & _). discriminate E.
      + apply fn_V; [lia|left; reflexivity].
      + constructor.
      + intros bo so E. discriminate E.
      + right. right. exists (ffid F), o. split; [reflexivity|exact (fk_id _ _ K)].
      + intros (f & x & E & Q'). injection E as _ E. subst x. congruence.
      + apply fn_V; [lia|apply (own_free w F K); reflexivity].
      + constructor.
      + intros bo so E. destruct (alook_ (fobj F) o) as [[k s]|] eqn:A; [|discriminate E]. injection E as <- <-.
        exact (fk_obj _ _ K _ _ _ (alook_in _ _ _ _ A)).
    - constructor; cbn [rbase rcont rthru rborn].
      + apply var_base. exact K.
      + intros (f & x & E & _). discriminate E.
      + apply fn_V; [lia|apply (own_free w F K); reflexivity].
      + constructor; [apply fn_V; [lia|apply (own_free w F K); reflexivity]|constructor].
      + intros bo so E. injection E as E. replace bo with (fst (born_var F w v)) by (rewrite E; reflexivity). apply born_pb. exact K.
    - destruct IH as [A B C D E]. constructor; cbn [rbase rcont rthru rborn]; try assumption.
      + destruct C as (_ & _ & C). apply fn_V; [lia|exact C].
      + apply Forall_app. split; [exact D|constructor; [exact C|constructor]]. Qed.

  Lemma G_reads : forall w r qs, G w -> baseok en w0 rs w r ->
    G (fold_left (fun w q => acc w r q MR) qs w) /\ le w (fold_left (fun w q => acc w r q MR) qs w) /\
    fC (fold_left (fun w q => acc w r q MR) qs w) = fC w.
  Proof. intros w r qs. revert w. induction qs as [|q t IH]; intros w S H; [split; [exact S|split; [apply le_refl_|reflexivity]]|].
    cbn [fold_left]. assert (L : le w (acc w r q MR)) by (unfold acc; le0).
    destruct (IH (acc w r q MR)) as (A & B & C); [apply G_acc; [exact S|right; exact H]|eapply baseok_le; eauto|].
    split; [exact A|]. split; [|exact C]. unfold le in *. lia. Qed.

  (** what a step gives *)
  Definition Post (w:facts) (x:frame * facts) : Prop :=
    le w (snd x) /\ incl (fC w) (fC (snd x)) /\ G (snd x) /\ Fok (snd x) (fst x).
  Lemma le_trans_ : forall a b c, le a b -> le b c -> le a c. Proof. unfold le. intros. lia. Qed.

  Lemma Fok_def : forall w F v, Fok w F -> Fok w (fr_def F v).
  Proof. intros w F v [A B C D E]. constructor; assumption. Qed.
  Lemma define_ok : forall w F v, G w -> Fok w F -> Post w (s1_define F w v).
  Proof. intros w F v S K. unfold s1_define. destruct (smem_ v (fdefd F)); unfold Post; cbn [fst snd].
    - assert (L : le w (acc w (BVar (ffid F) v) [] MW)) by (unfold acc; le0).
      split; [exact L|]. split; [apply incl_refl|]. split; [apply G_acc; [exact S|right; apply var_base; exact K]|eapply Fok_le; eauto].
    - split; [apply le_refl_|]. split; [apply incl_refl|]. split; [exact S|apply Fok_def; exact K]. Qed.

  (** [st]: the state so far; every action keeps it *)
  Definition St (w w':facts) : Prop := le w w' /\ incl (fC w) (fC w') /\ G w'.
  Lemma St0 : forall w, G w -> St w w. Proof. intros w S. split; [apply le_refl_|split; [apply incl_refl|exact S]]. Qed.
  Lemma St_step : forall w w' w'', St w w' -> (G w' -> le w' w'' /\ incl (fC w') (fC w'') /\ G w'') -> St w w''.
  Proof. intros w w' w'' (A & B & C) H. destruct (H C) as (D & E & F). split; [eapply le_trans_; eauto|]. split; [eapply incl_tran; eauto|exact F]. Qed.
  Lemma Sm_E : forall w w' e, St w w' -> eg en w0 rs w' e -> St w (with_E e w').
  Proof. intros w w' e H K. eapply St_step; [exact H|]. intro S. split; [le0|]. split; [apply incl_refl|apply G_E; assumption]. Qed.
  Lemma Sm_C : forall w w' c, St w w' -> covok en w0 rs w' c -> St w (with_C c w').
  Proof. intros w w' c H K. eapply St_step; [exact H|]. intro S. split; [le0|]. split; [apply incl_appl, incl_refl|apply G_C; assumption]. Qed.
  Lemma Sm_H : forall w w' h, St w w' -> holdok en w0 rs w' h -> St w (with_H h w').
  Proof. intros w w' h H K. eapply St_step; [exact H|]. intro S. split; [le0|]. split; [apply incl_refl|apply G_H; assumption]. Qed.
  Lemma Sm_A : forall w w' b p m, St w w' -> (dumb b \/ baseok en w0 rs w' b) -> St w (acc w' b p m).
  Proof. intros w w' b p m H K. eapply St_step; [exact H|]. intro S. split; [unfold acc; le0|]. split; [apply incl_refl|apply G_acc; assumption]. Qed.
  Lemma Sm_bad : forall w w', St w w' -> St w (with_bad w').
  Proof. intros w w' H. eapply St_step; [exact H|]. intro S. split; [le0|]. split; [apply incl_refl|apply G_bad; assumption]. Qed.
  Lemma Sm_alt : forall w w' ij, St w w' -> wayok en w0 rs w' O ij -> St w (with_alt ij w').
  Proof. intros w w' ij H K. eapply St_step; [exact H|]. intro S. split; [unfold le; cbn [with_alt fpos fnf fnblk fA]; lia|]. split; [apply incl_refl|apply G_alt; assumption]. Qed.
  Lemma Sm_tick : forall w w', St w w' -> St w (tickw w').
  Proof. intros w w' H. eapply St_step; [exact H|]. intro S. split; [le0|]. split; [apply incl_refl|apply G_tick; assumption]. Qed.
  Lemma Sm_le : forall w w' F, St w w' -> Fok w F -> Fok w' F.
  Proof. intros w w' F (L & _) K. eapply Fok_le; eauto. Qed.

  Lemma eg_of : forall w t e, eg en w0 rs w e -> eg en w0 rs w (of_value t e).
  Proof. intros w t e H. unfold of_value. destruct (carries t); [exact H|split; [apply closed_nil|split; [apply ED_nil|apply ld_nil]]]. Qed.
  Lemma eg_through : forall w thru v0, Forall (fn en w0 rs w) thru -> fn en w0 rs w v0 -> eg en w0 rs w (s3_through thru v0).
  Proof. intros w thru v0 A B. split.
    - apply through_closed. eapply Forall_impl; [|exact A]. intros n H. exact (proj1 H).
    - split; [apply ED_through; [apply fn_okns; exact A|apply fn_okn; exact B]|apply ld_through; exact (proj1 B)]. Qed.
  Lemma eg_copy : forall w xs ys, shifted xs -> shifted ys -> Forall (fn en w0 rs w) xs -> Forall (fn en w0 rs w) ys -> eg en w0 rs w (s3_copy xs ys).
  Proof. intros w xs ys S1 S2 A B. split; [apply copy_closed; assumption|split; [apply ED_copy_fx; [exact A|apply fn_okns; exact B]|apply ld_copy; apply shifted_content; assumption]]. Qed.

  (** the one way in which a value goes anywhere: [c] is a slot of the walk or of the interface *)
  Definition slot (w:facts) (c:node) : Prop :=
    content c /\ nd c <= 2 /\ (free en w0 rs w (nh c) \/ (In (nh c) (e_ifc en) /\ nd c = 0)).
  Lemma fn_slot : forall w c, fn en w0 rs w c -> slot w c.
  Proof. intros w c (A & B & C). split; [exact A|split; [exact B|left; exact C]]. Qed.
  Lemma slot_le : forall w w' c, le w w' -> slot w c -> slot w' c.
  Proof. intros w w' c L (A & B & [C|C]); (split; [exact A|split; [exact B|]]); [left; eapply free_le; eauto|right; exact C]. Qed.
  Lemma eg_put : forall w F u c, Fok w F -> slot w c -> eg en w0 rs w (put_edges (vnodes F u) c).
  Proof. intros w F u c K (C & D & H). split; [apply put_edges_closed|]. split; [|apply ld_edges_put, shifted_content, shifted_nodes]. unfold put_edges. destruct (Nat.eqb (nd c) 0) eqn:Q.
    - apply Nat.eqb_eq in Q. apply ED_copy_fx; [apply var_fn; exact K|].
      assert (Ok : forall d, d <= 2 -> (d = nd c \/ d <> 0) -> okn en w0 rs w (V (nh c) d)).
      { intros d Ld Z. split; [reflexivity|]. split; [exact Ld|]. destruct H as [H|[H _]]; [left; exact H|right; split; [exact H|left; reflexivity]]. }
      unfold view. repeat (apply Forall_cons || apply Forall_nil); apply Ok; lia.
    - apply Nat.eqb_neq in Q. apply ED_store_from; [apply fn_okns, var_fn; exact K| |exact Q|apply deeper_nodes].
      destruct H as [H|[_ H]]; [left; exact H|contradiction]. Qed.
  Lemma put_node_ok : forall w c, slot w c -> pN en w0 rs w (put_node c).
  Proof. intros w c (C & D & H). unfold put_node. destruct (Nat.eqb (nd c) 0) eqn:Q.
    - split; [exact D|]. destruct H as [H|[H _]]; [left; exact H|right; split; [exact H|left; exact C]].
    - apply Nat.eqb_neq in Q. rewrite (ins_of c C). split; [exact D|]. destruct H as [H|[_ H]]; [left; exact H|contradiction]. Qed.
  Lemma var_ndumb : forall f v, ~ dumb (BVar f v).
  Proof. intros f v (g & o & E & _). discriminate E. Qed.

  Lemma decay_ok : forall w w' F u d n b, St w w' -> Fok w F -> pN en w0 rs w n -> pb en w0 rs w b ->
    (carries d = true -> ng n = TV \/ (nd n <> 0 /\ In (n, at_tag TV n) (fE_ w'))) -> St w (s1_decay F w' u d n b).
  Proof. intros w w' F u d n b H K N B Ld. unfold s1_decay.
    destruct (vtype F u) as [[| |k s]|]; try exact H. destruct k; try exact H; (destruct d as [[| |k2 s2]|]; try exact H);
    pose proof (Sm_le _ _ _ H K) as K'; cbv zeta; destruct H as (L & I & S);
    destruct k2; try (split; [exact L|split; assumption]).
    all: unfold s4_hold; apply Sm_H.
    all: try (apply Sm_A; [split; [exact L|split; assumption]|right; apply var_base; exact K']).
    all: assert (L2 : forall m, le w (acc w' (BVar (ffid F) u) [star] m)) by (intro m; eapply le_trans_; [exact L|unfold acc; le0]).
    all: pose proof (g_cnt _ _ _ _ _ S) as (Cn & _);
      split; [|split; [|split; [|split; [|split; [|split; [|split; [exact Cn|split; [cbn; lia|]]]]]]]]; cbn [hblk hnode hbase hborn hpos].
    all: try (intros r0 I0; pose proof (g_reg _ _ _ _ _ S r0 I0); cbn; lia).
    all: try (cbn [acc with_A fE_]; apply Ld; unfold carries, managed; reflexivity).
    all: try (eapply pb_le; eauto; fail). all: try (eapply pN_le; eauto; fail). all: try apply var_ndumb.
    all: try (eapply baseok_le; [apply L2|apply var_base; exact K]).
    all: intros bo so Q; injection Q as Q; replace bo with (fst (born_var F w' u)) by (rewrite Q; reflexivity);
      eapply pb_le; [|exact (born_pb _ _ u K')]; unfold acc; le0. Qed.
  Lemma put_ok : forall w w' F u d c b, St w w' -> Fok w F -> slot w c -> pb en w0 rs w b -> St w (s3_put F w' u d c b).
  Proof. intros w w' F u d c b H K C B. unfold s3_put. apply decay_ok; [|exact K|apply put_node_ok; exact C|exact B|].
    { apply Sm_E; [exact H|]. apply eg_of. apply eg_put; [eapply Sm_le; eauto|]. destruct H as (L & _). eapply slot_le; eauto. }
    intro Cy. destruct C as (Cc & Dc & _). unfold put_node. destruct (Nat.eqb (nd c) 0) eqn:Q; [left; exact Cc|right].
    apply Nat.eqb_neq in Q. rewrite (ins_of c Cc). split; [exact Q|]. cbn [at_tag nh nd ng with_E fE_]. apply in_app_iff. right.
    unfold of_value. rewrite Cy. unfold put_edges. apply Nat.eqb_neq in Q. rewrite Q.
    unfold s3_store, vnodes, nodes. cbn [store_from]. apply in_app_iff. left.
    replace (Nat.min (nd c + 0) 2) with (nd c) by lia. destruct c as [hc dc gc]. unfold content in Cc. cbn in Cc. subst gc. cbn [nh nd V].
    left. reflexivity. Qed.
  Lemma moveread_ok : forall w w' F v d, St w w' -> Fok w F -> St w (s9_moveread F w' v d).
  Proof. intros w w' F v d H K. unfold s9_moveread. apply Sm_A; [exact H|right; apply var_base; eapply Sm_le; eauto]. Qed.

  Lemma var0 : forall w F v, Fok w F -> fn en w0 rs w (V (vhid F v) 0).
  Proof. intros w F v K. apply fn_V; [lia|apply (own_free w F K); reflexivity]. Qed.
  Lemma hold_then : forall w w' r p (ex:kd) n b born own, St w w' -> fn en w0 rs w' n -> pb en w0 rs w' b ->
    baseok en w0 rs w' r -> ~ dumb r -> (forall bo so, born = Some (bo,so) -> pb en w0 rs w' bo) -> St w (s4_hold w' r p ex n b born own).
  Proof. intros w w' r p ex n b born own H N B R D Bo. unfold s4_hold. apply Sm_H; [exact H|].
    split; [exact B|]. split; [split; [exact (proj1 (proj2 N))|left; exact (proj2 (proj2 N))]|]. split; [exact R|]. split; [exact D|].
    split; [exact Bo|]. split; [left; exact (proj1 N)|]. destruct H as (_ & _ & S). pose proof (g_cnt _ _ _ _ _ S) as (Cn & _).
    cbn [hpos]. split; [exact Cn|]. split; [lia|]. intros r0 I0. pose proof (g_reg _ _ _ _ _ S r0 I0). lia. Qed.

  (* ---------- the statements that are no calls ---------- *)
  Lemma Post_of : forall w w' F, St w w' -> Fok w F -> Post w (F, w').
  Proof. intros w w' F H K. pose proof (Sm_le _ _ _ H K). destruct H as (A & B & C). split; [exact A|split; [exact B|split; [exact C|exact H0]]]. Qed.
  Lemma St_post : forall w w' x, St w w' -> Post w' x -> Post w x.
  Proof. intros w w' x (A & B & _) (C & D & E & F). split; [eapply le_trans_; eauto|]. split; [eapply incl_tran; eauto|split; assumption]. Qed.
  Lemma define_then : forall w w' F v, St w w' -> Fok w F -> Post w (s1_define F w' v).
  Proof. intros w w' F v H K. eapply St_post; [exact H|]. apply define_ok; [exact (proj2 (proj2 H))|eapply Sm_le; eauto]. Qed.

  Lemma sref_ok : forall v (k0:kd) pl b F w, G w -> Fok w F -> pb en w0 rs w b ->
    Post w (let r := s4_resolve F w pl in
      let ex := kx k0 in
      let w := if ex && base_eqb (rbase r) BStat then with_bad w else w in
      let own := nacc w in
      let w := acc w (rbase r) (rpath r) (md_of k0) in
      let '(F, w) := s1_define F w v in
      let w := with_E (s3_through (rthru r) (V (vhid F v) 0)) w in
      let w := with_E (s3_copy (behind pl (rcont r)) [V (vhid F v) 1; V (vhid F v) 2; V (vhid F v) 2]) w in let w := with_E (at_static pl (vnodes F v)) w in
      (F, s4_hold w (rbase r) (rpath r) k0 (V (vhid F v) 0) b (rborn r) own)).
  Proof. intros v k0 pl b F w S K B. pose proof (St0 w S) as H0. cbv zeta.
    pose proof (resolve_ok w F pl K) as R. set (r := s4_resolve F w pl) in *. set (ex := kx k0).
    set (w1 := if ex && base_eqb (rbase r) BStat then with_bad w else w).
    assert (H1 : St w w1) by (unfold w1; destruct (ex && base_eqb (rbase r) BStat); [apply Sm_bad; exact H0|exact H0]).
    clearbody w1. set (w2 := acc w1 (rbase r) (rpath r) (md_of k0)).
    assert (H2 : St w w2) by (apply Sm_A; [exact H1|right; eapply baseok_le; [exact (proj1 H1)|exact (rk_base _ _ R)]]).
    set (w3 := w2). assert (H3 : St w w3) by exact H2.
    clearbody w3. destruct (define_then w w3 F v H3 K) as (L4 & I4 & S4 & K4). destruct (s1_define F w3 v) as [F4 w4]; cbn [fst snd] in *.
    assert (H4 : St w w4) by (split; [exact L4|split; assumption]).
    assert (Cn : fn en w0 rs w4 (rcont r)) by (eapply fn_le; [exact L4|exact (rk_cont _ _ R)]).
    assert (Th : Forall (fn en w0 rs w4) (rthru r)) by (eapply Forall_impl; [|exact (rk_thru _ _ R)]; intros a; apply fn_le; exact L4).
    apply (St_post _ _ _ H4).
    assert (B4 : pb en w0 rs w4 b) by (eapply pb_le; [exact L4|exact B]).
    apply Post_of; [|exact K4].
    apply hold_then; [|apply (var0 w4 F4 v K4)|exact B4|eapply baseok_le; [exact L4|exact (rk_base _ _ R)]|exact (rk_nd _ _ R)
            |intros bo so Q; eapply pb_le; [exact L4|exact (rk_born _ _ R bo so Q)]].
    apply Sm_E; [apply Sm_E; [apply Sm_E; [apply St0; exact S4|apply eg_through; [exact Th|apply (var0 w4 F4 v K4)]]|]|].
    2: { unfold at_static. destruct (static_op pl).
         2: { split; [|split]; [|split|]; repeat intro; try match goal with H : In _ [] |- _ => destruct H end. }
         apply eg_copy; [apply shifted_nodes|apply shifted_nodes| |apply var_fn; apply (Fok_le w4); [unfold le; cbn; lia|exact K4]].
         apply nodes_fn. left. reflexivity. }
    unfold behind. destruct (plain_op pl).
    { change (s3_copy [] [V (vhid F v) 1; V (vhid F v) 2; V (vhid F v) 2]) with (s3_copy (@nil node) []).
      cbn [s3_copy combine flat_map]. split; [|split]; [|split|]; repeat intro; try match goal with H : In _ [] |- _ => destruct H end. }
    apply eg_copy; [apply shifted_view|apply shifted_ref|apply view_fn; [exact (proj1 (proj2 Cn))|exact (proj2 (proj2 Cn))]|].
    repeat (apply Forall_cons || apply Forall_nil); (apply (fn_le w4); [unfold le; cbn; lia|apply fn_V; [lia|apply (own_free w4 F4 K4); reflexivity]]). Qed.

  Lemma now_out : forall w, G w -> outP rs (fpos w).
  Proof. intros w S r I. pose proof (g_reg _ _ _ _ _ S r I). lia. Qed.
  Lemma Sm_leave : forall w w' F l, St w w' -> Fok w F -> fpos w' = fpos w -> St w (with_alt (Leave (fpos w) (ffid F) l) w').
  Proof. intros w w' F l H K E. apply Sm_alt; [exact H|]. pose proof H as (L & _ & S). pose proof (g_cnt _ _ _ _ _ S). rewrite <- E.
    repeat split; try lia; [apply now_out; exact S|exact (fk_id _ _ (Fok_le _ _ _ L K))]. Qed.
  Lemma decay_pos : forall F w u d n b, fpos (s1_decay F w u d n b) = fpos w.
  Proof. intros. unfold s1_decay. destruct (vtype F u) as [[| |[] ?]|]; try reflexivity; destruct d as [[| |[] ?]|]; reflexivity. Qed.
  Lemma ret_one_pos : forall F b w iv, fpos (ret_one F b w iv) = fpos w.
  Proof. intros. unfold ret_one. cbv zeta. destruct (fR F); [|reflexivity]. unfold s3_put. rewrite decay_pos. reflexivity. Qed.
  Lemma leaf_ok : forall dt (c:caller) st rest b F w, (match st with SCall _ _ _ => False | _ => True end) ->
    G w -> Fok w F -> pb en w0 rs w b -> Post w (s_leaf dt c st rest b F w).
  Proof. intros dt c st rest b F w Nc S K B. pose proof (St0 w S) as H0.
    destruct st as [v t|pl|pl|v k pl|v u|v pl|pl u|u|v|v|v u|v s|v k r|md pl|x y|x|x|vs|v g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|u|v t|xl xb|xe];
      cbn [s_leaf]; try (apply Post_of; [apply Sm_bad; exact H0|exact K]); try contradiction.
    - (* SObj *)
      assert (H1 : St w (note_obj F w v b rest)).
      { unfold note_obj. cbv zeta.
        assert (H0x : St w (with_alt (Born (ffid F) v b (fpos w)) (if gets_out rest then w else with_alt (stay_mark (b, fpos w)) w)))
          by (apply Sm_alt; [destruct (gets_out rest); [exact H0|apply Sm_alt; [exact H0|exact Logic.I]]|exact Logic.I]).
        destruct (existsb (kills_o v) rest); [exact H0x|]. apply Sm_C; [exact H0x|].
        split; [cbn [clo]; exact (floor _ _ _ _ S B)|]. split; [exists (ffid F); split; [reflexivity|]|].
        - eapply pf_le; [exact (proj1 H0x)|exact (fk_id _ _ K)].
        - cbn [chi_blk]. eapply pb_le; [exact (proj1 H0x)|exact B]. }
      destruct (Post_of _ _ F H1 K) as (A1 & A2 & A3 & A4). split; [exact A1|split; [exact A2|split; [exact A3|]]].
      cbn [fst snd] in *. destruct A4 as [P1 P2 P3 P4 P5]. constructor; try assumption.
      cbn [fr_obj fobj]. intros o k s [Q|Q]; [|exact (P3 o k s Q)]. injection Q as <- <- <-. apply (pb_le _ _ _ w); [exact (proj1 H1)|exact B].
    - (* SSetk *)
      apply Post_of; [|exact K]. apply Sm_A; [exact H0|right; exact (rk_base _ _ (resolve_ok _ _ pl K))].
    - apply Post_of; [|exact K]. apply Sm_A; [exact H0|right; exact (rk_base _ _ (resolve_ok _ _ pl K))].
    - (* SRef *)
      assert (Raw : Post w (s1_define F (s7_read_through F w pl) v)).
      { apply define_then; [|exact K]. unfold s7_read_through. pose proof (resolve_ok _ _ pl K) as R.
        destruct (G_reads w (rbase (s4_resolve F w pl)) (through_reads [] (rpath (s4_resolve F w pl))) S (rk_base _ _ R)) as (A & L & C).
        split; [exact L|split; [rewrite C; apply incl_refl|exact A]]. }
      destruct k; [exact (sref_ok v KX pl b F w S K B)|exact (sref_ok v KM pl b F w S K B)
        |exact (sref_ok v KS pl b F w S K B)|exact Raw|exact (sref_ok v KN pl b F w S K B)].
    - (* SCopy *)
      pose proof (moveread_ok _ _ _ u (vtype F v) H0 K) as H1. set (w1 := s9_moveread F w u (vtype F v)) in *.
      destruct (define_then w w1 F v H1 K) as (L & I & S2 & K2). destruct (s1_define F w1 v) as [F2 w2]; cbn [fst snd] in *.
      assert (H2 : St w w2) by (split; [exact L|split; assumption]).
      apply (St_post _ _ _ H2). apply Post_of; [|exact K2].
      apply put_ok; [apply St0; exact S2|exact K2|apply fn_slot, (var0 w2 F2 v K2)|eapply pb_le; [exact L|exact B]].
    - (* SLoad *)
      cbv zeta. pose proof (resolve_ok w F pl K) as R. set (r := s4_resolve F w pl) in *.
      match goal with |- context [acc ?u (rbase r) (rpath r) ?m] => set (w1 := acc u (rbase r) (rpath r) m) end.
      assert (H1 : St w w1).
      { unfold w1. match goal with |- context [if ?c then with_bad w else w] => destruct c end.
        - apply Sm_A; [apply Sm_bad; exact H0|right; exact (rk_base _ _ R)].
        - apply Sm_A; [exact H0|right; exact (rk_base _ _ R)]. }
      clearbody w1.
      destruct (define_then w w1 F v H1 K) as (L & I & S2 & K2). destruct (s1_define F w1 v) as [F2 w2]; cbn [fst snd] in *.
      assert (H2 : St w w2) by (split; [exact L|split; assumption]). apply (St_post _ _ _ H2).
      assert (B2 : pb en w0 rs w2 b) by (eapply pb_le; [exact L|exact B]).
      assert (Cn : fn en w0 rs w2 (rcont r)) by (eapply fn_le; [exact L|exact (rk_cont _ _ R)]).
      assert (Th : Forall (fn en w0 rs w2) (rthru r)) by (eapply Forall_impl; [|exact (rk_thru _ _ R)]; intros a; apply fn_le; exact L).
      match goal with |- context [with_E (of_value ?t (s3_copy ?xs ?ys)) w2] => set (w3 := with_E (of_value t (s3_copy xs ys)) w2) end.
      assert (H3 : St w2 w3).
      { apply Sm_E; [apply St0; exact S2|]. apply eg_of. apply eg_copy; [apply shifted_view|apply shifted_nodes| |apply var_fn; exact K2].
        apply view_fn; [exact (proj1 (proj2 Cn))|exact (proj2 (proj2 Cn))]. }
      match goal with |- context [if ?t then _ else (F2, w3)] => destruct t end; [|apply Post_of; assumption].
      apply Post_of; [|exact K2].
      assert (L3 : le w2 w3) by exact (proj1 H3).
      apply hold_then.
      + apply Sm_A; [apply Sm_E; [exact H3|apply eg_through; [eapply Forall_impl; [|exact Th]; intros a; apply fn_le; exact L3|eapply fn_le; [exact L3|apply (var0 w2 F2 v K2)]]]|].
        right. eapply baseok_le; [|exact (rk_base _ _ R)]. clear - L L3; unfold le in *; cbn [fpos fnf fnblk fA acc with_E with_A]; rewrite ?length_app; cbn [length]; lia.
      + apply (fn_le w2); [|apply (var0 w2 F2 v K2)]. clear - L3; unfold le in *; cbn [fpos fnf fnblk fA acc with_E with_A]; rewrite ?length_app; cbn [length]; lia.
      + exact B2.
      + eapply baseok_le; [|exact (rk_base _ _ R)]. clear - L L3; unfold le in *; cbn [fpos fnf fnblk fA acc with_E with_A]; rewrite ?length_app; cbn [length]; lia.
      + exact (rk_nd _ _ R).
      + intros bo so Q. eapply pb_le; [|exact (rk_born _ _ R bo so Q)]. clear - L L3; unfold le in *; cbn [fpos fnf fnblk fA acc with_E with_A]; rewrite ?length_app; cbn [length]; lia.
    - (* SStore *)
      cbv zeta. pose proof (moveread_ok _ _ _ u (place_ty (fty F) pl) H0 K) as H1. set (w1 := s9_moveread F w u (place_ty (fty F) pl)) in *.
      rewrite (resolve_w F w1 w). pose proof (resolve_ok w F pl K) as R. set (r := s4_resolve F w pl) in *.
      assert (H2 : St w (acc w1 (rbase r) (rpath r) MW)) by (apply Sm_A; [exact H1|right; eapply baseok_le; [exact (proj1 H1)|exact (rk_base _ _ R)]]).
      set (w2 := acc w1 (rbase r) (rpath r) MW) in *.
      apply Post_of; [|exact K]. apply put_ok; [exact H2|exact K| |exact B].
      apply fn_slot. exact (rk_cont _ _ R).
    - (* SGst *)
      cbv zeta. pose proof (moveread_ok _ _ _ u (Some global_ty) H0 K) as H1. set (w1 := s9_moveread F w u (Some global_ty)) in *.
      assert (H2 : St w (acc w1 BStat [] MW)) by (apply Sm_A; [exact H1|right; left; reflexivity]).
      apply Post_of; [|exact K]. apply put_ok; [exact H2|exact K|apply fn_slot, fn_V; [lia|left; reflexivity]|exact B].
    - (* SGld *)
      cbv zeta. assert (H1 : St w (acc w BStat [] MR)) by (apply Sm_A; [exact H0|right; left; reflexivity]).
      destruct (define_then w _ F v H1 K) as (L & I & S2 & K2). destruct (s1_define F (acc w BStat [] MR) v) as [F2 w2]; cbn [fst snd] in *.
      assert (H2 : St w w2) by (split; [exact L|split; assumption]). apply (St_post _ _ _ H2). apply Post_of; [|exact K2].
      apply Sm_E; [apply St0; exact S2|]. apply eg_copy; [apply shifted_nodes|apply shifted_nodes|apply nodes_fn; left; reflexivity|apply var_fn; exact K2].
    - apply define_then; assumption.
    - apply define_then; [apply Sm_A; [assumption|right; apply var_base; eapply Sm_le; eauto]|exact K].
    - apply define_then; assumption.
    - apply define_then; assumption.
    - (* SAcc *) cbv zeta. pose proof (resolve_ok w F pl K) as R. set (r := s4_resolve F w pl) in *.
      apply Post_of; [|exact K]. apply Sm_A.
      + destruct md; try exact H0. destruct (base_eqb (rbase r) BStat); [apply Sm_bad; exact H0|exact H0].
      + right. destruct md; try exact (rk_base _ _ R). destruct (base_eqb (rbase r) BStat); exact (rk_base _ _ R).
    - (* SRet *)
      apply Post_of; [|exact K]. apply (Sm_leave w _ F None); [|exact K|clear; generalize (enum vs); intro l; revert w; induction l as [|iv l IH]; intro w; [reflexivity|cbn [fold_left]; rewrite IH; apply ret_one_pos]].
      apply (rets_inv (St w) F b); [|exact H0]. intros w3 iv H3. unfold ret_one. cbv zeta.
      pose proof (moveread_ok _ _ _ (snd iv) (ret_ty (fret F) (fst iv)) H3 K) as H1.
      destruct (fR F) as [R|] eqn:E; [|exact H1].
      apply put_ok; [exact H1|exact K| |exact B].
      split; [reflexivity|]. split; [cbn; lia|]. destruct (fk_R _ _ K R E) as [Q|Q]; [left; exact Q|right; split; [exact Q|reflexivity]].
    - (* SRSet *) apply Post_of; assumption.
    - (* SRPut *) apply Post_of; [apply moveread_ok; assumption|exact K].
    - (* SRTake *) apply define_then; assumption.
    - (* SKill *) apply Post_of; [|exact K]. unfold end_obj. destruct (alook_ (fobj F) u) as [[bo so]|]; [|exact H0]. destruct (Nat.eqb bo b); [|apply Sm_bad; exact H0].
      cbv zeta. assert (H1 : St w (acc w (BObj (ffid F) u) [] MV)).
      { apply Sm_A; [exact H0|]. right. right. right. exists (ffid F), u. split; [reflexivity|exact (fk_id _ _ K)]. }
      match goal with |- St w (if _ then with_bad ?a else _) => assert (H2 : St w a) end.
      { apply Sm_alt; [|exact Logic.I]. apply Sm_C; [exact H1|]. split; [cbn [clo]; exact (floor _ _ _ _ S B)|]. split; [exists (ffid F); split; [reflexivity|]|cbn; lia].
        eapply pf_le; [exact (proj1 H1)|exact (fk_id _ _ K)]. }
      destruct (existsb (fun s => names s u) rest); [apply Sm_bad|]; exact H2.
    - (* SExit *) apply Post_of; [|exact K]. destruct (Nat.eqb xe never_lab); [|apply (Sm_leave w w F (Some xe) H0 K eq_refl)].
      apply Sm_alt; [exact H0|]. pose proof (g_cnt _ _ _ _ _ S). repeat split; try lia. apply now_out. exact S. Qed.
End State.
End WithTable.

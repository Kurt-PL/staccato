(** PathLemma.v -- the path lemma of (7),(8),(11): a path of the unfolded relation is carried by K, the relation of the calls judged by signature
    (with the auxiliary nodes of depth 0 of immortal storage).  Nothing here looks into a function that makes edges. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule DepthClosure.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".

Definition s0 : node := V HStat 0.
(** the two auxiliary nodes that the route test does not look at *)
Definition aux0 (x:node) : Prop := x = ins_ s0 \/ x = down_ s0.
Lemma aux0_dec : forall x, aux0 x \/ ~ aux0 x.
Proof. intro x. unfold aux0. destruct (node_eqb x (ins_ s0)) eqn:A; [apply node_eqb_spec in A; auto|].
  destruct (node_eqb x (down_ s0)) eqn:B; [apply node_eqb_spec in B; auto|].
  right. intros [H|H]; apply node_eqb_spec in H; congruence. Qed.
Lemma s0_plain : ~ aux0 s0. Proof. intros [H|H]; discriminate H. Qed.

(** what the edges of one judgement satisfy *)
Record good (X:list edge) : Prop := mkGood {
  gd_closed : closed X;
  gd_out_i : forall a b, In (a,b) X -> a = ins_ s0 -> b = s0 \/ b = down_ s0;
  gd_in_d : forall a b, In (a,b) X -> b = down_ s0 -> a = ins_ s0;
  gd_in_i : forall a b, In (a,b) X -> b = ins_ s0 -> In (ins_ s0, s0) X }.

Lemma dep_first : forall X a b, depends X a b -> a = b \/ (exists c, In (a,c) X) /\ (exists c, In (c,b) X).
Proof. intros X a b H. induction H as [x y H| |x y z _ H1 _ H2].
  - right. split; eexists; exact H.
  - left. reflexivity.
  - destruct H1 as [<-|[F1 L1]]; [exact H2|]. destruct H2 as [<-|[F2 L2]]; [right; split; assumption|right; split; assumption]. Qed.
Lemma dep_edge : forall X a b, In (a,b) X -> depends X a b. Proof. intros. apply rt_step. assumption. Qed.
Lemma dep_trans : forall X a b c, depends X a b -> depends X b c -> depends X a c. Proof. intros. eapply rt_trans; eassumption. Qed.

(** a path that enters an auxiliary node from outside passes the immortal content *)
Lemma into_aux : forall X, good X -> forall a b, depends X a b -> ~ aux0 a -> aux0 b -> depends X a s0.
Proof. intros X G a b H Na. apply clos_rt_rtn1 in H. induction H as [|b c S H IH]; intro Ab; [contradiction|].
  apply clos_rtn1_rt in H. destruct Ab as [E|E].
  - apply (@dep_trans X a b s0 H), (@dep_trans X b c s0); [apply dep_edge; exact S|]. rewrite E. apply dep_edge. exact (@gd_in_i _ G _ _ S E).
  - apply IH. left. exact (@gd_in_d _ G _ _ S E). Qed.

Unset Implicit Arguments.
Section WithTable.
Context {TB:Table}.
Section Sides.
  Variable T : Type.
  Variable L : list T.
  Variable Ec : list edge.                          (* what the unfolding and K share *)
  Variables (Es Gm : T -> list edge).               (* a placed callee: its edges; the edges of its routes *)
  Variable inth : T -> hid -> Prop.                 (* the holders that are its own *)
  Let int (x:T) (a:node) : Prop := inth x (nh a).
  Variable vis : T -> node -> Prop.                 (* its interface, the nodes that (11) looks at *)
  Variables (E K : list edge).                      (* the unfolding; K *)
  Hypothesis E_in : forall e, In e E -> In e Ec \/ exists x, In x L /\ In e (Es x).
  Hypothesis K_c : forall e, In e Ec -> In e K.
  Hypothesis K_g : forall x e, In x L -> In e (Gm x) -> In e K.
  Hypothesis good_c : good Ec.
  Hypothesis good_s : forall x, In x L -> good (Es x).
  Hypothesis c_out : forall a b x, In (a,b) Ec -> In x L -> ~ int x a /\ ~ int x b.
  Hypothesis s_sup : forall x a b, In x L -> In (a,b) (Es x) -> (int x a \/ vis x a \/ aux0 a) /\ (int x b \/ vis x b \/ aux0 b).
  Hypothesis int_one : forall x y a, In x L -> In y L -> int x a -> int y a -> x = y.
  Hypothesis vis_out : forall x y a, In x L -> In y L -> vis x a -> ~ int y a.
  Hypothesis flows : forall x u w, In x L -> vis x u -> vis x w -> depends (Es x) u w -> depends (Gm x) u w.
  Hypothesis link : forall x, In x L -> depends K s0 (down_ (V HStat 1)).
  Hypothesis s0_out : forall x, In x L -> ~ int x s0.
  Hypothesis d1_out : forall x, In x L -> ~ int x (down_ (V HStat 1)).

  Definition ext (a:node) : Prop := forall x, In x L -> ~ int x a.
  (** reached from [q]: a caller node, by K; a callee's own node, by the callee from an interface node that K reaches *)
  Definition Inv (q a:node) : Prop :=
    (ext a /\ depends K q a) \/ (exists x u, In x L /\ int x a /\ vis x u /\ depends K q u /\ depends (Es x) u a).
  Variable s : node.
  Hypothesis s_ext : ext s.
  Hypothesis s_plain : ~ aux0 s.

  (** a [down] node that K may not reach: its content and next level K reaches from [s], [s] reaches the immortal content and that the content of
      the node *)
  Definition J (a:node) : Prop :=
    (aux0 a /\ Inv s s0) \/ (~ aux0 a /\ (Inv s a \/ exists m, a = down_ m /\ content m /\ Inv s m /\ Inv s (up a) /\ Inv s s0 /\ Inv s0 m)).
  Definition side (X:list edge) : Prop := X = Ec \/ exists x, In x L /\ X = Es x.
  Lemma side_good : forall X, side X -> good X.
  Proof. intros X [->|(x & Hx & ->)]; [exact good_c|exact (good_s x Hx)]. Qed.

  Lemma walk_side : forall q X a b, side X -> Inv q a -> depends X a b -> ~ aux0 a -> ~ aux0 b -> Inv q b.
  Proof. intros q X a b SX Ia H Na Nb. destruct (dep_first H) as [<-|[(c & F) (d & La)]]; [exact Ia|].
    destruct SX as [->|(x & Hx & ->)].
    - left. assert (Ea : ext a) by (intros y Hy; exact (proj1 (c_out _ _ _ F Hy))).
      split; [intros y Hy; exact (proj2 (c_out _ _ _ La Hy))|].
      destruct Ia as [[_ Ka]|(y & u & Hy & Iy & _)]; [|destruct (Ea y Hy Iy)].
      apply (dep_trans Ka). clear - H K_c. induction H; [apply dep_edge, K_c; assumption|apply rt_refl|eapply rt_trans; eassumption].
    - assert (A : exists u, vis x u /\ depends K q u /\ depends (Es x) u a).
      { destruct (proj1 (s_sup x a c Hx F)) as [I|[W|Ax]]; [| |contradiction].
        - destruct Ia as [[Ea _]|(y & u & Hy & Iy & Vu & Ku & Du)]; [destruct (Ea x Hx I)|].
          assert (y = x) by (eapply int_one; eassumption). subst y. exists u. auto.
        - destruct Ia as [[_ Ka]|(y & u & Hy & Iy & _)]; [|destruct (vis_out x y a Hx Hy W Iy)].
          exists a. split; [exact W|]. split; [exact Ka|apply rt_refl]. }
      destruct A as (u & Vu & Ku & Du). pose proof (dep_trans Du H) as Dub.
      destruct (proj2 (s_sup x d b Hx La)) as [I|[W|Ax]]; [| |contradiction].
      + right. exists x, u. auto.
      + left. split; [intros y Hy; exact (vis_out x y b Hx Hy W)|]. apply (dep_trans Ku).
        assert (M : forall p p', depends (Gm x) p p' -> depends K p p').
        { intros p p' D. induction D; [apply dep_edge; eapply K_g; eassumption|apply rt_refl|eapply rt_trans; eassumption]. }
        apply M. apply flows; assumption. Qed.

  Lemma walk_to : forall X a b, side X -> Inv s a -> depends X a b -> ~ aux0 a -> J b.
  Proof. intros X a b SX Ia H Na. destruct (aux0_dec b) as [Ab|Nb].
    - left. split; [exact Ab|]. apply (@walk_side s X a s0 SX Ia); [|exact Na|exact s0_plain]. exact (into_aux (side_good X SX) H Na Ab).
    - right. split; [exact Nb|]. left. exact (@walk_side s X a b SX Ia H Na Nb). Qed.

  Lemma step_edge : forall X a b, side X -> In (a,b) X -> (exists x, In x L) -> J a -> J b.
  Proof. intros X a b SX S (x0 & Hx0) Ja. pose proof (side_good X SX) as G.
    assert (Down : forall y, content y -> a = down_ y -> (y <> s0 -> Inv s y) -> (y = s0 -> Inv s s0) -> Inv s (up a) \/ y = s0 ->
      Inv s s0 -> Inv s0 y -> J b).
    { intros y Cy Ea Iy I0 Iu Is0 Iy0.
      assert (O : owes X a b) by (apply (@gd_closed _ G _ _ S); rewrite Ea; reflexivity).
      assert (Ya : at_tag TV a = y). { rewrite Ea. destruct y as [h d g]. unfold content in Cy. cbn in Cy. subst g. reflexivity. }
      assert (Iyy : Inv s y). { destruct (node_eqb y s0) eqn:Q; [apply node_eqb_spec in Q; rewrite Q; apply I0; exact Q|].
        apply Iy. intro C. apply node_eqb_spec in C. congruence. }
      assert (Py : ~ aux0 y). { intros [C|C]; rewrite C in Cy; discriminate Cy. }
      assert (Iup : Inv s (up a)).
      { destruct Iu as [I|Q]; [exact I|]. rewrite Ea, Q. left. split; [intros x Hx; exact (d1_out x Hx)|].
        destruct (I0 Q) as [[_ K0]|(z & u & Hz & Iz & _)]; [|destruct (s0_out z Hz Iz)].
        exact (dep_trans K0 (link x0 Hx0)). }
      assert (Nu : ~ aux0 (up a)).
      { rewrite Ea. intros [C|C]; destruct y as [h d g]; cbn in C; injection C; intros; try discriminate; unfold s0, V in *; destruct d; discriminate. }
      unfold owes in O. destruct (ng b) eqn:Gb.
      - rewrite O, Ya. right. split; [exact Py|left; exact Iyy].
      - exact (@walk_to X (up a) b SX Iup O Nu).
      - rewrite Ya in O. destruct O as [O1 O2]. set (z := at_tag TV b) in *.
        assert (Eb : b = down_ z). { unfold z. destruct b as [h d g]. cbn in Gb. subst g. reflexivity. }
        assert (Cz : content z) by reflexivity.
        assert (Pz : ~ aux0 z). { intros [C|C]; rewrite C in Cz; discriminate Cz. }
        pose proof (@walk_side s X y z SX Iyy O1 Py Pz) as Iz.
        pose proof (@walk_side s0 X y z SX Iy0 O1 Py Pz) as Iz0.
        destruct (aux0_dec b) as [Ab|Nb].
        + left. split; [exact Ab|]. assert (z = s0) as <-; [|exact Iz].
          destruct Ab as [C|C]; rewrite Eb in C; [discriminate C|]. destruct z as [h d g]. unfold down_, s0, V in C. cbn in C.
          injection C as -> ->. unfold content in Cz. cbn in Cz. subst g. reflexivity.
        + right. split; [exact Nb|]. right. exists z. split; [exact Eb|]. split; [exact Cz|]. split; [exact Iz|].
          split; [|split; [exact Is0|exact Iz0]].
          apply (@walk_side s X (up a) (up b) SX Iup O2 Nu).
          intros [C|C]; rewrite Eb in C; destruct b as [h d g]; unfold up, down_, ins_, s0, V in C; cbn in C;
            injection C; intros; destruct d; cbn in *; discriminate. }
    destruct Ja as [[Aa I0]|[Na [Ia|(m & Ea & Cm & Im & Iu & Is0 & Im0)]]].
    - destruct Aa as [Ea|Ea].
      + destruct (@gd_out_i _ G _ _ S Ea) as [-> | ->].
        * right. split; [exact s0_plain|left; exact I0].
        * left. split; [right; reflexivity|exact I0].
      + apply (Down s0 eq_refl Ea); [intro C; destruct (C eq_refl)|intros _; exact I0|right; reflexivity|exact I0|].
        left. split; [intros x Hx; exact (s0_out x Hx)|apply rt_refl].
    - exact (@walk_to X a b SX Ia (dep_edge _ _ _ S) Na).
    - assert (Nm : m <> s0). { intro C. apply Na. right. rewrite Ea, C. reflexivity. }
      apply (Down m Cm Ea); [intros _; exact Im|intro C; destruct (Nm C)|left; exact Iu|exact Is0|exact Im0]. Qed.

  (** the unfolding: what [s] reaches in it, K reaches *)
  Theorem unfolded_path : forall t, depends E s t -> (exists x, In x L) -> J t.
  Proof. intros t H Ne. apply clos_rt_rtn1 in H. induction H as [|b c S H IH].
    - right. split; [exact s_plain|]. left. left. split; [exact s_ext|apply rt_refl].
    - destruct (E_in _ S) as [S'|(x & Hx & S')].
      + apply (@step_edge Ec b c (or_introl eq_refl) S' Ne IH).
      + apply (@step_edge (Es x) b c (or_intror (ex_intro _ x (conj Hx eq_refl))) S' Ne IH). Qed.

  Lemma no_sides : forall t, depends E s t -> (forall x, ~ In x L) -> depends K s t.
  Proof. intros t H N. clear s_ext s_plain. unfold depends in *. induction H as [a b H|a|a b c _ H1 _ H2].
    - destruct (E_in _ H) as [H'|(x & Hx & _)]; [apply rt_step, K_c; exact H'|destruct (N x Hx)].
    - apply rt_refl.
    - exact (rt_trans _ _ _ _ _ H1 H2). Qed.

  (** a caller node: K reaches it, or it is a [down] node whose content and next level K reaches, the content from the immortal content too *)
  Corollary to_caller : forall t, depends E s t -> ext t -> ~ aux0 t ->
    depends K s t \/ (exists m, t = down_ m /\ content m /\ depends K s m /\ depends K s (up t) /\ depends K s s0 /\ depends K s0 m).
  Proof. intros t H Et Nt.
    assert (D : (forall x, ~ In x L) \/ exists x, In x L).
    { clear. destruct L as [|x r]; [left; intros x []|right; exists x; left; reflexivity]. }
    destruct D as [N|Ne]; [left; exact (no_sides t H N)|].
    assert (Ex : forall q a, ext a -> Inv q a -> depends K q a).
    { intros q a Ea [[_ Q]|(x & u & Hx & I & _)]; [exact Q|destruct (Ea x Hx I)]. }
    destruct (unfolded_path t H Ne) as [[A _]|[_ [I|(m & Em & Cm & Im & Iu & Is0 & Im0)]]]; [contradiction|left; exact (Ex s t Et I)|].
    assert (Xm : ext m). { intros x Hx Ix. apply (Et x Hx). rewrite Em. exact Ix. }
    assert (X0 : ext s0). { intros x Hx. exact (s0_out x Hx). }
    right. exists m. split; [exact Em|]. split; [exact Cm|]. split; [exact (Ex _ _ Xm Im)|]. split; [exact (Ex _ (up t) Et Iu)|].
    split; [exact (Ex _ _ X0 Is0)|exact (Ex _ _ Xm Im0)]. Qed.
End Sides.
End WithTable.

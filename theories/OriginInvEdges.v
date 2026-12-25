(** OriginInvEdges.v -- the graph half of the invariant by origins: what J1 and J2 are over an edge set, and that the edges of each statement carry them
    from the holders a statement reads to the holders it writes.  Nothing here speaks of runs.  A reference made from `%` or vouched for at a load needs no edge. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Section G.
  Variable E : list edge.
  Notation dep := (depends E).

  Lemma dep_refl : forall a, dep a a. Proof. intro a. apply rt_refl. Qed.
  Lemma dep_trans : forall a b c, dep a b -> dep b c -> dep a c. Proof. intros a b c. apply rt_trans. Qed.
  Lemma dep_edge : forall a b, In (a,b) E -> dep a b. Proof. intros a b H. apply rt_step. exact H. Qed.

  (** level [j] behind a node *)
  Definition lev (j:nat) (n:node) : node := V (nh n) (Nat.min (nd n + j) 2).
  Definition depth_ok (n:node) : Prop := nd n <= 2 /\ ng n = TV.
  Lemma lev_ok : forall j n, depth_ok (lev j n). Proof. intros. split; cbn; [lia|reflexivity]. Qed.
  Lemma lev0 : forall n, depth_ok n -> lev 0 n = n.
  Proof. intros [h d g] [L T]. unfold lev, V. cbn in *. subst g. f_equal. lia. Qed.
  Lemma lev_lev : forall i j n, lev i (lev j n) = lev (j + i) n.
  Proof. intros. unfold lev. cbn. f_equal. lia. Qed.

  (** the structural edges of the two auxiliary nodes of a slot *)
  Definition str (n:node) : Prop := dep (ins_ n) n /\ dep (ins_ n) (down_ n) /\ dep (down_ n) n.
  (** [x] is below [y] *)
  Definition sbelow (x y:node) : Prop := dep x y /\ dep (ins_ y) (ins_ x) /\ dep (down_ x) (down_ y) /\ str x /\ str y.
  Definition below (x y:node) : Prop := x = y \/ sbelow x y.
  Lemma below_refl : forall x, below x x. Proof. intro. left. reflexivity. Qed.
  Lemma below_dep : forall x y, below x y -> dep x y. Proof. intros x y [->|H]; [apply dep_refl|apply H]. Qed.
  Lemma below_trans : forall x y z, below x y -> below y z -> below x z.
  Proof. intros x y z [->|A] B; [exact B|]. destruct B as [<-|B]; [right; exact A|]. right.
    destruct A as (A1 & A2 & A3 & A4 & A5). destruct B as (B1 & B2 & B3 & B4 & B5). repeat split; try (eapply dep_trans; eassumption); try apply A4; try apply B5. Qed.

  (** J1: every reference expression from which the value is made reaches the holder.  [sigs] = the nodes of those expressions *)
  Definition J1 (sigs:list node) (holder:node) : Prop := forall s, In s sigs -> dep s holder.
  (** J2: the holder [s] has behind it a reference to the object whose slot is [a] *)
  Definition J2 (a s:node) : Prop := forall j, below (lev j a) (lev (S j) s).
  (** the slot [c] that a place denotes stands for the slot [a] of the object really reached *)
  Definition Place (a c:node) : Prop := a = c \/ forall j, below (lev j a) (lev j c).

  Lemma J1_move : forall sigs x y, J1 sigs x -> dep x y -> J1 sigs y.
  Proof. intros sigs x y H D s I. eapply dep_trans; [apply H, I|exact D]. Qed.

  (* ---------- the edges of a copy ---------- *)
  Lemma mk_edge_dep : forall a b, incl (mk_edge a b) E -> dep a b.
  Proof. intros a b H. unfold mk_edge in H. destruct (node_eqb a b) eqn:Q.
    - apply node_eqb_spec in Q. subst. apply dep_refl.
    - apply dep_edge, H. left. reflexivity. Qed.
  Lemma ins_edges_str : forall n, depth_ok n -> incl (ins_edges n) E -> str n.
  Proof. intros n [_ T] H. unfold ins_edges, isI in H. rewrite T in H. cbn [tag_eqb] in H.
    repeat split; apply dep_edge, H; cbn; auto. Qed.
  Lemma incl_app_inv2 : forall (A:Type) (a b c:list A), incl (a ++ b) c -> incl a c /\ incl b c.
  Proof. intros A a b c H. split; intros x I; apply H, in_app_iff; auto. Qed.
  Lemma copy1_dep : forall x y, incl (copy1 x y) E -> dep x y.
  Proof. intros x y H. unfold copy1 in H. apply incl_app_inv2 in H as [H _]. apply mk_edge_dep, H. Qed.
  Lemma copy1_below : forall x y, depth_ok x -> depth_ok y -> 0 < nd y -> incl (copy1 x y) E -> below x y.
  Proof. intros x y Dx Dy L H. right. unfold copy1 in H. destruct (Nat.ltb_spec 0 (nd y)) as [_|C]; [|lia].
    repeat (apply incl_app_inv2 in H; let K := fresh "K" in destruct H as [K H]).
    repeat split.
    - apply mk_edge_dep; assumption.
    - apply mk_edge_dep; assumption.
    - apply mk_edge_dep; assumption.
    - apply (ins_edges_str Dx); assumption.
    - apply (ins_edges_str Dx); assumption.
    - apply (ins_edges_str Dx); assumption.
    - apply (ins_edges_str Dy); assumption.
    - apply (ins_edges_str Dy); assumption.
    - apply (ins_edges_str Dy); assumption. Qed.
  Lemma view_lev : forall c, depth_ok c -> view c = [lev 0 c; lev 1 c; lev 2 c].
  Proof. intros c [L _]. unfold view, lev. f_equal; [f_equal; lia|]. f_equal. f_equal. f_equal. lia. Qed.

  (** what [s3_copy (view c1) (view c2)] gives *)
  Lemma copy_view : forall c1 c2, depth_ok c1 -> depth_ok c2 -> incl (s3_copy (view c1) (view c2)) E ->
    dep c1 c2 /\ (forall j, below (lev (S j) c1) (lev (S j) c2)).
  Proof. intros c1 c2 D1 D2 H. rewrite (view_lev D1), (view_lev D2) in H. unfold s3_copy in H. cbn [combine flat_map fst snd] in H.
    apply incl_app_inv2 in H as [H0 H]. apply incl_app_inv2 in H as [H1 H]. apply incl_app_inv2 in H as [H2 _].
    split.
    - rewrite (lev0 D1), (lev0 D2) in H0. apply copy1_dep, H0.
    - assert (B1 : below (lev 1 c1) (lev 1 c2)) by (apply copy1_below; try apply lev_ok; [cbn; lia|exact H1]).
      assert (B2 : below (lev 2 c1) (lev 2 c2)) by (apply copy1_below; try apply lev_ok; [cbn; lia|exact H2]).
      intros [|j]; [exact B1|]. replace (lev (S (S j)) c1) with (lev 2 c1) by (unfold lev; f_equal; lia).
      replace (lev (S (S j)) c2) with (lev 2 c2) by (unfold lev; f_equal; lia). exact B2. Qed.

  (** copy, move, store by name, argument, result, store into and load from the immortal cell: the holder [c2] takes over what [c1] holds *)
  Theorem copy_keeps : forall c1 c2 sigs, depth_ok c1 -> depth_ok c2 -> incl (s3_copy (view c1) (view c2)) E ->
    J1 sigs c1 -> J1 sigs c2 /\ (forall a, J2 a c1 -> J2 a c2).
  Proof. intros c1 c2 sigs D1 D2 H K. destruct (copy_view D1 D2 H) as [C B]. split; [exact (J1_move K C)|].
    intros a K2 j. eapply below_trans; [apply K2|apply B]. Qed.

  (* ---------- places (the lemma of the place) ---------- *)
  Lemma place_name : forall n, Place n n. Proof. intro. left. reflexivity. Qed.
  (** through the variable [x], which holds a reference to the object of slot [a] *)
  Lemma place_thru : forall a x, J2 a (V x 0) -> Place a (V x 1).
  Proof. intros a x H. right. intro j. replace (lev j (V x 1)) with (lev (S j) (V x 0)) by (unfold lev; cbn; reflexivity). apply H. Qed.
  (** through the cell [c1], which is in the object of slot [a1] and holds a reference to the object of slot [a] *)
  Lemma place_cell : forall a a1 c1, depth_ok a1 -> depth_ok c1 -> J2 a a1 -> Place a1 c1 -> Place a (lev 1 c1).
  Proof. intros a a1 c1 D1 D2 H [->|P]; right; intro j; rewrite lev_lev.
    - apply H.
    - eapply below_trans; [apply H|apply P]. Qed.
  Lemma Place_dep : forall a c, depth_ok a -> depth_ok c -> Place a c -> dep a c.
  Proof. intros a c Da Dc [->|P]; [apply dep_refl|]. specialize (P 0). rewrite (lev0 Da), (lev0 Dc) in P. exact (below_dep P). Qed.

  (** load: [x] takes over what the cell holds; the cell is in the object of slot [h], the place denotes [c] *)
  Theorem load_keeps : forall h c x sigs, depth_ok h -> depth_ok c -> depth_ok x -> Place h c ->
    incl (s3_copy (view c) (view x)) E -> J1 sigs h -> J1 sigs x /\ (forall a, J2 a h -> J2 a x).
  Proof. intros h c x sigs Dh Dc Dx P H K. destruct (copy_view Dc Dx H) as [C B]. split.
    - exact (J1_move K (dep_trans (Place_dep Dh Dc P) C)).
    - intros a K2 j. eapply below_trans; [apply K2|]. destruct P as [->|P]; [apply B|]. eapply below_trans; [apply P|apply B]. Qed.

  (* ---------- a reference expression ---------- *)
  (** the new reference in [x] to the object of slot [a], made from a place that denotes [c] *)
  Theorem ref_J2 : forall a c x, depth_ok a -> depth_ok c -> Place a c -> depth_ok x -> nd x = 0 ->
    incl (s3_copy (view c) [V (nh x) 1; V (nh x) 2; V (nh x) 2]) E -> J2 a x.
  Proof. intros a c x Da Dc P Dx Zx H. rewrite (view_lev Dc) in H. unfold s3_copy in H. cbn [combine flat_map fst snd] in H.
    apply incl_app_inv2 in H as [H0 H]. apply incl_app_inv2 in H as [H1 H]. apply incl_app_inv2 in H as [H2 _].
    assert (E1 : V (nh x) 1 = lev 1 x) by (unfold lev; rewrite Zx; reflexivity).
    assert (E2 : V (nh x) 2 = lev 2 x) by (unfold lev; rewrite Zx; reflexivity).
    rewrite E1, E2 in *.
    assert (B0 : below (lev 0 c) (lev 1 x)) by (apply copy1_below; try apply lev_ok; [cbn; lia|exact H0]).
    assert (B1 : below (lev 1 c) (lev 2 x)) by (apply copy1_below; try apply lev_ok; [cbn; lia|exact H1]).
    assert (B2 : below (lev 2 c) (lev 2 x)) by (apply copy1_below; try apply lev_ok; [cbn; lia|exact H2]).
    assert (L : forall j, below (lev j c) (lev (S j) x)).
    { intros [|[|j]]; [exact B0|exact B1|].
      replace (lev (S (S j)) c) with (lev 2 c) by (unfold lev; f_equal; lia).
      replace (lev (S (S (S j))) x) with (lev 2 x) by (unfold lev; f_equal; lia). exact B2. }
    intro j. destruct P as [->|P]; [apply L|]. eapply below_trans; [apply P|apply L]. Qed.

  (* ---------- a store behind a reference ---------- *)
  Lemma store_edges : forall x c, depth_ok c -> nd x = 0 -> incl (s3_store [V (nh x) 0; V (nh x) 1; V (nh x) 2] c) E ->
    (forall k, k <= 2 -> str (lev k c) /\ dep (V (nh x) k) (ins_ (lev k c))) /\
    (forall k, 1 <= k <= 2 -> str (V (nh x) k) /\ dep (down_ (lev k c)) (ins_ (V (nh x) k))).
  Proof. intros x c Dc _ H. unfold s3_store in H. cbn [store_from nd V Nat.ltb Nat.leb app] in H. cbn [nh] in H.
    change (V (nh c) (Nat.min (nd c + 0) 2)) with (lev 0 c) in H.
    change (V (nh c) (Nat.min (nd c + 1) 2)) with (lev 1 c) in H.
    change (V (nh c) (Nat.min (nd c + 2) 2)) with (lev 2 c) in H.
    rewrite ?app_nil_r, ?app_nil_l in H. rewrite <- ?app_assoc in H.
    repeat (apply incl_app_inv2 in H; let K := fresh "K" in destruct H as [K H]).
    assert (D1 : depth_ok (V (nh x) 1)) by (split; cbn; [lia|reflexivity]).
    assert (D2 : depth_ok (V (nh x) 2)) by (split; cbn; [lia|reflexivity]).
    split.
    - intros [|[|[|k]]] L; try lia; (split; [apply ins_edges_str; [apply lev_ok|assumption]|apply mk_edge_dep; assumption]).
    - intros [|[|[|k]]] [L1 L2]; try lia; (split; [apply ins_edges_str; [assumption|assumption]|apply mk_edge_dep; assumption]). Qed.

  (** store through a reference: the holder is a cell of the object of slot [a]; the place denotes [c], behind something.  J1 and J2 arrive there;
      and the node at which the value arrives ([ins_ c] = [put_node c]: where a decayed reference is recorded) reaches it too *)
  Theorem store_keeps : forall x a c sigs, depth_ok x -> nd x = 0 -> depth_ok a -> depth_ok c -> Place a c ->
    incl (s3_store (view x) c) E -> J1 sigs x ->
    J1 sigs a /\ (forall b, J2 b x -> J2 b a) /\ dep (ins_ c) a.
  Proof. intros x a c sigs Dx Zx Da Dc P H K.
    assert (Vx : view x = [V (nh x) 0; V (nh x) 1; V (nh x) 2]) by (unfold view; rewrite Zx; reflexivity).
    assert (Ex : x = V (nh x) 0). { rewrite <- (lev0 Dx) at 1. unfold lev. rewrite Zx. reflexivity. }
    rewrite Vx in H. destruct (store_edges x Dc Zx H) as [S0 S1].
    (* the object's slot, level by level *)
    assert (O : forall k, k <= 2 -> str (lev k a) /\ dep (ins_ (lev k c)) (ins_ (lev k a)) /\ dep (down_ (lev k a)) (down_ (lev k c))).
    { intros k L. destruct P as [->|P].
      - split; [apply S0, L|]. split; apply dep_refl.
      - destruct (P k) as [Q|(_ & Q2 & Q3 & Q4 & _)]; [rewrite Q; split; [apply S0, L|split; apply dep_refl]|auto]. }
    assert (Down : dep (ins_ c) a).
    { destruct (O 0 ltac:(lia)) as (So & I & _). rewrite (lev0 Dc), (lev0 Da) in I. rewrite (lev0 Da) in So.
      exact (dep_trans I (proj1 So)). }
    split; [|split; [|exact Down]].
    - apply (J1_move K). destruct (S0 0 ltac:(lia)) as (_ & A). rewrite (lev0 Dc), <- Ex in A. exact (dep_trans A Down).
    - intros b K2 j. eapply below_trans; [apply K2|].
      assert (B : forall k, 1 <= k <= 2 -> below (V (nh x) k) (lev k a)).
      { intros k L. destruct (S0 k (proj2 L)) as (Sc & A). destruct (S1 k L) as (Sx & Dn). destruct (O k (proj2 L)) as (So & I & Dd).
        right. repeat split; try apply Sx; try apply So.
        - exact (dep_trans A (dep_trans I (proj1 So))).
        - exact (dep_trans (proj1 (proj2 So)) (dep_trans Dd Dn)).
        - exact (dep_trans (proj2 (proj2 Sx)) (dep_trans A (dep_trans I (proj1 (proj2 So))))). }
      destruct j as [|[|j]].
      + replace (lev 1 x) with (V (nh x) 1) by (unfold lev; rewrite Zx; reflexivity). apply B. lia.
      + replace (lev 2 x) with (V (nh x) 2) by (unfold lev; rewrite Zx; reflexivity). apply B. lia.
      + replace (lev (S (S (S j))) x) with (V (nh x) 2) by (unfold lev, V; f_equal; lia).
        replace (lev (S (S (S j))) a) with (lev 2 a) by (unfold lev; f_equal; lia). apply B. lia. Qed.

  (** the put of the rule ([s3_put]): wherever the value goes, J1 and J2 arrive at the holder, and the node where a decayed reference is recorded
      ([put_node c]) reaches the holder: J1 of the decayed reference *)
  Theorem put_keeps : forall x a c sigs, depth_ok x -> nd x = 0 -> depth_ok a -> depth_ok c ->
    (nd c = 0 -> a = c) -> Place a c -> incl (put_edges (view x) c) E -> J1 sigs x ->
    J1 sigs a /\ (forall b, J2 b x -> J2 b a) /\ J1 (put_node c :: sigs) a.
  Proof. intros x a c sigs Dx Zx Da Dc Z P H K. unfold put_edges, put_node in *.
    assert (R : J1 sigs a /\ (forall b, J2 b x -> J2 b a) /\ dep (if Nat.eqb (nd c) 0 then c else ins_ c) a).
    { destruct (Nat.eqb_spec (nd c) 0) as [N|N].
      - pose proof (Z N) as Q. subst c. destruct (copy_keeps (sigs:=sigs) Dx Dc H K) as [A B].
        split; [exact A|]. split; [exact B|apply dep_refl].
      - exact (store_keeps (sigs:=sigs) Dx Zx Da Dc P H K). }
    destruct R as (A & B & D). split; [exact A|]. split; [exact B|].
    intros s I. destruct I as [I|I]; [subst s; exact D|apply A, I]. Qed.
End G.

(* ---------- instances ---------- *)
Example below_pos : below [] (V HStat 1) (V HStat 1). Proof. apply below_refl. Qed.
Example J1_neg : ~ J1 [] [V (HObj 0 3) 0] (V (HVar 0 2) 0).
Proof. intro H. unfold J1 in H. specialize (H _ (or_introl eq_refl)). unfold depends in H. apply clos_rt_rt1n in H. inversion H as [|y z A B]; subst.
  contradiction. Qed.
End WithTable.

(** DepthClosure.v -- the edges of a judgement are closed under raising the depth, as far as a path through the nodes [down] reads them.  (11) needs
    this for the auxiliary nodes of depth 0, which the route test does not look at.  This file unfolds the functions that make edges (statements and
    routes): a change of them is re-proved here and nowhere else. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Definition up (n:node) : node := mkN (nh n) (Nat.min (nd n + 1) 2) (ng n).
Definition at_tag (t:tag) (n:node) : node := mkN (nh n) (nd n) t.
(** what an edge that leaves a node [down] owes *)
Definition owes (E:list edge) (a c:node) : Prop :=
  match ng c with
  | TD => depends E (at_tag TV a) (at_tag TV c) /\ depends E (up a) (up c)
  | TI => depends E (up a) c
  | TV => c = at_tag TV a
  end.
(** every edge of [E] that leaves a [down] node is answered inside [F] *)
Definition answered (F E:list edge) : Prop := forall a c, In (a,c) E -> ng a = TD -> owes F a c.
Definition closed (E:list edge) : Prop := answered E E.

Lemma depends_mono : forall E F a b, incl E F -> depends E a b -> depends F a b.
Proof. intros E F a b I H. induction H as [x y H| |x y z _ H1 _ H2]; [apply rt_step, I; exact H|apply rt_refl|eapply rt_trans; eassumption]. Qed.
Lemma owes_mono : forall E F a c, incl E F -> owes E a c -> owes F a c.
Proof. intros E F a c I. unfold owes. destruct (ng c); [trivial|apply depends_mono; exact I|intros [A B]; split; eapply depends_mono; eassumption]. Qed.
Lemma closed_app : forall E F, closed E -> closed F -> closed (E ++ F).
Proof. intros E F A B a c H T. apply in_app_iff in H as [H|H].
  - eapply owes_mono; [|exact (A _ _ H T)]. intros x I. apply in_app_iff. left. exact I.
  - eapply owes_mono; [|exact (B _ _ H T)]. intros x I. apply in_app_iff. right. exact I. Qed.
Lemma closed_nil : closed [].
Proof. intros a c []. Qed.
Lemma closed_flat : forall A (f:A -> list edge) l, (forall x, In x l -> closed (f x)) -> closed (flat_map f l).
Proof. intros A f l. induction l as [|x r IH]; intro H; [exact closed_nil|]. cbn [flat_map]. apply closed_app; [apply H; left; reflexivity|].
  apply IH. intros y I. apply H. right. exact I. Qed.
Lemma mk_in : forall E a b, incl (mk_edge a b) E -> depends E a b.
Proof. intros E a b I. unfold mk_edge in I. destruct (node_eqb a b) eqn:Q.
  - apply node_eqb_spec in Q. subst. apply rt_refl.
  - apply rt_step, I. left. reflexivity. Qed.
Lemma mk_is : forall a b x y, In (x,y) (mk_edge a b) -> x = a /\ y = b.
Proof. intros a b x y. unfold mk_edge. destruct (node_eqb a b); [intros []|intros [H|[]]]. injection H as <- <-. auto. Qed.
Lemma mk_closed : forall a b, ng a <> TD -> closed (mk_edge a b).
Proof. intros a b N x y H T. apply mk_is in H as [-> ->]. contradiction. Qed.

Definition content (n:node) : Prop := ng n = TV.
(** the two auxiliary bundles of a content node answer by themselves *)
Lemma down_ans : forall F n, content n -> answered F (down_edges n).
Proof. intros F n C a c [H|[]] T. injection H as <- <-. unfold owes. rewrite C. destruct n as [h d g]. unfold content in C. cbn in *. subst g. reflexivity. Qed.
Lemma ins_ans : forall F n, content n -> answered F (ins_edges n).
Proof. intros F n C a c H T. assert (N : isI n = false) by (unfold isI; rewrite C; reflexivity).
  unfold ins_edges, ins_ in H. rewrite N in H. destruct H as [H|[H|[H|[]]]]; injection H as <- <-.
  - cbn in T. discriminate T.
  - cbn in T. discriminate T.
  - unfold owes. rewrite C. destruct n as [h d g]. unfold content in C. cbn in *. subst g. reflexivity. Qed.

(** three levels of one thing: each is the raising of the one before, and raising the last leaves it *)
Definition shifted (l:list node) : Prop := exists a, content a /\ l = [a; up a; up (up a)] /\ up (up (up a)) = up (up a).
Lemma shifted_view : forall c, shifted (view c).
Proof. intros [h d g]. exists (V h d). split; [reflexivity|]. unfold view, up, V. cbn [nh nd ng]. split.
  - repeat (f_equal; try lia).
  - f_equal. lia. Qed.
Lemma shifted_nodes : forall h, shifted (nodes h).
Proof. intro h. exists (V h 0). split; [reflexivity|]. split; reflexivity. Qed.
Lemma shifted_ref : forall h, shifted [V h 1; V h 2; V h 2].
Proof. intro h. exists (V h 1). split; [reflexivity|]. split; reflexivity. Qed.

Definition level_pos (n:node) := Nat.ltb 0 (nd n).
Lemma copy1_down : forall x y, level_pos y = true -> incl (mk_edge (down_ x) (down_ y)) (copy1 x y).
Proof. intros x y L e H. unfold copy1. apply in_app_iff. right. unfold level_pos in L. rewrite L. repeat (apply in_app_iff; right). exact H. Qed.
Lemma up_pos : forall n, level_pos (up n) = true.
Proof. intros [h d g]. unfold level_pos, up. cbn [nd]. apply Nat.ltb_lt. lia. Qed.
Lemma copy1_ans : forall F x y, content x -> content y -> incl (copy1 x y) F ->
  (level_pos y = true -> depends F (down_ (up x)) (down_ (up y))) -> answered F (copy1 x y).
Proof. intros F x y Cx Cy I K a c H T. unfold copy1 in H. apply in_app_iff in H as [H|H].
  - apply mk_is in H as [-> ->]. unfold content in Cx. congruence.
  - destruct (Nat.ltb 0 (nd y)) eqn:L; [|destruct H].
    repeat (apply in_app_iff in H as [H|H]).
    + exact (@ins_ans F _ Cy _ _ H T).
    + exact (@ins_ans F _ Cx _ _ H T).
    + apply mk_is in H as [-> ->]. unfold ins_, isI in T. rewrite Cy in T. discriminate T.
    + exact (@down_ans F _ Cx _ _ H T).
    + exact (@down_ans F _ Cy _ _ H T).
    + apply mk_is in H as [-> ->]. unfold owes. cbn [down_ ng]. split.
      * replace (at_tag TV (down_ x)) with x by (destruct x as [h d g]; unfold content in Cx; cbn in *; subst g; reflexivity).
        replace (at_tag TV (down_ y)) with y by (destruct y as [h d g]; unfold content in Cy; cbn in *; subst g; reflexivity).
        apply mk_in. intros e He. apply I. unfold copy1. apply in_app_iff. left. exact He.
      * exact (K L). Qed.
Lemma copy_closed : forall xs ys, shifted xs -> shifted ys -> closed (s3_copy xs ys).
Proof. intros xs ys (a & Ca & -> & Fa) (b & Cb & -> & Fb). set (E := s3_copy [a; up a; up (up a)] [b; up b; up (up b)]).
  assert (I0 : incl (copy1 a b) E) by (intros e H; unfold E, s3_copy; cbn [combine flat_map fst snd]; apply in_app_iff; left; exact H).
  assert (I1 : incl (copy1 (up a) (up b)) E) by (intros e H; unfold E, s3_copy; cbn [combine flat_map fst snd]; apply in_app_iff; right; apply in_app_iff; left; exact H).
  assert (I2 : incl (copy1 (up (up a)) (up (up b))) E) by (intros e H; unfold E, s3_copy; cbn [combine flat_map fst snd]; do 2 (apply in_app_iff; right); apply in_app_iff; left; exact H).
  assert (A0 : answered E (copy1 a b)).
  { apply copy1_ans; try assumption. intros _. apply mk_in. intros e H. apply I1, copy1_down; [apply up_pos|exact H]. }
  assert (A1 : answered E (copy1 (up a) (up b))).
  { apply copy1_ans; try assumption. intros _. apply mk_in. intros e H. apply I2, copy1_down; [apply up_pos|exact H]. }
  assert (A2 : answered E (copy1 (up (up a)) (up (up b)))).
  { apply copy1_ans; try assumption. intros _. rewrite Fa, Fb. apply mk_in. intros e H. apply I2, copy1_down; [apply up_pos|exact H]. }
  intros x y H T. unfold E, s3_copy in H. cbn [combine flat_map fst snd] in H. rewrite app_nil_r in H.
  apply in_app_iff in H as [H|H]; [exact (A0 _ _ H T)|]. apply in_app_iff in H as [H|H]; [exact (A1 _ _ H T)|exact (A2 _ _ H T)]. Qed.

(** a store behind a reference (the cell at depth [>= 1]): the edges that leave a [down] node are [down y -> ins x] with [x] beyond the first of the
    list, and there [y] is at the top, so that raising the depth gives the same edge *)
Lemma store_ans : forall F xs k cell, Forall content xs -> nd cell <> 0 -> incl (store_from k xs cell) F -> answered F (store_from k xs cell).
Proof. intros F xs. induction xs as [|x r IH]; intros k cell C N I a c H T; [destruct H|]. cbn [store_from] in H, I. inversion C as [|? ? Cx Cr]; subst.
  set (y := V (nh cell) (Nat.min (nd cell + k) 2)) in *. assert (Cy : content y) by reflexivity.
  apply in_app_iff in H as [H|H]; [refine (@ins_ans F _ Cy _ _ H T)|]. apply in_app_iff in H as [H|H].
  - apply mk_is in H as [-> ->]. unfold content in Cx. congruence.
  - apply in_app_iff in H as [H|H].
    + destruct (Nat.ltb 0 k) eqn:L; [|destruct H]. apply in_app_iff in H as [H|H]; [refine (@ins_ans F _ Cx _ _ H T)|].
      apply in_app_iff in H as [H|H]; [refine (@down_ans F _ Cy _ _ H T)|]. apply mk_is in H as [-> ->].
      unfold owes. assert (ng (ins_ x) = TI) as -> by (unfold ins_, isI; rewrite Cx; reflexivity).
      assert (E : up (down_ y) = down_ y).
      { unfold y, up, down_, V. cbn [nh nd ng]. apply Nat.ltb_lt in L. f_equal. lia. }
      rewrite E. apply mk_in. intros e He. apply I. apply in_app_iff. right. apply in_app_iff. right. apply in_app_iff. left.
      apply in_app_iff. right. apply in_app_iff. right. exact He.
    + refine (IH (S k) cell Cr N _ a c H T). intros e He. apply I. do 3 (apply in_app_iff; right). exact He.
  Qed.
Lemma shifted_content : forall l, shifted l -> Forall content l.
Proof. intros l (a & C & -> & _). repeat constructor; assumption. Qed.
Lemma store_closed : forall xs cell, Forall content xs -> nd cell <> 0 -> closed (s3_store xs cell).
Proof. intros xs cell C N. apply store_ans; [exact C|exact N|apply incl_refl]. Qed.
(** (10) behind what [b] designates, with every depth behind it where [**b] *)
Lemma dest_closed : forall xs h l, shifted xs -> closed (dest_store xs h l).
Proof. intros xs h l Sh. unfold dest_store. apply closed_app; [destruct (Nat.eqb l 3); [exact closed_nil|apply store_closed; [apply shifted_content, Sh|cbn; lia]]|].
  destruct (Nat.leb 2 l); [apply store_closed; [apply shifted_content, Sh|cbn; lia]|exact closed_nil]. Qed.
Lemma through_closed : forall thru v0, Forall content thru -> closed (s3_through thru v0).
Proof. intros thru v0 C. apply closed_flat. intros a Ha. apply mk_closed. rewrite Forall_forall in C. rewrite (C a Ha). discriminate. Qed.
Lemma nearer_closed : forall h, closed (nearer h).
Proof. intro h. unfold nearer. set (b1 := V h 1). set (b2 := V h 2). set (E := _ ++ _).
  assert (C1 : content b1) by reflexivity. assert (C2 : content b2) by reflexivity.
  intros a c H T. unfold E in H.
  apply in_app_iff in H as [H|H]; [apply mk_is in H as [-> ->]; discriminate T|].
  apply in_app_iff in H as [H|H]; [exact (@down_ans E _ C2 _ _ H T)|].
  apply in_app_iff in H as [H|H]; [exact (@down_ans E _ C1 _ _ H T)|].
  apply in_app_iff in H as [H|H].
  { apply mk_is in H as [-> ->]. unfold owes. cbn [down_ ng]. split; [|apply rt_refl]. apply mk_in. intros e He. apply in_app_iff. left. exact He. }
  apply in_app_iff in H as [H|H]; [exact (@ins_ans E _ C2 _ _ H T)|].
  apply in_app_iff in H as [H|H]; [exact (@ins_ans E _ C1 _ _ H T)|].
  repeat (apply in_app_iff in H as [H|H]); apply mk_is in H as [-> ->]; discriminate T. Qed.

Lemma aux_closed : forall h, closed (aux_edges h).
Proof. intro h. unfold aux_edges. set (E := _ ++ _). intros a c H T. unfold E in H.
  assert (C1 : content (V h 1)) by reflexivity. assert (C2 : content (V h 2)) by reflexivity.
  apply in_app_iff in H as [H|H]; [exact (@ins_ans E _ C1 _ _ H T)|].
  apply in_app_iff in H as [H|H]; [exact (@down_ans E _ C1 _ _ H T)|].
  apply in_app_iff in H as [H|H]; [exact (@ins_ans E _ C2 _ _ H T)|exact (@down_ans E _ C2 _ _ H T)]. Qed.

(** a list of hids for the parameters; [R] the result *)
Lemma nth_shifted : forall h k, k < 3 -> shifted [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k+1) 2); nth_node (nodes h) 2].
Proof. intros h k L. exists (V h k). split; [reflexivity|]. destruct k as [|[|[|k]]]; [| | |lia]; split; reflexivity. Qed.
Lemma route_closed : forall A R st, closed (route_edges A R st).
Proof. intros A R [s t]. unfold route_edges.
  set (src := match s with SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
  assert (Q : src = None \/ exists h f, src = Some (nodes h, f)).
  { unfold src. destruct s as [p l|l|]; [destruct (alook_ A p) as [h|]; [right; exists h; eauto|left; reflexivity]|left; reflexivity|right; exists HStat, 0; reflexivity]. }
  destruct Q as [->|(h & f & ->)]; [exact closed_nil|]. cbv zeta. apply closed_flat. intros k Hk. apply in_seq in Hk. assert (L : k < 3) by lia.
  pose proof (nth_shifted h L) as Sy. destruct t as [p l|l|].
  - destruct (alook_ A p); [apply dest_closed; exact Sy|exact closed_nil].
  - destruct (Nat.eqb l 0); [apply copy_closed; [exact Sy|apply shifted_nodes]|apply dest_closed; exact Sy].
  - apply copy_closed; [exact Sy|apply shifted_nodes]. Qed.
Lemma s10_closed : forall routes A R, closed (s10_routes routes A R).
Proof. intros routes A R. unfold s10_routes.
  apply closed_app; [apply closed_flat; intros; apply aux_closed|].
  (* the rearrangements of the result, the immortal cell *)
  set (tail := nearer HStat ++ _ ++ _). assert (Ct : closed tail).
  { unfold tail. apply closed_app; [apply nearer_closed|]. apply closed_app; [|apply closed_flat; intros; apply route_closed].
    apply closed_flat. intros x Hx. apply closed_flat. intros y _. apply mk_closed. cbn in Hx. destruct Hx as [<-|[<-|[<-|[]]]]; discriminate. }
  destruct (further_ret routes); cbn [unless_ app].
  - set (r := down_edges (V R 2) ++ down_edges (V R 1) ++ ins_edges (V R 2) ++ ins_edges (V R 1)).
    assert (Cr : closed r).
    { unfold r. set (E := _ ++ _). intros a c H T. unfold E in H.
      apply in_app_iff in H as [H|H]; [exact (@down_ans E (V R 2) eq_refl a c H T)|].
      apply in_app_iff in H as [H|H]; [exact (@down_ans E (V R 1) eq_refl a c H T)|].
      apply in_app_iff in H as [H|H]; [exact (@ins_ans E (V R 2) eq_refl a c H T)|exact (@ins_ans E (V R 1) eq_refl a c H T)]. }
    pose proof (closed_app Cr Ct) as K. unfold r in K. repeat rewrite <- app_assoc in K. exact K.
  - set (r := mk_edge (V R 2) (V R 1) ++ down_edges (V R 2) ++ down_edges (V R 1) ++ mk_edge (down_ (V R 2)) (down_ (V R 1))
        ++ ins_edges (V R 2) ++ ins_edges (V R 1) ++ mk_edge (ins_ (V R 2)) (ins_ (V R 1))).
    assert (Cr : closed r).
    { unfold r. set (E := _ ++ _). intros a c H T. unfold E in H.
      apply in_app_iff in H as [H|H]; [apply mk_is in H as [-> ->]; discriminate T|].
      apply in_app_iff in H as [H|H]; [exact (@down_ans E (V R 2) eq_refl a c H T)|].
      apply in_app_iff in H as [H|H]; [exact (@down_ans E (V R 1) eq_refl a c H T)|].
      apply in_app_iff in H as [H|H].
      { apply mk_is in H as [-> ->]. unfold owes. cbn [down_ ng V]. split; [|apply rt_refl]. apply mk_in. intros e He. apply in_app_iff. left. exact He. }
      apply in_app_iff in H as [H|H]; [exact (@ins_ans E (V R 2) eq_refl a c H T)|].
      apply in_app_iff in H as [H|H]; [exact (@ins_ans E (V R 1) eq_refl a c H T)|].
      apply mk_is in H as [-> ->]. discriminate T. }
    pose proof (closed_app Cr Ct) as K. unfold r in K. repeat rewrite <- app_assoc in K. exact K. Qed.

(* ---------- every judgement ---------- *)
Lemma put_edges_closed : forall F u c, closed (put_edges (vnodes F u) c).
Proof. intros F u c. unfold put_edges. destruct (Nat.eqb (nd c) 0) eqn:Q.
  - apply copy_closed; [apply shifted_nodes|apply shifted_view].
  - apply Nat.eqb_neq in Q. apply store_closed; [apply shifted_content, shifted_nodes|exact Q]. Qed.

(* a positive and a negative instance *)
Definition cx := V (HVar 0 1) 0. Definition cy := V (HVar 0 2) 0.
Example closed_pos : closed (s3_copy (nodes (HVar 0 1)) (nodes (HVar 0 2))).
Proof. apply copy_closed; apply shifted_nodes. Qed.
Example closed_neg : ~ closed (mk_edge (down_ cx) (down_ cy)).
Proof. intro C. destruct (C (down_ cx) (down_ cy) (or_introl eq_refl) eq_refl) as [H _].
  assert (N : forall a b, depends (mk_edge (down_ cx) (down_ cy)) a b -> ng a = TV -> b = a).
  { intros a b D. induction D as [u v S| |u v z _ H1 _ H2]; intro T; [|reflexivity|].
    - destruct S as [S|[]]. injection S as <- <-. discriminate T.
    - assert (Q : v = u) by (apply H1; exact T). rewrite Q in *. apply H2. exact T. }
  cbn in H. specialize (N _ _ H eq_refl). discriminate N. Qed.
End WithTable.

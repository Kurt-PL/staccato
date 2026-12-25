(** AuxNodes.v -- an edge into an auxiliary node comes with the edge from that node to its content, shown by unfolding the functions that make edges. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule ModuleInline DepthClosure.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Definition landed (l:list edge) : Prop := forall a b, In (a,b) l -> ng b <> TV -> In (b, at_tag TV b) l.
Lemma ld_nil : landed []. Proof. intros a b []. Qed.
Lemma ld_app : forall l l', landed l -> landed l' -> landed (l ++ l').
Proof. intros l l' A B a b H N. apply in_app_iff. apply in_app_iff in H as [H|H]; [left; eapply A; eauto|right; eapply B; eauto]. Qed.
Lemma ld_flat : forall X (f:X -> list edge) l, (forall x, In x l -> landed (f x)) -> landed (flat_map f l).
Proof. intros X f l. induction l as [|x r IH]; intro H; [apply ld_nil|]. cbn [flat_map]. apply ld_app; [apply H; left; reflexivity|].
  apply IH. intros y I. apply H. right. exact I. Qed.
Lemma ld_tv : forall l, (forall a b, In (a,b) l -> ng b = TV) -> landed l.
Proof. intros l H a b I N. destruct (N (H a b I)). Qed.
Lemma ld_mk : forall a b, ng b = TV -> landed (mk_edge a b).
Proof. intros a b C. apply ld_tv. intros x y H. apply mk_is in H as [-> ->]. exact C. Qed.
(** an edge into an auxiliary node whose landing is in [l] *)
Lemma ld_into : forall a b l, landed l -> In (b, at_tag TV b) l -> landed (l ++ mk_edge a b).
Proof. intros a b l L I x y H N. apply in_app_iff. left. apply in_app_iff in H as [H|H]; [eapply L; eauto|].
  apply mk_is in H as [-> ->]. exact I. Qed.
Lemma tv_id : forall n, content n -> at_tag TV n = n /\ at_tag TV (ins_ n) = n /\ at_tag TV (down_ n) = n.
Proof. intros [h d g] C. unfold content in C. cbn in C. subst g. repeat split. Qed.
Lemma ld_ins : forall n, content n -> landed (ins_edges n).
Proof. intros n C a b H N. assert (I : isI n = false) by (unfold isI; rewrite C; reflexivity). destruct (tv_id n C) as (_ & Ti & Td).
  unfold ins_edges in *. rewrite I in *. destruct H as [H|[H|[H|[]]]]; injection H as <- <-.
  - destruct (N C).
  - rewrite Td. right. right. left. reflexivity.
  - destruct (N C). Qed.
Lemma ld_down : forall n, content n -> landed (down_edges n).
Proof. intros n C. apply ld_tv. intros a b [H|[]]. injection H as <- <-. exact C. Qed.
Lemma ins_land : forall n, content n -> In (ins_ n, n) (ins_edges n).
Proof. intros n C. assert (I : isI n = false) by (unfold isI; rewrite C; reflexivity). unfold ins_edges. rewrite I. left. reflexivity. Qed.
Lemma land_ins : forall n l, content n -> incl (ins_edges n) l -> In (ins_ n, at_tag TV (ins_ n)) l.
Proof. intros n l C I. rewrite (proj1 (proj2 (tv_id n C))). apply I, ins_land, C. Qed.
Lemma land_down : forall n l, content n -> incl (down_edges n) l -> In (down_ n, at_tag TV (down_ n)) l.
Proof. intros n l C I. rewrite (proj2 (proj2 (tv_id n C))). apply I. left. reflexivity. Qed.

Lemma ld_copy1 : forall x y, content x -> content y -> landed (copy1 x y).
Proof. intros x y Cx Cy. unfold copy1. apply ld_app; [apply ld_mk; exact Cy|]. destruct (Nat.ltb 0 (nd y)); [|apply ld_nil].
  set (m := mk_edge (ins_ y) (ins_ x)). set (d := mk_edge (down_ x) (down_ y)).
  assert (L : landed (ins_edges y ++ ins_edges x)) by (apply ld_app; apply ld_ins; assumption).
  assert (L1 : landed ((ins_edges y ++ ins_edges x) ++ m)).
  { apply ld_into; [exact L|]. apply land_ins; [exact Cx|]. apply incl_appr, incl_refl. }
  assert (L2 : landed (((ins_edges y ++ ins_edges x) ++ m) ++ down_edges x ++ down_edges y)).
  { apply ld_app; [exact L1|]. apply ld_app; apply ld_down; assumption. }
  assert (L3 : landed ((((ins_edges y ++ ins_edges x) ++ m) ++ down_edges x ++ down_edges y) ++ d)).
  { apply ld_into; [exact L2|]. apply land_down; [exact Cy|]. apply incl_appr, incl_appr, incl_refl. }
  unfold d in L3. rewrite <- !app_assoc in L3. exact L3. Qed.
Lemma ld_copy : forall xs ys, Forall content xs -> Forall content ys -> landed (s3_copy xs ys).
Proof. intros xs ys A B. unfold s3_copy. apply ld_flat. intros [x y] I. rewrite Forall_forall in A, B.
  apply ld_copy1; [apply A; eapply in_combine_l; exact I|apply B; eapply in_combine_r; exact I]. Qed.
Lemma ld_store : forall xs k cell, Forall content xs -> landed (store_from k xs cell).
Proof. intros xs. induction xs as [|x r IH]; intros k cell C; [apply ld_nil|]. inversion C as [|? ? Cx Cr]; subst.
  cbn [store_from]. set (y := V (nh cell) (Nat.min (nd cell + k) 2)). assert (Cy : content y) by reflexivity.
  set (rest := store_from (S k) r cell). assert (Lr : landed rest) by (apply IH; exact Cr).
  assert (L0 : landed (ins_edges y ++ mk_edge x (ins_ y))).
  { apply ld_into; [apply ld_ins; exact Cy|]. apply land_ins; [exact Cy|apply incl_refl]. }
  assert (L1 : landed (if Nat.ltb 0 k then ins_edges x ++ down_edges y ++ mk_edge (down_ y) (ins_ x) else [])).
  { destruct (Nat.ltb 0 k); [|apply ld_nil]. rewrite app_assoc. apply ld_into; [apply ld_app; [apply ld_ins; exact Cx|apply ld_down; exact Cy]|].
    apply land_ins; [exact Cx|apply incl_appl, incl_refl]. }
  pose proof (ld_app _ _ L0 (ld_app _ _ L1 Lr)) as L. rewrite <- app_assoc in L. exact L. Qed.
Lemma ld_dest : forall xs h l, Forall content xs -> landed (dest_store xs h l).
Proof. intros xs h l C. unfold dest_store, s3_store. apply ld_app; [destruct (Nat.eqb l 3); [apply ld_nil|apply ld_store; exact C]|]. destruct (Nat.leb 2 l); [apply ld_store; exact C|apply ld_nil]. Qed.
Lemma ld_through : forall thru v0, content v0 -> landed (s3_through thru v0).
Proof. intros thru v0 C. unfold s3_through. apply ld_flat. intros a _. apply ld_mk. exact C. Qed.
Lemma ld_nearer : forall h, landed (nearer h).
Proof. intro h. unfold nearer. set (b1 := V h 1). set (b2 := V h 2). assert (C1 : content b1) by reflexivity. assert (C2 : content b2) by reflexivity.
  intros a b H N. 
  assert (I1 : incl (ins_edges b1) (mk_edge b2 b1 ++ down_edges b2 ++ down_edges b1 ++ mk_edge (down_ b2) (down_ b1) ++ ins_edges b2 ++ ins_edges b1 ++
    mk_edge (ins_ b2) (ins_ b1) ++ mk_edge b1 (ins_ b1) ++ mk_edge b2 (ins_ b2) ++ mk_edge b2 (ins_ b1))).
  { do 5 apply incl_appr. apply incl_appl, incl_refl. }
  assert (I2 : incl (ins_edges b2) (mk_edge b2 b1 ++ down_edges b2 ++ down_edges b1 ++ mk_edge (down_ b2) (down_ b1) ++ ins_edges b2 ++ ins_edges b1 ++
    mk_edge (ins_ b2) (ins_ b1) ++ mk_edge b1 (ins_ b1) ++ mk_edge b2 (ins_ b2) ++ mk_edge b2 (ins_ b1))).
  { do 4 apply incl_appr. apply incl_appl, incl_refl. }
  assert (D1 : incl (down_edges b1) (mk_edge b2 b1 ++ down_edges b2 ++ down_edges b1 ++ mk_edge (down_ b2) (down_ b1) ++ ins_edges b2 ++ ins_edges b1 ++
    mk_edge (ins_ b2) (ins_ b1) ++ mk_edge b1 (ins_ b1) ++ mk_edge b2 (ins_ b2) ++ mk_edge b2 (ins_ b1))).
  { do 2 apply incl_appr. apply incl_appl, incl_refl. }
  assert (M : forall s t, ng t = TV -> forall x y, In (x,y) (mk_edge s t) -> ng y = TV).
  { intros s t T x y Q. apply mk_is in Q as [-> ->]. exact T. }
  repeat (apply in_app_iff in H as [H|H]).
  - destruct (N (M b2 b1 C1 _ _ H)).
  - destruct H as [H|[]]. injection H as <- <-. destruct (N C2).
  - destruct H as [H|[]]. injection H as <- <-. destruct (N C1).
  - apply mk_is in H as [-> ->]. apply (land_down b1); assumption.
  - pose proof (ld_ins b2 C2 a b H N) as Q. apply I2. exact Q.
  - pose proof (ld_ins b1 C1 a b H N) as Q. apply I1. exact Q.
  - apply mk_is in H as [-> ->]. apply (land_ins b1); assumption.
  - apply mk_is in H as [-> ->]. apply (land_ins b1); assumption.
  - apply mk_is in H as [-> ->]. apply (land_ins b2); assumption.
  - apply mk_is in H as [-> ->]. apply (land_ins b1); assumption. Qed.

Lemma ld_aux : forall h, landed (aux_edges h).
Proof. intro h. unfold aux_edges. assert (C1 : content (V h 1)) by reflexivity. assert (C2 : content (V h 2)) by reflexivity.
  intros a b H N. repeat (apply in_app_iff in H as [H|H]).
  - apply in_app_iff. left. exact (ld_ins (V h 1) C1 a b H N).
  - destruct H as [H|[]]. injection H as <- <-. destruct (N C1).
  - do 2 (apply in_app_iff; right). apply in_app_iff. left. exact (ld_ins (V h 2) C2 a b H N).
  - destruct H as [H|[]]. injection H as <- <-. destruct (N C2). Qed.
Lemma ct_of : forall l, shifted l -> Forall content l.
Proof. exact shifted_content. Qed.
Lemma ld_route : forall A R st, landed (route_edges A R st).
Proof. intros A R [s t]. unfold route_edges.
  set (src := match s with SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
  assert (Q : src = None \/ exists h f, src = Some (nodes h, f)).
  { unfold src. destruct s as [p l|l|]; [destruct (alook_ A p) as [h|]; [right; exists h; eauto|left; reflexivity]|left; reflexivity|right; exists HStat, 0; reflexivity]. }
  destruct Q as [->|(h & f & ->)]; [apply ld_nil|]. cbv zeta.
  apply ld_flat. intros k Hk. apply in_seq in Hk. cbv zeta.
  assert (Y : Forall content [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k+1) 2); nth_node (nodes h) 2]) by (apply ct_of, nth_shifted; lia).
  destruct t as [p l|l|].
  - destruct (alook_ A p); [apply ld_dest; exact Y|apply ld_nil].
  - destruct (Nat.eqb l 0); [apply ld_copy; [exact Y|apply ct_of, shifted_nodes]|apply ld_dest; exact Y].
  - apply ld_copy; [exact Y|apply ct_of, shifted_nodes]. Qed.
Lemma ld_s10 : forall routes A R, landed (s10_routes routes A R).
Proof. intros routes A R. unfold s10_routes. apply ld_app; [apply ld_flat; intros; apply ld_aux|].
  set (b1 := V R 1). set (b2 := V R 2). assert (C1 : content b1) by reflexivity. assert (C2 : content b2) by reflexivity.
  set (tail := nearer HStat ++ _ ++ _). assert (Lt : landed tail).
  { unfold tail. apply ld_app; [apply ld_nearer|]. apply ld_app; [|apply ld_flat; intros; apply ld_route].
    apply ld_flat. intros x _. apply ld_flat. intros y Hy. apply ld_mk. cbn in Hy. destruct Hy as [<-|[<-|[<-|[]]]]; reflexivity. }
  clearbody tail. destruct (further_ret routes); cbn [unless_ app].
  { set (r := down_edges b2 ++ down_edges b1 ++ ins_edges b2 ++ ins_edges b1). assert (Lr : landed r).
    { intros a b H N. unfold r in *. repeat (apply in_app_iff in H as [H|H]).
      - destruct H as [H|[]]. injection H as <- <-. destruct (N C2).
      - destruct H as [H|[]]. injection H as <- <-. destruct (N C1).
      - pose proof (ld_ins b2 C2 a b H N) as Q. do 2 (apply in_app_iff; right). apply in_app_iff. left. exact Q.
      - pose proof (ld_ins b1 C1 a b H N) as Q. do 3 (apply in_app_iff; right). exact Q. }
    pose proof (ld_app _ _ Lr Lt) as L. unfold r in L. rewrite <- !app_assoc in L. exact L. }
  set (r := mk_edge b2 b1 ++ down_edges b2 ++ down_edges b1 ++ mk_edge (down_ b2) (down_ b1) ++ ins_edges b2 ++ ins_edges b1 ++ mk_edge (ins_ b2) (ins_ b1)).
  assert (Lr : landed r).
  { intros a b H N. unfold r in *.
    assert (M : forall s t, ng t = TV -> forall x y, In (x,y) (mk_edge s t) -> ng y = TV).
    { intros s t T x y Q. apply mk_is in Q as [-> ->]. exact T. }
    repeat (apply in_app_iff in H as [H|H]).
    - destruct (N (M b2 b1 C1 _ _ H)).
    - destruct H as [H|[]]. injection H as <- <-. destruct (N C2).
    - destruct H as [H|[]]. injection H as <- <-. destruct (N C1).
    - apply mk_is in H as [-> ->]. apply (land_down b1); [exact C1|]. do 2 apply incl_appr. apply incl_appl, incl_refl.
    - pose proof (ld_ins b2 C2 a b H N) as Q. do 4 (apply in_app_iff; right). apply in_app_iff. left. exact Q.
    - pose proof (ld_ins b1 C1 a b H N) as Q. do 5 (apply in_app_iff; right). apply in_app_iff. left. exact Q.
    - apply mk_is in H as [-> ->]. apply (land_ins b1); [exact C1|]. do 5 apply incl_appr. apply incl_appl, incl_refl. }
  pose proof (ld_app _ _ Lr Lt) as L. unfold r in L. rewrite <- !app_assoc in L. exact L. Qed.
Lemma ld_edges_put : forall xs c, Forall content xs -> landed (put_edges xs c).
Proof. intros xs c C. unfold put_edges. destruct (Nat.eqb (nd c) 0); [apply ld_copy; [exact C|apply ct_of, shifted_view]|apply ld_store; exact C]. Qed.
End WithTable.

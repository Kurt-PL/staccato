(** Naturality.v -- the functions that make edges commute with an injective renaming of holders: they look at a holder only through equality
    ([mk_edge]) and never at its frame number. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Renaming ModuleInline.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Section Natural.
  Variable rh : hid -> hid.
  Hypothesis rh_inj : forall a b, rh a = rh b -> a = b.
  Hypothesis rh_stat : rh HStat = HStat.
  Notation rn := (Renaming.rn rh).
  Notation re := (Renaming.re rh).
  Notation mre := (map re).
  Notation mrn := (map rn).

  Lemma rn_eqb : forall a b, node_eqb (rn a) (rn b) = node_eqb a b.
  Proof. intros a b. apply Bool.eq_iff_eq_true. rewrite !node_eqb_spec. split; [apply Renaming.rn_inj; exact rh_inj|congruence]. Qed.
  Lemma mk_nat : forall a b, mk_edge (rn a) (rn b) = mre (mk_edge a b).
  Proof. intros. unfold mk_edge. rewrite rn_eqb. destruct (node_eqb a b); reflexivity. Qed.
  Lemma ins_node_nat : forall n, ins_ (rn n) = rn (ins_ n).
  Proof. intro n. unfold ins_, isI. cbn [Renaming.rn ng nh nd]. destruct (tag_eqb (ng n) TI); reflexivity. Qed.
  Lemma ins_nat : forall n, ins_edges (rn n) = mre (ins_edges n).
  Proof. intro n. unfold ins_edges. rewrite ins_node_nat. change (isI (rn n)) with (isI n). destruct (isI n); reflexivity. Qed.
  Lemma down_nat : forall n, down_edges (rn n) = mre (down_edges n).
  Proof. reflexivity. Qed.
  Lemma copy1_nat : forall x y, copy1 (rn x) (rn y) = mre (copy1 x y).
  Proof. intros x y. unfold copy1. rewrite map_app. f_equal; [apply mk_nat|]. change (nd (rn y)) with (nd y). destruct (Nat.ltb 0 (nd y)); [|reflexivity].
    rewrite !map_app, !ins_nat, !ins_node_nat, mk_nat.
    change (down_ (rn x)) with (rn (down_ x)). change (down_ (rn y)) with (rn (down_ y)). rewrite (mk_nat (down_ x)). reflexivity. Qed.
  Lemma copy_nat : forall xs ys, s3_copy (mrn xs) (mrn ys) = mre (s3_copy xs ys).
  Proof. unfold s3_copy. induction xs as [|x r IH]; intros [|y s]; cbn [map combine flat_map]; try reflexivity.
    cbn [fst snd]. rewrite map_app, copy1_nat, IH. reflexivity. Qed.
  Lemma store_nat : forall xs k cell, store_from k (mrn xs) (rn cell) = mre (store_from k xs cell).
  Proof. induction xs as [|x r IH]; intros k cell; [reflexivity|]. cbn [map store_from].
    change (V (nh (rn cell)) (Nat.min (nd (rn cell) + k) 2)) with (rn (V (nh cell) (Nat.min (nd cell + k) 2))).
    set (y := V (nh cell) (Nat.min (nd cell + k) 2)).
    rewrite !map_app, ins_nat, ins_node_nat, mk_nat, IH. f_equal. f_equal. f_equal.
    destruct (Nat.ltb 0 k); [|reflexivity]. rewrite !map_app, ins_nat, down_nat, ins_node_nat.
    change (down_ (rn y)) with (rn (down_ y)). rewrite mk_nat. reflexivity. Qed.
  Lemma s3_store_nat : forall xs cell, s3_store (mrn xs) (rn cell) = mre (s3_store xs cell).
  Proof. intros. apply store_nat. Qed.
  Lemma through_nat : forall t v, s3_through (mrn t) (rn v) = mre (s3_through t v).
  Proof. intros t v. unfold s3_through. induction t as [|a r IH]; [reflexivity|]. cbn [map flat_map]. rewrite map_app, mk_nat, IH. reflexivity. Qed.
  Lemma nodes_nat : forall h, nodes (rh h) = mrn (nodes h).
  Proof. reflexivity. Qed.
  Lemma view_nat : forall c, view (rn c) = mrn (view c).
  Proof. reflexivity. Qed.
  Lemma stat_nat : mrn STAT = STAT.
  Proof. unfold STAT, nodes, V, Renaming.rn. cbn. rewrite rh_stat. reflexivity. Qed.
  Lemma put_edges_nat : forall xs c, put_edges (mrn xs) (rn c) = mre (put_edges xs c).
  Proof. intros. unfold put_edges. change (nd (rn c)) with (nd c). destruct (Nat.eqb (nd c) 0); [rewrite view_nat; apply copy_nat|apply s3_store_nat]. Qed.
  Lemma of_value_nat : forall t e, of_value t (mre e) = mre (of_value t e).
  Proof. intros. unfold of_value. destruct (carries t); reflexivity. Qed.
  Lemma V_nat : forall h d, V (rh h) d = rn (V h d). Proof. reflexivity. Qed.
  Lemma nearer_nat : forall h, nearer (rh h) = mre (nearer h).
  Proof. intro h. unfold nearer. cbv zeta. rewrite !V_nat. set (b1 := V h 1). set (b2 := V h 2).
    change (down_ (rn b2)) with (rn (down_ b2)). change (down_ (rn b1)) with (rn (down_ b1)).
    rewrite !map_app, !down_nat, !ins_nat, !ins_node_nat, !mk_nat. reflexivity. Qed.
  Lemma aux_nat : forall h, aux_edges (rh h) = mre (aux_edges h).
  Proof. intro h. unfold aux_edges. rewrite !V_nat, !map_app, !down_nat, !ins_nat. reflexivity. Qed.
  Lemma dest_store_nat : forall xs h l, dest_store (mrn xs) (rh h) l = mre (dest_store xs h l).
  Proof. intros. unfold dest_store. rewrite !V_nat, !s3_store_nat, map_app. destruct (Nat.eqb l 3), (Nat.leb 2 l); reflexivity. Qed.

  Definition ren_A (A:list (nat*hid)) : list (nat*hid) := map (fun p => (fst p, rh (snd p))) A.
  Lemma alook_ren : forall A p, alook_ (ren_A A) p = option_map rh (alook_ A p).
  Proof. intros A p. unfold alook_, ren_A. induction A as [|q r IH]; [reflexivity|]. cbn [map find fst]. destruct (Nat.eqb (fst q) p); [reflexivity|exact IH]. Qed.
  Lemma nth_node_nat : forall l k, nth_node (mrn l) k = rn (nth_node l k).
  Proof. intros. unfold nth_node. assert (E : rn (V HStat 2) = V HStat 2) by (unfold Renaming.rn, V; cbn; rewrite rh_stat; reflexivity).
    rewrite <- E at 1. apply map_nth. Qed.
  Lemma flat_map_nat : forall (X:Type) (f g:X -> list edge) l, (forall x, In x l -> g x = mre (f x)) -> flat_map g l = mre (flat_map f l).
  Proof. intros X f g l. induction l as [|x r IH]; intro H; [reflexivity|]. cbn [flat_map]. rewrite map_app, (H x (or_introl eq_refl)), IH; [reflexivity|].
    intros y Hy. apply H. right. exact Hy. Qed.
  Lemma route_nat : forall A R st, route_edges (ren_A A) (rh R) st = mre (route_edges A R st).
  Proof. intros A R [s t]. unfold route_edges.
    set (src := match s with SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
    assert (Es : match s with SlP p l => match alook_ (ren_A A) p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end
                 = option_map (fun q => (mrn (fst q), snd q)) src).
    { unfold src. destruct s as [p l|l|]; [rewrite alook_ren; destruct (alook_ A p); reflexivity|reflexivity|cbn [option_map fst snd]; rewrite stat_nat; reflexivity]. }
    rewrite Es. destruct src as [[sl f]|]; [|reflexivity]. cbn [option_map fst snd]. cbv zeta. apply flat_map_nat. intros k _. rewrite !nth_node_nat.
    change [rn (nth_node sl k); rn (nth_node sl (Nat.min (k + 1) 2)); rn (nth_node sl 2)]
      with (mrn [nth_node sl k; nth_node sl (Nat.min (k + 1) 2); nth_node sl 2]).
    destruct t as [p l|l|].
    - rewrite alook_ren. destruct (alook_ A p); [cbn [option_map]; apply dest_store_nat|reflexivity].
    - destruct (Nat.eqb l 0); [rewrite nodes_nat; apply copy_nat|apply dest_store_nat].
    - rewrite <- stat_nat at 1. apply copy_nat. Qed.
  (** (10),(12): the routes of a call, on renamed arguments and result *)
  Theorem routes_nat : forall h A R, call_routes h (ren_A A) (rh R) = mre (call_routes h A R).
  Proof. intros h A R. unfold call_routes, s10_routes. set (rs := s12_routes h). cbv zeta.
    rewrite !V_nat. change (down_ (rn (V R 2))) with (rn (down_ (V R 2))). change (down_ (rn (V R 1))) with (rn (down_ (V R 1))).
    rewrite !map_app, !down_nat, !ins_nat, !ins_node_nat, !mk_nat.
    assert (N : flat_map (fun p => aux_edges (snd p)) (ren_A A) = mre (flat_map (fun p => aux_edges (snd p)) A)).
    { unfold ren_A. induction A as [|p r IH]; [reflexivity|]. cbn [map flat_map snd]. rewrite map_app, aux_nat, IH. reflexivity. }
    rewrite N.
    assert (S : nearer HStat = mre (nearer HStat)) by (rewrite <- nearer_nat, rh_stat; reflexivity).
    assert (C : flat_map (fun x => flat_map (fun y => mk_edge x y) STAT) STAT = mre (flat_map (fun x => flat_map (fun y => mk_edge x y) STAT) STAT)).
    { assert (I : forall n, In n STAT -> rn n = n).
      { intros n Hn. unfold STAT, nodes in Hn. destruct Hn as [<-|[<-|[<-|[]]]]; unfold Renaming.rn, V; cbn; rewrite rh_stat; reflexivity. }
      apply flat_map_nat. intros x Hx. apply flat_map_nat. intros y Hy. rewrite <- mk_nat, (I x Hx), (I y Hy). reflexivity. }
    assert (F : flat_map (route_edges (ren_A A) (rh R)) rs = mre (flat_map (route_edges A R) rs)) by (apply flat_map_nat; intros st _; apply route_nat).
    assert (U : forall b l, mre (unless_ b l) = unless_ b (mre l)) by (intros [] l; reflexivity). rewrite !U. rewrite <- S, <- C, F. reflexivity. Qed.
End Natural.

(* a renaming that is not injective does not commute: the guard of [mk_edge] *)
Example nat_neg : let rh := fun _ : hid => HStat in mk_edge (rn rh (V HStat 0)) (rn rh (V HRet 0)) <> map (re rh) (mk_edge (V HStat 0) (V HRet 0)).
Proof. cbn. discriminate. Qed.
End WithTable.

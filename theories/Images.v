(** Images.v -- the edges of one body as images of the edges of another, under a map of holders that keeps [static]: for the instance of a generic
    body ([InstanceWalkRel]) and for a dispatcher ([Dispatcher]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule FactMaps CrossRoutes.
Import ListNotations.
Set Implicit Arguments.

Section Img.
Context {TB:Table}.
Variable hm : hid -> hid.
Hypothesis hm_stat : hm HStat = HStat.
Abbreviation nm := (FactMaps.nm hm).
Definition img (e f:list edge) : Prop := forall a b, In (a,b) e -> In (nm a, nm b) f \/ nm a = nm b.
Lemma img_dep : forall e f F a b, img e f -> incl f F -> In (a,b) e -> depends F (nm a) (nm b).
Proof. intros e f F a b H I K. destruct (H a b K) as [J|J]; [apply rt_step, I, J|rewrite J; apply rt_refl]. Qed.
Lemma img_nil : forall f, img [] f. Proof. intros f a b []. Qed.
Lemma img_app : forall e1 e2 f1 f2, img e1 f1 -> img e2 f2 -> img (e1 ++ e2) (f1 ++ f2).
Proof. intros e1 e2 f1 f2 H1 H2 a b K. rewrite in_app_iff. apply in_app_iff in K as [K|K]; [destruct (H1 a b K)|destruct (H2 a b K)]; auto. Qed.
Lemma img_flat : forall (A B:Type) (g:A -> B) (f:A -> list edge) (f':B -> list edge) l, (forall x, In x l -> img (f x) (f' (g x))) ->
  img (flat_map f l) (flat_map f' (map g l)).
Proof. intros A B g f f' l H. induction l as [|x r IH]; [apply img_nil|]. cbn [flat_map map]. apply img_app; [apply H; left; reflexivity|].
  apply IH. intros. apply H. right. assumption. Qed.
Lemma img_mk : forall a b, img (mk_edge a b) (mk_edge (nm a) (nm b)).
Proof. intros a b c d H. unfold mk_edge in H. destruct (node_eqb a b); [destruct H|]. destruct H as [H|[]]. injection H as <- <-.
  unfold mk_edge. destruct (node_eqb (nm a) (nm b)) eqn:Q; [right; apply node_eqb_spec; exact Q|left; left; reflexivity]. Qed.
Lemma img_same : forall e f, (forall a b, In (a,b) e -> In (nm a, nm b) f) -> img e f.
Proof. intros e f H a b K. left. apply H, K. Qed.
Lemma img_down : forall n, img (down_edges n) (down_edges (nm n)).
Proof. intro n. apply img_same. intros a b [H|[]]. injection H as <- <-. left. reflexivity. Qed.
Lemma ins_nm : forall n, nm (ins_ n) = ins_ (nm n).
Proof. intro n. unfold ins_. change (isI (nm n)) with (isI n). destruct (isI n); reflexivity. Qed.
Lemma img_ins : forall n, img (ins_edges n) (ins_edges (nm n)).
Proof. intro n. apply img_same. intros a b H. unfold ins_edges in *. change (isI (nm n)) with (isI n). destruct (isI n); [destruct H|].
  cbn [In] in H |- *. destruct H as [H|[H|[H|[]]]]; injection H as <- <-; rewrite <- ?ins_nm; unfold FactMaps.nm, ins_, down_; cbn [nh nd ng]; auto. Qed.
Lemma img_copy1 : forall x y, img (copy1 x y) (copy1 (nm x) (nm y)).
Proof. intros x y. unfold copy1. apply img_app; [apply img_mk|]. change (nd (nm y)) with (nd y). destruct (Nat.ltb 0 (nd y)); [|apply img_nil].
  repeat apply img_app; auto using img_ins, img_down.
  - rewrite <- !ins_nm. apply img_mk.
  - apply (@img_mk (down_ x) (down_ y)). Qed.
Lemma img_copy : forall xs ys, img (s3_copy xs ys) (s3_copy (map nm xs) (map nm ys)).
Proof. intros xs. induction xs as [|x r IH]; intros [|y t]; try apply img_nil. unfold s3_copy. cbn [map combine flat_map fst snd].
  apply img_app; [apply img_copy1|apply IH]. Qed.
Lemma img_store_from : forall xs k cell, img (store_from k xs cell) (store_from k (map nm xs) (nm cell)).
Proof. induction xs as [|x r IH]; intros k cell; [apply img_nil|]. cbn [map store_from]. change (nd (nm cell)) with (nd cell).
  set (y := V (nh cell) (Nat.min (nd cell + k) 2)). change (V (nh (nm cell)) (Nat.min (nd cell + k) 2)) with (nm y).
  apply img_app; [apply img_ins|]. apply img_app; [rewrite <- ins_nm; apply img_mk|]. apply img_app; [|apply IH].
  destruct (Nat.ltb 0 k); [|apply img_nil]. apply img_app; [apply img_ins|]. apply img_app; [apply img_down|].
  rewrite <- ins_nm. apply (@img_mk (down_ y) (ins_ x)). Qed.
Lemma img_store : forall xs cell, img (s3_store xs cell) (s3_store (map nm xs) (nm cell)).
Proof. intros. apply img_store_from. Qed.
Lemma img_dest : forall xs h l, img (dest_store xs h l) (dest_store (map nm xs) (hm h) l).
Proof. intros xs h l. unfold dest_store. apply img_app.
  - destruct (Nat.eqb l 3); [apply img_nil|apply (@img_store xs (V h 1))].
  - destruct (Nat.leb 2 l); [apply (@img_store xs (V h 2))|apply img_nil]. Qed.
Lemma img_through : forall t v, img (s3_through t v) (s3_through (map nm t) (nm v)).
Proof. intros t v. induction t as [|a r IH]; [apply img_nil|]. unfold s3_through. cbn [map flat_map]. apply img_app; [apply img_mk|apply IH]. Qed.
Lemma img_aux : forall h, img (aux_edges h) (aux_edges (hm h)).
Proof. intro h. exact (img_app (@img_ins (V h 1)) (img_app (@img_down (V h 1)) (img_app (@img_ins (V h 2)) (@img_down (V h 2))))). Qed.
Lemma nm_stat : forall d g, nm (mkN HStat d g) = mkN HStat d g.
Proof. intros. unfold FactMaps.nm. cbn [nh nd ng]. rewrite hm_stat. reflexivity. Qed.
Lemma img_nearer : img (nearer HStat) (nearer HStat).
Proof. assert (E : nearer HStat = nearer (hm HStat)) by (rewrite hm_stat; reflexivity). rewrite E at 2. exact (img_app (@img_mk (V HStat 2) (V HStat 1)) (img_app (@img_down (V HStat 2)) (img_app (@img_down (V HStat 1)) (img_app (@img_mk (down_ (V HStat 2)) (down_ (V HStat 1))) (img_app (@img_ins (V HStat 2)) (img_app (@img_ins (V HStat 1)) (img_app (@img_mk (ins_ (V HStat 2)) (ins_ (V HStat 1))) (img_app (@img_mk (V HStat 1) (ins_ (V HStat 1))) (img_app (@img_mk (V HStat 2) (ins_ (V HStat 2))) (@img_mk (V HStat 2) (ins_ (V HStat 1)))))))))))). Qed.
Lemma nm_nth : forall l k, nth_node (map nm l) k = nm (nth_node l k).
Proof. intros l k. unfold nth_node. assert (E : nm (V HStat 2) = V HStat 2) by apply nm_stat. rewrite <- E at 1. apply map_nth. Qed.
Lemma map_stat : map nm STAT = STAT.
Proof. unfold STAT, nodes, V. cbn [map]. rewrite !nm_stat. reflexivity. Qed.

(** the routes: those of the instance are among the preimages of the generic ones *)
Lemma img_route : forall (kp:nat->nat) (A' A:list (nat*hid)) R Rt s t,
  (forall p h, alook_ A' p = Some h -> alook_ A (kp p) = Some (hm h)) -> hm R = Rt ->
  img (route_edges A' R (s,t)) (route_edges A Rt (ksl kp s, ksl kp t)).
Proof. intros kp A' A0 R Rt s t HA HR. subst Rt. unfold route_edges.
  set (src' := match s with SlP p l => match alook_ A' p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
  set (src := match ksl kp s with SlP p l => match alook_ A0 p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
  assert (Q : src' = None \/ exists l f, src' = Some (l,f) /\ src = Some (map nm l, f)).
  { unfold src, src'. destruct s as [p l|l|]; cbn [ksl].
    - destruct (alook_ A' p) as [h|] eqn:E; [|left; reflexivity]. right. rewrite (HA _ _ E). exists (nodes h), (Nat.min l 2). split; reflexivity.
    - left. reflexivity.
    - right. exists STAT, 0. split; [reflexivity|rewrite map_stat; reflexivity]. }
  destruct Q as [->|(l0 & f & -> & ->)]; [apply img_nil|]. cbv zeta.
  rewrite <- (map_id (seq f (3 - f))) at 2. apply img_flat. intros k _.
  rewrite !nm_nth. set (y := [nth_node l0 k; nth_node l0 (Nat.min (k+1) 2); nth_node l0 2]).
  change [nm (nth_node l0 k); nm (nth_node l0 (Nat.min (k+1) 2)); nm (nth_node l0 2)] with (map nm y).
  destruct t as [p l|l|]; cbn [ksl].
  - destruct (alook_ A' p) as [h|] eqn:E; [|apply img_nil]. rewrite (HA _ _ E). apply img_dest.
  - destruct (Nat.eqb l 0); [exact (img_copy y (nodes R))|exact (img_dest y R l)].
  - rewrite <- map_stat at 2. apply img_copy. Qed.
Lemma img_s10 : forall (kp:nat->nat) rs' rs (A' A:list (nat*hid)) R Rt,
  (forall p h, alook_ A' p = Some h -> alook_ A (kp p) = Some (hm h)) -> hm R = Rt ->
  (forall a b, In (a,b) rs' -> In (ksl kp a, ksl kp b) rs) -> further_ret rs' = further_ret rs ->
  (forall p, In p A' -> exists q, In q A /\ snd q = hm (snd p)) ->
  img (s10_routes rs' A' R) (s10_routes rs A Rt).
Proof. intros kp rs' rs A' A0 R Rt HA HR HRS FU HS. subst Rt. unfold s10_routes. rewrite FU.
  assert (U : forall b e f, img e f -> img (unless_ b e) (unless_ b f)) by (intros [] e f K; [apply img_nil|exact K]).
  apply img_app.
  { intros a b K. apply in_flat_map in K as (p & Ip & K). destruct (HS p Ip) as (q & Iq & Eq).
    destruct (@img_aux (snd p) a b K) as [J|J]; [left|right; exact J]. apply in_flat_map. exists q. rewrite Eq. auto. }
  apply img_app; [apply U; exact (@img_mk (V R 2) (V R 1))|].
  apply img_app; [exact (@img_down (V R 2))|]. apply img_app; [exact (@img_down (V R 1))|].
  apply img_app; [apply U; exact (@img_mk (down_ (V R 2)) (down_ (V R 1)))|].
  apply img_app; [exact (@img_ins (V R 2))|]. apply img_app; [exact (@img_ins (V R 1))|].
  apply img_app; [apply U; assert (Z : mk_edge (ins_ (V (hm R) 2)) (ins_ (V (hm R) 1)) = mk_edge (nm (ins_ (V R 2))) (nm (ins_ (V R 1)))) by reflexivity; rewrite Z; apply img_mk|].
  apply img_app; [apply img_nearer|]. apply img_app.
  - intros a b K. left. apply in_flat_map in K as (x & X & K). apply in_flat_map in K as (y & Y & K).
    assert (Z : a = x /\ b = y) by (unfold mk_edge in K; destruct (node_eqb x y); [destruct K|destruct K as [K|[]]; injection K as <- <-; auto]).
    destruct Z as [-> ->]. apply in_flat_map. exists x. split; [exact X|]. apply in_flat_map. exists y. split; [exact Y|].
    replace (nm x) with x by (destruct X as [<-|[<-|[<-|[]]]]; symmetry; apply nm_stat). replace (nm y) with y by (destruct Y as [<-|[<-|[<-|[]]]]; symmetry; apply nm_stat). exact K.
  - intros a b K. apply in_flat_map in K as ([s t] & I & K). destruct (@img_route kp A' A0 R (hm R) s t HA eq_refl a b K) as [J|J]; [left|right; exact J].
    apply in_flat_map. exists (ksl kp s, ksl kp t). split; [apply HRS, I|exact J]. Qed.
End Img.

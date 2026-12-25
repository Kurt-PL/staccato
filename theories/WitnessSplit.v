(** WitnessSplit.v -- the witnesses of the holds and (11) of the unfolding, from the shape of K (SummaryShape.v) and the path lemma (PathLemma.v). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline DepthClosure PathLemma WalkShape WalkKeepsShape SummaryShape.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

Lemma Forall2_combine_in : forall X Y (R:X -> Y -> Prop) l l', Forall2 R l l' -> forall a b, In (a,b) (combine l l') -> R a b.
Proof. intros X Y R l l' H. induction H as [|a b l l' Hab H IH]; intros x y I; [destruct I|]. destruct I as [I|I]; [injection I as <- <-; exact Hab|exact (IH _ _ I)]. Qed.
Lemma Forall2_pair : forall X Y (R:X -> Y -> Prop) l l', Forall2 R l l' -> forall b, In b l' -> exists a, In (a,b) (combine l l').
Proof. intros X Y R l l' H. induction H as [|a b l l' Hab H IH]; intros y I; [destruct I|]. destruct I as [<-|I]; [exists a; left; reflexivity|].
  destruct (IH y I) as (z & Hz). exists z. right. exact Hz. Qed.
Lemma ord_pairs : forall rs, ForallOrdPairs before rs -> forall (L:list inst) p q, In p (combine rs L) -> In q (combine rs L) ->
  p = q \/ before (fst p) (fst q) \/ before (fst q) (fst p).
Proof. intros rs H. induction H as [|a l Ha Hl IH]; intros L p q Ip Iq; [destruct Ip|]. destruct L as [|x L]; [destruct Ip|].
  rewrite Forall_forall in Ha. destruct Ip as [<-|Ip], Iq as [<-|Iq].
  - left. reflexivity.
  - right. left. destruct q as [r y]. exact (Ha _ (in_combine_l _ _ _ _ Iq)).
  - right. right. destruct p as [r y]. exact (Ha _ (in_combine_l _ _ _ _ Ip)).
  - exact (IH L p q Ip Iq). Qed.

(** what [wf] and [fbad = false] give the facts about immortal loci (the predicate [o3]) *)
Definition weak (m:mode) : bool := match m with MX | MV => false | _ => true end.
Definition o3 (w:facts) : Prop :=
  (forall i a, nth_error (fA w) i = Some a -> abase a = BStat -> weak (amode a) = true) /\
  (forall h, In h (fH w) -> (hbase h = BStat -> kx (htr h) = false) /\ (hborn h = None -> hbase h = BStat)).

(* ---------- the seen edges ---------- *)
Lemma seen_shape : forall A R a b, In (a,b) (seen_edges A R) ->
  exists h n, In h (HStat :: map snd A ++ [R]) /\ (n = V h 1 \/ n = V h 2) /\ (a = ins_ n /\ b = n \/ a = ins_ n /\ b = down_ n \/ a = down_ n /\ b = n).
Proof. intros A R a b H. unfold seen_edges in H. apply in_flat_map in H as (h & Ih & H). exists h.
  assert (K : forall n, In (a,b) (ins_edges n) -> isI n = false -> a = ins_ n /\ b = n \/ a = ins_ n /\ b = down_ n \/ a = down_ n /\ b = n).
  { intros n I N. unfold ins_edges in I. rewrite N in I. destruct I as [I|[I|[I|[]]]]; injection I as <- <-; auto. }
  repeat (apply in_app_iff in H as [H|H]).
  - exists (V h 1). split; [exact Ih|]. split; [left; reflexivity|apply K; [exact H|reflexivity]].
  - destruct H as [H|[]]. injection H as <- <-. exists (V h 1). split; [exact Ih|]. split; [left; reflexivity|auto].
  - exists (V h 2). split; [exact Ih|]. split; [right; reflexivity|apply K; [exact H|reflexivity]].
  - destruct H as [H|[]]. injection H as <- <-. exists (V h 2). split; [exact Ih|]. split; [right; reflexivity|auto]. Qed.
Lemma seen_good : forall A R, good (seen_edges A R).
Proof. intros A R. assert (C : closed (seen_edges A R)).
  { unfold seen_edges. apply closed_flat. intros h _.
    assert (I : forall d, closed (ins_edges (V h d))) by (intros d a c H T; exact (@ins_ans _ (V h d) eq_refl a c H T)).
    assert (D : forall d, closed (down_edges (V h d))) by (intros d a c H T; exact (@down_ans _ (V h d) eq_refl a c H T)).
    repeat apply closed_app; auto. }
  constructor; [exact C| | |]; intros a b H E; destruct (seen_shape _ _ _ _ H) as (h & n & _ & Hn & D);
    assert (Nn : nd n <> 0) by (destruct Hn as [-> | ->]; discriminate);
    assert (Cn : ng n = TV) by (destruct Hn as [-> | ->]; reflexivity);
    assert (Ni : ins_ n = mkN (nh n) (nd n) TI) by (unfold ins_, isI; rewrite Cn; reflexivity).
  - exfalso. rewrite E, Ni in D. destruct D as [[D _]|[[D _]|[D _]]]; [apply (f_equal nd) in D|apply (f_equal nd) in D|apply (f_equal ng) in D];
      cbn in D; congruence.
  - exfalso. rewrite E in D. destruct D as [[_ D]|[[_ D]|[_ D]]].
    + rewrite <- D in Cn. discriminate Cn.
    + apply (f_equal nd) in D. cbn in D. congruence.
    + rewrite <- D in Cn. discriminate Cn.
  - rewrite E, Ni in D. destruct D as [[_ D]|[[_ D]|[_ D]]].
    + exfalso. rewrite <- D in Cn. discriminate Cn.
    + exfalso. apply (f_equal ng) in D. discriminate D.
    + exfalso. rewrite <- D in Cn. discriminate Cn. Qed.
Lemma good_app : forall X Y, good X -> good Y -> good (X ++ Y).
Proof. intros X Y [A B C D] [E F G H]. constructor.
  - apply closed_app; assumption.
  - intros a b I. apply in_app_iff in I as [I|I]; [exact (B _ _ I)|exact (F _ _ I)].
  - intros a b I. apply in_app_iff in I as [I|I]; [exact (C _ _ I)|exact (G _ _ I)].
  - intros a b I Q. apply in_app_iff. apply in_app_iff in I as [I|I]; [left; exact (D _ _ I Q)|right; exact (H _ _ I Q)]. Qed.
Lemma eg_good : forall en w0 rs w l, eg en w0 rs w l -> good l.
Proof. intros en w0 rs w l (C & [E _] & Ld). constructor; [exact C| | |]; intros a b H Q; destruct (E _ _ H) as (_ & _ & S1 & S2).
  - exact (S1 Q).
  - exact (S2 Q).
  - rewrite Q in H. assert (N : ng (ins_ s0) <> TV) by discriminate. exact (Ld _ _ H N). Qed.
Lemma seen_in_s10 : forall r A R, incl (seen_edges A R) (s10_routes r A R).
Proof. intros r A R e H. unfold seen_edges in H. apply in_flat_map in H as (h & Ih & H). unfold s10_routes.
  assert (Nr : forall h, incl (ins_edges (V h 1) ++ down_edges (V h 1) ++ ins_edges (V h 2) ++ down_edges (V h 2)) (nearer h)).
  { intros k z I. unfold nearer. repeat (apply in_app_iff in I as [I|I]).
    - do 5 (apply in_app_iff; right). apply in_app_iff. left. exact I.
    - do 2 (apply in_app_iff; right). apply in_app_iff. left. exact I.
    - do 4 (apply in_app_iff; right). apply in_app_iff. left. exact I.
    - do 1 (apply in_app_iff; right). apply in_app_iff. left. exact I. }
  destruct Ih as [<-|Ih].
  - do 8 (apply in_app_iff; right). apply in_app_iff. left. exact (Nr _ _ H).
  - apply in_app_iff in Ih as [Ih|[<-|[]]].
    + apply in_app_iff. left. apply in_map_iff in Ih as (p & <- & Ip). apply in_flat_map. exists p. split; [exact Ip|exact H].
    + repeat (apply in_app_iff in H as [H|H]).
      * do 6 (apply in_app_iff; right). apply in_app_iff. left. exact H.
      * do 3 (apply in_app_iff; right). apply in_app_iff. left. exact H.
      * do 5 (apply in_app_iff; right). apply in_app_iff. left. exact H.
      * do 2 (apply in_app_iff; right). apply in_app_iff. left. exact H. Qed.
(** nothing leads into a content node of an argument but its own two auxiliary nodes: the routes of a call, and what the invoker sees, store
    into a parameter and never copy into it *)
Definition into_own (X:list edge) (b:node) : Prop := forall a, In (a,b) X -> a = ins_ b \/ a = down_ b.
Lemma into_nil : forall b, into_own [] b. Proof. intros b a []. Qed.
Lemma into_app : forall X Y b, into_own X b -> into_own Y b -> into_own (X ++ Y) b.
Proof. intros X Y b A B a I. apply in_app_iff in I as [I|I]; [exact (A _ I)|exact (B _ I)]. Qed.
Lemma into_flat : forall {T} (f:T -> list edge) l b, (forall x, In x l -> into_own (f x) b) -> into_own (flat_map f l) b.
Proof. intros T f l b H a I. apply in_flat_map in I as (x & Ix & I). exact (H x Ix a I). Qed.
Lemma into_mk : forall x y b, y <> b -> into_own (mk_edge x y) b.
Proof. intros x y b N a I. apply mk_is in I as [_ Q]. destruct (N (eq_sym Q)). Qed.
Lemma into_down_edges : forall n b, ng b = TV -> into_own (down_edges n) b.
Proof. intros n b C a [I|[]]. injection I as <- <-. right. reflexivity. Qed.
Lemma into_ins_edges : forall n b, ng b = TV -> into_own (ins_edges n) b.
Proof. intros n b C a I. unfold ins_edges in I. destruct (isI n) eqn:N; [destruct I|]. destruct I as [I|[I|[I|[]]]]; injection I as <- <-.
  - left. reflexivity.
  - discriminate C.
  - right. reflexivity. Qed.
Lemma ng_ins : forall n, ng (ins_ n) = TI.
Proof. intros [h d g]. destruct g; reflexivity. Qed.
Lemma ne_tag : forall a b, ng a <> ng b -> a <> b. Proof. intros a b N E. apply N. rewrite E. reflexivity. Qed.
Lemma into_copy1 : forall x y p d, y <> V (HArg 0 0 p) d -> into_own (copy1 x y) (V (HArg 0 0 p) d).
Proof. intros x y p d N. unfold copy1. apply into_app; [apply into_mk; exact N|]. destruct (Nat.ltb 0 (nd y)); [|apply into_nil].
  repeat (apply into_app); try (apply into_ins_edges; reflexivity); try (apply into_down_edges; reflexivity); apply into_mk; apply ne_tag.
  - rewrite ng_ins. discriminate.
  - discriminate. Qed.
Lemma into_copy : forall xs ys p d, (forall y, In y ys -> nh y <> HArg 0 0 p) -> into_own (s3_copy xs ys) (V (HArg 0 0 p) d).
Proof. intros xs ys p d H. unfold s3_copy. apply into_flat. intros [x y] I. apply into_copy1. intro E.
  apply in_combine_r in I. exact (H _ I (f_equal nh E)). Qed.
Lemma into_store : forall xs k c p d, into_own (store_from k xs c) (V (HArg 0 0 p) d).
Proof. intro xs. induction xs as [|x r IH]; intros k c p d; cbn [store_from]; [apply into_nil|]. cbv zeta.
  apply into_app; [apply into_ins_edges; reflexivity|]. apply into_app. { apply into_mk. apply ne_tag. rewrite ng_ins. discriminate. }
  apply into_app; [|apply IH]. destruct (Nat.ltb 0 k); [|apply into_nil].
  apply into_app; [apply into_ins_edges; reflexivity|]. apply into_app; [apply into_down_edges; reflexivity|]. apply into_mk. apply ne_tag. rewrite ng_ins. discriminate. Qed.
Lemma into_dest : forall y h l p d, into_own (dest_store y h l) (V (HArg 0 0 p) d).
Proof. intros. unfold dest_store, s3_store. apply into_app; [destruct (Nat.eqb l 3); [apply into_nil|apply into_store]|]. destruct (Nat.leb 2 l); [apply into_store|apply into_nil]. Qed.
Lemma into_route : forall A R st p d, (forall p0, R <> HArg 0 0 p0) -> into_own (route_edges A R st) (V (HArg 0 0 p) d).
Proof. intros A R [s t] p d NR. unfold route_edges.
  destruct (match s with SlStatic => _ | SlP _ _ => _ | SlRet _ => _ end) as [[src first]|]; [|apply into_nil].
  apply into_flat. intros k _. cbv zeta. destruct t as [q l|l|].
  - destruct (alook_ A q); [apply into_dest|apply into_nil].
  - destruct (Nat.eqb l 0); [|apply into_dest]. apply into_copy. intros y [<-|[<-|[<-|[]]]]; cbn; apply NR.
  - apply into_copy. intros y [<-|[<-|[<-|[]]]]; discriminate. Qed.
Lemma into_aux_edges : forall h b, ng b = TV -> into_own (aux_edges h) b.
Proof. intros h b C. unfold aux_edges. repeat (apply into_app); try (apply into_ins_edges; exact C); apply into_down_edges; exact C. Qed.
Lemma into_seen : forall A R p d, into_own (seen_edges A R) (V (HArg 0 0 p) d).
Proof. intros. unfold seen_edges. apply into_flat. intros h _. apply (@into_aux_edges h). reflexivity. Qed.
Lemma into_s10 : forall routes A p d, into_own (s10_routes routes A HRet) (V (HArg 0 0 p) d).
Proof. intros routes A p d. set (b := V (HArg 0 0 p) d). assert (C : ng b = TV) by reflexivity.
  assert (NV : forall h e, h <> HArg 0 0 p -> V h e <> b). { intros h e N E. apply N. apply (f_equal nh) in E. exact E. }
  unfold s10_routes. apply into_app; [apply into_flat; intros; apply into_aux_edges; exact C|].
  apply into_app; [unfold unless_; destruct (further_ret routes); [apply into_nil|apply into_mk, NV; discriminate]|]. apply into_app; [apply into_down_edges; exact C|]. apply into_app; [apply into_down_edges; exact C|].
  apply into_app; [unfold unless_; destruct (further_ret routes); [apply into_nil|apply into_mk, ne_tag; discriminate]|]. apply into_app; [apply into_ins_edges; exact C|]. apply into_app; [apply into_ins_edges; exact C|].
  apply into_app. { unfold unless_; destruct (further_ret routes); [apply into_nil|apply into_mk, ne_tag; rewrite ng_ins; discriminate]. }
  apply into_app.
  { unfold nearer. cbv zeta. repeat (apply into_app); try (apply into_down_edges; exact C); try (apply into_ins_edges; exact C);
      apply into_mk; try (apply NV; discriminate); apply ne_tag; rewrite ?ng_ins; discriminate. }
  apply into_app.
  { apply into_flat. intros x _. apply into_flat. intros y Hy. apply into_mk. destruct Hy as [<-|[<-|[<-|[]]]]; apply NV; discriminate. }
  apply into_flat. intros st _. apply into_route. discriminate. Qed.
(** so whatever reaches such a node from outside has been stored there, and goes down from there *)
Lemma into_down : forall X b, into_own X b -> In (ins_ b, down_ b) X -> forall a, depends X a b -> a <> b -> depends X a (down_ b).
Proof. intros X b O I a D N.
  assert (L : exists y, depends X a y /\ In (y,b) X).
  { apply clos_rt_rtn1 in D. inversion D as [E|y z S D' E]; [destruct (N E)|]. exists y. split; [apply clos_rtn1_rt; exact D'|exact S]. }
  destruct L as (y & D' & S). destruct (O _ S) as [-> | ->]; [|exact D']. clear D. rename D' into D. apply (@dep_trans X a (ins_ b) (down_ b) D). apply dep_edge. exact I. Qed.

(** the result, where nothing in it comes nearer: into its first level lead its own auxiliary nodes, and copies of the levels behind the immortal
    cell or behind a parameter, each of which goes down together with what it copies *)
Section Res.
Variable HS : list hid.
Definition src_node (a:node) : Prop := exists d, (d = 1 \/ d = 2) /\ (a = V HStat d \/ exists q, a = V (HArg 0 0 q) d /\ In (HArg 0 0 q) HS).
Definition into_res (X:list edge) : Prop := forall a, In (a, V HRet 1) X ->
  a = ins_ (V HRet 1) \/ a = down_ (V HRet 1) \/ (In (down_ a, down_ (V HRet 1)) X /\ src_node a).
Lemma res_own : forall X, into_own X (V HRet 1) -> into_res X.
Proof. intros X H a I. destruct (H a I) as [E|E]; auto. Qed.
Lemma res_app : forall X Y, into_res X -> into_res Y -> into_res (X ++ Y).
Proof. intros X Y A B a I. apply in_app_iff in I as [I|I]; [destruct (A _ I) as [E|[E|[E S]]]|destruct (B _ I) as [E|[E|[E S]]]]; auto;
    right; right; (split; [apply in_app_iff; auto|exact S]). Qed.
Lemma res_flat : forall {T} (f:T -> list edge) l, (forall x, In x l -> into_res (f x)) -> into_res (flat_map f l).
Proof. intros T f l H a I. apply in_flat_map in I as (x & Ix & I). destruct (H x Ix a I) as [E|[E|[E S]]]; auto.
  right. right. split; [apply in_flat_map; exists x; split; assumption|exact S]. Qed.
Lemma res_copy1 : forall x y, (y = V HRet 1 -> src_node x) -> into_res (copy1 x y).
Proof. intros x y H a I. unfold copy1 in *. apply in_app_iff in I as [I|I].
  - apply mk_is in I as [-> E]. symmetry in E. specialize (H E). subst y. right. right. split; [|exact H].
    apply in_app_iff. right. cbn [nd V Nat.ltb Nat.leb]. do 5 (apply in_app_iff; right). unfold mk_edge.
    assert (Q : node_eqb (down_ x) (down_ (V HRet 1)) = false).
    { destruct (node_eqb _ _) eqn:Q; [|reflexivity]. apply node_eqb_spec in Q. apply (f_equal nh) in Q. destruct H as (d & _ & [-> | (q & -> & _)]); discriminate Q. }
    rewrite Q. left. reflexivity.
  - assert (O : into_own (if Nat.ltb 0 (nd y) then ins_edges y ++ ins_edges x ++ mk_edge (ins_ y) (ins_ x) ++ down_edges x ++ down_edges y ++ mk_edge (down_ x) (down_ y) else []) (V HRet 1)).
    { destruct (Nat.ltb 0 (nd y)); [|apply into_nil]. repeat (apply into_app); try (apply into_ins_edges; reflexivity); try (apply into_down_edges; reflexivity);
        apply into_mk; apply ne_tag; rewrite ?ng_ins; discriminate. }
    destruct (O _ I) as [E|E]; auto. Qed.
Lemma res_copy : forall xs ys, (forall x y, In (x,y) (combine xs ys) -> y = V HRet 1 -> src_node x) -> into_res (s3_copy xs ys).
Proof. intros xs ys H. unfold s3_copy. apply res_flat. intros [x y] I. apply res_copy1. cbn [fst snd]. exact (H x y I). Qed.
Lemma res_store : forall xs k c, into_res (store_from k xs c).
Proof. intros xs. induction xs as [|x r IH]; intros k c; cbn [store_from]; [apply res_own, into_nil|]. cbv zeta.
  apply res_app; [apply res_own, into_ins_edges; reflexivity|]. apply res_app. { apply res_own, into_mk. apply ne_tag. rewrite ng_ins. discriminate. }
  apply res_app; [|apply IH]. destruct (Nat.ltb 0 k); [|apply res_own, into_nil]. apply res_own.
  apply into_app; [apply into_ins_edges; reflexivity|]. apply into_app; [apply into_down_edges; reflexivity|]. apply into_mk. apply ne_tag. rewrite ng_ins. discriminate. Qed.
Lemma res_dest : forall y h l, into_res (dest_store y h l).
Proof. intros. unfold dest_store, s3_store. apply res_app; [destruct (Nat.eqb l 3); [apply res_own, into_nil|apply res_store]|].
  destruct (Nat.leb 2 l); [apply res_store|apply res_own, into_nil]. Qed.
Lemma into_copy_res : forall y, into_own (s3_copy y STAT) (V HRet 1).
Proof. intro y. unfold s3_copy. apply into_flat. intros [x z] I. apply in_combine_r in I. unfold copy1. cbn [fst snd].
  apply into_app. { apply into_mk. intro E. subst z. destruct I as [I|[I|[I|[]]]]; discriminate I. }
  destruct (Nat.ltb 0 (nd z)); [|apply into_nil]. repeat (apply into_app); try (apply into_ins_edges; reflexivity); try (apply into_down_edges; reflexivity);
    apply into_mk; apply ne_tag; rewrite ?ng_ins; discriminate. Qed.
Lemma res_route : forall A st, (forall p h, alook_ A p = Some h -> In h HS /\ exists q, h = HArg 0 0 q) -> into_res (route_edges A HRet st).
Proof. intros A [s t] HA. unfold route_edges.
  set (src := match s with SlStatic => Some (STAT, 0) | SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None end).
  assert (Q : src = None \/ exists h f, src = Some (nodes h, f) /\ (h = HStat \/ (In h HS /\ exists q, h = HArg 0 0 q))).
  { unfold src. destruct s as [p l|l|]; [|left; reflexivity|right; exists HStat, 0; split; [reflexivity|left; reflexivity]].
    destruct (alook_ A p) as [h|] eqn:E; [right; exists h, (Nat.min l 2); split; [reflexivity|right; exact (HA p h E)]|left; reflexivity]. }
  destruct Q as [->|(h & f & -> & Hh)]; [apply res_own, into_nil|]. apply res_flat. intros k Ik. cbv zeta.
  set (y := [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k + 1) 2); nth_node (nodes h) 2]).
  assert (S : src_node (nth_node (nodes h) (Nat.min (k + 1) 2))).
  { exists (Nat.min (k + 1) 2). split; [apply in_seq in Ik; destruct k; [left; reflexivity|right; lia]|].
    assert (N : nth_node (nodes h) (Nat.min (k + 1) 2) = V h (Nat.min (k + 1) 2)).
    { destruct k as [|[|k]]; [reflexivity|reflexivity|]. replace (Nat.min (S (S k) + 1) 2) with 2 by lia. reflexivity. }
    rewrite N. destruct Hh as [-> | [Ih (q & ->)]]; [left; reflexivity|right; exists q; split; [reflexivity|exact Ih]]. }
  assert (C : into_res (s3_copy y (nodes HRet))).
  { apply res_copy. intros x z I E. subst z. unfold y, nodes in I. cbn [combine] in I. destruct I as [I|[I|[I|[]]]]; injection I; intros; subst; try discriminate.
    exact S. }
  destruct t as [p l|l|].
  - destruct (alook_ A p); [apply res_dest|apply res_own, into_nil].
  - destruct (Nat.eqb l 0); [exact C|apply res_dest].
  - apply res_own, into_copy_res. Qed.
Lemma res_s10 : forall routes A, further_ret routes = true -> (forall p h, alook_ A p = Some h -> In h HS /\ exists q, h = HArg 0 0 q) ->
  into_res (s10_routes routes A HRet).
Proof. intros routes A F HA. set (b := V HRet 1). assert (C : ng b = TV) by reflexivity. unfold s10_routes, unless_. rewrite F.
  apply res_app; [apply res_own, into_flat; intros; apply into_aux_edges; exact C|].
  apply res_app; [apply res_own, into_nil|]. apply res_app; [apply res_own, into_down_edges; exact C|]. apply res_app; [apply res_own, into_down_edges; exact C|].
  apply res_app; [apply res_own, into_nil|]. apply res_app; [apply res_own, into_ins_edges; exact C|]. apply res_app; [apply res_own, into_ins_edges; exact C|].
  apply res_app; [apply res_own, into_nil|].
  apply res_app.
  { apply res_own. unfold nearer. cbv zeta. repeat (apply into_app); try (apply into_down_edges; exact C); try (apply into_ins_edges; exact C);
      apply into_mk; try (intro E; apply (f_equal nh) in E; discriminate E); apply ne_tag; rewrite ?ng_ins; discriminate. }
  apply res_app.
  { apply res_own. apply into_flat. intros x _. apply into_flat. intros y Hy. apply into_mk. destruct Hy as [<-|[<-|[<-|[]]]]; intro E; discriminate E. }
  apply res_flat. intros st _. apply res_route. exact HA. Qed.
End Res.
(** what the immortal content reaches in the edges of a signature goes down there too *)
Lemma stat_down : forall routes A R d, d = 1 \/ d = 2 -> depends (s10_routes routes A R) (V HStat 0) (down_ (V HStat d)).
Proof. intros routes A R d Hd. set (F := s10_routes routes A R).
  assert (Nr : incl (nearer HStat) F).
  { intros e He. unfold F, s10_routes. do 8 (apply in_app_iff; right). apply in_app_iff. left. exact He. }
  assert (St : forall d', d' = 1 \/ d' = 2 -> In (V HStat 0, V HStat d') F).
  { intros d' H'. unfold F, s10_routes. do 9 (apply in_app_iff; right). apply in_app_iff. left. apply in_flat_map. exists (V HStat 0).
    split; [left; reflexivity|]. apply in_flat_map. exists (V HStat d'). split; [destruct H' as [-> | ->]; [right; left|right; right; left]; reflexivity|].
    destruct H' as [-> | ->]; left; reflexivity. }
  apply (@dep_trans _ _ (V HStat d)); [apply dep_edge, St, Hd|].
  apply (@dep_trans _ _ (ins_ (V HStat d))).
  - apply dep_edge, Nr. unfold nearer. cbv zeta. destruct Hd as [-> | ->].
    + do 7 (apply in_app_iff; right). apply in_app_iff. left. left. reflexivity.
    + do 8 (apply in_app_iff; right). apply in_app_iff. left. left. reflexivity.
  - apply dep_edge, Nr. unfold nearer. cbv zeta. destruct Hd as [-> | ->].
    + do 5 (apply in_app_iff; right). apply in_app_iff. left. right. left. reflexivity.
    + do 4 (apply in_app_iff; right). apply in_app_iff. left. right. left. reflexivity. Qed.

Lemma dep_incl : forall E F, incl E F -> forall a b, depends E a b -> depends F a b.
Proof. intros E F I a b H. eapply depends_mono; eassumption. Qed.
Lemma visible_plain : forall A R a, In a (s11_visible A R) -> ~ aux0 a /\ In (nh a) (HStat :: map snd A ++ [R]).
Proof. intros A R a H. unfold s11_visible in H. apply in_flat_map in H as (h & Ih & H).
  assert (Q : nh a = h /\ ~ aux0 a).
  { unfold seen_of in H. apply in_app_iff in H as [H|H].
    - destruct H as [<-|[<-|[<-|[]]]]; (split; [reflexivity|intros [E|E]; discriminate E]).
    - destruct H as [<-|[<-|[<-|[<-|[]]]]]; (split; [reflexivity|intros [E|E]; discriminate E]). }
  destruct Q as [Q N]. rewrite Q. split; assumption. Qed.
Lemma visible_V : forall A R h d, In h (HStat :: map snd A ++ [R]) -> d <= 2 -> In (V h d) (s11_visible A R).
Proof. intros A R h d I L. unfold s11_visible. apply in_flat_map. exists h. split; [exact I|]. unfold seen_of. apply in_app_iff. left.
  destruct d as [|[|[|]]]; [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity|lia]. Qed.
(** a node of an interface holder that may be touched is visible, or is one of the two that the test does not look at *)
Lemma iface_visible : forall A R n, In (nh n) (HStat :: map snd A ++ [R]) -> nd n <= 2 -> (nh n = HStat \/ ng n = TV \/ nd n <> 0) ->
  In n (s11_visible A R) \/ aux0 n.
Proof. intros A R [h d g] I L Q. cbn [nh nd ng] in *. destruct g.
  - left. apply (visible_V A R h d I L).
  - destruct d as [|[|[|]]]; [|left|left|lia].
    + destruct Q as [->|[Q|Q]]; [right; left; reflexivity|discriminate Q|contradiction].
    + unfold s11_visible. apply in_flat_map. exists h. split; [exact I|]. unfold seen_of. apply in_app_iff. right. left. reflexivity.
    + unfold s11_visible. apply in_flat_map. exists h. split; [exact I|]. unfold seen_of. apply in_app_iff. right. right. right. left. reflexivity.
  - destruct d as [|[|[|]]]; [|left|left|lia].
    + destruct Q as [->|[Q|Q]]; [right; right; reflexivity|discriminate Q|contradiction].
    + unfold s11_visible. apply in_flat_map. exists h. split; [exact I|]. unfold seen_of. apply in_app_iff. right. right. left. reflexivity.
    + unfold s11_visible. apply in_flat_map. exists h. split; [exact I|]. unfold seen_of. apply in_app_iff. right. right. right. right. left. reflexivity. Qed.

(* ====================================================================================================================================
   K and its placed callees
   ==================================================================================================================================== *)
Section K.
  Variables (rs:list reg) (w3:facts) (L:list inst).
  Hypothesis HJ : J env0 base0 rs [] w3 L.
  Let wk := close_blk 0 w3.
  Let Sk : Sg env0 base0 rs [] w3 := j_sg _ _ _ _ _ _ HJ.

  Definition P2 := combine rs L.
  Lemma inst_of : forall r x, In (r,x) P2 -> Inst (fC w3) r x /\ In x L.
  Proof. intros r x I. split; [exact (Forall2_combine_in _ _ _ _ _ (j_inst _ _ _ _ _ _ HJ) _ _ I)|exact (in_combine_r _ _ _ _ I)]. Qed.
  Lemma pair_of : forall x, In x L -> exists r, In (r,x) P2.
  Proof. intros x I. exact (Forall2_pair _ _ _ _ _ (j_inst _ _ _ _ _ _ HJ) _ I). Qed.
  Lemma apart : forall r x r' y, In (r,x) P2 -> In (r',y) P2 -> (r,x) = (r',y) \/ before r r' \/ before r' r.
  Proof. intros r x r' y I J0. exact (ord_pairs _ (j_ord _ _ _ _ _ _ HJ) L _ _ I J0). Qed.

  (** a frame of the caller; a frame of the callee placed at [r] *)
  Definition cf (f:nat) : Prop := f = 0 \/ (0 < f /\ outF rs f).
  Definition xf (r:reg) (f:nat) : Prop := m0 r < f <= m1 r.
  Lemma cf_xf : forall f r x, cf f -> In (r,x) P2 -> ~ xf r f.
  Proof. intros f r x C I [A B]. destruct C as [C|[_ C]]; [lia|]. destruct (C r (in_combine_l _ _ _ _ I)); lia. Qed.
  Lemma xf_one : forall f r x r' y, In (r,x) P2 -> In (r',y) P2 -> xf r f -> xf r' f -> (r,x) = (r',y).
  Proof. intros f r x r' y I J0 [A B] [C D]. destruct (apart _ _ _ _ I J0) as [E|[E|E]]; [exact E| |]; destruct E as (_ & _ & _ & E & _); lia. Qed.
  Definition int (p:reg * inst) (h:hid) : Prop := exists f, fr h = Some f /\ xf (fst p) f.
  Definition vis (p:reg * inst) (a:node) : Prop := In a (s11_visible (iA (snd p)) (iR (snd p))).

  Lemma free_cf : forall h, free env0 base0 rs w3 h -> h = HStat \/ exists f, fr h = Some f /\ cf f.
  Proof. intros h [H|(f & E & [H|[H K0]])]; [left; exact H|right; exists f; split; [exact E|left; exact H]|right; exists f; split; [exact E|right; split; [cbn in H; lia|exact K0]]]. Qed.
  (** what a node of K can be held by: not by a callee *)
  Lemma pN_ext : forall n, pN env0 base0 rs w3 n -> forall r x, In (r,x) P2 -> ~ int (r,x) (nh n).
  Proof. intros n [_ H] r x I (f & E & X). destruct H as [H|[H _]].
    - destruct (free_cf _ H) as [Q|(f' & E' & C)]; [rewrite Q in E; discriminate E|]. assert (f' = f) by congruence. subst f'. exact (cf_xf f r x C I X).
    - cbn in H. destruct H as [H|[]]. rewrite <- H in E. discriminate E. Qed.

  Lemma K_eg : eg env0 base0 rs w3 (fE_ wk).
  Proof. destruct (g_E _ _ _ _ _ Sk) as (n & E & G). cbn in E. change (fE_ wk) with (fE_ w3). rewrite E. exact G. Qed.

  (* ---------- one placed callee ---------- *)
  Lemma x_data : forall r x, In (r,x) P2 -> exists w1 b, Sg (envx w1 x b) (strip w1) [] [] (iw x) /\ b < fnblk w1 /\ rpar r = b /\
    p0 r = fpos w1 /\ p1 r = fpos (iw x) /\ c0 r = length (fA w1) /\ c1 r = length (fA (iw x)) /\
    b0 r = fnblk w1 /\ b1 r = fnblk (iw x) /\ m0 r = fnf w1 /\ m1 r = fnf (iw x) /\
    ipre x = forever (pred (fpos w1)) HStat :: forever (pred (fpos w1)) (iR x) :: map (fun pa => forever (pred (fpos w1)) (snd pa)) (iA x).
  Proof. intros r x I. exact (i_body _ _ _ (proj1 (inst_of _ _ I))). Qed.
  Lemma x_eg : forall r x, In (r,x) P2 -> exists w1 b, eg (envx w1 x b) (strip w1) [] (iw x) (fE_ (iw x)) /\ m0 r = fnf w1 /\ m1 r = fnf (iw x).
  Proof. intros r x I. destruct (x_data r x I) as (w1 & b & S & _ & _ & _ & _ & _ & _ & _ & _ & M0 & M1 & _). exists w1, b. split; [|split; assumption].
    destruct (g_E _ _ _ _ _ S) as (n & E & G). cbn [fE_ strip app] in E. rewrite E. rewrite <- E at 1. rewrite E. exact G. Qed.
  Lemma x_good : forall r x, In (r,x) P2 -> good (fE_ (iw x)).
  Proof. intros r x I. destruct (x_eg r x I) as (w1 & b & G & _). exact (eg_good _ _ _ _ _ G). Qed.
  (** a node that the callee touches is its own, or visible, or one of the two that the test does not look at *)
  Lemma x_node : forall r x w1 b n, m0 r = fnf w1 -> m1 r = fnf (iw x) -> pN (envx w1 x b) (strip w1) [] (iw x) n ->
    int (r,x) (nh n) \/ vis (r,x) n \/ aux0 n.
  Proof. intros r x w1 b n M0 M1 [D [[H|(f & E & [[]|[H _]])]|[H Q]]].
    - right. destruct (iface_visible (iA x) (iR x) n) as [V0|A0]; [left; symmetry; exact H|exact D|left; exact H|left; exact V0|right; exact A0].
    - left. exists f. split; [exact E|]. unfold xf. cbn [fst]. cbn in H. lia.
    - right. destruct (iface_visible (iA x) (iR x) n) as [V0|A0]; [right; exact H|exact D|right; exact Q|left; exact V0|right; exact A0]. Qed.
  Lemma x_sup : forall r x a b, In (r,x) P2 -> In (a,b) (fE_ (iw x)) ->
    (int (r,x) (nh a) \/ vis (r,x) a \/ aux0 a) /\ (int (r,x) (nh b) \/ vis (r,x) b \/ aux0 b).
  Proof. intros r x a b I H. destruct (x_eg r x I) as (w1 & bb & (_ & [E _] & _) & M0 & M1). destruct (E _ _ H) as (Pa & Pb & _).
    split; [exact (x_node r x w1 bb a M0 M1 Pa)|exact (x_node r x w1 bb b M0 M1 Pb)]. Qed.
  Lemma vis_frame : forall r x a, In (r,x) P2 -> vis (r,x) a -> forall r' y, In (r',y) P2 -> ~ int (r',y) (nh a).
  Proof. intros r x a I0 Va r' y Iy (f & E & X). destruct (visible_plain _ _ _ Va) as [_ I]. cbn [snd] in I.
    destruct I as [I|I]; [rewrite <- I in E; discriminate E|].
    destruct (i_anchor _ _ _ (proj1 (inst_of _ _ I0)) (nh a) I) as (_ & c & e & Ic & Cu & _).
    destruct (g_C _ _ _ _ _ Sk) as (n & En & G). rewrite En in Ic. apply in_app_iff in Ic as [Ic|Ic].
    - cbn in Ic. destruct Ic as [<-|[<-|[]]]; cbn in Cu; rewrite <- Cu in E; discriminate E.
    - destruct (G c Ic) as (_ & (f' & E' & Pf) & _). assert (f' = f) by congruence. subst f'.
      assert (C : cf f). { destruct Pf as [Pf|[Pf K0]]; [left; exact Pf|right; split; [cbn in Pf; lia|exact K0]]. }
      exact (cf_xf f r' y C Iy X). Qed.
  Lemma s0_vis : forall p, vis p s0.
  Proof. intro p. apply visible_V; [left; reflexivity|lia]. Qed.
  Lemma s0_int : forall p, ~ int p (nh s0). Proof. intros p (f & E & _). discriminate E. Qed.
  Lemma d1_int : forall p, ~ int p (nh (down_ (V HStat 1))). Proof. intros p (f & E & _). discriminate E. Qed.

  Variable wi : facts.
  Hypothesis Sp : split wi wk L.

  Lemma gam_K : forall x e, In x L -> In e (gam x) -> In e (fE_ wk).
  Proof. intros x e Ix He. apply (sp_edge_k Sp). right. exists x. split; assumption. Qed.
  Lemma E_split : forall e, In e (fE_ wi) -> In e (fE_ wk) \/ exists p, In p P2 /\ In e (fE_ (iw (snd p))).
  Proof. intros e He. apply (sp_edge_i Sp) in He as [[_ He]|(x & Ix & He)]; [left; exact He|right].
    destruct (pair_of x Ix) as (r & I). exists (r,x). split; [exact I|exact He]. Qed.
  Lemma link_K : forall x, In x L -> depends (fE_ wk) s0 (down_ (V HStat 1)).
  Proof. intros x Ix.
    assert (G : incl (gam x) (fE_ wk)) by (intros e He; exact (gam_K x e Ix He)).
    apply (dep_incl (gam x)); [exact G|]. unfold gam, call_routes. set (A := iA x). set (Rx := iR x). set (ro := s12_routes (ihost x)).
    apply (@dep_trans _ s0 (V HStat 1)).
    { apply mk_in. intros e He. unfold s10_routes. do 9 (apply in_app_iff; right). apply in_app_iff. left. apply in_flat_map. exists s0. split; [left; reflexivity|].
      apply in_flat_map. exists (V HStat 1). split; [right; left; reflexivity|exact He]. }
    apply (@dep_trans _ (V HStat 1) (ins_ (V HStat 1))).
    { apply mk_in. intros e He. unfold s10_routes. do 8 (apply in_app_iff; right). apply in_app_iff. left. unfold nearer. do 7 (apply in_app_iff; right). apply in_app_iff. left. exact He. }
    apply dep_edge. apply (seen_in_s10 ro A Rx). unfold seen_edges. apply in_flat_map. exists HStat. split; [left; reflexivity|].
    apply in_app_iff. left. right. left. reflexivity. Qed.

  Section Routes.
    Variable Ai : list (nat*hid).
    Hypothesis HA : forall x, In x Ai -> exists p, snd x = HArg 0 0 p.
    Hypothesis R11 : forall x, In x L -> s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x).
    Lemma flows : forall r x u w, In (r,x) P2 -> vis (r,x) u -> vis (r,x) w -> depends (fE_ (iw x)) u w -> depends (gam x) u w.
    Proof. intros r x u w I Vu Vw D. pose proof (proj2 (inst_of _ _ I)) as Ix.
      assert (D' : depends (fE_ (with_pre x) ++ seen_edges (iA x) (iR x)) u w).
      { apply (dep_incl (fE_ (iw x))); [apply incl_appl, incl_refl|exact D]. }
      pose proof (R11 x Ix u w Vu Vw D') as Q. eapply dep_incl; [|exact Q]. apply incl_app; [apply seen_in_s10|apply incl_refl]. Qed.

    Theorem routes_of_unfolding : forall g, s11_routes_ok g wk Ai HRet -> s11_routes_ok g wi Ai HRet.
    Proof. intros g Kr s t Vs Vt D. set (R := HRet) in *. set (Se := seen_edges Ai R). set (Ec := fE_ wk ++ Se). set (E := fE_ wi ++ Se). fold Se E in D.
      assert (If : forall h, In h (HStat :: map snd Ai ++ [R]) -> forall p, In p P2 -> ~ int p h).
      { intros h I p _ (f & Ef & [X _]). destruct I as [<-|I]; [discriminate Ef|]. apply in_app_iff in I as [I|[<-|[]]].
        - apply in_map_iff in I as (z & <- & Hz). destruct (HA z Hz) as (q & Q). rewrite Q in Ef. injection Ef as <-. lia.
        - discriminate Ef. }
      destruct (visible_plain _ _ _ Vs) as [Ns Is]. destruct (visible_plain _ _ _ Vt) as [Nt It].
      assert (TC : depends Ec s t \/ exists m, t = down_ m /\ content m /\ depends Ec s m /\ depends Ec s (up t) /\ depends Ec s s0 /\ depends Ec s0 m).
      { refine (to_caller (reg*inst) P2 Ec (fun p => fE_ (iw (snd p))) (fun p => gam (snd p)) int vis E Ec
                  _ _ _ _ _ _ _ _ _ _ _ _ _ s _ Ns t D _ Nt).
        - intros e He. unfold E in He. apply in_app_iff in He as [He|He].
          + destruct (E_split e He) as [Q|Q]; [left; apply in_app_iff; left; exact Q|right; exact Q].
          + left. apply in_app_iff. right. exact He.
        - intros e He. exact He.
        - intros [r x] e I He. apply in_app_iff. left. exact (gam_K x e (proj2 (inst_of _ _ I)) He).
        - apply good_app; [exact (eg_good _ _ _ _ _ K_eg)|apply seen_good].
        - intros [r x] I. exact (x_good r x I).
        - intros a b [r x] H I. unfold Ec in H. apply in_app_iff in H as [H|H].
          + destruct K_eg as (_ & [Ed _] & _). destruct (Ed _ _ H) as (Pa & Pb & _). split; [exact (pN_ext _ Pa r x I)|exact (pN_ext _ Pb r x I)].
          + destruct (seen_shape _ _ _ _ H) as (h & n & Ih & Hn & Q).
            assert (Na : nh a = h /\ nh b = h) by (destruct Hn as [-> | ->], Q as [[-> ->]|[[-> ->]|[-> ->]]]; split; reflexivity).
            destruct Na as [-> ->]. split; exact (If h Ih (r,x) I).
        - intros [r x] a b I H. exact (x_sup r x a b I H).
        - intros [r x] [r' y] a I J0 (f & Ef & X) (f' & Ef' & Y). assert (f' = f) by congruence. subst f'. exact (xf_one f r x r' y I J0 X Y).
        - intros [r x] [r' y] a I J0 Va. exact (vis_frame r x a I Va r' y J0).
        - intros [r x] u w I Vu Vw Du. exact (flows r x u w I Vu Vw Du).
        - intros [r x] I. apply (dep_incl (fE_ wk)); [apply incl_appl, incl_refl|]. exact (link_K x (proj2 (inst_of _ _ I))).
        - intros p _. apply s0_int.
        - intros p _. apply d1_int.
        - intros p Ip. exact (If (nh s) Is p Ip).
        - intros p Ip. exact (If (nh t) It p Ip). }
      destruct TC as [D1|(m & Em & Cm & Dm & Du & D0 & D0m)].
      - exact (Kr s t Vs Vt D1).
      - assert (Nm : nd m = 1 \/ nd m = 2).
        { pose proof Vt as V0. rewrite Em in V0. unfold s11_visible in V0. apply in_flat_map in V0 as (h & _ & Q). unfold seen_of in Q. apply in_app_iff in Q as [Q|Q].
          - destruct Q as [Q|[Q|[Q|[]]]]; apply (f_equal ng) in Q; discriminate Q.
          - destruct Q as [Q|[Q|[Q|[Q|[]]]]]; try (apply (f_equal ng) in Q; discriminate Q); apply (f_equal nd) in Q; cbn in Q; auto. }
        assert (Hm : nh m = nh t) by (rewrite Em; reflexivity).
        assert (Im : In (nh m) (HStat :: map snd Ai ++ [R])) by (rewrite Hm; exact It).
        assert (Vm : In m (s11_visible Ai R)).
        { destruct m as [hm dm gm]. unfold content in Cm. cbn in Cm. subst gm. cbn [nh nd] in *.
          change (mkN hm dm TV) with (V hm dm). apply visible_V; [exact Im|lia]. }
        assert (Vu : In (up t) (s11_visible Ai R)).
        { destruct (iface_visible Ai R (up t)) as [V0|A0]; [| | |exact V0|].
          - rewrite Em. exact Im.
          - rewrite Em. cbn. lia.
          - right. right. rewrite Em. cbn. lia.
          - exfalso. rewrite Em in A0. destruct A0 as [Q|Q]; apply (f_equal nd) in Q; cbn in Q; lia. }
        pose proof (Kr s m Vs Vm Dm) as G1. pose proof (Kr s (up t) Vs Vu Du) as G2.
        destruct Nm as [N1|N2].
        + assert (Ut : up t = down_ (V (nh t) 2)). { rewrite Em. unfold up, down_, V. cbn [nh nd ng]. rewrite N1. reflexivity. }
          assert (Tt : t = down_ (V (nh t) 1)). { rewrite <- Hm. rewrite Em at 1. destruct m as [hm dm gm]. cbn in N1. subst dm. reflexivity. }
          assert (V0 : In s0 (s11_visible Ai R)) by (change s0 with (V HStat 0); apply visible_V; [left; reflexivity|lia]).
          destruct It as [It|It].
          * apply (@dep_trans _ s (up t)); [exact G2|]. apply dep_edge. apply in_app_iff. right. rewrite Ut. rewrite Tt at 2. unfold s10_routes. rewrite <- It.
            do 8 (apply in_app_iff; right). apply in_app_iff. left. unfold nearer. do 3 (apply in_app_iff; right). apply in_app_iff. left. unfold mk_edge.
            assert (Q : node_eqb (down_ (V HStat 2)) (down_ (V HStat 1)) = false) by reflexivity. rewrite Q. left. reflexivity.
          * apply in_app_iff in It as [It|[It|[]]].
            -- (* a parameter: nothing comes nearer there; but the immortal content reaches [m], and into [m] only its own auxiliaries lead *)
               apply (@dep_trans _ s s0); [exact (Kr s s0 Vs V0 D0)|].
               assert (Em1 : m = V (nh t) 1). { rewrite <- Hm. destruct m as [hm dm gm]. cbn in N1, Cm. unfold content in Cm. cbn in Cm. subst. reflexivity. }
               pose proof (Kr s0 m V0 Vm D0m) as G0. rewrite Tt. rewrite <- Em1.
               apply in_map_iff in It as (p & Q & Ip).
               assert (Arg : exists q, nh t = HArg 0 0 q) by (rewrite <- Q; exact (HA p Ip)). destruct Arg as (q & Arg).
               assert (I1 : into_own (Se ++ s10_routes (s12_routes g) Ai R) m).
               { rewrite Em1, Arg. apply into_app; [apply into_seen|apply into_s10]. }
               refine (into_down _ _ I1 _ _ G0 _).
               ++ apply in_app_iff. left. unfold Se, seen_edges. apply in_flat_map. exists (nh t). split.
                  { right. apply in_app_iff. left. rewrite <- Q. apply in_map. exact Ip. }
                  apply in_app_iff. left. rewrite Em1. unfold ins_edges. cbn [isI ng V tag_eqb]. right. left. reflexivity.
               ++ rewrite Em1, Arg. discriminate.
            -- destruct (further_ret (s12_routes g)) eqn:Fr.
               { (* further behind only: the immortal content reaches [m], and what leads into [m] goes down with it *)
                 apply (@dep_trans _ s s0); [exact (Kr s s0 Vs V0 D0)|].
                 assert (Em1 : m = V HRet 1). { change HRet with R. rewrite It, <- Hm. destruct m as [hm dm gm]. cbn in N1, Cm. unfold content in Cm. cbn in Cm. subst. reflexivity. }
                 pose proof (Kr s0 m V0 Vm D0m) as G0. rewrite Tt, <- It. change R with HRet. rewrite <- Em1. set (X := Se ++ s10_routes (s12_routes g) Ai R) in *.
                 assert (HA' : forall p h, alook_ Ai p = Some h -> In h (map snd Ai) /\ exists q, h = HArg 0 0 q).
                 { intros p h Ea. unfold alook_ in Ea. destruct (find (fun z => Nat.eqb (fst z) p) Ai) as [z|] eqn:Fz; [|discriminate Ea]. injection Ea as <-.
                   apply find_some in Fz as [Iz _]. split; [apply in_map; exact Iz|exact (HA z Iz)]. }
                 assert (Ir : into_res (map snd Ai) X). { apply res_app; [apply res_own|exact (res_s10 (map snd Ai) (s12_routes g) Ai Fr HA')].
                   unfold Se, seen_edges. apply into_flat. intros h _. apply (@into_aux_edges h). reflexivity. }
                 assert (Ins : In (ins_ m, down_ m) X).
                 { apply in_app_iff. left. unfold Se, seen_edges. apply in_flat_map. exists R. split; [right; apply in_app_iff; right; left; reflexivity|].
                   apply in_app_iff. left. rewrite Em1. unfold ins_edges. cbn [isI ng V tag_eqb]. right. left. reflexivity. }
                 rewrite Em1 in G0, Ins |- *. apply clos_rt_rtn1 in G0.
                 assert (Lst : exists y, depends X s0 y /\ In (y, V HRet 1) X).
                 { inversion G0 as [Q0|y z S D' Q0]. exists y. split; [apply clos_rtn1_rt; exact D'|exact S]. }
                 destruct Lst as (y & Dy & Sy). destruct (Ir _ Sy) as [-> | [-> | [Dn Sn]]].
                 - apply (@dep_trans _ s0 (ins_ (V HRet 1))); [exact Dy|]. apply dep_edge. exact Ins.
                 - exact Dy.
                 - apply (@dep_trans _ s0 (down_ y)); [|apply dep_edge; exact Dn]. destruct Sn as (d & Hd & [-> | (q & -> & Iq)]).
                   + apply (dep_incl (s10_routes (s12_routes g) Ai R)); [apply incl_appr, incl_refl|]. apply stat_down. exact Hd.
                   + refine (into_down _ _ _ _ _ Dy _).
                     * apply into_app; [apply into_seen|apply into_s10].
                     * apply in_app_iff. left. unfold Se, seen_edges. apply in_flat_map. exists (HArg 0 0 q). split.
                       { right. apply in_app_iff. left. exact Iq. }
                       apply in_app_iff. destruct Hd as [-> | ->]; [left|right; apply in_app_iff; right; apply in_app_iff; left]; unfold ins_edges; cbn [isI ng V tag_eqb]; right; left; reflexivity.
                     * discriminate. }
               apply (@dep_trans _ s (up t)); [exact G2|]. apply dep_edge. apply in_app_iff. right. rewrite Ut. rewrite Tt at 2. unfold s10_routes, unless_. rewrite Fr. rewrite <- It.
               do 4 (apply in_app_iff; right). apply in_app_iff. left. unfold mk_edge.
               assert (Q : node_eqb (down_ (V R 2)) (down_ (V R 1)) = false).
               { destruct (node_eqb _ _) eqn:Q; [|reflexivity]. apply node_eqb_spec in Q. apply (f_equal nd) in Q. discriminate Q. }
               rewrite Q. left. reflexivity.
        + assert (Q : up t = t). { rewrite Em. destruct m as [hm dm gm]. cbn in N2. subst dm. reflexivity. } rewrite Q in G2. exact G2. Qed.
  End Routes.
End K.
End WithTable.

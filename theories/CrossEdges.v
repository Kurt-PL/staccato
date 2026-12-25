(** CrossEdges.v -- (11) for an instance whose [T] parameters are several parameters: what the edges of a judged body look like at the parameters.
    A dependence between two constituents of one parameter, which no route of the generic body need carry, is carried nevertheless
    ([CrossRoutes.instance_routes]): the only edges that enter the holder of an argument go to its [ins] nodes ([facts_tidy]), and no other node
    reaches an [ins] node without a route.  Nothing here depends on the places of declaration. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline FactMaps.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== 1. what the edges of a judged body look like at the parameters ====================== *)
Definition par (q:nat) : hid := HArg 0 0 q.
Definition good (h:hid) : Prop := match h with HArg _ 0 _ => False | _ => True end.
Definition gn (n:node) : Prop := good (nh n).
Definition ge (e:edge) : Prop := gn (fst e) /\ gn (snd e).
Abbreviation Ge := (Forall ge).
Abbreviation Gn := (Forall gn).

(** the only edges that may touch the holder [h] of a parameter *)
Definition tidy1 (h:hid) (e:edge) : Prop :=
  let '(a,b) := e in
  (nh a = h -> nh b = h -> In e (aux_edges h)) /\
  (nh b = h -> nh a <> h -> b = ins_ (V h 1) \/ b = ins_ (V h 2)) /\
  (nh a = h -> nh b <> h -> In a [V h 0; V h 1; V h 2; down_ (V h 1); down_ (V h 2)]).
Definition tidy (e:edge) : Prop := forall q, tidy1 (par q) e.
Lemma ge_tidy : forall e, ge e -> tidy e.
Proof. intros [a b] [A B] q. cbn [fst snd] in *. unfold gn, tidy1 in *.
  assert (NA : nh a <> par q) by (intro Q; rewrite Q in A; exact A).
  assert (NB : nh b <> par q) by (intro Q; rewrite Q in B; exact B).
  repeat split; intros; contradiction. Qed.

(* ---------- the operations keep [ge] ---------- *)
Lemma mk_ge : forall a b, gn a -> gn b -> Ge (mk_edge a b).
Proof. intros a b A B. unfold mk_edge. destruct (node_eqb a b); [constructor|]. constructor; [split; assumption|constructor]. Qed.
Lemma ge_app : forall x y, Ge x -> Ge y -> Ge (x ++ y).
Proof. intros. apply Forall_app. split; assumption. Qed.
Lemma ge_flat : forall A (f:A -> list edge) l, (forall x, In x l -> Ge (f x)) -> Ge (flat_map f l).
Proof. intros A f l H. induction l as [|x r IH]; [constructor|]. cbn [flat_map]. apply ge_app; [apply H; left; reflexivity|]. apply IH. intros. apply H. right. assumption. Qed.
Lemma down_ge : forall n, gn n -> Ge (down_edges n).
Proof. intros n H. constructor; [split; exact H|constructor]. Qed.
Lemma ins_ge : forall n, gn n -> Ge (ins_edges n).
Proof. intros n H. unfold ins_edges. destruct (isI n); [apply Forall_nil|]. repeat apply Forall_cons; try apply Forall_nil; split; unfold gn, ins_, down_; cbn [fst snd]; destruct (isI n); exact H. Qed.
Lemma gn_ins : forall n, gn n -> gn (ins_ n). Proof. intros n H. unfold ins_. destruct (isI n); exact H. Qed.
Lemma gn_down : forall n, gn n -> gn (down_ n). Proof. intros n H. exact H. Qed.
Lemma gn_V : forall h d, good h -> gn (V h d). Proof. intros h d H. exact H. Qed.
Lemma gn_nodes : forall h, good h -> Gn (nodes h). Proof. intros h H. repeat apply Forall_cons; try apply Forall_nil; exact H. Qed.
Lemma gn_view : forall c, gn c -> Gn (view c). Proof. intros c H. repeat apply Forall_cons; try apply Forall_nil; exact H. Qed.
Lemma copy1_ge : forall x y, gn x -> gn y -> Ge (copy1 x y).
Proof. intros x y X Y. unfold copy1. apply ge_app; [apply mk_ge; assumption|]. destruct (Nat.ltb 0 (nd y)); [|constructor].
  repeat apply ge_app; auto using ins_ge, down_ge, mk_ge, gn_ins, gn_down. Qed.
Lemma copy_ge : forall xs ys, Gn xs -> Gn ys -> Ge (s3_copy xs ys).
Proof. intros xs ys X Y. unfold s3_copy. apply ge_flat. intros [a b] H. rewrite Forall_forall in X, Y.
  apply copy1_ge; [apply X; exact (in_combine_l _ _ _ _ H)|apply Y; exact (in_combine_r _ _ _ _ H)]. Qed.
Lemma store_ge : forall xs k cell, Gn xs -> gn cell -> Ge (store_from k xs cell).
Proof. induction xs as [|x r IH]; intros k cell X C; [constructor|]. inversion X; subst. cbn [store_from].
  repeat apply ge_app; try (apply ins_ge; exact C); try (apply mk_ge; [assumption|apply gn_ins; exact C]); [|apply IH; assumption].
  destruct (Nat.ltb 0 k); [|constructor]. repeat apply ge_app; [apply ins_ge; assumption|apply down_ge; exact C|apply mk_ge; [exact C|apply gn_ins; assumption]]. Qed.
Lemma dest_ge : forall xs h l, Gn xs -> good h -> Ge (dest_store xs h l).
Proof. intros xs h l X H. unfold dest_store, s3_store. apply ge_app; [destruct (Nat.eqb l 3)|destruct (Nat.leb 2 l)];
  try constructor; apply store_ge; auto using gn_V. Qed.
Lemma through_ge : forall t v, Gn t -> gn v -> Ge (s3_through t v).
Proof. intros t v T H. unfold s3_through. apply ge_flat. intros x X. rewrite Forall_forall in T. apply mk_ge; auto. Qed.
Lemma aux_ge : forall h, good h -> Ge (aux_edges h).
Proof. intros h H. unfold aux_edges. repeat apply ge_app; (apply ins_ge || apply down_ge); exact H. Qed.
Lemma nearer_ge : Ge (nearer HStat).
Proof. unfold nearer. cbv zeta. repeat apply ge_app; try apply mk_ge; try apply ins_ge; try apply down_ge; exact I. Qed.
Definition goodA (A:list (nat*hid)) : Prop := forall p h, alook_ A p = Some h -> good h.
Lemma nth_nodes_good : forall h k, good h -> gn (nth_node (nodes h) k).
Proof. intros h k H. unfold nth_node. destruct k as [|[|[|k]]]; cbn; try exact H; try exact I. destruct k; exact I. Qed.
Lemma route_ge : forall A R st, goodA A -> good R -> Ge (route_edges A R st).
Proof. intros A R [s t] GA GR. unfold route_edges.
  set (src := match s with SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
  assert (Q : src = None \/ exists h f, src = Some (nodes h, f) /\ good h).
  { unfold src. destruct s as [p l|l|]; [|left; reflexivity|right; exists HStat, 0; split; [reflexivity|exact I]].
    destruct (alook_ A p) as [h|] eqn:E; [right; exists h; eexists; split; [reflexivity|exact (GA _ _ E)]|left; reflexivity]. }
  destruct Q as [->|(h & f & -> & H)]; [constructor|]. cbv zeta. apply ge_flat. intros k _.
  assert (Y : Gn [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k+1) 2); nth_node (nodes h) 2]) by (repeat constructor; apply nth_nodes_good; exact H).
  destruct t as [p l|l|].
  - destruct (alook_ A p) as [hh|] eqn:E; [apply dest_ge; [exact Y|exact (GA _ _ E)]|constructor].
  - destruct (Nat.eqb l 0); [apply copy_ge; [exact Y|apply gn_nodes; exact GR]|apply dest_ge; assumption].
  - apply copy_ge; [exact Y|apply gn_nodes; exact I]. Qed.
Lemma s10_ge : forall rs A R, (forall p, In p A -> good (snd p)) -> good R -> Ge (s10_routes rs A R).
Proof. intros rs A R H GR.
  assert (GA : goodA A).
  { intros p h E. unfold alook_ in E. destruct (find (fun x => Nat.eqb (fst x) p) A) as [z|] eqn:F; [|discriminate]. injection E as <-.
    apply H. exact (proj1 (find_some _ _ F)). }
  unfold s10_routes, unless_.
  assert (U : forall l, Ge l -> Ge (if further_ret rs then [] else l)) by (intros; destruct (further_ret rs); [constructor|assumption]).
  apply ge_app; [apply ge_flat; intros p P; apply aux_ge, H, P|].
  apply ge_app; [apply U, mk_ge; exact GR|]. apply ge_app; [apply down_ge; exact GR|]. apply ge_app; [apply down_ge; exact GR|].
  apply ge_app; [apply U, mk_ge; exact GR|]. apply ge_app; [apply ins_ge; exact GR|]. apply ge_app; [apply ins_ge; exact GR|].
  apply ge_app; [apply U, mk_ge; exact GR|]. apply ge_app; [apply nearer_ge|].
  apply ge_app.
  - apply ge_flat. intros x X. apply ge_flat. intros y Y. apply mk_ge.
    + destruct X as [<-|[<-|[<-|[]]]]; exact I.
    + destruct Y as [<-|[<-|[<-|[]]]]; exact I.
  - apply ge_flat. intros st _. apply route_ge; assumption. Qed.

(* ---------- the walk, in the modular judgement ---------- *)
Definition fg (F:frame) : Prop := 1 <= fcall F /\ (forall R, fR F = Some R -> good R).
Definition cl (w:facts) : Prop := Forall tidy (fE_ w).
Definition inv (p:frame*facts) : Prop := fg (fst p) /\ cl (snd p).
Lemma cl_E : forall w e, cl w -> Ge e -> cl (with_E e w).
Proof. intros w e A B. unfold cl, with_E. cbn [fE_]. apply Forall_app. split; [exact A|]. eapply Forall_impl; [|exact B]. intros; apply ge_tidy; assumption. Qed.
Lemma of_ge : forall t e, Ge e -> Ge (of_value t e).
Proof. intros t e H. unfold of_value. destruct (carries t); [exact H|constructor]. Qed.
Lemma put_edges_ge : forall F u c, gn c -> Ge (put_edges (vnodes F u) c).
Proof. intros F u c C. unfold put_edges, s3_store. destruct (Nat.eqb (nd c) 0).
  - apply copy_ge; [apply gn_nodes; exact I|apply gn_view; exact C].
  - apply store_ge; [apply gn_nodes; exact I|exact C]. Qed.
Lemma cl_decay : forall F w u d n b, cl w -> cl (s1_decay F w u d n b).
Proof. intros F w u d n b H. unfold s1_decay. destruct (vtype F u) as [[| |[] ?]|]; try exact H; destruct d as [[| |[] ?]|]; exact H. Qed.
Lemma cl_put : forall F w u d c b, cl w -> gn c -> cl (s3_put F w u d c b).
Proof. intros. unfold s3_put. apply cl_decay, cl_E; [assumption|apply of_ge, put_edges_ge; assumption]. Qed.
Lemma define_inv : forall F w v, fg F -> cl w -> inv (s1_define F w v).
Proof. intros F w v G H. unfold s1_define. destruct (smem_ v (fdefd F)); split; try exact H; exact G. Qed.
Lemma cl_read : forall F w pl, cl w -> cl (s7_read_through F w pl).
Proof. intros F w pl H. unfold s7_read_through. cbv zeta. generalize (through_reads [] (rpath (s4_resolve F w pl))) (rbase (s4_resolve F w pl)).
  intros l b. revert w H. induction l as [|q r IH]; intros w H; [exact H|]. cbn [fold_left]. apply IH. exact H. Qed.
Lemma resolve_ge : forall F w pl, gn (rcont (s4_resolve F w pl)) /\ Gn (rthru (s4_resolve F w pl)).
Proof. intros F w. induction pl as [o p|v p|c [IH1 IH2] p].
  - cbn [s4_resolve]. destruct (isstatn o); cbn [rcont rthru]; split; try exact I; constructor.
  - cbn. split; [exact I|]. repeat constructor.
  - cbn [s4_resolve rcont rthru]. split; [exact IH1|]. apply Forall_app. split; [exact IH2|]. constructor; [exact IH1|constructor]. Qed.
Definition keeps (c:caller) : Prop := forall F w v g args b, fg F -> cl w -> inv (c F w v g args b).
Lemma leaf_inv : forall dt c st rest b F w, keeps c -> fg F -> cl w -> inv (s_leaf dt c st rest b F w).
Proof. intros dt c st rest b F w K G H.
  assert (Here : forall x, cl x -> inv (F,x)) by (intros x X; split; [exact G|exact X]).
  destruct st as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r|md p|xa ya|la|lb|vs|vo g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [s_leaf];
    try (apply Here; exact H); try (apply define_inv; assumption); try (apply K; assumption).
  - (* SObj *) split; [exact G|]. apply (note_obj_inv cl); auto.
  - (* SRef *) destruct k; try (apply define_inv; [assumption|apply cl_read; exact H]).
    all: cbv zeta; match goal with |- context [s1_define ?f ?u ?x] => assert (U : cl u);
           [|pose proof (@define_inv f u x G U) as D; destruct (s1_define f u x) as [G1 w1]; destruct D as [D1 D2]; cbn [fst snd] in D1, D2] end.
    1,3,5,7: destruct p as [o q|z q|z q]; cbn [kx andb]; repeat match goal with |- context [if ?t then _ else _] => destruct t end;
           try (match goal with |- context [alook_ ?l ?o] => destruct (alook_ l o) as [[[? ?] ?]|] end); exact H.
    all: split; [exact D1|]; cbn [snd]; unfold s4_hold;
         match goal with |- context [with_E (at_static ?p8 ?zs) (with_E (s3_copy (behind ?p9 ?c) ?ys) (with_E (s3_through ?th ?v0) ?m))] =>
           change (cl (with_E (at_static p8 zs) (with_E (s3_copy (behind p9 c) ys) (with_E (s3_through th v0) m)))) end;
         apply cl_E; [|unfold at_static; destruct (static_op _); [apply copy_ge; [apply gn_nodes; exact I|apply gn_nodes; exact I]|apply Forall_nil]];
         apply cl_E; [apply cl_E; [exact D2|apply through_ge; [apply resolve_ge|exact I]]
                     |apply copy_ge; [unfold behind; destruct (plain_op _); [apply Forall_nil|apply gn_view, resolve_ge]|repeat constructor]].
  - (* SCopy *) cbv zeta. pose proof (@define_inv F (s9_moveread F w u (vtype F v)) v G H) as D.
    destruct (s1_define F _ v) as [G1 w1]. destruct D as [D1 D2]. split; [exact D1|]. cbn [snd]. apply cl_put; [exact D2|exact I].
  - (* SLoad *) cbv zeta. match goal with |- context [s1_define ?f ?u ?x] => assert (U : cl u)
      by (match goal with |- context [if ?c then with_bad w else w] => destruct c end; exact H);
      pose proof (@define_inv f u x G U) as D; destruct (s1_define f u x) as [G1 w1]; destruct D as [D1 D2]; cbn [fst snd] in D1, D2 end.
    match goal with |- context [with_E ?e w1] => assert (D' : cl (with_E e w1)) end.
    { apply cl_E; [exact D2|]. apply of_ge, copy_ge; [apply gn_view, resolve_ge|apply gn_nodes; exact I]. }
    match goal with |- context [if ?t then _ else _] => destruct t end; [|split; [exact D1|exact D']].
    split; [exact D1|]. cbn [snd]. unfold s4_hold.
    match goal with |- context [with_E (s3_through ?th ?v0) ?m] => change (cl (with_E (s3_through th v0) m)) end.
    apply cl_E; [exact D'|apply through_ge; [apply resolve_ge|exact I]].
  - (* SStore *) apply Here. apply cl_put; [exact H|apply resolve_ge].
  - (* SGst *) apply Here. apply cl_put; [exact H|exact I].
  - (* SGld *) cbv zeta. pose proof (@define_inv F (acc w BStat [] MR) v G H) as D. destruct (s1_define F _ v) as [G1 w1]. destruct D as [D1 D2].
    split; [exact D1|]. cbn [snd]. apply cl_E; [exact D2|apply copy_ge; apply gn_nodes; exact I].
  - (* SAcc *) cbv zeta. destruct md; try (apply Here; exact H). destruct (base_eqb _ BStat); apply Here; exact H.
  - (* SRet *) apply Here. apply (rets_inv cl); [|exact H]. intros w0 iv H0. unfold ret_one. cbv zeta.
    destruct (fR F) as [R|] eqn:Q; [apply cl_put; [exact H0|exact (proj2 G R Q)]|exact H0].
  - (* SKill *) apply Here. apply (end_obj_inv cl); auto. Qed.
Lemma declare_inv : forall F w b s v e, fg F -> cl w -> inv (s5_declare F w b s v e).
Proof. intros F w b s v e G H. unfold s5_declare. destruct e; split; try exact H; exact G. Qed.
Lemma cl_ended : forall P F w b st r d, cl w -> cl (s5_ended P F w b st r d).
Proof. intros P F w b st r d. unfold s5_ended. revert w. induction d as [|v d IH]; intros w H; [exact H|]. cbn [fold_left]. apply IH. destruct (ends_here P F st r v); exact H. Qed.
Definition ws_keeps (ws:stmt -> nat -> frame -> facts -> frame * facts) (st:stmt) : Prop := forall b F w, fg F -> cl w -> inv (ws st b F w).
Lemma list_inv : forall P dt c ws, keeps c -> forall l, Forall (ws_keeps ws) l -> forall b decls F w, fg F -> cl w -> inv (walk_list P dt c ws l b decls F w).
Proof. intros P dt c ws K l Q. induction Q as [|x r Qx Qr IH]; intros b decls F w G H; [split; assumption|]. cbn [walk_list].
  destruct x; cbn [compound];
  first
  [ match goal with |- context [s_leaf ?dd ?cc ?s ?rr ?bb ?G0 ?u] =>
      let U := fresh "U" in let D := fresh "D" in
      assert (U : cl u) by (apply cl_ended; exact H); pose proof (@leaf_inv dd cc s rr bb G0 u K G U) as D; destruct (s_leaf dd cc s rr bb G0 u) as [G1 w1];
      apply IH; apply D end
  | match goal with |- context [s5_declare ?G0 ?u ?bb ?s ?v ?e] =>
      let D := fresh "D" in pose proof (@declare_inv G0 u bb s v e G H) as D; destruct (s5_declare G0 u bb s v e) as [G1 w1]; apply IH; apply D end
  | match goal with |- context [let '(_,_) := ?f ?s ?bb ?G0 ?u in _] =>
      let D := fresh "D" in pose proof (Qx bb G0 u G H) as D; destruct (f s bb G0 u) as [G1 w1]; destruct D; apply IH; [assumption|apply cl_ended; assumption] end ]. Qed.
Lemma walk_inv : forall P dt c, keeps c -> forall st, ws_keeps (walk_s P dt c) st.
Proof. intros P dt c K. apply (stmt_ind_l (ws_keeps (walk_s P dt c))). intro x. unfold ws_keeps.
  assert (Sub : forall l lp, Forall (ws_keeps (walk_s P dt c)) l -> forall b F w, fg F -> cl w ->
     inv (let i := fnblk w in let w0 := open_blk (Some b) lp (S (fpos w)) w in
          let '(G, w1) := walk_list P dt c (walk_s P dt c) l i [] F w0 in (G, close_blk i w1))).
  { intros l lp Q b F w G H. cbv zeta. pose proof (@list_inv P dt c _ K l Q (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w) G H) as D.
    destruct (walk_list _ _ _ _ _ _ _ _ _) as [G1 w1]. exact D. }
  destruct x as [v0 t0|p|p|v0 k p|v0 u|v0 p|p u|u|v0|v0|v0 u|v0 s|v0 k r|md p|xa ya|la|lb|vs|vo g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v0|v0 t0|xl xb|xe]; try (intros; split; assumption).
  - intros Ka Kb bb F w G H. cbn [walk_s]. cbv zeta. pose proof (Sub xa false Ka bb F w G H) as D. cbv zeta in D.
    destruct (walk_list P dt c (walk_s P dt c) xa _ _ _ _) as [G1 w1]. destruct D as [D1 D2].
    pose proof (Sub ya false Kb bb G1 _ D1 D2) as E. cbv zeta in E.
    destruct (walk_list P dt c (walk_s P dt c) ya _ _ _ _) as [G2 w2]. exact E.
  - intros Q bb F w G H. cbn [walk_s]. cbv zeta. pose proof (Sub _ true Q bb F w G H) as D. cbv zeta in D.
    destruct (walk_list P dt c (walk_s P dt c) la _ _ _ _) as [G1 w1]. exact D.
  - intros Q bb F w G H. cbn [walk_s]. exact (Sub _ false Q bb F w G H).
  - intros Q bb F w G H. cbn [walk_s]. cbv zeta. pose proof (Sub _ false Q bb F w G H) as D. cbv zeta in D.
    destruct (walk_list P dt c (walk_s P dt c) xb _ _ _ _) as [G1 w1]. destruct D as [D1 D2].
    split; [exact D1|exact D2]. Qed.
Lemma sig_call_inv : forall P dt d, keeps (call_s P dt st_sig d).
Proof. intros P dt d F w v g args b G H.
  assert (E : call_s P dt st_sig d F w v g args b = call_s P dt st_sig 0 F w v g args b) by (destruct d; reflexivity).
  rewrite E. clear E d. cbn [call_s]. destruct (find_fn P g) as [h|]; [|split; [exact G|exact H]]. cbv zeta.
  destruct G as [G1 G2].
  assert (N : exists m, fcall F = S m) by (destruct (fcall F); [lia|eexists; reflexivity]). destruct N as [m N].
  match goal with |- context [fold_left ?f ?l ?w0] => assert (A : cl (fold_left f l w0)) end.
  { match goal with |- cl (fold_left ?f ?l ?w0) => assert (Z : cl w0) by (destruct (nodup_b _); exact H); revert Z; generalize w0; generalize l end.
    intro l0. induction l0 as [|[[p pt] a] r IHr]; intros w1 Z; [exact Z|]. cbn [fold_left]. apply IHr. apply cl_put; [exact Z|]. rewrite N. exact I. }
  match goal with |- context [tickw ?m0] => assert (M : cl m0) end.
  { apply cl_E; [exact A|]. apply s10_ge.
    - intros p P0. apply in_map_iff in P0 as (z & <- & _). cbn [snd]. rewrite N. exact I.
    - exact I. }
  match goal with |- inv (fold_left (recv_one ?R) ?l (?f, ?u)) => apply (recvs_inv inv R); [|split; [split; [cbn; lia|exact G2]|exact M]] end.
  intros [f0 u0] x0 [H1 H2]. cbn [fst snd] in H1, H2. unfold recv_one. pose proof (@define_inv f0 u0 x0 H1 H2) as D.
  destruct (s1_define f0 u0 x0) as [G3 w9]. destruct D as [D1 D2]. split; [exact D1|]. cbn [snd] in *.
  apply cl_E; [exact D2|apply of_ge, copy_ge; apply gn_nodes; exact I]. Qed.
Lemma params_inv : forall P g b F w, fg F -> cl w -> inv (declare_params P g b F w).
Proof. intros P g b F w G H. unfold declare_params. revert F w G H. induction (params g) as [|p r IH]; intros F w G H; [split; assumption|]. cbn [fold_left].
  match goal with |- context [s5_declare F w b ?s ?v ?e] => pose proof (@declare_inv F w b s v e G H) as D; destruct (s5_declare F w b s v e) as [G1 w1] end.
  apply IH; apply D. Qed.

(** the edges from an argument holder into the variable of its parameter *)
Lemma bind_tidy : forall q v, Forall tidy (s3_copy (nodes (par q)) (nodes (HVar 0 v))).
Proof. intros q v. apply Forall_forall. intros e He q'.
  cbn in He. unfold tidy1, aux_edges, ins_edges, down_edges, par. cbn [isI ng tag_eqb V ins_ down_ nh nd].
  repeat (destruct He as [He|He]; [subst e; repeat split; intros E1 E2; cbn [nh ins_ down_ V nd ng isI tag_eqb] in *;
     try discriminate E1; try discriminate E2; try (exfalso; apply E2; assumption); try (injection E1 as <-); try (injection E2 as <-);
     cbn; auto 20; try (exfalso; apply E2; reflexivity)|]).
  contradiction. Qed.

Theorem facts_tidy : forall P dt g, let '(w,A,R) := facts_of P dt false g in Forall tidy (fE_ w).
Proof. intros. unfold facts_of. cbv zeta.
  match goal with |- context [declare_params P g 0 ?F ?w] => assert (Z : cl w) by constructor; assert (Y : fg F) by (split; [cbn; lia|intros R0 Q; injection Q as <-; exact I]);
    pose proof (@params_inv P g 0 F w Y Z) as D; destruct (declare_params P g 0 F w) as [G w1] eqn:DP; destruct D as [D1 D2]; cbn [fst snd] in D1, D2 end.
  match goal with |- context [fold_left ?f ?l w1] => assert (D3 : cl (fold_left f l w1)) end.
  { assert (V0 : ffid G = 0).
    { assert (K : forall l F0 w0 G0 w0', fold_left (fun (Fw:frame*facts) (p:nat*ty) => let '(F1,w2) := Fw in let '(F2,w3) := s5_declare F1 w2 0 (bs (blook w2 0) - 1) (fst p) (s5_early P F1 (body g) (fst p)) in
                        (fr_def F2 (fst p), w3)) l (F0,w0) = (G0,w0') -> ffid G0 = ffid F0).
      { induction l as [|p r IH]; intros F0 w0 G0 w0' Q; [injection Q as <- _; reflexivity|]. cbn [fold_left] in Q. unfold s5_declare at 2 in Q.
        apply IH in Q. exact Q. }
      unfold declare_params in DP. apply K in DP. exact DP. }
    assert (B : forall l w0, cl w0 -> (forall pa, In pa l -> snd pa = par (fst pa)) ->
       cl (fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in with_E (s3_copy (nodes (snd pa)) (vnodes G (fst pa))) w) l w0)).
    { induction l as [|pa r IH]; intros w0 T Q; [exact T|]. cbn [fold_left]. apply IH; [|intros; apply Q; right; assumption].
      unfold cl. cbn [with_E with_C fE_]. apply Forall_app. split; [exact T|]. rewrite (Q pa (or_introl eq_refl)). unfold vnodes, vhid. rewrite V0. apply bind_tidy. }
    apply B; [exact D2|]. intros pa I0. apply in_map_iff in I0 as (z & <- & _). reflexivity. }
  match goal with |- context [walk_body P dt ?c ?l ?i ?de G ?w2] =>
    pose proof (@list_inv P dt c _ (@sig_call_inv P dt (length P)) l (proj2 (Forall_forall _ l) (fun x _ => @walk_inv P dt c (@sig_call_inv P dt (length P)) x)) i de G w2 D1 D3) as W end.
  unfold walk_body, call_f. destruct (walk_list _ _ _ _ _ _ _ _ _) as [G2 w3]. destruct W as [_ W]. exact W. Qed.

End WithTable.

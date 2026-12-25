(** DataVars.v -- no reference made in a body depends on what a variable of its holds that stands for data ([data_behind]): the type of the variable
    carries nothing, and no statement makes the variable hold a reference or goes through it ([off]).  Of such a variable a generic body need say
    nothing to its instance ([InstanceWalkRel.free]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline FactMaps InstanceFrame.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
(** the variable *)
Variable x : nat.
Definition good (h:hid) : Prop := match h with HVar _ y => y <> x | HArg _ 0 p => p <> x | _ => True end.
Lemma good_dec : forall h, {good h} + {~ good h}.
Proof. intros [| |f y|f o|f [|n] p|f t]; cbn; try (left; exact I); destruct (Nat.eq_dec y x) as [E|E] || destruct (Nat.eq_dec p x) as [E|E]; auto. Qed.
Definition gn (n:node) : Prop := good (nh n).
Definition ge (e:edge) : Prop := gn (fst e) /\ gn (snd e).
(** an edge that enters the variable, or the argument that it is made from, leaves one of them *)
Definition cut (e:edge) : Prop := gn (fst e) -> gn (snd e).
Abbreviation Ge := (Forall ge).
Abbreviation Gn := (Forall gn).
Lemma Gs : gn (V HStat 0). Proof. exact I. Qed.

(* ---------- the edges between holders that are not it ---------- *)
Lemma mk_ge : forall a b, gn a -> gn b -> Ge (mk_edge a b).
Proof. intros a b A B. unfold mk_edge. destruct (node_eqb a b); [constructor|]. constructor; [split; assumption|constructor]. Qed.
Lemma ge_app : forall n1 y, Ge n1 -> Ge y -> Ge (n1 ++ y).
Proof. intros. apply Forall_app. split; assumption. Qed.
Lemma ge_flat : forall A (f:A -> list edge) l, (forall n1, In n1 l -> Ge (f n1)) -> Ge (flat_map f l).
Proof. intros A f l H. induction l as [|n1 r IH]; [constructor|]. cbn [flat_map]. apply ge_app; [apply H; left; reflexivity|]. apply IH. intros. apply H. right. assumption. Qed.
Lemma down_ge : forall n, gn n -> Ge (down_edges n).
Proof. intros n H. constructor; [split; exact H|constructor]. Qed.
Lemma ins_ge : forall n, gn n -> Ge (ins_edges n).
Proof. intros n H. unfold ins_edges. destruct (isI n); [apply Forall_nil|]. repeat apply Forall_cons; try apply Forall_nil; split; unfold gn, ins_, down_; cbn [fst snd]; destruct (isI n); exact H. Qed.
Lemma gn_ins : forall n, gn n -> gn (ins_ n). Proof. intros n H. unfold ins_. destruct (isI n); exact H. Qed.
Lemma gn_down : forall n, gn n -> gn (down_ n). Proof. intros n H. exact H. Qed.
Lemma gn_V : forall h d, good h -> gn (V h d). Proof. intros h d H. exact H. Qed.
Lemma gn_nodes : forall h, good h -> Gn (nodes h). Proof. intros h H. repeat apply Forall_cons; try apply Forall_nil; exact H. Qed.
Lemma gn_view : forall c, gn c -> Gn (view c). Proof. intros c H. repeat apply Forall_cons; try apply Forall_nil; exact H. Qed.
Lemma copy1_ge : forall n1 y, gn n1 -> gn y -> Ge (copy1 n1 y).
Proof. intros n1 y X Y. unfold copy1. apply ge_app; [apply mk_ge; assumption|]. destruct (Nat.ltb 0 (nd y)); [|constructor].
  repeat apply ge_app; auto using ins_ge, down_ge, mk_ge, gn_ins, gn_down. Qed.
Lemma copy_ge : forall xs ys, Gn xs -> Gn ys -> Ge (s3_copy xs ys).
Proof. intros xs ys X Y. unfold s3_copy. apply ge_flat. intros [a b] H. rewrite Forall_forall in X, Y.
  apply copy1_ge; [apply X; exact (in_combine_l _ _ _ _ H)|apply Y; exact (in_combine_r _ _ _ _ H)]. Qed.
Lemma store_ge : forall xs k cell, Gn xs -> gn cell -> Ge (store_from k xs cell).
Proof. induction xs as [|n1 r IH]; intros k cell X C; [constructor|]. inversion X; subst. cbn [store_from].
  repeat apply ge_app; try (apply ins_ge; exact C); try (apply mk_ge; [assumption|apply gn_ins; exact C]); [|apply IH; assumption].
  destruct (Nat.ltb 0 k); [|constructor]. repeat apply ge_app; [apply ins_ge; assumption|apply down_ge; exact C|apply mk_ge; [exact C|apply gn_ins; assumption]]. Qed.
Lemma dest_ge : forall xs h l, Gn xs -> good h -> Ge (dest_store xs h l).
Proof. intros xs h l X H. unfold dest_store, s3_store. apply ge_app; [destruct (Nat.eqb l 3)|destruct (Nat.leb 2 l)];
  try constructor; apply store_ge; auto using gn_V. Qed.
Lemma through_ge : forall t v, Gn t -> gn v -> Ge (s3_through t v).
Proof. intros t v T H. unfold s3_through. apply ge_flat. intros n1 X. rewrite Forall_forall in T. apply mk_ge; auto. Qed.
Lemma aux_ge : forall h, good h -> Ge (aux_edges h).
Proof. intros h H. unfold aux_edges. repeat apply ge_app; (apply ins_ge || apply down_ge); exact H. Qed.
Lemma nearer_ge : Ge (nearer HStat).
Proof. unfold nearer. cbv zeta. repeat apply ge_app; try apply mk_ge; try apply ins_ge; try apply down_ge; exact Gs. Qed.
Definition goodA (A:list (nat*hid)) : Prop := forall p h, alook_ A p = Some h -> good h.
Lemma nth_nodes_good : forall h k, good h -> gn (nth_node (nodes h) k).
Proof. intros h k H. unfold nth_node. destruct k as [|[|[|k]]]; cbn; try exact H; try exact Gs. destruct k; exact Gs. Qed.
Lemma route_ge : forall A R st, goodA A -> good R -> Ge (route_edges A R st).
Proof. intros A R [s t] GA GR. unfold route_edges.
  set (src := match s with SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end | SlRet _ => None | SlStatic => Some (STAT, 0) end).
  assert (Q : src = None \/ exists h f, src = Some (nodes h, f) /\ good h).
  { unfold src. destruct s as [p l|l|]; [|left; reflexivity|right; exists HStat, 0; split; [reflexivity|exact Gs]].
    destruct (alook_ A p) as [h|] eqn:E; [right; exists h; eexists; split; [reflexivity|exact (GA _ _ E)]|left; reflexivity]. }
  destruct Q as [->|(h & f & -> & H)]; [constructor|]. cbv zeta. apply ge_flat. intros k _.
  assert (Y : Gn [nth_node (nodes h) k; nth_node (nodes h) (Nat.min (k+1) 2); nth_node (nodes h) 2]) by (repeat constructor; apply nth_nodes_good; exact H).
  destruct t as [p l|l|].
  - destruct (alook_ A p) as [hh|] eqn:E; [apply dest_ge; [exact Y|exact (GA _ _ E)]|constructor].
  - destruct (Nat.eqb l 0); [apply copy_ge; [exact Y|apply gn_nodes; exact GR]|apply dest_ge; assumption].
  - apply copy_ge; [exact Y|apply gn_nodes; exact Gs]. Qed.
Lemma s10_ge : forall rs A R, (forall p, In p A -> good (snd p)) -> good R -> Ge (s10_routes rs A R).
Proof. intros rs A R H GR.
  assert (GA : goodA A).
  { intros p h E. unfold alook_ in E. destruct (find (fun n1 => Nat.eqb (fst n1) p) A) as [z|] eqn:F; [|discriminate]. injection E as <-.
    apply H. exact (proj1 (find_some _ _ F)). }
  unfold s10_routes, unless_.
  assert (U : forall l, Ge l -> Ge (if further_ret rs then [] else l)) by (intros; destruct (further_ret rs); [constructor|assumption]).
  apply ge_app; [apply ge_flat; intros p P; apply aux_ge, H, P|].
  apply ge_app; [apply U, mk_ge; exact GR|]. apply ge_app; [apply down_ge; exact GR|]. apply ge_app; [apply down_ge; exact GR|].
  apply ge_app; [apply U, mk_ge; exact GR|]. apply ge_app; [apply ins_ge; exact GR|]. apply ge_app; [apply ins_ge; exact GR|].
  apply ge_app; [apply U, mk_ge; exact GR|]. apply ge_app; [apply nearer_ge|].
  apply ge_app.
  - apply ge_flat. intros n1 X. apply ge_flat. intros y Y. apply mk_ge.
    + destruct X as [<-|[<-|[<-|[]]]]; exact Gs.
    + destruct Y as [<-|[<-|[<-|[]]]]; exact Gs.
  - apply ge_flat. intros st _. apply route_ge; assumption. Qed.


Lemma ge_cut : forall e, ge e -> cut e. Proof. intros e [_ B] _. exact B. Qed.
(** the edges from an argument into the variable of its parameter *)
Lemma bind_cut : forall F q, Forall cut (s3_copy (nodes (HArg 0 0 q)) (vnodes F q)).
Proof. intros F q. destruct (Nat.eq_dec q x) as [->|N].
  - apply Forall_forall. intros e He. unfold vnodes, vhid in He. cbn in He. unfold cut, gn. repeat (destruct He as [He|He]; [subst e; cbn; tauto|]). contradiction.
  - eapply Forall_impl; [exact ge_cut|]. apply copy_ge; apply gn_nodes; exact N. Qed.
Lemma cut_dep : forall E a b, Forall cut E -> depends E a b -> gn a -> gn b.
Proof. intros E a b C D. rewrite Forall_forall in C. induction D as [a b J|a|a b c _ IH1 _ IH2]; [exact (C _ J)|auto|auto]. Qed.

(* ====================== the statements ====================== *)
Section Off.
Variables (P:prog) (ti:tinfo) (rett:option ty).
Definition raw_ (t:option ty) : Prop := carries t = false.
(** no value that carries a reference goes into the variable or comes from it, and nothing is reached through it *)
Definition off1 (s:stmt) : Prop :=
  match s with
  | SRef v k p => k = KR \/ (v <> x /\ ~ In x (pl_vars p))
  | SCopy v u => u = x -> raw_ (tlookup (vars ti) v)
  | SLoad _ p => ~ In x (pl_vars p)
  | SStore p u => ~ In x (pl_vars p) /\ (u = x -> raw_ (place_ty ti p))
  | SGst v | SGld v => v <> x
  | SRet us => forall i, In (i,x) (enum us) -> raw_ (ret_ty rett i)
  | SCall _ f a => forall h p, find_fn P f = Some h -> In (p,x) (combine (params h) a) -> raw_ (Some (snd p))
  | _ => True end.
Fixpoint off (s:stmt) : Prop :=
  let go := fix go (l:list stmt) : Prop := match l with [] => True | s::r => off s /\ go r end in
  match s with SIf a b => go a /\ go b | SLoop b | SBlk b | SLab _ b => go b | _ => off1 s end.
Fixpoint offl (l:list stmt) : Prop := match l with [] => True | s::r => off s /\ offl r end.
Lemma offl_app : forall a b, offl (a ++ b) <-> offl a /\ offl b.
Proof. induction a as [|s a IH]; intro b; cbn [app offl]; [tauto|]. rewrite IH. tauto. Qed.
Lemma offl_all : forall l, (forall s, In s l -> off s) -> offl l.
Proof. induction l as [|s r IH]; intro H; [exact I|]. split; [apply H; left; reflexivity|]. apply IH. intros s0 J. apply H. right. exact J. Qed.

(* ====================== the walk ====================== *)
Variable dt : nat -> bool.
Hypothesis Tx : raw_ (tlookup (vars ti) x).
Definition fg (F:frame) : Prop := 1 <= fcall F /\ (forall R, fR F = Some R -> good R) /\ fty F = ti /\ fret F = rett.
(** what the facts keep: the edges, and that no reference made is in the variable *)
Definition cl (w:facts) : Prop := Forall cut (fE_ w) /\ Forall (fun h => gn (hnode h)) (fH w).
Definition inv (p:frame*facts) : Prop := fg (fst p) /\ cl (snd p).
Lemma cl_cut : forall w e, cl w -> Forall cut e -> cl (with_E e w).
Proof. intros w e [A H] B. split; [cbn [fE_ with_E]; apply Forall_app; split; assumption|exact H]. Qed.
Lemma cl_E : forall w e, cl w -> Ge e -> cl (with_E e w).
Proof. intros w e A B. apply cl_cut; [exact A|]. eapply Forall_impl; [exact ge_cut|exact B]. Qed.
Lemma cl_hold : forall w r p k n b o ow, cl w -> gn n -> cl (s4_hold w r p k n b o ow).
Proof. intros w r p k n b o ow [A H] G. split; [exact A|]. cbn [s4_hold with_H fH]. apply Forall_app. split; [exact H|]. constructor; [exact G|constructor]. Qed.
Lemma of_ge : forall t e, Ge e -> Ge (of_value t e).
Proof. intros t e H. unfold of_value. destruct (carries t); [exact H|constructor]. Qed.
Lemma of_raw : forall t e, raw_ t -> of_value t e = []. Proof. intros t e H. unfold of_value. rewrite H. reflexivity. Qed.
Lemma raw_from : forall t d k s, raw_ t -> t = Some (TRef k s) -> decays_ty t d = false.
Proof. intros t d k s H ->. destruct k; try discriminate H. reflexivity. Qed.
Lemma put_edges_ge : forall xs c, Gn xs -> gn c -> Ge (put_edges xs c).
Proof. intros xs c X C. unfold put_edges, s3_store. destruct (Nat.eqb (nd c) 0); [apply copy_ge; [exact X|apply gn_view; exact C]|apply store_ge; assumption]. Qed.
Lemma gn_put : forall c, gn c -> gn (put_node c). Proof. intros c C. unfold put_node. destruct (Nat.eqb (nd c) 0); [exact C|apply gn_ins, C]. Qed.
Lemma v_x : forall F, fg F -> raw_ (vtype F x). Proof. intros F (_ & _ & T & _). unfold vtype. rewrite T. exact Tx. Qed.
Lemma good_v : forall F v, v <> x -> good (vhid F v). Proof. intros F v H. exact H. Qed.
(** the value of [u] goes to [c]: where one of them is the variable, it carries nothing *)
Lemma cl_put : forall F w u d c b, fg F -> cl w -> (u = x -> raw_ d) -> (raw_ d \/ gn c) -> cl (s3_put F w u d c b).
Proof. intros F w u d c b G H Hu Hc. unfold s3_put.
  assert (E : cl (with_E (of_value d (put_edges (vnodes F u) c)) w)).
  { destruct (carries d) eqn:Q; [|rewrite (of_raw _ Q); apply cl_E; [exact H|constructor]]. destruct Hc as [Hc|Hc]; [unfold raw_ in Hc; congruence|].
    apply cl_E; [exact H|]. apply of_ge, put_edges_ge; [|exact Hc]. apply gn_nodes, good_v. intro Z. specialize (Hu Z). unfold raw_ in Hu. congruence. }
  assert (N : gn (put_node c) \/ raw_ d) by (destruct Hc as [Hc|Hc]; [right; exact Hc|left; exact (@gn_put _ Hc)]).
  unfold s1_decay. destruct (vtype F u) as [[| |[] ?]|]; try exact E; (destruct d as [[| |[] ?]|]; try exact E); (destruct N as [N|N]; [|discriminate N]); (apply cl_hold; [exact E|exact N]). Qed.
Lemma define_inv : forall F w v, fg F -> cl w -> inv (s1_define F w v).
Proof. intros F w v G H. unfold s1_define. destruct (smem_ v (fdefd F)); split; try exact H; exact G. Qed.
Lemma cl_read : forall F w pl, cl w -> cl (s7_read_through F w pl).
Proof. intros F w pl H. unfold s7_read_through. cbv zeta. generalize (through_reads [] (rpath (s4_resolve F w pl))) (rbase (s4_resolve F w pl)).
  intros l b. revert w H. induction l as [|q r IH]; intros w H; [exact H|]. cbn [fold_left]. apply IH. exact H. Qed.
Lemma resolve_ge : forall F w pl, ~ In x (pl_vars pl) -> gn (rcont (s4_resolve F w pl)) /\ Gn (rthru (s4_resolve F w pl)).
Proof. intros F w. induction pl as [o p|v p|c IH p]; intro N.
  - cbn [s4_resolve]. destruct (isstatn o); cbn [rcont rthru]; split; try exact I; constructor.
  - cbn [pl_vars In] in N. assert (V0 : v <> x) by tauto. cbn. split; [exact V0|]. constructor; [exact V0|constructor].
  - destruct (IH N) as [IH1 IH2]. cbn [s4_resolve rcont rthru]. split; [exact IH1|]. apply Forall_app. split; [exact IH2|]. constructor; [exact IH1|constructor]. Qed.
Definition keeps (c:caller) : Prop := forall F w v g args b, off1 (SCall v g args) -> fg F -> cl w -> inv (c F w v g args b).
Lemma leaf_inv : forall c st rest b F w, keeps c -> off1 st -> fg F -> cl w -> inv (s_leaf dt c st rest b F w).
Proof. intros c st rest b F w K O G H.
  assert (Here : forall w0, cl w0 -> inv (F,w0)) by (intros w0 X; split; [exact G|exact X]).
  destruct st as [v t|p|p|v k p|v u|v p|p u|u|v|v|v u|v s|v k r|md p|xa ya|la|lb|vs|vo g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [s_leaf]; cbn [off1] in O;
    try (apply Here; exact H); try (apply define_inv; assumption); try (apply K; assumption).
  - (* SObj *) split; [exact G|]. apply (note_obj_inv cl); auto.
  - (* SRef *) destruct O as [->|[Nv Np]]; [apply define_inv; [exact G|apply cl_read; exact H]|]. pose proof (resolve_ge F w p Np) as [Rc Rt].
    pose proof (@good_v F v Nv) as Gv.
    destruct k; try (apply define_inv; [assumption|apply cl_read; exact H]).
    all: cbv zeta; match goal with |- context [s1_define ?f ?u ?z] => assert (U : cl u) by (repeat match goal with |- context [if ?t then with_bad _ else _] => destruct t end; exact H);
           pose proof (@define_inv f u z G U) as D; destruct (s1_define f u z) as [G1 w1] eqn:Ed; destruct D as [D1 D2]; cbn [fst snd] in D1, D2 end.
    all: assert (Gv1 : good (vhid G1 v)) by exact Nv; split; [exact D1|]; cbn [snd]; apply cl_hold; [|exact Gv1];
         apply cl_E; [|unfold at_static; destruct (static_op _); [apply copy_ge; apply gn_nodes; [exact I|exact Gv1]|apply Forall_nil]];
         apply cl_E; [apply cl_E; [exact D2|apply through_ge; [exact Rt|exact Gv1]]
                     |apply copy_ge; [unfold behind; destruct (plain_op _); [apply Forall_nil|apply gn_view, Rc]|repeat constructor; exact Gv1]].
  - (* SCopy *) cbv zeta. pose proof (@define_inv F (s9_moveread F w u (vtype F v)) v G H) as D.
    destruct (s1_define F _ v) as [G1 w1]. destruct D as [D1 D2]. split; [exact D1|]. cbn [fst snd] in *. pose proof (v_x D1) as Vx. pose proof D1 as (_ & _ & T1 & _).
    unfold vtype in *. rewrite T1 in *. apply cl_put; [exact D1|exact D2| |]; [exact O|]. destruct (Nat.eq_dec v x) as [->|Nv]; [left; exact Vx|right; exact Nv].
  - (* SLoad *) cbv zeta. pose proof (resolve_ge F w p O) as [Rc Rt].
    match goal with |- context [s1_define ?f ?u ?z] => assert (U : cl u) by (repeat match goal with |- context [if ?c then with_bad _ else _] => destruct c end; exact H);
      pose proof (@define_inv f u z G U) as D; destruct (s1_define f u z) as [G1 w1]; destruct D as [D1 D2]; cbn [fst snd] in D1, D2 end.
    assert (Vv : raw_ (vtype F v) \/ v <> x) by (destruct (Nat.eq_dec v x) as [->|Nv]; [left; exact (v_x G)|right; exact Nv]).
    match goal with |- context [with_E ?e w1] => assert (D' : cl (with_E e w1)) end.
    { destruct Vv as [Vv|Nv]; [rewrite (of_raw _ Vv); apply cl_E; [exact D2|constructor]|]. apply cl_E; [exact D2|]. apply of_ge, copy_ge; [apply gn_view, Rc|apply gn_nodes; exact Nv]. }
    destruct (decays_ty (place_ty (fty F) p) (vtype F v)) eqn:Dc; [|split; [exact D1|exact D']].
    assert (Nv : v <> x). { destruct Vv as [Vv|Nv]; [|exact Nv]. exfalso. destruct (place_ty (fty F) p) as [[| |[] ?]|]; try discriminate Dc; destruct (vtype F v) as [[| |[] ?]|]; try discriminate Dc; discriminate Vv. }
    split; [exact D1|]. cbn [snd]. apply cl_hold; [|exact Nv].
    match goal with |- cl (acc ?m _ _ _) => change (cl m) end. apply cl_E; [exact D'|apply through_ge; [exact Rt|exact Nv]].
  - (* SStore *) destruct O as [Np O]. apply Here. pose proof G as (_ & _ & T1 & _). apply cl_put; [exact G|exact H|rewrite T1; exact O|right; apply resolve_ge, Np].
  - (* SGst *) apply Here. apply cl_put; [exact G|exact H|intro Z; contradiction|right; exact I].
  - (* SGld *) cbv zeta. pose proof (@define_inv F (acc w BStat [] MR) v G H) as D. destruct (s1_define F _ v) as [G1 w1]. destruct D as [D1 D2].
    split; [exact D1|]. cbn [snd]. apply cl_E; [exact D2|apply copy_ge; apply gn_nodes; [exact I|exact O]].
  - (* SAcc *) cbv zeta. destruct md; try (apply Here; exact H). destruct (base_eqb _ BStat); apply Here; exact H.
  - (* SRet *) apply Here. cbn [snd]. pose proof G as (_ & GR & _ & T2).
    assert (Q : forall l, (forall i, In (i,x) l -> raw_ (ret_ty rett i)) -> forall w0, cl w0 -> cl (fold_left (ret_one F b) l w0)).
    { induction l as [|[i u] l IH]; intros L w0 H0; [exact H0|]. cbn [fold_left]. apply IH; [intros j J; apply L; right; exact J|]. unfold ret_one. cbv zeta. cbn [fst snd].
      destruct (fR F) as [R|] eqn:Q; [|exact H0]. apply cl_put; [exact G|exact H0| |right; exact (GR R eq_refl)]. intros ->. rewrite T2. apply L. left. reflexivity. }
    apply Q; [exact O|exact H].
  - (* SKill *) apply Here. apply (end_obj_inv cl); auto. Qed.
Lemma declare_inv : forall F w b s v e, fg F -> cl w -> inv (s5_declare F w b s v e).
Proof. intros F w b s v e G H. unfold s5_declare. destruct e; split; try exact H; exact G. Qed.
Lemma cl_ended : forall F w b st r d, cl w -> cl (s5_ended P F w b st r d).
Proof. intros F w b st r d. unfold s5_ended. revert w. induction d as [|v d IH]; intros w H; [exact H|]. cbn [fold_left]. apply IH. destruct (ends_here P F st r v); exact H. Qed.
Definition ws_keeps (ws:stmt -> nat -> frame -> facts -> frame * facts) (st:stmt) : Prop := off st -> forall b F w, fg F -> cl w -> inv (ws st b F w).
Lemma list_inv : forall c ws, keeps c -> forall l, Forall (ws_keeps ws) l -> offl l -> forall b decls F w, fg F -> cl w -> inv (walk_list P dt c ws l b decls F w).
Proof. intros c ws K l Q. induction Q as [|s r Qx Qr IH]; intros O b decls F w G H; [split; assumption|]. destruct O as [O Or]. specialize (IH Or). cbn [walk_list].
  destruct s; cbn [compound];
  first
  [ match goal with |- context [s_leaf ?dd ?cc ?s0 ?rr ?bb ?G0 ?u] =>
      let U := fresh "U" in let D := fresh "D" in
      assert (U : cl u) by (apply cl_ended; exact H); pose proof (@leaf_inv cc s0 rr bb G0 u K O G U) as D; destruct (s_leaf dd cc s0 rr bb G0 u) as [G1 w1];
      apply IH; apply D end
  | match goal with |- context [s5_declare ?G0 ?u ?bb ?s ?v ?e] =>
      let D := fresh "D" in pose proof (@declare_inv G0 u bb s v e G H) as D; destruct (s5_declare G0 u bb s v e) as [G1 w1]; apply IH; apply D end
  | match goal with |- context [let '(_,_) := ?f ?s ?bb ?G0 ?u in _] =>
      let D := fresh "D" in pose proof (Qx O bb G0 u G H) as D; destruct (f s bb G0 u) as [G1 w1]; destruct D; apply IH; [assumption|apply cl_ended; assumption] end ]. Qed.
Lemma walk_inv : forall c, keeps c -> forall st, ws_keeps (walk_s P dt c) st.
Proof. intros c K. apply (stmt_ind_l (ws_keeps (walk_s P dt c))). intro s. unfold ws_keeps.
  assert (Sub : forall l lp, Forall (ws_keeps (walk_s P dt c)) l -> offl l -> forall b F w, fg F -> cl w ->
     inv (let i := fnblk w in let w0 := open_blk (Some b) lp (S (fpos w)) w in
          let '(G, w1) := walk_list P dt c (walk_s P dt c) l i [] F w0 in (G, close_blk i w1))).
  { intros l lp Q O b F w G H. cbv zeta. pose proof (@list_inv c _ K l Q O (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w) G H) as D.
    destruct (walk_list _ _ _ _ _ _ _ _ _) as [G1 w1]. exact D. }
  destruct s as [v0 t0|p|p|v0 k p|v0 u|v0 p|p u|u|v0|v0|v0 u|v0 s|v0 k r|md p|xa ya|la|lb|vs|vo g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v0|v0 t0|xl xb|xe]; try (intros; split; assumption).
  - intros Ka Kb [Oa Ob] bb F w G H. cbn [walk_s]. cbv zeta. pose proof (Sub xa false Ka Oa bb F w G H) as D. cbv zeta in D.
    destruct (walk_list P dt c (walk_s P dt c) xa _ _ _ _) as [G1 w1]. destruct D as [D1 D2].
    pose proof (Sub ya false Kb Ob bb G1 _ D1 D2) as E. cbv zeta in E.
    destruct (walk_list P dt c (walk_s P dt c) ya _ _ _ _) as [G2 w2]. exact E.
  - intros Q O bb F w G H. cbn [walk_s]. cbv zeta. pose proof (Sub _ true Q O bb F w G H) as D. cbv zeta in D.
    destruct (walk_list P dt c (walk_s P dt c) la _ _ _ _) as [G1 w1]. exact D.
  - intros Q O bb F w G H. cbn [walk_s]. exact (Sub _ false Q O bb F w G H).
  - intros Q O bb F w G H. cbn [walk_s]. cbv zeta. pose proof (Sub _ false Q O bb F w G H) as D. cbv zeta in D.
    destruct (walk_list P dt c (walk_s P dt c) xb _ _ _ _) as [G1 w1]. destruct D as [D1 D2].
    split; [exact D1|exact D2]. Qed.
Lemma sig_call_inv : forall d, keeps (call_s P dt st_sig d).
Proof. intros d F w v g args b O G H.
  assert (E : call_s P dt st_sig d F w v g args b = call_s P dt st_sig 0 F w v g args b) by (destruct d; reflexivity).
  rewrite E. clear E d. cbn [call_s]. cbn [off1] in O. destruct (find_fn P g) as [h|]; [|split; [exact G|exact H]]. cbv zeta. specialize (fun p => O h p eq_refl).
  pose proof G as (G1 & G2 & G3 & G4).
  assert (N : exists m, fcall F = S m) by (destruct (fcall F); [lia|eexists; reflexivity]). destruct N as [m N].
  match goal with |- context [fold_left ?f ?l ?w0] => assert (A : cl (fold_left f l w0)) end.
  { match goal with |- cl (fold_left ?f ?l ?w0) => assert (Z : cl w0) by (destruct (nodup_b _); exact H); revert Z; generalize w0; revert O; generalize l end.
    intro l0. induction l0 as [|[[p pt] a] r IHr]; intros O w1 Z; [exact Z|]. cbn [fold_left]. apply IHr; [intros q Iq; apply O; right; exact Iq|]. apply cl_put; [exact G|exact Z| |right; rewrite N; exact I].
    intros ->. exact (O (p,pt) (or_introl eq_refl)). }
  match goal with |- context [tickw ?m0] => assert (M : cl m0) end.
  { apply cl_E; [exact A|]. apply s10_ge.
    - intros p P0. apply in_map_iff in P0 as (z & <- & _). cbn [snd]. rewrite N. exact I.
    - exact I. }
  match goal with |- inv (fold_left (recv_one ?R) ?l (?f, ?u)) => apply (recvs_inv inv R); [|split; [split; [cbn; lia|exact (proj2 G)]|exact M]] end.
  intros [f0 u0] x0 [H1 H2]. cbn [fst snd] in H1, H2. unfold recv_one. pose proof (@define_inv f0 u0 x0 H1 H2) as D.
  destruct (s1_define f0 u0 x0) as [G9 w9]. destruct D as [D1 D2]. split; [exact D1|]. cbn [fst snd] in *.
  destruct (Nat.eq_dec x0 x) as [->|Nx]; [rewrite (of_raw _ (v_x D1)); apply cl_E; [exact D2|constructor]|].
  apply cl_E; [exact D2|apply of_ge, copy_ge; apply gn_nodes; [exact I|exact Nx]]. Qed.
Lemma params_inv : forall g b F w, fg F -> cl w -> inv (declare_params P g b F w).
Proof. intros g b F w G H. unfold declare_params. revert F w G H. induction (params g) as [|p r IH]; intros F w G H; [split; assumption|]. cbn [fold_left].
  match goal with |- context [s5_declare F w b ?s ?v ?e] => pose proof (@declare_inv F w b s v e G H) as D; destruct (s5_declare F w b s v e) as [G1 w1] end.
  apply IH; apply D. Qed.
End Off.

Theorem facts_cut : forall P dt g, carries (tlookup (vars (infer P g)) x) = false -> offl P (infer P g) (ret g) (body g) -> cl (fst (fst (facts_of P dt false g))).
Proof. intros P dt g Tx O. unfold facts_of. cbv zeta.
  match goal with |- context [declare_params P g 0 ?F ?w] => assert (Z : cl w) by (split; constructor); assert (Y : fg (infer P g) (ret g) F) by (split; [cbn; lia|split; [intros R0 Q; injection Q as <-; exact I|split; reflexivity]]);
    pose proof (@params_inv P (infer P g) (ret g) g 0 F w Y Z) as D; destruct (declare_params P g 0 F w) as [G w1]; destruct D as [D1 D2]; cbn [fst snd] in D1, D2 end.
  match goal with |- context [fold_left ?f ?l w1] => assert (D3 : cl (fold_left f l w1)) end.
  { assert (B : forall l w0, cl w0 -> (forall pa, In pa l -> snd pa = HArg 0 0 (fst pa)) ->
       cl (fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in with_E (s3_copy (nodes (snd pa)) (vnodes G (fst pa))) w) l w0)).
    { induction l as [|pa r IH]; intros w0 T Q; [exact T|]. cbn [fold_left]. apply IH; [|intros; apply Q; right; assumption].
      cbv zeta. apply cl_cut; [exact T|]. rewrite (Q pa (or_introl eq_refl)). apply bind_cut. }
    apply B; [exact D2|]. intros pa I0. apply in_map_iff in I0 as (z & <- & _). reflexivity. }
  match goal with |- context [walk_body P dt ?c ?l ?i ?de G ?w2] =>
    pose proof (@list_inv P _ _ dt Tx c _ (@sig_call_inv P _ _ dt Tx (length P)) l (proj2 (Forall_forall _ l) (fun s _ => @walk_inv P _ _ dt Tx c (@sig_call_inv P _ _ dt Tx (length P)) s)) O i de G w2 D1 D3) as W end.
  unfold walk_body, call_f. destruct (walk_list _ _ _ _ _ _ _ _ _) as [G2 w3]. destruct W as [_ W]. exact W. Qed.
(** no reference made in the body depends on what the variable holds *)
Theorem data_behind : forall P dt g h c f, carries (tlookup (vars (infer P g)) x) = false -> offl P (infer P g) (ret g) (body g) ->
  let w := fst (fst (facts_of P dt false g)) in In h (fH w) -> dep_cover w (hnode h) c -> chid c <> HVar f x.
Proof. intros P dt g h c f Tx O w Ih (_ & m & D & J) E. destruct (@facts_cut P dt g Tx O) as [Ce Ch]. fold w in Ce, Ch. rewrite Forall_forall in Ch.
  pose proof (cut_dep Ce D (Ch h Ih)) as G. rewrite E in J. destruct J as [<-|[<-|[<-|[]]]]; exact (G eq_refl). Qed.
End WithTable.

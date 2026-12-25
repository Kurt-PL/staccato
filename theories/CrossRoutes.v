(** CrossRoutes.v -- (11) carries over from a generic body to an instance whose [T] parameters are several parameters: [instance_routes].
    Premises: a map of dependences ([Hdep], from [FactMaps.hom_depends]), tidy edges ([CrossEdges.facts_tidy]), and routes of the instance that
    are the full product of those of the generic signature ([prodr]).  Nothing depends on the places of declaration. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline CrossEdges.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [kap]: the constituent parameter of the instance -> the parameter of the generic body; [sig]: what the other holders of the body map to
    (the constituent variables to their variable) *)
Section Lift.
  Variables (kap:nat -> nat) (sig:hid -> hid) (ps ps':list nat) (rs rs':list (slot*slot)).
  Hypothesis kin : forall q, In q ps' -> In (kap q) ps.
  Hypothesis ksur : forall p, In p ps -> exists q, In q ps' /\ kap q = p.
  Definition ksl (s:slot) : slot := match s with SlP q l => SlP (kap q) l | _ => s end.
  Definition valid (s:slot) : Prop := match s with SlP q _ => In q ps' | _ => True end.
  Hypothesis prodr : forall a b a' b', In (a,b) rs -> ksl a' = a -> ksl b' = b -> valid a' -> valid b' -> In (a',b') rs'.
  Hypothesis fur : further_ret rs' = further_ret rs.

  Definition A : list (nat*hid) := map (fun p => (p, par p)) ps.
  Definition A' : list (nat*hid) := map (fun p => (p, par p)) ps'.
  Definition phi (h:hid) : hid := match h with HArg 0 0 q => par (kap q) | HStat => HStat | HRet => HRet | _ => sig h end.
  Definition nmk (n:node) : node := mkN (phi (nh n)) (nd n) (ng n).
  Definition hY (h:hid) : Prop := h = HStat \/ h = HRet \/ exists p, In p ps /\ h = par p.
  Definition hX (h:hid) : Prop := h = HStat \/ h = HRet \/ exists q, In q ps' /\ h = par q.
  Definition dom (n:node) : Prop := hX (nh n).
  Definition at_ (h:hid) (n:node) : node := mkN h (nd n) (ng n).
  Definition unsplit (h:hid) : Prop := h = HStat \/ h = HRet.

  Lemma look_in : forall l p h, alook_ (map (fun p => (p, par p)) l) p = Some h -> In p l /\ h = par p.
  Proof. intros l p h. unfold alook_. destruct (find _ _) as [z|] eqn:F; [|discriminate]. intro Q. injection Q as <-.
    apply find_some in F as [Ie E]. apply in_map_iff in Ie as (x & <- & Ie). cbn in *. apply Nat.eqb_eq in E. subst. auto. Qed.
  Lemma look_ok : forall l p, In p l -> alook_ (map (fun p => (p, par p)) l) p = Some (par p).
  Proof. intros l p Ie. unfold alook_. induction l as [|x r IH]; [destruct Ie|]. cbn [map find fst].
    destruct (Nat.eqb_spec x p) as [->|N]; [reflexivity|]. apply IH. destruct Ie; [contradiction|assumption]. Qed.

  (* ---------- preimages of holders ---------- *)
  Definition over (h' h:hid) : Prop := hX h' /\ phi h' = h.
  Lemma over_unsplit : forall h' h, unsplit h -> over h' h -> h' = h.
  Proof. intros h' h U [[->|[->|(q & _ & ->)]] E]; cbn in E; auto. subst h. destruct U as [U|U]; discriminate U. Qed.
  Lemma hY_over : forall h, hY h -> exists h', over h' h.
  Proof. intros h [->|[->|(p & Ie & ->)]]; [exists HStat|exists HRet|]; try (split; [unfold hX; auto|reflexivity]).
    destruct (ksur _ Ie) as (q & J & <-). exists (par q). split; [right; right; eauto|reflexivity]. Qed.

  (* ---------- structural edges are the same at every holder ---------- *)
  Lemma aux_at : forall h a b, In (a,b) (aux_edges h) -> nh a = h /\ nh b = h /\ forall h', In (at_ h' a, at_ h' b) (aux_edges h').
  Proof. intros h a b H. unfold aux_edges, ins_edges, down_edges in *. cbn [isI ng tag_eqb V app] in H.
    repeat (destruct H as [H|H]; [injection H as <- <-; repeat split; try reflexivity; intro h'; unfold aux_edges, ins_edges, down_edges, at_; cbn; auto 20|]).
    destruct H. Qed.

  (* ---------- the edges of one route ---------- *)
  (** an edge of [E h1 h2] is structural at one of the two, or goes between them, and then it is there for every choice of the two *)
  Definition cross (E:hid -> hid -> list edge) (h1 h2:hid) : Prop := forall a b, In (a,b) (E h1 h2) ->
    In (a,b) (aux_edges h1) \/ In (a,b) (aux_edges h2) \/
    exists side:bool, nh a = (if side then h2 else h1) /\ nh b = (if side then h1 else h2) /\
      forall h1' h2' F, incl (E h1' h2') F -> depends F (at_ (if side then h2' else h1') a) (at_ (if side then h1' else h2') b).
  Lemma cross_app : forall E1 E2 h1 h2, cross E1 h1 h2 -> cross E2 h1 h2 -> cross (fun x y => E1 x y ++ E2 x y) h1 h2.
  Proof. intros E1 E2 h1 h2 C1 C2 a b H. apply in_app_iff in H as [H|H]; [destruct (C1 _ _ H) as [K|[K|(s & P & Q & K)]]|destruct (C2 _ _ H) as [K|[K|(s & P & Q & K)]]]; auto;
    right; right; exists s; repeat split; auto; intros h1' h2' F Ie; apply K; intros z Z; apply Ie, in_app_iff; auto. Qed.
  Lemma cross_eq : forall E F h1 h2, (forall x y e, In e (E x y) <-> In e (F x y)) -> cross F h1 h2 -> cross E h1 h2.
  Proof. intros E F h1 h2 Q C a b H. apply Q in H. destruct (C a b H) as [K|[K|(s & P & R0 & K)]]; auto. right; right. exists s. repeat split; auto.
    intros h1' h2' Z Ie. apply K. intros e He. apply Ie, Q, He. Qed.
  Lemma cross_nil : forall h1 h2, cross (fun _ _ => []) h1 h2. Proof. intros h1 h2 a b []. Qed.
  Lemma dep_in : forall F a b, In (a,b) F -> depends F a b. Proof. intros. apply rt_step. assumption. Qed.
  Lemma mk_dep : forall F a b, incl (mk_edge a b) F -> depends F a b.
  Proof. intros F a b Ie. unfold mk_edge in Ie. destruct (node_eqb a b) eqn:Q.
    - apply node_eqb_spec in Q. subst. apply rt_refl.
    - apply dep_in, Ie. left. reflexivity. Qed.
  Lemma mk_is : forall a b x y, In (x,y) (mk_edge a b) -> x = a /\ y = b.
  Proof. intros a b x y H. unfold mk_edge in H. destruct (node_eqb a b); [destruct H|]. destruct H as [H|[]]. injection H as <- <-. auto. Qed.

  (** the levels of a holder that a route reads *)
  Definition src3 (h:hid) (l0 l1:nat) : list node := [V h l0; V h l1; V h 2].
  Definition lv (l:nat) : Prop := 1 <= l <= 2.
  Lemma ins_aux : forall h d a b, lv d -> In (a,b) (ins_edges (V h d)) -> In (a,b) (aux_edges h).
  Proof. intros h d a b L H. unfold aux_edges. assert (d = 1 \/ d = 2) as [-> | ->] by (unfold lv in L; lia); rewrite !in_app_iff; auto. Qed.
  Lemma down_aux : forall h d a b, lv d -> In (a,b) (down_edges (V h d)) -> In (a,b) (aux_edges h).
  Proof. intros h d a b L H. unfold aux_edges. assert (d = 1 \/ d = 2) as [-> | ->] by (unfold lv in L; lia); rewrite !in_app_iff; auto. Qed.

  (** one source node [V h1 lx] stored at [V h2 ly]; [deep]: below level 0 *)
  Lemma cross_store1 : forall (deep:bool) lx ly h1 h2, (deep = true -> lv lx) -> lv ly ->
    cross (fun x y => ins_edges (V y ly) ++ mk_edge (V x lx) (ins_ (V y ly))
             ++ (if deep then ins_edges (V x lx) ++ down_edges (V y ly) ++ mk_edge (down_ (V y ly)) (ins_ (V x lx)) else [])) h1 h2.
  Proof. intros deep lx ly h1 h2 Lx Ly a b H. apply in_app_iff in H as [H|H]; [right; left; exact (ins_aux Ly H)|].
    apply in_app_iff in H as [H|H].
    - apply mk_is in H as [-> ->]. right; right. exists false. repeat split. intros h1' h2' F Ie. apply mk_dep. intros z Z. apply Ie, in_app_iff. right. apply in_app_iff. left. exact Z.
    - destruct deep; [|destruct H]. apply in_app_iff in H as [H|H]; [left; exact (ins_aux (Lx eq_refl) H)|].
      apply in_app_iff in H as [H|H]; [right; left; exact (down_aux Ly H)|].
      apply mk_is in H as [-> ->]. right; right. exists true. repeat split. intros h1' h2' F Ie. apply mk_dep. intros z Z. apply Ie.
      rewrite !in_app_iff. right. right. right. right. exact Z. Qed.
  Lemma cross_store : forall l0 l1 c h1 h2, l0 <= 2 -> lv l1 -> lv c -> cross (fun x y => s3_store (src3 x l0 l1) (V y c)) h1 h2.
  Proof. intros l0 l1 c h1 h2 L0 L1 Lc. unfold s3_store, src3. cbn [store_from nd nh V].
    assert (M : forall k, lv (Nat.min (c + k) 2)) by (intro k; unfold lv in *; lia).
    assert (L2 : lv 2) by (unfold lv; lia).
    eapply cross_eq; [|apply cross_app; [exact (@cross_store1 false l0 _ h1 h2 (fun q => ltac:(discriminate q)) (M 0))|
      apply cross_app; [exact (@cross_store1 true l1 _ h1 h2 (fun _ => L1) (M 1))|exact (@cross_store1 true 2 _ h1 h2 (fun _ => L2) (M 2))]]].
    intros x y e. cbn [Nat.ltb Nat.leb]. rewrite !in_app_iff. cbn [In]. tauto. Qed.
  Lemma cross_dest : forall l0 l1 l h1 h2, l0 <= 2 -> lv l1 -> cross (fun x y => dest_store (src3 x l0 l1) y l) h1 h2.
  Proof. intros l0 l1 l h1 h2 L0 L1. unfold dest_store. apply cross_app.
    - destruct (Nat.eqb l 3); [apply cross_nil|apply cross_store; auto; unfold lv; lia].
    - destruct (Nat.leb 2 l); [apply cross_store; auto; unfold lv; lia|apply cross_nil]. Qed.
  Lemma cross_copy1 : forall lx i h1 h2, (0 < i -> lv lx) -> i <= 2 -> cross (fun x y => copy1 (V x lx) (V y i)) h1 h2.
  Proof. intros lx i h1 h2 Lx Li a b H. unfold copy1 in H. cbn [nd V] in H. apply in_app_iff in H as [H|H].
    - apply mk_is in H as [-> ->]. right; right. exists false. repeat split. intros h1' h2' F Ie. apply mk_dep. intros z Z. apply Ie. unfold copy1. apply in_app_iff. left. exact Z.
    - destruct (Nat.ltb_spec 0 i) as [P|P]; [|destruct H]. assert (Ly : lv i) by (unfold lv; lia). pose proof (Lx P) as Lx'.
      assert (Inc : forall h1' h2' F, incl (copy1 (V h1' lx) (V h2' i)) F ->
                incl (mk_edge (ins_ (V h2' i)) (ins_ (V h1' lx))) F /\ incl (mk_edge (down_ (V h1' lx)) (down_ (V h2' i))) F).
      { intros h1' h2' F Ie. unfold copy1 in Ie. cbn [nd V] in Ie. destruct (Nat.ltb_spec 0 i) as [_|]; [|lia].
        split; intros z Z; apply Ie; rewrite !in_app_iff; [right; right; right; left; exact Z|right; right; right; right; right; right; exact Z]. }
      apply in_app_iff in H as [H|H]; [right; left; exact (ins_aux Ly H)|].
      apply in_app_iff in H as [H|H]; [left; exact (ins_aux Lx' H)|].
      apply in_app_iff in H as [H|H].
      { apply mk_is in H as [-> ->]. right; right. exists true. repeat split. intros h1' h2' F Ie. apply mk_dep. exact (proj1 (Inc h1' h2' F Ie)). }
      apply in_app_iff in H as [H|H]; [left; exact (down_aux Lx' H)|].
      apply in_app_iff in H as [H|H]; [right; left; exact (down_aux Ly H)|].
      apply mk_is in H as [-> ->]. right; right. exists false. repeat split. intros h1' h2' F Ie. apply mk_dep. exact (proj2 (Inc h1' h2' F Ie)). Qed.
  Lemma cross_copy : forall l0 l1 h1 h2, l0 <= 2 -> lv l1 -> cross (fun x y => s3_copy (src3 x l0 l1) (nodes y)) h1 h2.
  Proof. intros l0 l1 h1 h2 L0 L1. unfold s3_copy, src3, nodes. cbn [combine flat_map fst snd].
    apply (@cross_app (fun x y => copy1 (V x l0) (V y 0))); [apply cross_copy1; lia|].
    apply (@cross_app (fun x y => copy1 (V x l1) (V y 1))); [apply cross_copy1; [intros _; exact L1|lia]|].
    apply (@cross_app (fun x y => copy1 (V x 2) (V y 2))); [apply cross_copy1; [intros _; unfold lv; lia|lia]|apply cross_nil]. Qed.

  (** what [route_edges] does for the source holder [h1], read from the level [f], and the target holder [h2] *)
  Inductive tk := TCopy | TDest (l:nat).
  Definition core (f:nat) (t:tk) (h1 h2:hid) : list edge :=
    flat_map (fun k => let src := nodes h1 in let y := [nth_node src k; nth_node src (Nat.min (k+1) 2); nth_node src 2] in
                       match t with TCopy => s3_copy y (nodes h2) | TDest l => dest_store y h2 l end) (seq f (3 - f)).
  Lemma cross_core : forall f t h1 h2, f <= 2 -> cross (core f t) h1 h2.
  Proof. intros f t h1 h2 Lf. unfold core.
    assert (One : forall k, k <= 2 -> cross (fun x y => let src := nodes x in let z := [nth_node src k; nth_node src (Nat.min (k+1) 2); nth_node src 2] in
                       match t with TCopy => s3_copy z (nodes y) | TDest l => dest_store z y l end) h1 h2).
    { intros k Lk. assert (E : forall x, [nth_node (nodes x) k; nth_node (nodes x) (Nat.min (k+1) 2); nth_node (nodes x) 2] = src3 x k (Nat.min (k+1) 2)).
      { intro x. destruct k as [|[|[|k]]]; [reflexivity|reflexivity|reflexivity|lia]. }
      assert (L1 : lv (Nat.min (k+1) 2)) by (unfold lv; lia).
      intros a b H. cbv beta zeta in H. rewrite E in H. destruct t as [|l].
      - destruct (@cross_copy k _ h1 h2 Lk L1 a b H) as [K|[K|(s & P & Q & K)]]; auto. right; right. exists s. repeat split; auto.
        intros h1' h2' F Ie. apply K. cbv beta zeta in Ie. rewrite E in Ie. exact Ie.
      - destruct (@cross_dest k _ l h1 h2 Lk L1 a b H) as [K|[K|(s & P & Q & K)]]; auto. right; right. exists s. repeat split; auto.
        intros h1' h2' F Ie. apply K. cbv beta zeta in Ie. rewrite E in Ie. exact Ie. }
    assert (S : forall l, (forall k, In k l -> k <= 2) -> cross (fun x y => flat_map (fun k => let src := nodes x in let z := [nth_node src k; nth_node src (Nat.min (k+1) 2); nth_node src 2] in
                       match t with TCopy => s3_copy z (nodes y) | TDest l0 => dest_store z y l0 end) l) h1 h2).
    { induction l as [|k r IH]; intros Q; [apply cross_nil|]. cbn [flat_map]. apply cross_app; [apply One, Q; left; reflexivity|apply IH; intros; apply Q; right; assumption]. }
    apply S. intros k Ie. apply in_seq in Ie. lia. Qed.

  (* ---------- the edges of the routes of the instance over those of the generic signature ---------- *)
  Definition rts (B:list (nat*hid)) (r:list (slot*slot)) : list edge := flat_map (route_edges B HRet) r.
  Definition src_of (B:list (nat*hid)) (s:slot) : option (hid * nat) :=
    match s with SlStatic => Some (HStat, 0) | SlP p l => match alook_ B p with Some h => Some (h, Nat.min l 2) | None => None end | SlRet _ => None end.
  Definition tgt_of_ (B:list (nat*hid)) (t:slot) : option (hid * tk) :=
    match t with SlStatic => Some (HStat, TCopy) | SlRet l => Some (HRet, if Nat.eqb l 0 then TCopy else TDest l)
    | SlP p l => match alook_ B p with Some h => Some (h, TDest l) | None => None end end.
  Lemma route_core : forall B s t, route_edges B HRet (s,t) =
    match src_of B s, tgt_of_ B t with Some (h1,f), Some (h2,k) => core f k h1 h2 | _, _ => [] end.
  Proof. intros B s t. unfold route_edges, src_of, tgt_of_, core, STAT.
    assert (N : forall l:list nat, flat_map (fun _ => @nil edge) l = []) by (induction l; auto).
    destruct s as [p l|l|]; [destruct (alook_ B p)| |]; try reflexivity; cbv zeta;
    (destruct t as [q m|m|]; [destruct (alook_ B q); [reflexivity|apply N]|destruct (Nat.eqb m 0); reflexivity|reflexivity]). Qed.
  Lemma src_lift : forall s h1 f h1', src_of A s = Some (h1,f) -> over h1' h1 ->
    f <= 2 /\ hY h1 /\ exists s', ksl s' = s /\ valid s' /\ src_of A' s' = Some (h1',f).
  Proof. intros s h1 f h1' Q O. destruct s as [p l|l|]; cbn [src_of] in Q; [|discriminate|].
    - destruct (alook_ A p) as [h|] eqn:E; [|discriminate]. injection Q as <- <-. apply look_in in E as [Ie ->].
      split; [lia|]. split; [right; right; eauto|]. destruct O as [[->|[->|(q & J & ->)]] P]; try discriminate P. cbn in P. injection P as P.
      exists (SlP q l). cbn [ksl valid src_of]. rewrite P. unfold A'. rewrite (look_ok ps' q J). auto.
    - injection Q as <- <-. split; [lia|]. split; [left; reflexivity|]. rewrite (@over_unsplit h1' HStat (or_introl eq_refl) O).
      exists SlStatic. cbn. auto. Qed.
  Lemma tgt_lift : forall t h2 k h2', tgt_of_ A t = Some (h2,k) -> over h2' h2 ->
    hY h2 /\ exists t', ksl t' = t /\ valid t' /\ tgt_of_ A' t' = Some (h2',k).
  Proof. intros t h2 k h2' Q O. destruct t as [p l|l|]; cbn [tgt_of_] in Q.
    - destruct (alook_ A p) as [h|] eqn:E; [|discriminate]. injection Q as <- <-. apply look_in in E as [Ie ->].
      split; [right; right; eauto|]. destruct O as [[->|[->|(q & J & ->)]] P]; try discriminate P. cbn in P. injection P as P.
      exists (SlP q l). cbn [ksl valid tgt_of_]. rewrite P. unfold A'. rewrite (look_ok ps' q J). auto.
    - injection Q as <- <-. split; [right; left; reflexivity|]. rewrite (@over_unsplit h2' HRet (or_intror eq_refl) O). exists (SlRet l). cbn. auto.
    - injection Q as <- <-. split; [left; reflexivity|]. rewrite (@over_unsplit h2' HStat (or_introl eq_refl) O). exists SlStatic. cbn. auto. Qed.

  (* ---------- the two graphs ---------- *)
  Definition E' : list edge := seen_edges A' HRet ++ s10_routes rs' A' HRet.
  Definition G  : list edge := seen_edges A HRet ++ s10_routes rs A HRet.
  Definition base (r:list (slot*slot)) : list edge :=
    unless_ (further_ret r) (mk_edge (V HRet 2) (V HRet 1)) ++ down_edges (V HRet 2) ++ down_edges (V HRet 1)
    ++ unless_ (further_ret r) (mk_edge (down_ (V HRet 2)) (down_ (V HRet 1)))
    ++ ins_edges (V HRet 2) ++ ins_edges (V HRet 1) ++ unless_ (further_ret r) (mk_edge (ins_ (V HRet 2)) (ins_ (V HRet 1)))
    ++ nearer HStat ++ flat_map (fun x => flat_map (fun y => mk_edge x y) STAT) STAT.
  Definition home (e:edge) : Prop := nh (fst e) = nh (snd e) /\ unsplit (nh (fst e)).
  Lemma mk_home : forall a b, nh a = nh b -> unsplit (nh a) -> Forall home (mk_edge a b).
  Proof. intros a b P Q. unfold mk_edge. destruct (node_eqb a b); [apply Forall_nil|]. apply Forall_cons; [split; assumption|apply Forall_nil]. Qed.
  Lemma ins_home : forall n, unsplit (nh n) -> Forall home (ins_edges n).
  Proof. intros [h d g] U. unfold ins_edges, down_edges. destruct g; cbn; repeat apply Forall_cons; try apply Forall_nil; split; cbn; auto. Qed.
  Lemma down_home : forall n, unsplit (nh n) -> Forall home (down_edges n).
  Proof. intros [h d g] U. apply Forall_cons; [split; cbn; auto|apply Forall_nil]. Qed.
  Lemma base_home : forall r a b, In (a,b) (base r) -> nh a = nh b /\ unsplit (nh a).
  Proof. intros r a b H. assert (K : Forall home (base r)); [|rewrite Forall_forall in K; exact (K _ H)].
    assert (UR : unsplit HRet) by (right; reflexivity). assert (US : unsplit HStat) by (left; reflexivity).
    assert (U : forall l, Forall home l -> Forall home (unless_ (further_ret r) l)) by (intros l Z; destruct (further_ret r); [apply Forall_nil|exact Z]).
    unfold base, nearer. cbv zeta. repeat (apply Forall_app; split); try apply U;
      try apply Forall_nil; try (apply mk_home; [reflexivity|assumption]); try (apply ins_home; assumption); try (apply down_home; assumption). Qed.

  Lemma s10_split : forall B r, s10_routes r B HRet = flat_map (fun p => aux_edges (snd p)) B ++ base r ++ rts B r.
  Proof. intros B r. unfold s10_routes, base, rts. rewrite <- !app_assoc. reflexivity. Qed.
  Definition S_ (a b:node) : Prop := (exists h, hY h /\ In (a,b) (aux_edges h)) \/ (unsplit (nh a) /\ unsplit (nh b) /\ In (a,b) (base rs)).
  Definition R_ (a b:node) : Prop := exists h1 h2 (side:bool), hY h1 /\ hY h2 /\
    nh a = (if side then h2 else h1) /\ nh b = (if side then h1 else h2) /\
    forall h1' h2', over h1' h1 -> over h2' h2 -> depends E' (at_ (if side then h2' else h1') a) (at_ (if side then h1' else h2') b).

  Lemma aux_in_E' : forall h a b, hX h -> In (a,b) (aux_edges h) -> In (a,b) E'.
  Proof. intros h a b H Ie. unfold E', seen_edges. apply in_app_iff. left. apply in_flat_map. exists h. split; [|exact Ie].
    destruct H as [->|[->|(q & J & ->)]]; [left; reflexivity| |]; right; apply in_app_iff; [right; left; reflexivity|left].
    unfold A'. rewrite map_map. cbn [snd]. apply in_map_iff. exists q. auto. Qed.
  Lemma base_in_E' : forall a b, In (a,b) (base rs) -> In (a,b) E'.
  Proof. intros a b H. unfold E'. apply in_app_iff. right. rewrite s10_split, !in_app_iff. right. left. unfold base in *. rewrite fur. exact H. Qed.

  Lemma nmk_at : forall h n, phi h = nh n -> nmk (at_ h n) = n.
  Proof. intros h [hn d g] Q. unfold nmk, at_. cbn in *. rewrite Q. reflexivity. Qed.
  Lemma nmk_h : forall n m, nmk n = m -> phi (nh n) = nh m /\ n = at_ (nh n) m.
  Proof. intros [h d g] m <-. split; reflexivity. Qed.
  Lemma over_of : forall s a, dom s -> nmk s = a -> over (nh s) (nh a) /\ s = at_ (nh s) a.
  Proof. intros s a D Q. apply nmk_h in Q as [P Q]. split; [split; [exact D|exact P]|exact Q]. Qed.
  Lemma over_holder : forall h' h, over h' h -> unsplit h -> h' = h. Proof. intros. apply over_unsplit; assumption. Qed.

  (** structural edges lift from either end, and stay at the constituent they started at *)
  Lemma struct_lift : forall a b h', S_ a b -> over h' (nh a) ->
    exists h'', over h'' (nh b) /\ In (at_ h' a, at_ h'' b) E' /\ (h'' = h').
  Proof. intros a b h' [(h & Hh & Ie)|(U1 & U2 & Ie)] O.
    - destruct (@aux_at _ _ _ Ie) as (Pa & Pb & K). exists h'. rewrite Pb, <- Pa. split; [exact O|]. split; [|reflexivity].
      apply (@aux_in_E' h'); [apply O|apply K].
    - assert (P : h' = nh a) by (apply over_holder; assumption). subst h'.
      destruct (@base_home _ _ _ Ie) as (N & _).
      exists (nh a). rewrite <- N. split; [exact O|]. split; [|reflexivity].
      replace (at_ (nh a) a) with a by (destruct a; reflexivity). rewrite N. replace (at_ (nh b) b) with b by (destruct b; reflexivity).
      apply base_in_E', Ie. Qed.
  Lemma struct_nh : forall a b, S_ a b -> nh a = nh b.
  Proof. intros a b H. assert (O : exists h', over h' (nh a)).
    { apply hY_over. destruct H as [(h & Hh & Ie)|(U & _ & _)]; [destruct (@aux_at _ _ _ Ie) as (-> & _); exact Hh|unfold hY; destruct U; auto]. }
    destruct O as (h' & O). destruct (@struct_lift a b h' H O) as (h'' & O2 & _ & ->). destruct O as [_ P], O2 as [_ Q]. congruence. Qed.

  (** a structural path lifts from the start ... *)
  Lemma path_fwd : forall a b, clos_refl_trans node S_ a b -> nh a = nh b /\
    forall h', over h' (nh a) -> depends E' (at_ h' a) (at_ h' b).
  Proof. intros a b H. induction H as [a b H|a|a b c _ [N1 P1] _ [N2 P2]].
    - split; [exact (struct_nh H)|]. intros h' O. destruct (@struct_lift a b h' H O) as (h'' & _ & Ie & ->). apply rt_step. exact Ie.
    - split; [reflexivity|]. intros. apply rt_refl.
    - split; [congruence|]. intros h' O. eapply rt_trans; [exact (P1 h' O)|]. apply P2. rewrite <- N1. exact O. Qed.

  (* ---------- every edge of the routes of the generic signature is structural or a product edge ---------- *)
  Lemma G_SR : forall a b, In (a,b) G -> S_ a b \/ R_ a b.
  Proof. intros a b H. unfold G in H. rewrite s10_split, !in_app_iff in H.
    assert (HA : forall h, In h (HStat :: map snd A ++ [HRet]) -> hY h).
    { intros h [<-|Ie]; [left; reflexivity|]. apply in_app_iff in Ie as [Ie|[<-|[]]]; [|right; left; reflexivity].
      unfold A in Ie. rewrite map_map in Ie. apply in_map_iff in Ie as (p & <- & Ie). right; right. exists p. auto. }
    destruct H as [H|[H|[H|H]]].
    - apply in_flat_map in H as (h & Ie & H). left. left. exists h. auto.
    - apply in_flat_map in H as (p & Ie & H). left. left. exists (snd p). split; [|exact H]. apply HA. right. apply in_app_iff. left. apply in_map. exact Ie.
    - left. right. destruct (@base_home _ _ _ H) as (N & U). split; [exact U|]. split; [rewrite <- N; exact U|exact H].
    - unfold rts in H. apply in_flat_map in H as ([s t] & Irs & H). rewrite route_core in H.
      destruct (src_of A s) as [[h1 f]|] eqn:Es; [|destruct H]. destruct (tgt_of_ A t) as [[h2 k]|] eqn:Et; [|destruct H].
      assert (Y1 : hY h1).
      { destruct s as [p l|l|]; cbn [src_of] in Es; [|discriminate|injection Es as <- _; left; reflexivity].
        destruct (alook_ A p) as [h|] eqn:E; [|discriminate]. injection Es as <- _. apply look_in in E as [Ie ->]. right; right; eauto. }
      assert (Y2 : hY h2).
      { destruct t as [p l|l|]; cbn [tgt_of_] in Et.
        - destruct (alook_ A p) as [h|] eqn:E; [|discriminate]. injection Et as <- _. apply look_in in E as [Ie ->]. right; right; eauto.
        - injection Et as <- _. right; left; reflexivity.
        - injection Et as <- _. left; reflexivity. }
      destruct (hY_over Y1) as (o1 & O1). destruct (hY_over Y2) as (o2 & O2).
      destruct (@src_lift s h1 f o1 Es O1) as (Lf & _ & _).
      destruct (@cross_core f k h1 h2 Lf a b H) as [K|[K|(side & P & Q & K)]]; [left; left; eauto|left; left; eauto|].
      right. exists h1, h2, side. repeat split; try assumption. intros h1' h2' O1' O2'. apply K.
      destruct (@src_lift s h1 f h1' Es O1') as (_ & _ & s' & S1 & V1 & Q1).
      destruct (@tgt_lift t h2 k h2' Et O2') as (_ & t' & T1 & V2 & Q2).
      intros z Z. unfold E'. apply in_app_iff. right. rewrite s10_split, !in_app_iff. right. right. unfold rts. apply in_flat_map.
      exists (s',t'). split; [eapply prodr; eassumption|]. rewrite route_core, Q1, Q2. exact Z. Qed.

  (** a path of the generic routes that uses a product edge lifts to all constituents of its two ends *)
  Lemma lift_cross : forall a u v w, clos_refl_trans node S_ a u -> R_ u v -> depends G v w ->
    forall s t, dom s -> nmk s = a -> dom t -> nmk t = w -> depends E' s t.
  Proof. intros a u v w P (h1 & h2 & side & Y1 & Y2 & Nu & Nv & K) Q s t Ds Fs Dt Ft.
    destruct (over_of Ds Fs) as (Os & Es). destruct (path_fwd P) as (Na & Lp).
    (* from [s] to a preimage of [u], then across to any preimage of [v] *)
    assert (First : forall t0, dom t0 -> nmk t0 = v -> depends E' s t0).
    { intros t0 Dt0 Ft0. destruct (over_of Dt0 Ft0) as (Ot & Et). eapply rt_trans; [rewrite Es at 1; exact (Lp _ Os)|].
      rewrite Na in Os. rewrite Nu in Os. rewrite Nv in Ot. rewrite Et. destruct side; [exact (K _ _ Ot Os)|exact (K _ _ Os Ot)]. }
    clear P Lp Fs. revert t Dt Ft. apply clos_rt_rtn1 in Q. induction Q as [|b c Hbc Hvb IH]; intros t Dt Ft; [exact (First t Dt Ft)|].
    destruct (over_of Dt Ft) as (Ot & Et).
    destruct (@G_SR _ _ Hbc) as [Sbc|(k1 & k2 & sd & Z1 & Z2 & Nb & Nc & K2)].
    - pose proof (struct_nh Sbc) as N. rewrite <- N in Ot.
      destruct (@struct_lift b c (nh t) Sbc Ot) as (h'' & _ & Ie & ->).
      eapply rt_trans; [apply (IH (at_ (nh t) b)); [exact (proj1 Ot)|apply nmk_at; exact (proj2 Ot)]|]. rewrite Et at 2. apply rt_step. exact Ie.
    - assert (Ob : exists h', over h' (nh b)) by (apply hY_over; rewrite Nb; destruct sd; assumption). destruct Ob as (hb & Ob).
      eapply rt_trans; [apply (IH (at_ hb b)); [exact (proj1 Ob)|apply nmk_at; exact (proj2 Ob)]|].
      rewrite Et. rewrite Nb in Ob. rewrite Nc in Ot. destruct sd; [exact (K2 _ _ Ot Ob)|exact (K2 _ _ Ob Ot)]. Qed.

  Lemma split_path : forall a b, depends G a b -> clos_refl_trans node S_ a b \/ exists u v, clos_refl_trans node S_ a u /\ R_ u v /\ depends G v b.
  Proof. intros a b H. apply clos_rt_rt1n in H. induction H as [a|a c b Hac Hcb IH]; [left; apply rt_refl|].
    destruct (@G_SR _ _ Hac) as [Sac|Rac].
    - destruct IH as [IH|(u & v & P & Q & T)]; [left; eapply rt_trans; [apply rt_step; exact Sac|exact IH]|].
      right. exists u, v. split; [eapply rt_trans; [apply rt_step; exact Sac|exact P]|auto].
    - right. exists a, c. split; [apply rt_refl|]. split; [exact Rac|]. apply clos_rt1n_rt. exact Hcb. Qed.

  (* ---------- the body of the instance ---------- *)
  Variables (Ex Ey:list edge).
  Hypothesis Hdep : forall a b, depends (Ex ++ seen_edges A' HRet) a b -> depends (Ey ++ seen_edges A HRet) (nmk a) (nmk b).
  Hypothesis Htidy : Forall tidy Ex.
  Definition X : list edge := Ex ++ seen_edges A' HRet.
  Definition vis (h:hid) (n:node) : Prop := In n (seen_of h).
  Definition visX (n:node) : Prop := exists h, hX h /\ vis h n.
  Lemma vis_nh : forall h n, vis h n -> nh n = h.
  Proof. intros h n H. cbn in H. repeat (destruct H as [<-|H]; [reflexivity|]). destruct H. Qed.
  Lemma visible_iff : forall B R0 n, In n (s11_visible B R0) <-> exists h, In h (HStat :: map snd B ++ [R0]) /\ vis h n.
  Proof. intros. unfold s11_visible, vis. apply in_flat_map. Qed.
  Lemma holders_X : forall h, In h (HStat :: map snd A' ++ [HRet]) <-> hX h.
  Proof. intro h. unfold hX, A'. rewrite map_map. cbn [snd]. split.
    - intros [<-|Ie]; [left; reflexivity|]. apply in_app_iff in Ie as [Ie|[<-|[]]]; [|right; left; reflexivity].
      apply in_map_iff in Ie as (q & <- & Ie). right; right; eauto.
    - intros [->|[->|(q & Ie & ->)]]; [left; reflexivity|right; apply in_app_iff; right; left; reflexivity|right; apply in_app_iff; left; apply in_map; exact Ie]. Qed.
  Lemma visY : forall n, visX n -> In (nmk n) (s11_visible A HRet).
  Proof. intros n (h & H & V0). apply visible_iff. exists (phi h). split.
    - unfold A. rewrite map_map. cbn [snd]. destruct H as [->|[->|(q & Ie & ->)]]; [left; reflexivity|right; apply in_app_iff; right; left; reflexivity|].
      right. apply in_app_iff. left. cbn. apply in_map. apply kin, Ie.
    - rewrite <- (vis_nh V0) in *. unfold vis in *. cbn in V0 |- *. unfold nmk.
      repeat (destruct V0 as [<-|V0]; [cbn; auto 10|]). destruct V0. Qed.

  Hypothesis Pok : forall a b, In a (s11_visible A HRet) -> In b (s11_visible A HRet) -> depends (Ey ++ seen_edges A HRet) a b -> depends G a b.

  Lemma x_tidy : forall a b q, In q ps' -> In (a,b) X -> tidy1 (par q) (a,b).
  Proof. intros a b q Iq H. apply in_app_iff in H as [H|H].
    - rewrite Forall_forall in Htidy. exact (Htidy _ H q).
    - unfold seen_edges in H. apply in_flat_map in H as (h & _ & H). change (In (a,b) (aux_edges h)) in H.
      destruct (@aux_at _ _ _ H) as (Pa & Pb & K). unfold tidy1. split; [|split].
      + intros Q _. replace h with (par q) in H by congruence. exact H.
      + intros Q1 Q2. congruence.
      + intros Q1 Q2. congruence. Qed.

  Lemma hid_dec : forall a b:hid, {a = b} + {a <> b}.
  Proof. intros a b. destruct (hid_eqb a b) eqn:Q; [left; apply hid_eqb_spec; exact Q|right]. intro E0. apply hid_eqb_spec in E0. congruence. Qed.
  (** the first time a path from [par q] leaves it, and the last time a path to [par q] enters it *)
  Lemma first_exit : forall q s w, In q ps' -> depends X s w -> nh s = par q -> nh w <> par q ->
    exists s1 s2, depends E' s s1 /\ depends X s s1 /\ nh s1 = par q /\ In (s1,s2) X /\ nh s2 <> par q /\ depends X s2 w.
  Proof. intros q s w Iq H. apply clos_rt_rt1n in H. induction H as [s|s m w Hsm Hmw IH]; intros Ns Nw; [contradiction|].
    destruct (hid_dec (nh m) (par q)) as [Nm|Nm].
    - destruct (IH Nm Nw) as (s1 & s2 & P1 & P2 & Q1 & Q2 & Q3 & Q4). exists s1, s2.
      assert (Ie : In (s,m) E').
      { apply (@aux_in_E' (par q)); [right; right; eauto|]. exact (proj1 (@x_tidy _ _ _ Iq Hsm) Ns Nm). }
      repeat split; try assumption; (eapply rt_trans; [apply rt_step; exact Ie || exact Hsm|assumption]).
    - exists s, m. repeat split; try assumption; try apply rt_refl. apply clos_rt1n_rt. exact Hmw. Qed.
  Lemma last_entry : forall q s t, In q ps' -> depends X s t -> nh t = par q -> nh s <> par q ->
    exists u w, depends X s u /\ In (u,w) X /\ nh u <> par q /\ nh w = par q /\ depends E' w t /\ depends X w t.
  Proof. intros q s t Iq H. apply clos_rt_rtn1 in H. induction H as [|m t Hmt Hsm IH]; intros Nt Ns; [contradiction|].
    destruct (hid_dec (nh m) (par q)) as [Nm|Nm].
    - destruct (IH Nm Ns) as (u & w & P1 & P2 & Q1 & Q2 & Q3 & Q4). exists u, w.
      assert (Ie : In (m,t) E').
      { apply (@aux_in_E' (par q)); [right; right; eauto|]. exact (proj1 (@x_tidy _ _ _ Iq Hmt) Nm Nt). }
      repeat split; try assumption; (eapply rt_trans; [eassumption|apply rt_step; exact Ie || exact Hmt]).
    - exists m, t. repeat split; try assumption; try apply rt_refl. apply clos_rtn1_rt. exact Hsm. Qed.

  Lemma visX_dom : forall n, visX n -> dom n.
  Proof. intros n (h & H & V0). unfold dom. rewrite (vis_nh V0). exact H. Qed.
  (** no path without a product edge leads from a node of a parameter that is no [ins] node to an [ins] node *)
  Lemma no_ins : forall a b p, clos_refl_trans node S_ a b -> nh a = par p -> ng a <> TI -> ng b <> TI.
  Proof. intros a b p H. apply clos_rt_rt1n in H. induction H as [a|a c b Hac _ IH]; intros Na Ga; [exact Ga|].
    apply IH; [rewrite <- (struct_nh Hac); exact Na|].
    destruct Hac as [(h & _ & Ie)|(U & _ & _)]; [|rewrite Na in U; destruct U as [U|U]; discriminate U].
    unfold aux_edges, ins_edges, down_edges in Ie. cbn [isI ng tag_eqb V app] in Ie.
    repeat (destruct Ie as [Ie|Ie]; [injection Ie as <- <-; cbn in *; try discriminate; try (exfalso; apply Ga; reflexivity)|]). destruct Ie. Qed.

  (** the easy part: a path of the generic routes with a product edge, or between preimages that need none *)
  Lemma lift_from_nonins : forall s w p, visX s -> visX w -> depends X s w -> nh (nmk s) = par p -> ng s <> TI -> ng w = TI -> depends E' s w.
  Proof. intros s w p Vs Vw H Ns Gs Gw.
    pose proof (Pok (visY Vs) (visY Vw) (Hdep H)) as P. destruct (split_path P) as [S0|(u & v & P1 & P2 & P3)].
    - exfalso. exact (no_ins S0 Ns Gs Gw).
    - exact (lift_cross P1 P2 P3 (visX_dom Vs) eq_refl (visX_dom Vw) eq_refl). Qed.

  Theorem lifted : forall s t, visX s -> visX t -> depends X s t -> depends E' s t.
  Proof. intros s t Vs Vt H.
    pose proof (Pok (visY Vs) (visY Vt) (Hdep H)) as P. destruct (split_path P) as [S0|(u & v & P1 & P2 & P3)].
    2: exact (lift_cross P1 P2 P3 (visX_dom Vs) eq_refl (visX_dom Vt) eq_refl).
    destruct (path_fwd S0) as (N & L). cbn [nmk nh] in N, L.
    assert (Direct : nh s = nh t -> depends E' s t).
    { intro Q. pose proof (L (nh s) (conj (visX_dom Vs) eq_refl)) as K.
      replace (at_ (nh s) (nmk s)) with s in K by (destruct s; reflexivity).
      replace (at_ (nh s) (nmk t)) with t in K by (rewrite Q; destruct t; reflexivity). exact K. }
    destruct (hid_dec (nh s) (nh t)) as [Q|Q]; [exact (Direct Q)|].
    (* two different constituents of one parameter *)
    assert (PP : exists i j, In i ps' /\ In j ps' /\ nh s = par i /\ nh t = par j).
    { destruct Vs as (hs & Hs & Vs'), Vt as (ht & Ht & Vt'). rewrite (vis_nh Vs'), (vis_nh Vt') in *.
      destruct Hs as [->|[->|(i & Ii & ->)]], Ht as [->|[->|(j & Ij & ->)]]; cbn in N; try discriminate N; try (exfalso; apply Q; reflexivity).
      exists i, j. auto. }
    destruct PP as (i & j & Ii & Ij & Ns & Nt).
    assert (Ne : nh s <> par j) by (rewrite <- Nt; exact Q).
    destruct (last_entry Ij H Nt Ne) as (u & w & P1 & P2 & Q1 & Q2 & Q3 & _).
    destruct (proj1 (proj2 (@x_tidy _ _ _ Ij P2)) Q2 Q1) as [W|W].
    all: assert (Gw : ng w = TI) by (rewrite W; reflexivity).
    all: assert (Vw : visX w) by (exists (par j); split; [right; right; eauto|unfold vis; rewrite W; cbn; auto 10]).
    all: assert (Psw : depends X s w) by (eapply rt_trans; [exact P1|apply rt_step; exact P2]).
    all: assert (Ws : depends E' s w);
      [|eapply rt_trans; [exact Ws|exact Q3]].
    all: assert (NY : nh (nmk s) = par (kap i)) by (unfold nmk; cbn [nh]; rewrite Ns; reflexivity).
    all: destruct (ng s) eqn:Gs;
      try (refine (@lift_from_nonins s w (kap i) Vs Vw Psw NY _ Gw); rewrite Gs; discriminate).
    all: assert (Nw : nh w <> par i) by (rewrite Q2, <- Ns, <- Nt; intro Z; apply Q; symmetry; exact Z).
    all: destruct (first_exit Ii Psw Ns Nw) as (s1 & s2 & F1 & _ & F3 & F4 & F5 & F6).
    all: pose proof (proj2 (proj2 (@x_tidy _ _ _ Ii F4)) F3 F5) as In1.
    all: assert (G1 : ng s1 <> TI) by (cbn [In] in In1; repeat (destruct In1 as [<-|In1]; [discriminate|]); destruct In1).
    all: assert (V1 : visX s1) by (exists (par i); split; [right; right; eauto|unfold vis; cbn in In1 |- *;
           repeat (destruct In1 as [<-|In1]; [auto 10|]); destruct In1]).
    all: assert (N1 : nh (nmk s1) = par (kap i)) by (unfold nmk; cbn [nh]; rewrite F3; reflexivity).
    all: assert (P1w : depends X s1 w) by (eapply rt_trans; [apply rt_step; exact F4|exact F6]).
    all: eapply rt_trans; [exact F1|exact (@lift_from_nonins s1 w (kap i) V1 Vw P1w N1 G1 Gw)]. Qed.
End Lift.

(* ====================== the theorem ====================== *)
Theorem instance_routes : forall (kap:nat->nat) (sig:hid->hid) (ps ps':list nat) (g g':fn) (x y:facts),
  (forall q, In q ps' -> In (kap q) ps) -> (forall p, In p ps -> exists q, In q ps' /\ kap q = p) ->
  (forall a b a' b', In (a,b) (s12_routes g) -> ksl kap a' = a -> ksl kap b' = b -> valid ps' a' -> valid ps' b' -> In (a',b') (s12_routes g')) ->
  further_ret (s12_routes g') = further_ret (s12_routes g) ->
  (forall a b, depends (fE_ x ++ seen_edges (A' ps') HRet) a b -> depends (fE_ y ++ seen_edges (A ps) HRet) (nmk kap sig a) (nmk kap sig b)) ->
  Forall tidy (fE_ x) ->
  s11_routes_ok g y (A ps) HRet -> s11_routes_ok g' x (A' ps') HRet.
Proof. intros kap sig ps ps' g g' x y K1 K2 K3 K4 D T P s t Is It H. unfold s11_routes_ok in P.
  apply (@lifted kap sig ps ps' (s12_routes g) (s12_routes g') K1 K2 K3 K4 (fE_ x) (fE_ y) D T P); [| |exact H].
  - apply visible_iff in Is as (h & Ih & V0). exists h. split; [apply holders_X; exact Ih|exact V0].
  - apply visible_iff in It as (h & Ih & V0). exists h. split; [apply holders_X; exact Ih|exact V0]. Qed.
End WithTable.

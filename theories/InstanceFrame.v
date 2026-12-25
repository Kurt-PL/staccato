(** InstanceFrame.v -- an instance's frame is accepted, given the map of facts ([instance_frame]); the product routes. *)

From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule FactMaps CrossEdges CrossRoutes.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the product of routes over the leaves: [lf p] = the constituent parameters of the generic parameter [p] *)
Definition lifts (lf:nat -> list nat) (s:slot) : list slot := match s with SlP p l => map (fun q => SlP q l) (lf p) | _ => [s] end.
Definition prod_routes (lf:nat -> list nat) (rs:list (slot*slot)) : list (slot*slot) :=
  flat_map (fun ab => list_prod (lifts lf (fst ab)) (lifts lf (snd ab))) rs.
Lemma prod_routes_prod : forall kap lf ps' rs, (forall q, In q ps' -> In q (lf (kap q))) ->
  forall a b a' b', In (a,b) rs -> ksl kap a' = a -> ksl kap b' = b -> valid ps' a' -> valid ps' b' -> In (a',b') (prod_routes lf rs).
Proof. intros kap lf ps' rs H a b a' b' I Ea Eb Va Vb. unfold prod_routes. apply in_flat_map. exists (a,b). split; [exact I|]. cbn [fst snd].
  assert (L : forall c c', ksl kap c' = c -> valid ps' c' -> In c' (lifts lf c)).
  { intros c c' <- V0. destruct c' as [q l|l|]; cbn [ksl lifts]; try (left; reflexivity). apply in_map_iff. exists q. split; [reflexivity|]. apply H, V0. }
  apply in_prod; apply L; assumption. Qed.

Lemma filter_all : forall (l:list (nat*ty)), filter (fun p => holder_ (snd p)) l = l.
Proof. induction l as [|p r IH]; [reflexivity|]. cbn [filter]. unfold holder_ at 1. rewrite IH. reflexivity. Qed.
Lemma facts_args : forall P dt i g, let '(_,B,R0) := facts_of P dt i g in B = A (map fst (params g)) /\ R0 = HRet.
Proof. intros. unfold facts_of. cbv zeta.
  destruct (declare_params P g 0 _ _) as [G w1]. destruct (walk_body _ _ _ _ _ _ _ _) as [G2 w2].
  split; [|reflexivity]. rewrite filter_all. unfold A. rewrite map_map. reflexivity. Qed.

(** the dependences of the map of facts carry the edges that the invoker adds *)
Lemma seen_dep : forall kap sig ps ps' Ex Ey, (forall q, In q ps' -> In (kap q) ps) ->
  (forall a b, In (a,b) Ex -> depends Ey (nmk kap sig a) (nmk kap sig b)) ->
  forall a b, depends (Ex ++ seen_edges (A ps') HRet) a b -> depends (Ey ++ seen_edges (A ps) HRet) (nmk kap sig a) (nmk kap sig b).
Proof. intros kap sig ps ps' Ex Ey K H a b D. induction D as [a b I|a|a b c _ IH1 _ IH2]; [|apply rt_refl|eapply rt_trans; eassumption].
  unfold edge_rel in I. apply in_app_iff in I as [I|I].
  - assert (M : forall E F, incl E F -> forall u v, depends E u v -> depends F u v).
    { intros E F Q u v Z. induction Z as [? ? Z|?|? ? ? _ Z1 _ Z2]; [apply rt_step, Q, Z|apply rt_refl|eapply rt_trans; eassumption]. }
    apply (M Ey); [apply incl_appl, incl_refl|exact (H _ _ I)].
  - apply rt_step. unfold edge_rel. apply in_app_iff. right. unfold seen_edges in *. apply in_flat_map in I as (h & Hh & I).
    change (In (a,b) (aux_edges h)) in I. destruct (@aux_at _ _ _ I) as (Pa & Pb & Kh).
    apply in_flat_map. exists (phi kap sig h). split.
    + unfold A in *. rewrite map_map in *. cbn [snd] in *. destruct Hh as [<-|Hh]; [left; reflexivity|].
      apply in_app_iff in Hh as [Hh|[<-|[]]]; [|right; apply in_app_iff; right; left; reflexivity].
      apply in_map_iff in Hh as (q & <- & Iq). right. apply in_app_iff. left. cbn. apply in_map, K, Iq.
    + change (In (nmk kap sig a, nmk kap sig b) (aux_edges (phi kap sig h))). replace (nmk kap sig a) with (at_ (phi kap sig h) a) by (unfold nmk, at_; rewrite Pa; reflexivity).
      replace (nmk kap sig b) with (at_ (phi kap sig h) b) by (unfold nmk, at_; rewrite Pb; reflexivity). apply Kh. Qed.

(** for a body and its instance: given the map of their facts [fhom] and the product routes, the instance's frame is accepted *)
Theorem instance_frame : forall P P' dt g g' kap sig cv img pos,
  let x := fst (fst (facts_of P' dt false g')) in let y := fst (fst (facts_of P dt false g)) in
  let ps := map fst (params g) in let ps' := map fst (params g') in
  (forall q, In q ps' -> In (kap q) ps) -> (forall p, In p ps -> exists q, In q ps' /\ kap q = p) ->
  (forall a b a' b', In (a,b) (s12_routes g) -> ksl kap a' = a -> ksl kap b' = b -> valid ps' a' -> valid ps' b' -> In (a',b') (s12_routes g')) ->
  further_ret (s12_routes g') = further_ret (s12_routes g) ->
  fhom x y (phi kap sig) cv img pos ->
  frame_ok P dt false false g -> frame_ok P' dt false false g'.
Proof. intros P P' dt g g' kap sig cv img pos x y ps ps' K1 K2 K3 K4 M F. unfold frame_ok in *.
  pose proof (@facts_args P dt false g) as Ay. pose proof (@facts_args P' dt false g') as Ax. pose proof (@facts_tidy _ P' dt g') as T.
  subst x y. destruct (facts_of P dt false g) as [[y By] Ry]. destruct (facts_of P' dt false g') as [[x Bx] Rx]. cbn [fst] in M.
  destruct Ay as [-> ->], Ax as [-> ->]. destruct F as [F7 F11]. split; [exact (hom_accept M F7)|].
  intros _. apply (@instance_routes _ kap sig ps ps' g g' x y K1 K2 K3 K4); [|exact T|exact (F11 eq_refl)].
  apply seen_dep; [exact K1|]. intros a b I. exact (m_E M _ _ I). Qed.

End WithTable.

(** InstanceAnyKind.v -- type arguments with constituents of every kind: first the split into [$] constituents ([InstanceAccept.instance_frame_ok]),
    then the weakening of the written types ([TypeParamWeakening.instance_mono]) on the split body, the signatures that it invokes weakened too. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Check ModuleInline Monotonicity TypeParamWeakening InstanceAccept.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [g2] of [P2] is [g1] of [P1] under weaker written types: what [TypeParamWeakening.instance_mono] asks.  [Cov]: every transfer of [g1] is followed, in its
    block, by [SKill] of its source (of a returned variable too).  [Dec]: no statement has a decay in one and none in the other; the value of a
    type parameter is opaque, so the two sides of a move of it are weakened together *)
Record weakening (P1:prog) (g1:fn) (P2:prog) (g2:fn) : Prop := {
  w_vars : forall v, weak (tlookup (vars (infer P2 g2)) v) (tlookup (vars (infer P1 g1)) v);
  w_places : forall pl, excl_ty (place_ty (infer P2 g2) pl) = true -> excl_ty (place_ty (infer P1 g1) pl) = true;
  w_ret : weak (option_map res_ty (ret g2)) (option_map res_ty (ret g1));
  w_leaves : forall i, weak (ret_ty (ret g2) i) (ret_ty (ret g1) i);
  w_sigs : sig_le P1 P2;
  w_name : fname g2 = fname g1;
  w_body : map er (body g2) = map er (body g1);
  w_params : map fst (params g2) = map fst (params g1);
  w_routes : s12_routes g2 = s12_routes g1;
  w_len : length P2 = length P1;
  w_covered : forall F, typed (infer P1 g1) (ret g1) F -> covered P1 F (body g1);
  w_decays : Forall (decays_ok P1 P2 (infer P1 g1) (infer P2 g2) (ret g1) (ret g2)) (body g1) }.

Lemma weakening_ok : forall P1 P2 dt g1 g2 root, weakening P1 g1 P2 g2 -> frame_ok P1 dt false root g1 -> frame_ok P2 dt false root g2.
Proof. intros P1 P2 dt g1 g2 root [A B C D E F G H I J K L]. eapply instance_mono; eassumption. Qed.

(** an instance with constituents of any kind of an accepted generic body is accepted *)
Theorem instance_any_ok : forall (vs:nat -> list nat) (mv:nat -> nat), (forall v x, In x (vs v) -> mv x = v) -> (forall v, NoDup (vs v)) ->
  (forall v, vs v <> []) -> forall P P1 P2 dt g g1 g2,
  instance_of vs mv P P1 g g1 -> weakening P1 g1 P2 g2 -> frame_ok P dt false false g -> frame_ok P2 dt false false g2.
Proof. intros vs mv A B C P P1 P2 dt g g1 g2 IO W F. eapply weakening_ok; [exact W|]. exact (instance_frame_ok A B C dt IO F). Qed.

(* ---------- the places of the weakened body: a simulation of structs ---------- *)
Section Sim.
  Variable Rs : nat -> nat -> Prop.
  Definition tsim (a b:ty) : Prop := (excl_ty (Some a) = true -> excl_ty (Some b) = true) /\
    match a with TSt s => exists s', b = TSt s' /\ Rs s s' | TRef _ s => exists k s', b = TRef k s' /\ Rs s s' | TInt => True end.
  Hypothesis Rrefl : forall s, Rs s s.
  Hypothesis Rint : forall s, Rs s sInt -> s = sInt.
  Hypothesis Rclosed : forall s s' f t, Rs s s' -> tfield s f = Some t -> exists t', tfield s' f = Some t' /\ tsim t t'.
  Lemma tsim_refl : forall a, tsim a a.
  Proof. intros a. split; [auto|]. destruct a as [|s|k s]; [exact Logic.I|exists s; auto|exists k, s; auto]. Qed.
  Lemma walk_sim_ty : forall p a b t, tsim a b -> walk_path a p = Some t -> exists t', walk_path b p = Some t' /\ tsim t t'.
  Proof. induction p as [|f p IH]; intros a b t H W; cbn [walk_path] in *; [injection W as <-; exists b; auto|].
    destruct a as [|s|k s]; try discriminate W. destruct H as [_ (s' & -> & R)]. unfold field_ty in *.
    destruct (tfield s f) as [u|] eqn:E; [|discriminate W]. assert (Z : exists u', tfield s' f = Some u' /\ tsim u u') by (eapply Rclosed; eassumption). destruct Z as (u' & E' & H'). rewrite E'. exact (IH _ _ _ H' W). Qed.
  Definition env_sim (e2 e1:tenv) : Prop := forall v t, tlookup e2 v = Some t -> exists t', tlookup e1 v = Some t' /\ tsim t t'.
  Lemma place_sim : forall ti2 ti1, env_sim (vars ti2) (vars ti1) -> env_sim (objs ti2) (objs ti1) ->
    forall pl t, place_ty ti2 pl = Some t -> exists t', place_ty ti1 pl = Some t' /\ tsim t t'.
  Proof. intros ti2 ti1 V O.
    assert (Through : forall s s' p t, Rs s s' ->
              (if Nat.eqb s sInt then match p with [] => Some TInt | _ => None end else walk_path (TSt s) p) = Some t ->
              exists t', (if Nat.eqb s' sInt then match p with [] => Some TInt | _ => None end else walk_path (TSt s') p) = Some t' /\ tsim t t').
    { intros s s' p t R W. assert (S0 : tsim (TSt s) (TSt s')) by (split; [auto|exists s'; auto]).
      destruct (Nat.eqb_spec s sInt) as [->|Ns].
      - destruct p; [|discriminate W]. injection W as <-. destruct (Nat.eqb s' sInt).
        + exists TInt. split; [reflexivity|apply tsim_refl].
        + exists (TSt s'). split; [reflexivity|]. split; [intro Z; discriminate Z|exact Logic.I].
      - destruct (Nat.eqb_spec s' sInt) as [->|Ns'].
        + exfalso. exact (Ns (Rint R)).
        + exact (walk_sim_ty p S0 W). }
    induction pl as [o p|v p|c IH p]; intros t W; cbn [place_ty] in *.
    - destruct (isstatn o); [exists t; split; [exact W|apply tsim_refl]|].
      destruct (tlookup (objs ti2) o) as [a|] eqn:E; [|discriminate W]. destruct (O _ _ E) as (b & E' & H). rewrite E'. exact (walk_sim_ty p H W).
    - destruct (tlookup (vars ti2) v) as [a|] eqn:E; [|discriminate W]. destruct a as [|s|k s]; try discriminate W.
      destruct (V _ _ E) as (b & E' & [_ (k' & s' & -> & R)]). rewrite E'. exact (Through s s' p t R W).
    - destruct (place_ty ti2 c) as [a|] eqn:E; [|discriminate W]. destruct a as [|s|k s]; try discriminate W.
      destruct (IH _ eq_refl) as (b & E' & [_ (k' & s' & -> & R)]). rewrite E'. exact (Through s s' p t R W). Qed.
  Lemma places_weak : forall ti2 ti1, env_sim (vars ti2) (vars ti1) -> env_sim (objs ti2) (objs ti1) ->
    forall pl, excl_ty (place_ty ti2 pl) = true -> excl_ty (place_ty ti1 pl) = true.
  Proof. intros ti2 ti1 V O pl E. destruct (place_ty ti2 pl) as [t|] eqn:Q; [|discriminate E].
    assert (Z : exists t', place_ty ti1 pl = Some t' /\ tsim t t') by (eapply place_sim; eassumption). destruct Z as (t' & Q' & [H _]). rewrite Q'. exact (H E). Qed.
End Sim.
End WithTable.

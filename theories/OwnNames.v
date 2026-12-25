(** OwnNames.v -- a subroutine whose declarations have each a name of their own, none a static one, is its own resolved form ([own_resolved]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Wf Resolve.
From Staccato Require ModuleInline.
Import ListNotations.
(* ====================== names ====================== *)
Definition IdV (vis:amap) : Prop := forall v b, aget vis v = Some b -> b = v.
Definition Free (cnt:amap) (l:list nat) : Prop := forall v, In v l -> aget cnt v = None /\ isstatn v = false.
Lemma buse_id : forall vis v, IdV vis -> buse vis v = v.
Proof. intros vis v H. unfold buse. destruct (aget vis v) eqn:E; [exact (H _ _ E)|reflexivity]. Qed.
Lemma busep_id : forall vis pl, IdV vis -> busep vis pl = pl.
Proof. intros vis pl H. induction pl as [o p|v p|c IH p]; cbn; rewrite ?buse_id by exact H; congruence. Qed.
Lemma map_buse : forall vis l, IdV vis -> map (buse vis) l = l.
Proof. intros vis l H. rewrite <- (map_id l) at 2. apply map_ext. intro v. apply buse_id, H. Qed.
Lemma bobj_id : forall m vis cnt v, IdV vis -> aget cnt v = None -> isstatn v = false ->
  exists vis1 cnt1, bobj m vis cnt v = (v, vis1, cnt1) /\ IdV vis1 /\ (forall u, u <> v -> aget cnt1 u = aget cnt u).
Proof. intros m vis cnt v H N S. unfold bobj, cnt_of, bslot. rewrite N, S. rewrite Nat.mul_0_r, Nat.add_0_r. do 2 eexists. split; [reflexivity|]. split.
  - intros u b. rewrite aget_aput. destruct (Nat.eqb_spec v u) as [<-|]; [intro Q; injection Q; auto|apply H].
  - intros u Nu. rewrite aget_aput. destruct (Nat.eqb_spec v u); [congruence|reflexivity]. Qed.
Definition Rid (s:stmt) : Prop := forall m vis cnt, IdV vis -> Free cnt (dnums s) -> NoDup (dnums s) ->
  exists vis1 cnt1, b_stmt m s vis cnt = ([s], vis1, cnt1) /\ IdV vis1 /\ (forall u, ~ In u (dnums s) -> aget cnt1 u = aget cnt u).
Lemma rid_list : forall l, Forall Rid l -> forall m vis cnt, IdV vis -> Free cnt (flat_map dnums l) -> NoDup (flat_map dnums l) ->
  exists cnt1, b_list (b_stmt m) l vis cnt = (l, cnt1) /\ (forall u, ~ In u (flat_map dnums l) -> aget cnt1 u = aget cnt u).
Proof. intros l H. induction H as [|s l Hs _ IH]; intros m vis cnt V F N; [exists cnt; auto|]. cbn [flat_map] in F, N |- *.
  destruct (Hs m vis cnt V (fun v I => F v (in_or_app _ _ _ (or_introl I))) (NoDup_app_remove_r _ _ N)) as (vis1 & cnt1 & E1 & V1 & C1).
  destruct (IH m vis1 cnt1 V1) as (cnt2 & E2 & C2).
  - intros v I. assert (Nv : ~ In v (dnums s)). { intro J. clear -N I J. induction (dnums s) as [|a k IH]; [destruct J|]. cbn [app] in N. inversion N; subst. destruct J as [->|J]; [apply H1, in_or_app; right; exact I|exact (IH H2 J)]. }
    rewrite C1 by exact Nv. exact (F v (in_or_app _ _ _ (or_intror I))).
  - exact (NoDup_app_remove_l _ _ N).
  - exists cnt2. split; [cbn [b_list]; rewrite E1, E2; reflexivity|]. intros u Nu. rewrite C2, C1; [reflexivity| |]; intro I; apply Nu, in_or_app; auto. Qed.
Lemma nd_disj : forall (a b:list nat) v, NoDup (a ++ b) -> In v b -> ~ In v a.
Proof. induction a as [|x k IH]; intros b v N I J; [destruct J|]. cbn [app] in N. inversion N; subst. destruct J as [->|J]; [apply H1, in_or_app; right; exact I|exact (IH b v H2 I J)]. Qed.
Theorem rid : forall s, Rid s.
Proof.
  apply (ModuleInline.stmt_ind_l Rid). intro s. destruct s; try (intros m0 vis cnt V F N; cbn [b_stmt]; rewrite ?busep_id, ?buse_id, ?map_buse by exact V; exists vis, cnt; auto; fail).
  - intros m vis cnt V F N. destruct (F v (or_introl eq_refl)) as [A S]. destruct (bobj_id m vis cnt v V A S) as (vis1 & cnt1 & E & V1 & C1). exists vis1, cnt1. cbn [b_stmt]. rewrite E.
    split; [reflexivity|]. split; [exact V1|]. intros u Nu. apply C1. intros ->. apply Nu. left. reflexivity.
  - intros Ha Hb m vis cnt V F N. change (dnums (SIf a b)) with (flat_map dnums a ++ flat_map dnums b) in *.
    destruct (rid_list a Ha m vis cnt V (fun v I => F v (in_or_app _ _ _ (or_introl I))) (NoDup_app_remove_r _ _ N)) as (c1 & E1 & C1).
    destruct (rid_list b Hb m vis c1 V) as (c2 & E2 & C2).
    + intros v I. rewrite C1 by exact (nd_disj _ _ _ N I). exact (F v (in_or_app _ _ _ (or_intror I))).
    + exact (NoDup_app_remove_l _ _ N).
    + exists vis, c2. split; [cbn [b_stmt]; rewrite E1, E2; reflexivity|]. split; [exact V|]. intros u Nu. rewrite C2, C1; [reflexivity| |]; intro I; apply Nu, in_or_app; auto.
  - intros Hb m vis cnt V F N. destruct (rid_list b Hb m vis cnt V F N) as (c1 & E1 & C1). exists vis, c1. split; [cbn [b_stmt]; rewrite E1; reflexivity|split; [exact V|exact C1]].
  - intros Hb m vis cnt V F N. destruct (rid_list b Hb m vis cnt V F N) as (c1 & E1 & C1). exists vis, c1. split; [cbn [b_stmt]; rewrite E1; reflexivity|split; [exact V|exact C1]].
  - intros m vis cnt V F N. destruct (F v (or_introl eq_refl)) as [A S]. destruct (bobj_id m vis cnt v V A S) as (vis1 & cnt1 & E & V1 & C1). exists vis1, cnt1. cbn [b_stmt]. rewrite E.
    split; [reflexivity|]. split; [exact V1|]. intros u Nu. apply C1. intros ->. apply Nu. left. reflexivity.
  - intros Hb m vis cnt V F N. destruct (rid_list b Hb m vis cnt V F N) as (c1 & E1 & C1). exists vis, c1. split; [cbn [b_stmt]; rewrite E1; reflexivity|split; [exact V|exact C1]]. Qed.
Lemma params_id : forall m ps vis cnt, IdV vis -> Free cnt (map fst ps) -> NoDup (map fst ps) ->
  exists vis1 cnt1, b_params m ps vis cnt = (ps, vis1, cnt1) /\ IdV vis1 /\ (forall u, ~ In u (map fst ps) -> aget cnt1 u = aget cnt u).
Proof. intros m ps. induction ps as [|[v t] ps IH]; intros vis cnt V F N; [exists vis, cnt; auto|]. cbn [map fst] in F, N |- *. inversion N as [|? ? N1 N2]; subst.
  destruct (F v (or_introl eq_refl)) as [A S]. destruct (bobj_id m vis cnt v V A S) as (vis1 & cnt1 & E & V1 & C1). destruct (IH vis1 cnt1 V1) as (vis2 & cnt2 & E2 & V2 & C2); [|exact N2|].
  - intros u I. rewrite C1 by (intros ->; exact (N1 I)). exact (F u (or_intror I)).
  - exists vis2, cnt2. split; [cbn [b_params fst snd]; rewrite E, E2; reflexivity|]. split; [exact V2|]. intros u Nu. rewrite C2, C1; [reflexivity|intros ->; apply Nu; left; reflexivity|intro I; apply Nu; right; exact I]. Qed.
(** a subroutine whose declarations have their own names is its own resolved form *)
Theorem own_resolved : forall g:fn, NoDup (map fst (params g) ++ flat_map dnums (body g)) -> (forall v, In v (map fst (params g) ++ flat_map dnums (body g)) -> isstatn v = false) ->
  resolve_fn g = g /\ resolve_body g = body g.
Proof.
  intros g N S. destruct (params_id (bstride g) (params g) [] []) as (vis1 & cnt1 & E1 & V1 & C1).
  - intros v b H. discriminate H.
  - intros v I. split; [reflexivity|]. apply S, in_or_app. left. exact I.
  - exact (NoDup_app_remove_r _ _ N).
  - assert (Rb : resolve_body g = body g).
    { unfold resolve_body, b_block, pvis, pcnt. rewrite E1. cbn [fst snd]. destruct (rid_list (body g) (proj2 (Forall_forall _ _) (fun s _ => rid s)) (bstride g) vis1 cnt1 V1) as (cnt2 & E2 & _).
      - intros v I. rewrite C1 by exact (nd_disj _ _ _ N I). split; [reflexivity|]. apply S, in_or_app. right. exact I.
      - exact (NoDup_app_remove_l _ _ N).
      - rewrite E2. reflexivity. }
    split; [|exact Rb]. unfold resolve_fn. rewrite Rb. unfold rparams, rroutes, pvis. rewrite E1. cbn [fst snd].
    assert (Rt : option_map (map (fun ab => (r_slot vis1 (fst ab), r_slot vis1 (snd ab)))) (routes g) = routes g).
    { destruct (routes g) as [l|]; [|reflexivity]. cbn. f_equal. rewrite <- (map_id l) at 2. apply map_ext. intros [a b]. unfold r_slot. cbn [fst snd]. destruct a, b; rewrite ?buse_id by exact V1; reflexivity. }
    rewrite Rt. destruct g; reflexivity. Qed.

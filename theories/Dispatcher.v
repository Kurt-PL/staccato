(** Dispatcher.v -- the dispatcher of a pointer type is accepted, whatever the signature and whatever the candidates that have it with no more routes
    ([dispatcher_ok]); so [indirect_soundness_own] asks acceptance of the programme's own bodies only.  A dispatcher has no reference expression,
    and every edge of its body folds onto an edge of the route graph of its own signature, under the map of holders [sg]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace Honest Statements FactMaps CrossEdges CrossRoutes InstanceFrame Images Indirect.
From Staccato Require WalkCounters.
Import ListNotations.
Set Implicit Arguments.

(** the holders are mapped by [s0], [static] stays *)
Definition sg (s0:hid -> hid) (h:hid) : hid := match h with HStat => HStat | _ => s0 h end.

(* ====================== 1. the dispatcher ====================== *)
Section Disp.
Context {TB:Table}.

(* ---------- numbers ---------- *)
Lemma aget_aput : forall l k x j, aget (aput l k x) j = if Nat.eqb k j then Some x else aget l j.
Proof. induction l as [|[a y] r IH]; intros k x j; cbn [aput aget]; [reflexivity|]. destruct (Nat.eqb_spec a k) as [->|N]; cbn [aget].
  - destruct (Nat.eqb k j); reflexivity.
  - rewrite IH. destruct (Nat.eqb_spec a j) as [->|M]; [|reflexivity]. destruct (Nat.eqb_spec k j); [congruence|reflexivity]. Qed.
Definition idv (vis:amap) : Prop := forall k b, aget vis k = Some b -> b = k.
Definition above (N:nat) (cnt:amap) : Prop := forall v, N <= v -> aget cnt v = None.
Lemma buse_id : forall vis v, idv vis -> buse vis v = v.
Proof. intros vis v H. unfold buse. destruct (aget vis v) eqn:E; [exact (H _ _ E)|reflexivity]. Qed.
Lemma map_buse : forall vis l, idv vis -> map (buse vis) l = l.
Proof. intros vis l H. rewrite <- (map_id l) at 2. apply map_ext. intro. apply buse_id, H. Qed.
Lemma idv_put : forall vis v, idv vis -> idv (aput vis v v).
Proof. intros vis v H k b E. rewrite aget_aput in E. destruct (Nat.eqb_spec v k) as [->|]; [injection E as <-; reflexivity|exact (H _ _ E)]. Qed.
Lemma pnum_static : forall i, isstatn (pnum i) = false.
Proof. intro i. unfold isstatn, pnum. apply Nat.eqb_neq. pose proof (Nat.div_mod i 999 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound i 999 ltac:(lia)) as U.
  set (q := i / 999) in *. set (r := i mod 999) in *. replace (i + q) with (r + q * 1000) by lia. rewrite Nat.Div0.mod_add, Nat.mod_small by lia. lia. Qed.
Lemma pnum_lt : forall i j, i < j -> pnum i < pnum j.
Proof. intros i j L. unfold pnum. pose proof (Nat.Div0.div_le_mono i j 999). lia. Qed.
Lemma pnum_le : forall i j, i <= j -> pnum i <= pnum j.
Proof. intros i j L. unfold pnum. pose proof (Nat.Div0.div_le_mono i j 999). lia. Qed.
Lemma pnum_inj : forall i j, pnum i = pnum j -> i = j.
Proof. intros i j E. destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [|exact L|]; apply pnum_lt in L; lia. Qed.
Lemma pnum_nodup : forall len s, NoDup (map pnum (seq s len)).
Proof. induction len as [|len IH]; intro s; cbn [seq map]; constructor; [|apply IH]. intro I. apply in_map_iff in I as (x & E & I). apply pnum_inj in E.
  apply in_seq in I. lia. Qed.
Lemma combine_fst : forall (A0 B0:Type) (l:list A0) (r:list B0), length l = length r -> map fst (combine l r) = l.
Proof. induction l as [|x l IH]; intros [|y r] E; try discriminate E; [reflexivity|]. cbn [combine map fst]. rewrite IH by (injection E; auto). reflexivity. Qed.
Lemma combine_snd : forall (A0 B0:Type) (l:list A0) (r:list B0), length l = length r -> map snd (combine l r) = r.
Proof. induction l as [|x l IH]; intros [|y r] E; try discriminate E; [reflexivity|]. cbn [combine map snd]. rewrite IH by (injection E; auto). reflexivity. Qed.
Lemma bobj_fresh : forall M vis cnt v, isstatn v = false -> aget cnt v = None -> bobj M vis cnt v = (v, aput vis v v, aput cnt v 1).
Proof. intros M vis cnt v S0 F. unfold bobj, cnt_of, bslot. rewrite F, S0, Nat.mul_0_r, Nat.add_0_r. reflexivity. Qed.

Variable t : ptype.
Abbreviation n := (length (pargs t)).
Abbreviation tys := (ret_tys (pret t)).
Abbreviation m := (length (ret_tys (pret t))).
Definition base (k:nat) : nat := S n + k * m.
Definition rs (k:nat) : list nat := map pnum (seq (base k) m).
Definition args : list nat := map pnum (seq 1 n).
Lemma args_eq : map fst (pparams t) = args.
Proof. unfold pparams, args. apply combine_fst. rewrite length_map, length_seq. reflexivity. Qed.
Lemma in_args : forall v, In v args <-> exists j, 1 <= j <= n /\ v = pnum j.
Proof. intro v. unfold args. rewrite in_map_iff. split.
  - intros (j & E & I). apply in_seq in I. exists j. split; [lia|auto].
  - intros (j & L & ->). exists j. split; [reflexivity|]. apply in_seq. lia. Qed.
Definition arm (k h:nat) : list stmt :=
  map (fun p => SDecl (fst p) (snd p)) (combine (rs k) tys) ++ [SCall (rs k) h args] ++ match tys with [] => [] | _ => [SRet (rs k)] end.
Lemma parm_arm : forall k h, parm t k h = arm k h.
Proof. intros. unfold parm, arm, rs. rewrite args_eq. reflexivity. Qed.

(* ---------- resolution changes nothing ---------- *)
Lemma res_decls : forall M ds vis cnt, idv vis -> NoDup (map fst ds) -> (forall p, In p ds -> isstatn (fst p) = false /\ aget cnt (fst p) = None) ->
  forall tail, exists vis' cnt', idv vis' /\ (forall v, ~ In v (map fst ds) -> aget cnt' v = aget cnt v) /\
    b_list (b_stmt M) (map (fun p => SDecl (fst p) (snd p)) ds ++ tail) vis cnt =
    (let '(r, c) := b_list (b_stmt M) tail vis' cnt' in (map (fun p => SDecl (fst p) (snd p)) ds ++ r, c)).
Proof. intros M ds. induction ds as [|[v ty0] ds IH]; intros vis cnt I N F tail.
  - exists vis, cnt. split; [exact I|]. split; [reflexivity|]. cbn [map app]. destruct (b_list (b_stmt M) tail vis cnt); reflexivity.
  - cbn [map fst] in N. apply NoDup_cons_iff in N as [N1 N2]. destruct (F (v,ty0) (or_introl eq_refl)) as [S0 C0]. cbn [fst] in S0, C0.
    destruct (IH (aput vis v v) (aput cnt v 1) (idv_put v I) N2) with (tail := tail) as (vis' & cnt' & I' & K & E).
    { intros p Ip. destruct (F p (or_intror Ip)) as [A B]. split; [exact A|]. rewrite aget_aput. destruct (Nat.eqb_spec v (fst p)) as [->|]; [|exact B].
      exfalso. apply N1, in_map, Ip. }
    exists vis', cnt'. split; [exact I'|]. split.
    + intros u Nu. rewrite K by (intro; apply Nu; right; assumption). rewrite aget_aput. destruct (Nat.eqb_spec v u) as [->|]; [|reflexivity].
      exfalso. apply Nu. left. reflexivity.
    + cbn [map app b_list fst snd b_stmt]. rewrite (bobj_fresh M vis cnt v S0 C0). cbn [app]. unfold b_list in E |- *. rewrite E.
      destruct ((fix go (l : list stmt) (vis0 cnt0 : amap) {struct l} : list stmt * amap := _) tail vis' cnt') as [r c]. reflexivity. Qed.
Lemma rs_decl_keys : forall k, map fst (combine (rs k) tys) = rs k.
Proof. intro k. apply combine_fst. unfold rs. rewrite length_map, length_seq. reflexivity. Qed.
Lemma in_rs : forall k v, In v (rs k) -> exists j, j < m /\ v = pnum (base k + j).
Proof. intros k v H. apply in_map_iff in H as (x & <- & H). apply in_seq in H. exists (x - base k). split; [lia|]. f_equal. lia. Qed.
Lemma rs_above : forall k v, pnum (base (S k)) <= v -> ~ In v (rs k).
Proof. intros k v L I. apply in_rs in I as (j & Lj & ->). assert (pnum (base k + j) < pnum (base (S k))) by (apply pnum_lt; unfold base; lia). lia. Qed.
Lemma rs_low : forall k v, In v (rs k) -> pnum (base k) <= v.
Proof. intros k v I. apply in_rs in I as (j & _ & ->). apply pnum_le. lia. Qed.
Lemma base_mono : forall k, pnum (base k) <= pnum (base (S k)).
Proof. intro k. apply pnum_le. unfold base. lia. Qed.
Lemma res_arm : forall M k h vis cnt, idv vis -> above (pnum (base k)) cnt ->
  exists cnt', above (pnum (base (S k))) cnt' /\ b_list (b_stmt M) (arm k h) vis cnt = (arm k h, cnt').
Proof. intros M k h vis cnt I A. unfold arm.
  destruct (@res_decls M (combine (rs k) tys) vis cnt I) with (tail := [SCall (rs k) h args] ++ match tys with [] => [] | _ => [SRet (rs k)] end)
    as (vis' & cnt' & I' & K & E).
  - rewrite rs_decl_keys. apply pnum_nodup.
  - intros p Ip. assert (J : In (fst p) (rs k)) by (rewrite <- rs_decl_keys; apply in_map, Ip). split.
    + apply in_rs in J as (j & _ & ->). apply pnum_static.
    + apply A, rs_low, J.
  - exists cnt'. split.
    + intros v L. rewrite K; [apply A; pose proof (base_mono k); lia|]. rewrite rs_decl_keys. apply rs_above, L.
    + rewrite E. assert (T : b_list (b_stmt M) ([SCall (rs k) h args] ++ match tys with [] => [] | _ => [SRet (rs k)] end) vis' cnt' =
                            ([SCall (rs k) h args] ++ match tys with [] => [] | _ => [SRet (rs k)] end, cnt')).
      { destruct tys; cbn [app b_list b_stmt]; rewrite !(map_buse _ I'); reflexivity. }
      rewrite T. reflexivity. Qed.
Lemma res_choice : forall M l k vis cnt, idv vis -> above (pnum (base k)) cnt ->
  exists cnt', above (pnum (base (k + length l))) cnt' /\ b_list (b_stmt M) (pchoice t k l) vis cnt = (pchoice t k l, cnt').
Proof. intros M l. induction l as [|h r IH]; intros k vis cnt I A.
  - exists cnt. cbn [length]. rewrite Nat.add_0_r. split; [exact A|reflexivity].
  - destruct r as [|h2 r2].
    + cbn [pchoice length]. rewrite parm_arm. destruct (res_arm M h I A) as (c & B & E). exists c. replace (k+1) with (S k) by lia. auto.
    + change (pchoice t k (h :: h2 :: r2)) with [SIf (parm t k h) (pchoice t (S k) (h2 :: r2))]. rewrite parm_arm.
      destruct (res_arm M h I A) as (c1 & B1 & E1). destruct (IH (S k) vis c1 I B1) as (c2 & B2 & E2). exists c2. split.
      * cbn [length] in B2 |- *. replace (k + S (S (length r2))) with (S k + S (length r2)) by lia. exact B2.
      * cbn [b_list b_stmt]. unfold b_list in E1, E2 |- *. rewrite E1, E2. reflexivity. Qed.
Lemma res_params : forall M ps vis cnt, idv vis -> NoDup (map fst ps) -> (forall p, In p ps -> isstatn (fst p) = false /\ aget cnt (fst p) = None) ->
  exists vis' cnt', b_params M ps vis cnt = (ps, vis', cnt') /\ idv vis' /\ (forall v, ~ In v (map fst ps) -> aget cnt' v = aget cnt v).
Proof. intros M ps. induction ps as [|[v ty0] ps IH]; intros vis cnt I N F; [exists vis, cnt; auto|].
  cbn [map fst] in N. apply NoDup_cons_iff in N as [N1 N2]. destruct (F (v,ty0) (or_introl eq_refl)) as [S0 C0]. cbn [fst] in S0, C0.
  destruct (IH (aput vis v v) (aput cnt v 1) (idv_put v I) N2) as (vis' & cnt' & E & I' & K).
  { intros p Ip. destruct (F p (or_intror Ip)) as [A B]. split; [exact A|]. rewrite aget_aput. destruct (Nat.eqb_spec v (fst p)) as [->|]; [|exact B].
    exfalso. apply N1, in_map, Ip. }
  exists vis', cnt'. split; [cbn [b_params fst snd]; rewrite (bobj_fresh M vis cnt v S0 C0), E; reflexivity|]. split; [exact I'|].
  intros u Nu. rewrite K by (intro; apply Nu; right; assumption). rewrite aget_aput. destruct (Nat.eqb_spec v u) as [->|]; [|reflexivity].
  exfalso. apply Nu. left. reflexivity. Qed.
Lemma resolve_dispatcher : resolve_fn (dispatcher t) = dispatcher t.
Proof. unfold resolve_fn, rparams, rroutes, resolve_body, pvis, pcnt. set (M := bstride (dispatcher t)). cbn [dispatcher mkFn params body routes ret fname eroot].
  destruct (@res_params M (pparams t) [] []) as (vis & cnt & E & I & K).
  - intros k b H. discriminate H.
  - rewrite args_eq. apply pnum_nodup.
  - intros p Ip. assert (J : In (fst p) args) by (rewrite <- args_eq; apply in_map, Ip). apply in_args in J as (j & _ & ->). split; [|reflexivity].
    apply pnum_static.
  - rewrite E. cbn [fst snd].
    assert (A : above (pnum (base 0)) cnt).
    { intros v L. rewrite K; [reflexivity|]. rewrite args_eq. intro J. apply in_args in J as (j & Lj & ->).
      assert (pnum j < pnum (base 0)) by (apply pnum_lt; unfold base; lia). lia. }
    destruct (@res_choice M (ptargets t) 0 vis cnt I A) as (c & _ & B). unfold b_block. rewrite B. cbn [fst].
    unfold dispatcher, mkFn. f_equal. destruct (proutes t) as [ro|]; [|reflexivity]. cbn [option_map]. f_equal. rewrite <- (map_id ro) at 2. apply map_ext.
    intros [a b]. cbn [fst snd]. f_equal; [destruct a|destruct b]; cbn [r_slot]; rewrite ?(buse_id _ I); reflexivity. Qed.

(* ---------- the types of the dispatcher's variables ---------- *)
Lemma tl_add : forall e w u v x, tlookup e v = Some x -> tlookup (tadd e w u) v = Some x.
Proof. intros e w u v x H. unfold tadd. destruct (tlookup e w); [exact H|]. induction e as [|[a y] r IH]; [discriminate H|].
  cbn [app tlookup] in H |- *. destruct (Nat.eqb a v); [exact H|exact (IH H)]. Qed.
Lemma tl_new : forall e v u, tlookup e v = None -> tlookup (tadd e v u) v = Some u.
Proof. intros e v u H. unfold tadd. rewrite H. induction e as [|[a y] r IH]; cbn [app tlookup] in *; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb a v); [discriminate H|exact (IH H)]. Qed.
Lemma tl_other : forall e w u v, v <> w -> tlookup (tadd e w u) v = tlookup e v.
Proof. intros e w u v N. unfold tadd. destruct (tlookup e w); [reflexivity|]. induction e as [|[a y] r IH]; cbn [app tlookup].
  - destruct (Nat.eqb_spec w v); [congruence|reflexivity].
  - destruct (Nat.eqb a v); [reflexivity|exact IH]. Qed.
Lemma res_ty_ret : forall x, In x tys -> res_ty x = x.
Proof. intros x H. destruct (pret t) as [ty0|]; [|destruct H]. cbn [ret_tys] in H. unfold res_tys in H.
  assert (R : forall s y, In y (refl_tys (TSt s)) -> res_ty y = y).
  { intros s y J. unfold refl_tys in J. apply in_map_iff in J as (z & <- & J). apply filter_In in J as [_ J]. destruct (snd z); try discriminate J. reflexivity. }
  destruct ty0 as [|s|k s]; [destruct H as [<-|[]]; reflexivity| |destruct H as [<-|[]]; reflexivity].
  destruct (refl_tys (TSt s)) as [|a l] eqn:Q.
  - destruct H as [<-|[]]. unfold res_ty. rewrite Q. reflexivity.
  - apply (R s). rewrite Q. exact H. Qed.
Variable Q : prog.
Definition keys (N:nat) (e:tenv) : Prop := forall v, N <= v -> tlookup e v = None.
Definition keeps (a b:tenv) : Prop := forall v x, tlookup a v = Some x -> tlookup b v = Some x.
Lemma infer_decls : forall ds ti, (forall p, In p ds -> res_ty (snd p) = snd p) -> NoDup (map fst ds) -> (forall p, In p ds -> tlookup (vars ti) (fst p) = None) ->
  forall tail, exists ti', infer_b Q (map (fun p => SDecl (fst p) (snd p)) ds ++ tail) ti = infer_b Q tail ti' /\
    keeps (vars ti) (vars ti') /\ (forall p, In p ds -> tlookup (vars ti') (fst p) = Some (snd p)) /\
    (forall v, ~ In v (map fst ds) -> tlookup (vars ti') v = tlookup (vars ti) v).
Proof. induction ds as [|[v ty0] ds IH]; intros ti R N F tail.
  - exists ti. split; [reflexivity|]. split; [intros v x H; exact H|]. split; [intros p []|reflexivity].
  - cbn [map fst] in N. apply NoDup_cons_iff in N as [N1 N2]. cbn [map app infer_b fst snd].
    set (ti1 := infer_s Q (SDecl v ty0) ti).
    assert (V1 : vars ti1 = tadd (vars ti) v ty0).
    { unfold ti1. cbn [infer_s infer_leaf vars]. rewrite (R (v,ty0) (or_introl eq_refl) : res_ty ty0 = ty0). reflexivity. }
    destruct (IH ti1) with (tail := tail) as (ti' & E & K & T1 & O).
    { intros p Ip. apply R. right. exact Ip. }
    { exact N2. }
    { intros p Ip. rewrite V1, tl_other; [apply F; right; exact Ip|]. intro Z. apply N1. rewrite <- Z. apply in_map, Ip. }
    exists ti'. split; [exact E|]. split; [intros u x H; apply K; rewrite V1; apply tl_add, H|]. split.
    + intros p [<-|Ip]; [|exact (T1 p Ip)]. cbn [fst snd]. apply K. rewrite V1. apply tl_new. exact (F (v,ty0) (or_introl eq_refl)).
    + intros u Nu. rewrite O by (intro; apply Nu; right; assumption). rewrite V1. apply tl_other. intro Z. apply Nu. left. symmetry. exact Z. Qed.
Lemma infer_call : forall ds h a ti, (forall v, In v ds -> tlookup (vars ti) v <> None) ->
  keeps (vars ti) (vars (infer_s Q (SCall ds h a) ti)) /\ (forall v, ~ In v ds -> tlookup (vars (infer_s Q (SCall ds h a) ti)) v = tlookup (vars ti) v).
Proof. intros ds h a ti K. cbn [infer_s infer_leaf]. destruct ds as [|v r]; [split; [intros ? ? H; exact H|reflexivity]|].
  destruct (find_fn Q h) as [g0|]; [|split; [intros ? ? H; exact H|reflexivity]]. destruct (ret g0) as [t0|]; [|split; [intros ? ? H; exact H|reflexivity]].
  cbn [vars]. assert (S0 : forall l e u, (forall p, In p l -> In (fst p) (v::r)) -> tlookup e u <> None \/ ~ In u (v::r) ->
      tlookup (fold_left (fun e xt => tadd e (fst xt) (snd xt)) l e) u = tlookup e u).
  { induction l as [|p l IH]; intros e u Sub C; [reflexivity|]. cbn [fold_left]. rewrite IH.
    - destruct (tlookup e u) eqn:E; [apply tl_add, E|]. destruct C as [C|C]; [congruence|]. rewrite tl_other; [exact E|]. intro Z. apply C. rewrite Z.
      apply Sub. left. reflexivity.
    - intros q Iq. apply Sub. right. exact Iq.
    - destruct C as [C|C]; [left|right; exact C]. destruct (tlookup e u) eqn:E; [|congruence]. erewrite tl_add by exact E. discriminate. }
  assert (Sub : forall p, In p (combine r (tl (res_tys t0))) -> In (fst p) (v::r)).
  { intros [x y] I0. right. cbn [fst]. exact (in_combine_l _ _ _ _ I0). }
  assert (Kv : tlookup (vars ti) v <> None) by (apply K; left; reflexivity).
  assert (E0 : forall u, tlookup (vars ti) u <> None \/ ~ In u (v::r) -> tlookup (tadd (vars ti) v (res_ty t0)) u = tlookup (vars ti) u).
  { intros u C. unfold tadd. destruct (tlookup (vars ti) v); [reflexivity|congruence]. }
  split.
  - intros u x H. rewrite S0; [rewrite E0; [exact H|left; congruence]|exact Sub|]. left. rewrite E0; [congruence|left; congruence].
  - intros u Nu. rewrite S0; [apply E0; right; exact Nu|exact Sub|right; exact Nu]. Qed.
(** after the typing of the arms from the [k]th: what was known is kept, and every receiver has the type of its leaf *)
Definition typed_from (k len:nat) (e:tenv) : Prop := forall i j x, k <= i < k + len -> nth_error tys j = Some x -> tlookup e (pnum (base i + j)) = Some x.
Lemma nth_combine : forall (f:nat->nat) (l:list ty) s j x, nth_error l j = Some x -> In (f (s + j), x) (combine (map f (seq s (length l))) l).
Proof. induction l as [|y l IH]; intros s j x H; [destruct j; discriminate H|]. destruct j as [|j]; cbn in H |- *.
  - injection H as <-. left. rewrite Nat.add_0_r. reflexivity.
  - right. rewrite Nat.add_succ_r. exact (IH (S s) j x H). Qed.
Lemma infer_arm : forall k h ti, keys (pnum (base k)) (vars ti) ->
  forall tail, exists ti', infer_b Q (arm k h ++ tail) ti = infer_b Q tail ti' /\ keeps (vars ti) (vars ti') /\ keys (pnum (base (S k))) (vars ti') /\
    typed_from k 1 (vars ti').
Proof. intros k h ti Ky tail. unfold arm. rewrite <- !app_assoc.
  destruct (@infer_decls (combine (rs k) tys) ti) with (tail := [SCall (rs k) h args] ++ match tys with [] => [] | _ => [SRet (rs k)] end ++ tail)
    as (ti1 & E1 & K1 & T1 & O1).
  - intros p Ip. apply res_ty_ret. destruct p as [a b]. exact (in_combine_r _ _ _ _ Ip).
  - rewrite rs_decl_keys. apply pnum_nodup.
  - intros p Ip. apply Ky. assert (J : In (fst p) (rs k)) by (rewrite <- rs_decl_keys; apply in_map, Ip). apply rs_low, J.
  - cbn [app] in E1 |- *. rewrite E1. cbn [infer_b].
    assert (Dn : forall v, In v (rs k) -> tlookup (vars ti1) v <> None).
    { intros v Iv. rewrite <- rs_decl_keys in Iv. apply in_map_iff in Iv as (p & <- & Ip). rewrite (T1 p Ip). discriminate. }
    destruct (@infer_call (rs k) h args ti1 Dn) as (K2 & O2). set (ti2 := infer_s Q (SCall (rs k) h args) ti1) in *.
    assert (E2 : exists ti3, infer_b Q (match tys with [] => [] | _ => [SRet (rs k)] end ++ tail) ti2 = infer_b Q tail ti3 /\ vars ti3 = vars ti2).
    { destruct tys; [exists ti2; split; reflexivity|]. exists ti2. split; reflexivity. }
    destruct E2 as (ti3 & E2 & V3). exists ti3. split; [exact E2|]. rewrite V3. split; [intros v x H; apply K2, K1, H|]. split.
    + intros v L. rewrite O2, O1; [apply Ky; pose proof (base_mono k); lia| |].
      * rewrite rs_decl_keys. apply rs_above, L.
      * apply rs_above, L.
    + intros i j x Li N. assert (i = k) by lia. subst i. apply K2. assert (J : In (pnum (base k + j), x) (combine (rs k) tys)) by (apply nth_combine, N).
      exact (T1 _ J). Qed.
Lemma infer_choice : forall l k ti, keys (pnum (base k)) (vars ti) ->
  keeps (vars ti) (vars (infer_b Q (pchoice t k l) ti)) /\ typed_from k (length l) (vars (infer_b Q (pchoice t k l) ti)).
Proof. induction l as [|h r IH]; intros k ti Ky; [split; [intros v x H; exact H|intros i j x L; cbn in L; lia]|]. destruct r as [|h2 r2].
  - cbn [pchoice length]. rewrite parm_arm. rewrite <- (app_nil_r (arm k h)). destruct (@infer_arm k h ti Ky []) as (ti' & E & K & _ & T1).
    rewrite E. cbn [infer_b]. split; assumption.
  - change (pchoice t k (h :: h2 :: r2)) with [SIf (parm t k h) (pchoice t (S k) (h2 :: r2))]. rewrite parm_arm.
    assert (G : forall l0 ti0, (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | s::r => go r (infer_s Q s ti) end) l0 ti0 = infer_b Q l0 ti0).
    { induction l0 as [|s0 l0 IH0]; intro ti0; [reflexivity|]. apply IH0. }
    assert (E : infer_b Q [SIf (arm k h) (pchoice t (S k) (h2 :: r2))] ti = infer_b Q (pchoice t (S k) (h2 :: r2)) (infer_b Q (arm k h) ti)).
    { cbn [infer_b infer_s]. rewrite !G. reflexivity. }
    rewrite E. destruct (@infer_arm k h ti Ky []) as (ti' & E' & K & Ky' & T1). rewrite app_nil_r in E'. rewrite E'. cbn [infer_b].
    destruct (IH (S k) ti' Ky') as [K2 T2]. split; [intros v x H; apply K2, K, H|].
    intros i j x Li N. destruct (Nat.eq_dec i k) as [->|Ni]; [apply K2, (T1 k j x); [lia|exact N]|].
    apply (T2 i j x); [|exact N]. cbn [length] in Li |- *. lia. Qed.
End Disp.

(* ====================== 2. the walk of the dispatcher ====================== *)
From Staccato Require Import InstanceWalk.
Section Walk.
Context {TB:Table}.
Variable t : ptype.
Abbreviation n := (length (pargs t)).
Abbreviation tys := (ret_tys (pret t)).
Abbreviation m := (length (ret_tys (pret t))).
Variable Q : prog.
Variable dt : nat -> bool.

(** the subroutine [h] has the signature of [t] and no more routes: its parameters, read by position, make the routes of [t] *)
Definition pos_of (p:nat) (l:list nat) : nat := (fix go (l:list nat) := match l with [] => 0 | x :: r => if Nat.eqb x p then 0 else S (go r) end) l.
Definition kap (h:fn) (p:nat) : nat := pnum (S (pos_of p (map fst (params h)))).
Record target (name:nat) (h:fn) : Prop := {
  tg_found : find_fn Q name = Some h;
  tg_args : map snd (params h) = pargs t;
  tg_names : NoDup (map fst (params h));
  tg_ret : ret h = pret t;
  tg_routes : forall a b, In (a,b) (s12_routes h) -> In (ksl (kap h) a, ksl (kap h) b) (s12_routes (dispatcher t));
  tg_further : further_ret (s12_routes h) = further_ret (s12_routes (dispatcher t)) }.

(** the callee of the [i]th call of the body, [i] from 1 *)
Definition callee (i:nat) : fn := match find_fn Q (nth (i - 1) (ptargets t) 0) with Some h => h | None => dispatcher t end.
Definition fold0 (h:hid) : hid :=
  match h with
  | HVar 0 x => if x <=? pnum n then par x else HRet
  | HArg 0 0 x => par x
  | HArg 0 (S k) q => par (kap (callee (S k)) q)
  | HRes _ _ => HRet
  | _ => h end.
Abbreviation nm := (FactMaps.nm (sg fold0)).
Definition AA : list (nat*hid) := A (args t).
Definition G : list edge := seen_edges AA HRet ++ s10_routes (s12_routes (dispatcher t)) AA HRet.
Definition fine (e:list edge) : Prop := forall a b, In (a,b) e -> depends G (nm a) (nm b).
Definition ok (w:facts) : Prop := fine (fE_ w) /\ fH w = [] /\ fbad w = false.
Definition frm (k:nat) (F:Rule.frame) : Prop := ffid F = 0 /\ fcall F = k /\ fR F = Some HRet /\ fret F = pret t /\
  (forall i pt, 1 <= i -> nth_error (pargs t) (i - 1) = Some pt -> vtype F (pnum i) = Some pt) /\ typed_from t 0 (length (ptargets t)) (vars (fty F)).

Lemma ok_E : forall w e, ok w -> fine e -> ok (with_E e w).
Proof. intros w e (A0 & B & C) F. split; [|split; assumption]. intros a b I. cbn in I. apply in_app_iff in I as [I|I]; auto. Qed.

(* ---------- self-copies ---------- *)
Lemma mk_self : forall x, mk_edge x x = [].
Proof. intro x. unfold mk_edge. rewrite (proj2 (node_eqb_spec x x) eq_refl). reflexivity. Qed.
Lemma self_copy : forall h e, In e (s3_copy (nodes h) (nodes h)) -> In e (aux_edges h).
Proof. intros h e H. unfold s3_copy, nodes in H. cbn [combine flat_map fst snd] in H. unfold copy1 in H. rewrite !mk_self in H. unfold aux_edges.
  cbn [nd V Nat.ltb Nat.leb] in H. rewrite !in_app_iff in *. cbn [In app] in H.
  repeat match goal with K : _ \/ _ |- _ => destruct K end; try contradiction; try tauto. Qed.
Definition shown (h:hid) : Prop := h = HRet \/ exists i, In i (args t) /\ h = par i.
Lemma self_fine : forall h e, shown h -> img (sg fold0) e (s3_copy (nodes h) (nodes h)) -> fine e.
Proof. intros h e S0 H a b I. destruct (H a b I) as [J|J]; [|rewrite J; apply rt_refl]. apply rt_step. unfold edge_rel, G, seen_edges. apply in_app_iff. left.
  apply in_flat_map. exists h. split; [|exact (@self_copy h _ J)]. destruct S0 as [->|(i & Ii & ->)]; right; apply in_app_iff; [right; left; reflexivity|left].
  unfold AA, A. rewrite map_map. cbn [snd]. apply in_map, Ii. Qed.
Lemma par_shown : forall i, In i (args t) -> shown (par i).
Proof. intros i L. right. exists i. split; [exact L|reflexivity]. Qed.
Lemma arg_le : forall v, In v (args t) -> v <= pnum n.
Proof. intros v I. apply in_args in I as (j & L & ->). apply pnum_le. lia. Qed.
Lemma var_fold : forall x, x <= pnum n -> map nm (nodes (HVar 0 x)) = nodes (par x).
Proof. intros x L. change (map nm (nodes (HVar 0 x))) with (nodes (sg fold0 (HVar 0 x))). cbn [sg fold0]. apply Nat.leb_le in L. rewrite L. reflexivity. Qed.
Lemma rcv_fold : forall x, pnum n < x -> map nm (nodes (HVar 0 x)) = nodes HRet.
Proof. intros x L. change (map nm (nodes (HVar 0 x))) with (nodes (sg fold0 (HVar 0 x))). cbn [sg fold0]. destruct (Nat.leb_spec x (pnum n)); [lia|reflexivity]. Qed.

(* ---------- one argument ---------- *)
Lemma pos_nth : forall l k x, NoDup l -> nth_error l k = Some x -> pos_of x l = k.
Proof. induction l as [|y l IH]; intros k x N E; [destruct k; discriminate E|]. apply NoDup_cons_iff in N as [N1 N2]. destruct k as [|k]; cbn in E |- *.
  - injection E as ->. rewrite Nat.eqb_refl. reflexivity.
  - destruct (Nat.eqb_spec y x) as [->|]; [exfalso; apply N1; exact (nth_error_In _ _ E)|]. f_equal. exact (IH k x N2 E). Qed.
Lemma arg_step : forall F b tx k w p pt a h, frm (S k) F -> callee (S k) = h -> NoDup (map fst (params h)) ->
  nth_error (map fst (params h)) (a - 1) = Some p -> nth_error (pargs t) (a - 1) = Some pt -> 1 <= a -> ok w ->
  ok (astep F b tx (S k) w ((p,pt),pnum a)).
Proof. intros F b tx k w p pt a h (If & _ & _ & _ & Ty & _) Ec Nd Np Npt La (E0 & H0 & B0). unfold astep.
  assert (Vt : vtype F (pnum a) = Some pt) by (apply Ty; assumption).
  assert (Ln : a <= n) by (assert (a - 1 < length (pargs t)) by (apply nth_error_Some; congruence); lia).
  assert (Ia : In (pnum a) (args t)) by (apply in_args; exists a; split; [lia|reflexivity]).
  set (w0 := s9_moveread F w (pnum a) (Some pt)). set (w1 := with_C _ w0).
  assert (O1 : ok w1) by (split; [exact E0|split; [exact H0|exact B0]]).
  unfold s3_put, s1_decay. rewrite Vt.
  assert (D : forall (A0:Type) (f:kd -> A0) (z:A0), match Some pt, Some pt with Some (TRef KX _), Some (TRef ((KM|KS) as k0) _) => f k0 | _, _ => z end = z).
  { intros. destruct pt as [| |[] ?]; reflexivity. }
  assert (O2 : ok (with_E (of_value (Some pt) (put_edges (vnodes F (pnum a)) (V (HArg (ffid F) (S k) p) 0))) w1)).
  { apply ok_E; [exact O1|]. unfold of_value. destruct (carries (Some pt)); [|intros ? ? []].
    apply (@self_fine (par (pnum a))); [apply par_shown, Ia|]. unfold put_edges. cbn [nd V Nat.eqb]. unfold vnodes, vhid. rewrite If.
    change (view (V (HArg 0 (S k) p) 0)) with (nodes (HArg 0 (S k) p)).
    pose proof (img_copy (sg fold0) (nodes (HVar 0 (pnum a))) (nodes (HArg 0 (S k) p))) as K.
    rewrite (var_fold (arg_le _ Ia)) in K. change (map nm (nodes (HArg 0 (S k) p))) with (nodes (sg fold0 (HArg 0 (S k) p))) in K.
    cbn [sg fold0] in K. rewrite Ec in K. unfold kap in K. rewrite (@pos_nth _ _ _ Nd Np) in K. replace (S (a - 1)) with a in K by lia. exact K. }
  destruct pt as [| |[] ?]; exact O2. Qed.
Lemma args_walk : forall F b tx k h, frm (S k) F -> callee (S k) = h -> NoDup (map fst (params h)) -> map snd (params h) = pargs t ->
  forall post pre w, params h = pre ++ post -> ok w -> ok (fold_left (astep F b tx (S k)) (combine post (map pnum (seq (S (length pre)) (length post)))) w).
Proof. intros F b tx k h Fr Ec Nd Ts. induction post as [|[p pt] post IH]; intros pre w E O; [exact O|].
  cbn [length seq map combine fold_left]. assert (E' : params h = (pre ++ [(p,pt)]) ++ post) by (rewrite <- app_assoc; exact E).
  replace (S (S (length pre))) with (S (length (pre ++ [(p,pt)]))) by (rewrite length_app; cbn; lia).
  apply (IH (pre ++ [(p,pt)]) _ E').
  apply (@arg_step F b tx k w p pt (S (length pre)) h Fr Ec Nd); try exact O; try lia.
  - replace (S (length pre) - 1) with (length pre) by lia. rewrite E, map_app, nth_error_app2; rewrite length_map; [|lia]. rewrite Nat.sub_diag. reflexivity.
  - replace (S (length pre) - 1) with (length pre) by lia. rewrite <- Ts, E, map_app, nth_error_app2; rewrite length_map; [|lia]. rewrite Nat.sub_diag. reflexivity. Qed.

(* ---------- the routes of the call ---------- *)
Lemma route_fine : forall k h, callee (S k) = h -> NoDup (map fst (params h)) -> length (params h) = n ->
  (forall a b, In (a,b) (s12_routes h) -> In (ksl (kap h) a, ksl (kap h) b) (s12_routes (dispatcher t))) ->
  further_ret (s12_routes h) = further_ret (s12_routes (dispatcher t)) ->
  forall l, map (fun pa => fst (fst pa)) l = map fst (params h) ->
  fine (s10_routes (s12_routes h) (hA (S k) l) (HRes 0 (S k))).
Proof. intros k h Ec Nd Len Rt Fu l El a b I.
  assert (Img : img (sg fold0) (s10_routes (s12_routes h) (hA (S k) l) (HRes 0 (S k))) (s10_routes (s12_routes (dispatcher t)) AA HRet)).
  { assert (Nm : forall p, In p (map fst (params h)) -> In (kap h p) (args t) /\ sg fold0 (HArg 0 (S k) p) = par (kap h p)).
    { intros p Ip. split; [|cbn [sg fold0]; rewrite Ec; reflexivity]. apply In_nth_error in Ip as (j & Nj). unfold kap. rewrite (@pos_nth _ _ _ Nd Nj).
      apply in_args. exists (S j). split; [|reflexivity]. assert (j < length (map fst (params h))) by (apply nth_error_Some; congruence). rewrite length_map in H. lia. }
    eapply (@img_s10 (sg fold0) eq_refl (kap h) (s12_routes h) (s12_routes (dispatcher t)) (hA (S k) l) AA (HRes 0 (S k))).
    - intros p hd Q0. apply hA_look in Q0 as [Ip ->]. rewrite El in Ip. destruct (Nm p Ip) as [J E]. rewrite E. unfold AA, A. apply look_ok, J.
    - reflexivity.
    - exact Rt.
    - exact Fu.
    - intros q Iq. apply in_map_iff in Iq as (z & <- & Iz). cbn [snd].
      assert (Ip : In (fst (fst z)) (map fst (params h))) by (rewrite <- El; apply in_map_iff; exists z; auto).
      destruct (Nm _ Ip) as [J E]. exists (kap h (fst (fst z)), par (kap h (fst (fst z)))). split; [|cbn [snd]; symmetry; exact E].
      unfold AA, A. apply in_map_iff. exists (kap h (fst (fst z))). auto. }
  destruct (Img a b I) as [J|J]; [|rewrite J; apply rt_refl]. apply rt_step. unfold edge_rel, G. apply in_app_iff. right. exact J. Qed.

(* ---------- one arm ---------- *)
Lemma ret_walk : forall F b k i, frm k F -> i < length (ptargets t) -> forall len j w, j + len = m -> ok w ->
  ok (fold_left (ret_one F b) (combine (seq j len) (map pnum (seq (base t i + j) len))) w).
Proof. intros F b k i (If & _ & HR & Rt & _ & Tf) Li. induction len as [|len IH]; intros j w E O; [exact O|].
  cbn [seq map combine fold_left]. replace (S (base t i + j)) with (base t i + S j) by lia. apply IH; [lia|].
  unfold ret_one. cbn [fst snd]. rewrite HR.
  destruct (nth_error tys j) as [x|] eqn:Nx; [|apply nth_error_None in Nx; lia].
  set (v := pnum (base t i + j)). assert (Rv : ret_ty (fret F) j = Some x) by (rewrite Rt; exact Nx).
  assert (Vv : vtype F v = Some x) by (apply Tf; [lia|exact Nx]).
  rewrite Rv. set (w0 := s9_moveread F w v (Some x)). assert (O0 : ok w0) by exact O.
  unfold s3_put, s1_decay. rewrite Vv.
  assert (O1 : ok (with_E (of_value (Some x) (put_edges (vnodes F v) (V HRet 0))) w0)).
  { apply ok_E; [exact O0|]. unfold of_value. destruct (carries (Some x)); [|intros ? ? []].
    apply (@self_fine HRet); [left; reflexivity|]. unfold put_edges. cbn [nd V Nat.eqb]. unfold vnodes, vhid. rewrite If.
    change (view (V HRet 0)) with (nodes HRet).
    pose proof (img_copy (sg fold0) (nodes (HVar 0 v)) (nodes HRet)) as K. rewrite (@rcv_fold v) in K by (unfold v; apply pnum_lt; unfold base; lia). exact K. }
  destruct x as [| |[] ?]; exact O1. Qed.
Lemma recv_walk : forall k R l F w, sg fold0 R = HRet -> frm k F -> (forall x, In x l -> pnum n < x) -> ok w ->
  let p := fold_left (recv_one R) l (F,w) in frm k (fst p) /\ ok (snd p).
Proof. intros k R l. induction l as [|x l IH]; intros F w HR Fr L O; cbn zeta; [split; assumption|]. cbn [fold_left].
  destruct (y_define F w x) as (F1 & w1 & E & G1 & _ & _ & Cs).
  assert (Er : recv_one R (F,w) x = (F1, with_E (of_value (vtype F1 x) (s3_copy (nodes R) (vnodes F1 x))) w1)) by (unfold recv_one; rewrite E; reflexivity).
  rewrite Er. assert (Fr1 : frm k F1) by (destruct Cs as [[-> _]| ->]; exact Fr).
  assert (O1 : ok w1).
  { unfold s1_define in E. destruct (smem_ x (fdefd F)); injection E as _ <-; exact O. }
  apply IH; [exact HR|exact Fr1|intros z I; apply L; right; exact I|]. apply ok_E; [exact O1|].
  unfold of_value. destruct (carries (vtype F1 x)); [|intros ? ? []]. apply (@self_fine HRet); [left; reflexivity|].
  unfold vnodes, vhid. rewrite (proj1 Fr1).
  pose proof (img_copy (sg fold0) (nodes R) (nodes (HVar 0 x))) as K.
  change (map nm (nodes R)) with (nodes (sg fold0 R)) in K. rewrite HR, (@rcv_fold x) in K by (apply L; left; reflexivity). exact K. Qed.
Lemma nodup_b_true : forall l, NoDup l -> nodup_b l = true.
Proof. induction 1 as [|x l N _ IH]; [reflexivity|]. cbn [nodup_b]. rewrite IH, andb_true_r. apply negb_true_iff. destruct (smem_ x l) eqn:Z; [|reflexivity].
  exfalso. apply N. unfold smem_ in Z. apply existsb_exists in Z as (y & I & E). apply Nat.eqb_eq in E. subst. exact I. Qed.
Lemma nodup_filter_snd : forall (A0:Type) (f:A0*nat -> bool) l, NoDup (map snd l) -> NoDup (map snd (filter f l)).
Proof. induction l as [|x l IH]; intro N; [exact N|]. cbn [map] in N. apply NoDup_cons_iff in N as [N1 N2]. cbn [filter]. destruct (f x); [|exact (IH N2)].
  cbn [map]. constructor; [|exact (IH N2)]. intro I. apply N1. apply in_map_iff in I as (z & E & I). apply filter_In in I as [I _]. rewrite <- E. apply in_map, I. Qed.
Lemma call_walk : forall k h F w b, target (nth k (ptargets t) 0) h -> frm (S k) F -> ok w ->
  let p := call_s Q dt st_sig (length Q) F w (rs t k) (nth k (ptargets t) 0) (args t) b in frm (S (S k)) (fst p) /\ ok (snd p).
Proof. intros k h F w b Tg Fr O. destruct Tg as [Fd Ts Nd Rt Rr Fu]. cbv zeta.
  assert (Ec : callee (S k) = h) by (unfold callee; replace (S k - 1) with k by lia; rewrite Fd; reflexivity).
  assert (Len : length (params h) = n) by (rewrite <- Ts, length_map; reflexivity).
  rewrite call_sig0. cbn [call_s]. rewrite Fd. cbv zeta. rewrite filter_holders.
  pose proof Fr as (If & Fc & HR & Frt & Ty & Tf). rewrite Fc.
  set (pa := combine (params h) (args t)).
  assert (Sn : map snd pa = args t).
  { unfold pa. apply combine_snd. unfold args. rewrite length_map, length_seq. exact Len. }
  assert (Fn : map (fun q => fst (fst q)) pa = map fst (params h)).
  { unfold pa. rewrite <- (map_map fst fst), combine_fst; [reflexivity|]. unfold args. rewrite length_map, length_seq. exact Len. }
  assert (Xs : nodup_b (map snd (filter (fun pa0 => isx F (snd pa0) && ((1 <? count_ (snd pa0) (args t)) || moves_ty (vtype F (snd pa0)) (Some (snd (fst pa0))))) pa)) = true).
  { apply nodup_b_true, nodup_filter_snd. rewrite Sn. apply pnum_nodup. }
  rewrite Xs.
  set (w1 := fold_left _ pa w).
  assert (O1 : ok w1).
  { pose proof (@args_walk F b (fpos w) k h Fr Ec Nd Ts (params h) [] w eq_refl O) as Z. cbn [length] in Z.
    unfold w1, pa, args. rewrite <- Len. exact Z. }
  set (w2 := with_E (s10_routes (s12_routes h) (map (fun pa0 => (fst (fst pa0), HArg (ffid F) (S k) (fst (fst pa0)))) pa) (HRes (ffid F) (S k))) w1).
  assert (O2 : ok w2) by (apply ok_E; [exact O1|rewrite If; exact (@route_fine k h Ec Nd Len Rr Fu pa Fn)]).
  set (w3 := with_C _ (tickw w2)). assert (O3 : ok w3) by exact O2.
  assert (Fr' : frm (S (S k)) (fr_call F)).
  { split; [exact If|]. split; [cbn; congruence|]. split; [exact HR|]. split; [exact Frt|]. split; [exact Ty|exact Tf]. }
  apply (@recv_walk (S (S k)) (HRes (ffid F) (S k)) (rs t k) (fr_call F) w3); [reflexivity|exact Fr'| |exact O3].
  intros x I. apply in_rs in I as (j & _ & ->). apply pnum_lt. unfold base. lia. Qed.

(* ---------- the arms ---------- *)
Lemma ended_ok : forall F w b st rest D, ok w -> ok (s5_ended Q F w b st rest D).
Proof. intros F w b st rest D O. destruct (@ended_fields TB Q F w b st rest D) as (_ & _ & _ & _ & _ & H1 & H2 & H3). cbn zeta in H1, H2, H3.
  unfold ok. rewrite H1, H2, H3. exact O. Qed.
Abbreviation cq := (call_f Q dt false (length Q)).
Abbreviation wq := (walk_list Q dt cq (walk_s Q dt cq)).
Lemma frm_var : forall k F v x, frm k F -> frm k (fr_var F v x).
Proof. intros k F v x H. exact H. Qed.
Lemma decls_walk : forall ds tail b D k F w, frm k F -> ok w -> exists F' w' D', wq (map (fun p => SDecl (fst p) (snd p)) ds ++ tail) b D F w = wq tail b D' F' w' /\ frm k F' /\ ok w'.
Proof. induction ds as [|p ds IH]; intros tail b D k F w Fr O; [exists F, w, D; auto|]. cbn [map app walk_list].
  unfold s5_declare at 1. apply IH; [apply frm_var, Fr|]. destruct (s5_early Q F _ (fst p)); exact O. Qed.
Lemma arm_walk : forall k h b D F w, target (nth k (ptargets t) 0) h -> k < length (ptargets t) -> frm (S k) F -> ok w ->
  let p := wq (arm t k (nth k (ptargets t) 0)) b D F w in frm (S (S k)) (fst p) /\ ok (snd p).
Proof. intros k h b D F w Tg Lk Fr O. cbv zeta. unfold arm.
  destruct (@decls_walk (combine (rs t k) tys) ([SCall (rs t k) (nth k (ptargets t) 0) (args t)] ++ match tys with [] => [] | _ => [SRet (rs t k)] end) b D (S k) F w Fr O)
    as (F1 & w1 & D1 & E & Fr1 & O1).
  rewrite E. cbn [app]. rewrite walk_step by exact I. cbv zeta.
  set (w2 := s5_ended Q F1 (tickw w1) b (SCall (rs t k) (nth k (ptargets t) 0) (args t)) (match tys with [] => [] | _ => [SRet (rs t k)] end) D1).
  assert (O2 : ok w2) by (apply ended_ok; exact O1).
  cbn [s_leaf]. unfold call_f.
  destruct (@call_walk k h F1 w2 b Tg Fr1 O2) as (Fr2 & O3). cbv zeta in Fr2, O3.
  destruct (call_s Q dt st_sig (length Q) F1 w2 (rs t k) (nth k (ptargets t) 0) (args t) b) as [F2 w3]. cbn [fst snd] in Fr2, O3.
  assert (Tl : match tys with [] => [] | _ => [SRet (rs t k)] end = [] \/ match tys with [] => [] | _ => [SRet (rs t k)] end = [SRet (rs t k)])
    by (destruct tys; auto).
  destruct Tl as [Z0|Z0]; rewrite Z0; [cbn [walk_list fst snd]; split; assumption|].
  rewrite walk_step by exact I. cbv zeta. cbn [s_leaf walk_list fst snd]. split; [exact Fr2|].
  set (w4 := s5_ended Q F2 (tickw w3) b (SRet (rs t k)) [] D1). assert (O4 : ok w4) by (apply ended_ok; exact O3).
  unfold enum. assert (Lr : length (rs t k) = m) by (unfold rs; rewrite length_map; apply length_seq). rewrite Lr. unfold rs.
  pose proof (@ret_walk F2 b (S (S k)) k Fr2 Lk m 0 w4 eq_refl O4) as Z. rewrite Nat.add_0_r in Z. exact Z. Qed.
Lemma sub_ok0 : forall b F w lp l k k', frm k F -> ok w ->
  (forall i D F0 w0, frm k F0 -> ok w0 -> frm k' (fst (wq l i D F0 w0)) /\ ok (snd (wq l i D F0 w0))) ->
  let p := sub_ dt Q cq lp l b F w in frm k' (fst p) /\ ok (snd p).
Proof. intros b F w lp l k k' Fr O H. cbv zeta. unfold sub_. cbv zeta.
  destruct (H (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w) Fr O) as [A0 B].
  destruct (wq l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as [G0 x]. cbn [fst snd] in *. split; [exact A0|exact B]. Qed.
Lemma choice_walk : (forall name, In name (ptargets t) -> exists h, target name h) ->
  forall l k b D F w, ptargets t = firstn k (ptargets t) ++ l -> k + length l = length (ptargets t) -> frm (S k) F -> ok w ->
  let p := wq (pchoice t k l) b D F w in frm (S (k + length l)) (fst p) /\ ok (snd p).
Proof. intros Tg. induction l as [|h0 r IH]; intros k b D F w E Ln Fr O; cbv zeta.
  - cbn [length pchoice walk_list fst snd]. rewrite Nat.add_0_r. split; assumption.
  - assert (Nk : nth k (ptargets t) 0 = h0).
    { rewrite E. rewrite app_nth2; rewrite length_firstn, Nat.min_l by (cbn [length] in Ln; lia); [|lia]. rewrite Nat.sub_diag. reflexivity. }
    assert (Ik : In h0 (ptargets t)) by (rewrite E; apply in_app_iff; right; left; reflexivity).
    destruct (Tg h0 Ik) as (h & Th). rewrite <- Nk in Th.
    assert (Lk : k < length (ptargets t)) by (cbn [length] in Ln; lia).
    assert (Arm : forall b0 D0 F0 w0, frm (S k) F0 -> ok w0 ->
              frm (S (S k)) (fst (wq (parm t k h0) b0 D0 F0 w0)) /\ ok (snd (wq (parm t k h0) b0 D0 F0 w0))).
    { intros b0 D0 F0 w0 Fr0 O0. rewrite parm_arm, <- Nk. exact (@arm_walk k h b0 D0 F0 w0 Th Lk Fr0 O0). }
    destruct r as [|h1 r1].
    + cbn [pchoice length]. replace (S (k + 1)) with (S (S k)) by lia. exact (Arm b D F w Fr O).
    + change (pchoice t k (h0 :: h1 :: r1)) with [SIf (parm t k h0) (pchoice t (S k) (h1 :: r1))].
      assert (E' : ptargets t = firstn (S k) (ptargets t) ++ (h1 :: r1)).
      { assert (K : skipn (S k) (ptargets t) = h1 :: r1).
        { rewrite E. rewrite skipn_app, skipn_all2 by (rewrite length_firstn; lia). rewrite length_firstn, Nat.min_l by (cbn [length] in Ln; lia).
          replace (S k - k) with 1 by lia. reflexivity. }
        rewrite <- K. symmetry. apply firstn_skipn. }
      set (arm0 := parm t k h0). set (rest := pchoice t (S k) (h1 :: r1)).
      change (wq [SIf arm0 rest] b D F w) with
        (let '(F1,w1) := walk_s Q dt cq (SIf arm0 rest) b F w in wq [] b D F1 (s5_ended Q F1 w1 b (SIf arm0 rest) [] D)).
      change (walk_s Q dt cq (SIf arm0 rest) b F w) with
        (let '(G0,w0) := sub_ dt Q cq false arm0 b F w in
         let '(G1,w1) := sub_ dt Q cq false rest b G0 w0 in (G1, with_alt (Also (fpos w) (fpos w0)) (with_alt (Goto (pred (fpos w0)) (fpos w1)) w1))).
      destruct (@sub_ok0 b F w false arm0 (S k) (S (S k)) Fr O (fun i D0 F0 w0 => Arm i D0 F0 w0)) as [A1 B1].
      destruct (sub_ dt Q cq false arm0 b F w) as [G0 x0]. cbn [fst snd] in A1, B1.
      assert (Rest : forall i D0 F0 w0, frm (S (S k)) F0 -> ok w0 ->
                frm (S (S k + length (h1 :: r1))) (fst (wq rest i D0 F0 w0)) /\ ok (snd (wq rest i D0 F0 w0))).
      { intros i D0 F0 w0 Fr0 O0. apply (IH (S k) i D0 F0 w0 E'); [cbn [length] in Ln |- *; lia|exact Fr0|exact O0]. }
      destruct (@sub_ok0 b G0 x0 false rest (S (S k)) (S (S k + length (h1 :: r1))) A1 B1 Rest) as [A2 B2].
      destruct (sub_ dt Q cq false rest b G0 x0) as [G1 x1]. cbn [fst snd walk_list] in *.
      split; [replace (S (k + length (h0 :: h1 :: r1))) with (S (S k + length (h1 :: r1))) by (cbn [length]; lia); exact A2|apply ended_ok; exact B2]. Qed.

End Walk.

(* ====================== 3. the theorems ====================== *)
Section Main.
Context {TB:Table}.

(** the dispatcher is accepted, whatever the signature and whatever the list of
    candidates, each of the signature of the type with no route that the type does not have *)
Theorem dispatcher_ok : forall (Q:prog) dt root (t:ptype),
  (forall name, In name (ptargets t) -> exists h, target t Q name h) -> frame_ok Q dt false root (resolve_fn (dispatcher t)).
Proof. intros Q dt root t Tg. rewrite (@resolve_dispatcher TB t). set (g := dispatcher t).
  set (nm := FactMaps.nm (sg (fold0 t Q))).
  assert (Args : map fst (params g) = args t) by (cbn [g dispatcher mkFn params]; apply args_eq).
  assert (Okw : let '(w,B,R0) := facts_of Q dt false g in ok t Q w /\ B = AA t /\ R0 = HRet).
  { unfold facts_of. cbv zeta.
    set (w0 := with_C _ (with_C _ (open_blk None false 1 facts0))). set (F0 := new_fr Q g 0 (Some HRet) [fname g] (0,0)).
    assert (O0 : ok t Q w0) by (split; [intros a b []|split; reflexivity]).
    assert (DP : forall l (fz:Rule.frame) w, ok t Q w -> let p := fold_left (fun (Fw:Rule.frame*facts) (p:nat*ty) => let '(fa,wa) := Fw in
                   let '(fb,wb) := s5_declare fa wa 0 (bs (blook wa 0) - 1) (fst p) (s5_early Q fa (body g) (fst p)) in (fr_def fb (fst p), wb)) l (fz,w) in
                 ok t Q (snd p) /\ ffid (fst p) = ffid fz /\ fcall (fst p) = fcall fz /\ fR (fst p) = fR fz /\ fret (fst p) = fret fz /\ fty (fst p) = fty fz).
    { induction l as [|p l IH]; intros fz w O; cbv zeta; [repeat split; try reflexivity; apply O|]. cbn [fold_left]. unfold s5_declare at 2.
      destruct (IH (fr_def (fr_var fz (fst p) (0, bs (blook w 0) - 1)) (fst p))
        (if s5_early Q fz (body g) (fst p) then w else with_C (mkC (vhid fz (fst p)) (bs (blook w 0)) (inl 0) (Some (bs (blook w 0) - 1))) w)) as (A0 & B1 & B2 & B3 & B4 & B5).
      - destruct (s5_early Q fz (body g) (fst p)); exact O.
      - cbv zeta in A0, B1, B2, B3, B4, B5. split; [exact A0|]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|]. split; [exact B4|exact B5]. }
    destruct (DP (params g) F0 w0 O0) as (O1 & P1 & P2 & P3 & P4 & P5). cbv zeta in O1, P1, P2, P3, P4, P5.
    change (declare_params Q g 0 F0 w0) with (fold_left (fun (Fw:Rule.frame*facts) (p:nat*ty) => let '(fa,wa) := Fw in
       let '(fb,wb) := s5_declare fa wa 0 (bs (blook wa 0) - 1) (fst p) (s5_early Q fa (body g) (fst p)) in (fr_def fb (fst p), wb)) (params g) (F0,w0)).
    destruct (fold_left _ (params g) (F0,w0)) as [G0 w1]. cbn [fst snd] in O1, P1, P2, P3, P4, P5.
    assert (Ea : map (fun p:nat*ty => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g)) = AA t).
    { rewrite filter_all. unfold AA, A. rewrite <- Args, map_map. reflexivity. }
    rewrite Ea.
    assert (Kt : forall i pt, 1 <= i -> nth_error (pargs t) (i - 1) = Some pt -> tlookup (params g) (pnum i) = Some pt).
    { intros i pt Li Nt. cbn [g dispatcher mkFn params]. unfold pparams.
      assert (R : forall l s, s <= i -> nth_error l (i - s) = Some pt -> tlookup (combine (map pnum (seq s (length l))) l) (pnum i) = Some pt).
      { induction l as [|x l IH]; intros s Ls Nl; [destruct (i - s); discriminate Nl|]. cbn [length seq map combine tlookup].
        destruct (Nat.eqb_spec (pnum s) (pnum i)) as [E|Ne].
        - apply pnum_inj in E. subst s. rewrite Nat.sub_diag in Nl. exact Nl.
        - assert (s <> i) by (intro Z; apply Ne; rewrite Z; reflexivity). apply IH; [lia|]. replace (i - s) with (S (i - S s)) in Nl by lia. exact Nl. }
      exact (R _ 1 Li Nt). }
    assert (Inf : keeps (params g) (vars (infer Q g)) /\ typed_from t 0 (length (ptargets t)) (vars (infer Q g))).
    { unfold infer. assert (Rb : resolve_body g = pchoice t 0 (ptargets t)).
      { change (resolve_body g) with (body (resolve_fn g)). unfold g. rewrite (@resolve_dispatcher TB t). reflexivity. }
      rewrite Rb. apply (@infer_choice TB t Q (ptargets t) 0 (mkTI (params g) [] [])).
      intros v L. cbn [vars]. destruct (tlookup (params g) v) as [x|] eqn:E; [|reflexivity]. exfalso.
      assert (J : In v (args t)).
      { rewrite <- Args. revert E. generalize (params g) as lp. induction lp as [|[a b] lp IH]; intro E; [discriminate E|]. cbn [tlookup] in E. cbn [map fst].
        destruct (Nat.eqb_spec a v) as [->|]; [left; reflexivity|right; exact (IH E)]. }
      apply in_args in J as (j & Lj & ->). assert (pnum j < pnum (base t 0)) by (apply pnum_lt; unfold base; lia). lia. }
    destruct Inf as [Kp Tf].
    assert (Fr : frm t 1 G0).
    { split; [rewrite P1; reflexivity|]. split; [rewrite P2; reflexivity|]. split; [rewrite P3; reflexivity|]. split; [rewrite P4; reflexivity|].
      split; [|rewrite P5; exact Tf]. intros i pt Li Nt. unfold vtype. rewrite P5. apply Kp, Kt; assumption. }
    assert (Af : forall l w, ok t Q w -> (forall p, In p l -> In p (args t)) ->
        ok t Q (fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in with_E (s3_copy (nodes (snd pa)) (vnodes G0 (fst pa))) w)
                  (A l) w)).
    { induction l as [|p l IH]; intros w O L; [exact O|]. cbn [A map fold_left snd fst]. apply IH; [|intros z I; apply L; right; exact I].
      apply ok_E; [exact O|]. pose proof (L p (or_introl eq_refl)) as Lp. apply (@self_fine TB t Q (par p)); [apply par_shown, Lp|].
      unfold vnodes, vhid. rewrite P1. change (ffid F0) with 0.
      pose proof (img_copy (sg (fold0 t Q)) (nodes (par p)) (nodes (HVar 0 p))) as K.
      rewrite var_fold in K by (apply arg_le, Lp). change (map (FactMaps.nm (sg (fold0 t Q))) (nodes (par p))) with (nodes (par p)) in K. exact K. }
    assert (O2 : ok t Q (fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in with_E (s3_copy (nodes (snd pa)) (vnodes G0 (fst pa))) w)
                  (AA t) w1)).
    { apply Af; [exact O1|]. intros p I. exact I. }
    set (w2 := fold_left _ (AA t) w1) in *.
    destruct (@choice_walk TB t Q dt Tg (ptargets t) 0 0 (map fst (params g)) G0 w2 eq_refl eq_refl Fr O2) as (_ & O3).
    unfold walk_body. change (body g) with (pchoice t 0 (ptargets t)). change (call_f Q dt false (length Q)) with (call_s Q dt st_sig (length Q)) in O3 |- *.
    destruct (walk_list Q dt (call_s Q dt st_sig (length Q)) (walk_s Q dt (call_s Q dt st_sig (length Q))) (pchoice t 0 (ptargets t)) 0 (map fst (params g)) G0 w2) as [G1 w3].
    cbn [snd] in O3. split; [|split; reflexivity].  destruct O3 as (Z1 & Z2 & Z3). split; [exact Z1|split; [exact Z2|exact Z3]]. }
  unfold frame_ok. destruct (facts_of Q dt false g) as [[w B] R0]. destruct Okw as ((E & H & Bd) & -> & ->). split.
  - split; [exact Bd|]. intros h I. rewrite H in I. destruct I.
  - intros _ s u Is Iu D.
    assert (Id : forall z, In z (s11_visible (AA t) HRet) -> nm z = z).
    { intros z Iz. apply visible_iff in Iz as (h & Ih & Vh).
      assert (Hh : h = HStat \/ h = HRet \/ exists p, h = par p).
      { destruct Ih as [<-|Ih]; [left; reflexivity|]. apply in_app_iff in Ih as [Ih|[<-|[]]]; [|right; left; reflexivity].
        unfold AA, A in Ih. rewrite map_map in Ih. apply in_map_iff in Ih as (p & <- & _). right; right. exists p. reflexivity. }
      apply vis_nh in Vh. destruct z as [hz dz gz]. cbn [nh] in Vh. subst hz. unfold nm, FactMaps.nm. cbn [nh nd ng].
      destruct Hh as [->|[->|(p & ->)]]; reflexivity. }
    assert (Map : forall a b, depends (fE_ w ++ seen_edges (AA t) HRet) a b -> depends (G t) (nm a) (nm b)).
    { intros a b K. induction K as [a b K|a|a b c _ I1 _ I2]; [|apply rt_refl|eapply rt_trans; eassumption].
      unfold edge_rel in K. apply in_app_iff in K as [K|K]; [exact (E a b K)|].
      unfold seen_edges in K. apply in_flat_map in K as (h & Ih & K). change (In (a,b) (aux_edges h)) in K.
      destruct (@aux_at _ _ _ K) as (Pa & Pb & _).
      assert (Fx : sg (fold0 t Q) h = h).
      { destruct Ih as [<-|Ih]; [reflexivity|]. apply in_app_iff in Ih as [Ih|[<-|[]]]; [|reflexivity].
        unfold AA, A in Ih. rewrite map_map in Ih. apply in_map_iff in Ih as (p & <- & _). reflexivity. }
      replace (nm a) with a by (destruct a as [ha da ga]; cbn in Pa; subst ha; change (nm (mkN h da ga)) with (mkN (sg (fold0 t Q) h) da ga); rewrite Fx; reflexivity).
      replace (nm b) with b by (destruct b as [hb db gb]; cbn in Pb; subst hb; change (nm (mkN h db gb)) with (mkN (sg (fold0 t Q) h) db gb); rewrite Fx; reflexivity).
      apply rt_step. unfold edge_rel, G, seen_edges. apply in_app_iff. left. apply in_flat_map. exists h. split; [exact Ih|exact K]. }
    apply Map in D. rewrite (Id s Is), (Id u Iu) in D. exact D. Qed.

(* ---------- the programme ---------- *)
Lemma find_app : forall (P Q:prog) n, find_fn (P ++ Q) n = match find_fn P n with Some g => Some g | None => find_fn Q n end.
Proof. intros P Q n. unfold find_fn. induction P as [|a P IH]; [reflexivity|]. cbn [app find]. destruct (Nat.eqb (fname a) n); [reflexivity|exact IH]. Qed.
Lemma find_res : forall (Q:prog) n, find_fn (res_prog Q) n = option_map resolve_fn (find_fn Q n).
Proof. intros Q n. unfold find_fn, res_prog. induction Q as [|a Q IH]; [reflexivity|]. cbn [map find]. change (fname (resolve_fn a)) with (fname a).
  destruct (Nat.eqb (fname a) n); [reflexivity|exact IH]. Qed.

Variables (P:prog) (D:list ptype) (entry:nat).
Abbreviation L := (res_prog (lower P D)).
(** what is asked of the programme's own bodies *)
Definition own_accepted (dt:nat -> bool) : Prop := forall n, In n (reachable L entry) ->
  match find_fn P n with
  | Some g => frame_ok L dt false (Nat.eqb n entry) (resolve_fn g)
  | None => find_fn (map dispatcher D) n <> None end.
(** what is asked of the pointer types: nothing is judged here, signatures are compared *)
Definition types_ok : Prop := forall t, In t D -> 
  forall name, In name (ptargets t) -> exists h, target t L name h.
Lemma lowered_accepted : forall dt, own_accepted dt -> types_ok -> check_module (lower P D) dt entry = None.
Proof. intros dt O T. apply check_module_spec. intros n I. specialize (O n I).
  rewrite find_res. unfold lower at 1. rewrite find_app. destruct (find_fn P n) as [g|]; [exact O|].
  destruct (find_fn (map dispatcher D) n) as [g|] eqn:E; [|congruence]. cbn [option_map]. unfold find_fn in E. apply find_some in E as [E _].
  apply in_map_iff in E as (t & <- & It). apply dispatcher_ok, (T t It). Qed.
Theorem indirect_soundness_own : wf (lower P D) entry = true -> own_accepted no_dtor -> types_ok -> ~ Unsafe (lower P D) entry.
Proof. intros W O T. apply soundness; [exact W|exact (lowered_accepted O T)]. Qed.
End Main.

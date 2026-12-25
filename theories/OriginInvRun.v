(** OriginInvRun.v -- the invariant by origins along the whole instrumented run of a well-formed programme, calls walked through ([run_ok]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Sem Rule Wf OriginGhost OriginInvEdges OriginInv OriginInvPlaces OriginInvSteps RunKinds GhostErasure RunEdges.
From Staccato Require Resolve.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition keys {A} (l:list (nat*A)) := map fst l.
Definition dns (e:env) := map dn (decl e).
(** the names in force are declared ones, once each; what a declaration hid was nothing *)
Record Sc (Pm:list nat) (e:env) : Prop := {
  sc_keys : forall v, In v (keys (ev e)) \/ In v (keys (eo e)) -> In v (dns e) \/ In v Pm;
  sc_ev : NoDup (keys (ev e));
  sc_eo : NoDup (keys (eo e));
  sc_hid : forall d, In d (decl e) -> dsv d = None /\ dso d = None }.
Definition ahead (Pm:list nat) (e:env) (D:list nat) : Prop := forall v, In v D -> ~ In v (dns e) /\ ~ In v Pm.
(** [e'] comes after [e]: the declarations added are among [D] *)
Definition after (Pm D:list nat) (e e':env) : Prop := Sc Pm e' /\ exists l, decl e' = decl e ++ l /\ incl (map dn l) D.
Lemma after_refl : forall Pm D e, Sc Pm e -> after Pm D e e.
Proof. intros Pm D e H. split; [exact H|]. exists []. rewrite app_nil_r. split; [reflexivity|intros x []]. Qed.

(* ---------- a statement that only assigns ---------- *)
Definition vle (e e':env) : Prop :=
  eo e' = eo e /\ decl e' = decl e /\ (NoDup (keys (ev e)) -> NoDup (keys (ev e'))) /\
  (forall v, In v (keys (ev e')) -> In v (keys (ev e)) \/ in_force e v = true).
Lemma vle_refl : forall e, vle e e. Proof. intro e. repeat split; auto. Qed.
Lemma vle_trans : forall a b c, vle a b -> vle b c -> vle a c.
Proof. intros a b c (A1 & A2 & A3 & A4) (B1 & B2 & B3 & B4). split; [congruence|]. split; [congruence|]. split; [auto|].
  intros v H. destruct (B4 v H) as [K|K]; [exact (A4 v K)|]. unfold in_force, in_decl in K. rewrite A2, A1 in K.
  apply orb_prop in K as [K|K]; [apply orb_prop in K as [K|K]|].
  - right. unfold in_force, in_decl. rewrite K. reflexivity.
  - destruct (alook (ev b) v) as [x|] eqn:Q; [|discriminate]. apply alook_In in Q. apply (in_map fst) in Q. exact (A4 v Q).
  - right. unfold in_force. rewrite K, orb_true_r. reflexivity. Qed.
Lemma vle_set : forall e v x, in_force e v = true -> vle e (env_set e v x).
Proof. intros e v x F. split; [reflexivity|]. split; [reflexivity|]. cbn [env_set ev]. split; [apply nodup_aset|].
  intros u H. apply in_keys_aset in H as [->|H]; auto. Qed.
Lemma vle_define : forall e v x s e' s', define e v x s = (Some e', s') -> vle e e'.
Proof. intros e v x s e' s' H. unfold define in H. destruct (in_force e v) eqn:F; [|discriminate H]. unfold mret in H. injection H as <- <-. apply vle_set, F. Qed.
Lemma vle_dead : forall e w x (b:bool), alook (ev e) w = Some x -> vle e (if b then mkEnv7 (aset (ev e) w VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e) else e).
Proof. intros e w x [|] H; [exact (vle_set e w VDead (bound_force _ _ H))|apply vle_refl]. Qed.
Lemma vle_rdt : forall e w tk s xe s', rdt e w tk s = (Some xe, s') -> vle e (snd xe).
Proof. intros e w tk s xe s' H. unfold rdt in H. destruct (alook (ev e) w) as [x|] eqn:Hw; [|discriminate H]. destruct x as [|k l lam f]; [discriminate H|].
  unfold mbind, tick, add_use, mmod, mret in H. cbn beta iota zeta in H. injection H as <- _. cbn [snd]. exact (vle_dead _ _ _ Hw). Qed.
Lemma vle_rdrets : forall vs i e s ys s', rdrets e i vs s = (Some ys, s') -> vle e (snd ys).
Proof. induction vs as [|w r IH]; intros i e s ys s' H; cbn [rdrets] in H.
  - unfold mret in H. injection H as <- _. apply vle_refl.
  - unfold mbind at 1 in H. destruct (rdt e w (tkind (ret_ty (ert e) i)) s) as [[xe|] s1] eqn:R; [|discriminate H].
    unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
    exact (vle_trans (vle_rdt _ _ _ _ R) (IH _ _ _ _ _ R2)). Qed.
Lemma vle_after : forall Pm D e e', Sc Pm e -> vle e e' -> after Pm D e e'.
Proof. intros Pm D e e' S (A1 & A2 & A3 & A4). split.
  - constructor.
    + intros v H. unfold dns. rewrite A2. rewrite A1 in H. destruct H as [H|H]; [|exact (sc_keys S v (or_intror H))].
      destruct (A4 v H) as [K|K]; [exact (sc_keys S v (or_introl K))|]. unfold in_force, in_decl in K.
      apply orb_prop in K as [K|K]; [apply orb_prop in K as [K|K]|].
      * apply existsb_dn in K as (d & Id & <-). left. apply in_map, Id.
      * destruct (alook (ev e) v) eqn:Q; [|discriminate]. apply alook_In in Q. apply (in_map fst) in Q. exact (sc_keys S v (or_introl Q)).
      * destruct (alook (eo e) v) eqn:Q; [|discriminate]. apply alook_In in Q. apply (in_map fst) in Q. exact (sc_keys S v (or_intror Q)).
    + exact (A3 (sc_ev S)).
    + rewrite A1. exact (sc_eo S).
    + rewrite A2. exact (sc_hid S).
  - exists []. rewrite app_nil_r. split; [exact A2|intros x []]. Qed.

Lemma fresh_of : forall Pm e v, Sc Pm e -> ~ In v (dns e) /\ ~ In v Pm -> alook (ev e) v = None /\ alook (eo e) v = None.
Proof. intros Pm e v S (N & Np). split.
  - destruct (alook (ev e) v) eqn:Q; [|reflexivity]. apply alook_In, (in_map fst) in Q. destruct (sc_keys S v (or_introl Q)); contradiction.
  - destruct (alook (eo e) v) eqn:Q; [|reflexivity]. apply alook_In, (in_map fst) in Q. destruct (sc_keys S v (or_intror Q)); contradiction. Qed.

Lemma leaf_after : forall P I rt Pm x e s e' s', leaf x = true -> wf_stmt P I rt x = true -> exec_s P 1 x e s = (Some e', s') ->
  Sc Pm e -> ahead Pm e (Resolve.dnums x) -> after Pm (Resolve.dnums x) e e'.
Proof.
  intros P I rt Pm x e s e' s' L W H S A.
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    try discriminate L; cbn [wf_stmt] in W; try discriminate W; cbn [exec_s] in H.
  - (* SObj *)
    unfold mbind in H. destruct (mkobj true t s) as [[i|] s1]; [|discriminate H]. unfold mret in H. injection H as <- _.
    assert (N : ~ In v (dns e) /\ ~ In v Pm) by (apply A; left; reflexivity). destruct (fresh_of v S N) as (Fv & Fo).
    split.
    + constructor; unfold decl_obj, dns; cbn [ev eo decl]; rewrite ?(adel_none _ _ Fv), ?map_app; cbn [map hidden_of dn].
      * intros u [K|K].
        -- destruct (sc_keys S u (or_introl K)); [left; apply in_app_iff; auto|right; assumption].
        -- apply in_keys_aset in K as [->|K]; [left; apply in_app_iff; right; left; reflexivity|].
           destruct (sc_keys S u (or_intror K)); [left; apply in_app_iff; auto|right; assumption].
      * exact (sc_ev S).
      * apply nodup_aset, (sc_eo S).
      * intros d K. apply in_app_iff in K as [K|[<-|[]]]; [exact (sc_hid S d K)|]. unfold hidden_of. cbn [dsv dso]. auto.
    + exists [hidden_of e v]. split; [reflexivity|]. intros u [<-|[]]. left. reflexivity.
  - unfold mbind in H. destruct (res e pl s) as [[r|] s1]; [|discriminate H]. unfold tick, add_write, mmod, mret in H. cbn beta iota zeta in H.
    injection H as <- _. apply after_refl, S.
  - unfold mbind in H. destruct (res e pl s) as [[r|] s1]; [|discriminate H]. unfold mret in H. injection H as <- _. apply after_refl, S.
  - (* SRef *)
    unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s1]; [|discriminate H].
    unfold mbind at 1 in H. destruct (getobj (fst (fst (fst r))) s1) as [[ob|] s2]; [|discriminate H].
    destruct (negb (alive ob)); [discriminate H|]. unfold mbind at 1 in H.
    match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[lam|] s3]; [|discriminate H] end.
    apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - (* SCopy *)
    unfold mbind in H. destruct (rdt e w (vtk e v) s) as [[xe|] s1] eqn:R; [|discriminate H].
    apply vle_after; [exact S|]. exact (vle_trans (vle_rdt _ _ _ _ R) (vle_define _ _ _ _ H)).
  - (* SLoad *)
    unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s1]; [|discriminate H].
    unfold mbind at 1 in H. destruct (getobj (fst (fst (fst r))) s1) as [[ob|] s2]; [|discriminate H].
    destruct (negb (alive ob)); [discriminate H|]. destruct (plook (cells ob) (snd (fst (fst r)))) as [[|k0 l lam f]|]; try discriminate H.
    unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1 in H.
    match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[cell'|] s4]; [|discriminate H] end.
    apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - (* SStore *)
    unfold mbind at 1 in H. destruct (rdt e w (ptk e pl) s) as [[xe|] s1] eqn:R; [|discriminate H].
    unfold mbind at 1 in H. destruct (res (snd xe) pl s1) as [[r|] s2]; [|discriminate H].
    unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_write, mmod in H. cbn beta iota zeta in H. unfold mbind in H.
    match type of H with context [store_cell ?i ?k ?y ?g ?st] => destruct (store_cell i k y g st) as [[u|] s3]; [|discriminate H] end.
    unfold mret in H. injection H as <- _. apply vle_after; [exact S|exact (vle_rdt _ _ _ _ R)].
  - (* SGst *)
    unfold mbind at 1 in H. destruct (rdt e w (tkind (Some global_ty)) s) as [[xe|] s1] eqn:R; [|discriminate H].
    unfold mbind at 1, mget in H. unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_write, mmod in H. cbn beta iota zeta in H. unfold mbind in H.
    match type of H with context [store_cell ?i ?k ?y ?g ?st] => destruct (store_cell i k y g st) as [[u|] s3]; [|discriminate H] end.
    unfold mret in H. injection H as <- _. apply vle_after; [exact S|exact (vle_rdt _ _ _ _ R)].
  - (* SGld *)
    unfold mbind, mget, getobj in H. destruct (alook (objt s) (gid s)) as [ob|]; [|discriminate H]. destruct (negb (alive ob)); [discriminate H|].
    destruct (plook (cells ob) []) as [[|k0 l lam f]|]; try discriminate H. apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - unfold mbind, mget in H. apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - (* SUnm *)
    unfold mbind at 1 in H. destruct (rd e w false s) as [[[y e1]|] s1] eqn:R; [|discriminate H]. apply rd_spec_ in R as (_ & _ & -> & _).
    unfold mbind in H. cbn [fst snd] in H. made H. unfold freshM in H. apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - unfold mbind in H. made H. destruct (mkobj false (raw_new n n0) (set_ch s c0)) as [[i|] s1]; [|discriminate H]. apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - (* SMng *)
    destruct (alook (ev e) r) as [[|k0 l lam f]|]; try discriminate H.
    unfold mbind at 1 in H. destruct (getobj (fst (vloc (VRef k0 l lam f))) s) as [[ob|] s1]; [|discriminate H].
    unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u|] s2]; [|discriminate H] end.
    unfold mbind at 1, mget in H. unfold mbind at 1 in H.
    match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[uv|] sv]; [|discriminate H] end.
    unfold mbind at 1 in H. destruct (bump_mng (fst (vloc (VRef k0 l lam f))) sv) as [[u1|] s3]; [|discriminate H].
    unfold mbind at 1, freshM in H. unfold mbind at 1 in H.
    match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[lm|] s4]; [|discriminate H] end.
    apply vle_after; [exact S|exact (vle_define _ _ _ _ H)].
  - (* SAcc *)
    unfold mbind in H. destruct (res e pl s) as [[r|] s1]; [|discriminate H].
    destruct md; unfold tick, add_write, mmod, mret in H; cbn beta iota zeta in H; injection H as <- _; apply after_refl, S.
  - (* SRet *)
    unfold mbind in H. destruct (rdrets e 0 vs s) as [[ye|] s1] eqn:R; [|discriminate H]. unfold mret in H. injection H as <- _.
    apply vle_after; [exact S|]. refine (vle_trans (vle_rdrets _ _ _ _ R) _). repeat split; auto.
  - (* SRSet *)
    unfold mbind at 1 in H. match type of H with context [raw_loc_ ?a ?b ?c ?d s] => destruct (raw_loc_ a b c d s) as [[lc|] s0]; [|discriminate H] end.
    unfold mbind at 1 in H. match type of H with context [getobj ?i s0] => destruct (getobj i s0) as [[ob|] s1]; [|discriminate H] end.
    match type of H with (if ?c then _ else _) _ = _ => destruct c end; [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
    unfold mret in H. injection H as <- _. apply after_refl, S.
  - (* SRPut *)
    unfold mbind at 1 in H. match type of H with context [raw_loc_ ?a ?b ?c ?d s] => destruct (raw_loc_ a b c d s) as [[lc|] s0]; [|discriminate H] end.
    unfold mbind at 1 in H. match type of H with context [rdt ?a ?b ?c s0] => destruct (rdt a b c s0) as [[xe|] s1] eqn:R; [|discriminate H] end.
    apply vle_after; [exact S|]. refine (vle_trans (vle_rdt _ _ _ _ R) _).
    repeat (match type of H with
            | mbind ?m ?k ?st = _ => unfold mbind at 1 in H; destruct (m st) as [[?x|] ?s'] ; [|discriminate H]
            | (if ?c then _ else _) ?st = _ => destruct c
            | mabort ?st = _ => discriminate H
            end).
    + unfold mret in H. injection H as <- _. repeat split; auto.
  - (* SRTake *)
    repeat (match type of H with
            | mbind ?m ?k ?st = _ => unfold mbind at 1 in H; destruct (m st) as [[?x|] ?s'] ; [|discriminate H]
            | (if ?c then _ else _) ?st = _ => destruct c
            | mabort ?st = _ => discriminate H
            | (match ?y with _ => _ end) ?st = _ => destruct y
            end); (apply vle_after; [exact S|exact (vle_define _ _ _ _ H)]).
  - (* SKill *)
    destruct (alook (ev e) v) as [y|] eqn:Q; unfold mret in H; injection H as <- _; [|apply after_refl, S].
    apply vle_after; [exact S|exact (vle_set e v VDead (bound_force _ _ Q))].
  - (* SDecl *)
    unfold mret in H. injection H as <- _. assert (N : ~ In v (dns e) /\ ~ In v Pm) by (apply A; left; reflexivity). destruct (fresh_of v S N) as (Fv & Fo).
    split.
    + constructor; unfold decl_var, dns; cbn [ev eo decl]; rewrite ?(adel_none _ _ Fv), ?(adel_none _ _ Fo), ?map_app.
      * intros u K. destruct (sc_keys S u K); [left; apply in_app_iff; auto|right; assumption].
      * exact (sc_ev S).
      * exact (sc_eo S).
      * intros d K. apply in_app_iff in K as [K|[<-|[]]]; [exact (sc_hid S d K)|]. unfold hidden_of. cbn [dsv dso]. auto.
    + exists [hidden_of e v]. split; [reflexivity|]. intros u [<-|[]]. left. reflexivity.
  - (* SExit *)
    destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- _. destruct (after_refl [] S) as (S1 & l1 & D1 & I1). split; [destruct S; constructor; assumption|]. exists l1. split; [exact D1|exact I1]. Qed.

(* ---------- the end of a scope ---------- *)
Lemma keys_adel : forall (A:Type) (l:list (nat*A)) k v, NoDup (keys l) -> In v (keys (adel l k)) -> In v (keys l) /\ v <> k.
Proof. induction l as [|[a z] r IH]; intros k v N H; cbn [adel] in H; [destruct H|]. unfold keys in *. cbn [map fst] in *. inversion N as [|? ? Na Nr]; subst.
  destruct (Nat.eqb_spec a k) as [->|M].
  - split; [right; exact H|]. intros ->. contradiction.
  - cbn [map fst] in H. destruct H as [<-|H]; [split; [left; reflexivity|exact M]|]. destruct (IH k v Nr H). split; [right; assumption|assumption]. Qed.
Lemma unbind_step : forall e d, dsv d = None -> dso d = None -> NoDup (keys (ev e)) -> NoDup (keys (eo e)) ->
  NoDup (keys (ev (unbind e d))) /\ NoDup (keys (eo (unbind e d))) /\ decl (unbind e d) = decl e /\
  (forall v, In v (keys (ev (unbind e d))) -> In v (keys (ev e)) /\ v <> dn d) /\
  (forall v, In v (keys (eo (unbind e d))) -> In v (keys (eo e)) /\ v <> dn d).
Proof. intros e d Sv So Nv No. unfold unbind. cbn [ev eo decl]. rewrite Sv, So. cbn [restore].
  split; [apply nodup_adel, Nv|]. split; [apply nodup_adel, No|]. split; [reflexivity|].
  split; intros v H; apply keys_adel in H; auto. Qed.
Lemma kill_scope : forall ents e s e' s', (forall d, In d ents -> dsv d = None /\ dso d = None) -> NoDup (keys (ev e)) -> NoDup (keys (eo e)) ->
  mfold (fun d e => match alook (eo e) (dn d) with
                    | Some oid => _ <- kill oid ;; mret (unbind e d)
                    | None => mret (unbind e d) end) ents e s = (Some e', s') ->
  NoDup (keys (ev e')) /\ NoDup (keys (eo e')) /\ decl e' = decl e /\
  (forall v, In v (keys (ev e')) -> In v (keys (ev e)) /\ ~ In v (map dn ents)) /\
  (forall v, In v (keys (eo e')) -> In v (keys (eo e)) /\ ~ In v (map dn ents)).
Proof. induction ents as [|d r IH]; intros e s e' s' H Nv No K; cbn [mfold] in K.
  - unfold mret in K. injection K as <- <-. repeat split; auto.
  - destruct (H d (or_introl eq_refl)) as (Sv & So). destruct (unbind_step e _ Sv So Nv No) as (Nv' & No' & Dq & Kv & Ko).
    assert (K' : exists s1, mfold (fun d e => match alook (eo e) (dn d) with Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) r (unbind e d) s1 = (Some e', s')).
    { unfold mbind at 1 in K. destruct (alook (eo e) (dn d)) as [oid|].
      - unfold mbind at 1 in K. destruct (kill oid s) as [[u|] s1]; [|discriminate K]. unfold mret at 1 in K. eauto.
      - unfold mret at 1 in K. eauto. }
    destruct K' as (s1 & K'). destruct (IH _ _ _ _ (fun d0 I0 => H d0 (or_intror I0)) Nv' No' K') as (A & B & C & D & F).
    split; [exact A|]. split; [exact B|]. split; [congruence|].
    split; intros v Iv; [destruct (D v Iv) as (I1 & N1); destruct (Kv v I1) as (I2 & N2)|destruct (F v Iv) as (I1 & N1); destruct (Ko v I1) as (I2 & N2)];
      (split; [exact I2|]); cbn [map]; intros [Q|Q]; auto. Qed.
Lemma end_scope : forall Pm D e e1 n0 s e' s', Sc Pm e -> after Pm D e e1 -> n0 = length (decl e) -> kill_decl e1 n0 s = (Some e', s') ->
  Sc Pm e' /\ decl e' = decl e.
Proof. intros Pm D e e1 n0 s e' s' S (S1 & l & Dq & _) -> H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?ff ?x e1 s] => destruct (mfold ff x e1 s) as [[e2|] s1] eqn:Fo; [|discriminate H] end.
  unfold mret in H. injection H as <- _.
  assert (Sk : skipn (length (decl e)) (decl e1) = l). { rewrite Dq, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Sk in Fo.
  assert (Hd : forall d, In d (rev l) -> dsv d = None /\ dso d = None).
  { intros d K. apply (sc_hid S1). rewrite Dq. apply in_app_iff. right. apply in_rev. exact K. }
  destruct (kill_scope _ _ _ Hd (sc_ev S1) (sc_eo S1) Fo) as (A & B & C & F & G).
  assert (Fn : firstn (length (decl e)) (decl e2) = decl e). { rewrite C, Dq, firstn_app, firstn_all, Nat.sub_diag. cbn. apply app_nil_r. }
  split; [|cbn [decl]; exact Fn]. constructor; unfold dns; cbn [ev eo decl]; rewrite ?Fn; auto.
  - intros v K.
    assert (Q : (In v (dns e1) \/ In v Pm) /\ ~ In v (map dn (rev l))).
    { destruct K as [K|K]; [destruct (F v K) as (K1 & N1); split; [exact (sc_keys S1 v (or_introl K1))|exact N1]
                          |destruct (G v K) as (K1 & N1); split; [exact (sc_keys S1 v (or_intror K1))|exact N1]]. }
    destruct Q as ([Q|Q] & N1); [|right; exact Q]. left. unfold dns in Q. rewrite Dq, map_app in Q. apply in_app_iff in Q as [Q|Q]; [exact Q|].
    destruct N1. rewrite map_rev. apply in_rev. rewrite rev_involutive. exact Q.
  - exact (sc_hid S). Qed.

(* ---------- the fresh names of a frame ---------- *)
Lemma fn_names : forall g, NoDup (map fst (params (resolve_fn g))) /\ NoDup (Resolve.dnums (SBlk (body (resolve_fn g))))
  /\ (forall v, In v (Resolve.dnums (SBlk (body (resolve_fn g)))) -> ~ In v (map fst (params (resolve_fn g)))).
Proof. intro g. rewrite Resolve.dnums_blk. unfold Resolve.dnl. destruct (Resolve.resolve_facts g) as (rout & rc & _ & Eo & _ & Rp & Np & _ & Rb & Nd & _).
  change (body (resolve_fn g)) with (resolve_body g). change (params (resolve_fn g)) with (rparams g). rewrite Eo.
  unfold Resolve.dnl in Rb, Nd. split; [exact Np|]. split; [exact Nd|]. intros v Hb Hp.
  destruct (Rp v Hp) as (u & k & A & B & C & _). destruct (Rb v Hb) as (u' & k' & A' & B' & C' & _).
  destruct (Resolve.bnum_inj (bstride g) u k u' k' A A' ltac:(congruence)) as [<- <-]. lia. Qed.

(* ---------- the run changes no number of an object downwards ---------- *)
Definition nm {A} (m:M A) : Prop := forall s r s', m s = (r, s') -> nid s <= nid s'.
Lemma nm_ret : forall A (x:A), nm (mret x). Proof. intros A x s r s' H. injection H as _ <-. lia. Qed.
Lemma nm_abort : forall A, nm (@mabort A). Proof. intros A s r s' H. injection H as _ <-. lia. Qed.
Lemma nm_bind : forall A B (m:M A) (k:A -> M B), nm m -> (forall x, nm (k x)) -> nm (mbind m k).
Proof. intros A B m k Hm Hk s r s' H. unfold mbind in H. destruct (m s) as [[x|] s1] eqn:Q.
  - pose proof (Hm _ _ _ Q). pose proof (Hk _ _ _ _ H). lia.
  - injection H as _ <-. exact (Hm _ _ _ Q). Qed.
End WithTable.
Section WithTable.
Context {TB:Table}.
Lemma nm_tick : nm tick. Proof. intros s r s' H. unfold tick in H. injection H as _ <-. cbn [nid]. lia. Qed.
Lemma nm_mmod : forall f, (forall s, nid s <= nid (f s)) -> nm (mmod f).
Proof. intros f Hf s r s' H. unfold mmod in H. injection H as _ <-. apply Hf. Qed.
Lemma nm_add_write : forall a b c d, nm (add_write a b c d). Proof. intros. apply nm_mmod. intro. cbn [nid]. lia. Qed.
Lemma nm_add_use : forall a b c, nm (add_use a b c). Proof. intros. apply nm_mmod. intro. cbn [nid]. lia. Qed.
Lemma nm_set_prem : nm set_prem. Proof. apply nm_mmod. intro. cbn [nid]. lia. Qed.
Lemma nm_mget : nm mget. Proof. intros s r s' H. unfold mget in H. injection H as _ <-. lia. Qed.
Lemma nm_getobj : forall i, nm (getobj i).
Proof. intros i s r s' H. unfold getobj in H. destruct (alook (objt s) i); injection H as _ <-; lia. Qed.
Lemma nm_modobj : forall i f, nm (modobj i f).
Proof. intros i f s r s' H. unfold modobj in H. destruct (alook (objt s) i); injection H as _ <-; cbn [nid]; lia. Qed.
Lemma nm_mkobj : forall b t, nm (mkobj b t). Proof. intros b t s r s' H. unfold mkobj in H. injection H as _ <-. cbn [nid]. lia. Qed.
Lemma nm_freshM : nm freshM. Proof. intros s r s' H. unfold freshM in H. injection H as _ <-. cbn [nid]. lia. Qed.
Lemma nm_choose : forall n, nm (choose n). Proof. intros n s r s' H. unfold choose in H. destruct (ch s); injection H as _ <-; cbn [nid]; lia. Qed.
Lemma nm_any_place : forall l, nm (any_place l). Proof. intros l s r s' H. made H. injection H as _ <-. cbn [nid set_ch]. lia. Qed.
Lemma nm_choose_any : nm choose_any. Proof. intros s r s' H. made H. injection H as _ <-. cbn [nid set_ch]. lia. Qed.
Lemma nm_deadderef : forall A, nm (@deadderef A). Proof. intros A s r s' H. unfold deadderef in H. injection H as _ <-. cbn [nid]. lia. Qed.
Lemma nm_newlease : forall l f, nm (newlease l f).
Proof. intros l f. unfold newlease. apply nm_bind; [apply nm_tick|]. intros b s r s' H. injection H as _ <-. cbn [nid]. lia. Qed.
End WithTable.
Ltac nms := repeat first
  [ apply nm_any_place | apply nm_choose_any | apply nm_ret | apply nm_abort | apply nm_tick | apply nm_add_write | apply nm_add_use | apply nm_set_prem | apply nm_mget
  | apply nm_getobj | apply nm_modobj | apply nm_mkobj | apply nm_freshM | apply nm_choose | apply nm_deadderef | apply nm_newlease
  | (apply nm_bind; [|intro]) | assumption
  | match goal with |- nm (match ?y with _ => _ end) => destruct y end ].
Section WithTable.
Context {TB:Table}.
Lemma nm_rd : forall e v b, nm (rd e v b). Proof. intros. unfold rd. nms. Qed.
Lemma nm_rdt : forall e v t, nm (rdt e v t). Proof. intros. unfold rdt. nms. Qed.
Lemma nm_define : forall e v x, nm (define e v x). Proof. intros. unfold define. nms. Qed.
Lemma nm_thru : forall q p, nm (thru q p). Proof. intros. unfold thru. nms. Qed.
Lemma nm_elems : forall p, nm (elems p).
Proof. induction p as [|f r IH]; cbn [elems]; nms. Qed.
Lemma nm_elems_pl : forall pl, nm (elems_pl pl).
Proof. induction pl as [o p|v p|c IH p]; cbn [elems_pl]; nms; apply nm_elems. Qed.
Lemma nm_res_old : forall e pl, nm (res_old e pl).
Proof. intros e. induction pl as [o p|v p|c IH p]; cbn [res_old]; nms; first [apply nm_rd|apply nm_thru]. Qed.
Lemma nm_res : forall e pl, nm (res e pl).
Proof. intros. unfold res. apply nm_bind; [apply nm_elems_pl|intro; apply nm_res_old]. Qed.
Lemma nm_rdrets : forall vs i e, nm (rdrets e i vs).
Proof. induction vs as [|w r IH]; intros i e; cbn [rdrets]; [apply nm_ret|]. apply nm_bind; [apply nm_rdt|intro]. apply nm_bind; [apply IH|intro]. apply nm_ret. Qed.
Lemma nm_leaf : forall P x e, leaf x = true -> nm (exec_s P 1 x e).
Proof. intros P x e L. destruct x; try discriminate L; cbn [exec_s];
  unfold store_cell, del_cell, bump_mng, kill, raw_loc_;
  repeat (nms; first [apply nm_elems_pl|apply nm_elems|apply nm_res_old|apply nm_res|apply nm_rdrets|apply nm_rd|apply nm_rdt|apply nm_define|apply nm_thru|idtac]); nms. Qed.
Lemma nm_kills : forall (l:list (nat*nat)) u, nm (mfold (fun po (_:unit) => kill (snd po)) l u).
Proof. induction l as [|a r IH]; intro u; cbn [mfold]; [apply nm_ret|]. apply nm_bind; [unfold kill; apply nm_modobj|intro; apply IH]. Qed.
Lemma nm_unbinds : forall (l:list dent) (e0:env), nm (mfold (fun d e => match alook (eo e) (dn d) with
    | Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) l e0).
Proof. induction l as [|d r IH]; intro e0; cbn [mfold]; [apply nm_ret|]. apply nm_bind; [|intro; apply IH].
  destruct (alook (eo e0) (dn d)); [|apply nm_ret]. apply nm_bind; [unfold kill; apply nm_modobj|intro; apply nm_ret]. Qed.
Lemma nm_kill_decl : forall e n, nm (kill_decl e n).
Proof. intros e n. unfold kill_decl. apply nm_bind; [apply nm_unbinds|intro; apply nm_ret]. Qed.

(* ---------- what a run leaves as it was: the older tokens, their slots, the slots of the older objects ---------- *)
Definition gpast (b:nat) (g g':ghost) : Prop :=
  gn g <= gn g' /\ (forall i, i <= gn g -> alook (gt g') i = alook (gt g) i /\ alook (gl g') i = alook (gl g) i)
  /\ (forall o, o <= b -> alook (ga g') o = alook (ga g) o).
Lemma gpast_refl : forall b g, gpast b g g. Proof. intros. repeat split; auto. Qed.
Lemma gpast_trans : forall b b' a c d, b <= b' -> gpast b a c -> gpast b' c d -> gpast b a d.
Proof. intros b b' a c d L (A1 & A2 & A3) (B1 & B2 & B3). split; [lia|]. split.
  - intros i Li. destruct (A2 i Li) as (X & Y). destruct (B2 i ltac:(lia)) as (Z & W). split; congruence.
  - intros o Lo. rewrite B3 by lia. apply A3, Lo. Qed.
Lemma gext_past : forall b g g', gext g g' -> gpast b g g'.
Proof. intros b g g' (A & B & C). split; [exact A|]. split; [exact C|]. intros o _. rewrite B. reflexivity. Qed.
#[global] Arguments gext_past b {g g'}.
(** the parts of the ghost that are neither the tokens nor the slots *)
Definition gsame (g g':ghost) : Prop := gn g' = gn g /\ gt g' = gt g /\ gl g' = gl g /\ ga g' = ga g.
Lemma gsame_ext : forall g g', gsame g g' -> gext g g'.
Proof. intros g g' (A & B & C & D). split; [lia|]. split; [exact D|]. intros i _. rewrite B, C. auto. Qed.
#[global] Arguments gsame_ext {g g'}.
Lemma gsame_setv : forall g v t, gsame g (setv v t g). Proof. repeat split. Qed.
Lemma gsame_setr : forall g t, gsame g (setr t g). Proof. repeat split. Qed.
Lemma newtok_ext : forall sig via x c w g g1 i, new_tok sig via x c w g = (g1,i) -> gext g g1 /\ i = S (gn g) /\ gn g1 = i /\ gl g1 = gl g.
Proof. intros sig via x c w g g1 i H. unfold new_tok in H. injection H as <- <-. cbn [gn gl]. split; [|auto].
  split; [cbn [gn]; lia|]. split; [reflexivity|]. intros j Lj. cbn [gt gl]. rewrite alook_aset_. destruct (Nat.eqb_spec (S (gn g)) j); [lia|auto]. Qed.
#[global] Arguments newtok_ext {sig via x c w g g1 i}.
Lemma setl_ext : forall g g1 i a, gext g g1 -> gn g < i -> gext g (setl i a g1).
Proof. intros g g1 i a (A & B & C) L. split; [exact A|]. split; [exact B|]. intros j Lj. destruct (C j Lj) as (X & Y).
  split; [exact X|]. cbn [setl gl]. rewrite alook_aset_. destruct (Nat.eqb_spec i j); [lia|exact Y]. Qed.
#[global] Arguments setl_ext {g g1 i a}.
Lemma own_ext : forall sig via x c w g g1 i a, new_tok sig via x c w g = (g1,i) -> gext g (setl i a g1).
Proof. intros sig via x c w g g1 i a H. destruct (newtok_ext H) as (X & Q & _). apply setl_ext; [exact X|lia]. Qed.
#[global] Arguments own_ext {sig via x c w g g1 i} a.
Lemma pass_ext : forall g t from to sig c g' t', pass g t from to sig c = (g',t') -> gext g g'.
Proof. intros g t from to sig c g' t' H. unfold pass in H. destruct (is_dec from to).
  - destruct (new_tok sig (gtok g t) (xto to) c (fun _ => torig_of g t) g) as [g1 i] eqn:N. injection H as <- _. exact (proj1 (newtok_ext N)).
  - injection H as <- _. apply gext_refl. Qed.
#[global] Arguments pass_ext {g t from to sig c g' t'}.
Lemma new_own_ext : forall w x c g g1 j, new_own w x c g = (g1, j) -> gext g g1.
Proof. intros w x c g g1 j H. unfold new_own in H. destruct (new_tok (alpha_w g w) [] x c OW g) as [g2 i] eqn:N. injection H as <- _. exact (own_ext _ N). Qed.
Lemma load_ext : forall g w bk o q c g' t, load_cell g w bk o q c = (g',t) -> gext g g'.
Proof. intros g w bk o q c g' t H. unfold load_cell in H. destruct (ctok g o q) as [i|]; [|injection H as <- _; apply gext_refl].
  destruct (orig_eqb (corig g o q) w); [injection H as <- _; apply gext_refl|]. cbv zeta in H.
  destruct (match alook (gt g) i with Some T => tx T | None => false end).
  - unfold replace_cell in H. destruct (new_own w true c g) as [g1 j] eqn:N. pose proof (new_own_ext N) as X.
    pose proof (gext_trans X (gsame_ext (g:=g1) (g':=setco o q w (setc o q (Some j) g1)) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))) as X1.
    destruct bk; [|injection H as <- _; exact X1].
    destruct (new_own w true c (setco o q w (setc o q (Some j) g1))) as [g2 j2] eqn:N2. injection H as <- _. exact (gext_trans X1 (new_own_ext N2)).
  - destruct (new_own w false c g) as [g1 j] eqn:N. injection H as <- _. exact (new_own_ext N). Qed.
#[global] Arguments load_ext {g w bk o q c g' t}.
Lemma way_ext : forall e pl g s g' w via, way g e pl s = (g',w,via) -> gext g g'.
Proof. intros e. induction pl as [n p|v p|c IH p]; intros g s g' w via H; cbn [way] in H.
  - injection H as <- _ _. apply gext_refl.
  - injection H as <- _ _. apply gext_refl.
  - destruct (way g e c s) as [[g1 w1] v1] eqn:W. destruct (locate e c s) as [[o q]|].
    + destruct (load_cell g1 w1 (passed (snd v1) o q) o q (clk s)) as [g2 t] eqn:L. injection H as <- _ _. exact (gext_trans (IH _ _ _ _ _ W) (load_ext L)).
    + injection H as <- _ _. exact (IH _ _ _ _ _ W). Qed.
#[global] Arguments way_ext {e pl g s g' w via}.

Lemma rghost_ext : forall R vs i e s g ts, exists g1 ts', rghost R i vs e s g ts = setr ts' g1 /\ gext g g1.
Proof. intros R. induction vs as [|w r IH]; intros i e s g ts; cbn [rghost].
  - exists g, ts. split; [reflexivity|apply gext_refl].
  - destruct (pass g (alook (gv g) w) (vk e w) (rtk e i) R (clk s)) as [g1 t] eqn:Ps. destruct (rdt e w (rtk e i) s) as [[xe|] s1].
    + destruct (IH (S i) (snd xe) s1 g1 (ts ++ [t])) as (g2 & ts' & Q & X). exists g2, ts'. split; [exact Q|exact (gext_trans (pass_ext Ps) X)].
    + exists g1, (ts ++ [t]). split; [reflexivity|exact (pass_ext Ps)]. Qed.
Lemma gstep_past : forall fr R x e s g, gpast (nid s) g (gstep fr R x e s g).
Proof. intros fr R x e s g. assert (K : forall g', gext g g' -> gpast (nid s) g g') by (intros; apply gext_past; assumption).
  assert (Sm : forall g1 g2, gext g g1 -> gsame g1 g2 -> gpast (nid s) g g2) by (intros g1 g2 X Y; apply K, (gext_trans X), gsame_ext, Y).
  assert (R0 : gpast (nid s) g g) by apply gpast_refl.
  destruct x; cbn [gstep]; try exact R0; try (apply (Sm g _ (gext_refl g)); apply gsame_setv).
  - (* SObj *) split; [cbn; lia|]. split; [intros; split; reflexivity|]. intros o L. cbn [seta ga]. rewrite alook_aset_. destruct (Nat.eqb_spec (S (nid s)) o); [lia|reflexivity].
  - destruct (elems_pl p s) as [[q|] s1]; [|exact R0]. destruct (way g e q s1) as [[g1 w] via] eqn:W. exact (K _ (way_ext W)).
  - destruct (elems_pl p s) as [[q|] s1]; [|exact R0]. destruct (way g e q s1) as [[g1 w] via] eqn:W. exact (K _ (way_ext W)).
  - (* SRef *) destruct (elems_pl p s) as [[q|] s1]; [|destruct k; try exact R0; apply (Sm g _ (gext_refl g)), gsame_setv].
    destruct (way g e q s1) as [[g1 w0] via] eqn:W. pose proof (way_ext W) as X. destruct k; cbn [fst];
      try (match goal with |- context [new_tok ?a ?b0 ?c0 ?d0 ?f ?gg] => destruct (new_tok a b0 c0 d0 f gg) as [g2 i] eqn:N end;
           match goal with |- context [pass ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (pass a1 a2 a3 a4 a5 a6) as [g3 tk] eqn:Ps end;
           exact (Sm g3 _ (gext_trans X (gext_trans (proj1 (newtok_ext N)) (pass_ext Ps))) (gsame_setv _ _ _))).
    exact (Sm g1 _ X (gsame_setv _ _ _)).
  - (* SCopy *) destruct (pass g (alook (gv g) w) (vk e w) (vtk e v) (V (HVar fr v) 0) (clk s)) as [g1 t] eqn:Ps.
    exact (Sm g1 _ (pass_ext Ps) (gsame_setv _ _ _)).
  - (* SLoad *) destruct (elems_pl p s) as [[q|] s1]; [|exact R0]. destruct (way g e q s1) as [[g1 w] via] eqn:W. destruct (locate e q s1) as [[o c0]|]; [|exact R0].
    pose proof (way_ext W) as X.
    set (ck := match alook (objt s1) o with Some ob => match plook (cells ob) c0 with Some x => vkind x | None => None end | None => None end).
    destruct ck as [[| | | |]|]; try exact (Sm g1 _ X (gsame_setv _ _ _)).
    all: destruct (load_cell g1 w (passed (snd via) o c0) o c0 (clk s)) as [g2 t] eqn:L; pose proof (gext_trans X (load_ext L)) as X2.
    all: match goal with |- context [if ?b0 then _ else _] => destruct b0 end; [|exact (Sm g2 _ X2 (gsame_setv _ _ _))].
    all: match goal with |- context [new_tok ?a ?b0 ?c1 ?d0 ?f ?gg] => destruct (new_tok a b0 c1 d0 f gg) as [g3 i] eqn:N end.
    all: exact (Sm g3 _ (gext_trans X2 (proj1 (newtok_ext N))) (gsame_setv _ _ _)).
  - (* SStore *) destruct (rdt e w (ptk e p) s) as [[xe|] s0]; [|exact R0]. destruct (elems_pl p s0) as [[q|] s1]; [|exact R0].
    destruct (way g (snd xe) q s1) as [[g1 wo] via] eqn:W. destruct (pass g1 (alook (gv g1) w) (vk e w) (ptk e p) (put_node (rcont_of fr p)) (clk s)) as [g2 t] eqn:Ps.
    pose proof (gext_trans (way_ext W) (pass_ext Ps)) as X. destruct (locate (snd xe) q s1) as [[o c0]|]; [|exact R0].
    exact (Sm g2 _ X (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
  - (* SGst *) destruct (pass g (alook (gv g) w) (vk e w) (Some KM) (V HStat 0) (clk s)) as [g1 t] eqn:Ps.
    exact (Sm g1 _ (pass_ext Ps) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
  - (* SGld *) destruct (load_cell g (ON (gid s)) false (gid s) [] (clk s)) as [g1 t] eqn:L.
    match goal with |- context [pass ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (pass a1 a2 a3 a4 a5 a6) as [g2 t2] eqn:Ps end.
    exact (Sm g2 _ (gext_trans (load_ext L) (pass_ext Ps)) (gsame_setv _ _ _)).
  - (* SLit *) destruct (new_tok (V (HVar fr v) 0) [] false (clk s) OW g) as [g1 i] eqn:N.
    exact (Sm _ _ (own_ext (V (HVar fr v) 1) N) (gsame_setv _ _ _)).
  - (* SMng *) destruct (alook (ev e) r); [|exact R0]. match goal with |- context [kx ?kk] => destruct kk end.
    4:{ exact (Sm g _ (gext_refl g) (gsame_setv _ _ _)). }
    all: match goal with |- context [new_tok ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (new_tok a1 a2 a3 a4 a5 a6) as [g1 i] eqn:N end.
    all: match goal with |- context [pass ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (pass a1 a2 a3 a4 a5 a6) as [g2 tk] eqn:Ps end.
    all: exact (Sm _ _ (gext_trans (own_ext (V (HVar fr v) 1) N) (pass_ext Ps)) (gsame_setv _ _ _)).
  - (* SAcc *) destruct (elems_pl p s) as [[q|] s1]; [|exact R0]. destruct (way g e q s1) as [[g1 w] via] eqn:W. exact (K _ (way_ext W)).
  - (* SRet *) match goal with |- context [rghost ?a ?b ?c ?dd ?ee ?gg ?ff] => destruct (@rghost_ext a c b dd ee gg ff) as (g1 & ts & -> & X) end.
    exact (Sm g1 _ X (gsame_setr _ _)).
  - (* SRPut *) match goal with |- context [raw_loc_ ?a ?b ?c ?d s] => destruct (raw_loc_ a b c d s) as [[lc|] s1] end; [|exact R0].
    match goal with |- context [rdt ?a ?b ?c s1] => destruct (rdt a b c s1) as [[xe|] s2] end; [|exact R0].
    destruct (vkind (fst xe)) as [[| | | |]|]; try exact R0.
    all: match goal with |- context [new_tok ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (new_tok a1 a2 a3 a4 a5 a6) as [g1 i] eqn:N end.
    all: exact (Sm _ _ (own_ext (V HStat 2) N) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
  - (* SRTake *) match goal with |- context [raw_loc_ ?a ?b ?c ?d s] => destruct (raw_loc_ a b c d s) as [[lc|] s1] end; [|exact R0].
    match goal with |- context [kx ?kk] => destruct kk end.
    4:{ exact (Sm g _ (gext_refl g) (gsame_setv _ _ _)). }
    all: match goal with |- context [new_tok ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (new_tok a1 a2 a3 a4 a5 a6) as [g1 i] eqn:N end.
    all: match goal with |- context [pass ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => destruct (pass a1 a2 a3 a4 a5 a6) as [g2 tk] eqn:Ps end.
    all: exact (Sm _ _ (gext_trans (own_ext (V (HVar fr _) 1) N) (pass_ext Ps)) (gsame_setv _ _ _)).
Qed.

(* ---------- the calls ---------- *)
Section Past.
  Variable E : list edge.
  Lemma good_past : forall e s g g' n t x, fresh_ok e s g -> (forall o, marked (alpha_w g (ON o)) = true -> o <= nid s) ->
    gpast (nid s) g g' -> good E g n t x -> good E g' n t x.
  Proof. intros e s g g' n t x F Mo (X1 & X2 & X3) H l M. destruct (H l M) as (i & Q & L & C & J). exists i. split; [exact Q|]. split; [lia|]. split.
    - intros r Hr. destruct (X2 _ L) as (T & _). unfold anc_of in Hr. rewrite T in Hr. change (In r (anc_of g i)) in Hr.
      destruct (C r Hr) as (R0 & Q0 & D). exists R0. split; [|exact D]. destruct (X2 r (anc_old _ _ F Hr)) as (T' & _). congruence.
    - assert (To : torig_of g' (Some i) = torig_of g (Some i)) by (unfold torig_of; destruct (X2 _ L) as (T & _); rewrite T; reflexivity).
      assert (Aw : alpha_w g' (torig_of g (Some i)) = alpha_w g (torig_of g (Some i))).
      { unfold torig_of. destruct (alook (gt g) i) as [Ti|] eqn:Qi.
        - pose proof (proj2 (proj2 (F _ _ Qi))) as Ow. destruct (torig Ti) as [o|j]; cbn [alpha_w old_w] in *.
          + rewrite (X3 o Ow). reflexivity.
          + destruct (X2 j Ow) as (_ & Lq). rewrite Lq. reflexivity.
        - cbn [alpha_w]. rewrite (X3 0 ltac:(lia)). reflexivity. }
      rewrite To, Aw. replace (al g' i) with (al g i) by (unfold al; rewrite To, Aw; reflexivity).
      destruct (marked (alpha_w g (torig_of g (Some i)))); [|exact J].
      replace (alpha_w g' (ON (fst l))) with (alpha_w g (ON (fst l))); [exact J|]. cbn [alpha_w]. rewrite (X3 _ (Mo _ J)). reflexivity. Qed.
  Arguments good_past {e s g g' n t x}.


  (** the callee is done: its cells and tokens stay, the caller's variables are as they were *)
  Lemma rejoin : forall fr R fr' R' e e' s s2 s3 g g2, Inv E fr R e s g -> Inv E fr' R' e' s2 g2 -> gpast (nid s) g g2 -> nid s <= nid s2 -> csubO s2 s3 ->
    Inv E fr R e s3 (gback g g2).
  Proof. intros fr R fr' R' e e' s s2 s3 g g2 I I2 P0 Ln Sub. pose proof (inv_sub Sub I2) as I3.
    assert (F : fresh_ok e s g) by exact (ifr I).
    assert (P1 : gpast (nid s) g (gback g g2)) by exact P0.
    assert (N3 : nid s <= nid s3) by (destruct Sub as (Q & _); lia).
    destruct I3 as [_ B B' _ _ _ Gf J K M Pg Q]. constructor; auto.
    - intros v x H. exact (good_past F (marked_old I) P1 (@iv _ E fr R e s g I v x H)).
    - intros xs j x H N. exact (good_past F (marked_old I) P1 (@ir _ E fr R e s g I xs j x H N)).
    - intros v oid H. cbn [gback ga]. pose proof (io I v H) as G. destruct (iga I _ G) as (_ & Lo & _). destruct P0 as (_ & _ & Pa). rewrite (Pa _ Lo). exact G.
    - intros d H. destruct (ih I _ H) as (Sv & So). split; [exact Sv|]. intros oid Qo. cbn [gback ga]. pose proof (So _ Qo) as G.
      destruct (iga I _ G) as (_ & Lo & _). destruct P0 as (_ & _ & Pa). rewrite (Pa _ Lo). exact G. Qed.

  (** the arguments: each arrives at its holder *)
  Lemma iargs_ok : forall fr R cn fr' args ps J gp vs J1 gp1 O I rt, length args = length ps ->
    forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args ps) = true ->
    NoDup (map fst ps) -> incl (argE fr cn fr' (combine ps args)) E ->
    TyE O I rt (ie J) -> TyH O (is_ J) -> Inv E fr R (ie J) (is_ J) (ig J) ->
    iargs fr cn args ps J gp = (vs, J1, gp1) -> iok J = true -> iok J1 = true ->
    Inv E fr R (ie J1) (is_ J1) (ig J1) /\ same (is_ J) (is_ J1) /\ ibad J1 = ibad J /\ gext (ig J) (ig J1) /\
    Forall2 (fun p x => good E (ig J1) (V (HArg fr cn (fst p)) 0) (alook gp1 (fst p)) x /\ (managedv x <> None -> carries (Some (snd p)) = true)) ps vs /\
    (forall k, ~ In k (map fst ps) -> alook gp1 k = alook gp k).
  Proof. intros fr R cn fr'. induction args as [|a args IH]; intros ps J gp vs J1 gp1 O I rt L W Nd Ed Ty Hp Iv H O0 O1.
    - destruct ps; [|discriminate L]. cbn [iargs] in H. injection H as <- <- <-. split; [exact Iv|]. split; [repeat split|]. split; [reflexivity|].
      split; [apply gext_refl|]. split; [constructor|auto].
    - destruct ps as [|q qs]; [discriminate L|]. cbn [length] in L. injection L as L. cbn [combine forallb fst snd] in W.
      apply andb_prop in W as [As W]. destruct (asg_some _ _ As) as (x1 & y1 & Xa & Yb & Ab). injection Yb as <-.
      cbn [map] in Nd. inversion Nd as [|? ? Nq Nqs]; subst. cbn [iargs] in H.
      destruct (rdt (ie J) a (tkind (Some (snd q))) (is_ J)) as [[xe|] s1] eqn:Rd. 2: { injection H as _ <- _. discriminate O1. }
      destruct (rdt_typed Ty Rd) as (x & Hw & Ndx & Kx & Fx & E1 & K1). rewrite Xa in Kx.
      assert (I0 : Inv E fr R (snd xe) s1 (ig J)).
      { apply (inv_same K1). unfold rdt in Rd. rewrite Hw in Rd. destruct x as [|k l lam f]; [contradiction|].
        unfold mbind, tick, add_use, mmod, mret in Rd. cbn beta iota zeta in Rd. injection Rd as <- _. cbn [snd]. apply inv_dead_if, Iv. }
      destruct (pass (ig J) (alook (gv (ig J)) a) (vk (ie J) a) (tkind (Some (snd q))) (V (HArg fr cn (fst q)) 0) (clk (is_ J))) as [g t] eqn:Ps.
      assert (Ky : kinded O (Some (snd q)) (fst xe)) by (rewrite Fx; exact (conv_kinded Kx Ab)).
      assert (Cr : managedv (fst xe) <> None -> carries (Some (snd q)) = true).
      { intro M. destruct (managedv (fst xe)) as [l0|] eqn:My; [|contradiction]. exact (carries_val _ _ _ Ky My). }
      cbn [argE flat_map combine] in Ed. fold (argE fr cn fr') in Ed. apply incl_app_inv2 in Ed as [Eh Er]. cbn [fst snd] in Eh.
      assert (Ref : forall l0, managedv (fst xe) = Some l0 -> managedv x = Some l0) by (intros l0 M; rewrite Fx in M; exact (managed_conv _ _ M)).
      assert (Fl : managedv (fst xe) <> None -> flow E (V (HVar fr a) 0) (V (HArg fr cn (fst q)) 0) (V (HArg fr cn (fst q)) 0)).
      { intro M. rewrite (Cr M) in Eh. apply incl_app_inv2 in Eh as [Eh _]. apply flow_copy; try apply depth0. exact Eh. }
      destruct (@arrive _ E fr R (snd xe) s1 (ig J) (V (HVar fr a) 0) (alook (gv (ig J)) a) x (fst xe) (vk (ie J) a) (tkind (Some (snd q)))
                  (V (HArg fr cn (fst q)) 0) (clk (is_ J)) (V (HArg fr cn (fst q)) 0) g t I0 (iv Iv a Hw) Ref Ps Fl) as (I2 & X & _ & _ & _ & Gd).
      match type of H with context [iargs fr cn args qs ?J0 ?gp0] => set (gp' := gp0) in *; set (Jn := J0) in *; destruct (iargs fr cn args qs Jn gp') as [[vs' J2] gp2] eqn:Rec end.
      injection H as <- <- <-.
      pose proof (@IH qs Jn gp' vs' J2 gp2 O I rt L W Nqs Er E1 (TyH_hsame K1 Hp) I2 Rec O0 O1) as (A & B & C & D & F & G). unfold Jn in B, C, D. cbn [ie is_ ig ibad] in B, C, D.
      split; [exact A|]. split; [destruct K1 as (a1 & a2 & a3 & a4 & a5); destruct B as (b1 & b2 & b3 & b4 & b5); repeat split; congruence|].
      split; [exact C|]. split; [exact (gext_trans X D)|]. split.
      + constructor; [|exact F]. split; [|exact Cr]. intros l0 M. assert (F2 : fresh_ok (snd xe) s1 g) by exact (ifr I2).
        destruct (Gd l0 M) as (i & -> & Li & Ci & Ji).
        assert (Q : alook gp2 (fst q) = Some i). { rewrite (G _ Nq). unfold gp'. rewrite alook_aset_, Nat.eqb_refl. reflexivity. }
        assert (Gd' : good E g (V (HArg fr cn (fst q)) 0) (Some i) (fst xe)) by (intros l1 M1; rewrite M in M1; injection M1 as <-; exists i; auto).
        destruct (good_ext F2 D Gd' M) as (j & Qj & R1). injection Qj as <-. exists i. split; [exact Q|exact R1].
      + intros k Nk. cbn [map] in Nk. rewrite (G k) by (intro Z; apply Nk; right; exact Z). unfold gp'. destruct t; [|reflexivity].
        rewrite alook_aset_. destruct (Nat.eqb_spec (fst q) k) as [<-|]; [destruct Nk; left; reflexivity|reflexivity]. Qed.

End Past.

Section Enter.
  Variable E : list edge.
  Lemma enter : forall (Q:prog) fr R cn fr' R' h vs e s g gp, Inv E fr R e s g ->
    Forall2 (fun p x => good E g (V (HArg fr cn (fst p)) 0) (alook gp (fst p)) x /\ (managedv x <> None -> carries (Some (snd p)) = true)) (params h) vs ->
    (forall p, In p (params h) -> carries (Some (snd p)) = true ->
       incl (s3_copy (view (V (HArg fr cn (fst p)) 0)) (view (V (HVar fr' (fst p)) 0))) E) ->
    Inv E fr' R' (mkEnv (bind_params (combine (params h) vs) []) [] [] None (frame_ti Q h) (ret h)) s (genter g gp).
  Proof. intros Q fr R cn fr' R' h vs e s g gp Iv V0 Ed. destruct Iv as [_ B B' _ _ _ Gf J K M Pg Qm]. constructor; cbn [ev eo eret ewhy decl genter ga gr]; auto.
    - intros v x H. apply alook_In, bind_In in H as [[]|(t & H)]. destruct (F2_combine _ _ V0 H) as (Ip & Gd & Cr). cbn [fst snd] in Gd, Cr.
      intros l Ml. destruct (Gd l Ml) as (i & Qi & Li & Ci & Ji). assert (Cr' : carries (Some t) = true) by (apply Cr; congruence).
      pose proof (Ed _ Ip Cr') as Ec. cbn [fst] in Ec. pose proof (@flow_copy E _ _ (depth0 (HArg fr cn v)) (depth0 (HVar fr' v)) Ec) as Fl.
      exists i. split; [exact Qi|]. split; [exact Li|]. split; [|change (if marked (alpha_w g (torig_of g (Some i))) then marked (alpha_w g (ON (fst l))) = true else J2 E (al g i) (V (HVar fr' v) 0));
        destruct (marked (alpha_w g (torig_of g (Some i)))); [exact Ji|exact (proj1 (proj2 (Fl [] ltac:(intros z []))) _ Ji)]].
      intros r Hr. destruct (Ci r Hr) as (R0 & L0 & D0). exists R0. split; [exact L0|].
      apply (proj1 (Fl [tsig R0] ltac:(intros z [<-|[]]; exact D0))). left. reflexivity.
    - intros xs j x H. discriminate H.
    - intros v oid H. discriminate H.
    - intros d []. Qed.
End Enter.
Lemma bind_nodup : forall (l:list ((nat*ty)*val)) acc, NoDup (keys acc) -> NoDup (keys (bind_params l acc)).
Proof. unfold bind_params. induction l as [|x r IH]; intros acc N; [exact N|]. cbn [fold_left]. apply IH, nodup_aset, N. Qed.

(* ---------- along the run ---------- *)
(** the receivers of a call take the entries of the callee's result, one after the other *)
Lemma irecv_inv : forall E fr R R' Pm gs xs rs i e s g e2 s2 g2, Inv E fr R e s g -> Sc Pm e ->
  (forall j x, nth_error rs j = Some x -> good E g R' (nth (i+j) gs None) x) ->
  (forall j vv x, nth_error xs j = Some vv -> nth_error rs j = Some x -> managedv (conv (vtk e vv) x) <> None -> flow E R' (V (HVar fr vv) 0) (V (HVar fr vv) 0)) ->
  irecv fr gs i xs rs e s g = ((Some e2, s2), g2) -> s2 = s /\ Inv E fr R e2 s g2 /\ gext g g2 /\ Sc Pm e2 /\ decl e2 = decl e.
Proof. intros E fr R R' Pm gs. induction xs as [|v r IH]; intros rs i e s g e2 s2 g2 I S Gs Fl H.
  - cbn [irecv] in H. injection H as <- <- <-. split; [reflexivity|]. split; [exact I|]. split; [apply gext_refl|]. auto.
  - destruct rs as [|y rr]; cbn [irecv] in H.
    + injection H as <- <- <-. split; [reflexivity|]. split; [exact I|]. split; [apply gext_refl|]. auto.
    + destruct (define e v y s) as [[e1|] s1] eqn:Df; [|discriminate H].
      destruct (pass g (nth i gs None) (vkind y) (vtk e v) (V (HVar fr v) 0) (clk s)) as [g3 t] eqn:Ps.
      assert (Ds : s1 = s /\ in_force e v = true /\ e1 = env_set e v (conv (vtk e v) y)).
      { unfold define in Df. destruct (in_force e v); [|discriminate Df]. unfold mret in Df. injection Df as <- <-. auto. }
      destruct Ds as (-> & Fv & ->). set (z := conv (vtk e v) y) in *.
      assert (Gr : good E g R' (nth i gs None) y) by (rewrite <- (Nat.add_0_r i); exact (Gs 0 y eq_refl)).
      assert (Ref : forall l0, managedv z = Some l0 -> managedv y = Some l0) by (intros l0 M; exact (managed_conv _ _ M)).
      destruct (@arrive _ E fr R e s g R' (nth i gs None) y z (vkind y) (vtk e v) (V (HVar fr v) 0) (clk s) (V (HVar fr v) 0) g3 t I Gr Ref Ps (Fl 0 v y eq_refl eq_refl))
        as (I4 & X4 & _ & _ & _ & Gd).
      assert (I5 : Inv E fr R (env_set e v z) s (setv v t g3)) by exact (@inv_set _ E fr R e s g3 v t z I4 Gd).
      assert (S1 : Sc Pm (env_set e v z)).
      { destruct (@vle_after Pm [] e (env_set e v z) S (vle_set _ _ z Fv)) as (Z & _). destruct Z as [z1 z2 z3 z4]. constructor; auto. }
      assert (X5 : gext g (setv v t g3)) by exact (gext_trans X4 (gsame_ext (gsame_setv _ _ _))).
      destruct (IH rr (Datatypes.S i) (env_set e v z) s (setv v t g3) e2 s2 g2 I5 S1) as (E2 & I6 & X6 & S6 & D6); [| |exact H|].
      * intros j x N. rewrite Nat.add_succ_comm. eapply good_ext; [exact (ifr I)|exact X5|exact (Gs (Datatypes.S j) x N)].
      * intros j vv x Nv Nx M. exact (Fl (Datatypes.S j) vv x Nv Nx M).
      * split; [exact E2|]. split; [exact I6|]. split; [exact (gext_trans X5 X6)|]. split; [exact S6|exact D6].
        Unshelve. all: exact e. Qed.

Section Run.
  Variable P : prog.
  Variable E : list edge.
  Variable chk : nat -> node -> env -> st -> ghost -> nat.
  (** [chk] is any test that the invariant passes: so "no boundary failed it" says that the invariant holds at every boundary reached *)
  Hypothesis Chk : forall fr R e s g, Inv E fr R e s g -> chk fr R e s g = 0.
  (** every body reached is a resolved one, well formed *)
  Hypothesis Po : prog_ok P.
  Hypothesis Names : forall g h, find_fn P g = Some h -> NoDup (map fst (params h)) /\ NoDup (Resolve.dnums (SBlk (body h)))
    /\ (forall v, In v (Resolve.dnums (SBlk (body h))) -> ~ In v (map fst (params h))).
  Hypothesis Ap : arity_prog P.

  Definition Al (fr:nat) (R:node) (I:tinfo) (rt:option ty) (J:ist) : Prop :=
    exists O, TyE O I rt (ie J) /\ TyH O (is_ J) /\ Inv E fr R (ie J) (is_ J) (ig J).
  Definition past (J J':ist) : Prop := nid (is_ J) <= nid (is_ J') /\ gpast (nid (is_ J)) (ig J) (ig J').
  Lemma past_refl : forall J, past J J. Proof. intro J. split; [lia|apply gpast_refl]. Qed.
  Lemma past_trans : forall a b c, past a b -> past b c -> past a c.
  Proof. intros a b c (A & B) (C & D). split; [lia|]. exact (@gpast_trans _ _ _ _ _ A B D). Qed.
  Definition Post (fr:nat) (R:node) (I:tinfo) (rt:option ty) (Pm D:list nat) (cp:bool) (J J':ist) : Prop :=
    ibad J' = None /\ (iok J' = true -> Al fr R I rt J' /\ after Pm D (ie J) (ie J') /\ (cp = true -> decl (ie J') = decl (ie J)) /\ past J J').
  Definition Run_ok (fu:nat) (x:stmt) : Prop := forall dep fr base cn R I rt Pm J,
    depth_ok R -> body_ok P I rt x -> arity P x -> incl (needsT P dep fr R I rt base cn x) E -> NoDup (Resolve.dnums x) ->
    Al fr R I rt J -> Sc Pm (ie J) -> ahead Pm (ie J) (Resolve.dnums x) -> ibad J = None -> iok J = true ->
    Post fr R I rt Pm (Resolve.dnums x) (compound x) J (iexec P chk fu fr base cn R dep x J).

  Lemma mark_ok : forall fr R J, Inv E fr R (ie J) (is_ J) (ig J) -> ibad J = None -> ibad (imark chk fr R J) = None.
  Proof. intros fr R J I B. cbn [imark ibad]. rewrite B, (Chk I). reflexivity. Qed.

  Lemma leaf_ok : forall fr R I rt Pm x J, leaf x = true -> depth_ok R -> body_ok P I rt x -> incl (needsO fr R I rt x) E ->
    Al fr R I rt J -> Sc Pm (ie J) -> ahead Pm (ie J) (Resolve.dnums x) -> ibad J = None ->
    Post fr R I rt Pm (Resolve.dnums x) (compound x) J (ileaf P chk fr R x J).
  Proof. intros fr R I rt Pm x J L DR Bo Ne (O & Ty & Hp & Iv) S A B. unfold ileaf, Post.
    destruct (exec_s P 1 x (ie J) (is_ J)) as [[e'|] s'] eqn:X; [|split; [exact B|intro H; discriminate H]].
    destruct (Bo _ (st_self _)) as (W & Dk).
    assert (I1 : Inv E fr R e' s' (gstep fr R x (ie J) (is_ J) (ig J))).
    { apply (@stepO _ E fr R DR P x (ie J) (is_ J) (ig J) e' s' O I rt L W Dk X Ty Hp Iv Ne).
      destruct x; try exact Logic.I; cbn [fresh_decl]; apply (fresh_of _ S), A; left; reflexivity. }
    split; [apply mark_ok; [exact I1|exact B]|]. intros _. cbn [imark ie is_ ig iok].
    destruct (@kinds_leaf _ P 0 x O I rt (ie J) (is_ J) e' s' L W Dk Ty Hp X) as (O1 & _ & Ty1 & Hp1).
    split; [exists O1; cbn [imark ie is_ ig]; auto|]. split; [eapply leaf_after; eassumption|]. split.
    - intro C. destruct x; discriminate L || discriminate C.
    - split; [exact (nm_leaf P x (ie J) L (is_ J) X)|apply gstep_past]. Qed.

  Lemma list_ok : forall f, (forall x, Run_ok f x) -> forall dep fr R I rt Pm l base cn J,
    depth_ok R -> Forall (body_ok P I rt) l -> (forall y, In y l -> arity P y) -> incl (needsL P dep fr R I rt l base cn) E -> NoDup (flat_map Resolve.dnums l) ->
    Al fr R I rt J -> Sc Pm (ie J) -> ahead Pm (ie J) (flat_map Resolve.dnums l) -> ibad J = None -> iok J = true ->
    Post fr R I rt Pm (flat_map Resolve.dnums l) false J (igo P chk f fr R dep l base cn J).
  Proof. intros f K dep fr R I rt Pm. induction l as [|x r IH]; intros base cn J DR Bo Ar Ne Nd A S Ah B O0.
    - cbn [igo]. split; [exact B|]. intros _. split; [exact A|]. split; [apply after_refl, S|]. split; [discriminate|apply past_refl].
    - cbn [igo]. inversion Bo; subst. cbn [flat_map] in Nd, Ah |- *. cbn [needsL] in Ne. apply incl_app_inv2 in Ne as [Nx Nr0].
      assert (Nx1 : NoDup (Resolve.dnums x)) by exact (NoDup_app_remove_r _ _ Nd). assert (Nr : NoDup (flat_map Resolve.dnums r)) by exact (NoDup_app_remove_l _ _ Nd).
      assert (Ax : ahead Pm (ie J) (Resolve.dnums x)) by (intros v Iv; apply Ah, in_app_iff; left; exact Iv).
      destruct (K x dep fr base cn R I rt Pm J DR ltac:(assumption) (Ar _ (or_introl eq_refl)) Nx Nx1 A S Ax B O0) as (B1 & P1).
      set (J1 := iexec P chk f fr base cn R dep x J) in *.
      destruct (negb (iok J1)) eqn:N. { split; [exact B1|]. intro Q. rewrite Q in N. discriminate N. }
      apply negb_false_iff in N. destruct (P1 N) as (A1 & (S1 & l1 & D1 & I1) & _ & Q1).
      destruct (retstop x (ie J1)).
      { split; [exact B1|]. intros _. split; [exact A1|]. split; [|split; [discriminate|exact Q1]]. split; [exact S1|]. exists l1. split; [exact D1|].
        intros v Iv. apply in_app_iff. left. exact (I1 v Iv). }
      assert (A2 : ahead Pm (ie J1) (flat_map Resolve.dnums r)).
      { intros v Iv. destruct (Ah v ltac:(apply in_app_iff; right; exact Iv)) as (N1 & N2). split; [|exact N2]. intro Z. unfold dns in Z.
        rewrite D1, map_app in Z. apply in_app_iff in Z as [Z|Z]; [exact (N1 Z)|]. apply I1 in Z. clear - Nd Z Iv.
        induction (Resolve.dnums x) as [|a d IHd]; [destruct Z|]. cbn [app] in Nd. inversion Nd; subst.
        destruct Z as [->|Z]; [apply H1, in_app_iff; right; exact Iv|exact (IHd H2 Z)]. }
      destruct (IH (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) J1 DR ltac:(assumption) (fun y Iy => Ar y (or_intror Iy)) Nr0 Nr A1 S1 A2 B1 N) as (B3 & P3).
      split; [exact B3|]. intro Q. destruct (P3 Q) as (A3 & (S3 & l2 & D2 & I2) & _ & Q3).
      split; [exact A3|]. split; [|split; [discriminate|exact (past_trans Q1 Q3)]]. split; [exact S3|]. exists (l1 ++ l2). split; [rewrite D2, D1, app_assoc; reflexivity|].
      intros v Iv. rewrite map_app in Iv. apply in_app_iff. apply in_app_iff in Iv as [Iv|Iv]; [left; exact (I1 v Iv)|right; exact (I2 v Iv)]. Qed.

  Lemma kill_ok : forall fr R I rt Pm D e J n0, Sc Pm e -> Al fr R I rt J -> after Pm D e (ie J) -> n0 = length (decl e) -> iok J = true -> iok (ikill J n0) = true ->
    Al fr R I rt (ikill J n0) /\ Sc Pm (ie (ikill J n0)) /\ decl (ie (ikill J n0)) = decl e /\ past J (ikill J n0).
  Proof. intros fr R I rt Pm D e J n0 S (O & Ty & Hp & Iv) Af Ln O1 H. unfold ikill in *. rewrite O1 in *.
    destruct (kill_decl (ie J) n0 (is_ J)) as [[e'|] s'] eqn:K; [|discriminate H]. cbn [iput ie is_ ig].
    destruct (@end_scope Pm D e (ie J) n0 (is_ J) e' s' S Af Ln K) as (S' & Dq). destruct (kill_decl_typed Ty Hp K) as (Ty' & Hp').
    split; [|split; [exact S'|split; [exact Dq|split; [exact (nm_kill_decl (ie J) n0 (is_ J) K)|apply gpast_refl]]]].
    exists O. cbn [iput ie is_ ig]. split; [exact Ty'|]. split; [exact Hp'|]. destruct Af as (S1 & _).
    exact (@step_end _ E fr R (ie J) n0 (is_ J) (ig J) e' s' Iv (sc_ev S1) (sc_eo S1) K). Qed.

  Lemma kill_bad : forall J n0, ibad (ikill J n0) = ibad J.
  Proof. intros J n0. unfold ikill. destruct (iok J); [|reflexivity]. destruct (kill_decl (ie J) n0 (is_ J)) as [[e'|] s']; reflexivity. Qed.

  Lemma scope_post : forall fr R I rt Pm D D' J J1 cp, Sc Pm (ie J) -> Post fr R I rt Pm D false J J1 ->
    Post fr R I rt Pm D' cp J (ikill J1 (length (decl (ie J)))).
  Proof. intros fr R I rt Pm D D' J J1 cp S (B & Q). split; [rewrite kill_bad; exact B|]. intro H.
    assert (O1 : iok J1 = true). { unfold ikill in H. destruct (iok J1) eqn:Z; [reflexivity|congruence]. }
    destruct (Q O1) as (A1 & Af & _ & P1). destruct (@kill_ok fr R I rt Pm D (ie J) J1 _ S A1 Af eq_refl O1 H) as (A2 & S2 & D2 & P2).
    split; [exact A2|]. split; [|split; [intros _; exact D2|exact (past_trans P1 P2)]]. split; [exact S2|]. exists []. rewrite app_nil_r. split; [exact D2|intros v []]. Qed.

  Theorem run_ok : forall fu x, Run_ok fu x.
  Proof.
    induction fu as [|f IH]; intros x dep fr base cn R I rt Pm J DR Bo Ar Ne Nd A S Ah B O0.
    - cbn [iexec]. rewrite O0. cbn [negb]. split; [exact B|]. intro H. discriminate H.
    - (* the run of the whole statement is the run of [Sem], which keeps the kinds *)
      assert (Typed : forall J', J' = iexec P chk (Datatypes.S f) fr base cn R dep x J -> iok J' = true ->
                exists O, TyE O I rt (ie J') /\ TyH O (is_ J')).
      { intros J' -> O1. pose proof (@iexec_agrees _ P chk Ap (Datatypes.S f) x fr base cn R dep J Ar O0 O1) as G. unfold agrees in G.
        destruct A as (O & Ty & Hp & _). destruct (@kinds_exec _ P Po _ x O I rt _ _ _ _ Bo Ty Hp G) as (O1' & _ & Ty1 & Hp1). eauto. }
      cbn [iexec] in Typed |- *. rewrite O0 in Typed |- *. cbn [negb] in Typed |- *.
      destruct x;
        try (match goal with |- context [ileaf P chk fr R ?y J] =>
               apply (@leaf_ok fr R I rt Pm y J eq_refl DR Bo); [|exact A|exact S|exact Ah|exact B];
               try (rewrite needsT_leaf in Ne by exact Logic.I; exact Ne); intros z [] end).
      + (* SIf *)
        destruct (body_ok_if Bo) as (Fa & Fb). rewrite needsT_if in Ne. apply incl_app_inv2 in Ne as [Na Nb].
        assert (Aa : forall y, In y a -> arity P y).
        { intros y Iy. eapply arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_if. right. apply in_or_app. left. apply in_flat_map. eauto. }
        assert (Ab : forall y, In y b -> arity P y).
        { intros y Iy. eapply arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_if. right. apply in_or_app. right. apply in_flat_map. eauto. }
        cbn [Resolve.dnums] in Nd, Ah |- *. rewrite !RunKinds.dnums_go in Nd, Ah |- *.
        unfold ichoose in *. destruct (choose 2 (is_ J)) as [[c|] s0] eqn:Ch; [|unfold choose in Ch; destruct (ch (is_ J)); discriminate Ch].
        assert (Sm : same (is_ J) s0). { unfold choose in Ch. destruct (ch (is_ J)); injection Ch as _ <-; repeat split. }
        set (J0 := iput J (ie J) s0) in *.
        assert (A0 : Al fr R I rt J0).
        { destruct A as (O & X & Y & Z). exists O. cbn [J0 iput ie is_ ig]. split; [exact X|]. split; [exact (TyH_hsame (s:=is_ J) Sm Y)|exact (inv_same Sm Z)]. }
        assert (P0 : past J J0). { split; [cbn [J0 iput is_]; destruct Sm as (_ & Q & _); lia|apply gpast_refl]. }
        assert (Trans : forall D0 D1 cp0 J1, Post fr R I rt Pm D0 cp0 J0 J1 -> incl D0 D1 -> Post fr R I rt Pm D1 false J J1).
        { intros D0 D1 cp0 J1 (B1 & Q) Inc. split; [exact B1|]. intro H. destruct (Q H) as (A1 & (S1 & l1 & Dq & Il) & _ & P1).
          split; [exact A1|]. split; [|split; [discriminate|exact (past_trans P0 P1)]]. split; [exact S1|]. exists l1. split; [exact Dq|exact (incl_tran Il Inc)]. }
        apply (@scope_post fr R I rt Pm (flat_map Resolve.dnums a ++ flat_map Resolve.dnums b)); [exact S|].
        destruct (Nat.eqb c 0).
        * apply (Trans (flat_map Resolve.dnums a) _ false); [|intros v Iv; apply in_or_app; left; exact Iv].
          apply (@list_ok f IH dep fr R I rt Pm a base cn J0 DR Fa Aa Na (NoDup_app_remove_r _ _ Nd) A0 S); [intros v Iv; apply Ah, in_or_app; left; exact Iv|exact B|exact O0].
        * apply (Trans (flat_map Resolve.dnums b) _ false); [|intros v Iv; apply in_or_app; right; exact Iv].
          match goal with |- Post _ _ _ _ _ _ _ _ (_ b ?bb ?cc J0) =>
            apply (@list_ok f IH dep fr R I rt Pm b bb cc J0 DR Fb Ab Nb (NoDup_app_remove_l _ _ Nd) A0 S); [intros v Iv; apply Ah, in_or_app; right; exact Iv|exact B|exact O0] end.
      + (* SLoop *)
        destruct (body_ok_loop Bo) as (_ & Bb). rewrite needsT_loop in Ne.
        assert (Ab : arity P (SBlk b)).
        { intros v g args h Iz Fg. apply (Ar v g args h); [|exact Fg]. rewrite st_all_blk in Iz. rewrite st_all_loop.
          destruct Iz as [Iz|Iz]; [discriminate Iz|right; exact Iz]. }
        assert (Nb : incl (needsT P dep fr R I rt base cn (SBlk b)) E) by (rewrite needsT_blk; exact Ne).
        unfold ichoose in *. destruct (choose 2 (is_ J)) as [[c|] s0] eqn:Ch; [|unfold choose in Ch; destruct (ch (is_ J)); discriminate Ch].
        assert (Sm : same (is_ J) s0). { unfold choose in Ch. destruct (ch (is_ J)); injection Ch as _ <-; repeat split. }
        set (J0 := iput J (ie J) s0) in *.
        assert (A0 : Al fr R I rt J0).
        { destruct A as (O & X & Y & Z). exists O. cbn [J0 iput ie is_ ig]. split; [exact X|]. split; [exact (TyH_hsame (s:=is_ J) Sm Y)|exact (inv_same Sm Z)]. }
        assert (P0 : past J J0). { split; [cbn [J0 iput is_]; destruct Sm as (_ & Q & _); lia|apply gpast_refl]. }
        assert (Stay : forall J1, after Pm (Resolve.dnums (SLoop b)) (ie J) (ie J1) -> decl (ie J1) = decl (ie J) -> Al fr R I rt J1 -> past J J1 -> ibad J1 = None ->
                  Post fr R I rt Pm (Resolve.dnums (SLoop b)) true J J1).
        { intros J1 X Y Z W V0. split; [exact V0|]. intros _. auto. }
        destruct (Nat.eqb c 1); [|apply Stay; [apply after_refl; exact S|reflexivity|exact A0|exact P0|exact B]].
        change (compound (SLoop b)) with true.
        destruct (IH (SBlk b) dep fr base cn R I rt Pm J0 DR Bb Ab Nb Nd A0 S Ah B O0) as (B1 & Q1).
        set (J1 := iexec P chk f fr base cn R dep (SBlk b) J0) in *.
        destruct (negb (iok J1)) eqn:N. { split; [exact B1|]. intro Q. rewrite Q in N. discriminate N. }
        apply negb_false_iff in N. destruct (Q1 N) as (A1 & (S1 & _) & D1 & P1). specialize (D1 eq_refl). change (ie J0) with (ie J) in D1.
        assert (Af1 : after Pm (Resolve.dnums (SLoop b)) (ie J) (ie J1)). { split; [exact S1|]. exists []. rewrite app_nil_r. split; [exact D1|intros v []]. }
        destruct (retstop (SBlk b) (ie J1)); [apply Stay; [exact Af1|exact D1|exact A1|exact (past_trans P0 P1)|exact B1]|].
        assert (Ah1 : ahead Pm (ie J1) (Resolve.dnums (SLoop b))). { intros v Iv. unfold dns. rewrite D1. exact (Ah v Iv). }
        destruct (IH (SLoop b) dep fr base cn R I rt Pm J1 DR Bo Ar ltac:(rewrite needsT_loop; exact Ne) Nd A1 S1 Ah1 B1 N) as (B2 & Q2).
        split; [exact B2|]. intro H. destruct (Q2 H) as (A2 & (S2 & _) & D2 & P2). specialize (D2 eq_refl).
        split; [exact A2|]. split; [|split; [intros _; congruence|exact (past_trans P0 (past_trans P1 P2))]].
        split; [exact S2|]. exists []. rewrite app_nil_r. split; [congruence|intros v []].
      + (* SBlk *)
        pose proof (body_ok_blk Bo) as F. rewrite needsT_blk in Ne.
        assert (Ab : forall y, In y b -> arity P y).
        { intros y Iy. eapply arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_blk. right. apply in_flat_map. eauto. }
        cbn [Resolve.dnums] in Nd, Ah |- *. rewrite !RunKinds.dnums_go in Nd, Ah |- *.
        apply (@scope_post fr R I rt Pm (flat_map Resolve.dnums b)); [exact S|].
        apply (@list_ok f IH dep fr R I rt Pm b base cn J DR F Ab Ne Nd A S Ah B O0).
      + (* SCall *)
        destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. change (compound (SCall dsts f0 args)) with false.
        assert (Stop : forall J1, ibad J1 = None -> iok J1 = false -> Post fr R I rt Pm (Resolve.dnums (SCall dsts f0 args)) false J J1).
        { intros J1 X Y. split; [exact X|]. intro H. congruence. }
        destruct (find_fn P f0) as [h|] eqn:Fg; [|apply Stop; [exact B|reflexivity]].
        destruct dep as [|d]; [apply Stop; [exact B|reflexivity]|].
        rewrite (@needsT_call _ P d fr R I rt base cn dsts f0 args h Fg) in Ne. apply incl_app_inv2 in Ne as [Na Ne]. apply incl_app_inv2 in Ne as [Nb Nr].
        apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
        destruct (Names f0 Fg) as (Ndp & Ndb & Disj). pose proof (Po f0 Fg) as Fo.
        destruct A as (O & Ty & Hp & Iv).
        destruct (iargs fr cn args (params h) J []) as [[vs J1] gp] eqn:Ia.
        assert (B1 : ibad J1 = None).
        { clear - Ia B. revert Ia B. generalize (@nil (nat*nat)) as g0'. generalize (params h) as ps. revert J vs J1 gp.
          induction args as [|a r IHr]; intros J vs J1 gp ps g0' Ia B; [destruct ps; cbn [iargs] in Ia; injection Ia as _ <- _; exact B|].
          destruct ps as [|q qs]; [cbn [iargs] in Ia; injection Ia as _ <- _; exact B|]. cbn [iargs] in Ia.
          destruct (rdt (ie J) a (tkind (Some (snd q))) (is_ J)) as [[xe|] s]; [|injection Ia as _ <- _; exact B].
          destruct (pass (ig J) (alook (gv (ig J)) a) (vk (ie J) a) (tkind (Some (snd q))) (V (HArg fr cn (fst q)) 0) (clk (is_ J))) as [g t].
          match type of Ia with context [iargs fr cn r qs ?J0 ?gg] => destruct (iargs fr cn r qs J0 gg) as [[vs' J2] gp2] eqn:Rc end.
          injection Ia as _ <- _. eapply IHr; [exact Rc|exact B]. }
        destruct (negb (iok J1)) eqn:N1. { apply Stop; [exact B1|]. apply negb_true_iff in N1. exact N1. }
        apply negb_false_iff in N1. cbv zeta in Typed |- *.
        destruct (@iargs_ok E fr R cn (Datatypes.S base) args (params h) J [] vs J1 gp O I rt Ln Wa Ndp Na Ty Hp Iv Ia O0 N1)
          as (I1 & Sm & _ & X1 & Gds & _).
        pose proof (iargs_agrees _ _ _ _ _ _ Ln Ia O0 N1) as Ra.
        destruct (rdargs_typed Ln Wa Ty Hp Ra) as (Ty1 & _ & Vs). cbn [fst snd] in Ty1, Vs.
        set (fr' := Datatypes.S base) in *. set (R' := V (HRes fr cn) 0) in *.
        match goal with |- context [imark chk fr' R' ?J0] => set (Je0 := J0) in * end. set (Je := imark chk fr' R' Je0) in *.
        assert (Ie : Inv E fr' R' (ie Je0) (is_ Je0) (ig Je0)).
        { cbn [Je0 ie is_ ig]. apply (@enter E P fr R cn fr' R' h vs (ie J1) (is_ J1) (ig J1) gp I1 Gds).
          intros p Ip Cr z Z. apply Na. unfold argE. apply in_flat_map.
          assert (Ex : exists a0, In (p, a0) (combine (params h) args)).
          { clear - Ln Ip. revert args Ln. induction (params h) as [|q qs IHq]; intros args Ln; [destruct Ip|]. destruct args as [|a0 r]; [discriminate Ln|].
            injection Ln as Ln. destruct Ip as [->|Ip]; [exists a0; left; reflexivity|]. destruct (IHq Ip r Ln) as (a1 & K). exists a1. right. exact K. }
          destruct Ex as (a0 & Ia0). exists (p, a0). split; [exact Ia0|]. cbn [fst snd]. rewrite Cr. apply in_or_app. right. exact Z. }
        assert (Be : ibad Je = None) by (apply mark_ok; [exact Ie|exact B1]).
        assert (Ae : Al fr' R' (infer P h) (ret h) Je).
        { exists O. cbn [Je imark ie is_ ig Je0]. split; [exact (callee_typed Fo Fg Vs)|]. split; [exact (TyH_hsame (s:=is_ J) Sm Hp)|exact Ie]. }
        set (Pm' := map fst (params h)) in *.
        assert (Se : Sc Pm' (ie Je)).
        { cbn [Je imark ie Je0]. constructor; unfold dns; cbn [ev eo decl map].
          - intros u [K|[]]. right. unfold keys in K. apply in_map_iff in K as ([k0 y] & <- & K). cbn [fst].
            apply bind_In in K as [[]|(t & K)]. unfold Pm'. apply in_combine_l in K. exact (in_map fst _ _ K).
          - apply bind_nodup. constructor.
          - constructor.
          - intros d0 []. }
        rewrite Resolve.dnums_blk in Ndb, Disj. unfold Resolve.dnl in Ndb, Disj.
        assert (Ahe : ahead Pm' (ie Je) (flat_map Resolve.dnums (body h))).
        { intros u Iu. split; [cbn [Je imark ie Je0]; unfold dns; cbn [decl map]; auto|exact (Disj u Iu)]. }
        assert (Fb : Forall (body_ok P (infer P h) (ret h)) (body h)) by (apply Forall_forall; exact (fo_body Fo)).
        assert (Oe : iok Je = true) by reflexivity.
        pose proof (@list_ok f IH d fr' R' (infer P h) (ret h) Pm' (body h) fr' 1 Je (conj (le_0_n _) eq_refl) Fb (fun y Iy => ltac:(eapply Ap; eassumption)) Nb Ndb Ae Se Ahe Be Oe) as (B2 & Q2).
        unfold igo in B2, Q2.
        match type of B2 with ibad ?X = None => set (J2 := X) in * end.
        destruct (negb (iok J2)) eqn:N2. { apply Stop; [exact B2|]. apply negb_true_iff in N2. exact N2. }
        apply negb_false_iff in N2. destruct (Q2 N2) as ((O2 & Ty2 & Hp2 & I2) & _ & _ & (Ln2 & P2)).
        cbn [Je imark ie is_ ig Je0] in Ln2, P2.
        destruct (mfold (fun (po:nat*nat) (_:unit) => kill (snd po)) (eo (ie J2)) tt (is_ J2)) as [[u|] s3] eqn:Kl.
        2: { apply Stop; [exact B2|reflexivity]. }
        pose proof (kill_all_csub _ Kl) as Sub.
        assert (Sub' : csubO (is_ J2) s3).
        { destruct Sub as (a1 & a2 & a3 & a5 & a4). repeat split; auto. intros o ob' K. destruct (a4 _ _ K) as (ob & K0 & Ic). exists ob. split; [exact K0|].
          clear - K Kl K0. assert (Q : forall (l:list (nat*nat)) s s' u0, mfold (fun (po:nat*nat) (_:unit) => kill (snd po)) l u0 s = (Some tt, s') ->
              forall o0 ob0, alook (objt s') o0 = Some ob0 -> exists ob1, alook (objt s) o0 = Some ob1 /\ cells ob0 = cells ob1 /\ named ob0 = named ob1).
          { induction l as [|x r IHr]; intros s s' u0 H o0 ob0 H0; cbn [mfold] in H; [unfold mret in H; injection H; intros; subst; eauto|]. unfold mbind in H.
            destruct (kill (snd x) s) as [[[]|] s1] eqn:Kk; [|discriminate H]. destruct (IHr _ _ _ H _ _ H0) as (ob1 & A1 & C1 & D1).
            unfold kill, modobj in Kk. destruct (alook (objt s) (snd x)) as [obx|] eqn:X; [|discriminate Kk]. injection Kk as <-. cbn [objt] in A1.
            rewrite alook_aset_ in A1. destruct (Nat.eqb_spec (snd x) o0) as [<-|]; [injection A1 as <-; exists obx; auto|eauto]. }
          destruct u. destruct (Q _ _ _ _ Kl _ _ K) as (ob1 & A1 & C1 & D1). assert (ob1 = ob) by congruence. subst. rewrite C1, D1. auto. }
        assert (Past : gpast (nid (is_ J1)) (ig J1) (ig J2)) by exact P2.
        assert (N3 : nid (is_ J1) <= nid (is_ J2)) by exact Ln2.
        pose proof (@rejoin E fr R fr' R' (ie J1) (ie J2) (is_ J1) (is_ J2) s3 (ig J1) (ig J2) I1 I2 Past N3 Sub') as I3.
        set (back := gback (ig J1) (ig J2)) in *.
        assert (N13 : nid (is_ J) <= nid s3). { destruct Sm as (_ & q1 & _). destruct Sub as (q2 & _). lia. }
        assert (P3 : gpast (nid (is_ J)) (ig J) back).
        { apply (@gpast_trans (nid (is_ J)) (nid (is_ J1)) (ig J) (ig J1) back); [destruct Sm as (_ & q1 & _); lia|apply gext_past, X1|exact Past]. }
        assert (Al1 : forall e1, ie J1 = e1 -> True) by auto.
        assert (Af : after Pm (Resolve.dnums (SCall dsts f0 args)) (ie J) (ie J1)).
        { assert (V0 : vle (ie J) (ie J1)).
          { clear - Ra. revert Ra. generalize (ie J) (is_ J) (params h). generalize (ie J1) (is_ J1). revert vs.
            induction args as [|a r IHr]; intros vs e1 s1 e s ps Ra; cbn [rdargs] in Ra.
            - unfold mret in Ra. injection Ra as _ <- _. apply vle_refl.
            - unfold mbind in Ra. destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] s0] eqn:Rd; [|discriminate Ra].
              destruct (rdargs r (tl ps) (snd xe) s0) as [[yr|] s4] eqn:Rc; [|discriminate Ra]. unfold mret in Ra. injection Ra as _ Q1' Q2'.
              destruct yr as [vs' e2]. cbn [snd] in Q1'. subst. exact (vle_trans (vle_rdt _ _ _ _ Rd) (IHr _ _ _ _ _ _ Rc)). }
          exact (@vle_after Pm (Resolve.dnums (SCall dsts f0 args)) _ _ S V0). }
        assert (Done : forall J', ibad J' = None -> (iok J' = true -> Inv E fr R (ie J') (is_ J') (ig J') /\ Sc Pm (ie J') /\ decl (ie J') = decl (ie J)
                          /\ past J J') -> (iok J' = true -> exists O', TyE O' I rt (ie J') /\ TyH O' (is_ J')) ->
                          Post fr R I rt Pm (Resolve.dnums (SCall dsts f0 args)) false J J').
        { intros J' Bq Q Ty'. split; [exact Bq|]. intro H. destruct (Q H) as (Iq & Sq & Dq & Pq). destruct (Ty' H) as (O' & T1 & T2).
          split; [exists O'; auto|]. split; [|split; [discriminate|exact Pq]]. split; [exact Sq|]. exists []. rewrite app_nil_r. split; [exact Dq|intros z []]. }
        assert (S1 : Sc Pm (ie J1) /\ decl (ie J1) = decl (ie J)).
        { destruct Af as (X & _). split; [exact X|]. clear - Ra. revert Ra. generalize (ie J) (is_ J) (params h). generalize (ie J1) (is_ J1). revert vs.
          induction args as [|a r IHr]; intros vs e1 s1 e s ps Ra; cbn [rdargs] in Ra.
          - unfold mret in Ra. injection Ra as _ <- _. reflexivity.
          - unfold mbind in Ra. destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] s0] eqn:Rd; [|discriminate Ra].
            destruct (rdargs r (tl ps) (snd xe) s0) as [[yr|] s4] eqn:Rc; [|discriminate Ra]. unfold mret in Ra. injection Ra as _ Q1' Q2'.
            destruct yr as [vs' e2]. cbn [snd] in Q1'. subst. rewrite (IHr _ _ _ _ _ _ Rc). exact (proj1 (proj2 (vle_rdt _ _ _ _ Rd))). }
        destruct S1 as (S1 & D1).
        set (Jp := mkI (ie J1) s3 back (ibad J2) true (isteps J2)).
        assert (Plain : iok (imark chk fr R Jp) = true ->
                  (iok (imark chk fr R Jp) = true -> exists O', TyE O' I rt (ie (imark chk fr R Jp)) /\ TyH O' (is_ (imark chk fr R Jp))) ->
                  Post fr R I rt Pm (Resolve.dnums (SCall dsts f0 args)) false J (imark chk fr R Jp)).
        { intros _ Ty'. apply Done; [apply mark_ok; [exact I3|exact B2]| |exact Ty']. intros _. cbn [Jp imark ie is_ ig].
          split; [exact I3|]. split; [exact S1|]. split; [exact D1|]. split; [exact N13|exact P3]. }
        destruct dsts as [|v0 vr]; [apply Plain; [reflexivity|]; intro H; exact (Typed _ eq_refl H)|].
        destruct (eret (ie J2)) as [rv|] eqn:Er; [|apply Stop; [exact B2|reflexivity]].
        destruct (irecv fr (gr (ig J2)) 0 (v0 :: vr) rv (ie J1) s3 back) as [[[e2|] s4] g3] eqn:Ir; [|apply Stop; [exact B2|reflexivity]].
        assert (Gr : forall j x, nth_error rv j = Some x -> good E back R' (nth (0+j) (gr (ig J2)) None) x)
          by (intros j x N; exact (@ir _ E fr' R' (ie J2) (is_ J2) (ig J2) I2 rv j x Er N)).
        assert (Fl : forall j vv x, nth_error (v0 :: vr) j = Some vv -> nth_error rv j = Some x -> managedv (conv (vtk (ie J1) vv) x) <> None ->
                   flow E R' (V (HVar fr vv) 0) (V (HVar fr vv) 0)).
        { intros j vv x Nv Nx M. apply flow_copy; [exact (conj (le_0_n _) eq_refl)|apply depth0|].
          apply Nat.leb_le in Ld.
          destruct (@forallb_nth (fun p => asg (Some (snd p)) (tlookup (vars I) (fst p))) (v0 :: vr) (ret_tys (ret h)) j vv Ld Wr Nv) as (t0 & Rt & As).
          cbn [fst snd] in As. destruct (asg_some _ _ As) as (a0 & b0 & Ra0 & Vv & Ab). injection Ra0 as <-.
          assert (Cr : carries (tlookup (vars I) vv) = true).
          { destruct (managedv (conv (vtk (ie J1) vv) x)) as [l0|] eqn:My; [|contradiction].
            pose proof (@te_ret _ _ _ _ _ Ty2 rv j x Er Nx) as Kr. change (ret_ty (ret h) j) with (nth_error (ret_tys (ret h)) j) in Kr. rewrite Rt in Kr.
            assert (Ky : kinded O2 (Some b0) (conv (vtk (ie J1) vv) x)).
            { unfold vtk. rewrite (te_vars Ty1), Vv. exact (conv_kinded Kr Ab). }
            rewrite Vv. exact (carries_val _ _ _ Ky My). }
          intros z Z. apply Nr. unfold resE. destruct (ret h) as [t1|] eqn:Rh; [|destruct j; discriminate Rt].
          apply in_flat_map. exists vv. split; [exact (nth_error_In _ _ Nv)|]. rewrite Cr. exact Z. }
        destruct (@irecv_inv E fr R R' Pm (gr (ig J2)) (v0 :: vr) rv 0 (ie J1) s3 back e2 s4 g3 I3 S1 Gr Fl Ir) as (-> & I5 & X4 & S5 & D5).
        apply Done; [apply mark_ok; [exact I5|exact B2]| |intro H; exact (Typed _ eq_refl H)]. intros _. cbn [imark ie is_ ig].
        split; [exact I5|]. split; [exact S5|]. split; [congruence|]. split; [exact N13|].
        apply (@gpast_trans (nid (is_ J)) (nid (is_ J)) (ig J) back g3 (le_n _) P3). apply gext_past. exact X4.
      + (* SLab *)
        assert (Ab : arity P (SBlk b)).
        { intros v g args h Iz Fg. apply (Ar v g args h); [|exact Fg]. destruct Iz as [Iz|Iz]; [discriminate Iz|right; exact Iz]. }
        destruct (IH (SBlk b) dep fr base cn R I rt Pm J DR (body_ok_lab Bo) Ab ltac:(rewrite needsT_lab in Ne; exact Ne) Nd A S Ah B O0) as (B1 & Q1). cbv zeta.
        set (J1 := iexec P chk f fr base cn R dep (SBlk b) J) in *.
        destruct (negb (iok J1)) eqn:N. { split; [exact B1|]. intro Q. rewrite Q in N. discriminate N. }
        apply negb_false_iff in N. split; [exact B1|]. intros _. destruct (Q1 N) as ((O & T1 & H1 & I1) & (S1 & l1 & Dq & Il) & D1 & P1).
        split; [exists O; split; [exact (TyE_label l T1)|split; [exact H1|exact (inv_label l I1)]]|].
        split; [split; [destruct S1; constructor; assumption|exists l1; split; [exact Dq|exact Il]]|]. split; [exact D1|exact P1].
  Qed.
End Run.

(* ---------- the root ---------- *)
Lemma alook_init : forall (F:nat -> node) n s i, s <= i -> i < s + n -> alook (map (fun k => (S k, F (S k))) (seq s n)) (S i) = Some (F (S i)).
Proof. intros F. induction n as [|n IH]; intros s i L U; [lia|]. cbn [seq map alook]. destruct (Nat.eqb_spec (S s) (S i)) as [Q|Q]; [rewrite Q; reflexivity|]. apply IH; lia. Qed.
Lemma init_alpha_some : forall s o, 1 <= o -> o <= litid s -> alook (init_alpha s) o = Some (slot0 (litid s) o).
Proof. intros s o A B. destruct o as [|i]; [lia|]. unfold init_alpha. apply (alook_init (slot0 (litid s))); lia. Qed.
Lemma init_inv : forall E fr R n chs e, ev e = [] -> eo e = [] -> decl e = [] -> eret e = None ->
  Inv E fr R e (init_stn n chs) (g0 (init_alpha (init_stn n chs))).
Proof. intros E fr R n chs e A B C D. set (s := init_stn n chs).
  assert (Cells : forall o ob, alook (objt s) o = Some ob -> cells ob = []).
  { intros o ob H. apply alook_In in H. cbn [s init_stn objt] in H. destruct H as [H|H]; [injection H as _ <-; reflexivity|].
    apply in_app_iff in H as [H|[H|[]]]; [|injection H as _ <-; reflexivity].
    unfold static_objs in H. apply in_map_iff in H as (k & H & _). injection H as _ <-. reflexivity. }
  constructor.
  - intros v x H. rewrite A in H. discriminate H.
  - intros o ob q x H K. rewrite (Cells _ _ H) in K. discriminate K.
  - intros o ob H. rewrite (Cells _ _ H). constructor.
  - intros xs j x H. rewrite D in H. discriminate H.
  - intros v oid H. rewrite B in H. discriminate H.
  - intros d H. rewrite C in H. destruct H.
  - intros i T H. discriminate H.
  - intros o a H. cbn [g0 ga] in H. apply alook_In in H. unfold init_alpha in H. apply in_map_iff in H as (k & H & K). injection H as <- <-.
    apply in_seq in K. unfold slot0. destruct (plain_id (S (S n)) (S k)) eqn:Pl.
    + split; [split; [exact (le_0_n 2)|reflexivity]|]. split; [cbn [s init_stn litid nid] in *; lia|right; right; split; [reflexivity|exact Pl]].
    + split; [split; cbn; [lia|reflexivity]|]. split; [cbn [s init_stn litid nid] in *; lia|left; reflexivity].
  - intros j a H. discriminate H.
  - intros k L. cbn [g0 ga]. apply init_alpha_some; unfold stid in *; [lia|cbn [s init_stn litid] in *; lia].
  - cbn [g0 ga]. rewrite init_alpha_some by (cbn [s init_stn litid gid]; lia). reflexivity.
  - cbn [s init_stn litid gid nid]. lia. Qed.

End WithTable.

(** DanglingTrace.v -- a run that dangles has in its trace a dereference, after the end of an object, of a token of it ([DT]).  The facts that carry it
    ([Alv], at the boundaries of the walk): every object that [Sem] counts as ended has its [EEnd] in the trace, is above the static objects,
    and no binding, in force or hidden, designates it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Permutation.
From Staccato Require Import Syntax Sem Wf Trace TraceProof TraceSem SimInv CoreInv PlaceLemma SimpleStmts FrameWalk RunKinds TypedTrace.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition DT (tr:trace) : Prop :=
  exists i j t o, i < j /\ j < length tr /\ nth_error tr i = Some (EEnd o) /\ In t (derefs tr j) /\ tok tr t = true /\ fst (des tr t) = o.

(* ---------- the facts ---------- *)
Definition eids (e:env) (ds:list dent) : list nat := map snd (eo e) ++ somes (map dso ds).
Record Al (tr:trace) (sg:Sem.st) (ids:list nat) : Prop := {
  al_dang : dang sg = false;
  al_dead : forall o ob, alook (objt sg) o = Some ob -> alive ob = false -> In (EEnd (oobj o)) tr /\ ~ In o ids /\ litid sg < o;
  al_nodup : NoDup ids;
  al_ids : forall o, In o ids -> litid sg < o <= nid sg;
  al_lit : litid sg <= nid sg; al_gid : gid sg <= litid sg;
  al_heap : forall o ob, alook (objt sg) o = Some ob -> o <= nid sg }.
Definition Alv (tr:trace) (sg:Sem.st) (e:env) (H:list nat) : Prop := Al tr sg (eids e (decl e) ++ H) /\ NoDup (map fst (eo e)).

(** what a step that ends no object keeps *)
Definition Rl (s s':Sem.st) : Prop :=
  dang s' = dang s /\ nid s <= nid s' /\ litid s' = litid s /\ gid s' = gid s /\
  (forall o ob', alook (objt s') o = Some ob' -> (exists ob, alook (objt s) o = Some ob /\ alive ob' = alive ob) \/ (alive ob' = true /\ nid s < o /\ o <= nid s')).
Lemma Rl_same : forall s s', objt s' = objt s -> nid s' = nid s -> litid s' = litid s -> gid s' = gid s -> dang s' = dang s -> Rl s s'.
Proof. intros s s' A B C D E. unfold Rl. rewrite A, B, C, D, E. repeat split; auto. intros o ob H. left. eauto. Qed.
Lemma Rl_refl : forall s, Rl s s. Proof. intros. apply Rl_same; reflexivity. Qed.
Lemma Rl_trans : forall a b c, Rl a b -> Rl b c -> Rl a c.
Proof. intros a b c (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5). split; [congruence|]. split; [lia|]. split; [congruence|]. split; [congruence|].
  intros o ob H. destruct (B5 _ _ H) as [(ob1&H1&E1)|(L&N&M)].
  - destruct (A5 _ _ H1) as [(ob0&H0&E0)|(L&N&M)]; [left; exists ob0; split; [exact H0|congruence]|right; split; [congruence|split; [exact N|lia]]].
  - right. split; [exact L|split; lia]. Qed.
Lemma al_Rl : forall tr l s s' ids, Al tr s ids -> Rl s s' -> Al (tr ++ l) s' ids.
Proof.
  intros tr l s s' ids A (R1&R2&R3&R4&R5). destruct A as [D Dd Nd Ids Lit Gid Hp]. constructor.
  - congruence.
  - intros o ob H Al_. destruct (R5 _ _ H) as [(ob0&H0&E)|(L&_)]; [|congruence]. destruct (Dd _ _ H0) as (A1&A2&A3); [congruence|].
    split; [apply in_or_app; auto|]. split; [exact A2|congruence].
  - exact Nd.
  - intros o I. rewrite R3. pose proof (Ids _ I). lia.
  - lia.
  - congruence.
  - intros o ob H. destruct (R5 _ _ H) as [(ob0&H0&_)|(_&_&M)]; [pose proof (Hp _ _ H0); lia|exact M].
Qed.

(* ---------- [Sem]'s steps that end no object ---------- *)
Definition pres {A} (m:M A) : Prop := forall s x s', m s = (Some x, s') -> Rl s s'.
Lemma pres_bind : forall {A B} (m:M A) (k:A -> M B), pres m -> (forall x, pres (k x)) -> pres (mbind m k).
Proof. intros A B m k Hm Hk s x s' H. unfold mbind in H. destruct (m s) as [[y|] s1] eqn:E; [|discriminate].
  exact (Rl_trans _ _ _ (Hm _ _ _ E) (Hk _ _ _ _ H)). Qed.
Lemma pres_ret : forall {A} (x:A), pres (mret x). Proof. intros A x s y s' H. unfold mret in H. injection H as _ <-. apply Rl_refl. Qed.
Lemma pres_abort : forall {A}, pres (@mabort A). Proof. intros A s y s' H. discriminate. Qed.
Lemma pres_deref : forall {A}, pres (@deadderef A). Proof. intros A s y s' H. discriminate. Qed.
Lemma pres_tick : pres tick. Proof. intros s y s' H. unfold tick in H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_use : forall b t l, pres (add_use b t l). Proof. intros b t l s y s' H. unfold add_use, mmod in H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_write : forall t l lm f, pres (add_write t l lm f). Proof. intros t l lm f s y s' H. unfold add_write, mmod in H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_prem : pres set_prem. Proof. intros s y s' H. unfold set_prem, mmod in H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_mget : pres mget. Proof. intros s y s' H. unfold mget in H. injection H as _ <-. apply Rl_refl. Qed.
Lemma pres_choose_any : pres choose_any. Proof. intros s y s' H. unfold choose_any in H. destruct (Sem.ch s); injection H as _ <-; apply Rl_same; reflexivity. Qed.
Lemma pres_any_place : forall l, pres (any_place l). Proof. intros l s y s' H. made H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_choose : forall n, pres (choose n). Proof. intros n s y s' H. unfold choose in H. destruct (Sem.ch s); injection H as _ <-; apply Rl_same; reflexivity. Qed.
Lemma pres_freshM : pres freshM. Proof. intros s y s' H. unfold freshM in H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_newlease : forall l f, pres (newlease l f).
Proof. intros l f s y s' H. unfold newlease, mbind, tick in H. injection H as _ <-. apply Rl_same; reflexivity. Qed.
Lemma pres_getobj : forall i, pres (getobj i).
Proof. intros i s y s' H. unfold getobj in H. destruct (alook (objt s) i); [|discriminate]. injection H as _ <-. apply Rl_refl. Qed.
Lemma pres_modobj : forall i f, (forall ob, alive (f ob) = alive ob) -> pres (modobj i f).
Proof. intros i f Hf s y s' H. unfold modobj in H. destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection H as _ <-.
  unfold Rl. cbn. repeat split; auto. intros o ob' Q. rewrite alook_aset in Q. destruct (Nat.eqb_spec i o) as [->|N].
  - injection Q as <-. left. exists ob. split; [exact E|apply Hf].
  - left. eauto. Qed.
Lemma pres_store : forall i k v f, pres (store_cell i k v f). Proof. intros. apply pres_modobj. reflexivity. Qed.
Lemma pres_del : forall i k, pres (del_cell i k). Proof. intros. apply pres_modobj. reflexivity. Qed.
Lemma pres_bump : forall i, pres (bump_mng i). Proof. intros. apply pres_modobj. reflexivity. Qed.
Lemma pres_mkobj : forall b t, pres (mkobj b t).
Proof. intros b t s y s' H. unfold mkobj in H. injection H as _ <-. unfold Rl. cbn. repeat split; auto. intros o ob Q. rewrite alook_aset in Q.
  destruct (Nat.eqb_spec (S (nid s)) o) as [<-|N]; [injection Q as <-; right; cbn; repeat split; lia|left; eauto]. Qed.
Lemma pres_elems : forall p, pres (elems p).
Proof. induction p as [|f r IH]; cbn [elems]; [apply pres_ret|]. destruct (Nat.eqb f fE); repeat (apply pres_bind; [|intros ?]); auto using pres_ret, pres_choose, pres_choose_any. Qed.
Lemma pres_elems_pl : forall pl, pres (elems_pl pl).
Proof. induction pl as [o p|v p|c IH p]; cbn [elems_pl]; repeat (apply pres_bind; [|intros ?]); auto using pres_ret, pres_elems. Qed.
Lemma pres_rd : forall e v b, pres (rd e v b).
Proof. intros e v b. unfold rd. destruct (alook (ev e) v) as [[|]|]; try apply pres_abort;
  repeat (apply pres_bind; [|intros ?]); auto using pres_tick, pres_use, pres_ret. Qed.
Lemma pres_rdt : forall e v tk, pres (rdt e v tk).
Proof. intros e v tk. unfold rdt. destruct (alook (ev e) v) as [[|]|]; try apply pres_abort;
  repeat (apply pres_bind; [|intros ?]); auto using pres_tick, pres_use, pres_ret. Qed.
Lemma pres_thru : forall q p, pres (thru q p).
Proof. intros q p. unfold thru. destruct q as [|k [o p0] lam f]; [apply pres_abort|]. destruct k; try apply pres_abort;
  (apply pres_bind; [apply pres_getobj|intros ob; destruct (alive ob); auto using pres_ret, pres_deref]). Qed.
Lemma pres_res_old : forall e pl, pres (res_old e pl).
Proof. intros e. induction pl as [o p|v p|c IH p]; cbn [res_old].
  - destruct (in_force e o); [destruct (alook (eo e) o); auto using pres_ret, pres_abort|]. destruct (isstatn o); [|apply pres_abort].
    apply pres_bind; [apply pres_mget|intros sg]. destruct (Nat.ltb (stid o) (litid sg)); auto using pres_ret, pres_abort.
  - apply pres_bind; [apply pres_rd|intros q_e]. apply pres_thru.
  - apply pres_bind; [exact IH|intros le]. apply pres_bind; [apply pres_getobj|intros ob]. destruct (negb (alive ob)); [apply pres_deref|].
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|]|]; try apply pres_abort.
    repeat (apply pres_bind; [|intros ?]); auto using pres_tick, pres_use, pres_thru, pres_ret. Qed.
Lemma pres_res : forall e pl, pres (res e pl).
Proof. intros. unfold res. apply pres_bind; [apply pres_elems_pl|intros; apply pres_res_old]. Qed.
Lemma pres_define : forall e v x, pres (define e v x).
Proof. intros. unfold define. destruct (in_force e v); auto using pres_ret, pres_abort. Qed.
Lemma pres_rdrets : forall vs i e, pres (rdrets e i vs).
Proof. induction vs as [|w r IH]; intros i e; cbn [rdrets]; [apply pres_ret|]. apply pres_bind; [apply pres_rdt|intro]. apply pres_bind; [apply IH|intro]. apply pres_ret. Qed.
End WithTable.
Ltac ps := repeat first
  [ apply pres_any_place | apply pres_choose_any | apply pres_res | apply pres_newlease | apply pres_rd | apply pres_rdt | apply pres_define | apply pres_getobj | apply pres_store | apply pres_del
  | apply pres_bump | apply pres_mkobj | apply pres_freshM
  | apply pres_bind; [|intros ?] | apply pres_ret | apply pres_abort | apply pres_deref | apply pres_tick | apply pres_use | apply pres_write
  | apply pres_prem | apply pres_mget | apply pres_elems_pl | apply pres_res_old | apply pres_rdrets | apply pres_elems | progress unfold raw_loc_
  | match goal with |- pres (match ?x with _ => _ end) => destruct x end
  | match goal with |- pres (if ?c then _ else _) => destruct c end ].
Section WithTable.
Context {TB:Table}.
(** a statement that is no compound ends no object *)
Lemma leaf_Rl : forall P f x e sg e' sg', leaf x = true -> exec_s P (S f) x e sg = (Some e', sg') -> Rl sg sg'.
Proof.
  intros P f x e sg e' sg' L H. assert (Pm : pres (exec_s P (S f) x e)).
  { destruct x; try discriminate L; cbn [exec_s]; ps. }
  exact (Pm _ _ _ H).
Qed.
(** ... and keeps the objects of the bindings, but where it declares *)
Lemma leaf_env : forall P f x O I rt e sg e' sg', leaf x = true -> wf_stmt P I rt x = true -> (forall v t, x <> SObj v t) -> (forall v t, x <> SDecl v t) ->
  TyE O I rt e -> exec_s P (S f) x e sg = (Some e', sg') -> eo e' = eo e /\ decl e' = decl e.
Proof.
  intros P f x O I rt e sg e' sg' L W No Nd E H.
  assert (Df : forall e1 v y s1 e2 s2, define e1 v y s1 = (Some e2, s2) -> eo e2 = eo e1 /\ decl e2 = decl e1).
  { intros e1 v y s1 e2 s2 D. destruct (define_spec _ _ _ _ _ _ D) as [-> _]. split; reflexivity. }
  assert (Mv : forall w tk s xe s1, rdt e w tk s = (Some xe, s1) -> eo (snd xe) = eo e /\ decl (snd xe) = decl e).
  { intros w tk s xe s1 R. destruct (rdt_spec _ _ _ _ _ _ R) as (y&_&_&_&->). destruct (xfer tk y); split; reflexivity. }
  assert (Ru : forall w s xe s1, rd e w false s = (Some xe, s1) -> snd xe = e).
  { intros w s [y e1] s1 R. destruct (rd_spec_ _ _ _ R) as (_&_&Q&_). exact Q. }
  assert (Rs : forall vs i e0 s0 ys s1, rdrets e0 i vs s0 = (Some ys, s1) -> eo (snd ys) = eo e0 /\ decl (snd ys) = decl e0).
  { induction vs as [|w r IH]; intros i e0 s0 ys s1 R; cbn [rdrets] in R; [unfold mret in R; injection R as <- _; split; reflexivity|].
    unfold mbind at 1 in R. destruct (rdt e0 w (tkind (ret_ty (ert e0) i)) s0) as [[xe|] s2] eqn:R1; [|discriminate R].
    unfold mbind at 1 in R. destruct (rdrets (snd xe) (S i) r s2) as [[yr|] s3] eqn:R2; [|discriminate R]. unfold mret in R. injection R as <- _. cbn [snd].
    destruct (rdt_spec _ _ _ _ _ _ R1) as (y&_&_&_&Q). destruct (IH _ _ _ _ _ R2) as [A B]. rewrite A, B, Q. destruct (xfer (tkind (ret_ty (ert e0) i)) y); split; reflexivity. }
  destruct x; try discriminate L; cbn [wf_stmt] in W; try discriminate W; try (exfalso; eapply No; reflexivity); try (exfalso; eapply Nd; reflexivity);
    cbn [exec_s] in H; unfold mbind in H;
    try (match type of H with context [rdrets e 0 ?vs0 ?s0] => let R := fresh "R" in destruct (rdrets e 0 vs0 s0) as [[?|] ?] eqn:R; [apply Rs in R; destruct R|discriminate] end;
         unfold mret in H; injection H as <- _; split; cbn [eo decl]; assumption);
    try (match type of H with context [rd e ?w false ?s] => let R := fresh in destruct (rd e w false s) as [[?|] ?] eqn:R; [apply Ru in R|discriminate] end;
         made H; unfold freshM in H; cbv beta iota in H; apply Df in H; destruct H; split; congruence);
    try (match type of H with context [rdt e ?w (rtk e) ?s] => let R := fresh in destruct (rdt e w (rtk e) s) as [[?|] ?] eqn:R; [apply Mv in R; destruct R|discriminate] end;
         unfold mret in H; injection H as <- _; split; cbn [eo decl]; assumption);
    made H; repeat match type of H with
      | context [rdt e ?w ?tk ?s] => let R := fresh "R" in destruct (rdt e w tk s) as [[?|] ?] eqn:R; [apply Mv in R; destruct R|discriminate]
      | define _ _ _ _ = _ => apply Df in H; destruct H; split; congruence
      | mret _ _ = _ => unfold mret in H; injection H as <- _; split; (reflexivity || congruence)
      | (Some _, _) = _ => injection H as <- _; split; (reflexivity || congruence)
      | context [match ?m with (_, _) => _ end] => destruct m as [[?|] ?]; [|discriminate]
      | context [if ?c then _ else _] => destruct c; try (unfold deadderef in H; discriminate)
      | context [match ?y with _ => _ end] => destruct y; try (unfold mabort in H; discriminate)
      end; cbn [eo decl]; split; congruence.
Qed.

(* ---------- the end of objects ---------- *)
Lemma kill_spec : forall i s u s', kill i s = (Some u, s') -> dang s' = dang s /\ nid s' = nid s /\ litid s' = litid s /\ gid s' = gid s /\
  (forall o ob', alook (objt s') o = Some ob' -> (o = i /\ alive ob' = false /\ o <= nid s) \/ (o <> i /\ alook (objt s) o = Some ob') \/ (o = i /\ alive ob' = false)).
Proof. intros i s u s' H. unfold kill, modobj in H. destruct (alook (objt s) i) as [ob|]; [|discriminate]. injection H as _ <-. cbn.
  repeat split. intros o ob' Q. rewrite alook_aset in Q. destruct (Nat.eqb_spec i o) as [->|N]; [injection Q as <-; right; right; auto|right; left; auto]. Qed.
Lemma al_kill : forall tr i s u s' ids ids', Al tr s (i :: ids) -> kill i s = (Some u, s') -> ids' = ids -> Al (tr ++ [EEnd (oobj i)]) s' ids'.
Proof.
  intros tr i s u s' ids ids' A K ->. destruct A as [D Dd Nd Ids Lit Gid Hp]. destruct (kill_spec _ _ _ _ K) as (K1&K2&K3&K4&K5).
  inversion Nd as [|? ? Ni Nr]; subst. destruct (Ids i (or_introl eq_refl)) as [Li Ni_].
  constructor.
  - congruence.
  - intros o ob H F. destruct (K5 _ _ H) as [(->&_)|[(Ne&H0)|(->&_)]].
    + split; [apply in_or_app; right; left; reflexivity|]. split; [exact Ni|congruence].
    + destruct (Dd _ _ H0 F) as (A1&A2&A3). split; [apply in_or_app; auto|]. split; [intros J; apply A2; right; exact J|congruence].
    + split; [apply in_or_app; right; left; reflexivity|]. split; [exact Ni|congruence].
  - exact Nr.
  - intros o J. rewrite K2, K3. apply Ids. right. exact J.
  - congruence.
  - congruence.
  - intros o ob H. rewrite K2. destruct (K5 _ _ H) as [(->&_)|[(_&H0)|(->&_)]]; [exact Ni_|eauto|exact Ni_].
Qed.
Lemma al_perm : forall tr s a b, Al tr s a -> Permutation a b -> Al tr s b.
Proof. intros tr s a b [D Dd Nd Ids Lit Gid Hp] P. constructor; auto.
  - intros o ob H F. destruct (Dd _ _ H F) as (A1&A2&A3). split; [exact A1|]. split; [|exact A3]. intros J. apply A2. exact (Permutation_in _ (Permutation_sym P) J).
  - exact (Permutation_NoDup P Nd).
  - intros o J. apply Ids. exact (Permutation_in _ (Permutation_sym P) J). Qed.
(** one declaration undone: the object that ends is the one of the binding *)
Lemma perm_unbind : forall (m:list (nat*nat)) v o os, NoDup (map fst m) ->
  Permutation (somes [alook m v] ++ map snd (restore m v o) ++ somes os) (map snd m ++ somes (os ++ [o])).
Proof.
  intros m v o os N. rewrite somes_app. destruct o as [c|]; cbn [restore].
  - rewrite app_assoc. eapply perm_trans; [apply Permutation_app_tail; apply Permutation_app_comm|].
    eapply perm_trans; [apply Permutation_app_tail; apply perm_set; exact N|]. cbn [somes flat_map app].
    eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head. rewrite Permutation_app_comm. reflexivity.
  - cbn [somes flat_map app]. rewrite !app_nil_r. destruct (alook m v) as [c0|] eqn:A.
    + cbn [app]. change (c0 :: map snd (adel m v) ++ somes os) with ((c0 :: map snd (adel m v)) ++ somes os). apply Permutation_app_tail. apply perm_take; assumption.
    + rewrite (adel_none _ _ A). reflexivity.
Qed.

Lemma al_kstep : forall tr e s H ds d e1 s1, Al tr s (eids e (ds ++ [d]) ++ H) -> NoDup (map fst (eo e)) -> kstep d e s = (Some e1, s1) ->
  let ends := match alook (eo e) (dn d) with Some oid => [EEnd (oobj oid)] | None => [] end in
  e1 = unbind e d /\ Al (tr ++ ends) s1 (eids e1 ds ++ H) /\ NoDup (map fst (eo e1)).
Proof.
  intros tr e s H ds d e1 s1 A N K. cbv zeta. unfold kstep in K.
  assert (P : Permutation (eids e (ds ++ [d]) ++ H) (somes [alook (eo e) (dn d)] ++ eids (unbind e d) ds ++ H)).
  { unfold eids, unbind. cbn [eo]. rewrite map_app. cbn [map]. rewrite app_assoc. apply Permutation_app_tail. apply Permutation_sym. apply perm_unbind. exact N. }
  assert (Nn : NoDup (map fst (eo (unbind e d)))) by (unfold unbind; cbn [eo]; apply nodup_restore; exact N).
  pose proof (al_perm _ _ _ _ A P) as A'.
  destruct (alook (eo e) (dn d)) as [oid|].
  - unfold mbind in K. destruct (kill oid s) as [[u|] s2] eqn:Kl; [|discriminate]. unfold mret in K. injection K as <- <-.
    split; [reflexivity|]. split; [|exact Nn]. exact (al_kill _ _ _ _ _ _ _ A' Kl eq_refl).
  - unfold mret in K. injection K as <- <-. split; [reflexivity|]. split; [|exact Nn]. rewrite app_nil_r. exact A'.
Qed.
(** the two folds of a scope exit keep the facts *)
Lemma al_fold : forall ents base g tr e s H ef sf, books g tr -> Al tr s (eids e (base ++ ents) ++ H) -> NoDup (map fst (eo e)) ->
  mfold kstep (rev ents) e s = (Some ef, sf) ->
  exists g' tr', fold_left gstep (rev ents) (e, g) = (ef, g') /\ books g' (tr ++ tr') /\ Al (tr ++ tr') sf (eids ef base ++ H) /\ NoDup (map fst (eo ef)).
Proof.
  induction ents as [|d es IH] using rev_ind; intros base g tr e s H ef sf B A N K.
  - cbn [rev mfold] in K. unfold mret in K. injection K as <- <-. rewrite app_nil_r in A. exists g, []. rewrite app_nil_r. auto.
  - rewrite rev_app_distr in K |- *. cbn [rev app mfold] in K |- *. unfold mbind in K. destruct (kstep d e s) as [[e1|] s1] eqn:Ks; [|discriminate].
    rewrite app_assoc in A. destruct (al_kstep _ _ _ _ _ _ _ _ A N Ks) as (-> & A1 & N1). cbn [fold_left].
    set (ends := match alook (eo e) (dn d) with Some oid => [EEnd (oobj oid)] | None => [] end) in *.
    set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
    assert (B2 : books g2 (tr ++ ends)).
    { unfold g2, ends. destruct (alook (eo e) (dn d)); [apply books_emit; exact B|rewrite app_nil_r; exact B]. }
    set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
    change (gstep (e,g) d) with (unbind e d, gunbind g3 (dn d)).
    set (ce := match alook (vm g2) (dn d) with Some c => [EEnd (vobj c)] | None => [] end).
    assert (B3g : books g3 ((tr ++ ends) ++ ce)).
    { unfold g3, ce. destruct (alook (vm g2) (dn d)); [apply books_emit; exact B2|rewrite app_nil_r; exact B2]. }
    assert (B3 : books (gunbind g3 (dn d)) ((tr ++ ends) ++ ce)) by (unfold gunbind; destruct (rev (vstack g3)); exact B3g).
    pose proof (al_Rl _ ce _ _ _ A1 (Rl_refl s1)) as A1'.
    destruct (IH base _ _ _ _ _ _ _ B3 A1' N1 K) as (g'&tr'&Fo&B4&A4&N4). exists g', (ends ++ ce ++ tr'). rewrite !app_assoc. auto.
Qed.
Lemma kill_decl_dang : forall e n0 s s', kill_decl e n0 s = (None, s') -> dang s' = dang s.
Proof.
  intros e n0 s s' K. rewrite kill_decl_eq in K. revert K. generalize (rev (skipn n0 (decl e))). intros l.
  assert (F : forall l e0 s0 r s1, mfold kstep l e0 s0 = (r,s1) -> dang s1 = dang s0).
  { induction l0 as [|d r0 IH]; intros e0 s0 r s1 Q; cbn [mfold] in Q; [unfold mret in Q; injection Q as _ <-; reflexivity|].
    unfold mbind in Q. assert (Ks : forall r1 s2, kstep d e0 s0 = (r1,s2) -> dang s2 = dang s0).
    { intros r1 s2 Kk. unfold kstep in Kk. destruct (alook (eo e0) (dn d)) as [oid|]; [|unfold mret in Kk; injection Kk as _ <-; reflexivity].
      unfold mbind, kill, modobj, mret in Kk. destruct (alook (objt s0) oid); injection Kk as _ <-; reflexivity. }
    destruct (kstep d e0 s0) as [[e1|] s2] eqn:E; [rewrite (IH _ _ _ _ Q); eapply Ks; reflexivity|injection Q as _ <-; eapply Ks; reflexivity]. }
  destruct (mfold kstep l e s) as [[ef|] sf] eqn:M; intros K; [discriminate|]. injection K as <-. exact (F _ _ _ _ _ M). Qed.
(** the end of a scope *)
Lemma alv_leave : forall g tr e s H n0 e2 s2, books g tr -> Alv tr s e H -> n0 <= length (decl e) -> kill_decl e n0 s = (Some e2, s2) ->
  Alv (rev (evs (gkill e n0 g))) s2 e2 H.
Proof.
  intros g tr e s H n0 e2 s2 B [A N] L K. rewrite kill_decl_eq in K. destruct (mfold kstep (rev (skipn n0 (decl e))) e s) as [[ef|] sf] eqn:M; [|discriminate].
  injection K as <- <-. rewrite <- (firstn_skipn n0 (decl e)) in A.
  destruct (al_fold (skipn n0 (decl e)) (firstn n0 (decl e)) g tr e s H ef sf B A N M) as (g'&tr'&Fo&B'&A'&N').
  rewrite gkill_eq, Fo. cbn [snd]. destruct B' as (E&_). rewrite E.
  assert (D : decl ef = decl e).
  { clear - M. revert M. generalize (rev (skipn n0 (decl e))). intros l. revert e s. induction l as [|d r IH]; intros e s M; cbn [mfold] in M.
    - unfold mret in M. injection M as <- _. reflexivity.
    - unfold mbind in M. destruct (kstep d e s) as [[e1|] s1] eqn:K; [|discriminate].
      rewrite (IH _ _ M). unfold kstep in K. destruct (alook (eo e) (dn d)); [unfold mbind in K; destruct (kill n s) as [[?|] ?]; [|discriminate]|]; unfold mret in K; injection K as <- _; reflexivity. }
  split; [|exact N']. cbn [eo decl]. unfold eids in *. cbn [eo]. rewrite D. exact A'.
Qed.
(** the objects of a frame that returns *)
Lemma al_kill_all : forall (l:list (nat*nat)) tr s u s' H, Al tr s (map snd l ++ H) ->
  mfold (fun po (_:unit) => kill (snd po)) l tt s = (Some u, s') -> Al (tr ++ map (fun po => EEnd (oobj (snd po))) l) s' H.
Proof.
  induction l as [|[a o] r IH]; intros tr s u s' H A K; cbn [mfold] in K.
  - unfold mret in K. injection K as _ <-. cbn [map] in *. rewrite app_nil_r. exact A.
  - unfold mbind in K. cbn [snd] in K. destruct (kill o s) as [[u1|] s1] eqn:Kl; [|discriminate]. destruct u1.
    cbn [map snd app] in *. change (EEnd (oobj o) :: map (fun po => EEnd (oobj (snd po))) r) with ([EEnd (oobj o)] ++ map (fun po => EEnd (oobj (snd po))) r).
    rewrite app_assoc. exact (IH _ _ _ _ _ (al_kill _ _ _ _ _ _ _ A Kl eq_refl) K). Qed.
Lemma kill_all_dang : forall (l:list (nat*nat)) s r s', mfold (fun po (_:unit) => kill (snd po)) l tt s = (r, s') -> dang s' = dang s.
Proof. induction l as [|[a o] l IH]; intros s r s' K; cbn [mfold] in K; [unfold mret in K; injection K as _ <-; reflexivity|].
  unfold mbind in K. cbn [snd] in K. assert (Q : forall r1 s1, kill o s = (r1,s1) -> dang s1 = dang s).
  { intros r1 s1 Kl. unfold kill, modobj in Kl. destruct (alook (objt s) o); injection Kl as _ <-; reflexivity. }
  destruct (kill o s) as [[[]|] s1] eqn:Kl; [rewrite (IH _ _ _ K); eapply Q; reflexivity|injection K as _ <-; eapply Q; reflexivity]. Qed.

(* ---------- a dereference of an ended object ---------- *)
(** the way [lc] reads a token of an object that has ended *)
Definition hit (tr tr':trace) (lc:locus) : Prop :=
  exists p ds z o, evl (now (tr ++ tr')) lc = Some (p,ds) /\ In z ds /\ tok (tr ++ tr') z = true /\ fst (des (tr ++ tr') z) = oobj o
    /\ In (EEnd (oobj o)) tr.
Definition ended (sg:Sem.st) (o:nat) : Prop := exists ob, alook (objt sg) o = Some ob /\ alive ob = false.
Definition ids_in (e:env) (ids:list nat) : Prop := forall v o, alook (eo e) v = Some o -> In o ids.

(** through a `Dr` into the ended object *)
Lemma hit_dr : forall tr tr' x pre q p ds o, evl (now (tr ++ tr')) (x, pre ++ Dr :: fields q) = Some (p,ds) -> fst p = oobj o ->
  In (EEnd (oobj o)) tr -> hit tr tr' (x, pre ++ Dr :: fields q).
Proof.
  intros tr tr' x pre q p ds o Ev Fp Ie. pose proof Ev as Ev0. unfold evl in Ev. cbn [fst snd] in Ev. rewrite eval_app in Ev.
  destruct (eval (now (tr ++ tr')) pre (x, []) []) as [[p1 ds1]|]; [|discriminate]. cbn [eval] in Ev.
  destruct (look (sm (now (tr ++ tr'))) p1) as [z|] eqn:L; [|discriminate]. unfold fields in Ev. rewrite eval_F in Ev. injection Ev as <- <-.
  destruct (tok_in_mem _ _ _ L) as [Lz Tz]. exists (papp (dsm (now (tr ++ tr')) z) q), (z :: ds1), z, o.
  split; [exact Ev0|]. split; [left; reflexivity|]. split; [exact Tz|]. split; [|exact Ie].
  replace (des (tr ++ tr') z) with (dsm (now (tr ++ tr')) z) by (unfold now; apply dsm_des; exact Lz). exact Fp.
Qed.
Lemma dead_ref : forall e pl g sg r s1 tr H ids g' lc r' sg1, res_old e pl sg = (Some r, s1) -> ended sg (fst (fst (fst r))) ->
  books g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H -> Al tr sg ids -> ids_in e ids ->
  tres e g pl sg = (g', lc, r', sg1) ->
  exists tr' orig, books g' (tr ++ tr') /\ r' = Some (fst (fst r), orig) /\ sg1 = sg /\ hit tr tr' lc.
Proof.
  intros e pl g sg r s1 tr H ids g' lc r' sg1 Rs (ob&Ob&Dd) B G R U HV HC A Ids T.
  destruct (place_ok e pl g sg r s1 tr H Rs B G R U HV HC) as (g2&lc0&orig&tr'&T'&B'&_&_&_&Ru&_). rewrite T in T'. injection T' as -> -> -> ->.
  exists tr', orig. split; [exact B'|]. split; [reflexivity|]. split; [reflexivity|].
  destruct (al_dead _ _ _ A _ _ Ob Dd) as (Ie&Ni&Lt). destruct Ru as [ds Ev]. change (Trace.st (tr ++ tr') (length (tr ++ tr'))) with (now (tr ++ tr')) in Ev.
  assert (Fp : fst (eloc (fst (fst r))) = oobj (fst (fst (fst r)))) by reflexivity.
  destruct pl as [o p|v p|c p].
  - exfalso. cbn [res_old] in Rs. destruct (in_force e o).
    + destruct (alook (eo e) o) as [oid|] eqn:Q; [|unfold mabort in Rs; discriminate]. unfold mret in Rs. injection Rs as <- _. cbn [fst] in Ni. exact (Ni (Ids _ _ Q)).
    + destruct (isstatn o); [|unfold mabort in Rs; discriminate]. unfold mbind, mget in Rs. destruct (Nat.ltb_spec (stid o) (litid sg)) as [L|L]; [|unfold mabort in Rs; discriminate].
      unfold mret in Rs. injection Rs as <- _. cbn [fst] in Lt. lia.
  - cbn [tres] in T. destruct (alook (ev e) v) as [[|k [o0 q0] lam f]|] eqn:Q.
    1,3: exfalso; congruence.
    assert (Lc : lc0 = (vobj (vc g v), Dr :: fields p)) by (destruct k; congruence). rewrite Lc in Ev |- *. exact (hit_dr tr tr' _ [] p _ ds _ Ev Fp Ie).
  - cbn [tres] in T. destruct (tres e g c sg) as [[[g1 lc1] r1] s2]. destruct r1 as [[l1 o1]|]; [|exfalso; congruence].
    destruct (cellv s2 l1) as [[|k [o0 q0] lam f]|]; try (exfalso; congruence).
    destruct (tload g1 lc1) as [g3 lc2].
    assert (Lc : lc0 = (fst lc2, snd lc2 ++ Dr :: fields p)) by (destruct k; congruence). rewrite Lc in Ev |- *.
    exact (hit_dr tr tr' _ _ p _ ds _ Ev Fp Ie).
Qed.
Lemma thru_dead : forall q p s s1, thru q p s = (None, s1) -> dang s = false -> dang s1 = true ->
  exists k o p0 lam f ob, q = VRef k (o,p0) lam f /\ k <> KR /\ alook (objt s) o = Some ob /\ alive ob = false.
Proof.
  intros q p s s1 H D D1. unfold thru in H. destruct q as [|k [o p0] lam f]; [unfold mabort in H; injection H as <-; congruence|].
  destruct k; try (unfold mabort in H; injection H as <-; congruence);
    (unfold mbind, getobj in H; destruct (alook (objt s) o) as [ob|] eqn:E; [|injection H as <-; congruence];
     destruct (alive ob) eqn:Al_; [unfold mret in H; discriminate|]; eexists _, o, p0, lam, f, ob; repeat split; auto; discriminate).
Qed.
(** the failing way: where resolving a place dereferences an ended object, the way that is recorded reads a token of it *)
Lemma tres_dead : forall e pl g sg s1 tr H ids g' lc r sg1, res_old e pl sg = (None, s1) -> dang sg = false -> dang s1 = true ->
  books g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H -> Al tr sg ids -> ids_in e ids ->
  tres e g pl sg = (g', lc, r, sg1) ->
  exists tr', books g' (tr ++ tr') /\ sg1 = sg /\ hit tr tr' lc /\ (forall l orig, r = Some (l,orig) -> ended sg (fst l)).
Proof.
  intros e pl. induction pl as [o p|v p|c IH p]; intros g sg s1 tr H ids g' lc r sg1 Rs D D1 B G R U HV HC A Ids T.
  - exfalso. cbn [res_old] in Rs. destruct (in_force e o).
    + destruct (alook (eo e) o); [unfold mret in Rs; discriminate|unfold mabort in Rs; injection Rs as <-; congruence].
    + destruct (isstatn o); [|unfold mabort in Rs; injection Rs as <-; congruence]. unfold mbind, mget in Rs.
      destruct (Nat.ltb (stid o) (litid sg)); [unfold mret in Rs; discriminate|unfold mabort in Rs; injection Rs as <-; congruence].
  - cbn [res_old] in Rs. unfold mbind in Rs. destruct (rd e v false sg) as [[[x e1]|] s2] eqn:Er.
    2:{ exfalso. injection Rs as <-. unfold rd in Er. destruct (alook (ev e) v) as [[|]|]; try (unfold mabort in Er; injection Er as <-; congruence).
        unfold mbind, tick, add_use, mmod, mret in Er. cbn in Er. discriminate. }
    destruct (rd_spec _ _ _ _ _ _ Er) as (Ex&Nd&M). cbn [fst] in Rs.
    assert (D2 : dang s2 = false). { pose proof (pres_rd _ _ _ _ _ _ Er) as (Q&_). congruence. }
    destruct (thru_dead _ _ _ _ Rs D2 D1) as (k&o&p0&lam&f&ob&->&NK&Ob&Al_). destruct M as (Mo&_). rewrite Mo in Ob.
    destruct (al_dead _ _ _ A _ _ Ob Al_) as (Ie&_&_).
    cbn [tres] in T. rewrite Ex in T.
    assert (T' : g' = g /\ lc = (vobj (vc g v), Dr :: fields p) /\ r = Some ((o, p0 ++ p), f) /\ sg1 = sg).
    { destruct k; try congruence; injection T as <- <- <- <-; auto. }
    destruct T' as (->&->&->&->). exists []. rewrite app_nil_r. split; [exact B|]. split; [reflexivity|].
    pose proof (HV _ _ Ex Nd) as I. pose proof (runs_through tr (vloc_ (vc g v)) (vp (vm g) v) k (o,p0) lam f p (runs_var _ _) (R _ I) NK) as [ds Ev].
    split.
    + apply (hit_dr tr [] (vobj (vc g v)) [] p (papp (eloc (o,p0)) p) ds o); [rewrite app_nil_r; exact Ev|reflexivity|exact Ie].
    + intros l orig Q. injection Q as <- _. exists ob. auto.
  - cbn [res_old] in Rs. unfold mbind in Rs. destruct (res_old e c sg) as [[le|] s2] eqn:Ec.
    2:{ injection Rs as <-. cbn [tres] in T. destruct (tres e g c sg) as [[[g1 lc1] r1] s3] eqn:Tc.
        destruct (IH _ _ _ _ _ _ _ _ _ _ Ec D D1 B G R U HV HC A Ids Tc) as (tr'&B'&->&Ht&En).
        assert (T' : g' = g1 /\ lc = lc1 /\ r = None /\ sg1 = sg).
        { destruct r1 as [[l1 o1]|]; [|injection T as <- <- <- <-; auto].
          destruct (En _ _ eq_refl) as (ob&Ob&Al_). unfold cellv in T. rewrite Ob, Al_ in T. injection T as <- <- <- <-. auto. }
        destruct T' as (->&->&->&->). exists tr'. split; [exact B'|]. split; [reflexivity|]. split; [exact Ht|]. intros l orig Q. discriminate. }
    pose proof (res_old_mem _ _ _ _ _ Ec) as M. destruct M as (Mo&_).
    assert (D2 : dang s2 = false). { pose proof (pres_res_old _ _ _ _ _ Ec) as (Q&_). congruence. }
    unfold getobj in Rs. destruct (alook (objt s2) (fst (fst (fst le)))) as [ob|] eqn:Ob; [|injection Rs as <-; congruence].
    rewrite Mo in Ob. destruct (alive ob) eqn:Al_; cbn [negb] in Rs.
    2:{ cbn [tres] in T. destruct (tres e g c sg) as [[[g1 lc1] r1] s3] eqn:Tc.
        destruct (dead_ref e c g sg le s2 tr H ids g1 lc1 r1 s3 Ec (ex_intro _ ob (conj Ob Al_)) B G R U HV HC A Ids Tc) as (tr'&orig&B'&->&->&Ht).
        unfold cellv in T. rewrite Ob, Al_ in T. injection T as <- <- <- <-. exists tr'. split; [exact B'|]. split; [reflexivity|]. split; [exact Ht|].
        intros l orig0 Q. discriminate. }
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|k l lam f]|] eqn:Pl; try (unfold mabort in Rs; injection Rs as <-; congruence).
    unfold mbind, tick, add_use, mmod, mret in Rs. cbv beta iota in Rs.
    match type of Rs with context [thru ?q p ?st_] => destruct (thru q p st_) as [[r0|] s3] eqn:Th; [discriminate|] end.
    injection Rs as <-.
    match type of Th with thru _ _ ?st_ = _ => assert (Dm : dang st_ = false) by exact D2; assert (Om : objt st_ = objt sg) by exact Mo end.
    destruct (thru_dead _ _ _ _ Th Dm D1) as (k'&o&p0&lam'&f'&ob'&Q&NK&Ob'&Al'). injection Q as <- -> <- <-. rewrite Om in Ob'.
    destruct (al_dead _ _ _ A _ _ Ob' Al') as (Ie&_&_).
    destruct (place_ok e c g sg le s2 tr H Ec B G R U HV HC) as (g1&lc1&orig&tr1&Tc&B1&S1&G1&R1&Ru&_).
    assert (Cv : cellv sg (fst (fst le)) = Some (VRef k (o,p0) lam f)) by (unfold cellv; rewrite Ob, Al_; exact Pl).
    pose proof (HC _ _ Cv) as I. cbn [tres] in T. rewrite Tc, Cv in T.
    destruct (tload g1 lc1) as [g2 lc2] eqn:Tl.
    assert (T' : g' = g2 /\ lc = (fst lc2, snd lc2 ++ Dr :: fields p) /\ r = Some ((o, p0 ++ p), f) /\ sg1 = sg).
    { destruct k; try congruence; injection T as <- <- <- <-; auto. }
    destruct T' as (->&->&->&->).
    destruct (tload_ok g1 lc1 g2 lc2 (tr ++ tr1) H (eloc (fst (fst le))) k (o,p0) lam f Tl B1 G1 R1 (unused_mono _ _ _ S1 U) Ru I NK)
      as (tr2&pa&B2&_&_&R2&Ru2&_&_).
    pose proof (runs_through _ lc2 pa k (o,p0) lam f p Ru2 (R2 _ (or_introl eq_refl)) NK) as [ds Ev].
    exists (tr1 ++ tr2). rewrite app_assoc. split; [exact B2|]. split; [reflexivity|]. split.
    + apply (hit_dr tr (tr1 ++ tr2) (fst lc2) (snd lc2) p (papp (eloc (o,p0)) p) ds o); [rewrite app_assoc; exact Ev|reflexivity|exact Ie].
    + intros l orig0 Q. injection Q as <- _. exists ob'. auto.
Qed.

(* ---------- the stuck statement records the read ---------- *)
Lemma longest_full : forall s x p ds, evl s x = Some (p,ds) -> longest s (fst x) (snd x) (length (snd x)) = x.
Proof. intros s [o sp] p ds Ev. cbn [fst snd]. destruct (length sp) eqn:Ln.
  - destruct sp; [reflexivity|discriminate].
  - cbn [longest]. rewrite <- Ln, firstn_all. unfold evl in Ev |- *. cbn [fst snd] in Ev |- *. rewrite Ev. reflexivity. Qed.
Lemma reads_state : forall s ls tr, now tr = s -> forall k, k <= length ls ->
  Trace.st (tr ++ map (read_of s) ls) (length tr + k) = s.
Proof.
  intros s ls tr N k L. assert (G : forall k, k <= length ls -> Trace.st (tr ++ map (read_of s) ls) (length tr + k) = s); [|exact (G k L)].
  clear k L. induction k as [|k IH]; intros L.
  - rewrite Nat.add_0_r, st_app by lia. exact N.
  - rewrite Nat.add_succ_r. destruct (nth_error ls k) as [x|] eqn:E; [|apply nth_error_None in E; lia].
    rewrite (st_S _ (length tr + k) (read_of s x)).
    + unfold read_of at 1. cbn [exec1]. apply IH. lia.
    + rewrite nth_error_app2 by lia. replace (length tr + k - length tr) with k by lia. apply map_nth_error. exact E.
Qed.
Lemma dt_reads : forall tr tr1 ls k lc, hit tr tr1 lc -> nth_error ls k = Some lc ->
  DT ((tr ++ tr1) ++ map (read_of (now (tr ++ tr1))) ls).
Proof.
  intros tr tr1 ls k lc (p&ds&z&o&Ev&Iz&Tz&Dz&Ie) Nk. set (s := now (tr ++ tr1)) in *. set (rs := map (read_of s) ls).
  destruct (In_nth_error _ _ Ie) as [i Hi]. assert (Li : i < length tr) by (apply nth_error_Some; congruence).
  assert (Lk : k < length ls) by (apply nth_error_Some; congruence).
  assert (Lz : z < length (tr ++ tr1)).
  { unfold tok in Tz. destruct (nth_error (tr ++ tr1) z) eqn:E; [apply nth_error_Some; congruence|discriminate]. }
  exists i, (length (tr ++ tr1) + k), z, (oobj o). split; [rewrite app_length; lia|]. split.
  { unfold rs. rewrite (app_length (tr ++ tr1)), map_length. lia. }
  split. { rewrite <- app_assoc, nth_error_app1 by exact Li. exact Hi. }
  split.
  - unfold derefs, loci. unfold rs. rewrite nth_error_app2 by lia. replace (length (tr ++ tr1) + k - length (tr ++ tr1)) with k by lia.
    rewrite (map_nth_error (read_of s) k ls Nk). assert (Re : read_of s lc = ERead lc) by (unfold read_of; rewrite (longest_full _ _ _ _ Ev); reflexivity).
    rewrite Re. cbn [main_accs map fst flat_map]. rewrite app_nil_r.
    rewrite (reads_state s ls (tr ++ tr1) eq_refl k ltac:(lia)). unfold derefs_l. rewrite Ev. exact Iz.
  - split; [rewrite tok_old by exact Lz; exact Tz|]. rewrite des_old by exact Lz. exact Dz.
Qed.
Lemma dt_tstuck : forall g1 tr tr1 ls k lc, books g1 (tr ++ tr1) -> hit tr tr1 lc -> nth_error ls k = Some lc ->
  DT (rev (evs (emit g1 (map (read_of (tstate g1)) ls)))).
Proof.
  intros g1 tr tr1 ls k lc B Ht Nk. assert (S : tstate g1 = now (tr ++ tr1)) by (destruct B as (_&S&_); exact S). rewrite S.
  destruct (books_emit g1 (map (read_of (now (tr ++ tr1))) ls) _ B) as (E&_). rewrite E. exact (dt_reads tr tr1 ls k lc Ht Nk). Qed.

(** a hidden variable changes no way that dereferences an ended object *)
Definition less (e' e:env) : Prop := (forall o, in_force e' o = in_force e o) /\ eo e' = eo e /\
  (forall v, alook (ev e') v = alook (ev e) v \/ alook (ev e') v = Some VDead).
End WithTable.
Ltac contra_ H Or_ := cbv [mabort] in H; let Q1 := fresh in let Q2 := fresh in pose proof (f_equal fst H) as Q1; pose proof (f_equal snd H) as Q2; cbn [fst snd] in Q1, Q2;
  rewrite <- ?Q1, <- ?Q2 in Or_; let C := fresh in destruct Or_ as [C|C]; [exfalso; exact (C eq_refl)|exfalso; cbn in C; congruence].
Section WithTable.
Context {TB:Table}.
Lemma res_old_hide : forall e e' pl s0 s r s1, objt s = objt s0 -> litid s = litid s0 -> dang s = false -> dang s0 = false -> less e' e ->
  res_old e' pl s0 = (r, s1) -> (r <> None \/ dang s1 = true) ->
  exists s', res_old e pl s = (r, s') /\ (r = None -> dang s' = true) /\ (r <> None -> dang s' = false /\ objt s' = objt s0 /\ litid s' = litid s0 /\ objt s1 = objt s0 /\ litid s1 = litid s0 /\ dang s1 = false).
Proof.
  intros e e' pl. induction pl as [o p|v p|c IH p]; intros s0 s r s1 Eo El D D0 Fw H Or_; pose proof Fw as (Fi&Fe&Fv).
  - cbn [res_old] in H |- *. rewrite Fi, Fe in H. destruct (in_force e o).
    + destruct (alook (eo e) o).
      * unfold mret in H |- *. injection H as <- <-. exists s. split; [reflexivity|]. split; [discriminate|]. auto 8.
      * unfold mabort in H. injection H as <- <-. destruct Or_ as [C|C]; [congruence|congruence].
    + destruct (isstatn o); [|contra_ H Or_].
      unfold mbind, mget in H |- *. rewrite El. destruct (Nat.ltb (stid o) (litid s0)); [|contra_ H Or_].
      unfold mret in H |- *. injection H as <- <-. exists s. split; [reflexivity|]. split; [discriminate|]. auto 8.
  - cbn [res_old] in H |- *. unfold mbind, rd in H |- *.
    destruct (Fv v) as [Q|Q]; rewrite Q in H; [|contra_ H Or_].
    destruct (alook (ev e) v) as [[|k [o p0] lam f]|]; try (contra_ H Or_).
    unfold mbind, tick, add_use, mmod, mret in H |- *. cbn [fst thru] in H |- *.
    destruct k; try (contra_ H Or_);
      unfold mbind, getobj, mret, deadderef in H |- *; cbn [objt] in H |- *; rewrite Eo;
      (destruct (alook (objt s0) o) as [ob|]; [|contra_ H Or_]);
      (destruct (alive ob); injection H as <- <-; eexists; (split; [reflexivity|]); cbn; (split; [intros; first [reflexivity|discriminate]|]);
       intros Z; first [exfalso; apply Z; reflexivity|auto 8]).
  - cbn [res_old] in H |- *. unfold mbind in H |- *. destruct (res_old e' c s0) as [[le|] s2] eqn:Ec.
    + assert (Ne : @Some (loc*list nat*fam) le <> None) by discriminate.
      pose proof (IH s0 s (Some le) s2 Eo El D D0 Fw Ec) as P. destruct (P (or_introl Ne)) as (s'&Ec'&_&Q). clear P. rewrite Ec'.
      destruct (Q Ne) as (D'&Eo'&El'&Eo2&El2&D2). unfold getobj in H |- *. rewrite Eo', <- Eo2.
      destruct (alook (objt s2) (fst (fst (fst le)))) as [ob|]; [|contra_ H Or_].
      destruct (alive ob); cbn [negb] in H |- *.
      2:{ unfold deadderef in H |- *. injection H as <- <-. eexists. split; [reflexivity|]. split; [reflexivity|congruence]. }
      destruct (plook (cells ob) (snd (fst (fst le)))) as [[|k [o p0] lam f]|]; try (contra_ H Or_).
      unfold mbind, tick, add_use, mmod, mret in H |- *. cbv beta iota in H |- *. cbn [thru] in H |- *.
      destruct k; try (contra_ H Or_);
        unfold mbind, getobj, mret, deadderef in H |- *; cbn [objt] in H |- *; rewrite Eo', <- Eo2;
        (destruct (alook (objt s2) o) as [ob'|]; [|contra_ H Or_]);
        (destruct (alive ob'); injection H as <- <-; eexists; (split; [reflexivity|]); cbn; (split; [intros; first [reflexivity|discriminate]|]);
         intros Z; first [exfalso; apply Z; reflexivity|auto 8]).
    + injection H as <- <-. destruct Or_ as [C|C]; [congruence|].
      destruct (IH s0 s None s2 Eo El D D0 Fw Ec (or_intror C)) as (s'&Ec'&Q&_). rewrite Ec'. exists s'. split; [reflexivity|]. split; [exact Q|congruence].
Qed.

(** the whole resolution: the element choices, then the way *)
Lemma res_dead : forall e pl g sg s1 tr H ids vs O, Fr g tr e sg O vs -> H = Hall e g sg O -> Al tr sg ids -> ids_in e ids ->
  res e pl sg = (None, s1) -> dang s1 = true ->
  forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc.
Proof.
  intros e pl g sg s1 tr H ids vs O F -> A Ids Rs D1 g' lc r sg1 T. pose proof (al_dang _ _ _ A) as D.
  unfold res, mbind in Rs. destruct (elems_pl pl sg) as [[q|] s2] eqn:El.
  2:{ injection Rs as <-. exfalso. assert (N : forall p s r0 s0, elems p s = (r0,s0) -> r0 <> None /\ dang s0 = dang s).
      { induction p as [|a p IH]; intros s r0 s0 Q; cbn [elems] in Q; [unfold mret in Q; injection Q as <- <-; split; [discriminate|reflexivity]|].
        destruct (Nat.eqb a fE).
        - unfold mbind, choose_any in Q. destruct (Sem.ch s).
          + destruct (elems p s) as [[x|] sx] eqn:Ep; destruct (IH _ _ _ Ep) as [U1 U2]; [|congruence]. unfold mret in Q. injection Q as <- <-. split; [discriminate|exact U2].
          + match type of Q with context [elems p ?st] => destruct (elems p st) as [[x|] sx] eqn:Ep; destruct (IH _ _ _ Ep) as [U1 U2]; [|congruence] end.
            unfold mret in Q. injection Q as <- <-. split; [discriminate|exact U2].
        - unfold mbind in Q. destruct (elems p s) as [[x|] sx] eqn:Ep; destruct (IH _ _ _ Ep) as [U1 U2]; [|congruence]. unfold mret in Q. injection Q as <- <-. split; [discriminate|exact U2]. }
      assert (N2 : forall q s r0 s0, elems_pl q s = (r0,s0) -> r0 <> None /\ dang s0 = dang s).
      { induction q as [o p|v p|c IH p]; intros s r0 s0 Q; cbn [elems_pl] in Q; unfold mbind in Q.
        - destruct (elems p s) as [[x|] sx] eqn:Ep; destruct (N _ _ _ _ Ep) as [U1 U2]; [|congruence]. unfold mret in Q. injection Q as <- <-. split; [discriminate|exact U2].
        - destruct (elems p s) as [[x|] sx] eqn:Ep; destruct (N _ _ _ _ Ep) as [U1 U2]; [|congruence]. unfold mret in Q. injection Q as <- <-. split; [discriminate|exact U2].
        - destruct (elems_pl c s) as [[y|] sy] eqn:Ec; destruct (IH _ _ _ Ec) as [V1 V2]; [|congruence].
          destruct (elems p sy) as [[x|] sx] eqn:Ep; destruct (N _ _ _ _ Ep) as [U1 U2]; [|congruence]. unfold mret in Q. injection Q as <- <-. split; [discriminate|congruence]. }
      destruct (N2 _ _ _ _ El) as [U _]. congruence. }
  pose proof (pres_elems_pl _ _ _ _ El) as Rl2. pose proof (elems_mem _ _ _ _ El) as (Mo&_).
  unfold tplace, chosen in T. rewrite El in T.
  assert (HC2 : cells_held s2 (Hall e g sg O)). { intros l x C. apply (fr_cells g e sg sg O eq_refl). unfold cellv in *. rewrite Mo in C. exact C. }
  assert (A2 : Al (tr ++ []) s2 ids) by (exact (al_Rl _ _ _ _ _ A Rl2)). rewrite app_nil_r in A2.
  destruct (tres_dead e q g s2 s1 tr (Hall e g sg O) ids g' lc r sg1 Rs (al_dang _ _ _ A2) D1 (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F)
    (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) HC2 A2 Ids T) as (tr'&B&_&Ht&_).
  eauto.
Qed.
Lemma res_ended : forall e pl g sg r s1 tr ids vs O, Fr g tr e sg O vs -> Al tr sg ids -> ids_in e ids ->
  res e pl sg = (Some r, s1) -> ended s1 (fst (fst (fst r))) ->
  forall g' lc r' sg1, tplace e g pl sg = (g', lc, r', sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc.
Proof.
  intros e pl g sg r s1 tr ids vs O F A Ids Rs En g' lc r' sg1 T. unfold res, mbind in Rs. destruct (elems_pl pl sg) as [[q|] s2] eqn:El; [|discriminate].
  pose proof (pres_elems_pl _ _ _ _ El) as Rl2. pose proof (elems_mem _ _ _ _ El) as (Mo&_).
  unfold tplace, chosen in T. rewrite El in T.
  assert (HC2 : cells_held s2 (Hall e g sg O)). { intros l x C. apply (fr_cells g e sg sg O eq_refl). unfold cellv in *. rewrite Mo in C. exact C. }
  assert (A2 : Al (tr ++ []) s2 ids) by (exact (al_Rl _ _ _ _ _ A Rl2)). rewrite app_nil_r in A2.
  assert (En2 : ended s2 (fst (fst (fst r)))). { pose proof (res_old_mem _ _ _ _ _ Rs) as (Mo2&_). destruct En as (ob&Q&Al_). rewrite Mo2 in Q. exists ob. auto. }
  destruct (dead_ref e q g s2 r s1 tr (Hall e g sg O) ids g' lc r' sg1 Rs En2 (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F)
    (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) HC2 A2 Ids T) as (tr'&orig&B&_&_&Ht).
  eauto.
Qed.

(** the stuck statement: where a statement that is no compound stops at an ended object, its trace holds the dereference *)
End WithTable.
Ltac nd := match goal with D : dang ?sg = false, D1 : dang ?s1 = true |- _ => exfalso end.
Section WithTable.
Context {TB:Table}.
Definition quiet_fail {A} (m:M A) : Prop := forall s x s', m s = (x, s') -> dang s' = dang s.
Lemma qf_bind : forall {A B} (m:M A) (k:A -> M B), quiet_fail m -> (forall x, quiet_fail (k x)) -> quiet_fail (mbind m k).
Proof. intros A B m k Hm Hk s x s' H. unfold mbind in H. destruct (m s) as [[y|] s1] eqn:E.
  - rewrite (Hk _ _ _ _ H). exact (Hm _ _ _ E).
  - injection H as _ <-. exact (Hm _ _ _ E). Qed.
Lemma qf_mod : forall i f, quiet_fail (modobj i f).
Proof. intros i f s x s' H. unfold modobj in H. destruct (alook (objt s) i); injection H as _ <-; reflexivity. Qed.
Lemma qf_elems : forall p, quiet_fail (elems p).
Proof. induction p as [|h p IH]; cbn [elems]; [intros s x s' H; unfold mret in H; injection H as _ <-; reflexivity|].
  destruct (Nat.eqb h fE); [apply qf_bind|]; [intros s x s' H; unfold choose_any in H; destruct (Sem.ch s); injection H as _ <-; reflexivity|intros i|];
  apply qf_bind; try exact IH; intros r s x s' H; unfold mret in H; injection H as _ <-; reflexivity. Qed.
Lemma qf_any_place : forall l, quiet_fail (any_place l).
Proof. intros l s x s' H. made H. injection H as _ <-. reflexivity. Qed.
Lemma qf_raw_loc : forall e r q b, quiet_fail (raw_loc_ e r q b).
Proof. intros e r q [l|]; unfold raw_loc_; [|intros s x s' H; unfold mabort in H; injection H as _ <-; reflexivity].
  apply qf_bind; [apply qf_elems|]. intros q' s x s' H. unfold mret in H. injection H as _ <-. reflexivity. Qed.
End WithTable.
Ltac qfp := let s := fresh in let x := fresh in let s' := fresh in let H := fresh in
  intros s x s' H; cbv [mret mabort tick add_use add_write set_prem mget choose choose_any freshM newlease mkobj getobj mbind mmod] in H;
  repeat match type of H with context [match ?y with _ => _ end] => destruct y end; injection H as _ <-; reflexivity.
Section WithTable.
Context {TB:Table}.
End WithTable.
Ltac qf := repeat first
  [ apply qf_any_place | apply qf_bind; [|intros ?]
  | match goal with |- quiet_fail (raw_loc_ _ _ _ _) => apply qf_raw_loc end
  | match goal with |- quiet_fail (store_cell _ _ _ _) => apply qf_mod | |- quiet_fail (del_cell _ _) => apply qf_mod | |- quiet_fail (bump_mng _) => apply qf_mod end
  | match goal with |- quiet_fail (match ?x with _ => _ end) => destruct x end
  | match goal with |- quiet_fail (if ?c then _ else _) => destruct c end
  | solve [unfold rd, rdt, define; repeat match goal with |- quiet_fail (match ?x with _ => _ end) => destruct x | |- quiet_fail (if ?c then _ else _) => destruct c end; qfp] ].
Section WithTable.
Context {TB:Table}.

Lemma qf_rdrets : forall vs i e, quiet_fail (rdrets e i vs).
Proof. induction vs as [|w r IH]; intros i e; cbn [rdrets]; [qfp|]. apply qf_bind; [qf|intro]. apply qf_bind; [apply IH|intro; qfp]. Qed.

Theorem stuck_dt : forall P f x O I rt e g sg s1 tr Or vs ids, leaf x = true -> wf_stmt P I rt x = true -> TyE O I rt e -> Fr g tr e sg Or vs ->
  Al tr sg ids -> ids_in e ids -> exec_s P (S f) x e sg = (None, s1) -> dang s1 = true -> DT (rev (evs (tstuck x e g sg))).
Proof.
  intros P f x O I rt e g sg s1 tr Or vs ids Lf Wx E F A Ids H D1. pose proof (al_dang _ _ _ A) as D. unfold tstuck.
  assert (Quiet : quiet_fail (exec_s P (S f) x e) -> False) by (intros Q; pose proof (Q _ _ _ H); congruence).
  assert (One : forall pl, (forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc) ->
     DT (rev (evs (let '(g1, lc, _, _) := tplace e g pl sg in emit g1 (map (read_of (tstate g1)) [lc]))))).
  { intros pl Q. destruct (tplace e g pl sg) as [[[g1 lc] r] sg1]. destruct (Q _ _ _ _ eq_refl) as (tr1&B&Ht). exact (dt_tstuck g1 tr tr1 [lc] 0 lc B Ht eq_refl). }
  assert (Place : forall pl (k:loc*list nat*fam -> M env),
     (forall r s2 s3, k r s2 = (None,s3) -> dang s2 = false -> dang s3 = true -> ended s2 (fst (fst (fst r)))) ->
     mbind (res e pl) k sg = (None, s1) -> forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
  { intros pl k Hk Q g' lc r sg1 T. unfold mbind in Q. destruct (res e pl sg) as [[r0|] s2] eqn:Rs.
    - assert (D2 : dang s2 = false). { pose proof (pres_res _ _ _ _ _ Rs) as (Z&_). congruence. }
      exact (res_ended e pl g sg r0 s2 tr ids vs Or F A Ids Rs (Hk _ _ _ Q D2 D1) _ _ _ _ T).
    - injection Q as <-. exact (res_dead e pl g sg s2 tr _ ids vs Or F eq_refl A Ids Rs D1 _ _ _ _ T). }
  assert (Gobj : forall (r:loc*list nat*fam) (rest:obj -> M env) s2 s3, (forall ob, quiet_fail (rest ob)) ->
     mbind (getobj (fst (fst (fst r)))) (fun ob => if negb (alive ob) then deadderef else rest ob) s2 = (None, s3) -> dang s2 = false -> dang s3 = true ->
     ended s2 (fst (fst (fst r)))).
  { intros r rest s2 s3 Qr Q D2 D3. unfold mbind, getobj in Q. destruct (alook (objt s2) (fst (fst (fst r)))) as [ob|] eqn:Ob; [|injection Q as <-; congruence].
    destruct (alive ob) eqn:Al_; cbn [negb] in Q; [pose proof (Qr ob _ _ _ Q); congruence|]. exists ob. auto. }
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|rvs|dsts gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    try discriminate Lf; cbn [wf_stmt] in Wx; try discriminate Wx.
  - destruct Quiet. cbn [exec_s]. intros s x s' Q. unfold mbind, mkobj, mret in Q. injection Q as _ <-. reflexivity.
  - (* SSetk *) cbn [stuck_loci]. cbn [exec_s] in H.
    assert (Q : forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
    { eapply Place; [|exact H]. intros r s2 s3 Q D2 D3. exfalso. cbv [mbind tick add_write mmod mret] in Q. discriminate. }
    specialize (One pl Q). destruct (tplace e g pl sg) as [[[g1 lc] r] s2]. exact One.
  - (* SRead *) cbn [stuck_loci]. cbn [exec_s] in H.
    assert (Q : forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
    { eapply Place; [|exact H]. intros r s2 s3 Q D2 D3. exfalso. cbv [mret] in Q. discriminate. }
    specialize (One pl Q). destruct (tplace e g pl sg) as [[[g1 lc] r] s2]. exact One.
  - (* SRef *) cbn [stuck_loci]. cbn [exec_s] in H.
    assert (Q : forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
    { eapply Place; [|exact H]. intros r s2 s3 Q D2 D3. eapply Gobj; [|exact Q|exact D2|exact D3]. intros ob. destruct k; qf; qfp. }
    specialize (One pl Q). destruct (tplace e g pl sg) as [[[g1 lc] r] s2]. exact One.
  - destruct Quiet. cbn [exec_s]. qf.
  - (* SLoad *) cbn [stuck_loci]. cbn [exec_s] in H.
    assert (Q : forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
    { eapply Place; [|exact H]. intros r s2 s3 Q D2 D3. eapply Gobj; [|exact Q|exact D2|exact D3]. intros ob.
      destruct (plook (cells ob) (snd (fst (fst r)))) as [[|]|]; qf; qfp. }
    specialize (One pl Q). destruct (tplace e g pl sg) as [[[g1 lc] r] s2]. exact One.
  - (* SStore *) cbn [stuck_loci]. cbn [exec_s] in H. unfold mbind at 1 in H.
    destruct (rdt e w (ptk e pl) sg) as [[xe|] s0] eqn:Er.
    2:{ injection H as <-. assert (Z : dang s0 = dang sg). { assert (Q : quiet_fail (rdt e w (ptk e pl))) by qf. exact (Q _ _ _ Er). } congruence. }
    destruct (rdt_spec _ _ _ _ _ _ Er) as (y&Ey&Ny&_&Sy). pose proof (pres_rdt _ _ _ _ _ _ Er) as (D0&_&L0&_).
    pose proof (rdt_mem _ _ _ _ _ _ Er) as (Mo0&_).
    assert (D0' : dang s0 = false) by congruence.
    assert (Q : forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
    { assert (Fail : exists s', res e pl sg = (None, s') /\ dang s' = true \/ exists r s', res e pl sg = (Some r, s') /\ ended s' (fst (fst (fst r)))).
      { assert (Fw : in_force e w = true) by (eapply bound_force; exact Ey).
        unfold mbind at 1 in H. destruct (res (snd xe) pl s0) as [[r|] s2] eqn:Rs.
        { exfalso. assert (D2 : dang s2 = false). { pose proof (pres_res _ _ _ _ _ Rs) as (Z&_). congruence. }
          match type of H with ?m s2 = _ => assert (Qm : quiet_fail m) by (qf; qfp) end. pose proof (Qm _ _ _ H). congruence. }
        injection H as <-.
        assert (Ex : snd xe = e \/ snd xe = env_set e w VDead) by (rewrite Sy; destruct (xfer (ptk e pl) y); auto).
        unfold res, mbind in Rs |- *.
        assert (Same : forall r0 s0', elems_pl pl s0 = (r0, s0') -> exists s9, elems_pl pl sg = (r0, s9) /\ objt s9 = objt sg /\ litid s9 = litid sg /\ dang s9 = dang sg /\ objt s0' = objt s0 /\ litid s0' = litid s0 /\ dang s0' = dang s0).
        { assert (Ch : Sem.ch sg = Sem.ch s0). { unfold rdt in Er. destruct (alook (ev e) w) as [[|]|]; try (unfold mabort in Er; discriminate).
            unfold mbind, tick, add_use, mmod, mret in Er. cbv beta iota in Er. injection Er as _ <-. reflexivity. }
          assert (El_ : forall p a b, Sem.ch a = Sem.ch b -> fst (elems p a) = fst (elems p b) /\ Sem.ch (snd (elems p a)) = Sem.ch (snd (elems p b))).
          { induction p as [|h p IH]; intros a b Q; cbn [elems]; [split; [reflexivity|exact Q]|]. destruct (Nat.eqb h fE).
            - unfold mbind, choose_any. rewrite Q. destruct (Sem.ch b) as [|c0 cr] eqn:Cb.
              + pose proof (IH a b ltac:(congruence)) as [U V]. destruct (elems p a) as [[x1|] a1], (elems p b) as [[x2|] b1]; cbn [fst snd] in U, V; try discriminate; [injection U as <-|]; split; auto.
              + match goal with |- context [elems p ?a0] => match goal with |- context [elems p ?b0] => 
                  tryif constr_eq a0 b0 then fail else (pose proof (IH a0 b0 eq_refl) as [U V]; destruct (elems p a0) as [[x1|] a1], (elems p b0) as [[x2|] b1]) end end;
                cbn [fst snd] in U, V; try discriminate; [injection U as <-|]; split; auto.
            - unfold mbind. pose proof (IH a b Q) as [U V]. destruct (elems p a) as [[x1|] a1], (elems p b) as [[x2|] b1]; cbn [fst snd] in U, V; try discriminate; [injection U as <-|]; split; auto. }
          assert (El2 : forall q a b, Sem.ch a = Sem.ch b -> fst (elems_pl q a) = fst (elems_pl q b) /\ Sem.ch (snd (elems_pl q a)) = Sem.ch (snd (elems_pl q b))).
          { induction q as [o p|v p|c IH p]; intros a b Q; cbn [elems_pl]; unfold mbind.
            - pose proof (El_ p a b Q) as [U V]. destruct (elems p a) as [[x1|] a1], (elems p b) as [[x2|] b1]; cbn [fst snd] in U, V; try discriminate; [injection U as <-|]; split; auto.
            - pose proof (El_ p a b Q) as [U V]. destruct (elems p a) as [[x1|] a1], (elems p b) as [[x2|] b1]; cbn [fst snd] in U, V; try discriminate; [injection U as <-|]; split; auto.
            - pose proof (IH a b Q) as [U V]. destruct (elems_pl c a) as [[y1|] a1], (elems_pl c b) as [[y2|] b1]; cbn [fst snd] in U, V; try discriminate; [injection U as <-|split; auto].
              pose proof (El_ p a1 b1 V) as [U2 V2]. destruct (elems p a1) as [[x1|] a2], (elems p b1) as [[x2|] b2]; cbn [fst snd] in U2, V2; try discriminate; [injection U2 as <-|]; split; auto. }
          intros r0 s0' Q. destruct (elems_pl pl sg) as [r9 s9] eqn:Qg. exists s9. pose proof (El2 pl sg s0 Ch) as [U _]. rewrite Qg, Q in U. cbn [fst] in U. subst r9.
          split; [reflexivity|].
          assert (Pm : forall q a r b, elems_pl q a = (r,b) -> objt b = objt a /\ litid b = litid a /\ dang b = dang a).
          { intros q a r b Z. pose proof (elems_mem _ _ _ _ Z) as (M1&_&_&M2&_). split; [exact M1|]. split; [exact M2|].
            assert (N : forall p s r0 s1, elems p s = (r0,s1) -> dang s1 = dang s).
            { induction p as [|h p IH]; intros s rr sx Y; cbn [elems] in Y; [unfold mret in Y; injection Y as _ <-; reflexivity|]. destruct (Nat.eqb h fE).
              - unfold mbind, choose_any in Y. destruct (Sem.ch s); match type of Y with context [elems p ?st] => destruct (elems p st) as [[x1|] a1] eqn:Ep end;
                  unfold mret in Y; injection Y as _ <-; rewrite (IH _ _ _ Ep); reflexivity.
              - unfold mbind in Y. destruct (elems p s) as [[x1|] a1] eqn:Ep; unfold mret in Y; injection Y as _ <-; exact (IH _ _ _ Ep). }
            clear M1 M2. revert a r b Z. induction q as [o p|v p|c IH p]; intros a r b Z; cbn [elems_pl] in Z; unfold mbind in Z.
            - destruct (elems p a) as [[x1|] a1] eqn:Ep; unfold mret in Z; injection Z as _ <-; exact (N _ _ _ _ Ep).
            - destruct (elems p a) as [[x1|] a1] eqn:Ep; unfold mret in Z; injection Z as _ <-; exact (N _ _ _ _ Ep).
            - destruct (elems_pl c a) as [[y1|] a1] eqn:Ec; [|injection Z as _ <-; exact (IH _ _ _ Ec)].
              destruct (elems p a1) as [[x1|] a2] eqn:Ep; unfold mret in Z; injection Z as _ <-; rewrite (N _ _ _ _ Ep); exact (IH _ _ _ Ec). }
          destruct (Pm _ _ _ _ Qg) as (A1&A2&A3). destruct (Pm _ _ _ _ Q) as (B1&B2&B3). auto 8. }
        destruct (elems_pl pl s0) as [[q|] s3] eqn:El.
        2:{ exfalso. injection Rs as <-. destruct (Same _ _ eq_refl) as (_&_&_&_&_&_&_&Z). congruence. }
        destruct (Same _ _ eq_refl) as (s9&El9&Eo9&El_9&D9&Eo3&El3&D3). rewrite El9.
        assert (Le : less (snd xe) e).
        { destruct Ex as [->| ->]; [split; [reflexivity|split; [reflexivity|auto]]|]. split; [intros o; apply in_force_set_; exact Fw|]. split; [reflexivity|].
          intros v. cbn [env_set ev]. rewrite alook_aset. destruct (Nat.eqb w v); auto. }
        destruct (res_old_hide e (snd xe) q s3 s9 None s2 ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(congruence) Le Rs (or_intror D1)) as (s'&Z1&Z2&_).
        exists s'. left. split; [exact Z1|exact (Z2 eq_refl)]. }
      intros g' lc r sg1 T. destruct Fail as (s'&[[Rs Ds]|(r0&s''&Rs&En)]).
      - exact (res_dead e pl g sg s' tr _ ids vs Or F eq_refl A Ids Rs Ds _ _ _ _ T).
      - exact (res_ended e pl g sg r0 s'' tr ids vs Or F A Ids Rs En _ _ _ _ T). }
    destruct (tplace e g pl sg) as [[[g1 lc] r] s2]. destruct (Q _ _ _ _ eq_refl) as (tr1&B&Ht).
    exact (dt_tstuck g1 tr tr1 [vloc_ (vc g1 w); lc] 1 lc B Ht eq_refl).
  - destruct Quiet. cbn [exec_s]. qf.
  - (* SGld *) exfalso. cbn [exec_s] in H. unfold mbind, mget, getobj in H.
    destruct (alook (objt sg) (gid sg)) as [ob|] eqn:Ob; [|injection H as <-; congruence]. destruct (alive ob) eqn:Al_; cbn [negb] in H.
    + assert (Qm : quiet_fail (match plook (cells ob) [] with Some VDead => mabort | Some c0 => define e v c0 | None => mabort end)) by (destruct (plook (cells ob) []) as [[|]|]; qf; qfp).
      assert (H' : (match plook (cells ob) [] with Some VDead => mabort | Some c0 => define e v c0 | None => mabort end) sg = (None, s1))
        by (destruct (plook (cells ob) []) as [[|]|]; exact H).
      pose proof (Qm _ _ _ H'). congruence.
    + destruct (al_dead _ _ _ A _ _ Ob Al_) as (_&_&Lt). pose proof (al_gid _ _ _ A). lia.
  - destruct Quiet. cbn [exec_s]. qf; qfp.
  - destruct Quiet. cbn [exec_s]. qf; qfp.
  - destruct Quiet. cbn [exec_s]. qf; qfp.
  - (* SMng *) destruct Quiet. cbn [exec_s]. destruct (alook (ev e) r) as [[|]|]; try (destruct k; qf; qfp).
  - (* SAcc, as [SRead] *) cbn [stuck_loci]. cbn [exec_s] in H.
    assert (Q : forall g' lc r sg1, tplace e g pl sg = (g', lc, r, sg1) -> exists tr', books g' (tr ++ tr') /\ hit tr tr' lc).
    { eapply Place; [|exact H]. intros r s2 s3 Q D2 D3. exfalso. destruct md; cbv [mbind tick add_write mmod mret] in Q; discriminate. }
    specialize (One pl Q). destruct (tplace e g pl sg) as [[[g1 lc] r] s2]. exact One.
  - (* SRet *) destruct Quiet. cbn [exec_s]. apply qf_bind; [apply qf_rdrets|intro; qfp].
  - (* SRSet *) destruct Quiet. cbn [exec_s]. qf; qfp.
  - (* SRPut *) destruct Quiet. cbn [exec_s]. qf; qfp.
  - (* SRTake *) destruct Quiet. cbn [exec_s]. qf; qfp.
  - destruct Quiet. cbn [exec_s]. destruct (alook (ev e) v); qfp.
  - destruct Quiet. cbn [exec_s]. qfp.
  - destruct Quiet. cbn [exec_s]. qfp.
Qed.

(* ---------- for the walk ---------- *)
Lemma al_drop : forall tr s a b, Al tr s (a ++ b) -> Al tr s b.
Proof. intros tr s a b [D Dd Nd Ids Lit Gid Hp]. constructor; auto.
  - intros o ob H F. destruct (Dd _ _ H F) as (A1&A2&A3). split; [exact A1|]. split; [|exact A3]. intros J. apply A2. apply in_or_app. auto.
  - clear - Nd. induction a as [|x a IH]; [exact Nd|]. inversion Nd; subst. auto.
  - intros o J. apply Ids. apply in_or_app. auto. Qed.
Lemma al_new : forall tr s i ids, Al tr s ids -> litid s < i <= nid s -> ~ In i ids -> (forall ob, alook (objt s) i = Some ob -> alive ob = true) -> Al tr s (i :: ids).
Proof. intros tr s i ids [D Dd Nd Ids Lit Gid Hp] L N Al_. constructor; auto.
  - intros o ob H F. destruct (Dd _ _ H F) as (A1&A2&A3). split; [exact A1|]. split; [|exact A3]. intros [J|J]; [subst i; rewrite (Al_ _ H) in F; discriminate|exact (A2 J)].
  - constructor; assumption.
  - intros o [<-|J]; auto. Qed.
End WithTable.

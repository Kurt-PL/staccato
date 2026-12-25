(** NamedObjectsLive.v -- every living named object of a run is static or literal storage, or the object of a binding of a live frame.  A statement about
    [Sem] alone (with the freshness of names of a resolved programme, [OriginInvRun.Sc]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Wf Resolve RunKinds CoreInv.
From Staccato Require OriginInvRun FrameWalk LockstepRun LockstepCalls.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition ids (e:env) : list nat := map snd (eo e).
Definition Nm (s:Sem.st) (l:list nat) : Prop :=
  forall o ob, alook (objt s) o = Some ob -> alive ob = true -> named ob = true -> o <= litid s \/ In o l.
(** what a step keeps of the named objects of [l] in front of any others *)
Definition NR (s s':Sem.st) (l l':list nat) : Prop := forall H, Nm s (l ++ H) -> Nm s' (l' ++ H).
(** no new living named object *)
Definition Rn (s s':Sem.st) : Prop :=
  litid s' = litid s /\ forall o ob', alook (objt s') o = Some ob' -> alive ob' = true -> named ob' = true ->
    exists ob, alook (objt s) o = Some ob /\ alive ob = true /\ named ob = true.
Lemma Rn_same : forall s s', objt s' = objt s -> litid s' = litid s -> Rn s s'.
Proof. intros s s' A B. split; [exact B|]. intros o ob. rewrite A. eauto. Qed.
Lemma Rn_refl : forall s, Rn s s. Proof. intro. apply Rn_same; reflexivity. Qed.
Lemma Rn_trans : forall a b c, Rn a b -> Rn b c -> Rn a c.
Proof. intros a b c [A1 A2] [B1 B2]. split; [congruence|]. intros o ob H L N. destruct (B2 _ _ H L N) as (ob1 & H1 & L1 & N1). exact (A2 _ _ H1 L1 N1). Qed.
Lemma NR_Rn : forall s s' l l', Rn s s' -> incl l l' -> NR s s' l l'.
Proof. intros s s' l l' [A B] I H K o ob Ho L N. destruct (B _ _ Ho L N) as (ob0 & H0 & L0 & N0). destruct (K _ _ H0 L0 N0) as [X|X]; [left; lia|].
  right. apply in_app_or in X. apply in_or_app. destruct X; [left; apply I; assumption|right; assumption]. Qed.
Lemma NR_trans : forall a b c l m n, NR a b l m -> NR b c m n -> NR a c l n.
Proof. intros a b c l m n A B H K. exact (B H (A H K)). Qed.

(* ---------- the monadic steps that make no named object ---------- *)
Definition pres {A} (m:M A) : Prop := forall s x s', m s = (Some x, s') -> Rn s s'.
Lemma pres_bind : forall {A B} (m:M A) (k:A -> M B), pres m -> (forall x, pres (k x)) -> pres (mbind m k).
Proof. intros A B m k Hm Hk s x s' H. unfold mbind in H. destruct (m s) as [[y|] s1] eqn:E; [|discriminate].
  exact (Rn_trans (Hm _ _ _ E) (Hk _ _ _ _ H)). Qed.
Lemma pres_ret : forall {A} (x:A), pres (mret x). Proof. intros A x s y s' H. unfold mret in H. injection H as _ <-. apply Rn_refl. Qed.
Lemma pres_abort : forall {A}, pres (@mabort A). Proof. intros A s y s' H. discriminate. Qed.
Lemma pres_deref : forall {A}, pres (@deadderef A). Proof. intros A s y s' H. discriminate. Qed.
Lemma pres_tick : pres tick. Proof. intros s y s' H. unfold tick in H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_use : forall b t l, pres (add_use b t l). Proof. intros b t l s y s' H. unfold add_use, mmod in H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_write : forall t l lm f, pres (add_write t l lm f). Proof. intros t l lm f s y s' H. unfold add_write, mmod in H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_prem : pres set_prem. Proof. intros s y s' H. unfold set_prem, mmod in H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_mget : pres mget. Proof. intros s y s' H. unfold mget in H. injection H as _ <-. apply Rn_refl. Qed.
Lemma pres_choose_any : pres choose_any. Proof. intros s y s' H. unfold choose_any in H. destruct (Sem.ch s); injection H as _ <-; apply Rn_same; reflexivity. Qed.
Lemma pres_any_place : forall l, pres (any_place l). Proof. intros l s y s' H. made H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_choose : forall n, pres (choose n). Proof. intros n s y s' H. unfold choose in H. destruct (Sem.ch s); injection H as _ <-; apply Rn_same; reflexivity. Qed.
Lemma pres_freshM : pres freshM. Proof. intros s y s' H. unfold freshM in H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_newlease : forall l f, pres (newlease l f).
Proof. intros l f s y s' H. unfold newlease, mbind, tick in H. injection H as _ <-. apply Rn_same; reflexivity. Qed.
Lemma pres_getobj : forall i, pres (getobj i).
Proof. intros i s y s' H. unfold getobj in H. destruct (alook (objt s) i); [|discriminate]. injection H as _ <-. apply Rn_refl. Qed.
Lemma pres_modobj : forall i f, (forall ob, (alive (f ob) = true -> alive ob = true) /\ named (f ob) = named ob) -> pres (modobj i f).
Proof. intros i f Hf s y s' H. unfold modobj in H. destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection H as _ <-.
  split; [reflexivity|]. cbn [objt]. intros o ob' Q L N. rewrite FrameWalk.alook_aset in Q. destruct (Nat.eqb_spec i o) as [->|Ne].
  - injection Q as <-. destruct (Hf ob) as [F1 F2]. exists ob. split; [exact E|]. split; [exact (F1 L)|congruence].
  - eauto. Qed.
Lemma pres_store : forall i k v f, pres (store_cell i k v f). Proof. intros. apply pres_modobj. intros ob. split; [intro K; exact K|reflexivity]. Qed.
Lemma pres_del : forall i k, pres (del_cell i k). Proof. intros. apply pres_modobj. intros ob. split; [intro K; exact K|reflexivity]. Qed.
Lemma pres_bump : forall i, pres (bump_mng i). Proof. intros. apply pres_modobj. intros ob. split; [intro K; exact K|reflexivity]. Qed.
Lemma pres_kill : forall i, pres (kill i). Proof. intros. apply pres_modobj. intros ob. split; [intro K; discriminate K|reflexivity]. Qed.
Lemma pres_mkobj_false : forall t, pres (mkobj false t).
Proof. intros t s y s' H. unfold mkobj in H. injection H as _ <-. split; [reflexivity|]. cbn [objt]. intros o ob Q L N. rewrite FrameWalk.alook_aset in Q.
  destruct (Nat.eqb_spec (S (nid s)) o) as [<-|Ne]; [injection Q as <-; discriminate N|eauto]. Qed.
Lemma pres_elems : forall p, pres (elems p).
Proof. induction p as [|f r IH]; cbn [elems]; [apply pres_ret|]. destruct (Nat.eqb f fE); repeat (apply pres_bind; [|intros ?]); auto using @pres_ret, pres_choose, pres_choose_any. Qed.
Lemma pres_elems_pl : forall pl, pres (elems_pl pl).
Proof. induction pl as [o p|v p|c IH p]; cbn [elems_pl]; repeat (apply pres_bind; [|intros ?]); auto using @pres_ret, pres_elems. Qed.
Lemma pres_rd : forall e v b, pres (rd e v b).
Proof. intros e v b. unfold rd. destruct (alook (ev e) v) as [[|]|]; try apply pres_abort;
  repeat (apply pres_bind; [|intros ?]); auto using pres_tick, pres_use, @pres_ret. Qed.
Lemma pres_rdt : forall e v tk, pres (rdt e v tk).
Proof. intros e v tk. unfold rdt. destruct (alook (ev e) v) as [[|]|]; try apply pres_abort;
  repeat (apply pres_bind; [|intros ?]); auto using pres_tick, pres_use, @pres_ret. Qed.
Lemma pres_thru : forall q p, pres (thru q p).
Proof. intros q p. unfold thru. destruct q as [|k [o p0] lam f]; [apply pres_abort|]. destruct k; try apply pres_abort;
  (apply pres_bind; [apply pres_getobj|intros ob; destruct (alive ob); auto using @pres_ret, @pres_deref]). Qed.
Lemma pres_res_old : forall e pl, pres (res_old e pl).
Proof. intros e. induction pl as [o p|v p|c IH p]; cbn [res_old].
  - destruct (in_force e o); [destruct (alook (eo e) o); auto using @pres_ret, @pres_abort|]. destruct (isstatn o); [|apply pres_abort].
    apply pres_bind; [apply pres_mget|intros sg]. destruct (Nat.ltb (stid o) (litid sg)); auto using @pres_ret, @pres_abort.
  - apply pres_bind; [apply pres_rd|intros q_e]. apply pres_thru.
  - apply pres_bind; [exact IH|intros le]. apply pres_bind; [apply pres_getobj|intros ob]. destruct (negb (alive ob)); [apply pres_deref|].
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|]|]; try apply pres_abort.
    repeat (apply pres_bind; [|intros ?]); auto using pres_tick, pres_use, pres_thru, @pres_ret. Qed.
Lemma pres_res : forall e pl, pres (res e pl).
Proof. intros. unfold res. apply pres_bind; [apply pres_elems_pl|intros; apply pres_res_old]. Qed.
Lemma pres_define : forall e v x, pres (define e v x).
Proof. intros. unfold define. destruct (in_force e v); auto using @pres_ret, @pres_abort. Qed.
Lemma pres_rdrets : forall vs e i, pres (rdrets e i vs).
Proof. induction vs as [|v r IH]; intros e i; cbn [rdrets]; [apply pres_ret|]. apply pres_bind; [apply pres_rdt|intro xe]. apply pres_bind; [apply IH|intro; apply pres_ret]. Qed.
Lemma rdrets_eo : forall vs e i s p s', rdrets e i vs s = (Some p, s') -> eo (snd p) = eo e.
Proof. induction vs as [|v r IH]; intros e i s p s' H; cbn [rdrets] in H; [unfold mret in H; injection H as <- _; reflexivity|].
  unfold mbind at 1 in H. destruct (rdt e v (tkind (ret_ty (ert e) i)) s) as [[xe|] s1] eqn:R; [|discriminate H].
  unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[q|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
  rewrite (IH _ _ _ _ _ R2). destruct (rdt_spec _ _ _ _ _ _ R) as (y0 & _ & _ & _ & ->). destruct (xfer _ _); reflexivity. Qed.
End WithTable.
Ltac ps := repeat first
  [ apply pres_any_place | apply pres_choose_any | apply pres_rdrets | apply pres_res | apply pres_newlease | apply pres_rd | apply pres_rdt | apply pres_define | apply pres_getobj | apply pres_store | apply pres_del
  | apply pres_bump | apply pres_mkobj_false | apply pres_freshM | apply pres_kill
  | apply pres_bind; [|intros ?] | apply pres_ret | apply pres_abort | apply pres_deref | apply pres_tick | apply pres_use | apply pres_write
  | apply pres_prem | apply pres_mget | apply pres_elems_pl | apply pres_res_old | apply pres_elems | progress unfold raw_loc_
  | match goal with |- pres (match ?x with _ => _ end) => destruct x end
  | match goal with |- pres (if ?c then _ else _) => destruct c end ].
Section WithTable.
Context {TB:Table}.

(** a statement that is no compound and declares nothing: no new named object, the same bindings of objects *)
Lemma leaf_keep : forall P I rt f x e s e' s', leaf x = true -> wf_stmt P I rt x = true -> (forall v t, x <> SObj v t) -> (forall v t, x <> SDecl v t) ->
  exec_s P (S f) x e s = (Some e', s') -> Rn s s' /\ eo e' = eo e.
Proof.
  intros P I rt f x e s e' s' L W No Nd H. split.
  { assert (Pm : pres (exec_s P (S f) x e)).
    { destruct x; try discriminate L; try (exfalso; eapply No; reflexivity); cbn [exec_s]; ps. }
    exact (Pm _ _ _ H). }
  assert (Df : forall e1 v y s1 e2 s2, define e1 v y s1 = (Some e2, s2) -> eo e2 = eo e1).
  { intros e1 v y s1 e2 s2 D. destruct (define_spec _ _ _ _ _ _ D) as [-> _]. reflexivity. }
  assert (Mv : forall w tk s0 xe s1, rdt e w tk s0 = (Some xe, s1) -> eo (snd xe) = eo e).
  { intros w tk s0 xe s1 R. destruct (rdt_spec _ _ _ _ _ _ R) as (y0 & _ & _ & _ & ->). destruct (xfer tk y0); reflexivity. }
  assert (Ru : forall w s0 xe s1, rd e w false s0 = (Some xe, s1) -> snd xe = e).
  { intros w s0 [y e1] s1 R. destruct (rd_spec_ _ _ _ R) as (_&_&Q&_). exact Q. }
  destruct x; try discriminate L; cbn [wf_stmt] in W; try discriminate W; try (exfalso; eapply No; reflexivity); try (exfalso; eapply Nd; reflexivity);
    cbn [exec_s] in H;
    try (match type of H with context [rdrets e 0 ?vs] => unfold mbind at 1 in H; destruct (rdrets e 0 vs s) as [[q|] s1] eqn:R; [|discriminate H];
         unfold mret in H; injection H as <- _; cbn [eo]; exact (rdrets_eo _ _ _ _ R) end);
    unfold mbind in H;
    try (match type of H with context [rd e ?w false ?s0] => let R := fresh in destruct (rd e w false s0) as [[?|] ?] eqn:R; [apply Ru in R|discriminate] end;
         made H; unfold freshM in H; cbv beta iota in H; apply Df in H; congruence);
    try (match type of H with context [rdt e ?w (rtk e) ?s0] => let R := fresh in destruct (rdt e w (rtk e) s0) as [[?|] ?] eqn:R; [apply Mv in R|discriminate] end;
         unfold mret in H; injection H as <- _; cbn [eo]; assumption);
    made H; repeat match type of H with
      | context [rdt e ?w ?tk ?s0] => let R := fresh "R" in destruct (rdt e w tk s0) as [[?|] ?] eqn:R; [apply Mv in R|discriminate]
      | define _ _ _ _ = _ => apply Df in H; congruence
      | mret _ _ = _ => unfold mret in H; injection H as <- _; (reflexivity || congruence)
      | (Some _, _) = _ => injection H as <- _; (reflexivity || congruence)
      | context [match ?m with (_, _) => _ end] => destruct m as [[?|] ?]; [|discriminate]
      | context [if ?c then _ else _] => destruct c; try (unfold deadderef in H; discriminate)
      | context [match ?y with _ => _ end] => destruct y; try (unfold mabort in H; discriminate)
      end; cbn [eo]; congruence.
Qed.

(* ---------- the end of a scope, and of a frame ---------- *)
Lemma alook_in : forall (l:list (nat*nat)) k o, NoDup (map fst l) -> In (k,o) l -> alook l k = Some o.
Proof. induction l as [|[a b] r IH]; intros k o N J; [destruct J|]. cbn [map fst] in N. inversion N; subst. cbn [alook].
  destruct J as [J|J]; [injection J as -> ->; rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb_spec a k) as [->|Ne]; [exfalso; apply H1; apply (in_map fst _ _ J)|exact (IH _ _ H2 J)]. Qed.
Lemma in_adel : forall (l:list (nat*nat)) k p, In p l -> fst p <> k -> In p (adel l k).
Proof. induction l as [|[a b] r IH]; intros k p J N; [destruct J|]. cbn [adel]. destruct J as [<-|J].
  - cbn [fst] in N. destruct (Nat.eqb_spec a k); [congruence|left; reflexivity].
  - destruct (Nat.eqb a k); [exact J|right; apply IH; assumption]. Qed.
Lemma kill_dead : forall i s u s', kill i s = (Some u, s') -> forall ob, alook (objt s') i = Some ob -> alive ob = false.
Proof. intros i s u s' H ob. unfold kill, modobj in H. destruct (alook (objt s) i) as [o0|]; [|discriminate]. injection H as _ <-. cbn [objt].
  rewrite FrameWalk.alook_aset, Nat.eqb_refl. intro Q. injection Q as <-. reflexivity. Qed.
Lemma kill_scope_nm : forall ents e s e' s', (forall d, In d ents -> dsv d = None /\ dso d = None) -> NoDup (map fst (ev e)) -> NoDup (map fst (eo e)) ->
  mfold (fun d e => match alook (eo e) (dn d) with
                    | Some oid => _ <- kill oid ;; mret (unbind e d)
                    | None => mret (unbind e d) end) ents e s = (Some e', s') ->
  NR s s' (ids e) (ids e').
Proof. induction ents as [|d r IH]; intros e s e' s' Hd Nv No K; cbn [mfold] in K.
  - unfold mret in K. injection K as <- <-. intros H X. exact X.
  - destruct (Hd d (or_introl eq_refl)) as [D1 D2].
    destruct (OriginInvRun.unbind_step e d D1 D2 Nv No) as (Nv1 & No1 & _).
    assert (Eo1 : eo (unbind e d) = adel (eo e) (dn d)) by (unfold unbind; cbn [eo]; rewrite D2; reflexivity).
    unfold mbind at 1 in K.
    destruct (alook (eo e) (dn d)) as [oid|] eqn:A.
    + unfold mbind in K. destruct (kill oid s) as [[u|] s1] eqn:Kl; [|discriminate]. unfold mret in K.
      refine (@NR_trans _ s1 _ _ (ids (unbind e d)) _ _ (IH _ _ _ _ (fun d0 J => Hd d0 (or_intror J)) Nv1 No1 K)).
      intros H X o ob Ho Lv Nd_. destruct (pres_kill oid s Kl) as [Lt Back]. destruct (Back _ _ Ho Lv Nd_) as (ob0 & H0 & L0 & N0).
      destruct (X _ _ H0 L0 N0) as [Y|Y]; [left; lia|]. right. apply in_app_or in Y. apply in_or_app. destruct Y as [Y|Y]; [|right; exact Y].
      left. unfold ids in Y |- *. rewrite Eo1. apply in_map_iff in Y as ([k o1] & Q & Y). cbn [snd] in Q. subst o1. apply in_map_iff. exists (k,o). split; [reflexivity|].
      apply in_adel; [exact Y|]. cbn [fst]. intro Qk. subst k. rewrite (alook_in _ _ _ No Y) in A. injection A as ->.
      rewrite (@kill_dead _ _ _ _ Kl _ Ho) in Lv. discriminate Lv.
    + unfold mret in K. refine (@NR_trans _ s _ _ (ids (unbind e d)) _ _ (IH _ _ _ _ (fun d0 J => Hd d0 (or_intror J)) Nv1 No1 K)).
      apply NR_Rn; [apply Rn_refl|]. intros o J. unfold ids in J |- *. rewrite Eo1, (FrameWalk.adel_none _ _ A). exact J. Qed.
Lemma kill_decl_nm : forall Pm D e e1 n0 s e' s', OriginInvRun.after Pm D e e1 -> n0 = length (decl e) -> kill_decl e1 n0 s = (Some e', s') ->
  NR s s' (ids e1) (ids e').
Proof. intros Pm D e e1 n0 s e' s' (S1 & l & Dq & _) -> H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?ff ?x e1 s] => destruct (mfold ff x e1 s) as [[e2|] s1] eqn:Fo; [|discriminate H] end.
  unfold mret in H. injection H as <- <-. unfold ids. cbn [eo].
  assert (Sk : skipn (length (decl e)) (decl e1) = l). { rewrite Dq, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite Sk in Fo. refine (@kill_scope_nm (rev l) e1 s e2 s1 _ (OriginInvRun.sc_ev S1) (OriginInvRun.sc_eo S1) Fo).
  intros d J. apply (OriginInvRun.sc_hid S1). rewrite Dq. apply in_or_app. right. apply in_rev. exact J. Qed.
Lemma kills_nm : forall (l:list (nat*nat)) u s u' s', mfold (fun po (_:unit) => kill (snd po)) l u s = (Some u', s') ->
  Rn s s' /\ forall o ob, In o (map snd l) -> alook (objt s') o = Some ob -> alive ob = false.
Proof. induction l as [|a r IH]; intros u s u' s' H; cbn [mfold] in H.
  - unfold mret in H. injection H as _ <-. split; [apply Rn_refl|intros o ob []].
  - unfold mbind in H. destruct (kill (snd a) s) as [[v|] s1] eqn:Kl; [|discriminate]. destruct (IH _ _ _ _ H) as [R D]. split; [exact (Rn_trans (pres_kill _ _ Kl) R)|].
    intros o ob [<-|J] Ho; [|exact (D _ _ J Ho)]. destruct (alive ob) eqn:L; [|reflexivity]. destruct (named ob) eqn:N.
    + destruct R as [_ Back]. destruct (Back _ _ Ho L N) as (ob1 & H1 & L1 & _). rewrite (@kill_dead _ _ _ _ Kl _ H1) in L1. discriminate.
    + exfalso. assert (K : forall i s0 ob0, alook (objt s0) i = Some ob0 -> alive ob0 = false ->
                 forall (l0:list (nat*nat)) u0 u1 s2, mfold (fun po (_:unit) => kill (snd po)) l0 u0 s0 = (Some u1, s2) -> forall ob2, alook (objt s2) i = Some ob2 -> alive ob2 = false).
      { clear. intros i s0 ob0 H0 D0 l0. revert s0 ob0 H0 D0. induction l0 as [|z t IHt]; intros s0 ob0 H0 D0 u0 u1 s2 H ob2 H2; cbn [mfold] in H.
        - unfold mret in H. injection H as _ <-. congruence.
        - unfold mbind in H. destruct (kill (snd z) s0) as [[v|] s3] eqn:Kl; [|discriminate]. unfold kill, modobj in Kl.
          destruct (alook (objt s0) (snd z)) as [oz|] eqn:Z; [|discriminate]. injection Kl as _ <-.
          destruct (Nat.eq_dec (snd z) i) as [Q|Q].
          + refine (IHt _ {| alive := false; cells := cells oz; mngc := mngc oz; named := named oz; sby := sby oz |} _ eq_refl _ _ _ H _ H2). cbn [objt]. rewrite FrameWalk.alook_aset, Q, Nat.eqb_refl. reflexivity.
          + refine (IHt _ ob0 _ D0 _ _ _ H _ H2). cbn [objt]. rewrite FrameWalk.alook_aset. destruct (Nat.eqb_spec (snd z) i); [congruence|exact H0]. }
      destruct (alook (objt s1) (snd a)) as [ob1|] eqn:H1.
      * rewrite (K _ _ _ H1 (@kill_dead _ _ _ _ Kl _ H1) _ _ _ _ H _ Ho) in L. discriminate.
      * unfold kill, modobj in Kl. destruct (alook (objt s) (snd a)); [|discriminate]. injection Kl as _ <-. cbn [objt] in H1. rewrite FrameWalk.alook_aset, Nat.eqb_refl in H1. discriminate. Qed.

(* ====================== the run ====================== *)
Section Run.
  Variable P : prog.
  Variable entry : nat.
  Hypothesis W : wf P entry = true.
  Let Q := map resolve_fn P.

  Definition goS (f:nat) := fix go (l:list stmt) (e:env) {struct l} : M env :=
    match l with [] => mret e | s::r => e' <- exec_s Q f s e ;; if retstop s e' then mret e' else go r e' end.

  Definition PS (f:nat) : Prop := forall x Pm I rt e s e' s', body_ok Q I rt x -> OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (dnums x) -> NoDup (dnums x) ->
    exec_s Q f x e s = (Some e', s') -> OriginInvRun.after Pm (dnums x) e e' /\ NR s s' (ids e) (ids e').

  Lemma list_nm : forall f, PS f -> forall l Pm I rt e s e' s', Forall (body_ok Q I rt) l -> OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (flat_map dnums l) ->
    NoDup (flat_map dnums l) -> goS f l e s = (Some e', s') -> OriginInvRun.after Pm (flat_map dnums l) e e' /\ NR s s' (ids e) (ids e').
  Proof. intros f IH. induction l as [|x r IHl]; intros Pm I rt e s e' s' Bo S A Nd H; cbn [goS] in H; fold (goS f) in H.
    - unfold mret in H. injection H as <- <-. split; [exact (OriginInvRun.after_refl _ S)|intros H0 X; exact X].
    - inversion Bo as [|? ? Bx Br]; subst. cbn [flat_map] in A, Nd. unfold mbind in H. destruct (exec_s Q f x e s) as [[e1|] s1] eqn:X; [|discriminate].
      destruct (IH x Pm I rt e s e1 s1 Bx S (fun v J => A v (in_or_app _ _ _ (or_introl J))) (NoDup_app_remove_r _ _ Nd) X) as [Af Nr1].
      destruct (retstop x e1).
      { unfold mret in H. injection H as <- <-. split; [|exact Nr1]. refine (LockstepRun.after_incl Af _). cbn [flat_map]. apply incl_appl, incl_refl. }
      assert (Ar : OriginInvRun.ahead Pm e1 (flat_map dnums r)).
      { refine (LockstepRun.sc_ahead_step Af (fun v J => A v (in_or_app _ _ _ (or_intror J))) _). intros v J K. exact (LockstepRun.nodup_disj _ _ _ Nd K J). }
      destruct (IHl Pm I rt e1 s1 e' s' Br (proj1 Af) Ar (NoDup_app_remove_l _ _ Nd) H) as [Af2 Nr2].
      split; [exact (LockstepRun.after_trans Af Af2)|exact (NR_trans Nr1 Nr2)]. Qed.

  (** a scope: the body, then the end of what it declared *)
  Lemma scope_nm : forall f, PS f -> forall l Pm I rt e s e' s', Forall (body_ok Q I rt) l -> OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (flat_map dnums l) ->
    NoDup (flat_map dnums l) -> (e1 <- goS f l e ;; kill_decl e1 (length (decl e))) s = (Some e', s') ->
    OriginInvRun.Sc Pm e' /\ decl e' = decl e /\ NR s s' (ids e) (ids e').
  Proof. intros f IH l Pm I rt e s e' s' Bo S A Nd H. unfold mbind in H. destruct (goS f l e s) as [[e1|] s1] eqn:G; [|discriminate].
    destruct (@list_nm f IH l Pm I rt e s e1 s1 Bo S A Nd G) as [Af Nr1]. destruct (@OriginInvRun.end_scope _ _ _ _ _ _ _ _ S Af eq_refl H) as [S' D']. split; [exact S'|]. split; [exact D'|].
    exact (NR_trans Nr1 (kill_decl_nm Af eq_refl H)). Qed.

  Lemma after_nodecl : forall Pm D e e', OriginInvRun.Sc Pm e' -> decl e' = decl e -> OriginInvRun.after Pm D e e'.
  Proof. intros Pm D e e' S Dq. split; [exact S|]. exists []. rewrite app_nil_r. split; [exact Dq|intros v []]. Qed.

  Theorem exec_nm : forall f, PS f.
  Proof.
    induction f as [f IH] using lt_wf_ind. destruct f as [|f]; intros x Pm I rt e s e' s' Bo S A Nd H; [discriminate H|].
    destruct (Bo x (st_self x)) as [Wx _].
    destruct (leaf x) eqn:Lf.
    - assert (Af : OriginInvRun.after Pm (dnums x) e e').
      { rewrite (@LockstepRun.leaf_fuel _ Q f x e s Lf) in H. exact (@OriginInvRun.leaf_after _ Q I rt Pm x e s e' s' Lf Wx H S A). }
      split; [exact Af|].
      assert (DO : (exists v t, x = SObj v t) \/ (exists v t, x = SDecl v t) \/ ((forall v t, x <> SObj v t) /\ (forall v t, x <> SDecl v t))).
      { destruct x; try (right; right; split; intros; discriminate); [left; eauto|right; left; eauto]. }
      destruct DO as [(v & t & ->)|[(v & t & ->)|[No Ndl]]].
      + cbn [exec_s] in H. unfold mbind in H. destruct (mkobj true _ s) as [[i|] s1] eqn:M; [|discriminate]. unfold mret in H. injection H as <- <-.
        unfold mkobj in M. injection M as <- <-. assert (Fv : alook (eo e) v = None) by exact (proj2 (OriginInvRun.fresh_of v S (A v (or_introl eq_refl)))).
        intros H0 K o ob Ho Lv Nm_. cbn [objt litid] in Ho |- *. unfold ids. cbn [decl_obj eo].
        assert (Ins : forall z, In z (map snd (eo e)) -> In z (map snd (aset (eo e) v (Datatypes.S (nid s))))).
        { intros z J. apply in_map_iff in J as ([k z0] & Qz & J). cbn [snd] in Qz. subst z0. apply in_map_iff. exists (k,z). split; [reflexivity|].
          clear - Fv J. induction (eo e) as [|[a b] r IHr]; [destruct J|]. cbn [alook] in Fv. destruct (Nat.eqb a v) eqn:Qa; [discriminate|]. cbn [aset]. rewrite Qa.
          destruct J as [J|J]; [left; exact J|right; exact (IHr Fv J)]. }
        rewrite FrameWalk.alook_aset in Ho. destruct (Nat.eqb_spec (Datatypes.S (nid s)) o) as [<-|Ne].
        * right. apply in_or_app. left. apply in_map_iff. exists (v, Datatypes.S (nid s)). split; [reflexivity|].
          clear. induction (eo e) as [|[a b] r IHr]; [left; reflexivity|]. cbn [aset]. destruct (Nat.eqb a v) eqn:Q2; [apply Nat.eqb_eq in Q2; subst a; left; reflexivity|right; exact IHr].
        * destruct (K _ _ Ho Lv Nm_) as [Y|Y]; [left; exact Y|]. right. apply in_app_or in Y. apply in_or_app. destruct Y as [Y|Y]; [left; apply Ins; exact Y|right; exact Y].
      + cbn [exec_s] in H. unfold mret in H. injection H as <- <-. assert (Fv : alook (eo e) v = None) by exact (proj2 (OriginInvRun.fresh_of v S (A v (or_introl eq_refl)))).
        apply NR_Rn; [apply Rn_refl|]. unfold ids. cbn [decl_var eo]. rewrite (FrameWalk.adel_none _ _ Fv). apply incl_refl.
      + destruct (@leaf_keep Q I rt f x e s e' s' Lf Wx No Ndl H) as [R Eq]. apply NR_Rn; [exact R|]. unfold ids. rewrite Eq. apply incl_refl.
    - destruct x as [| | | | | | | | | | | | | |a b|b|b| |cv gn args| | | | | |xl xb|xe]; try discriminate Lf.
      + (* SIf *)
        destruct (body_ok_if Bo) as (Fa & Fb). cbn [exec_s] in H. fold (goS f) in H. unfold mbind at 1 in H. destruct (choose 2 s) as [[c|] s0] eqn:C; [|discriminate].
        cbn [dnums] in A, Nd |- *. rewrite !dnums_go in A, Nd |- *.
        assert (R0 : NR s s0 (ids e) (ids e)) by (apply NR_Rn; [exact (pres_choose 2 s C)|apply incl_refl]).
        assert (Br : OriginInvRun.Sc Pm e' /\ decl e' = decl e /\ NR s0 s' (ids e) (ids e')).
        { destruct (Nat.eqb c 0).
          - exact (@scope_nm f (IH f ltac:(lia)) a Pm I rt e s0 e' s' Fa S (fun v J => A v (in_or_app _ _ _ (or_introl J))) (NoDup_app_remove_r _ _ Nd) H).
          - exact (@scope_nm f (IH f ltac:(lia)) b Pm I rt e s0 e' s' Fb S (fun v J => A v (in_or_app _ _ _ (or_intror J))) (NoDup_app_remove_l _ _ Nd) H). }
        destruct Br as (S' & D' & Nr). split; [exact (@after_nodecl _ _ _ _ S' D')|exact (NR_trans R0 Nr)].
      + (* SLoop *)
        pose proof (Bo) as Bl. cbn [exec_s] in H. unfold mbind at 1 in H. destruct (choose 2 s) as [[c|] s0] eqn:C; [|discriminate].
        assert (R0 : NR s s0 (ids e) (ids e)) by (apply NR_Rn; [exact (pres_choose 2 s C)|apply incl_refl]).
        destruct (Nat.eqb c 1).
        2:{ unfold mret in H. injection H as <- <-. split; [exact (OriginInvRun.after_refl _ S) || exact (@after_nodecl _ _ _ _ S eq_refl)|exact R0]. }
        unfold mbind in H. destruct (exec_s Q f (SBlk b) e s0) as [[e1|] s1] eqn:X; [|discriminate].
        assert (Bb : Forall (body_ok Q I rt) b).
        { apply body_ok_list. intros z J. apply Bo. rewrite st_all_loop. right. exact J. }
        cbn [dnums] in A, Nd. rewrite dnums_go in A, Nd.
        assert (Blk : OriginInvRun.Sc Pm e1 /\ decl e1 = decl e /\ NR s0 s1 (ids e) (ids e1)).
        { destruct f as [|f']; [discriminate X|]. cbn [exec_s] in X. fold (goS f') in X.
          exact (@scope_nm f' (IH f' ltac:(lia)) b Pm I rt e s0 e1 s1 Bb S A Nd X). }
        destruct Blk as (S1 & D1 & Nr1). destruct (retstop (SBlk b) e1).
        { unfold mret in H. injection H as <- <-. split; [exact (@after_nodecl _ _ _ _ S1 D1)|exact (NR_trans R0 Nr1)]. }
        assert (A1 : OriginInvRun.ahead Pm e1 (dnums (SLoop b))).
        { cbn [dnums]. rewrite dnums_go. intros v J. destruct (A v J) as [A1 A2]. split; [|exact A2]. unfold OriginInvRun.dns. rewrite D1. exact A1. }
        assert (N1 : NoDup (dnums (SLoop b))) by (cbn [dnums]; rewrite dnums_go; exact Nd).
        destruct (IH f ltac:(lia) (SLoop b) Pm I rt e1 s1 e' s' Bl S1 A1 N1 H) as [Af2 Nr2].
        split; [|exact (NR_trans R0 (NR_trans Nr1 Nr2))].
        destruct Af2 as (S2 & l2 & Q2 & I2). split; [exact S2|]. exists l2. split; [rewrite Q2, D1; reflexivity|exact I2].
      + (* SBlk *)
        cbn [exec_s] in H. fold (goS f) in H. cbn [dnums] in A, Nd |- *. rewrite !dnums_go in A, Nd |- *.
        destruct (@scope_nm f (IH f ltac:(lia)) b Pm I rt e s e' s' (body_ok_blk Bo) S A Nd H) as (S' & D' & Nr). split; [exact (@after_nodecl _ _ _ _ S' D')|exact Nr].
      + (* SCall *)
        cbn [exec_s] in H. fold (goS f) in H. destruct (find_fn Q gn) as [h|] eqn:Fg; [|discriminate H].
        unfold mbind at 1 in H. match type of H with context [match ?m s with _ => _ end] => destruct (m s) as [[ae|] s1] eqn:Rd; [|discriminate H] end.
        assert (Rd' : RunKinds.rdargs args (params h) e s = (Some ae, s1)) by exact Rd.
        pose proof (@LockstepCalls.vle_rdargs _ _ _ _ _ _ Rd') as Vle. destruct (Vle) as (Eo1 & _).
        assert (R1 : Rn s s1).
        { assert (G : forall l ps e0, pres (RunKinds.rdargs l ps e0)).
          { induction l as [|a0 r0 IHr]; intros ps e0; cbn [RunKinds.rdargs]; [apply pres_ret|]. apply pres_bind; [apply pres_rdt|intros xe].
            apply pres_bind; [apply IHr|intros yr; apply pres_ret]. }
          exact (G _ _ _ _ _ _ Rd'). }
        set (e1 := snd ae) in *. set (en := mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti Q h) (ret h)) in *.
        unfold mbind at 1 in H. destruct (goS f (body h) en s1) as [[ne|] s2] eqn:Bd; [|discriminate H].
        pose proof (@RunKinds.wf_prog_ok _ P entry W gn h Fg) as Fo.
        assert (Hr : exists g0, h = resolve_fn g0).
        { unfold Q in Fg. rewrite find_fn_res in Fg. destruct (find_fn P gn) as [g0|]; [|discriminate]. cbn in Fg. injection Fg as <-. eauto. }
        destruct Hr as (g0 & Qh). pose proof (OriginInvRun.fn_names g0) as (Np & Ndn & Disj_). rewrite <- Qh in Np, Ndn, Disj_.
        assert (Sc0 : OriginInvRun.Sc (map fst (params h)) en).
        { constructor; cbn [en ev eo decl].
          - intros u [Iu|[]]. right. apply in_map_iff in Iu as ([a x] & Qa & Iu). cbn in Qa. subst a.
            destruct (RunKinds.bind_In _ _ _ _ Iu) as [[]|(t & It)]. apply in_combine_l in It. apply in_map_iff. exists (u,t). auto.
          - exact (@OriginInvRun.bind_nodup (combine (params h) (fst ae)) [] (NoDup_nil _)).
          - constructor.
          - intros d0 []. }
        assert (Ndb : NoDup (flat_map dnums (body h))) by (cbn [dnums] in Ndn; rewrite dnums_go in Ndn; exact Ndn).
        assert (Ahb : OriginInvRun.ahead (map fst (params h)) en (flat_map dnums (body h))).
        { intros u Iu. split; [intros []|]. apply Disj_. cbn [dnums]. rewrite dnums_go. exact Iu. }
        assert (Fb : Forall (body_ok Q (infer Q h) (ret h)) (body h)) by (apply Forall_forall; exact (fo_body Fo)).
        destruct (@list_nm f (IH f ltac:(lia)) (body h) _ _ _ en s1 ne s2 Fb Sc0 Ahb Ndb Bd) as [_ Nr2].
        unfold mbind at 1 in H. destruct (mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt s2) as [[u|] s3] eqn:Kl; [|discriminate H].
        destruct (kills_nm _ _ _ Kl) as [Rk Dead].
        assert (Fin : exists s4, Rn s3 s4 /\ s' = s4 /\ eo e' = eo e1 /\ OriginInvRun.vle e e').
        { assert (Rv : forall xs vals e0 s0 e2 s2', recvs e0 xs vals s0 = (Some e2, s2') -> s2' = s0 /\ eo e2 = eo e0 /\ OriginInvRun.vle e0 e2).
          { induction xs as [|x0 xr IHx]; intros vals e0 s0 e2 s2' Q0; [cbn [recvs] in Q0; unfold mret in Q0; injection Q0 as <- <-; repeat split; apply OriginInvRun.vle_refl|].
            destruct vals as [|y0 yr]; cbn [recvs] in Q0; [unfold mret in Q0; injection Q0 as <- <-; repeat split; apply OriginInvRun.vle_refl|].
            unfold mbind in Q0. destruct (define e0 x0 y0 s0) as [[e3|] s5] eqn:Df; [|discriminate Q0].
            pose proof (OriginInvRun.vle_define _ _ _ _ Df) as V0. destruct (define_spec _ _ _ _ _ _ Df) as [Qe ->].
            destruct (IHx _ _ _ _ _ Q0) as (-> & E2 & V2). split; [reflexivity|]. split; [rewrite E2, Qe; reflexivity|exact (OriginInvRun.vle_trans V0 V2)]. }
          destruct cv as [|vv cr]; [unfold mret in H; injection H as <- <-; exists s3; split; [apply Rn_refl|]; split; [reflexivity|]; split; [reflexivity|exact Vle]|].
          destruct (eret ne) as [r0|]; [|discriminate H]. destruct (Rv _ _ _ _ _ _ H) as (-> & Eq & V). exists s3. split; [apply Rn_refl|]. split; [reflexivity|].
          split; [exact Eq|exact (OriginInvRun.vle_trans Vle V)]. }
        destruct Fin as (s4 & R4 & -> & Eq & Vf). split; [exact (@OriginInvRun.vle_after Pm _ e e' S Vf)|].
        intros H0 K. apply (NR_Rn R4 (incl_refl _)).
        assert (Ids1 : ids e1 = ids e) by (unfold ids; rewrite Eo1; reflexivity). assert (Ids' : ids e' = ids e) by (unfold ids in *; rewrite Eq; exact Ids1). rewrite Ids'.
        assert (K2 : Nm s2 (ids ne ++ ids e ++ H0)).
        { apply (Nr2 (ids e ++ H0)). cbn [en ids eo map app]. exact (NR_Rn R1 (incl_refl _) _ K). }
        intros o ob Ho Lv Nm_. destruct Rk as [Lt Back]. destruct (Back _ _ Ho Lv Nm_) as (ob0 & H2 & L2 & N2).
        destruct (K2 _ _ H2 L2 N2) as [Y|Y]; [left; lia|]. apply in_app_or in Y as [Y|Y]; [|right; exact Y].
        rewrite (Dead _ _ Y Ho) in Lv. discriminate Lv.
      + (* SLab *)
        cbn [exec_s] in H. unfold mbind in H. destruct (exec_s Q f (SBlk xb) e s) as [[e1|] s1] eqn:X; [|discriminate H]. unfold mret in H. injection H as <- <-.
        destruct (IH f ltac:(lia) (SBlk xb) Pm I rt e s e1 s1 (body_ok_lab Bo) S A Nd X) as [(S1 & l1 & Q1 & I1) Nr1].
        split; [|exact Nr1]. split; [destruct S1; constructor; assumption|]. exists l1. split; [exact Q1|exact I1].
  Qed.
End Run.
End WithTable.

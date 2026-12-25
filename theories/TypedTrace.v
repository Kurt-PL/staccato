(** TypedTrace.v -- the facts T2, T3, W of the trace, event by event.  [Typed tr]: at every event, the tokens read on the way of each of its loci
    obey T2; a write goes through a last reference that permits it (W); a [$] is made through [$] only (T3).  Each event's condition speaks of
    the state before it, so it is kept when the trace grows. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Trace TraceProof TraceSem SimInv CoreInv.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition evok (s:Trace.state) (X S:nat->bool) (e:event) : Prop :=
  (forall l, In l (map fst (main_accs e)) -> t2_ok X (derefs_l s l) = true)
  /\ (forall l k, In (l,k) (main_accs e) -> stores k = true -> forall q ds, evl s l = Some (q,ds) -> sway X S ds)
  /\ (forall dst src b, e = EMake dst src b -> tx b = true -> forallb X (derefs_l s src) = true)
  /\ (forall src dst, e = EMove src dst -> names (snd src) = true).
Definition Typed (tr:trace) : Prop := forall i e, nth_error tr i = Some e -> evok (Trace.st tr i) (excl tr) (stor tr) e.
Definition now (tr:trace) : Trace.state := Trace.st tr (length tr).

(* ---------- the tokens read on a way lie in memory ---------- *)
Lemma eval_toks : forall s sp p ds q ds', eval s sp p ds = Some (q,ds') -> forall u, In u ds' -> In u ds \/ exists q', look (sm s) q' = Some u.
Proof. intros s. induction sp as [|x sp IH]; intros p ds q ds' H u I; cbn [eval] in H; [injection H as _ <-; auto|].
  destruct x; [eapply IH; eauto|]. destruct (look (sm s) p) as [t|] eqn:L; [|discriminate].
  destruct (IH _ _ _ _ H u I) as [[<-|J]|M]; eauto. Qed.
Lemma derefs_toks : forall s l u, In u (derefs_l s l) -> exists q, look (sm s) q = Some u.
Proof. intros s l u I. unfold derefs_l, evl in I. destruct (eval s (snd l) (fst l, []) []) as [[q ds]|] eqn:E; [|destruct I].
  destruct (eval_toks _ _ _ _ _ _ E u I) as [[]|M]. exact M. Qed.
Lemma t2_ext : forall X X' ds, (forall u, In u ds -> X' u = X u) -> t2_ok X' ds = t2_ok X ds /\ forallb X' ds = forallb X ds.
Proof. intros X X'. induction ds as [|y r IH]; intros E; [auto|]. destruct IH as [A B]; [intros u I; apply E; right; exact I|].
  cbn [t2_ok forallb]. rewrite (E y (or_introl eq_refl)), A, B. auto. Qed.
Lemma sway_ext : forall X X' S0 S' ds, (forall u, In u ds -> X' u = X u /\ S' u = S0 u) -> sway X S0 ds -> sway X' S' ds.
Proof. intros X X' S0 S'. induction ds as [|u r IH]; intros E H; [exact I|]. destruct (E u (or_introl eq_refl)) as [Ex Es]. destruct H as [A B].
  split; [congruence|]. intros Xu. apply IH; [intros v J; apply E; right; exact J|apply B; congruence]. Qed.
Lemma evok_ext : forall s X X' S0 S' e, evok s X S0 e -> (forall q t, look (sm s) q = Some t -> X' t = X t /\ S' t = S0 t) -> evok s X' S' e.
Proof.
  intros s X X' S0 S' e (A&B&C&N4) E.
  assert (D : forall l u, In u (derefs_l s l) -> X' u = X u).
  { intros l u I. destruct (derefs_toks _ _ _ I) as [q L]. exact (proj1 (E _ _ L)). }
  split; [|split; [|split; [|exact N4]]].
  - intros l I. rewrite (proj1 (t2_ext X X' _ (D l))). auto.
  - intros l k I W q ds Ev. apply (sway_ext X X' S0 S' ds); [|eapply B; eauto]. intros u J0.
    assert (J : In u (derefs_l s l)) by (unfold derefs_l; rewrite Ev; exact J0). destruct (derefs_toks _ _ _ J) as [q' L]. exact (E _ _ L).
  - intros dst src b Q Tb. rewrite (proj2 (t2_ext X X' _ (D src))). eauto.
Qed.
Lemma st_mem_lt : forall tr i q t, i <= length tr -> look (sm (Trace.st tr i)) q = Some t -> t < length tr.
Proof. intros tr i q t L H. assert (Q : Trace.st tr i = now (firstn i tr)).
  { unfold now. rewrite firstn_length_le by exact L. unfold Trace.st. rewrite firstn_firstn, Nat.min_id. reflexivity. }
  rewrite Q in H. pose proof (proj1 (tok_in_mem _ _ _ H)). rewrite firstn_length_le in H0 by exact L. lia. Qed.

(* ---------- growth ---------- *)
Lemma typed_nil : Typed [].
Proof. intros i e H. destruct i; discriminate. Qed.
Lemma typed_snoc : forall tr e, Typed tr -> evok (now tr) (excl tr) (stor tr) e -> Typed (tr ++ [e]).
Proof.
  intros tr e T E i e0 H. destruct (Nat.lt_ge_cases i (length tr)) as [L|L].
  - rewrite nth_old in H by exact L. rewrite st_app by lia. apply (evok_ext _ (excl tr) _ (stor tr)); [exact (T _ _ H)|].
    intros q t M. apply st_mem_lt in M; [|lia]. split; [apply excl_old|apply stor_old]; exact M.
  - destruct (Nat.eq_dec i (length tr)) as [->|N].
    + rewrite nth_new in H. injection H as <-. rewrite st_app by lia. fold (now tr). apply (evok_ext _ (excl tr) _ (stor tr)); [exact E|].
      intros q t M. apply st_mem_lt in M; [|lia]. split; [apply excl_old|apply stor_old]; exact M.
    + rewrite (proj2 (nth_error_None _ _)) in H; [discriminate|]. rewrite snoc_len. lia.
Qed.
Lemma now_snoc : forall tr e, now (tr ++ [e]) = exec1 (length tr) e (now tr).
Proof. intros. unfold now. apply state_snoc. Qed.

(* ---------- events that read no token: every locus of theirs is a name followed by fields ---------- *)
Lemma eval_names : forall s sp p ds q ds', names sp = true -> eval s sp p ds = Some (q,ds') -> ds' = ds.
Proof. intros s. induction sp as [|x sp IH]; intros p ds q ds' N H; cbn [eval] in H; [injection H as _ <-; reflexivity|].
  destruct x; [eapply IH; [exact N|exact H]|discriminate N]. Qed.
Lemma derefs_names : forall s l, names (snd l) = true -> derefs_l s l = [].
Proof. intros s l N. unfold derefs_l, evl. destruct (eval s (snd l) (fst l, []) []) as [[q ds]|] eqn:E; [|reflexivity].
  exact (eval_names _ _ _ _ _ _ N E). Qed.
Definition nev (e:event) : Prop := forall l, In l (map fst (main_accs e)) -> names (snd l) = true.
Lemma evok_names : forall s X S0 e, nev e -> evok s X S0 e.
Proof. intros s X S0 e N. split; [|split; [|split]].
  - intros l I. rewrite (derefs_names _ _ (N _ I)). reflexivity.
  - intros l k I0 _ q ds Ev. assert (J : names (snd l) = true). { apply N. apply in_map_iff. exists (l,k). auto. }
    pose proof (derefs_names s l J) as D. unfold derefs_l in D. rewrite Ev in D. subst ds. exact I.
  - intros dst src b -> _. rewrite derefs_names; [reflexivity|]. apply N. left. reflexivity.
  - intros src dst ->. apply N. left. reflexivity.
Qed.
Lemma typed_names : forall l tr, Typed tr -> (forall e, In e l -> nev e) -> Typed (tr ++ l).
Proof. induction l as [|e l IH]; intros tr T N; [rewrite app_nil_r; exact T|]. change (e::l) with ([e] ++ l). rewrite app_assoc.
  apply IH; [apply typed_snoc; [exact T|apply evok_names; apply N; left; reflexivity]|intros x I; apply N; right; exact I]. Qed.
Lemma nev_quiet : forall e, main_accs e = [] -> nev e.
Proof. intros e H l I. rewrite H in I. destruct I. Qed.

(* ---------- what a token is, from the holding that shows it ---------- *)
Definition xk (k:kd) : bool := kx k.
Definition mk_ (k:kd) : bool := match k with KX | KM => true | _ => false end.
Lemma tribe_facts : forall tr k t, tribe_ok tr k t = true -> k <> KR -> excl tr t = xk k /\ stor tr t = mk_ k.
Proof. intros tr k t H N. unfold tribe_ok in H. destruct k; try congruence; apply andb_prop in H as [A B]; try apply negb_true_iff in A; try apply negb_true_iff in B; auto. Qed.
(** a store may go by the way *)
Definition hd_stor (tr:trace) (ds:list nat) : Prop := storing_way tr ds.
Lemma hd_nil : forall tr, hd_stor tr []. Proof. intro tr. exact Logic.I. Qed.

(* ---------- one event at a place ---------- *)
Lemma derefs_at : forall s l p ds, evl s l = Some (p,ds) -> derefs_l s l = ds.
Proof. intros s l p ds H. unfold derefs_l. rewrite H. reflexivity. Qed.
(** an event with one locus that may be followed through references, the other a name *)
Lemma evok_one : forall tr e l k p ds, main_accs e = [(l,k)] -> evl (now tr) l = Some (p,ds) -> t2_ok (excl tr) ds = true ->
  (stores k = true -> hd_stor tr ds) -> (forall d s b, e <> EMake d s b) -> evok (now tr) (excl tr) (stor tr) e.
Proof.
  intros tr e l k p ds M Ev T W N. split; [|split; [|split]].
  - rewrite M. intros x [<-|[]]. cbn [fst]. rewrite (derefs_at _ _ _ _ Ev). exact T.
  - rewrite M. intros x k0 [Q|[]] Wr q ds0 E. injection Q as <- <-. rewrite Ev in E. injection E as _ <-. exact (W Wr).
  - intros d s b Q. destruct (N _ _ _ Q).
  - intros a b Q. subst e. discriminate M.
Qed.
Lemma evok_read : forall tr l p ds, evl (now tr) l = Some (p,ds) -> t2_ok (excl tr) ds = true -> evok (now tr) (excl tr) (stor tr) (ERead l).
Proof. intros. eapply evok_one; eauto; [reflexivity|discriminate|discriminate]. Qed.
Lemma evok_touch : forall tr l p ds, evl (now tr) l = Some (p,ds) -> t2_ok (excl tr) ds = true -> hd_stor tr ds -> evok (now tr) (excl tr) (stor tr) (ETouch l).
Proof. intros. eapply evok_one; eauto; [reflexivity|discriminate]. Qed.
Lemma evok_make : forall tr d pd src p ds b, names (snd d) = true -> evl (now tr) d = Some (pd,[]) -> evl (now tr) src = Some (p,ds) ->
  t2_ok (excl tr) ds = true -> (tm b = true -> hd_stor tr ds) -> (tx b = true -> forallb (excl tr) ds = true) ->
  evok (now tr) (excl tr) (stor tr) (EMake d src b).
Proof.
  intros tr d pd src p ds b N Ed Es T W X. split; [|split; [|split; [|discriminate]]].
  - intros l [<-|[<-|[]]]; cbn [fst].
    + rewrite (derefs_at _ _ _ _ Es). exact T.
    + rewrite (derefs_names _ _ N). reflexivity.
  - intros l k [Q|[Q|[]]] Wr q ds0 E; injection Q as <- <-.
    + rewrite Es in E. injection E as _ <-. apply W. destruct b; try discriminate Wr; reflexivity.
    + rewrite Ed in E. injection E as _ <-. exact I.
  - intros d0 s0 b0 Q Tb. injection Q as <- <- <-. rewrite (derefs_at _ _ _ _ Es). auto.
Qed.

(* ---------- a movement of a value from [a] into [b] ---------- *)
Lemma typed_move : forall tr a b sk tk pa dsa pb dsb, Typed tr ->
  evl (now tr) a = Some (pa,dsa) -> t2_ok (excl tr) dsa = true ->
  evl (now tr) b = Some (pb,dsb) -> t2_ok (excl tr) dsb = true -> hd_stor tr dsb ->
  (sk <> KR -> exists t, look (sm (now tr)) pa = Some t /\ tribe_ok tr sk t = true) ->
  (kx sk = true -> forallb (excl tr) dsa = true) -> (is_transfer sk tk = true -> names (snd a) = true) ->
  (sk = KX -> kind_to sk tk = KM -> hd_stor tr dsa) ->
  Typed (tr ++ move_ev a b sk tk).
Proof.
  intros tr a b sk tk pa dsa pb dsb T Ea Ta Eb Tb Wb Tok Xa Na Hm.
  assert (Ha : is_transfer sk tk = true -> hd_stor tr dsa).
  { intros Q. pose proof (derefs_names (now tr) a (Na Q)) as D. rewrite (derefs_at _ _ _ _ Ea) in D. rewrite D. exact I. }
  assert (Two : forall e ka, main_accs e = [(a,ka); (b,KWrite)] -> (stores ka = true -> hd_stor tr dsa) -> (forall d s b, e <> EMake d s b) ->
    (forall x y, e = EMove x y -> names (snd x) = true) -> Typed (tr ++ [e])).
  { intros e ka M Wa N Nm. apply typed_snoc; [exact T|]. split; [|split; [|split; [|exact Nm]]].
    - rewrite M. intros l [<-|[<-|[]]]; cbn [fst]; [rewrite (derefs_at _ _ _ _ Ea); exact Ta|rewrite (derefs_at _ _ _ _ Eb); exact Tb].
    - rewrite M. intros l k [Q|[Q|[]]] Wr q ds0 E; injection Q as <- <-.
      + rewrite Ea in E. injection E as _ <-. exact (Wa Wr).
      + rewrite Eb in E. injection E as _ <-. exact Wb.
    - intros d s b0 Q. destruct (N _ _ _ Q). }
  assert (Raw : Typed (tr ++ [ERead a; EWrite b])).
  { change [ERead a; EWrite b] with ([ERead a] ++ [EWrite b]). rewrite app_assoc. apply typed_snoc.
    - apply typed_snoc; [exact T|]. exact (evok_read _ _ _ _ Ea Ta).
    - assert (Q : now (tr ++ [ERead a]) = now tr) by (rewrite now_snoc; reflexivity).
      assert (M : forall q t, look (sm (now tr)) q = Some t -> t < length tr) by (intros q t H; exact (proj1 (tok_in_mem _ _ _ H))).
      rewrite Q. apply (evok_ext _ (excl tr) _ (stor tr)); [|intros q t H; split; [apply excl_old|apply stor_old]; eauto].
      eapply evok_one; [reflexivity|exact Eb|exact Tb|intros _; exact Wb|discriminate]. }
  unfold move_ev. set (k := match tk with Some k' => if kd_decays sk k' then k' else sk | None => sk end).
  unfold is_transfer in Na, Ha. assert (Ek : kind_to sk tk = k) by reflexivity.
  assert (Kc : k = sk \/ (kd_decays sk k = true /\ k <> sk)).
  { unfold k. destruct tk as [k'|]; [|auto]. destruct (kd_decays sk k') eqn:D; [|auto]. destruct sk, k'; try discriminate D; (left; reflexivity) || (right; split; [exact D|discriminate]). }
  clearbody k.
  assert (Decay : k <> KR -> k <> sk -> kd_decays sk k = true -> Typed (tr ++ [EMake b (fst a, snd a ++ [Dr]) (tribe_of k)])).
  { intros Nr Ns D. assert (Sk : sk <> KR) by (intros ->; destruct k; discriminate D).
    destruct (Tok Sk) as (t&Lt&Ot). destruct (tribe_facts _ _ _ Ot Sk) as [Xt St].
    assert (Es : evl (now tr) (fst a, snd a ++ [Dr]) = Some (dsm (now tr) t, t :: dsa)).
    { unfold evl in *. cbn [fst snd]. rewrite eval_app, Ea. cbn [eval]. rewrite Lt. reflexivity. }
    apply typed_snoc; [exact T|]. split; [|split; [|split; [|discriminate]]].
    - intros l [<-|[<-|[]]]; cbn [fst].
      + rewrite (derefs_at _ _ _ _ Es). cbn [t2_ok]. rewrite Ta, Xt, andb_true_r. destruct sk; cbn [xk negb orb]; auto.
      + rewrite (derefs_at _ _ _ _ Eb). exact Tb.
    - intros l kk [Q|[Q|[]]] Wr q ds0 E; injection Q as <- <-.
      + rewrite Es in E. injection E as _ <-. destruct sk, k; cbn in D, Wr; try discriminate D; try discriminate Wr; try congruence.
        split; [exact St|intros _; apply Hm; congruence].
      + rewrite Eb in E. injection E as _ <-. exact Wb.
    - intros d s b0 Q Tb0. injection Q as _ <- <-. rewrite (derefs_at _ _ _ _ Es). cbn [forallb].
      destruct sk, k; cbn in D, Tb0; try discriminate D; try discriminate Tb0; try congruence; rewrite Xt; exact (Xa eq_refl). }
  destruct Kc as [->|[D N]].
  - destruct sk; rewrite ?Ek in Na, Ha; [apply (Two _ KXfer); [reflexivity|intros _; exact (Ha eq_refl)|discriminate|intros x y Q; injection Q as <- <-; exact (Na eq_refl)]
      |apply (Two _ KRead); [reflexivity|discriminate|discriminate|discriminate]
      |apply (Two _ KRead); [reflexivity|discriminate|discriminate|discriminate]|exact Raw
      |apply (Two _ KXfer); [reflexivity|intros _; exact (Ha eq_refl)|discriminate|intros x y Q; injection Q as <- <-; exact (Na eq_refl)]].
  - destruct sk, k; try discriminate D; try (exfalso; apply N; reflexivity); try exact Raw; apply Decay; (discriminate || exact N || exact D).
Qed.

(* ---------- the three facts of the theorem ---------- *)
Lemma typed_T4 : forall tr, Typed tr -> T4 tr.
Proof. intros tr T i src dst E. exact (proj2 (proj2 (proj2 (T _ _ E))) _ _ eq_refl). Qed.
Lemma typed_T2 : forall tr, Typed tr -> T2 tr.
Proof. intros tr T i l I. unfold loci in I. destruct (nth_error tr i) as [e|] eqn:E; [|destruct I]. exact (proj1 (T _ _ E) _ I). Qed.
Lemma typed_T3 : forall tr, Typed tr -> T3 tr.
Proof. intros tr T t b Lc X B. unfold lc in Lc. destruct (nth_error tr t) as [e|] eqn:E; [|congruence]. destruct e; try congruence.
  unfold excl in X. rewrite E in X.
  pose proof (proj1 (proj2 (proj2 (T _ _ E))) _ _ _ eq_refl X) as F. unfold base, via, lc in B. rewrite E in B.
  rewrite forallb_forall in F. apply F. destruct (derefs_l (Trace.st tr t) src) as [|x r]; [discriminate|]. injection B as ->. left. reflexivity. Qed.
Lemma typed_W : forall tr, Typed tr -> W tr.
Proof. intros tr T i l k q ds I Wr Ev. unfold accs in I. destruct (nth_error tr i) as [e|] eqn:E; [|destruct I].
  unfold accs_e in I. apply in_flat_map in I as ([l0 k0]&J&K). unfold expand in K. destruct K as [K|K].
  - injection K as -> ->. exact (proj1 (proj2 (T _ _ E)) _ _ J Wr _ _ Ev).
  - apply in_map_iff in K as (p&K&_). injection K as _ <-. discriminate Wr.
Qed.
End WithTable.

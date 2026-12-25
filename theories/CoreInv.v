(** CoreInv.v -- the step of the core invariant.  A boundary's facts are [Rep tr H]: every holding of [H] (a place of the trace and the value of
    [Sem] there) is as the trace says. *)
(** [H] is any list, so the holdings of suspended frames and hidden bindings are just a rest of [H] that a
    step does not touch.  Every statement is made of: nothing ([quiet]), a store of a non-reference, a movement of a value ([move_rep]: copy,
    transfer, decay, unmanaged), a new reference ([make_rep]), a vouched load ([adopt_rep]), the end of an object ([end_rep]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceProof TraceSem SimInv.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition mem_of (tr:trace) : mem := sm (Trace.st tr (length tr)).
Definition Rep (tr:trace) (H:list holding) : Prop := forall h, In h H -> val_ok tr h = true.
(** the part of the hypotheses of the theorem that the simulation establishes event by event *)
Definition Good (tr:trace) : Prop := Valid tr /\ T1 tr.
Definition managed_val (x:val) : bool := match x with VRef KR _ _ _ | VDead => false | _ => true end.

Lemma snoc_len : forall (tr:trace) e, length (tr ++ [e]) = S (length tr).
Proof. intros. rewrite app_length. cbn. lia. Qed.
Lemma state_snoc : forall tr e, Trace.st (tr ++ [e]) (length (tr ++ [e])) = exec1 (length tr) e (Trace.st tr (length tr)).
Proof. intros. rewrite snoc_len. rewrite (st_S (tr++[e]) (length tr) e).
  - rewrite st_app by lia. reflexivity.
  - rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma mem_snoc : forall tr e, mem_of (tr ++ [e]) = sm (exec1 (length tr) e (Trace.st tr (length tr))).
Proof. intros. unfold mem_of. rewrite state_snoc. reflexivity. Qed.
Lemma tok_in_mem : forall tr q t, look (mem_of tr) q = Some t -> t < length tr /\ tok tr t = true.
Proof. intros. exact (mem_tok _ _ _ _ H). Qed.

(** a holding at a place whose content an event leaves alone is still right *)
Lemma keep : forall tr l q x, val_ok tr (q,x) = true -> look (mem_of (tr ++ l)) q = look (mem_of tr) q -> val_ok (tr ++ l) (q,x) = true.
Proof. intros tr l q x V E. unfold val_ok, tribe_ok in *. unfold mem_of in E. cbn [fst snd] in *.
  destruct x as [|k lc0 lam f]; [rewrite E; exact V|].
  destruct k; rewrite E; try exact V;
    (destruct (look (sm (Trace.st tr (length tr))) q) as [t|] eqn:L; [|discriminate];
     pose proof (proj1 (mem_tok _ _ _ _ L)) as T; rewrite ?(tok_old tr l t T), ?(excl_old tr l t T), ?(stor_old tr l t T), ?(des_old tr l t T); exact V). Qed.
(** the general step: after some events, every holding is either an old one at an untouched place or is right by itself *)
Theorem step_general : forall tr l H H', Rep tr H ->
  (forall h, In h H' -> (In h H /\ look (mem_of (tr ++ l)) (fst h) = look (mem_of tr) (fst h)) \/ val_ok (tr ++ l) h = true) ->
  Rep (tr ++ l) H'.
Proof. intros tr l H H' R S [q x] I. destruct (S _ I) as [[J E]|V]; [|exact V]. apply keep; [apply R; exact J|exact E]. Qed.

(* ---------- what an event does to the memory ---------- *)
Definition here (tr:trace) (lc0:locus) : Trace.place := plc (Trace.st tr (length tr)) lc0.
Definition runs_at (tr:trace) (lc0:locus) (q:Trace.place) : Prop := exists ds, evl (Trace.st tr (length tr)) lc0 = Some (q,ds).
Lemma runs_here : forall tr lc0 q, runs_at tr lc0 q -> here tr lc0 = q.
Proof. intros tr lc0 q [ds E]. unfold here, plc. rewrite E. reflexivity. Qed.
(** a locus that names a binding always runs *)
Lemma runs_var : forall tr c, runs_at tr (vloc_ c) (vplace c).
Proof. intros. exists []. reflexivity. Qed.
Lemma pleqb_refl : forall q, pleqb q q = true. Proof. intros. apply pleqb_eq. reflexivity. Qed.
Lemma pleqb_neq : forall p q, p <> q -> pleqb p q = false.
Proof. intros p q N. destruct (pleqb p q) eqn:E; [apply pleqb_eq in E; contradiction|reflexivity]. Qed.

(* ---------- Valid and T1, event by event ---------- *)
Lemma good_snoc : forall tr e, Good tr ->
  (forall lc0, In lc0 (map fst (main_accs e)) -> evl (Trace.st tr (length tr)) lc0 <> None) ->
  (forall a b, e = ECopy a b -> forall y, look (mem_of tr) (here tr a) = Some y -> excl tr y = false) -> Good (tr ++ [e]).
Proof.
  intros tr e [V T] E C. split.
  - intros i lc0 I. unfold loci in I. destruct (Nat.lt_ge_cases i (length tr)) as [L|L].
    + rewrite nth_old in I by exact L. rewrite st_app by lia. apply V. unfold loci. exact I.
    + destruct (Nat.eq_dec i (length tr)) as [->|N].
      * rewrite nth_error_app2 in I by lia. rewrite Nat.sub_diag in I. cbn in I. rewrite st_app by lia. apply E. exact I.
      * rewrite (proj2 (nth_error_None _ _)) in I; [contradiction|]. rewrite snoc_len. lia.
  - intros i a b Ev y Ly. destruct (Nat.lt_ge_cases i (length tr)) as [L|L].
    + rewrite nth_old in Ev by exact L. rewrite st_app in Ly by lia.
      pose proof (proj1 (mem_tok _ _ _ _ Ly)). rewrite excl_old by lia. eapply T; eauto.
    + destruct (Nat.eq_dec i (length tr)) as [->|N].
      * rewrite nth_error_app2 in Ev by lia. rewrite Nat.sub_diag in Ev. cbn in Ev. injection Ev as ->.
        rewrite st_app in Ly by lia. pose proof (proj1 (mem_tok _ _ _ _ Ly)). rewrite excl_old by lia. eapply C; eauto.
      * rewrite (proj2 (nth_error_None _ _)) in Ev; [discriminate|]. rewrite snoc_len. lia.
Qed.

(* ---------- nothing ---------- *)
Theorem quiet_rep : forall tr l H H', Rep tr H -> forallb quiet l = true -> (forall h, In h H' -> In h H) -> Rep (tr ++ l) H'.
Proof. intros tr l H H' R Q S. apply step_general with H; [exact R|]. intros h I. left. split; [auto|].
  unfold mem_of. rewrite (mem_quiet tr l Q). reflexivity. Qed.
Lemma read_step : forall tr a q H, Good tr -> Rep tr H -> runs_at tr a q -> Good (tr ++ [ERead a]) /\ Rep (tr ++ [ERead a]) H.
Proof. intros tr a q H G R [ds A]. split.
  - apply good_snoc; [exact G| |discriminate]. cbn. intros lc0 [<-|[]]. rewrite A. discriminate.
  - apply quiet_rep with H; auto. Qed.

(* ---------- a store of something that is no reference (also: a variable is killed) ---------- *)
Theorem write_rep : forall tr d pd H H', Good tr -> Rep tr H -> runs_at tr d pd ->
  (forall h, In h H' -> (In h H /\ fst h <> pd) \/ (fst h = pd /\ managed_val (snd h) = false)) ->
  Good (tr ++ [EWrite d]) /\ Rep (tr ++ [EWrite d]) H'.
Proof.
  intros tr d pd H H' G R D S. pose proof (runs_here _ _ _ D) as Hd. split.
  - apply good_snoc; [exact G| |discriminate]. destruct D as [ds D]. cbn. intros lc0 [<-|[]]. rewrite D. discriminate.
  - assert (M : forall q, look (mem_of (tr ++ [EWrite d])) q = if pleqb pd q then None else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. cbn [exec1 sm]. rewrite look_del. fold (here tr d). rewrite Hd. reflexivity. }
    apply step_general with H; [exact R|]. intros [q x] I. destruct (S _ I) as [[J N]|[E V]].
    + left. split; [exact J|]. cbn [fst] in *. rewrite M, pleqb_neq by congruence. reflexivity.
    + right. cbn [fst snd] in *. subst q. unfold val_ok. cbn [fst snd].
      change (sm (Trace.st (tr ++ [EWrite d]) (length (tr ++ [EWrite d])))) with (mem_of (tr ++ [EWrite d])).
      rewrite M, pleqb_refl. destruct x as [|k lc0 lam f]; [reflexivity|]. destruct k; try discriminate. reflexivity.
Qed.

(* ---------- a new reference: [EMake] (a reference expression), [EWild]/[EAdopt] (from `%`) ---------- *)
Lemma new_val : forall tr e q k l lam f, tok (tr ++ [e]) (length tr) = true ->
  look (mem_of (tr ++ [e])) q = Some (length tr) ->
  k <> KR -> des (tr ++ [e]) (length tr) = eloc l ->
  excl (tr ++ [e]) (length tr) = kx k ->
  stor (tr ++ [e]) (length tr) = tm (tribe_of k) ->
  val_ok (tr ++ [e]) (q, VRef k l lam f) = true.
Proof. intros tr e q k l lam f T L N D Ex St. unfold val_ok, tribe_ok. cbn [fst snd].
  change (sm (Trace.st (tr ++ [e]) (length (tr ++ [e])))) with (mem_of (tr ++ [e])). rewrite L, T, D, Ex, St.
  rewrite (proj2 (pleqb_eq _ _) eq_refl). destruct k; try reflexivity; congruence. Qed.
Lemma des_new : forall tr e, des (tr ++ [e]) (length tr) = dsm (exec1 (length tr) e (Trace.st tr (length tr))) (length tr).
Proof. intros. unfold des. rewrite <- snoc_len with (e:=e). rewrite state_snoc. reflexivity. Qed.
Lemma nth_new : forall (tr:trace) e, nth_error (tr ++ [e]) (length tr) = Some e.
Proof. intros. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

Theorem make_rep : forall tr dst src pd ps k l lam f H H', Good tr -> Rep tr H -> runs_at tr dst pd -> runs_at tr src ps ->
  k <> KR -> ps = eloc l ->
  (forall h, In h H' -> (In h H /\ fst h <> pd) \/ h = (pd, VRef k l lam f)) ->
  Good (tr ++ [EMake dst src (tribe_of k)]) /\ Rep (tr ++ [EMake dst src (tribe_of k)]) H'.
Proof.
  intros tr dst src pd ps k l lam f H H' G R D Sr NK Ps S. set (e := EMake dst src (tribe_of k)).
  pose proof (runs_here _ _ _ D) as Hd. pose proof (runs_here _ _ _ Sr) as Hs. split.
  - apply good_snoc; [exact G| |discriminate]. destruct D as [ds D], Sr as [ss Sr]. subst e. cbn. intros lc0 [<-|[<-|[]]]; [rewrite Sr|rewrite D]; discriminate.
  - assert (M : forall q, look (mem_of (tr ++ [e])) q = if pleqb pd q then Some (length tr) else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. subst e. cbn [exec1 sm]. rewrite look_put. fold (here tr dst). rewrite Hd. reflexivity. }
    apply step_general with H; [exact R|]. intros [q x] I. destruct (S _ I) as [[J N]|E].
    + left. split; [exact J|]. cbn [fst] in *. rewrite M, pleqb_neq by congruence. reflexivity.
    + right. injection E as -> ->. apply new_val.
      * unfold tok. rewrite nth_new. reflexivity.
      * rewrite M, pleqb_refl. reflexivity.
      * exact NK.
      * rewrite des_new. subst e. cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. fold (here tr src). rewrite Hs. exact Ps.
      * unfold excl. rewrite nth_new. subst e. destruct k; try reflexivity; congruence.
      * unfold stor. rewrite nth_new. subst e. destruct k; try reflexivity; congruence.
Qed.
Theorem adopt_rep : forall tr qc via_ k l lam f H H', Good tr -> Rep tr H -> k <> KR ->
  (forall h, In h H' -> (In h H /\ fst h <> qc) \/ h = (qc, VRef k l lam f)) ->
  Good (tr ++ [EAdopt qc (tribe_of k) (eloc l) via_]) /\ Rep (tr ++ [EAdopt qc (tribe_of k) (eloc l) via_]) H'.
Proof.
  intros tr qc via_ k l lam f H H' G R NK S. set (e := EAdopt qc (tribe_of k) (eloc l) via_). split.
  - apply good_snoc; [exact G| |discriminate]. subst e. cbn. intros lc0 [].
  - assert (M : forall q, look (mem_of (tr ++ [e])) q = if pleqb qc q then Some (length tr) else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. subst e. cbn [exec1 sm]. apply look_put. }
    apply step_general with H; [exact R|]. intros [q x] I. destruct (S _ I) as [[J N]|E].
    + left. split; [exact J|]. cbn [fst] in *. rewrite M, pleqb_neq by congruence. reflexivity.
    + right. injection E as -> ->. unfold val_ok, tribe_ok. cbn [fst snd].
      change (sm (Trace.st (tr ++ [e]) (length (tr ++ [e])))) with (mem_of (tr ++ [e])). rewrite M, pleqb_refl.
      assert (T : tok (tr ++ [e]) (length tr) = true) by (unfold tok; rewrite nth_new; reflexivity).
      assert (D : des (tr ++ [e]) (length tr) = eloc l) by (rewrite des_new; subst e; cbn [exec1 dsm]; unfold upd; rewrite Nat.eqb_refl; reflexivity).
      rewrite T, D, (proj2 (pleqb_eq _ _) eq_refl). unfold excl, stor. rewrite nth_new. subst e. destruct k; cbn; congruence.
Qed.

(* ---------- the end of an object ---------- *)
Theorem end_rep : forall tr o H H', Good tr -> Rep tr H -> (forall h, In h H' -> In h H /\ fst (fst h) <> o) ->
  Good (tr ++ [EEnd o]) /\ Rep (tr ++ [EEnd o]) H'.
Proof.
  intros tr o H H' G R S. split.
  - apply good_snoc; [exact G| |discriminate]. cbn. intros lc0 [].
  - apply step_general with H; [exact R|]. intros h I. destruct (S _ I) as [J N]. left. split; [exact J|].
    rewrite mem_snoc. cbn [exec1 sm]. rewrite look_wipe. replace (isunder (o,[]) (fst h)) with false; [reflexivity|].
    symmetry. unfold isunder, under. cbn [fst]. destruct (Nat.eqb o (fst (fst h))) eqn:E; [|reflexivity]. apply Nat.eqb_eq in E. congruence.
Qed.

(* ---------- the movement of a value: copy, transfer, decay, unmanaged ([TraceSem.move_ev], [Sem.conv]) ---------- *)

Lemma val_at : forall tr q k l lam f, val_ok tr (q, VRef k l lam f) = true -> k <> KR ->
  exists t, look (mem_of tr) q = Some t /\ tok tr t = true /\ tribe_ok tr k t = true /\ des tr t = eloc l.
Proof. intros tr q k l lam f V N. unfold val_ok in V. cbn [fst snd] in V.
  change (sm (Trace.st tr (length tr))) with (mem_of tr) in V. destruct k; try congruence;
    (destruct (look (mem_of tr) q) as [t|]; [|discriminate]; apply andb_prop in V as [V D]; apply andb_prop in V as [T B]; apply pleqb_eq in D; eauto 6). Qed.
Lemma runs_deref : forall tr a pa t, runs_at tr a pa -> look (mem_of tr) pa = Some t -> runs_at tr (fst a, snd a ++ [Dr]) (des tr t).
Proof. intros tr a pa t [ds E] L. unfold runs_at, evl in *. cbn [fst snd]. rewrite eval_app, E. cbn [eval]. unfold mem_of in L. rewrite L.
  rewrite dsm_des by exact (proj1 (mem_tok _ _ _ _ L)). eauto. Qed.
Lemma conv_managed : forall k l lam f tk, k <> KR -> kind_to k tk <> KR ->
  exists lam', conv tk (VRef k l lam f) = VRef (kind_to k tk) l lam' f.
Proof. intros k l lam f tk N N'. unfold conv, kind_to in *. destruct tk as [k'|]; [|eauto]. destruct (kd_decays k k'); [|eauto].
  destruct k'; try congruence; eauto. Qed.
Lemma conv_raw : forall k l lam f tk, kind_to k tk = KR -> managed_val (conv tk (VRef k l lam f)) = false.
Proof. intros k l lam f tk E. unfold conv, kind_to in *. destruct tk as [k'|]; [|subst; reflexivity].
  destruct (kd_decays k k'); subst; reflexivity. Qed.

(** the four shapes of a movement *)
Section Move.
Variables (tr:trace) (a b:locus) (pa pb:Trace.place) (H H':list holding).
Hypothesis G : Good tr.
Hypothesis R : Rep tr H.
Hypothesis A : runs_at tr a pa.
Hypothesis B : runs_at tr b pb.

Lemma move_raw :
  (forall h, In h H' -> (In h H /\ fst h <> pb) \/ (fst h = pb /\ managed_val (snd h) = false)) ->
  Good (tr ++ [ERead a; EWrite b]) /\ Rep (tr ++ [ERead a; EWrite b]) H'.
Proof. intros S. destruct (read_step tr a pa H G R A) as [G1 R1].
  change [ERead a; EWrite b] with ([ERead a] ++ [EWrite b]). rewrite app_assoc.
  assert (B1 : runs_at (tr ++ [ERead a]) b pb) by (destruct B as [ds B']; exists ds; rewrite state_snoc; exact B').
  apply write_rep with (pd:=pb) (H:=H); auto. Qed.

Lemma move_transfer : forall k l lam f, kx k = true -> In (pa, VRef k l lam f) H ->
  (forall h, In h H' -> (In h H /\ fst h <> pb /\ fst h <> pa) \/ h = (pb, VRef k l lam f)
                        \/ (fst h = pa /\ pa <> pb /\ managed_val (snd h) = false)) ->
  Good (tr ++ [EMove a b]) /\ Rep (tr ++ [EMove a b]) H'.
Proof.
  intros k l lam f Kx I S. assert (NK : k <> KR) by (intros ->; discriminate Kx).
  destruct (val_at _ _ _ _ _ _ (R _ I) NK) as (t & Lt & Tt & Bt & Dt).
  pose proof (runs_here _ _ _ A) as Ha. pose proof (runs_here _ _ _ B) as Hb. split.
  - apply good_snoc; [exact G| |discriminate]. destruct A as [da A'], B as [db B']. cbn. intros lc0 [<-|[<-|[]]]; [rewrite A'|rewrite B']; discriminate.
  - assert (M : forall q, look (mem_of (tr ++ [EMove a b])) q = if pleqb pb q then Some t else if pleqb pa q then None else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. cbn [exec1 sm]. rewrite look_put. fold (here tr a). fold (here tr b). rewrite Ha, Hb, look_del.
      unfold mem_of in Lt. rewrite Lt. reflexivity. }
    apply step_general with H; [exact R|]. intros [q x] J. destruct (S _ J) as [(J1&N&Na)|[E|(Q&Ne&V)]].
    + left. split; [exact J1|]. cbn [fst] in *. rewrite M, !pleqb_neq by congruence. reflexivity.
    + right. injection E as -> ->. unfold val_ok. cbn [fst snd].
      change (sm (Trace.st (tr ++ [EMove a b]) (length (tr ++ [EMove a b])))) with (mem_of (tr ++ [EMove a b])). rewrite M, pleqb_refl.
      pose proof (proj1 (mem_tok _ _ _ _ Lt)) as Ot. unfold tribe_ok in *.
      rewrite ?(tok_old tr _ t Ot), ?(excl_old tr _ t Ot), ?(stor_old tr _ t Ot), ?(des_old tr _ t Ot).
      rewrite Tt, Dt, (proj2 (pleqb_eq _ _) eq_refl). destruct k; try discriminate Kx; rewrite Bt; reflexivity.
    + right. cbn [fst snd] in *. subst q. unfold val_ok. cbn [fst snd].
      change (sm (Trace.st (tr ++ [EMove a b]) (length (tr ++ [EMove a b])))) with (mem_of (tr ++ [EMove a b])).
      rewrite M, (pleqb_neq pb pa) by congruence. rewrite pleqb_refl. destruct x as [|kx lx lamx fx]; [reflexivity|]. destruct kx; try discriminate. reflexivity.
Qed.

Lemma move_copy : forall k l lam f, In (pa, VRef k l lam f) H -> k = KM \/ k = KS ->
  (forall h, In h H' -> (In h H /\ fst h <> pb) \/ h = (pb, VRef k l lam f)) ->
  Good (tr ++ [ECopy a b]) /\ Rep (tr ++ [ECopy a b]) H'.
Proof.
  intros k l lam f I K S. assert (NK : k <> KR) by (destruct K; subst; discriminate).
  destruct (val_at _ _ _ _ _ _ (R _ I) NK) as (t & Lt & Tt & Bt & Dt).
  pose proof (runs_here _ _ _ A) as Ha. pose proof (runs_here _ _ _ B) as Hb. split.
  - apply good_snoc; [exact G| |].
    + destruct A as [da A'], B as [db B']. cbn. intros lc0 [<-|[<-|[]]]; [rewrite A'|rewrite B']; discriminate.
    + intros a0 b0 E y Ly. injection E as <- <-. rewrite Ha, Lt in Ly. injection Ly as <-. unfold tribe_ok in Bt.
      destruct (excl tr t) eqn:Xt; [|reflexivity].
      destruct K; subst k; rewrite andb_false_r in Bt; discriminate.
  - assert (M : forall q, look (mem_of (tr ++ [ECopy a b])) q = if pleqb pb q then Some t else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. cbn [exec1 sm]. rewrite look_put. fold (here tr a). fold (here tr b). rewrite Ha, Hb.
      unfold mem_of in Lt. rewrite Lt. reflexivity. }
    apply step_general with H; [exact R|]. intros [q x] J. destruct (S _ J) as [(J1&N)|E].
    + left. split; [exact J1|]. cbn [fst] in *. rewrite M, pleqb_neq by congruence. reflexivity.
    + right. injection E as -> ->. unfold val_ok. cbn [fst snd].
      change (sm (Trace.st (tr ++ [ECopy a b]) (length (tr ++ [ECopy a b])))) with (mem_of (tr ++ [ECopy a b])). rewrite M, pleqb_refl.
      pose proof (proj1 (mem_tok _ _ _ _ Lt)) as Ot. unfold tribe_ok in *.
      rewrite ?(tok_old tr _ t Ot), ?(excl_old tr _ t Ot), ?(stor_old tr _ t Ot), ?(des_old tr _ t Ot).
      rewrite Tt, Bt, Dt, (proj2 (pleqb_eq _ _) eq_refl). destruct K; subst k; reflexivity.
Qed.

Lemma move_decay : forall k k' l lam lam' f, In (pa, VRef k l lam f) H -> k <> KR -> k' <> KR ->
  (forall h, In h H' -> (In h H /\ fst h <> pb) \/ h = (pb, VRef k' l lam' f)) ->
  Good (tr ++ [EMake b (fst a, snd a ++ [Dr]) (tribe_of k')]) /\ Rep (tr ++ [EMake b (fst a, snd a ++ [Dr]) (tribe_of k')]) H'.
Proof.
  intros k k' l lam lam' f I NK NK' S. destruct (val_at _ _ _ _ _ _ (R _ I) NK) as (t & Lt & Tt & Bt & Dt).
  apply (make_rep tr b (fst a, snd a ++ [Dr]) pb (des tr t) k' l lam' f H H' G R B (runs_deref _ _ _ _ A Lt) NK' Dt S).
Qed.
End Move.

Lemma kind_to_cases : forall k tk, kind_to k tk = k \/ (kd_decays k (kind_to k tk) = true /\ kind_to k tk <> k).
Proof. intros k tk. unfold kind_to. destruct tk as [k'|]; [|auto]. destruct (kd_decays k k') eqn:E; [|auto].
  destruct k, k'; try discriminate E; try (left; reflexivity); right; split; (exact E || discriminate). Qed.

Lemma transfer_same : forall k tk, is_transfer k tk = true -> kind_to k tk = k.
Proof. intros k tk H. unfold is_transfer in H. destruct k; try discriminate; destruct (kind_to _ tk); try discriminate; reflexivity. Qed.
(** The lemma of movement.  [a] reaches a holding [x] at [pa], [b] reaches [pb]; after the events of the movement the destination holds what
    [conv] makes, the source is empty if it was a transfer, and every other holding is as before. *)
Theorem move_rep : forall tr a b pa pb k l lam f tk H H',
  Good tr -> Rep tr H -> runs_at tr a pa -> runs_at tr b pb -> In (pa, VRef k l lam f) H -> k <> KR ->
  (forall h, In h H' ->
      (In h H /\ fst h <> pb /\ (is_transfer k tk = true -> fst h <> pa))
      \/ h = (pb, conv tk (VRef k l lam f))
      \/ (is_transfer k tk = true /\ fst h = pa /\ pa <> pb /\ managed_val (snd h) = false)) ->
  Good (tr ++ move_ev a b k tk) /\ Rep (tr ++ move_ev a b k tk) H'.
Proof.
  intros tr a b pa pb k l lam f tk H H' G R A B I NK S.
  assert (Ev : move_ev a b k tk =
     match kind_to k tk with
     | KR => [ERead a; EWrite b]
     | to => if kd_eqb to k then (if kx k then [EMove a b] else [ECopy a b]) else [EMake b (fst a, snd a ++ [Dr]) (tribe_of to)]
     end).
  { unfold move_ev. fold (kind_to k tk). destruct (kind_to_cases k tk) as [E|[D N]].
    - rewrite E. destruct k; try congruence; reflexivity.
    - destruct k, (kind_to _ tk); try discriminate D; try congruence; reflexivity. }
  rewrite Ev. clear Ev. unfold is_transfer in S.
  assert (Keep : forall to, kind_to k tk = to -> to <> KR -> exists lam', conv tk (VRef k l lam f) = VRef to l lam' f).
  { intros to E N. rewrite <- E. apply conv_managed; [exact NK|congruence]. }
  destruct (kind_to_cases k tk) as [E|[D N]].
  - rewrite E in *. destruct k; try congruence; cbn [kd_eqb kx].
    + assert (C : conv tk (VRef KX l lam f) = VRef KX l lam f).
      { unfold conv, kind_to in *. destruct tk as [k'|]; [|reflexivity]. destruct (kd_decays KX k') eqn:Dk; [subst k'; discriminate|reflexivity]. }
      apply move_transfer with (pa:=pa) (pb:=pb) (H:=H) (k:=KX) (l:=l) (lam:=lam) (f:=f); auto.
      intros h J. destruct (S _ J) as [(J1&N1&N2)|[Q|(_&Q)]]; [left; split; [exact J1|split; [exact N1|apply N2; first [rewrite E; reflexivity | unfold kind_to in E; rewrite E; reflexivity | reflexivity]]]|right; left; rewrite <- C; exact Q|right; right; exact Q].
    + assert (C : conv tk (VRef KM l lam f) = VRef KM l lam f).
      { unfold conv, kind_to in *. destruct tk as [k'|]; [|reflexivity]. destruct (kd_decays KM k') eqn:Dk; [subst k'; discriminate|reflexivity]. }
      apply move_copy with (pa:=pa) (pb:=pb) (H:=H) (k:=KM) (l:=l) (lam:=lam) (f:=f); auto.
      intros h J. destruct (S _ J) as [(J1&N1&_)|[Q|(Q&_)]]; [left; auto|right; rewrite <- C; exact Q|discriminate].
    + assert (C : conv tk (VRef KS l lam f) = VRef KS l lam f).
      { unfold conv, kind_to in *. destruct tk as [k'|]; [|reflexivity]. destruct (kd_decays KS k') eqn:Dk; [subst k'; discriminate|reflexivity]. }
      apply move_copy with (pa:=pa) (pb:=pb) (H:=H) (k:=KS) (l:=l) (lam:=lam) (f:=f); auto.
      intros h J. destruct (S _ J) as [(J1&N1&_)|[Q|(Q&_)]]; [left; auto|right; rewrite <- C; exact Q|discriminate].
    + assert (C : conv tk (VRef KN l lam f) = VRef KN l lam f).
      { unfold conv, kind_to in *. destruct tk as [k'|]; [|reflexivity]. destruct (kd_decays KN k') eqn:Dk; [subst k'; discriminate|reflexivity]. }
      apply move_transfer with (pa:=pa) (pb:=pb) (H:=H) (k:=KN) (l:=l) (lam:=lam) (f:=f); auto.
      intros h J. destruct (S _ J) as [(J1&N1&N2)|[Q|(_&Q)]]; [left; split; [exact J1|split; [exact N1|apply N2; first [rewrite E; reflexivity | unfold kind_to in E; rewrite E; reflexivity | reflexivity]]]|right; left; rewrite <- C; exact Q|right; right; exact Q].
  - assert (NT : is_transfer k tk = true -> False) by (intro Z; apply N, transfer_same; exact Z). unfold is_transfer in NT.
    destruct (kind_to k tk) eqn:K'.
    4: { assert (Raw : managed_val (conv tk (VRef k l lam f)) = false) by (apply conv_raw; exact K').
         apply move_raw with (pa:=pa) (pb:=pb) (H:=H); auto. intros h J. destruct (S _ J) as [(J1&N1&_)|[->|(C&_)]];
           [left; auto|right; split; [reflexivity|exact Raw]|destruct (NT C)]. }
    all: cbv beta iota zeta; assert (Q : kd_eqb (kind_to k tk) k = false) by (rewrite K'; destruct k; try reflexivity; congruence); rewrite K' in Q; rewrite Q;
      match type of K' with _ = ?to => destruct (Keep to eq_refl ltac:(discriminate)) as [lam' C];
        apply move_decay with (pa:=pa) (pb:=pb) (H:=H) (k:=k) (l:=l) (lam:=lam) (lam':=lam') (f:=f); auto; [discriminate|];
        intros h J; destruct (S _ J) as [(J1&N1&_)|[->|(Z&_)]]; [left; auto|right; rewrite C; reflexivity|destruct (NT Z)] end.
Qed.

(* ====================== the converse, for the cells of objects: every filled one is a cell of the heap of [Sem] ====================== *)
(** every cell of every living object of the heap *)
Definition cplaces (sg:Sem.st) : list Trace.place := map fst (h_cells sg).
Lemma cp_objt : forall sg sg', objt sg' = objt sg -> cplaces sg' = cplaces sg.
Proof. intros sg sg' E. unfold cplaces, h_cells. rewrite E. reflexivity. Qed.
Definition FullC (tr:trace) (sg:Sem.st) : Prop := forall q v, Nat.even (fst q) = true -> look (mem_of tr) q = Some v -> In q (cplaces sg).
(** the events [l] fill no cell of an object and change none *)
Definition ekeep (tr l:trace) : Prop := forall q v, Nat.even (fst q) = true -> look (mem_of (tr ++ l)) q = Some v -> look (mem_of tr) q = Some v.
Lemma fc_keep : forall tr l sg sg', FullC tr sg -> ekeep tr l -> (forall q, In q (cplaces sg) -> In q (cplaces sg')) -> FullC (tr ++ l) sg'.
Proof. intros tr l sg sg' F K S q v E L. apply S, (F q v E), K; assumption. Qed.
Lemma fc_same : forall tr l sg sg', FullC tr sg -> ekeep tr l -> objt sg' = objt sg -> FullC (tr ++ l) sg'.
Proof. intros tr l sg sg' F K E. apply fc_keep with sg; auto. rewrite (cp_objt _ _ E). auto. Qed.
Lemma fc_heap : forall tr sg sg', FullC tr sg -> objt sg' = objt sg -> FullC tr sg'.
Proof. intros tr sg sg' F E q v Ev L. rewrite (cp_objt _ _ E). exact (F q v Ev L). Qed.
Lemma ek_nil : forall tr, ekeep tr [].
Proof. intros tr q v _. rewrite app_nil_r. auto. Qed.
Lemma ek_app : forall tr a b, ekeep tr a -> ekeep (tr ++ a) b -> ekeep tr (a ++ b).
Proof. intros tr a b A B q v E L. apply (A q v E), (B q v E). rewrite <- app_assoc. exact L. Qed.
Lemma ek_quiet : forall tr l, forallb quiet l = true -> ekeep tr l.
Proof. intros tr l Q q v _. unfold mem_of. rewrite (mem_quiet tr l Q). auto. Qed.
Lemma ek_write : forall tr d, ekeep tr [EWrite d].
Proof. intros tr d q v _ L. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_del in L. destruct (pleqb _ q); [discriminate L|exact L]. Qed.
Lemma ek_end : forall tr o, ekeep tr [EEnd o].
Proof. intros tr o q v _ L. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_wipe in L. destruct (isunder _ q); [discriminate L|exact L]. Qed.
(** an event that fills the cell [pd] of a variable *)
Lemma odd_ne : forall pd q, Nat.odd (fst pd) = true -> Nat.even (fst q) = true -> pleqb pd q = false.
Proof. intros pd q O E. apply pleqb_neq. intros ->. rewrite <- Nat.negb_even, E in O. discriminate O. Qed.
Lemma ek_make : forall tr d src b pd, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr [EMake d src b].
Proof. intros tr d src b pd R O q v E L. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_put in L. fold (here tr d) in L.
  rewrite (runs_here _ _ _ R), (odd_ne _ _ O E) in L. exact L. Qed.
Lemma ek_wild : forall tr d b p pd, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr [EWild d b p].
Proof. intros tr d b p pd R O q v E L. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_put in L. fold (here tr d) in L.
  rewrite (runs_here _ _ _ R), (odd_ne _ _ O E) in L. exact L. Qed.
Lemma ek_copy : forall tr a d pd, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr [ECopy a d].
Proof. intros tr a d pd R O q v E L. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_put in L. fold (here tr d) in L.
  rewrite (runs_here _ _ _ R), (odd_ne _ _ O E) in L. exact L. Qed.
Lemma ek_emove : forall tr a d pd, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr [EMove a d].
Proof. intros tr a d pd R O q v E L. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_put in L. fold (here tr d) in L.
  rewrite (runs_here _ _ _ R), (odd_ne _ _ O E), look_del in L. destruct (pleqb _ q); [discriminate L|exact L]. Qed.
Lemma ek_rw : forall tr a d, ekeep tr [ERead a; EWrite d].
Proof. intros tr a d. change [ERead a; EWrite d] with ([ERead a] ++ [EWrite d]). apply ek_app; [apply ek_quiet; reflexivity|apply ek_write]. Qed.
Lemma ek_move : forall tr a d pd k tk, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr (move_ev a d k tk).
Proof. intros tr a d pd k tk R O. unfold move_ev.
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
    first [ apply ek_rw | eapply ek_make; eassumption | eapply ek_copy; eassumption | eapply ek_emove; eassumption ]. Qed.
Lemma vplace_odd : forall c, Nat.odd (fst (vplace c)) = true.
Proof. intro c. unfold vplace, vobj. cbn [fst]. apply Nat.odd_spec. exists c. lia. Qed.
Lemma fc_adopt' : forall tr qc b p via_ sg, FullC tr sg -> Nat.odd (fst qc) = true \/ In qc (cplaces sg) -> FullC (tr ++ [EAdopt qc b p via_]) sg.
Proof. intros tr qc b p via_ sg F [O|I] q v E L; rewrite mem_snoc in L; cbn [exec1 sm] in L; rewrite look_put in L.
  - rewrite (odd_ne _ _ O E) in L. exact (F q v E L).
  - destruct (pleqb qc q) eqn:Q; [apply pleqb_eq in Q; subst q; exact I|]. exact (F q v E L). Qed.

(** the events [l] fill or change no cell but [pd] *)
Definition only (pd:Trace.place) (tr l:trace) : Prop := forall q v, q <> pd -> look (mem_of (tr ++ l)) q = Some v -> look (mem_of tr) q = Some v.
Lemma on_move : forall tr a d pd k tk, runs_at tr d pd -> only pd tr (move_ev a d k tk).
Proof.
  intros tr a d pd k tk R q v Ne L.
  assert (P : pleqb pd q = false) by (apply pleqb_neq; congruence).
  assert (Pu : forall m o, look (put m pd o) q = Some v -> look m q = Some v).
  { intros m [t|] M.
    - rewrite look_put, P in M. exact M.
    - cbn [put] in M. rewrite look_del, P in M. exact M. }
  assert (Pt : forall tr0, runs_at tr0 d pd -> forall e, (exists s b, e = EMake d s b) \/ e = ECopy a d \/ e = EMove a d \/ e = EWrite d ->
     look (mem_of (tr0 ++ [e])) q = Some v -> look (mem_of tr0) q = Some v).
  { intros tr0 R0 e K M. rewrite mem_snoc in M. destruct K as [(s0 & b & ->)|[->|[->| ->]]]; cbn [exec1 sm] in M; fold (here tr0 d) in M; rewrite (runs_here _ _ _ R0) in M.
    - exact (Pu _ _ M).
    - exact (Pu _ _ M).
    - apply Pu in M. rewrite look_del in M. match type of M with (if ?c then _ else _) = _ => destruct c end; [discriminate M|exact M].
    - rewrite look_del, P in M. exact M. }
  assert (Rw : look (mem_of (tr ++ [ERead a; EWrite d])) q = Some v -> look (mem_of tr) q = Some v).
  { intro M. change [ERead a; EWrite d] with ([ERead a] ++ [EWrite d]) in M. rewrite app_assoc in M.
    assert (R1 : runs_at (tr ++ [ERead a]) d pd) by (destruct R as [ds R]; exists ds; rewrite state_snoc; exact R).
    apply (Pt _ R1 (EWrite d) (or_intror (or_intror (or_intror eq_refl)))) in M.
    unfold mem_of in M |- *. rewrite (mem_quiet tr [ERead a] eq_refl) in M. exact M. }
  unfold move_ev in L.
  repeat match type of L with context [match ?x with _ => _ end] => destruct x end;
    first [ exact (Rw L)
          | refine (Pt tr R _ _ L); first [ left; do 2 eexists; reflexivity | right; left; reflexivity | right; right; left; reflexivity ] ]. Qed.
Lemma ek_ends : forall l tr, (forall e, In e l -> exists o, e = EEnd o) -> ekeep tr l.
Proof. induction l as [|x l IH]; intros tr H; [apply ek_nil|]. change (x :: l) with ([x] ++ l). apply ek_app.
  - destruct (H x (or_introl eq_refl)) as (o & ->). apply ek_end.
  - apply IH. intros e I. apply H. right. exact I. Qed.
(* ====================== the holdings of a frame ====================== *)
(** a frame's variables are the holdings [h_frame e vm]; everything else that is held (cells, result slots, hidden bindings, suspended frames) is
    the rest [O], at places that are no variable of this frame *)
Definition vc_ (vm:list (nat*nat)) (v:nat) : nat := match alook vm v with Some c => c | None => 0 end.
Definition vp (vm:list (nat*nat)) (v:nat) : Trace.place := vplace (vc_ vm v).
(** the frame is separate: its bound variables (and those of [vs]) have objects of their own, and nothing of the rest lies there *)
Definition separate (e:env) (vm:list (nat*nat)) (vs:list nat) (O:list holding) : Prop :=
  NoDup (map fst (ev e))
  /\ (forall u v, In u (vs ++ map fst (ev e)) -> In v (vs ++ map fst (ev e)) -> vp vm u = vp vm v -> u = v)
  /\ (forall h v, In h O -> In v (vs ++ map fst (ev e)) -> fst h <> vp vm v).
Definition H_of (e:env) (vm:list (nat*nat)) (O:list holding) : list holding := h_frame e vm ++ O.

Lemma in_frame : forall e vm h, In h (h_frame e vm) <-> exists v x, In (v,x) (ev e) /\ h = (vp vm v, x).
Proof. intros. unfold h_frame. rewrite in_map_iff. split.
  - intros [[v x] [<- I]]. exists v, x. auto.
  - intros (v&x&I&->). exists (v,x). auto. Qed.
Lemma alook_some_in : forall {A} (l:list (nat*A)) k x, alook l k = Some x -> In (k,x) l.
Proof. induction l as [|[a y] r IH]; intros k x H; cbn in H; [discriminate|]. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. injection H as ->. subst. left. reflexivity.
  - right. apply IH. exact H. Qed.
Lemma in_aset : forall {A} (l:list (nat*A)) k x k' y, NoDup (map fst l) -> In (k',y) (aset l k x) -> (k' = k /\ y = x) \/ (k' <> k /\ In (k',y) l).
Proof. induction l as [|[a z] r IH]; intros k x k' y N I; cbn in I.
  - destruct I as [I|[]]. injection I as <- <-. auto.
  - cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb a k) eqn:E.
    + apply Nat.eqb_eq in E. subst a. destruct I as [I|I]; [injection I as <- <-; auto|].
      right. split; [|right; exact I]. intros ->. apply Na. apply in_map_iff. exists (k,y). auto.
    + apply Nat.eqb_neq in E. destruct I as [I|I]; [injection I as <- <-; right; split; [exact E|left; reflexivity]|].
      destruct (IH _ _ _ _ Nr I) as [?|[? ?]]; [auto|right; split; auto; right; exact H0]. Qed.
(** the holdings after a variable is set *)
Lemma in_set : forall e vm vs O v y h, separate e vm vs O -> In v vs -> In h (H_of (env_set e v y) vm O) ->
  h = (vp vm v, y) \/ (In h (H_of e vm O) /\ fst h <> vp vm v).
Proof. intros e vm vs O v y h (N&Inj&Dis) Iv I. unfold H_of in *. apply in_app_or in I. destruct I as [I|I].
  - apply in_frame in I. destruct I as (u&x&J&->). cbn [env_set ev] in J. destruct (in_aset _ _ _ _ _ N J) as [[-> ->]|[Ne K]]; [left; reflexivity|].
    right. split; [apply in_or_app; left; apply in_frame; eauto|]. cbn [fst]. intros E. apply Ne. apply Inj; [| |exact E].
    + apply in_or_app. right. apply in_map_iff. exists (u,x). auto.
    + apply in_or_app. left. exact Iv.
  - right. split; [apply in_or_app; right; exact I|]. apply Dis; [exact I|]. apply in_or_app. left. exact Iv. Qed.
Lemma held_var : forall e vm O v x, alook (ev e) v = Some x -> In (vp vm v, x) (H_of e vm O).
Proof. intros. apply in_or_app. left. apply in_frame. exists v, x. split; [apply alook_some_in; exact H|reflexivity]. Qed.

(* ---------- SCopy: copy, transfer, decay, unmanaged ---------- *)
Lemma rdt_spec : forall e w tk sg xe sg', rdt e w tk sg = (Some xe, sg') ->
  exists x, alook (ev e) w = Some x /\ x <> VDead /\ fst xe = conv tk x
    /\ snd xe = (if xfer tk x then env_set e w VDead else e).
Proof. intros e w tk sg xe sg' H. unfold rdt in H. destruct (alook (ev e) w) as [[|k l lam f]|] eqn:E; try (unfold mabort in H; discriminate).
  exists (VRef k l lam f). split; [reflexivity|]. split; [discriminate|]. unfold mbind, tick, add_use, mmod, mret in H. cbn in H.
  injection H as <- _. split; [reflexivity|]. reflexivity. Qed.
Lemma define_spec : forall e v x sg e' sg', define e v x sg = (Some e', sg') -> e' = env_set e v (conv (vtk e v) x) /\ sg' = sg.
Proof. intros e v x sg e' sg' H. unfold define in H. destruct (in_force e v); [|unfold mabort in H; discriminate]. unfold mret in H. injection H as <- <-. auto. Qed.
Lemma conv_conv : forall tk x, conv tk (conv tk x) = conv tk x.
Proof. intros [k'|] [|k l lam f]; try reflexivity. cbn [conv]. destruct (kd_decays k k') eqn:D; [|cbn [conv]; rewrite D; reflexivity].
  cbn [conv]. destruct k'; destruct k; try discriminate D; reflexivity. Qed.
Lemma isX_conv : forall k l lam f tk, xfer tk (VRef k l lam f) = is_transfer k tk.
Proof. intros k l lam f [k'|]; unfold is_transfer, kind_to, conv; [|destruct k; reflexivity].
  destruct (kd_decays k k') eqn:D; destruct k, k'; try discriminate D; reflexivity. Qed.

(* ---------- reading or writing a place named directly ---------- *)
Lemma run_name : forall tr o p, runs_at tr (oobj o, fields p) (oobj o, p).
Proof. intros. exists []. unfold evl, fields. cbn [fst snd]. rewrite eval_F. reflexivity. Qed.

End WithTable.

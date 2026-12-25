(** PlaceLemma.v -- the place lemma: the way [TraceSem.tres] records denotes the place that [Sem.res_old] finds, and the loads vouched for on the way
    keep [Rep]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceProof TraceSem SimInv CoreInv.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- the books follow the events ---------- *)
Definition books (g:ghost) (tr:trace) : Prop :=
  rev (evs g) = tr /\ tst (bks g) = Trace.st tr (length tr) /\ tn (bks g) = length tr.
Lemma book_step : forall b e tr, tst b = Trace.st tr (length tr) -> tn b = length tr ->
  tst (book b e) = Trace.st (tr ++ [e]) (length (tr ++ [e])) /\ tn (book b e) = length (tr ++ [e]).
Proof. intros b e tr S N. rewrite state_snoc, snoc_len. unfold book. destruct e; cbn [tst tn]; rewrite S, N; auto. Qed.
Lemma books_fold : forall l b tr, tst b = Trace.st tr (length tr) -> tn b = length tr ->
  tst (fold_left book l b) = Trace.st (tr ++ l) (length (tr ++ l)) /\ tn (fold_left book l b) = length (tr ++ l).
Proof. induction l as [|e l IH]; intros b tr S N; [rewrite app_nil_r; auto|]. cbn [fold_left].
  destruct (book_step b e tr S N) as [S1 N1]. destruct (IH _ _ S1 N1) as [S2 N2]. rewrite <- app_assoc in S2, N2. auto. Qed.
Lemma books_emit : forall g l tr, books g tr -> books (emit g l) (tr ++ l).
Proof. intros g l tr (E & S & N). split; [|apply books_fold; assumption].
  cbn [emit evs]. rewrite rev_app_distr, rev_involutive, E. reflexivity. Qed.
(** what a ghost keeps besides its events *)
Definition same_frame (g g':ghost) : Prop :=
  vm g' = vm g /\ vstack g' = vstack g /\ rslot g' = rslot g /\ nv g <= nv g'.
Lemma same_refl : forall g, same_frame g g. Proof. intros. repeat split; auto. Qed.
Lemma same_trans : forall a b c, same_frame a b -> same_frame b c -> same_frame a c.
Proof. intros a b c (A1&A2&A3&A4) (B1&B2&B3&B4). repeat split; try congruence. lia. Qed.
Lemma books_adopt : forall g q x p o tr, books g tr -> books (adopt g q x p o) (tr ++ [EAdopt q x p o]) /\ same_frame g (adopt g q x p o).
Proof. intros g q x p o tr B. destruct (books_emit g [EAdopt q x p o] tr B) as (E&S&N). split.
  - unfold books, adopt. cbn [evs bks tst tn]. auto.
  - repeat split; cbn; auto. Qed.

(* ---------- no holding lies at an object of a binding that is still to come ---------- *)
Definition unused (g:ghost) (H:list holding) : Prop := forall h c, In h H -> nv g <= c -> fst (fst h) <> vobj c.
Lemma unused_mono : forall g g' H, same_frame g g' -> unused g H -> unused g' H.
Proof. intros g g' H (_&_&_&L) U h c I C. apply U; [exact I|lia]. Qed.
Lemma unused_at : forall g H h c, unused g H -> In h H -> nv g <= c -> fst h <> vplace c.
Proof. intros g H h c U I L E. apply (U h c I L). rewrite E. reflexivity. Qed.
Lemma var_not_cell : forall c l, vplace c <> eloc l.
Proof. intros c [o p] E. unfold vplace, eloc, vobj, oobj in E. cbn in E. injection E as E _. lia. Qed.

Lemma drl_names : forall s l, names (snd l) = true -> drl s l = [].
Proof. intros s [o sp]. unfold drl. cbn [fst snd]. generalize (o, @nil nat) as p. induction sp as [|x sp IH]; intros p N; [reflexivity|].
  destruct x; [apply IH; exact N|discriminate N]. Qed.
(* ---------- the same reference made anew in its cell ---------- *)
Lemma tok_tribe : forall tr t, tok tr t = true ->
  exists b, (forall g:ghost, rev (evs g) = tr -> match nth_error (rev (evs g)) t with Some (EMake _ _ x) | Some (EWild _ x _) | Some (EAdopt _ x _ _) | Some (EPut _ x _) => x | _ => TS end = b)
    /\ excl tr t = tx b /\ stor tr t = tm b.
Proof. intros tr t H. unfold tok in H. unfold excl, stor. destruct (nth_error tr t) as [[]|] eqn:E; try discriminate;
    (eexists; split; [intros g ->; rewrite E; reflexivity|split; reflexivity]). Qed.
Lemma tribe_is_of : forall tr k t b, tribe_ok tr k t = true -> excl tr t = tx b -> stor tr t = tm b -> b = tribe_of k /\ k <> KR.
Proof. intros tr k t b O X S. unfold tribe_ok in O. rewrite X, S in O. destruct k, b; try discriminate; split; try reflexivity; discriminate. Qed.

(** the event [e] makes in the cell [q] a new reference of the tribe [b] on [p] *)
Definition remake (e:event) (q:Trace.place) (b:tribe) (p:Trace.place) : Prop := e = EPut q b p \/ exists v, e = EAdopt q b p v.
Lemma retoken : forall tr q y e H, Good tr -> Rep tr H -> look (mem_of tr) q = Some y -> tok tr y = true ->
  forall b, excl tr y = tx b -> stor tr y = tm b -> remake e q b (des tr y) -> Good (tr ++ [e]) /\ Rep (tr ++ [e]) H.
Proof.
  intros tr q y e H G R L T b X S He.
  assert (Ex : exec1 (length tr) e (Trace.st tr (length tr)) = mkS (put (mem_of tr) q (Some (length tr))) (upd (dsm (Trace.st tr (length tr))) (length tr) (des tr y)))
    by (destruct He as [->|[v ->]]; reflexivity).
  split.
  - apply good_snoc; [exact G| |destruct He as [->|[v ->]]; discriminate]. destruct He as [->|[v ->]]; intros lc0 [].
  - assert (M : forall q', look (mem_of (tr ++ [e])) q' = if pleqb q q' then Some (length tr) else look (mem_of tr) q').
    { intros q'. rewrite mem_snoc, Ex. cbn [sm]. apply look_put. }
    apply step_general with H; [exact R|]. intros [q' x] I. destruct (pleqb q q') eqn:E.
    + right. apply pleqb_eq in E. subst q'. pose proof (R _ I) as V. unfold val_ok, tribe_ok in V |- *. cbn [fst snd] in V |- *.
      change (sm (Trace.st (tr ++ [e]) (length (tr ++ [e])))) with (mem_of (tr ++ [e])).
      change (sm (Trace.st tr (length tr))) with (mem_of tr) in V. rewrite M, pleqb_refl. rewrite L in V.
      assert (T' : tok (tr ++ [e]) (length tr) = true) by (unfold tok; rewrite nth_new; destruct He as [->|[v ->]]; reflexivity).
      assert (X' : excl (tr ++ [e]) (length tr) = tx b) by (unfold excl; rewrite nth_new; destruct He as [->|[v ->]]; reflexivity).
      assert (S' : stor (tr ++ [e]) (length tr) = tm b) by (unfold stor; rewrite nth_new; destruct He as [->|[v ->]]; reflexivity).
      assert (D' : des (tr ++ [e]) (length tr) = des tr y) by (rewrite des_new, Ex; cbn [dsm]; unfold upd; rewrite Nat.eqb_refl; reflexivity).
      rewrite T', X', S', D', <- X, <- S. rewrite T in V. destruct x as [|k l lam f]; [discriminate V|]. destruct k; try exact V; discriminate V.
    + left. split; [exact I|]. cbn [fst]. rewrite M, E. reflexivity.
Qed.

(** the way is read, and a `$` cell gets a new reference *)
Lemma cut_rep : forall tr lc0 q y b ds H, Good tr -> Rep tr H -> evl (Trace.st tr (length tr)) lc0 = Some (q,ds) -> look (mem_of tr) q = Some y ->
  tok tr y = true -> excl tr y = tx b -> stor tr y = tm b -> Good (tr ++ cut_evs lc0 q b (des tr y)) /\ Rep (tr ++ cut_evs lc0 q b (des tr y)) H.
Proof.
  intros tr lc0 q y b ds H G R Rq Ly Ty Xb Sb. destruct (read_step tr lc0 q H G R (ex_intro _ ds Rq)) as [Gr Rr].
  unfold cut_evs. destruct (tx b) eqn:Tb; [|split; assumption].
  change [ERead lc0; EAdopt q b (des tr y) lc0] with ([ERead lc0] ++ [EAdopt q b (des tr y) lc0]). rewrite app_assoc.
  assert (Lt : y < length tr) by exact (proj1 (mem_tok _ _ _ _ Ly)).
  assert (Dy' : des (tr ++ [ERead lc0]) y = des tr y) by (unfold des; rewrite st_app by lia; reflexivity).
  apply (retoken (tr ++ [ERead lc0]) q y _ H Gr Rr) with (b := b).
  - rewrite mem_snoc. exact Ly.
  - unfold tok. rewrite nth_old by exact Lt. exact Ty.
  - rewrite excl_old by exact Lt. congruence.
  - rewrite stor_old by exact Lt. exact Sb.
  - right. exists lc0. rewrite Dy'. reflexivity.
Qed.
(** making a token anew where it lies does not change where a locus leads *)
Lemma runs_retoken : forall tr q y b via_ lc0 p, look (mem_of tr) q = Some y -> runs_at tr lc0 p -> runs_at (tr ++ [EAdopt q b (des tr y) via_]) lc0 p.
Proof.
  intros tr q y b via_ lc0 p L [ds E]. set (e := EAdopt q b (des tr y) via_). unfold runs_at, evl in *. rewrite state_snoc. subst e. cbn [exec1].
  set (s0_ := Trace.st tr (length tr)) in *.
  assert (Y : dsm s0_ y = des tr y) by (apply dsm_des; exact (proj1 (mem_tok _ _ _ _ L))).
  set (s1 := mkS (put (sm s0_) q (Some (length tr))) (upd (dsm s0_) (length tr) (des tr y))).
  assert (G : forall sp pl d d' r ds0, eval s0_ sp pl d = Some (r, ds0) -> exists ds1, eval s1 sp pl d' = Some (r, ds1)).
  { induction sp as [|x sp IH]; intros pl d d' r ds0 H; cbn [eval] in *.
    - injection H as -> _. eauto.
    - destruct x; [eapply IH; eauto|]. destruct (look (sm s0_) pl) as [t|] eqn:Lt; [|discriminate]. unfold s1. cbn [sm dsm].
      rewrite look_put. destruct (pleqb q pl) eqn:Q.
      + apply pleqb_eq in Q. subst pl. unfold mem_of in L. fold s0_ in L. rewrite L in Lt. injection Lt as <-.
        replace (upd (dsm s0_) (length tr) (des tr y) (length tr)) with (des tr y) by (unfold upd; rewrite Nat.eqb_refl; reflexivity).
        rewrite Y in H. change (exists ds1, eval s1 sp (des tr y) (length tr :: d') = Some (r, ds1)). eapply IH. exact H.
      + rewrite Lt. replace (upd (dsm s0_) (length tr) (des tr y) t) with (dsm s0_ t); [eapply IH; eauto|].
        unfold upd. rewrite (proj2 (Nat.eqb_neq _ _)); [reflexivity|]. pose proof (proj1 (mem_tok _ _ _ _ Lt)). lia. }
  eapply G. exact E.
Qed.

Lemma peq_eq : forall p q, peq p q = true <-> p = q.
Proof. induction p as [|a p IH]; destruct q; cbn; try (split; congruence). rewrite andb_true_iff, Nat.eqb_eq, IH. split; [intros [-> ->]; reflexivity|intros H; injection H; auto]. Qed.
Lemma plook_in : forall {A} (l:list (fpath*A)) k x, plook l k = Some x -> In (k,x) l.
Proof. induction l as [|[a y] r IH]; intros k x H; cbn in H; [discriminate|]. destruct (peq a k) eqn:E.
  - apply peq_eq in E. injection H as ->. subst. left. reflexivity.
  - right. apply IH. exact H. Qed.
Lemma in_cells : forall sg h, In h (h_cells sg) <-> exists o ob k x, In (o,ob) (objt sg) /\ alive ob = true /\ In (k,x) (cells ob) /\ h = ((oobj o, k), x).
Proof. intros. unfold h_cells. rewrite in_flat_map. split.
  - intros [[o ob] [I J]]. cbn [fst snd] in J. destruct (alive ob) eqn:A; [|contradiction]. apply in_map_iff in J. destruct J as [[k x] [<- J]].
    exists o, ob, k, x. auto.
  - intros (o&ob&k&x&I&A&J&->). exists (o,ob). split; [exact I|]. cbn [fst snd]. rewrite A. apply in_map_iff. exists (k,x). auto. Qed.
Lemma held_cells : forall sg l x, cellv sg l = Some x -> In (eloc l, x) (h_cells sg).
Proof. intros sg l x H. unfold cellv in H. destruct (alook (objt sg) (fst l)) as [ob|] eqn:E; [|discriminate]. destruct (alive ob) eqn:A; [|discriminate].
  apply in_cells. exists (fst l), ob, (snd l), x. split; [apply alook_some_in; exact E|]. split; [exact A|]. split; [apply plook_in; exact H|reflexivity]. Qed.
Lemma cell_place : forall sg l x, cellv sg l = Some x -> In (eloc l) (cplaces sg).
Proof. intros sg l x H. exact (in_map fst _ _ (held_cells _ _ _ H)). Qed.
(* ---------- one load ---------- *)
Theorem tload_ok : forall g lc0 g2 lc2 tr H q k l lam f,
  tload g lc0 = (g2, lc2) -> books g tr -> Good tr -> Rep tr H -> unused g H ->
  runs_at tr lc0 q -> In (q, VRef k l lam f) H -> k <> KR ->
  exists tr' pa, books g2 (tr ++ tr') /\ same_frame g g2 /\ Good (tr ++ tr') /\ Rep (tr ++ tr') ((pa, VRef k l lam f) :: H)
    /\ runs_at (tr ++ tr') lc2 pa /\ (pa = q \/ exists c, pa = own_p c /\ nv g <= c /\ c < nv g2) /\ (kx k = true -> names (snd lc0) = true -> pa = q)
    /\ (forall sg0, Nat.odd (fst q) = true \/ In q (cplaces sg0) -> FullC tr sg0 -> FullC (tr ++ tr') sg0).
Proof.
  intros g lc0 g2 lc2 tr H q k l lam f T B G R U Rq I NK. unfold tload in T. destruct B as (Ev & St & Tn).
  destruct Rq as [ds Rq]. rewrite St, Rq in T.
  destruct (val_at _ _ _ _ _ _ (R _ I) NK) as (y & Ly & Ty & Oy & Dy). unfold mem_of in Ly. rewrite Ly in T.
  assert (B : books g tr) by (repeat split; assumption).
  assert (Same : (g, lc0) = (g2, lc2) ->
    exists tr' pa, books g2 (tr ++ tr') /\ same_frame g g2 /\ Good (tr ++ tr') /\ Rep (tr ++ tr') ((pa, VRef k l lam f) :: H)
      /\ runs_at (tr ++ tr') lc2 pa /\ (pa = q \/ exists c, pa = own_p c /\ nv g <= c /\ c < nv g2) /\ (kx k = true -> names (snd lc0) = true -> pa = q)
      /\ (forall sg0, Nat.odd (fst q) = true \/ In q (cplaces sg0) -> FullC tr sg0 -> FullC (tr ++ tr') sg0)).
  { intros E. injection E as <- <-. exists [], q. rewrite app_nil_r. split; [exact B|]. split; [apply same_refl|]. split; [exact G|].
    split; [intros h [<-|J]; [apply R; exact I|apply R; exact J]|]. split; [exists ds; exact Rq|]. split; [left; reflexivity|]. split; [reflexivity|]. intros sg0 _ F0. exact F0. }
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc0) | None => false end); [apply Same; exact T|].
  destruct (tok_tribe _ _ Ty) as (b & Bt & Xb & Sb). rewrite (Bt g Ev) in T.
  destruct (tribe_is_of _ _ _ _ Oy Xb Sb) as [Bk _].
  assert (P : dsm (Trace.st tr (length tr)) y = des tr y) by (apply dsm_des; exact (proj1 (mem_tok _ _ _ _ Ly))).
  rewrite P in T. destruct (tx b && negb (existsb (pleqb q) (drl (Trace.st tr (length tr)) lc0))) eqn:TX_.
  - (* a `$`: made anew in its cell *)
    apply andb_prop in TX_ as [TX_ _].
    injection T as <- <-.
    destruct (books_adopt g q b (des tr y) lc0 tr B) as [B1 S1].
    destruct (retoken tr q y (EAdopt q b (des tr y) lc0) H G R Ly Ty b Xb Sb (or_intror (ex_intro _ lc0 eq_refl))) as [G1 R1].
    exists [EAdopt q b (des tr y) lc0], q. split; [exact B1|]. split; [exact S1|]. split; [exact G1|].
    split.
    { intros h [<-|J]; [|apply R1; exact J]. assert (In (q, VRef k l lam f) H) by exact I. apply R1. exact I. }
    split; [|split; [left; reflexivity|split; [reflexivity|intros sg0 Hq F0; apply fc_adopt'; assumption]]].
    apply runs_retoken; [exact Ly|exists ds; exact Rq].
  - (* a copy: made anew in an object of its own *)
    destruct (gfresh g) as [c g1] eqn:F. unfold gfresh in F. injection F as <- <-.
    set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) in *.
    injection T as <- <-.
    assert (Sf1 : same_frame g g1) by (repeat split; cbn; auto).
    assert (B1 : books g1 tr) by (repeat split; assumption).
    assert (Dk : des tr y = eloc l) by exact Dy.
    set (cut := cut_evs lc0 q b (des tr y)) in *.
    pose proof (books_emit g1 cut tr B1) as B2.
    pose proof (cut_rep tr lc0 q y b ds H G R Rq Ly Ty Xb Sb) as GR2. fold cut in GR2.
    destruct GR2 as [G2 R2].
    assert (Fc2 : forall sg0, Nat.odd (fst q) = true \/ In q (cplaces sg0) -> FullC tr sg0 -> FullC (tr ++ cut) sg0).
    { intros sg0 Hq F0. assert (F1 : FullC (tr ++ [ERead lc0]) sg0) by (apply fc_same with sg0; [exact F0|apply ek_quiet; reflexivity|reflexivity]).
      unfold cut, cut_evs. destruct (tx b); [|exact F1].
      change [ERead lc0; EAdopt q b (des tr y) lc0] with ([ERead lc0] ++ [EAdopt q b (des tr y) lc0]). rewrite app_assoc.
      apply fc_adopt'; assumption. }
    assert (Sf2 : same_frame g1 (emit g1 cut)) by (repeat split; cbn; auto).
    set (vb := if tx b then own_l (nv g) else lc0) in *.
    destruct (books_adopt (emit g1 cut) (own_p (nv g)) b (des tr y) vb _ B2) as [B3 S3].
    assert (Ne : forall h, In h H -> fst h <> own_p (nv g)) by (intros h J E; apply (U h (nv g) J (le_n _)); rewrite E; reflexivity).
    destruct (adopt_rep (tr ++ cut) (own_p (nv g)) vb k l lam f H ((own_p (nv g), VRef k l lam f) :: H) G2 R2 NK) as [G3 R3].
    { intros h [<-|J]; [right; reflexivity|left; split; [exact J|apply Ne; exact J]]. }
    rewrite <- Bk, <- Dk in G3, R3.
    exists (cut ++ [EAdopt (own_p (nv g)) b (des tr y) vb]), (own_p (nv g)). rewrite app_assoc.
    split; [exact B3|]. split; [exact (same_trans _ _ _ Sf1 (same_trans _ _ _ Sf2 S3))|]. split; [exact G3|]. split; [exact R3|].
    split; [exists []; reflexivity|]. split.
    { right. exists (nv g). split; [reflexivity|]. split; [lia|]. destruct S3 as (_&_&_&L). unfold g1 in L |- *. cbn in L |- *. lia. }
    split.
    { (* a way without references passes no cell *)
      intros Kx Nm. rewrite Bk in TX_. rewrite (drl_names _ _ Nm) in TX_. destruct k; try discriminate Kx; discriminate TX_. }
    intros sg0 Hq F0. apply fc_adopt'; [exact (Fc2 sg0 Hq F0)|left; cbn [own_p fst]; exact (vplace_odd (nv g))].
Qed.

(* ---------- resolving a place changes no object, lease or write ---------- *)
Definition same_mem (s s':Sem.st) : Prop :=
  objt s' = objt s /\ leases s' = leases s /\ Sem.writes s' = Sem.writes s /\ litid s' = litid s /\ gid s' = gid s /\ nid s' = nid s /\ nl s' = nl s /\ otys s' = otys s.
Lemma sm_refl : forall s, same_mem s s. Proof. intros. repeat split. Qed.
Lemma sm_trans : forall a b c, same_mem a b -> same_mem b c -> same_mem a c.
Proof. intros a b c (A1&A2&A3&A4&A5&A6&A7&A8) (B1&B2&B3&B4&B5&B6&B7&B8). repeat split; congruence. Qed.
Lemma thru_spec : forall q p s r s', thru q p s = (Some r, s') ->
  exists k oid p0 lam f, q = VRef k (oid,p0) lam f /\ k <> KR /\ fst (fst r) = (oid, p0 ++ p) /\ s' = s.
Proof. intros q p s r s' H. unfold thru in H. destruct q as [|k [oid p0] lam f]; [unfold mabort in H; discriminate|].
  destruct k; try (unfold mabort in H; discriminate);
    (unfold mbind, getobj in H; destruct (alook (objt s) oid) as [ob|]; [|discriminate]; destruct (alive ob); [|unfold deadderef in H; discriminate];
     unfold mret in H; injection H as <- <-; eexists _, oid, p0, lam, f; repeat split; discriminate). Qed.
Lemma rd_spec : forall e v s x e' s', rd e v false s = (Some (x,e'), s') -> alook (ev e) v = Some x /\ x <> VDead /\ same_mem s s'.
Proof. intros e v s x e' s' H. unfold rd in H. destruct (alook (ev e) v) as [[|k l lam f]|] eqn:E; try (unfold mabort in H; discriminate).
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- _ <-. split; [reflexivity|]. split; [discriminate|]. repeat split. Qed.
Lemma res_old_mem : forall e pl s r s', res_old e pl s = (Some r, s') -> same_mem s s'.
Proof. intros e pl. induction pl as [o p|v p|c IH p]; intros s r s' H; cbn [res_old] in H.
  - destruct (in_force e o); [destruct (alook (eo e) o); [unfold mret in H|unfold mabort in H; discriminate]; injection H as _ <-; apply sm_refl|].
    destruct (isstatn o); [|unfold mabort in H; discriminate]. unfold mbind, mget in H. destruct (Nat.ltb (stid o) (litid s)); [|unfold mabort in H; discriminate].
    unfold mret in H. injection H as _ <-. apply sm_refl.
  - unfold mbind in H. destruct (rd e v false s) as [[[x e']|] s1] eqn:E; [|discriminate]. destruct (rd_spec _ _ _ _ _ _ E) as (_&_&M).
    destruct (thru_spec _ _ _ _ _ H) as (?&?&?&?&?&_&_&_&->). exact M.
  - unfold mbind in H. destruct (res_old e c s) as [[le|] s1] eqn:E; [|discriminate]. pose proof (IH _ _ _ E) as M.
    unfold getobj in H. destruct (alook (objt s1) (fst (fst (fst le)))) as [ob|]; [|discriminate]. destruct (alive ob); cbn [negb] in H; [|unfold deadderef in H; discriminate].
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|k l lam f]|]; try (unfold mabort in H; discriminate).
    unfold mbind, tick, add_use, mmod, mret in H. cbv beta iota in H.
    match type of H with context [thru ?q p ?st_] => destruct (thru q p st_) as [[r0|] s2] eqn:T; [|discriminate]; destruct (thru_spec _ _ _ _ _ T) as (?&?&?&?&?&_&_&_&->) end.
    injection H as _ <-. eapply sm_trans; [exact M|]. repeat split.
Qed.

(* ---------- the object that a place resolves to is alive ---------- *)
Definition aliveat (sg:Sem.st) (o:nat) : Prop := forall ob, alook (objt sg) o = Some ob -> alive ob = true.
(** the objects of names in scope and the immortal ones are alive *)
Definition lives (e:env) (sg:Sem.st) : Prop :=
  (forall v o, alook (eo e) v = Some o -> aliveat sg o) /\ (forall o, o < litid sg -> aliveat sg o) /\ aliveat sg (gid sg).
Lemma thru_alive : forall q p s r s', thru q p s = (Some r, s') -> aliveat s (fst (fst (fst r))).
Proof. intros q p s r s' H. unfold thru in H. destruct q as [|k [oid p0] lam f]; [unfold mabort in H; discriminate|].
  destruct k; try (unfold mabort in H; discriminate);
    (unfold mbind, getobj in H; destruct (alook (objt s) oid) as [ob|] eqn:E; [|discriminate]; destruct (alive ob) eqn:A; [|unfold deadderef in H; discriminate];
     unfold mret in H; injection H as <- _; cbn [fst]; intros ob' E'; congruence). Qed.
Lemma res_old_alive : forall e pl s r s', res_old e pl s = (Some r, s') -> lives e s -> aliveat s (fst (fst (fst r))).
Proof. intros e pl s r s' H (L1 & L2 & _). destruct pl as [o p|v p|c p]; cbn [res_old] in H.
  - destruct (in_force e o).
    + destruct (alook (eo e) o) as [i|] eqn:E; [|unfold mabort in H; discriminate]. unfold mret in H. injection H as <- _. cbn [fst]. exact (L1 _ _ E).
    + destruct (isstatn o); [|unfold mabort in H; discriminate]. unfold mbind, mget in H. destruct (Nat.ltb (stid o) (litid s)) eqn:Lt; [|unfold mabort in H; discriminate].
      unfold mret in H. injection H as <- _. cbn [fst]. apply L2. apply Nat.ltb_lt. exact Lt.
  - unfold mbind in H. destruct (rd e v false s) as [[[x e']|] s1] eqn:E; [|discriminate]. destruct (rd_spec _ _ _ _ _ _ E) as (_&_&(Mo&_)).
    intros ob A. apply (thru_alive _ _ _ _ _ H). rewrite Mo. exact A.
  - unfold mbind in H. destruct (res_old e c s) as [[le|] s1] eqn:E; [|discriminate]. pose proof (res_old_mem _ _ _ _ _ E) as (Mo&_).
    unfold getobj in H. destruct (alook (objt s1) (fst (fst (fst le)))) as [ob0|]; [|discriminate]. destruct (alive ob0); cbn [negb] in H; [|unfold deadderef in H; discriminate].
    destruct (plook (cells ob0) (snd (fst (fst le)))) as [[|k l lam f]|]; try (unfold mabort in H; discriminate).
    unfold mbind, tick, add_use, mmod, mret in H. cbv beta iota in H.
    match type of H with context [thru ?q p ?st_] => destruct (thru q p st_) as [[r0|] s2] eqn:T; [|discriminate] end.
    injection H as <- _. intros ob A. apply (thru_alive _ _ _ _ _ T). cbn [objt]. rewrite Mo. exact A. Qed.

(* ---------- going on through the reference that a holding shows ---------- *)
Lemma runs_through : forall tr a pa k l lam f p, runs_at tr a pa -> val_ok tr (pa, VRef k l lam f) = true -> k <> KR ->
  runs_at tr (fst a, snd a ++ Dr :: fields p) (papp (eloc l) p).
Proof. intros tr a pa k l lam f p [ds E] V N. destruct (val_at _ _ _ _ _ _ V N) as (t&Lt&_&_&Dt).
  unfold runs_at, evl in *. cbn [fst snd]. rewrite eval_app, E. cbn [eval]. unfold mem_of in Lt. rewrite Lt.
  rewrite dsm_des by exact (proj1 (mem_tok _ _ _ _ Lt)). rewrite Dt. unfold fields. rewrite eval_F. eauto. Qed.

(* ---------- the place lemma ---------- *)
Definition vars_held (e:env) (g:ghost) (H:list holding) : Prop :=
  forall v x, alook (ev e) v = Some x -> x <> VDead -> In (vp (vm g) v, x) H.
Definition cells_held (sg:Sem.st) (H:list holding) : Prop := forall l x, cellv sg l = Some x -> In (eloc l, x) H.
Theorem place_ok : forall e pl g sg r s1 tr H,
  res_old e pl sg = (Some r, s1) -> books g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H ->
  exists g' lc0 orig tr', tres e g pl sg = (g', lc0, Some (fst (fst r), orig), sg) /\ books g' (tr ++ tr') /\ same_frame g g'
    /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H /\ runs_at (tr ++ tr') lc0 (eloc (fst (fst r))) /\ (FullC tr sg -> FullC (tr ++ tr') sg).
Proof.
  intros e pl. induction pl as [o p|v p|c IH p]; intros g sg r s1 tr H Hr B G R U HV HC.
  - (* by name *)
    cbn [res_old] in Hr. cbn [tres].
    assert (L : fst (fst r) = ((if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid sg) then stid o else 0), p)).
    { destruct (in_force e o).
      - destruct (alook (eo e) o); [unfold mret in Hr; injection Hr as <- _; reflexivity|unfold mabort in Hr; discriminate].
      - destruct (isstatn o); [|unfold mabort in Hr; discriminate]. unfold mbind, mget in Hr. destruct (Nat.ltb (stid o) (litid sg)); [|unfold mabort in Hr; discriminate].
        unfold mret in Hr. injection Hr as <- _. reflexivity. }
    assert (Fd : (if in_force e o then match alook (eo e) o with Some _ => true | None => false end else isstatn o && Nat.ltb (stid o) (litid sg)) = true).
    { destruct (in_force e o).
      - destruct (alook (eo e) o); [reflexivity|unfold mabort in Hr; discriminate].
      - destruct (isstatn o); [|unfold mabort in Hr; discriminate]. unfold mbind, mget in Hr. cbn [andb]. destruct (Nat.ltb (stid o) (litid sg)); [reflexivity|unfold mabort in Hr; discriminate]. }
    rewrite L, Fd. eexists g, _, _, []. rewrite app_nil_r. split; [reflexivity|]. split; [exact B|]. split; [apply same_refl|].
    split; [exact G|]. split; [exact R|]. split; [apply run_name|auto].
  - (* through a variable *)
    cbn [res_old] in Hr. unfold mbind in Hr. destruct (rd e v false sg) as [[[x e']|] s2] eqn:E; [|discriminate].
    destruct (rd_spec _ _ _ _ _ _ E) as (Ex&Nd&_). cbn [fst] in Hr. destruct (thru_spec _ _ _ _ _ Hr) as (k&oid&p0&lam&f&->&NK&Lc&_).
    cbn [tres]. rewrite Ex. rewrite Lc.
    eexists g, _, f, []. rewrite app_nil_r. split; [destruct k; try congruence; reflexivity|]. split; [exact B|]. split; [apply same_refl|].
    split; [exact G|]. split; [exact R|].
    pose proof (runs_through tr (vloc_ (vc g v)) (vp (vm g) v) k (oid,p0) lam f p (runs_var _ _) (R _ (HV _ _ Ex Nd)) NK) as Q.
    split; [exact Q|auto].
  - (* through a cell *)
    cbn [res_old] in Hr. unfold mbind in Hr. destruct (res_old e c sg) as [[le|] s2] eqn:E; [|discriminate].
    pose proof (res_old_mem _ _ _ _ _ E) as M. destruct M as (Mo&_).
    unfold getobj in Hr. destruct (alook (objt s2) (fst (fst (fst le)))) as [ob|] eqn:Ob; [|discriminate].
    destruct (alive ob) eqn:Al; cbn [negb] in Hr; [|unfold deadderef in Hr; discriminate].
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|k l lam f]|] eqn:Pl; try (unfold mabort in Hr; discriminate).
    unfold mbind, tick, add_use, mmod, mret in Hr. cbv beta iota in Hr.
    match type of Hr with context [thru ?q p ?st_] => destruct (thru q p st_) as [[r0|] s3] eqn:T; [|discriminate] end.
    destruct (thru_spec _ _ _ _ _ T) as (k'&oid&p0&lam'&f'&Q&NK&Lc&_). injection Q as Qk Ql Qm Qf. subst k' l lam' f'. injection Hr as <- _. cbn [fst].
    destruct (IH g sg le s2 tr H E B G R U HV HC) as (g1&lc1&orig&tr1&Tr&B1&S1&G1&R1&Ru&Fc1).
    assert (Cv : cellv sg (fst (fst le)) = Some (VRef k (oid,p0) lam f)).
    { unfold cellv. rewrite Mo in Ob. rewrite Ob, Al. exact Pl. }
    pose proof (HC _ _ Cv) as I. cbn [tres]. rewrite Tr. rewrite Cv. destruct (tload g1 lc1) as [g2 lc2] eqn:Tl.
    destruct (tload_ok g1 lc1 g2 lc2 (tr ++ tr1) H (eloc (fst (fst le))) k (oid,p0) lam f Tl B1 G1 R1 (unused_mono _ _ _ S1 U) Ru I NK)
      as (tr2&pa&B2&S2&G2&R2&Ru2&_&_&Fc2).
    rewrite Lc.
    exists g2, (fst lc2, snd lc2 ++ Dr :: fields p), f, (tr1 ++ tr2). rewrite app_assoc.
    split; [destruct k; try congruence; reflexivity|]. split; [exact B2|]. split; [exact (same_trans _ _ _ S1 S2)|]. split; [exact G2|].
    split; [intros h J; apply R2; right; exact J|].
    split; [exact (runs_through _ lc2 pa k (oid,p0) lam f p Ru2 (R2 _ (or_introl eq_refl)) NK)|].
    intros F0. apply Fc2; [right; apply (cell_place _ _ _ Cv)|exact (Fc1 F0)].
Qed.
End WithTable.

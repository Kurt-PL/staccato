(** LockstepStmts.v -- the other statements that are not compound and no call, in lockstep. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceProof TraceSem SimInv CoreInv PlaceLemma SimpleStmts FrameWalk RunKinds RunWalk GhostTraceRel LockstepBase LockstepWay LockstepLeaves.
From Staccato Require OriginGhost OriginInv OriginInvPlaces.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== the heap of the run may lose cells and objects' lives ====================== *)
Definition sub_heap (s s':Sem.st) : Prop := forall o ob' q x, alook (objt s') o = Some ob' -> alive ob' = true -> plook (cells ob') q = Some x ->
  exists ob, alook (objt s) o = Some ob /\ alive ob = true /\ plook (cells ob) q = Some x.
Lemma sub_same : forall s s', objt s' = objt s -> sub_heap s s'.
Proof. intros s s' E o ob q x H A P. rewrite E in H. eauto. Qed.
Lemma sub_trans : forall a b c, sub_heap a b -> sub_heap b c -> sub_heap a c.
Proof. intros a b c A B o ob q x H L P. destruct (B _ _ _ _ H L P) as (ob1 & H1 & L1 & P1). exact (A _ _ _ _ H1 L1 P1). Qed.
Lemma sub_mod : forall i f s s', modobj i f s = (Some tt, s') ->
  (forall ob q x, alook (objt s) i = Some ob -> alive (f ob) = true -> plook (cells (f ob)) q = Some x -> alive ob = true /\ plook (cells ob) q = Some x) ->
  sub_heap s s' /\ litid s' = litid s /\ nid s' = nid s.
Proof. intros i f s s' H F. unfold modobj in H. destruct (alook (objt s) i) as [ob0|] eqn:E; [|discriminate H]. injection H as <-.
  split; [|split; reflexivity]. intros o ob q x Ho Al Hq. cbn [objt] in Ho. rewrite alook_aset_ in Ho. destruct (Nat.eqb_spec i o) as [<-|N].
  - injection Ho as <-. destruct (F ob0 q x eq_refl Al Hq) as [A B]. eauto.
  - eauto. Qed.
Lemma sub_newobj : forall b t s i s', mkobj b t s = (Some i, s') -> sub_heap s s' /\ litid s' = litid s /\ nid s <= nid s' /\ i = S (nid s).
Proof. intros b t s i s' H. unfold mkobj in H. injection H as <- <-. split; [|split; [reflexivity|split; [cbn; lia|reflexivity]]].
  intros o ob q x Ho Al Hq. cbn [objt] in Ho. rewrite alook_aset_ in Ho. destruct (Nat.eqb (S (nid s)) o); [injection Ho as <-; discriminate Hq|eauto]. Qed.

Theorem rel_heap : forall tr vm_ rs gh e s s', sub_heap s s' -> litid s' = litid s -> nid s <= nid s' ->
  Rel tr vm_ rs gh e s -> Rel tr vm_ rs gh e s'.
Proof. intros tr vm_ rs gh e s s' Sb L N [A B C [D1 D2 D3 D4] E]. constructor; auto.
  - intros o ob q x y Ho Al Hq M. destruct (Sb _ _ _ _ Ho Al Hq) as (ob0 & Ho0 & Al0 & Hq0). exact (C _ _ _ _ _ Ho0 Al0 Hq0 M).
  - constructor; rewrite ?L.
    + exact D1.
    + intros o ob q x y Ho Al Hq M. destruct (Sb _ _ _ _ Ho Al Hq) as (ob0 & Ho0 & Al0 & Hq0). exact (D2 _ _ _ _ _ Ho0 Al0 Hq0 M).
    + lia.
    + exact D4. Qed.

(* ====================== one variable gets a value, where memory that no holder has may change too ====================== *)
(** the places that a holder of the relation may have: an old binding cell, a filled cell of a living object *)
Definition held_at (g:TraceSem.ghost) (s:Sem.st) (q:Trace.place) : Prop :=
  (exists c, q = (vobj c, []) /\ c < nv g) \/
  (exists o ob p x, alook (objt s) o = Some ob /\ alive ob = true /\ plook (cells ob) p = Some x /\ q = (oobj o, p)).

Lemma set_var2 : forall tr l g gh gh' e s s' v cv y t K,
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K -> Low g e -> Tab (tr ++ l) gh' -> Grows tr gh (tr ++ l) gh' ->
  alook (vm g) v = Some cv -> NoDup (map snd (vm g)) -> NoDup (map fst (vm g)) -> Slots g e ->
  (forall q, held_at g s' q -> q <> (vobj cv, []) -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  (forall q, Nat.even (fst q) = true -> (exists o p, q = (oobj o, p) /\ held_at g s' q) -> mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q) ->
  OriginGhost.gv gh' = OriginGhost.gv gh -> OriginGhost.gc gh' = OriginGhost.gc gh -> OriginGhost.gco gh' = OriginGhost.gco gh -> OriginGhost.gr gh' = OriginGhost.gr gh ->
  sub_heap s s' -> litid s' = litid s -> nid s <= nid s' -> Otok (litid s) (tr ++ l) gh' -> OriginGhost.gn gh <= OriginGhost.gn gh' ->
  (forall z, OriginGhost.managedv y = Some z -> holds (tr ++ l) gh' (vobj cv, []) t) ->
  Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.setv v t gh') (env_set e v y) s' /\ Kept (tr ++ l) (OriginGhost.setv v t gh') K.
Proof.
  intros tr l g gh gh' e s s' v cv y t K Rl Kp Aw (Lv & Lr & Ls) Tb' G Vc Ns Nf Rn Mem Mk Gv Gc Gco Gr Sb Li Ni Ot Le New.
  pose proof (rel_heap Sb Li Ni Rl) as Rl'. pose proof (rl_tab Rl) as Tb.
  assert (Old : forall c t0, c < nv g -> c <> cv -> holds tr gh (vobj c, []) t0 -> holds (tr ++ l) (OriginGhost.setv v t gh') (vobj c, []) t0).
  { intros c t0 Lc N H. apply (holds_grows (gh':=OriginGhost.setv v t gh') (tr':=tr++l) G); [|exact H]. apply Mem.
    - left. eauto.
    - intros Q. apply vplace_inj in Q. contradiction. }
  split.
  - constructor.
    + apply (tab_gkeep (g:=gh')); [split; reflexivity|exact Tb'].
    + intros u x z Hu M. cbn [env_set ev] in Hu. rewrite alook_aset_ in Hu. destruct (Nat.eqb_spec v u) as [<-|N].
      * injection Hu as <-. exists cv. split; [exact Vc|]. destruct (New _ M) as (k & -> & Rk & Lk). exists k. rewrite OriginInv.alook_setv, Nat.eqb_refl. auto.
      * destruct (rl_var Rl' _ Hu M) as (c & Vc0 & H). exists c. split; [exact Vc0|]. rewrite OriginInv.alook_setv.
        destruct (Nat.eqb_spec v u); [contradiction|]. rewrite Gv. apply Old; [exact (Lv _ _ Vc0)| |exact H].
        intros ->. apply N. exact (snd_inj (vm g) v u cv Nf Ns Vc Vc0).
    + intros o ob q x z Ho Al Hq M. destruct (rl_cell Rl' _ _ Ho Al Hq M) as (H & Im & Rg).
      assert (Ha : held_at g s' (oobj o, q)) by (right; exists o, ob, q, x; auto).
      assert (C : OriginGhost.corig (OriginGhost.setv v t gh') o q = OriginGhost.corig gh o q) by (unfold OriginGhost.corig; cbn [OriginGhost.setv OriginGhost.gco]; rewrite Gco; reflexivity).
      assert (Ct : OriginGhost.ctok (OriginGhost.setv v t gh') o q = OriginGhost.ctok gh o q) by (unfold OriginGhost.ctok, OriginGhost.cells_of; cbn [OriginGhost.setv OriginGhost.gc]; rewrite Gc; reflexivity).
      rewrite C, Ct. split; [|split].
      * apply (holds_grows (gh':=OriginGhost.setv v t gh') (tr':=tr++l) G); [|exact H]. apply Mem; [exact Ha|]. intros Q. injection Q as Q _. unfold oobj, vobj in Q. lia.
      * rewrite (@image_app tr l gh _ Tb Rg), Mk; [exact Im| |].
        -- cbn [fst]. unfold oobj. rewrite Nat.even_mul. reflexivity.
        -- exists o, q. auto.
      * intros j Q. specialize (Rg j Q). destruct G. change (OriginGhost.gn (OriginGhost.setv v t gh')) with (OriginGhost.gn gh'). lia.
    + apply (@origs_same tr l gh (OriginGhost.setv v t gh') e (env_set e v y) s' s' Tb Le (rl_org Rl')); auto; rewrite ?Li.
      * exact Ot.
      * intros o q. unfold OriginGhost.corig. cbn [OriginGhost.setv OriginGhost.gco]. rewrite Gco. reflexivity.
    + intros xs i x z Hx N M. cbn [env_set eret ewhy] in Hx. cbn [OriginGhost.setv OriginGhost.gr]. rewrite Gr.
      assert (Li_ : i < length xs) by (apply nth_error_Some; congruence). pose proof (Ls _ Hx).
      apply (Old (rslot g + i)); [lia| |exact (rl_res Rl' i Hx N M)].
      intros Q. apply (slot_free Rn Hx (c := cv)); [lia|]. rewrite <- Q. apply alook_some_in in Vc. apply in_map_iff. exists (v,cv). auto.
  - intros q k I. destruct (Aw _ _ I) as (c & -> & Lc & No & Nr). apply Old; [exact Lc| |exact (Kp _ _ I)].
    intros ->. apply No. unfold objs. apply in_or_app. left. apply alook_some_in in Vc. apply in_map_iff. exists (v,cv). auto. Qed.

(* ====================== a making at a binding cell ====================== *)
Lemma made_at : forall tr gh ev d pd ds via_ w k sig c gh' i,
  Tab tr gh -> among tr gh via_ ds -> runs_at tr d pd -> k <> KR -> OriginGhost.new_tok sig via_ (kx k) c w gh = (gh', i) ->
  let tr' := tr ++ [ev] in
  not_making ev = false -> excl tr' (length tr) = kx k -> Trace.made tr' (length tr) = ds ->
  sm (exec1 (length tr) ev (Trace.st tr (length tr))) = put (sm (Trace.st tr (length tr))) (plc (Trace.st tr (length tr)) d) (Some (length tr)) ->
  marks (book (books_of tr) ev) = (plc (tst (books_of tr)) d, path_orig (books_of tr) d) :: marks (books_of tr) ->
  (mk tr' (S (OriginGhost.gn gh)) = length tr -> image tr' (w (S (OriginGhost.gn gh))) = alook (TraceSem.torig (books_of tr')) (length tr)) ->
  (forall j, w (S (OriginGhost.gn gh)) = OriginGhost.OW j -> 1 <= j <= S (OriginGhost.gn gh)) ->
  Tab tr' gh' /\ Grows tr gh tr' gh' /\ holds tr' gh' pd (Some i) /\ tokonly gh gh' /\
  (forall q', look (tmem tr') q' = if pleqb pd q' then Some (length tr) else look (tmem tr) q') /\
  (forall q', mlook (marks (books_of tr')) q' = if pleqb pd q' then Some (path_orig (books_of tr) d) else mlook (marks (books_of tr)) q') /\
  mk tr' i = length tr /\ i = S (OriginGhost.gn gh) /\ OriginGhost.gn gh' = i /\ OriginGhost.gt gh' = aset (OriginGhost.gt gh) i (OriginGhost.mkTok sig (i :: flat_map (OriginGhost.anc_of gh) via_) (kx k) c (w i)).
Proof.
  intros tr gh ev d pd ds via_ w k sig c gh' i Tb [Vr Vd] Rd _ Nt tr' Nm Ex Vi Sm Ma Im Wr.
  pose proof (runs_here _ _ _ Rd) as Hd. unfold here in Hd.
  assert (Gn : i = S (OriginGhost.gn gh) /\ OriginGhost.gn gh' = i /\ tokonly gh gh' /\ OriginGhost.gt gh' = aset (OriginGhost.gt gh) i (OriginGhost.mkTok sig (i :: flat_map (OriginGhost.anc_of gh) via_) (kx k) c (w i))).
  { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. }
  destruct Gn as (Ei & Gn & To & Gt).
  assert (Tk : tok tr' (length tr) = true). { unfold tok, tr'. rewrite nth_new. destruct ev; try reflexivity; discriminate Nm. }
  assert (Mi : mk tr' i = length tr).
  { unfold mk, tr'. rewrite Ei. cbn [pred]. rewrite mks_snoc. unfold tr' in Tk. rewrite Tk, <- (tb_n Tb), app_nth2, Nat.sub_diag by lia. reflexivity. }
  assert (G : Grows tr gh tr' gh') by (apply grows_of; [exact Tb|lia]).
  assert (T : Tab tr' gh').
  { refine (proj1 (tab_make ev Tb Nt Nm _ _ _ _ _)).
    - fold tr'. symmetry. exact Ex.
    - exact Vr.
    - fold tr'. rewrite Vi. exact Vd.
    - fold tr'. rewrite Ei. apply Im. rewrite <- Ei. exact Mi.
    - rewrite Ei. exact Wr. }
  assert (M : forall q', look (tmem tr') q' = if pleqb pd q' then Some (length tr) else look (tmem tr) q').
  { intro q'. unfold tmem, tr'. rewrite state_snoc, Sm, look_put, Hd. reflexivity. }
  split; [exact T|]. split; [exact G|]. split.
  { exists i. split; [reflexivity|]. split; [lia|]. rewrite M, pleqb_refl, Mi. reflexivity. }
  split; [exact To|]. split; [exact M|]. split.
  { intro q'. unfold tr'. rewrite books_snoc, Ma. rewrite mlook_cons, tst_books, Hd. reflexivity. }
  auto. Qed.

(* ====================== an atom that keeps the frame's bindings, with whatever ghost it has ====================== *)
Definition LSim (x:stmt) : Prop := forall P f fr R e s e' s' g gh tr O K,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  exec_s P (S f) x e s = (Some e', s') -> Typ P x e s g ->
  (forall ts v, targets x = Some ts -> In v ts -> In v (map fst (vm g))) ->
  let g' := gtemps (nv g) (atom x e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g') (rslot g') (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.

Lemma lsim_of_asim : forall x ts, targets x = Some ts -> leaf x = true -> ASim x -> LSim x.
Proof. intros x ts T Lf A P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub g'.
  destruct (A P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H Ty) as (l & E & C & Rl' & Kp'). exists l. split; [exact E|]. split; [exact C|].
  assert (Q : vm g' = vm g /\ rslot g' = rslot g).
  { split; [|unfold g', gtemps; cbn [emit rslot]; exact (rs_atom _ _ _ _ _ _ Lf)]. unfold g', gtemps. cbn [emit vm]. exact (proj1 (gs_atom _ _ _ _ _ _ _ T)). }
  destruct Q as [-> ->]. split; assumption. Qed.

(** the end of such a proof: the events up to the temporaries *)
Lemma finish : forall g g2 tr l gh' e' s' K, books g2 (tr ++ l) -> Bc g2 (tr ++ l) ->
  Rel (tr ++ l) (vm g) (rslot g) gh' e' s' /\ Kept (tr ++ l) gh' K -> Low g e' -> Olds g K ->
  vm g2 = vm g -> rslot g2 = rslot g ->
  exists l0, rev (evs (gtemps (nv g) g2)) = tr ++ l0 /\ Bc (gtemps (nv g) g2) (tr ++ l0) /\
    Rel (tr ++ l0) (vm (gtemps (nv g) g2)) (rslot (gtemps (nv g) g2)) gh' e' s' /\ Kept (tr ++ l0) gh' K.
Proof. intros g g2 tr l gh' e' s' K B C [Rl Kp] Lw Ol V Rs. destruct (@temps_sim g g2 _ gh' _ s' K B C Rl Kp Lw Ol) as (l2 & E2 & C3 & R3 & K3).
  rewrite <- app_assoc in E2, C3, R3, K3. exists (l ++ l2). split; [exact E2|]. split; [exact C3|]. split; [|exact K3].
  unfold gtemps at 1 2. cbn [emit vm rslot]. rewrite V, Rs. exact R3. Qed.

(* ====================== SKill of a name that holds nothing is in [asim_SKill]; SUnm, SRaw ====================== *)
(** an exit, or the end of a block with a label, changes no holder *)
Lemma rel_why : forall tr vm_ rs gh e s w, (forall vs, w = Some (WRet vs) -> eret e = Some vs) -> Rel tr vm_ rs gh e s ->
  Rel tr vm_ rs gh (mkEnv7 (ev e) (eo e) (decl e) w (eti e) (ert e)) s.
Proof. intros tr vm_ rs gh e s w Hw [A B C D H]. constructor; [exact A|exact B|exact C|destruct D; constructor; assumption|].
  intros xs i x l E. unfold eret in E. cbn [ewhy] in E. destruct w as [[vs|k]|]; try discriminate E. injection E as ->. eauto. Qed.
Theorem lsim_SExit : forall l P f fr R e s e' s' g gh tr O K,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  exec_s P (S f) (SExit l) e s = (Some e', s') -> Typ P (SExit l) e s g ->
  let g' := gtemps (nv g) (atom (SExit l) e g s e' s') in
  exists l0, rev (evs g') = tr ++ l0 /\ Bc g' (tr ++ l0) /\
    Rel (tr ++ l0) (vm g') (rslot g') (OriginGhost.gstep fr R (SExit l) e s gh) e' s' /\ Kept (tr ++ l0) (OriginGhost.gstep fr R (SExit l) e s gh) K.
Proof. intros l P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty.
  cbn [exec_s] in H. destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- <-. cbn [atom OriginGhost.gstep].
  apply (@finish g g tr [] gh (mkEnv7 (ev e) (eo e) (decl e) (Some (WExit l)) (eti e) (ert e)) s K).
  - rewrite app_nil_r. exact (w_books _ _ _ _ _ _ W).
  - rewrite app_nil_r. exact Cb.
  - rewrite app_nil_r. split; [apply rel_why; [discriminate|exact Rl]|exact Kp].
  - destruct (low_wk W Rn) as (Lv & Lr & _). split; [exact Lv|]. split; [exact Lr|discriminate].
  - exact (away_olds Aw).
  - reflexivity.
  - reflexivity. Qed.
Theorem lsim_SKill : forall v P f fr R e s e' s' g gh tr O K,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  exec_s P (S f) (SKill v) e s = (Some e', s') -> Typ P (SKill v) e s g ->
  let g' := gtemps (nv g) (atom (SKill v) e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g') (rslot g') (OriginGhost.gstep fr R (SKill v) e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R (SKill v) e s gh) K.
Proof. intros v P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty.
  destruct (alook (ev e) v) as [y|] eqn:Q.
  - assert (Sub : forall ts v0, targets (SKill v) = Some ts -> In v0 ts -> In v0 (map fst (vm g))).
    { intros ts v0 E I. cbn [targets] in E. injection E as <-. destruct I as [<-|[]]. apply (w_keys _ _ _ _ _ _ W). exact (key_alook _ _ _ Q). }
    exact (@lsim_of_asim (SKill v) [v] eq_refl eq_refl (@asim_SKill _ v) P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub).
  - cbn [exec_s] in H. rewrite Q in H. unfold mret in H. injection H as <- <-. cbn [atom OriginGhost.gstep]. rewrite Q.
    apply (@finish g g tr [] (OriginGhost.setv v None gh) e s K).
    + rewrite app_nil_r. exact (w_books _ _ _ _ _ _ W).
    + rewrite app_nil_r. exact Cb.
    + rewrite app_nil_r. split; [|exact Kp]. pose proof (rl_tab Rl) as Tb.
      assert (Z : Rel (tr ++ []) (vm g) (rslot g) (OriginGhost.setv v None gh) e s).
      { apply (@rel_locals [v] tr [] (vm g) (rslot g) gh (OriginGhost.setv v None gh) e e s s Rl); try reflexivity.
        - rewrite app_nil_r. apply (tab_gkeep (g:=gh)); [split; reflexivity|exact Tb].
        - rewrite app_nil_r. split; [apply le_n|reflexivity].
        - intros q _. rewrite app_nil_r. reflexivity.
        - intros q _. rewrite app_nil_r. reflexivity.
        - rewrite app_nil_r. destruct (rl_org Rl) as [a b c d]. constructor; assumption.
        - exact (w_objs_vm W).
        - exact (w_vm _ _ _ _ _ _ W).
        - exact (slot_free Rn).
        - intros u Nu. split; [reflexivity|]. rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u) as [<-|N]; [exfalso; apply Nu; left; reflexivity|reflexivity].
        - intros u x y [<-|[]] Hu. rewrite Q in Hu. discriminate Hu. }
      pose proof (app_nil_r tr) as Qn. rewrite Qn in Z. exact Z.
    + exact (low_wk W Rn).
    + exact (away_olds Aw).
    + reflexivity.
    + reflexivity. Qed.

(** a value that holds no managed reference arrives in [v]; the events write its cell only, or read a locus first *)
Lemma unm_put : forall g tr e s s' O gh K v cv y l,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  alook (vm g) v = Some cv -> OriginGhost.managedv y = None -> sub_heap s s' -> litid s' = litid s -> nid s <= nid s' ->
  (l = [EWrite (vloc_ cv)] \/ exists a, l = [ERead a; EWrite (vloc_ cv)]) ->
  exists l0, rev (evs (gtemps (nv g) (emit g l))) = tr ++ l0 /\ Bc (gtemps (nv g) (emit g l)) (tr ++ l0) /\
    Rel (tr ++ l0) (vm (gtemps (nv g) (emit g l))) (rslot (gtemps (nv g) (emit g l))) (OriginGhost.setv v None gh) (env_set e v y) s' /\
    Kept (tr ++ l0) (OriginGhost.setv v None gh) K.
Proof.
  intros g tr e s s' O gh K v cv y l W Rn Rsl Cb Rl Kp Aw Vc My Sb Li Ni Ev.
  pose proof (rl_tab Rl) as Tb. pose proof (low_wk W Rn) as Lw.
  assert (F : Tab (tr ++ l) gh /\ Grows tr gh (tr ++ l) gh /\
              (forall q, look (tmem (tr ++ l)) q = if pleqb (vobj cv, []) q then None else look (tmem tr) q) /\
              (forall q, mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q)).
  { destruct Ev as [->|(a & ->)]; [exact (write1 cv Tb)|exact (raw_sim a cv Tb)]. }
  destruct F as (Tb' & G & Mem & Mk).
  apply (@finish g (emit g l) tr l (OriginGhost.setv v None gh) (env_set e v y) s' K).
  - exact (books_emit g l tr (w_books _ _ _ _ _ _ W)).
  - exact (bc_emit l (w_books _ _ _ _ _ _ W) Cb).
  - apply (@set_var2 tr l g gh gh e s s' v cv y None K Rl Kp Aw Lw Tb' G Vc (w_objs_vm W) (w_vm _ _ _ _ _ _ W) Rn); auto.
    + intros q _ N. rewrite Mem, (pleqb_no N). reflexivity.
    + exact (@otok_app _ tr l gh gh Tb eq_refl eq_refl (og_tok (rl_org Rl))).
    + intros z Mz. rewrite My in Mz. discriminate Mz.
  - exact Lw.
  - exact (away_olds Aw).
  - reflexivity.
  - reflexivity. Qed.

Lemma vc_vm : forall g (ts:list nat) v, (forall ts' v', Some ts = Some ts' -> In v' ts' -> In v' (map fst (vm g))) -> In v ts ->
  alook (vm g) v = Some (vc_ (vm g) v).
Proof. intros g ts v Sub I. destruct (vc_in (vm g) v (Sub _ _ eq_refl I)) as [_ A]. exact A. Qed.

Theorem lsim_SUnm : forall v w, LSim (SUnm v w).
Proof. intros v w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  pose proof (@vc_vm g _ v Sub (or_introl eq_refl)) as Vc.
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (rd e w false s) as [[[x e1]|] s1] eqn:Rd; [|discriminate H].
  destruct (rd_spec_ _ _ _ Rd) as (_ & _ & -> & Hs). unfold mbind in H. cbn [fst snd] in H. made H. unfold freshM in H.
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  cbn [atom OriginGhost.gstep].
  apply (@unm_put g tr e s _ O gh K v (vc_ (vm g) v) _ _ W Rn Rsl Cb Rl Kp Aw Vc).
  - unfold conv. destruct (vtk e v) as [[]|]; reflexivity.
  - apply sub_same. cbn [objt]. exact (proj1 Hs).
  - cbn [litid]. exact (proj1 (proj2 (proj2 (proj2 Hs)))).
  - cbn [nid set_ch]. rewrite (proj1 (proj2 Hs)). apply le_n.
  - right. exists (vloc_ (vc g w)). reflexivity. Qed.

Theorem lsim_SRaw : forall v n, LSim (SRaw v n).
Proof. intros v n P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  pose proof (@vc_vm g _ v Sub (or_introl eq_refl)) as Vc.
  cbn [exec_s] in H. unfold mbind in H. made H. destruct (mkobj false _ (set_ch s c0)) as [[i|] s1] eqn:M; [|discriminate H].
  destruct (sub_newobj M) as (Sb & Li & Ni & _). destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  cbn [atom OriginGhost.gstep].
  apply (@unm_put g tr e s _ O gh K v (vc_ (vm g) v) _ _ W Rn Rsl Cb Rl Kp Aw Vc); auto.
  unfold conv. destruct (vtk e v) as [[]|]; reflexivity. Qed.

(* ====================== SLit ====================== *)
Theorem lsim_SLit : forall v, LSim (SLit v).
Proof. intros v P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  pose proof (@vc_vm g _ v Sub (or_introl eq_refl)) as Vc. set (cv := vc_ (vm g) v) in *.
  cbn [exec_s] in H. unfold mbind, mget in H. destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  assert (Vk : vtk e v = Some KS \/ vtk e v = Some KR).
  { destruct Ty as (Oy & Iy & rty & E & _ & Bo & _). destruct (Bo (SLit v)) as [Wf _]; [left; reflexivity|]. cbn [wf_stmt] in Wf.
    destruct (asg_some _ _ Wf) as (a & b & Ea & Tv & Ab). injection Ea as <-. unfold vtk. rewrite (te_vars E), Tv.
    unfold ty_assignable in Ab. destruct b as [|bs|bk bs]; cbn in Ab; try discriminate Ab. cbn [tkind].
    destruct bk; cbn in Ab; rewrite ?andb_false_r, ?orb_false_r in Ab; try discriminate Ab; auto. }
  pose proof (rl_tab Rl) as Tb. pose proof (low_wk W Rn) as Lw.
  set (L := litid s). cbn [atom OriginGhost.gstep]. set (sig := Rule.V (HVar fr v) 0).
  destruct (OriginGhost.new_tok sig [] false (clk s) OriginGhost.OW gh) as [gh1 i] eqn:Nt.
  set (gh2 := OriginGhost.setl i (Rule.V (HVar fr v) 1) gh1).
  assert (Wn : among tr gh [] []) by (split; intros ? []).
  (* the making into a cell [d] of a binding *)
  assert (Mk : forall c0, let ev_ := EMake (vloc_ c0) (oobj L, []) TS in let tr' := tr ++ [ev_] in
     Tab tr' gh1 /\ Grows tr gh tr' gh1 /\ holds tr' gh1 (vobj c0, []) (Some i) /\ tokonly gh gh1 /\
     (forall q', look (tmem tr') q' = if pleqb (vobj c0, []) q' then Some (length tr) else look (tmem tr) q') /\
     (forall q', Nat.even (fst q') = true -> mlook (marks (books_of tr')) q' = mlook (marks (books_of tr)) q') /\
     Otok L tr' gh1 /\ OriginGhost.gn gh <= OriginGhost.gn gh1).
  { intros c0 ev_ tr'.
    assert (Via : Trace.made tr' (length tr) = []).
    { unfold tr', Trace.made, via, Trace.lc. rewrite nth_new. unfold ev_, derefs_l. rewrite before_off by (unfold on_own, oobj; cbn [fst snd]; rewrite Nat.odd_mul; reflexivity). rewrite st_app by lia. reflexivity. }
    assert (Img : alook (TraceSem.torig (books_of tr')) (length tr) = Some (TraceSem.ON (oobj L))).
    { unfold tr'. rewrite books_snoc. unfold ev_. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
    destruct (@made_at tr gh ev_ (vloc_ c0) (vobj c0, []) [] [] OriginGhost.OW KS sig (clk s) gh1 i Tb Wn (runs_var _ _)) as
      (Tb' & G & Hd & To & M & Mks & Mi & Ei & Gn & Gt).
    - discriminate.
    - exact Nt.
    - reflexivity.
    - unfold excl. rewrite nth_new. reflexivity.
    - exact Via.
    - reflexivity.
    - reflexivity.
    - intro Q. unfold image. rewrite Q. reflexivity.
    - intros j Q. injection Q as <-. lia.
    - fold tr' in Tb', G, Hd, M, Mks, Mi.
      split; [exact Tb'|]. split; [exact G|]. split; [exact Hd|]. split; [exact To|]. split; [exact M|]. split.
      { intros q' Ev_. rewrite Mks, pleqb_no; [reflexivity|]. intros ->. cbn [fst] in Ev_. rewrite vobj_odd in Ev_. discriminate Ev_. }
      split; [|lia].
      apply (otok_new ev_ Tb Nt (og_tok (rl_org Rl))). right. fold tr'. rewrite Mi. split; [|split].
      + unfold image. rewrite Mi. exact Img.
      + unfold inL, tr'. rewrite des_new. unfold ev_. cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      + unfold wide, excl, stor, tr'. rewrite nth_new. reflexivity. }
  assert (Sv : (OriginGhost.setv v (Some i) gh2) = (OriginGhost.setv v (Some i) gh2)) by reflexivity.
  destruct Vk as [Vk|Vk]; rewrite Vk; unfold def_new.
  - (* straight into the variable *)
    cbn [kd_decays]. change (vc g v) with cv.
    destruct (Mk cv) as (Tb' & G & Hd & To & M & Mks & Ot & Le). destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
    apply (@finish g _ tr [EMake (vloc_ cv) (oobj L, []) TS]).
    + exact (books_emit g _ tr (w_books _ _ _ _ _ _ W)).
    + exact (bc_emit _ (w_books _ _ _ _ _ _ W) Cb).
    + apply (@set_var2 tr _ g gh gh2 e s s v cv _ (Some i) K Rl Kp Aw Lw); auto.
      * apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb'].
      * exact (w_objs_vm W).
      * exact (w_vm _ _ _ _ _ _ W).
      * intros q _ N. rewrite M, (pleqb_no N). reflexivity.
      * apply sub_same. reflexivity.
    + exact Lw.
    + exact (away_olds Aw).
    + reflexivity.
    + reflexivity.
  - (* into a `%` variable: into a binding of its own first *)
    cbn [kd_decays gfresh]. set (c0 := nv g). unfold gfresh. cbv iota beta.
    set (g1 := TraceSem.mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)).
    change (litid s) with L. assert (Ev_ : move_ev (vloc_ c0) (vloc_ (vc g v)) KS (Some KR) = [ERead (vloc_ c0); EWrite (vloc_ cv)]) by reflexivity.
    rewrite Ev_. cbn [app].
    destruct (Mk c0) as (Tb' & G & Hd & To & M & Mks & Ot & Le). destruct To as (Tgv & Tgc & Tgco & Tgr & Tga & Tgl).
    set (tr2 := tr ++ [EMake (vloc_ c0) (oobj L, []) TS]) in *.
    destruct (@rel_new tr [EMake (vloc_ c0) (oobj L, []) TS] g gh gh1 e s K Rl Kp Lw (away_olds Aw) Tb' G) as [R2 K2].
    { split; [exact Tgv|split; assumption]. } { exact Tgc. } { exact Tgco. }
    { intros q N. fold tr2. rewrite M, (pleqb_no (N c0 (le_n _))). reflexivity. }
    { exact Mks. } { exact Ot. }
    fold tr2 in R2, K2.
    destruct (raw_sim (vloc_ c0) cv Tb') as (Tb3 & G3 & M3 & Mk3).
    set (l := [EMake (vloc_ c0) (oobj L, []) TS; ERead (vloc_ c0); EWrite (vloc_ cv)]).
    assert (El : tr ++ l = tr2 ++ [ERead (vloc_ c0); EWrite (vloc_ cv)]) by (unfold tr2, l; rewrite <- app_assoc; reflexivity).
    apply (@finish g _ tr l).
    + exact (books_emit g1 l tr (w_books _ _ _ _ _ _ W)).
    + exact (bc_emit (g:=g1) l (w_books _ _ _ _ _ _ W) Cb).
    + rewrite El. apply (@set_var2 tr2 _ g gh1 gh2 e s s v cv _ (Some i) K R2 K2 Aw Lw); auto.
      * apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb3].
      * exact (w_objs_vm W).
      * exact (w_vm _ _ _ _ _ _ W).
      * intros q _ N. rewrite M3, (pleqb_no N). reflexivity.
      * apply sub_same. reflexivity.
      * exact (@otok_app _ tr2 _ gh1 gh1 Tb' eq_refl eq_refl Ot).
      * intros z Mz. unfold conv in Mz. cbn [kd_decays] in Mz. discriminate Mz.
    + exact Lw.
    + exact (away_olds Aw).
    + reflexivity.
    + reflexivity. Qed.

(* ====================== SDecl, SObj: a name is bound anew ====================== *)
(** the tokens, the cells' tokens and the result are the same; the holders of the other names too *)
Lemma rel_rebind : forall tr vm_ vm' rs gh gh' e e' s s' v,
  Rel tr vm_ rs gh e s ->
  OriginGhost.gn gh' = OriginGhost.gn gh -> OriginGhost.gt gh' = OriginGhost.gt gh -> OriginGhost.gc gh' = OriginGhost.gc gh -> OriginGhost.gco gh' = OriginGhost.gco gh -> OriginGhost.gr gh' = OriginGhost.gr gh ->
  (forall u, u <> v -> alook (OriginGhost.gv gh') u = alook (OriginGhost.gv gh) u) ->
  alook (ev e') v = None -> (forall u, u <> v -> alook (ev e') u = alook (ev e) u) -> (forall u, u <> v -> alook vm' u = alook vm_ u) ->
  eret e' = eret e -> sub_heap s s' -> litid s' = litid s -> nid s <= nid s' ->
  (forall u oid, In (u,oid) (eo e') -> In (u,oid) (eo e) \/ litid s < oid) ->
  Rel tr vm' rs gh' e' s'.
Proof. intros tr vm_ vm' rs gh gh' e e' s s' v Rl Gn Gt Gc Gco Gr Gv Ev0 Ev1 Vm Er Sb Li Ni Eo.
  pose proof (rel_heap Sb Li Ni Rl) as Rl'. destruct Rl' as [Tb Rv Rc [Ot Oc Ol Oe] Rr].
  assert (H : forall q t, holds tr gh q t -> holds tr gh' q t).
  { intros q t (k & -> & Rk & Lk). exists k. rewrite Gn. auto. }
  constructor.
  - apply (tab_gkeep (g:=gh)); [split; assumption|exact Tb].
  - intros u x y Hu M. destruct (Nat.eq_dec u v) as [->|N]; [rewrite Ev0 in Hu; discriminate Hu|]. rewrite (Ev1 _ N) in Hu.
    destruct (Rv _ _ _ Hu M) as (c & Vc & Hd). exists c. rewrite (Vm _ N), (Gv _ N). auto.
  - intros o ob q x y Ho Al Hq M. destruct (Rc _ _ _ _ _ Ho Al Hq M) as (Hd & Im & Rg).
    assert (C : OriginGhost.corig gh' o q = OriginGhost.corig gh o q) by (unfold OriginGhost.corig; rewrite Gco; reflexivity).
    assert (Ct : OriginGhost.ctok gh' o q = OriginGhost.ctok gh o q) by (unfold OriginGhost.ctok, OriginGhost.cells_of; rewrite Gc; reflexivity).
    rewrite C, Ct, Gn. auto.
  - constructor.
    + intros k T Rk Lk. rewrite Gn in Rk. rewrite Gt in Lk. destruct (Ot k T Rk Lk) as [W|W]; [left|right; exact W].
      unfold osound in *. rewrite Gn. exact W.
    + intros o ob q x y Ho Al Hq M. assert (C : OriginGhost.corig gh' o q = OriginGhost.corig gh o q) by (unfold OriginGhost.corig; rewrite Gco; reflexivity).
      rewrite C. pose proof (Oc _ _ _ _ _ Ho Al Hq M) as W. unfold osound in *. rewrite Gn. exact W.
    + exact Ol.
    + intros u oid Hu. destruct (Eo _ _ Hu) as [A|A]; [exact (Oe _ _ A)|]. rewrite Li. exact A.
  - intros xs i x y Hx N M. rewrite Er in Hx. rewrite Gr. apply H. exact (Rr _ _ _ _ Hx N M). Qed.

Lemma in_adel_ : forall (A:Type) (l:list (nat*A)) k x, In x (adel l k) -> In x l.
Proof. induction l as [|[a y] r IH]; intros k x H; cbn [adel] in H; [exact H|]. destruct (Nat.eqb a k); [right; exact H|].
  destruct H as [H|H]; [left; exact H|right; exact (IH _ _ H)]. Qed.
Lemma in_aset_ : forall (A:Type) (l:list (nat*A)) k y u x, In (u,x) (aset l k y) -> (u,x) = (k,y) \/ In (u,x) l.
Proof. induction l as [|[a z] r IH]; intros k y u x H; cbn [aset] in H; [destruct H as [H|[]]; auto|].
  destruct (Nat.eqb_spec a k) as [->|N]; destruct H as [H|H]; auto; [right; right; exact H|right; left; exact H|].
  destruct (IH _ _ _ _ H); auto. right. right. exact H0. Qed.

Lemma gtemps_nil : forall n g, filter (fun c => negb (existsb (Nat.eqb c) (frame_cells g))) (seq n (nv g - n)) = [] -> gtemps n g = g.
Proof. intros n g H. unfold gtemps. rewrite H. destruct g; reflexivity. Qed.

Theorem lsim_SDecl : forall v t, LSim (SDecl v t).
Proof. intros v t P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  cbn [exec_s] in H. unfold mret in H. injection H as <- <-. cbn [atom OriginGhost.gstep]. unfold gfresh.
  set (g1 := gset _ _ _). cbn zeta.
  assert (Z : gtemps (nv g) g1 = g1).
  { apply gtemps_nil. change (nv g1) with (S (nv g)). replace (S (nv g) - nv g) with 1 by lia. cbn [seq filter].
    assert (I : existsb (Nat.eqb (nv g)) (frame_cells g1) = true).
    { apply existsb_exists. exists (nv g). split; [|apply Nat.eqb_refl]. unfold frame_cells. apply in_or_app. left. change (vm g1) with (aset (vm g) v (nv g)).
      assert (A : alook (aset (vm g) v (nv g)) v = Some (nv g)) by (rewrite alook_aset_, Nat.eqb_refl; reflexivity).
      apply alook_some_in in A. apply in_map_iff. exists (v, nv g). auto. }
    rewrite I. reflexivity. }
  rewrite Z. exists []. rewrite app_nil_r.
  change (vm g1) with (aset (vm g) v (nv g)). change (rslot g1) with (rslot g).
  split; [exact (proj1 (w_books _ _ _ _ _ _ W))|]. split; [exact Cb|]. split.
  - apply (@rel_rebind tr (vm g) _ (rslot g) gh _ e _ s s v Rl); try reflexivity.
    + intros u N. rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u); [congruence|reflexivity].
    + cbn [decl_var ev]. rewrite alook_adel by exact (w_ev _ _ _ _ _ _ W). rewrite Nat.eqb_refl. reflexivity.
    + intros u N. cbn [decl_var ev]. rewrite alook_adel by exact (w_ev _ _ _ _ _ _ W). destruct (Nat.eqb_spec v u); [congruence|reflexivity].
    + intros u N. rewrite alook_aset_. destruct (Nat.eqb_spec v u); [congruence|reflexivity].
    + apply sub_same. reflexivity.
    + intros u oid Hu. left. cbn [decl_var eo] in Hu. exact (@in_adel_ _ _ _ _ Hu).
  - exact Kp. Qed.

Theorem lsim_SObj : forall v t, LSim (SObj v t).
Proof. intros v t P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  cbn [exec_s] in H. unfold mbind in H. destruct (mkobj true _ s) as [[i|] s1] eqn:M; [|discriminate H]. unfold mret in H. injection H as <- <-.
  destruct (sub_newobj M) as (Sb & Li & Ni & Ei). cbn [atom OriginGhost.gstep].
  set (g1 := gset _ _ _).
  assert (Z : gtemps (nv g) g1 = g1).
  { apply gtemps_nil. change (nv g1) with (nv g). rewrite Nat.sub_diag. reflexivity. }
  rewrite Z. exists []. rewrite app_nil_r.
  change (vm g1) with (adel (vm g) v). change (rslot g1) with (rslot g).
  split; [exact (proj1 (w_books _ _ _ _ _ _ W))|]. split; [exact Cb|]. split; [|exact Kp].
  apply (@rel_rebind tr (vm g) _ (rslot g) gh _ e _ s s1 v Rl); try reflexivity.
  - cbn [decl_obj ev]. rewrite alook_adel by exact (w_ev _ _ _ _ _ _ W). rewrite Nat.eqb_refl. reflexivity.
  - intros u N. cbn [decl_obj ev]. rewrite alook_adel by exact (w_ev _ _ _ _ _ _ W). destruct (Nat.eqb_spec v u); [congruence|reflexivity].
  - intros u N. rewrite alook_adel by exact (w_vm _ _ _ _ _ _ W). destruct (Nat.eqb_spec v u); [congruence|reflexivity].
  - exact Sb.
  - exact Li.
  - exact Ni.
  - intros u oid Hu. cbn [decl_obj eo] in Hu. destruct (@in_aset_ _ _ _ _ _ _ Hu) as [A|A]; [|left; exact A].
    right. injection A as _ ->. rewrite Ei. pose proof (og_lit (rl_org Rl)). lia. Qed.

(* ====================== SMng ====================== *)
(** the state that [SMng] leaves before it defines [v] keeps the cells *)
Lemma sub_set_prem : forall s (b:bool) s1, (if b then set_prem else mret tt) s = (Some tt, s1) -> sub_heap s s1 /\ litid s1 = litid s /\ nid s1 = nid s.
Proof. intros s b s1 H. destruct b; unfold set_prem, mmod, mret in H; injection H as <-; (split; [apply sub_same; reflexivity|split; reflexivity]). Qed.

Theorem lsim_SMng : forall v k r, LSim (SMng v k r).
Proof. intros v k r P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  pose proof (@vc_vm g _ v Sub (or_introl eq_refl)) as Vc. set (cv := vc_ (vm g) v) in *.
  assert (Vk : vtk e v = Some k).
  { destruct Ty as (Oy & Iy & rty & E & _ & Bo & _). destruct (Bo (SMng v k r)) as [Wf _]; [left; reflexivity|]. cbn [wf_stmt] in Wf.
    destruct (tlookup (vars Iy) r) as [[| |[] s0]|]; try discriminate Wf. destruct (tlookup (vars Iy) v) as [[| |k' s1]|] eqn:Tv; try discriminate Wf.
    unfold vtk. rewrite (te_vars E), Tv. cbn [tkind]. apply andb_prop in Wf as [Wf _].
    destruct k, k'; try discriminate Wf; reflexivity. }
  cbn [exec_s] in H. destruct (alook (ev e) r) as [x|] eqn:Xr; [|discriminate H]. destruct x as [|kr l lam0 f0]; [discriminate H|]. cbn [vloc] in H.
  unfold mbind at 1, getobj in H. destruct (alook (objt s) (fst l)) as [ob|]; [|discriminate H].
  unfold mbind at 1 in H.
  match type of H with context [match ?m s with _ => _ end] => destruct (m s) as [[[]|] s1] eqn:Sp; [|discriminate H] end.
  destruct (sub_set_prem _ _ Sp) as (Sb1 & L1 & N1).
  unfold mbind at 1, mget in H. unfold mbind at 1 in H.
  match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[[]|] s1v] eqn:Vv; [|discriminate H] end.
  assert (Sv : s1v = s1).
  { destruct k; try (unfold mret in Vv; injection Vv as <-; reflexivity);
      (match type of Vv with context [if ?c then _ else _] => destruct c end; [unfold mret in Vv; injection Vv as <-; reflexivity|unfold mbind, set_prem, mabort in Vv; discriminate Vv]). }
  subst s1v.
  unfold mbind at 1 in H. destruct (bump_mng (fst l) s1) as [[[]|] s2] eqn:Bm; [|discriminate H].
  destruct (sub_mod _ _ _ Bm) as (Sb2 & L2 & N2). { intros o0 q0 y _ A B. auto. }
  unfold mbind at 1, freshM in H. unfold mbind at 1 in H.
  match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[lm|] s3] eqn:Lm; [|discriminate H]; set (s2' := st) in * end.
  assert (M3 : objt s3 = objt s2 /\ litid s3 = litid s2 /\ nid s3 = nid s2).
  { destruct k; unfold newlease in Lm; unfold mbind, tick, mret in Lm; cbv beta iota in Lm; injection Lm as _ <-; repeat split. }
  destruct M3 as (M3o & M3l & M3n). destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  assert (Sb : sub_heap s s3) by exact (sub_trans Sb1 (sub_trans Sb2 (@sub_same s2 s3 M3o))).
  assert (Li : litid s3 = litid s) by congruence. assert (Ni : nid s <= nid s3) by lia.
  cbn [atom OriginGhost.gstep]. rewrite Xr, Vk.
  assert (Cv : forall y, conv (Some k) (VRef k l y (FM (S (nm s2)))) = VRef k l y (FM (S (nm s2)))) by (intro y; destruct k; reflexivity).
  rewrite Cv.
  destruct (match k with KR => true | _ => false end) eqn:Kr.
  - assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity).
    apply (@unm_put g tr e s s3 O gh K v cv _ _ W Rn Rsl Cb Rl Kp Aw Vc); auto.
  - assert (Nk : k <> KR) by (destruct k; try discriminate Kr; discriminate).
    pose proof (rl_tab Rl) as Tb. pose proof (low_wk W Rn) as Lw.
    set (sig := Rule.V (HVar fr v) 0).
    destruct (OriginGhost.new_tok sig [] (kx k) (clk s) OriginGhost.OW gh) as [gh1 i] eqn:Nt.
    set (gh2 := OriginGhost.setl i (Rule.V (HVar fr v) 1) gh1).
    assert (Ps : OriginGhost.pass gh2 (Some i) (Some k) (Some k) sig (clk s) = (gh2, Some i)) by (apply nodec_pass; [exact Nk|destruct k; reflexivity]).
    set (ev_ := EWild (vloc_ cv) (tribe_of k) (eloc l)). set (tr' := tr ++ [ev_]).
    assert (Wn : among tr gh [] []) by (split; intros ? []).
    assert (Via : Trace.made tr' (length tr) = []) by (unfold tr', Trace.made, via, Trace.lc; rewrite nth_new; reflexivity).
    assert (Img : alook (TraceSem.torig (books_of tr')) (length tr) = Some (TraceSem.OW (length tr))).
    { unfold tr'. rewrite books_snoc. unfold ev_. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
    destruct (@made_at tr gh ev_ (vloc_ cv) (vobj cv, []) [] [] OriginGhost.OW k sig (clk s) gh1 i Tb Wn (runs_var _ _) Nk) as
      (Tb' & G & Hd & To & M & Mks & Mi & Ei & Gn & Gt).
    { exact Nt. } { reflexivity. } { unfold excl. rewrite nth_new. unfold ev_. destruct k; reflexivity. } { exact Via. } { reflexivity. } { reflexivity. }
    { intro Q. unfold image. rewrite Q. reflexivity. } { intros j Q. injection Q as <-. lia. }
    fold tr' in Tb', G, Hd, M, Mks, Mi.
    assert (Ot : Otok (litid s) tr' gh1).
    { apply (otok_new ev_ Tb Nt (og_tok (rl_org Rl))). left. fold tr'. split; [lia|]. unfold image. rewrite Mi. exact Img. }
    destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
    assert (Df : forall gx, books gx tr -> vm gx = vm g -> rslot gx = rslot g -> Bc gx tr ->
      exists l0, rev (evs (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)])))) = tr ++ l0 /\
        Bc (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]))) (tr ++ l0) /\
        Rel (tr ++ l0) (vm (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]))))
          (rslot (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)])))) (OriginGhost.setv v (Some i) gh2)
          (env_set e v (VRef k l lm (FM (S (nm s2))))) s3 /\ Kept (tr ++ l0) (OriginGhost.setv v (Some i) gh2) K).
    { intros gx Bx Vx Rx Cx.
      assert (Df : def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]) = emit gx [ev_]).
      { unfold def_new. replace (kd_decays k k) with false by (destruct k; reflexivity). unfold vc. rewrite Vx, Vc. reflexivity. }
      rewrite Df. apply (@finish g (emit gx [ev_]) tr [ev_]).
      - exact (books_emit gx _ tr Bx).
      - exact (bc_emit [ev_] Bx Cx).
      - apply (@set_var2 tr [ev_] g gh gh2 e s s3 v cv _ (Some i) K Rl Kp Aw Lw); auto.
        + apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb'].
        + exact (w_objs_vm W).
        + exact (w_vm _ _ _ _ _ _ W).
        + intros q _ N. fold tr'. rewrite M, (pleqb_no N). reflexivity.
        + intros q Ev _. fold tr'. rewrite Mks, pleqb_no; [reflexivity|]. intros ->. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate Ev.
        + change (OriginGhost.gn gh2) with (OriginGhost.gn gh1). lia.
      - exact Lw.
      - exact (away_olds Aw).
      - exact Vx.
      - exact Rx. }
    destruct k; try congruence; rewrite Ps; apply Df; try reflexivity;
      try exact (w_books _ _ _ _ _ _ W); exact Cb. Qed.

(* ====================== loads and stores through [%] ====================== *)
Theorem lsim_SRSet : forall r q, LSim (SRSet r q).
Proof. intros r q P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (raw_loc_ e r q (raw_base e r) s) as [[lc|] s1] eqn:L; [|discriminate H].
  destruct (@raw_loc_hsame _ _ _ _ _ _ _ L) as ((Oo & Ni & _ & Li & _) & _).
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|]; [|discriminate H].
  destruct (alive ob && negb (hits_ref (fst lc) (cells ob) (snd lc))); [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
  unfold mret in H. injection H as <- <-. cbn [atom OriginGhost.gstep].
  assert (Z : gtemps (nv g) g = g). { apply gtemps_nil. rewrite Nat.sub_diag. reflexivity. }
  rewrite Z. exists []. rewrite app_nil_r.
  split; [exact (proj1 (w_books _ _ _ _ _ _ W))|]. split; [exact Cb|]. split; [|exact Kp].
  apply (@rel_heap tr (vm g) (rslot g) gh e s s1); [apply sub_same; exact Oo|exact Li|rewrite Ni; apply le_n|exact Rl]. Qed.

Theorem lsim_SRTake : forall v k r q, LSim (SRTake v k r q).
Proof. intros v k r q P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  pose proof (@vc_vm g _ v Sub (or_introl eq_refl)) as Vc. set (cv := vc_ (vm g) v) in *.
  assert (Vk : vtk e v = Some k /\ k <> KR).
  { destruct Ty as (Oy & Iy & rty & E & _ & Bo & _). destruct (Bo (SRTake v k r q)) as [Wf _]; [left; reflexivity|]. cbn [wf_stmt] in Wf.
    destruct (tlookup (vars Iy) r) as [[| |[] s0]|]; try discriminate Wf. destruct (tlookup (vars Iy) v) as [[| |k' s1]|] eqn:Tv; try discriminate Wf.
    destruct (walk_path (TSt s0) q) as [[| |k0 s2]|]; try discriminate Wf.
    apply andb_prop in Wf as [Wf _]. apply andb_prop in Wf as [Wf Kk]. apply andb_prop in Wf as [_ Mk].
    unfold vtk. rewrite (te_vars E), Tv. cbn [tkind]. split; [destruct k, k'; try discriminate Kk; reflexivity|].
    intro E9. rewrite E9 in Mk. unfold managed in Mk. discriminate Mk. }
  destruct Vk as [Vk Nk].
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (raw_loc_ e r q (raw_base e r) s) as [[lc|] s0] eqn:L0; [|discriminate H].
  destruct (@raw_loc_hsame _ _ _ _ _ _ _ L0) as ((Oo & N0 & _ & Li0 & _) & _).
  unfold mbind at 1, getobj in H. destruct (alook (objt s0) (fst lc)) as [ob|] eqn:Ob; [|discriminate H].
  destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
  destruct (plook (cells ob) (snd lc)) as [[|k0 l lam0 f0]|] eqn:Pl; [unfold mabort in H; discriminate H| |unfold mabort in H; discriminate H].
  assert (Cv0 : cellv s lc = Some (VRef k0 l lam0 f0)). { unfold cellv. rewrite <- Oo, Ob, Al. exact Pl. }
  destruct (match k0 with KR => true | _ => false end); [unfold mabort in H; discriminate H|].
  unfold mbind at 1, getobj in H. destruct (alook (objt s0) (fst l)) as [ob2|]; [|discriminate H].
  unfold mbind at 1 in H.
  match type of H with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[[]|] s1] eqn:Sp; [|discriminate H] end.
  destruct (sub_set_prem _ _ Sp) as (Sb1 & L1 & N1).
  unfold mbind at 1, mget in H. unfold mbind at 1 in H.
  match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[[]|] s1v] eqn:Vv; [|discriminate H] end.
  assert (Sv : s1v = s1).
  { match type of Vv with context [if ?c then _ else _] => destruct c end; [unfold mret in Vv; injection Vv as <-; reflexivity|unfold mbind, set_prem, mabort in Vv; discriminate Vv]. }
  subst s1v.
  unfold mbind at 1 in H. destruct (bump_mng (fst l) s1) as [[[]|] s2] eqn:Bm; [|discriminate H].
  destruct (sub_mod _ _ _ Bm) as (Sb2 & L2 & N2). { intros o0 q0 y _ A B. auto. }
  unfold mbind at 1, freshM in H.
  match type of H with define _ _ _ ?st = _ => set (s3 := st) in * end.
  assert (M3 : objt s3 = objt s2 /\ litid s3 = litid s2 /\ nid s3 = nid s2) by (repeat split).
  destruct M3 as (M3o & M3l & M3n). destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  assert (Sb : sub_heap s s3) by exact (sub_trans (@sub_same s s0 Oo) (sub_trans Sb1 (sub_trans Sb2 (@sub_same s2 s3 M3o)))).
  assert (Li : litid s3 = litid s) by congruence. assert (Ni : nid s <= nid s3) by lia.
  cbn [atom OriginGhost.gstep]. rewrite L0, Cv0, Vk.
  assert (Cv : forall y, conv (Some k) (VRef k l y (FM (S (nm s2)))) = VRef k l y (FM (S (nm s2)))) by (intro y; destruct k; reflexivity).
  rewrite Cv.
  replace (match k with KR => emit g [EWrite (vloc_ (vc g v))]
             | KX | KN => def_new (add_lease g (S (nl s)) (tn (bks g))) v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)])
             | _ => def_new g v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]) end)
    with (match k with KX | KN => def_new (add_lease g (S (nl s)) (tn (bks g))) v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)])
             | _ => def_new g v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]) end) by (destruct k; try reflexivity; contradiction).
  replace (match k with KR => OriginGhost.setv v None gh | _ => let '(g1, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) [] (kx k) (clk s) OriginGhost.OW gh in
               let '(g2, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g1) (Some i) (Some k) (Some k) (Rule.V (HVar fr v) 0) (clk s) in OriginGhost.setv v t g2 end)
    with (let '(g1, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) [] (kx k) (clk s) OriginGhost.OW gh in
               let '(g2, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g1) (Some i) (Some k) (Some k) (Rule.V (HVar fr v) 0) (clk s) in OriginGhost.setv v t g2)
    by (destruct k; try reflexivity; contradiction).
  pose proof (rl_tab Rl) as Tb. pose proof (low_wk W Rn) as Lw.
  set (sig := Rule.V (HVar fr v) 0).
  destruct (OriginGhost.new_tok sig [] (kx k) (clk s) OriginGhost.OW gh) as [gh1 i] eqn:Nt.
  set (gh2 := OriginGhost.setl i (Rule.V (HVar fr v) 1) gh1).
  assert (Ps : OriginGhost.pass gh2 (Some i) (Some k) (Some k) sig (clk s) = (gh2, Some i)) by (apply nodec_pass; [exact Nk|destruct k; reflexivity]).
  set (ev_ := EWild (vloc_ cv) (tribe_of k) (eloc l)). set (tr' := tr ++ [ev_]).
  assert (Wn : among tr gh [] []) by (split; intros ? []).
  assert (Via : Trace.made tr' (length tr) = []) by (unfold tr', Trace.made, via, Trace.lc; rewrite nth_new; reflexivity).
  assert (Img : alook (TraceSem.torig (books_of tr')) (length tr) = Some (TraceSem.OW (length tr))).
  { unfold tr'. rewrite books_snoc. unfold ev_. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
  destruct (@made_at tr gh ev_ (vloc_ cv) (vobj cv, []) [] [] OriginGhost.OW k sig (clk s) gh1 i Tb Wn (runs_var _ _) Nk) as
    (Tb' & G & Hd & To & M & Mks & Mi & Ei & Gn & Gt).
  { exact Nt. } { reflexivity. } { unfold excl. rewrite nth_new. unfold ev_. destruct k; reflexivity. } { exact Via. } { reflexivity. } { reflexivity. }
  { intro Q. unfold image. rewrite Q. reflexivity. } { intros j Q. injection Q as <-. lia. }
  fold tr' in Tb', G, Hd, M, Mks, Mi.
  assert (Ot : Otok (litid s) tr' gh1).
  { apply (otok_new ev_ Tb Nt (og_tok (rl_org Rl))). left. fold tr'. split; [lia|]. unfold image. rewrite Mi. exact Img. }
  destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
  assert (Df : forall gx, books gx tr -> vm gx = vm g -> rslot gx = rslot g -> Bc gx tr ->
    exists l0, rev (evs (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)])))) = tr ++ l0 /\
      Bc (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]))) (tr ++ l0) /\
      Rel (tr ++ l0) (vm (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]))))
        (rslot (gtemps (nv g) (def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)])))) (OriginGhost.setv v (Some i) gh2)
        (env_set e v (VRef k l [] (FM (S (nm s2))))) s3 /\ Kept (tr ++ l0) (OriginGhost.setv v (Some i) gh2) K).
  { intros gx Bx Vx Rx Cx.
    assert (Df : def_new gx v k (Some k) (fun d => [EWild d (tribe_of k) (eloc l)]) = emit gx [ev_]).
    { unfold def_new. replace (kd_decays k k) with false by (destruct k; reflexivity). unfold vc. rewrite Vx, Vc. reflexivity. }
    rewrite Df. apply (@finish g (emit gx [ev_]) tr [ev_]).
    - exact (books_emit gx _ tr Bx).
    - exact (bc_emit [ev_] Bx Cx).
    - apply (@set_var2 tr [ev_] g gh gh2 e s s3 v cv _ (Some i) K Rl Kp Aw Lw); auto.
      + apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb'].
      + exact (w_objs_vm W).
      + exact (w_vm _ _ _ _ _ _ W).
      + intros q0 _ N. fold tr'. rewrite M, (pleqb_no N). reflexivity.
      + intros q0 Ev _. fold tr'. rewrite Mks, pleqb_no; [reflexivity|]. intros ->. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate Ev.
      + change (OriginGhost.gn gh2) with (OriginGhost.gn gh1). lia.
    - exact Lw.
    - exact (away_olds Aw).
    - exact Vx.
    - exact Rx. }
  rewrite Ps. destruct k; try contradiction; apply Df; try reflexivity; try exact (w_books _ _ _ _ _ _ W); exact Cb. Qed.

Theorem lsim_SRPut : forall r q w, LSim (SRPut r q w).
Proof. intros r q w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (raw_loc_ e r q (raw_base e r) s) as [[lc|] s1] eqn:L0; [|discriminate H].
  destruct (@raw_loc_hsame _ _ _ _ _ _ _ L0) as ((Oo & N0 & Gi & Li0 & Ot0) & _).
  unfold mbind at 1 in H. destruct (rdt e w (raw_tk e r q) s1) as [[[x1 e1]|] s2] eqn:Rd; [|discriminate H].
  destruct (rdt_spec_ _ _ _ _ Rd) as (sk & l & lam & f0 & Xv & Ex1 & Ee & Ob0 & _).
  assert (M0 : objt s2 = objt s1 /\ litid s2 = litid s1 /\ nid s2 = nid s1).
  { unfold rdt in Rd. rewrite Xv in Rd. unfold mbind, tick, add_use, mmod, mret in Rd.
    apply (f_equal snd) in Rd. cbn [snd] in Rd. rewrite <- Rd. repeat split. }
  destruct M0 as (Mo & Ml & Mn).
  (* the value that is stored is a managed reference of the stored type *)
  assert (Mg : exists k, sk = k /\ raw_tk e r q = Some k /\ k <> KR /\ x1 = VRef (kind_to sk (Some k)) l (match conv (Some k) (VRef sk l lam f0) with VRef _ _ a _ => a | VDead => [] end) f0 /\ kind_to sk (Some k) = k).
  { destruct Ty as (Oy & Iy & rty & E & _ & Bo & _). destruct (Bo (SRPut r q w)) as [Wf _]; [left; reflexivity|]. cbn [wf_stmt] in Wf.
    destruct (tlookup (vars Iy) r) as [[| |[] s0]|] eqn:Tr; try discriminate Wf.
    destruct (walk_path (TSt s0) q) as [[| |k s9]|] eqn:Wq; try discriminate Wf. apply andb_prop in Wf as [Mk Eq9]. pose proof (put_ty _ _ Eq9) as As.
    assert (Rk : raw_tk e r q = Some k) by (unfold raw_tk, raw_ty; rewrite (te_vars E), Tr, Wq; reflexivity).
    exists k. split.
    { pose proof (te_ev E _ _ (alook_In _ _ Xv)) as Kx. destruct (tlookup (vars Iy) w) as [t9|]; [|discriminate Eq9]. apply ty_eqb_eq in Eq9. subst t9.
      destruct Kx as (s4 & Q4 & _). injection Q4 as Q4 _. symmetry. exact Q4. } split; [exact Rk|]. assert (Nk : k <> KR) by (intro E9; rewrite E9 in Mk; unfold managed in Mk; discriminate Mk). split; [exact Nk|].
    destruct (asg_some _ _ As) as (a & b & Va & Wb & Ab). injection Wb as <-.
    destruct (rdt_typed E Rd) as (x & Hw & _ & Kx & Fx & _). cbn [fst] in Fx. rewrite Va in Kx. rewrite Rk in Fx.
    pose proof (conv_kinded Kx Ab) as Kc. cbn [tkind] in Kc. rewrite <- Fx in Kc.
    assert (x = VRef sk l lam f0) by congruence. subst x.
    assert (Q : kind_to sk (Some k) = k).
    { rewrite Fx in Kc. unfold conv in Kc. unfold kind_to. destruct (kd_decays sk k); [reflexivity|]. destruct Kc as (s4 & Q4 & _). injection Q4 as <- _. reflexivity. }
    split; [|exact Q]. rewrite Fx. unfold conv, kind_to. destruct (kd_decays sk k); reflexivity. }
  destruct Mg as (k & Sk & Rk & Nk & Fx & Kt). rewrite Kt in Fx. rewrite Rk in Rd, Ee. try rewrite Rk in Ex1.
  unfold mbind at 1, getobj in H. destruct (alook (objt s2) (fst lc)) as [ob|] eqn:Ob; [|discriminate H].
  unfold mbind at 1, mget in H.
  destruct (alive ob && typed_cell s2 lc (raw_ty e r q) && Trace.viewfree (snd lc)) eqn:Cn; [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
  apply andb_prop in Cn as [Cn _]. apply andb_prop in Cn as [Al _].
  unfold mbind at 1, freshM in H. unfold mbind in H. cbn [fst snd] in H. rewrite Fx in H.
  match type of H with context [store_cell ?i ?key ?y ?fm0 ?st] => destruct (store_cell i key y fm0 st) as [[[]|] s4] eqn:St; [|discriminate H]; set (s3 := st) in * end.
  unfold mret in H. injection H as <- <-.
  assert (M3 : objt s3 = objt s /\ litid s3 = litid s /\ nid s3 = nid s) by (cbn [s3 objt litid nid]; repeat split; congruence).
  destruct M3 as (M3o & M3l & M3n).
  set (val_ := VRef k l [] (FM (S (nm s2)))) in *.
  (* the cells after the store *)
  unfold store_cell, modobj in St. destruct (alook (objt s3) (fst lc)) as [ob3|] eqn:Ob3; [|discriminate St]. injection St as St.
  assert (O4 : objt s4 = aset (objt s) (fst lc) (mkObj (alive ob3) (pset (cells ob3) (snd lc) val_) (mngc ob3) (named ob3) (pset (sby ob3) (snd lc) (FM (S (nm s2)))))).
  { transitivity (aset (objt s3) (fst lc) (mkObj (alive ob3) (pset (cells ob3) (snd lc) val_) (mngc ob3) (named ob3) (pset (sby ob3) (snd lc) (FM (S (nm s2))))));
      [rewrite <- St; reflexivity|rewrite M3o; reflexivity]. }
  assert (L4 : litid s4 = litid s) by (rewrite <- St; cbn [litid]; exact M3l).
  assert (N4 : nid s4 = nid s) by (rewrite <- St; cbn [nid]; exact M3n).
  assert (Cells : forall o ob' q0 x, alook (objt s4) o = Some ob' -> alive ob' = true -> plook (cells ob') q0 = Some x ->
     (o = fst lc /\ peq (snd lc) q0 = true) \/
     ((o <> fst lc \/ peq (snd lc) q0 = false) /\ exists ob0, alook (objt s) o = Some ob0 /\ alive ob0 = true /\ plook (cells ob0) q0 = Some x)).
  { intros o ob' q0 x Ho Al' Hq. rewrite O4, alook_aset_ in Ho. destruct (Nat.eqb_spec (fst lc) o) as [<-|No].
    - injection Ho as <-. cbn [cells alive] in Hq, Al'. destruct (peq (snd lc) q0) eqn:Pq; [left; auto|]. right. split; [right; reflexivity|].
      exists ob3. rewrite <- M3o. split; [exact Ob3|]. split; [exact Al'|]. rewrite OriginInvPlaces.plook_pset_other in Hq by exact Pq. exact Hq.
    - right. split; [left; congruence|]. exists ob'. auto. }
  cbn [atom OriginGhost.gstep]. rewrite L0, Rk, Rd. cbn [fst snd]. rewrite Fx. cbn [vkind fst snd].
  assert (Tr : is_transfer sk (Some k) = kx k).
  { rewrite Sk. clear -Nk. destruct k; try contradiction; reflexivity. }
  unfold vkd. rewrite Xv, Tr.
  set (rd_ := ERead (vloc_ (vc g w))). set (g0 := emit g [rd_]).
  set (gw := if kx k then emit (emit g0 [EPut (eloc lc) (tribe_of k) (eloc l)]) [EWrite (vloc_ (vc g w))] else emit g0 [EPut (eloc lc) (tribe_of k) (eloc l)]).
  match goal with |- context [gtemps (nv g) ?X] => replace X with gw by (unfold gw; destruct k; try reflexivity; contradiction) end.
  unfold gw. clear gw.
  replace (match Some k with Some KR | None => gh | Some _ => let '(g1, i) := OriginGhost.new_tok (Rule.V HStat 2) [] (kx k) (clk s) OriginGhost.OW gh in
              OriginGhost.setco (fst lc) (snd lc) (OriginGhost.OW i) (OriginGhost.setc (fst lc) (snd lc) (Some i) (OriginGhost.setl i (Rule.V HStat 2) g1)) end)
    with (let '(g1, i) := OriginGhost.new_tok (Rule.V HStat 2) [] (kx k) (clk s) OriginGhost.OW gh in
              OriginGhost.setco (fst lc) (snd lc) (OriginGhost.OW i) (OriginGhost.setc (fst lc) (snd lc) (Some i) (OriginGhost.setl i (Rule.V HStat 2) g1)))
    by (destruct k; try reflexivity; contradiction).
  destruct (OriginGhost.new_tok (Rule.V HStat 2) [] (kx k) (clk s) OriginGhost.OW gh) as [gh1 i] eqn:Nt.
  set (gh3 := OriginGhost.setco (fst lc) (snd lc) (OriginGhost.OW i) (OriginGhost.setc (fst lc) (snd lc) (Some i) (OriginGhost.setl i (Rule.V HStat 2) gh1))).
  set (ev_ := EPut (eloc lc) (tribe_of k) (eloc l)).
  assert (Vars : forall q0 k0, In (q0,k0) K -> exists c0, q0 = (vobj c0, [])) by (intros q0 k0 I; destruct (Aw _ _ I) as (c0 & Q & _); eauto).
  destruct (rel_read (vloc_ (vc g w)) Rl Kp Vars) as (Rl0 & Kp0 & _). fold rd_ in Rl0, Kp0. set (tr0 := tr ++ [rd_]) in *.
  assert (B0 : books g0 tr0) by (apply books_emit; exact (w_books _ _ _ _ _ _ W)).
  assert (C0 : Bc g0 tr0) by (exact (bc_emit [rd_] (w_books _ _ _ _ _ _ W) Cb)).
  destruct (@raw_put tr0 gh e s s4 (tribe_of k) (eloc l) (kx k) (clk s) i gh1 lc K (vm g) (rslot g) Rl0 Kp0 Vars ltac:(destruct k; try reflexivity; contradiction) Nt Cells L4 ltac:(rewrite N4; apply le_n)) as [Rl1 Kp1].
  fold ev_ gh3 in Rl1, Kp1.
  pose proof (low_wk W Rn) as Lw.
  assert (B1 : books (emit g0 [ev_]) (tr0 ++ [ev_])) by (apply books_emit; exact B0).
  assert (C1 : Bc (emit g0 [ev_]) (tr0 ++ [ev_])) by (exact (bc_emit [ev_] B0 C0)).
  destruct (kx k) eqn:Kx.
  2:{ (* a copy: the source stays as it is *)
    assert (Q : e1 = e). { rewrite Ee, isX_transfer, Tr. reflexivity. }
    rewrite Q.
    unfold tr0 in B1, C1, Rl1, Kp1. rewrite <- app_assoc in B1, C1, Rl1, Kp1.
    apply (@finish g (emit g0 [ev_]) tr [rd_; ev_] gh3 e s4 K B1 C1 (conj Rl1 Kp1) Lw (away_olds Aw)); reflexivity. }
  (* a transfer: the source is emptied *)
  assert (Iv : In w (map fst (vm g))) by (apply (w_keys _ _ _ _ _ _ W); exact (key_alook _ _ _ Xv)).
  destruct (vc_in (vm g) w Iv) as [_ Vc]. set (cw := vc_ (vm g) w) in *.
  assert (Vg : vc g w = cw) by (unfold vc; rewrite Vc; reflexivity). rewrite Vg.
  assert (Q : e1 = env_set e w VDead). { rewrite Ee, isX_transfer, Tr. reflexivity. }
  rewrite Q.
  set (ev2 := EWrite (vloc_ cw)).
  pose proof (rl_tab Rl1) as Tb1. destruct (@write1 (tr0 ++ [ev_]) gh3 cw Tb1) as (Tb2 & G2 & M2 & Mk2). fold ev2 in Tb2, G2, M2, Mk2.
  assert (Rn2 : NoDup (map snd (vm g))) by exact (w_objs_vm W).
  assert (Nf2 : NoDup (map fst (vm g))) by exact (w_vm _ _ _ _ _ _ W).
  assert (Rl2 : Rel ((tr0 ++ [ev_]) ++ [ev2]) (vm g) (rslot g) gh3 (env_set e w VDead) s4).
  { apply (@rel_locals [w] (tr0 ++ [ev_]) [ev2] (vm g) (rslot g) gh3 gh3 e (env_set e w VDead) s4 s4 Rl1 Tb2 G2); auto.
    - intros q0 N. rewrite M2, pleqb_neq; [reflexivity|]. intro Q0. exact (N w cw (or_introl eq_refl) Vc (eq_sym Q0)).
    - apply (@origs_same (tr0 ++ [ev_]) [ev2] gh3 gh3 e (env_set e w VDead) s4 s4 Tb1 (le_n _) (rl_org Rl1)); auto.
      apply (@otok_app _ (tr0 ++ [ev_]) [ev2] gh3 gh3 Tb1 eq_refl eq_refl (og_tok (rl_org Rl1))).
    - intros ys c Ey Lc I. apply in_map_iff in I as ([u c0] & Eq & I). cbn [snd] in Eq. subst c0.
      pose proof (w_lt _ _ _ _ _ _ W) as Wl. destruct Rn as (_ & Fr_ & Ln). apply (Fr_ c).
      + specialize (Ln _ Ey). lia.
      + unfold objs. apply in_or_app. left. apply in_map_iff. exists (u,c). auto.
    - intros u N. cbn [env_set ev]. rewrite alook_aset_. destruct (Nat.eqb_spec w u) as [<-|]; [exfalso; apply N; left; reflexivity|auto].
    - intros u x y [<-|[]] Hu My. cbn [env_set ev] in Hu. rewrite alook_aset_, Nat.eqb_refl in Hu. injection Hu as <-. discriminate My. }
  assert (Kp2 : Kept ((tr0 ++ [ev_]) ++ [ev2]) gh3 K).
  { apply (@kept_grows (tr0 ++ [ev_]) gh3 _ gh3 K G2); [|exact Kp1]. intros q0 k0 I. rewrite M2, pleqb_neq; [reflexivity|].
    destruct (Aw _ _ I) as (c0 & -> & _ & No & _). intro Q0. apply vplace_inj in Q0. apply No. rewrite <- Q0.
    unfold objs. apply in_or_app. left. apply alook_some_in in Vc. apply in_map_iff. exists (w,cw). auto. }
  assert (B2 : books (emit (emit g0 [ev_]) [ev2]) (tr0 ++ [ev_; ev2])).
  { change (tr0 ++ [ev_; ev2]) with (tr0 ++ ([ev_] ++ [ev2])). rewrite app_assoc. apply books_emit. exact B1. }
  assert (C2 : Bc (emit (emit g0 [ev_]) [ev2]) (tr0 ++ [ev_; ev2])).
  { change (tr0 ++ [ev_; ev2]) with (tr0 ++ ([ev_] ++ [ev2])). rewrite app_assoc. exact (bc_emit [ev2] B1 C1). }
  rewrite <- app_assoc in Rl2, Kp2. unfold tr0 in B2, C2, Rl2, Kp2. rewrite <- app_assoc in B2, C2, Rl2, Kp2.
  apply (@finish g (emit (emit g0 [ev_]) [ev2]) tr [rd_; ev_; ev2] gh3 (env_set e w VDead) s4 K B2 C2 (conj Rl2 Kp2) Lw (away_olds Aw)); reflexivity. Qed.

(* ====================== after the way: the value of a cell goes into [v] ====================== *)
(** a copy or a transfer from a locus that is followed (through references too) *)
Lemma copy_sim : forall tr gh a d pa pd j (mv:bool), Tab tr gh -> runs_at tr a pa -> runs_at tr d pd -> holds tr gh pa (Some j) ->
  let e := if mv then EMove a d else ECopy a d in let tr' := tr ++ [e] in
  Tab tr' gh /\ Grows tr gh tr' gh /\ holds tr' gh pd (Some j) /\
  (forall q, look (tmem tr') q = if pleqb pd q then Some (mk tr j) else if mv && pleqb pa q then None else look (tmem tr) q) /\
  (forall q, pleqb pd q = false -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
  (forall L, Otok L tr gh -> Otok L tr' gh).
Proof. intros tr gh a d pa pd j mv Tb Ra Rd (k & E & Rk & Lk) e tr'. injection E as <-.
  pose proof (runs_here _ _ _ Ra) as Ha. pose proof (runs_here _ _ _ Rd) as Hd. unfold here in Ha, Hd. unfold tmem in Lk.
  assert (Nm : not_making e = true) by (unfold e; destruct mv; reflexivity).
  assert (Tb' : Tab tr' gh) by (apply tab_quiet with gh; [exact Nm|split; reflexivity|exact Tb]).
  assert (G : Grows tr gh tr' gh) by (unfold tr'; apply grows_of; [exact Tb|lia]).
  assert (M : forall q, look (tmem tr') q = if pleqb pd q then Some (mk tr j) else if mv && pleqb pa q then None else look (tmem tr) q).
  { intros q. unfold tmem, tr'. rewrite state_snoc. unfold e. destruct mv; cbn [exec1 sm andb].
    - rewrite look_put, Ha, Hd, Lk, look_del. reflexivity.
    - rewrite look_put, Ha, Hd, Lk. reflexivity. }
  split; [exact Tb'|]. split; [exact G|]. split.
  { exists j. split; [reflexivity|]. split; [exact Rk|]. rewrite M, pleqb_refl, (proj2 G j Rk). reflexivity. }
  split; [exact M|]. split.
  { intros q N. unfold tr'. rewrite books_snoc.
    assert (X : marks (book (books_of tr) e) = (plc (tst (books_of tr)) d, path_orig (books_of tr) d) :: marks (books_of tr))
      by (unfold e; destruct mv; reflexivity).
    rewrite X, mlook_cons, tst_books, Hd, N. reflexivity. }
  intros L O. apply (@otok_app L tr [e] gh gh Tb eq_refl eq_refl O). Qed.

(** what the ghost does with the token that was loaded: it arrives as it is, or decayed *)
Definition gdec (via_:list nat) (k:kd) (tk:option kd) (sig:node) (c:nat) (gh:OriginGhost.ghost) (t:option nat) : OriginGhost.ghost * option nat :=
  if OriginGhost.is_dec (Some k) tk
  then let '(g3, i) := OriginGhost.new_tok sig (match k with KX | KN => via_ | _ => [] end ++ OriginGhost.gtok gh t) (OriginGhost.xto tk) c (fun _ => OriginGhost.torig_of gh t) gh in (g3, Some i)
  else (gh, t).

(** the movement of a loaded value: from the holder [q2] at the end of the way (the cell, or the copy made at this load) into the cell of [v] *)
Lemma sound_of_stor : forall L tr gh j, Tab tr gh -> Otok L tr gh -> 1 <= j <= OriginGhost.gn gh -> wide tr (mk tr j) = true ->
  osound L tr gh (OriginGhost.torig_of gh (Some j)).
Proof. intros L tr gh j Tb O Rj St. destruct (sound_tok Tb O Rj) as [W|(_ & _ & N)]; [exact W|]. rewrite N in St. discriminate St. Qed.

Lemma move_loaded : forall tr gh g1 lc q2 ds2 j via_ k tk v cv c sig gh3 t3,
  Tab tr gh -> evl (Trace.st tr (length tr)) lc = Some (q2, ds2) -> holds tr gh q2 (Some j) -> within tr gh (via_ ++ [j]) lc ds2 ->
  vc g1 v = cv -> k <> KR -> (kx k = true \/ k = KM -> wide tr (mk tr j) = true) ->
  gdec via_ k tk sig c gh (Some j) = (gh3, t3) ->
  let tr' := tr ++ ld_evs g1 lc v k tk in
  Tab tr' gh3 /\ Grows tr gh tr' gh3 /\ tokonly gh gh3 /\
  (forall q, q <> (vobj cv, []) -> q <> (vobj (nv g1), []) -> (is_transfer k tk = true -> q <> q2) ->
       look (tmem tr') q = look (tmem tr) q) /\
  (forall q, Nat.even (fst q) = true -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
  (kind_to k tk <> KR -> holds tr' gh3 (vobj cv, []) t3) /\
  (forall L, Otok L tr gh -> Otok L tr' gh3).
Proof.
  intros tr gh g1 lc q2 ds2 j via_ k tk v cv c sig gh3 t3 Tb Ev Hd [[Vr Vd] Vb] Vc Nk Sx Gd tr'.
  pose proof Hd as (j0 & Q0 & Rj & Lj). injection Q0 as <-.
  assert (Rv : forall tr0 c0, runs_at tr0 (vloc_ c0) (vobj c0, [])) by (intros; exact (runs_var _ _)).
  assert (Odd : forall (q:Trace.place) x, Nat.even (fst q) = true -> pleqb (vobj x, []) q = false).
  { intros q x E. apply pleqb_no. intros ->. cbn [fst] in E. rewrite vobj_odd in E. discriminate E. }
  assert (Old : forall via0 ds0 tr0, (forall u, In u ds0 -> exists i, In i via0 /\ u = mk tr0 i) -> True) by auto.
  (* the new token of a decay, through the locus [lc'] *)
  assert (Dec : forall tr1 lc' qd ds1 via1 k' gh4 i, Tab tr1 gh -> evl (Trace.st tr1 (length tr1)) lc' = Some (qd, mk tr1 j :: ds1) ->
     look (tmem tr1) q2 = Some (mk tr1 j) \/ True -> within tr1 gh via1 lc' (mk tr1 j :: ds1) -> k' <> KR ->
     (kx k = true \/ k = KM) -> wide tr1 (mk tr1 j) = true ->
     OriginGhost.new_tok sig via1 (kx k') c (fun _ => OriginGhost.torig_of gh (Some j)) gh = (gh4, i) ->
     let tr2 := tr1 ++ [EMake (vloc_ cv) lc' (tribe_of k')] in
     Tab tr2 gh4 /\ Grows tr1 gh tr2 gh4 /\ holds tr2 gh4 (vobj cv, []) (Some i) /\ tokonly gh gh4 /\
     (forall q', look (tmem tr2) q' = if pleqb (vobj cv, []) q' then Some (mk tr2 i) else look (tmem tr1) q') /\
     (forall q', Nat.even (fst q') = true -> mlook (marks (books_of tr2)) q' = mlook (marks (books_of tr1)) q') /\
     (forall L, Otok L tr1 gh -> Otok L tr2 gh4)).
  { intros tr1 lc' qd ds1 via1 k' gh4 i Tb1 Ev1 _ Wn Nk' Kk St1 Nt tr2.
    assert (Po : Some (path_orig (books_of tr1) lc') = image tr1 (OriginGhost.torig_of gh (Some j))).
    { rewrite (orig_tok Tb1 Rj). unfold path_orig. rewrite tst_books, Ev1.
      assert (Tk : tok tr1 (mk tr1 j) = true) by (apply mk_in; rewrite (tb_n Tb1); exact Rj).
      pose proof (torig_tok tr1 (mk tr1 j) Tk) as N. destruct (alook (TraceSem.torig (books_of tr1)) (mk tr1 j)); [reflexivity|congruence]. }
    destruct (@make_sim tr1 gh (vloc_ cv) (vobj cv, []) lc' qd _ via1 _ k' sig c gh4 i Tb1 Ev1 Wn (orig_range Tb1 Rj) Po (Rv _ _) Nk' Nt)
      as (T2 & G2 & H2 & To2 & M2 & Mk2 & _ & O2). fold tr2 in T2, G2, H2, M2, Mk2, O2.
    split; [exact T2|]. split; [exact G2|]. split; [exact H2|]. split; [exact To2|]. split; [exact M2|]. split.
    { intros q' E. rewrite Mk2, Odd by exact E. reflexivity. }
    intros L O. apply (O2 L O). left. exact (sound_of_stor Tb1 O Rj St1). }
  assert (Raw : kind_to k tk = KR ->
     Tab tr' gh3 /\ Grows tr gh tr' gh3 /\ tokonly gh gh3 /\
     (forall q, q <> (vobj cv, []) -> q <> (vobj (nv g1), []) -> (is_transfer k tk = true -> q <> q2) -> look (tmem tr') q = look (tmem tr) q) /\
     (forall q, Nat.even (fst q) = true -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
     (kind_to k tk <> KR -> holds tr' gh3 (vobj cv, []) t3) /\ (forall L, Otok L tr gh -> Otok L tr' gh3)).
  { intro Kr.
    assert (Tk : tk = Some KR) by (unfold kind_to in Kr; destruct tk as [k'|]; [destruct (kd_decays k k') eqn:D; [congruence|contradiction]|contradiction]).
    assert (E : tr' = tr ++ [ERead lc; EWrite (vloc_ cv)]).
    { unfold tr', ld_evs, move_ev. rewrite Vc, Tk. destruct k; try reflexivity; congruence. }
    assert (Gq : gh3 = gh). { unfold gdec in Gd. rewrite Tk in Gd. destruct k; cbn in Gd; congruence. }
    destruct (raw_sim lc cv Tb) as (T2 & G2 & M2 & Mk2). rewrite Gq, E.
    split; [exact T2|]. split; [exact G2|]. split; [repeat split|]. split.
    { intros q N _ _. rewrite M2, (pleqb_no N). reflexivity. }
    split; [intros q _; apply Mk2|]. split; [contradiction|].
    intros L O. apply (@otok_app L tr _ gh gh Tb eq_refl eq_refl O). }
  (* the same token: a copy or a transfer *)
  assert (Same : forall mv:bool, ld_evs g1 lc v k tk = [if mv then EMove lc (vloc_ cv) else ECopy lc (vloc_ cv)] ->
     OriginGhost.is_dec (Some k) tk = false -> (mv = true -> is_transfer k tk = true) ->
     Tab tr' gh3 /\ Grows tr gh tr' gh3 /\ tokonly gh gh3 /\
     (forall q, q <> (vobj cv, []) -> q <> (vobj (nv g1), []) -> (is_transfer k tk = true -> q <> q2) -> look (tmem tr') q = look (tmem tr) q) /\
     (forall q, Nat.even (fst q) = true -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
     (kind_to k tk <> KR -> holds tr' gh3 (vobj cv, []) t3) /\ (forall L, Otok L tr gh -> Otok L tr' gh3)).
  { intros mv E Nd Mv. unfold gdec in Gd. rewrite Nd in Gd. injection Gd as <- <-.
    destruct (@copy_sim tr gh lc (vloc_ cv) q2 (vobj cv, []) j mv Tb (ex_intro _ ds2 Ev) (Rv _ _) Hd) as (T2 & G2 & H2 & M2 & Mk2 & O2).
    cbv zeta in T2, G2, H2, M2, Mk2, O2. unfold tr'. rewrite E.
    split; [exact T2|]. split; [exact G2|]. split; [repeat split|]. split.
    { intros q N _ N2. rewrite M2, (pleqb_no N). destruct mv; [|reflexivity]. rewrite (pleqb_no (N2 (Mv eq_refl))). reflexivity. }
    split; [intros q Eq; apply Mk2, Odd, Eq|]. split; [intros _; exact H2|exact O2]. }
  destruct (match kind_to k tk with KR => true | _ => false end) eqn:Kr.
  { apply Raw. destruct (kind_to k tk); try discriminate Kr; reflexivity. }
  (* an exclusive reference decays through the cell that holds it *)
  assert (DecX : forall k', kx k = true -> tk = Some k' -> OriginGhost.is_dec (Some k) (Some k') = true ->
     Tab tr' gh3 /\ Grows tr gh tr' gh3 /\ tokonly gh gh3 /\
     (forall q, q <> (vobj cv, []) -> q <> (vobj (nv g1), []) -> (is_transfer k tk = true -> q <> q2) -> look (tmem tr') q = look (tmem tr) q) /\
     (forall q, Nat.even (fst q) = true -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
     (kind_to k tk <> KR -> holds tr' gh3 (vobj cv, []) t3) /\ (forall L, Otok L tr gh -> Otok L tr' gh3)).
  { intros k' Kx Et Dk. unfold gdec in Gd. rewrite Et, Dk in Gd.
    replace (match k with KX | KN => via_ | _ => [] end) with via_ in Gd by (destruct k; reflexivity || discriminate Kx). cbn [OriginGhost.xto] in Gd.
    destruct (OriginGhost.new_tok sig (via_ ++ OriginGhost.gtok gh (Some j)) (kx k') c (fun _ => OriginGhost.torig_of gh (Some j)) gh) as [gh4 i] eqn:Nt.
    injection Gd as <- <-.
    pose proof (@evl_deref _ _ _ _ _ [] Ev Lj) as Ev1. cbn [fields map] in Ev1.
    destruct (Dec tr _ _ ds2 (via_ ++ [j]) k' gh4 i Tb Ev1 (or_intror I)) as (T2 & G2 & H2 & To2 & M2 & Mk2 & O2); auto.
    { split; [split; [exact Vr|]|].
      - intros u [<-|I]; [exists j; split; [apply in_app_iff; right; left; reflexivity|reflexivity]|exact (Vd u I)].
      - intros n u I. rewrite before_deref, <- surjective_pairing in I. exact (Vb n u I). }
    { intros ->. destruct k; discriminate Dk. }
    assert (E : tr' = tr ++ [EMake (vloc_ cv) (fst lc, snd lc ++ [Dr]) (tribe_of k')]).
    { unfold tr', ld_evs, move_ev. rewrite Vc, Et. destruct k; try discriminate Kx; destruct k'; try discriminate Dk; reflexivity. }
    rewrite E. split; [exact T2|]. split; [exact G2|]. split; [exact To2|]. split.
    { intros q N _ _. rewrite M2, (pleqb_no N). reflexivity. }
    split; [exact Mk2|]. split; [intros _; exact H2|exact O2]. }
  assert (Excl : kx k = true -> forall k', tk = k' ->
     Tab tr' gh3 /\ Grows tr gh tr' gh3 /\ tokonly gh gh3 /\
     (forall q, q <> (vobj cv, []) -> q <> (vobj (nv g1), []) -> (is_transfer k tk = true -> q <> q2) -> look (tmem tr') q = look (tmem tr) q) /\
     (forall q, Nat.even (fst q) = true -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
     (kind_to k tk <> KR -> holds tr' gh3 (vobj cv, []) t3) /\ (forall L, Otok L tr gh -> Otok L tr' gh3)).
  { intros Kx k' Et. destruct (OriginGhost.is_dec (Some k) tk) eqn:Dk.
    - destruct tk as [k9|]; [|destruct k; discriminate Dk]. exact (DecX k9 Kx eq_refl Dk).
    - apply (Same true); [|reflexivity|].
      + unfold ld_evs, move_ev. rewrite Vc. clear -Kx Dk Kr. destruct k; try discriminate Kx; destruct tk as [[]|]; try discriminate Dk; try discriminate Kr; reflexivity.
      + intros _. clear -Kx Dk Kr. destruct k; try discriminate Kx; destruct tk as [[]|]; try discriminate Dk; try discriminate Kr; reflexivity. }
  destruct k; try congruence; try exact (Excl eq_refl _ eq_refl).
  - (* a [&mut] *)
    destruct tk as [[| | | |]|]; try discriminate Kr.
    + apply (Same false); [unfold ld_evs, move_ev; rewrite Vc; reflexivity|reflexivity|discriminate].
    + apply (Same false); [unfold ld_evs, move_ev; rewrite Vc; reflexivity|reflexivity|discriminate].
    + (* to [&]: copied into a binding of its own, and decayed there *)
      unfold gdec in Gd. cbn [OriginGhost.is_dec OriginGhost.xto app] in Gd.
      destruct (OriginGhost.new_tok sig (OriginGhost.gtok gh (Some j)) (kx KS) c (fun _ => OriginGhost.torig_of gh (Some j)) gh) as [gh4 i] eqn:Nt.
      injection Gd as <- <-.
      set (c0 := nv g1).
      destruct (@copy_sim tr gh lc (vloc_ c0) q2 (vobj c0, []) j false Tb (ex_intro _ ds2 Ev) (Rv _ _) Hd) as (T1 & G1 & H1 & M1 & Mk1 & O1).
      cbv zeta in T1, G1, H1, M1, Mk1, O1. set (tr1 := tr ++ [ECopy lc (vloc_ c0)]) in *.
      pose proof H1 as (j1 & Q1 & _ & L1). injection Q1 as <-.
      assert (Ev0 : evl (Trace.st tr1 (length tr1)) (vloc_ c0) = Some ((vobj c0, []), [])) by reflexivity.
      pose proof (@evl_deref _ _ _ _ _ [] Ev0 L1) as Ev1. cbn [fields map fst snd vloc_ app] in Ev1.
      destruct (Dec tr1 _ _ [] [j] KS gh4 i T1 Ev1 (or_intror I)) as (T2 & G2 & H2 & To2 & M2 & Mk2 & O2); auto.
      { apply within_off; [apply on_own_dr|]. split; [intros i0 [<-|[]]; exact Rj|]. intros u [<-|[]]. exists j. split; [left; reflexivity|reflexivity]. }
      { discriminate. }
      { rewrite (proj2 G1 j Rj). unfold tr1. rewrite wide_app; [apply Sx; auto|]. exact (proj1 (mem_tok _ _ _ _ Lj)). }
      assert (E : tr' = tr1 ++ [EMake (vloc_ cv) (vobj c0, [Dr]) TS]).
      { unfold tr', ld_evs, move_ev, tr1. rewrite Vc, <- app_assoc. reflexivity. }
      rewrite E. split; [exact T2|]. split.
      { destruct G1 as [A1 B1_], G2 as [A2 B2]. split; [lia|]. intros k0 Rk0. rewrite B2 by lia. apply B1_, Rk0. }
      split; [exact To2|]. split.
      { intros q N N1 _. rewrite M2, (pleqb_no N), M1, (pleqb_no N1). reflexivity. }
      split; [intros q Eq; rewrite Mk2 by exact Eq; apply Mk1, Odd, Eq|]. split; [intros _; exact H2|].
      intros L O. exact (O2 L (O1 L O)).
    + apply (Same false); [unfold ld_evs, move_ev; rewrite Vc; reflexivity|reflexivity|discriminate].
    + apply (Same false); [unfold ld_evs, move_ev; rewrite Vc; reflexivity|reflexivity|discriminate].
  - (* a [&] *)
    destruct tk as [[| | | |]|]; try discriminate Kr;
      (apply (Same false); [unfold ld_evs, move_ev; rewrite Vc; reflexivity|reflexivity|discriminate]). Qed.

(* ====================== SGld ====================== *)
Lemma gdec_pass : forall via_ k tk sig c gh t, kx k = false -> gdec via_ k tk sig c gh t = OriginGhost.pass gh t (Some k) tk sig c.
Proof. intros via_ k tk sig c gh t N. unfold gdec, OriginGhost.pass. destruct (OriginGhost.is_dec (Some k) tk); [|reflexivity]. destruct k; try discriminate N; reflexivity. Qed.
(** the trace's ghost after the value has moved: the same names, the events so far *)
Lemma loaded_ghost : forall g2 lc2 v k tk tr, books g2 tr -> Bc g2 tr ->
  let g3 := load_ev g2 lc2 v k tk in books g3 (tr ++ ld_evs g2 lc2 v k tk) /\ Bc g3 (tr ++ ld_evs g2 lc2 v k tk) /\
  vm g3 = vm g2 /\ rslot g3 = rslot g2.
Proof. intros g2 lc2 v k tk tr B C g3. unfold g3. rewrite load_ev_eq.
  assert (L : books (ld_g g2 k tk) tr /\ Bc (ld_g g2 k tk) tr /\ vm (ld_g g2 k tk) = vm g2 /\ rslot (ld_g g2 k tk) = rslot g2).
  { unfold ld_g. destruct k, tk as [[]|]; repeat split; try apply B; apply C. }
  destruct L as (B1 & C1 & V & R). split; [exact (books_emit _ _ _ B1)|]. split; [exact (bc_emit _ B1 C1)|]. split; [exact V|exact R]. Qed.

(** the value of the cell ([o],[q]) has been loaded ([j], at [q2]); it moves into [v], and the run is left with [s'] *)
Lemma into_var : forall g g2 lc2 tr gh e s s' K v cv q2 ds2 j via_ k tk sig c gh3 t3 y o ob q x0,
  books g2 tr -> Bc g2 tr -> vm g2 = vm g -> rslot g2 = rslot g -> nv g <= nv g2 ->
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K -> Low g e -> alook (vm g) v = Some cv ->
  NoDup (map snd (vm g)) -> NoDup (map fst (vm g)) -> Slots g e ->
  evl (Trace.st tr (length tr)) lc2 = Some (q2, ds2) -> holds tr gh q2 (Some j) -> within tr gh (via_ ++ [j]) lc2 ds2 ->
  k <> KR -> (kx k = true \/ k = KM -> wide tr (mk tr j) = true) ->
  gdec via_ k tk sig c gh (Some j) = (gh3, t3) ->
  (q2 = (oobj o, q) \/ exists c0, q2 = own_p c0 /\ nv g <= c0) ->
  alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x0 ->
  (is_transfer k tk = true -> ~ held_at g s' (oobj o, q)) ->
  sub_heap s s' -> litid s' = litid s -> nid s <= nid s' ->
  (forall z, OriginGhost.managedv y = Some z -> kind_to k tk <> KR) ->
  forall gw, vm gw = vm (load_ev g2 lc2 v k tk) -> rslot gw = rslot (load_ev g2 lc2 v k tk) ->
    books gw (tr ++ ld_evs g2 lc2 v k tk) -> Bc gw (tr ++ ld_evs g2 lc2 v k tk) ->
  exists l, rev (evs (gtemps (nv g) gw)) = tr ++ l /\ Bc (gtemps (nv g) gw) (tr ++ l) /\
    Rel (tr ++ l) (vm (gtemps (nv g) gw)) (rslot (gtemps (nv g) gw)) (OriginGhost.setv v t3 gh3) (env_set e v y) s' /\
    Kept (tr ++ l) (OriginGhost.setv v t3 gh3) K.
Proof.
  intros g g2 lc2 tr gh e s s' K v cv q2 ds2 j via_ k tk sig c gh3 t3 y o ob q x0 B C V2 R2 N2 Rl Kp Aw Lw Vc Ns Nf Rn Ev Hd Wn Nk Sx Gd Q2 Ho Al Hq Gone Sb Li Ni My gw Vw Rw Bw Cw.
  assert (Vg : vc g2 v = cv) by (unfold vc; rewrite V2, Vc; reflexivity).
  destruct (@move_loaded tr gh g2 lc2 q2 ds2 j via_ k tk v cv c sig gh3 t3 (rl_tab Rl) Ev Hd Wn Vg Nk Sx Gd) as (Tb & G & To & Mem & Mk & New & Ot).
  set (l := ld_evs g2 lc2 v k tk) in *. destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
  destruct (loaded_ghost lc2 v k tk B C) as (_ & _ & V3 & R3).
  apply (@finish g gw tr l (OriginGhost.setv v t3 gh3) (env_set e v y) s' K Bw Cw).
  - apply (@set_var2 tr l g gh gh3 e s s' v cv y t3 K Rl Kp Aw Lw Tb G Vc Ns Nf Rn); auto.
    + intros q0 Ha N. apply Mem; [exact N| |].
      * intros ->. destruct Ha as [(c1 & E & L1)|(o1 & ob1 & p1 & x1 & _ & _ & _ & E)].
        -- apply vplace_inj in E. lia.
        -- injection E as E _. unfold oobj, vobj in E. lia.
      * intros Kx E. destruct Q2 as [Q2|(c0 & Q2 & L0)].
        -- apply (Gone Kx). rewrite <- Q2, <- E. exact Ha.
        -- rewrite Q2 in E. subst q0. destruct Ha as [(c1 & E & L1)|(o1 & ob1 & p1 & x1 & _ & _ & _ & E)].
           ++ discriminate E.
           ++ injection E as E _. unfold oobj, vobj in E. lia.
    + exact (Ot _ (og_tok (rl_org Rl))).
    + apply G.
    + intros z Mz. exact (New (My z Mz)).
  - exact Lw.
  - exact (away_olds Aw).
  - rewrite Vw, V3. exact V2.
  - rewrite Rw, R3. exact R2. Qed.

Lemma cell_tribe : forall tr H q k l lam f y, Rep tr H -> In (q, VRef k l lam f) H -> k <> KR -> look (tmem tr) q = Some y ->
  tribe_ok tr k y = true.
Proof. intros tr H q k l lam f y R I N L. destruct (val_at _ _ _ _ _ _ (R _ I) N) as (t & Lt & _ & T & _).
  change (mem_of tr) with (tmem tr) in Lt. assert (t = y) by congruence. subst t. exact T. Qed.
Lemma tribe_stor : forall tr k y, kx k = true \/ k = KM -> tribe_ok tr k y = true -> wide tr y = true.
Proof. intros tr k y [K| ->] T; unfold tribe_ok in T; [apply excl_wide; destruct k; try discriminate K; apply andb_prop in T as [T _]; exact T|].
  apply stor_wide. apply andb_prop in T as [T1 T2]. first [exact T1|exact T2]. Qed.

(** [SGld] is not among [targets]: the walk says where its variable is *)
Definition LSim_at (v:nat) (x:stmt) : Prop := forall P f fr R e s e' s' g gh tr O K,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  exec_s P (S f) x e s = (Some e', s') -> Typ P x e s g -> In v (map fst (vm g)) ->
  let g' := gtemps (nv g) (atom x e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g') (rslot g') (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.

Theorem lsim_SGld : forall v, LSim_at v (SGld v).
Proof. intros v P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Iv.
  destruct (vc_in (vm g) v Iv) as [_ Vc]. set (cv := vc_ (vm g) v) in *.
  destruct Ty as (Oy & Iy & rty & E & Hh & Bo & _).
  cbn [exec_s] in H. unfold mbind, mget, getobj in H. destruct (alook (objt s) (gid s)) as [ob|] eqn:Ho; [|discriminate H].
  destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold deadderef in H; discriminate H].
  destruct (plook (cells ob) []) as [c0|] eqn:Hq; [|discriminate H]. destruct c0 as [|k l lam f0]; [discriminate H|].
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  assert (Kc : k = KM).
  { destruct (th_cell Hh Ho (plook_in _ _ _ Hq)) as (T & OT & Kd). rewrite (th_gid Hh) in OT. injection OT as <-.
    destruct Kd as (s0 & Q & _). cbn in Q. injection Q as <- _. reflexivity. }
  assert (Gl : gid s <> litid s).
  { intro Q. pose proof (th_gid Hh) as A. pose proof (th_lit Hh) as B. rewrite Q, B in A. discriminate A. }
  set (x0 := VRef k (l) lam f0) in *.
  assert (Cv : cellv s (gid s, []) = Some x0) by (unfold cellv; cbn [fst snd]; rewrite Ho, Al; exact Hq).
  assert (Nk : k <> KR) by (rewrite Kc; discriminate).
  assert (Mx : OriginGhost.managedv x0 = Some l) by (unfold x0; rewrite Kc; reflexivity).
  pose proof (wc_fr _ _ _ _ _ W) as F. set (O' := h_hidden (decl e) (vstack g) ++ O) in *.
  pose proof (low_wk W Rn) as Lw.
  assert (HC : cells_held s (Hall e g s O')) by (apply fr_cells; reflexivity).
  assert (Ic : In (eloc (gid s, []), x0) (Hall e g s O')) by exact (HC _ _ Cv).
  destruct (val_at _ _ _ _ _ _ (fr_rep _ _ _ _ _ _ F _ Ic) Nk) as (y & Ly & _ & Ty_ & _).
  change (mem_of tr) with (tmem tr) in Ly. change (eloc (gid s, [])) with (oobj (gid s), @nil nat) in Ly.
  assert (Sy : wide tr y = true) by (apply (@tribe_stor tr k); [right; exact Kc|exact Ty_]).
  cbn [atom OriginGhost.gstep]. rewrite Cv. change (vm g) with (vm g) in *.
  destruct (tload g (oobj (gid s), [])) as [g2 lc2] eqn:Tl.
  destruct (OriginGhost.load_cell gh (OriginGhost.ON (gid s)) false (gid s) [] (clk s)) as [gh2 t] eqn:Ld.
  assert (Ev0 : evl (Trace.st tr (length tr)) (oobj (gid s), []) = Some ((oobj (gid s), []), [])) by reflexivity.
  destruct (@load_sim g tr gh e s K (oobj (gid s), []) (gid s) [] ob x0 l (OriginGhost.ON (gid s)) [] [] (clk s) g2 lc2 gh2 t []
              (w_books _ _ _ _ _ _ W) Cb Rl Kp Lw (away_olds Aw) Ho Al Hq Mx Ev0 eq_refl (or_introl Gl))
    as (tr1 & j & q2 & ds2 & St & -> & Rj & E2 & L2 & In2 & Q2 & Sj & _).
  { intro Q. contradiction. } { apply within_off; [apply on_own_nil|split; intros ? []]. } { exact Tl. } { exact Ld. } { intros o' q'. split; intros []. }
  pose proof (st_same St) as (V2 & _ & R2 & N2).
  set (tk := vtk e v). set (sig := Rule.V (HVar fr v) 0).
  cbn [app] in In2.
  rewrite ?Ho, ?Hq. change (vkind x0) with (Some k). fold tk sig.
  rewrite <- (@gdec_pass [] k tk sig (clk s) gh2 (Some j)) by (rewrite Kc; reflexivity).
  destruct (gdec [] k tk sig (clk s) gh2 (Some j)) as [gh3 t3] eqn:Gd.
  assert (Hj : holds (tr ++ tr1) gh2 q2 (Some j)) by (exists j; auto).
  destruct (@into_var g g2 lc2 (tr ++ tr1) gh2 e s s K v cv q2 ds2 j [] k tk sig (clk s) gh3 t3 (conv tk x0) (gid s) ob [] x0
              (st_books St) (st_bc St) V2 R2 N2 (st_rel St) (st_kept St) Aw Lw Vc (w_objs_vm W) (w_vm _ _ _ _ _ _ W) Rn E2 Hj In2 Nk)
    with (gw := load_ev g2 lc2 v k tk) as (l1 & A1 & A2 & A3 & A4).
  - intros _. rewrite (Sj _ Ly). exact Sy.
  - exact Gd.
  - destruct Q2 as [Q2|(c0 & Q2 & A & _)]; [left; exact Q2|right; eauto].
  - exact Ho.
  - exact Al.
  - exact Hq.
  - intros Kx. rewrite Kc in Kx. discriminate Kx.
  - apply sub_same. reflexivity.
  - reflexivity.
  - apply le_n.
  - intros z Mz. unfold x0 in Mz. apply conv_managed_iff in Mz. apply Mz.
  - reflexivity.
  - reflexivity.
  - exact (proj1 (loaded_ghost lc2 v k tk (st_books St) (st_bc St))).
  - exact (proj1 (proj2 (loaded_ghost lc2 v k tk (st_books St) (st_bc St)))).
  - rewrite <- app_assoc in A1, A2, A3, A4. eexists. split; [exact A1|]. split; [exact A2|]. split; [exact A3|exact A4]. Qed.

(* ====================== SLoad ====================== *)
Lemma plook_pdel_same : forall (A:Type) (l:list (fpath*A)) k y, NoDup (map fst l) -> plook (pdel l k) k = Some y -> False.
Proof. intros A l k y N H. apply plook_in in H. destruct (in_pdel _ _ _ _ N H) as [Q _]. exact (Q eq_refl). Qed.
Lemma conv_vref : forall tk k l lam f, exists lam', conv tk (VRef k l lam f) = VRef (kind_to k tk) l lam' f.
Proof. intros [k'|] k l lam f; unfold conv, kind_to; [destruct (kd_decays k k')|]; eauto. Qed.

Theorem lsim_SLoad : forall v pl, LSim (SLoad v pl).
Proof. intros v pl P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub.
  pose proof (@vc_vm g _ v Sub (or_introl eq_refl)) as Vc. set (cv := vc_ (vm g) v) in *.
  assert (Lx : lit_noX s) by (destruct Ty as (Oy & Iy & rty & _ & Ty_ & _); exact (lit_noX_ty Ty_)).
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s1] eqn:Rs; [|discriminate H].
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|] eqn:Ho; [|discriminate H].
  destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold deadderef in H; discriminate H].
  destruct (plook (cells ob) (snd (fst (fst r)))) as [c0|] eqn:Hq; [|discriminate H]. destruct c0 as [|k l lam f0]; [discriminate H|].
  set (x0 := VRef k l lam f0) in *. set (o := fst (fst (fst r))) in *. set (q := snd (fst (fst r))) in *.
  unfold mbind at 1, tick in H. cbv beta iota zeta in H.
  pose proof (wc_fr _ _ _ _ _ W) as F. set (O' := h_hidden (decl e) (vstack g) ++ O) in *.
  pose proof Rs as Rs0. unfold res, mbind in Rs0. destruct (elems_pl pl s) as [[pl'|] s2] eqn:El; [|discriminate Rs0].
  pose proof (elems_mem _ _ _ _ El) as M2. pose proof M2 as (Mo & _).
  assert (HC : cells_held s2 (Hall e g s O')) by (apply fr_cells; exact Mo).
  pose proof (low_wk W Rn) as Lw.
  destruct (@way_sim e pl' g s2 r s1 tr gh K (Hall e g s O') Rs0 (fr_books _ _ _ _ _ _ F) Cb (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F)
              (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) HC (rel_mem M2 Rl) Kp Lw (away_olds Aw)
              (@lit_noX_same s s2 Mo (proj1 (proj2 (proj2 (proj2 M2)))) Lx))
    as (g1 & lc0 & orig & tr1 & ds & gh1 & wo & [via_ vis_] & T & Wy & St & G1 & R1 & E1 & Vi1 & In1 & Po & Wo1n & Wor); cbn [fst snd] in Vi1, In1.
  assert (Tp : tplace e g pl s = (g1, lc0, Some (fst (fst r), orig), s2)) by (unfold tplace, chosen; rewrite El; exact T).
  assert (Mso : same_mem s s1) by exact (sm_trans _ _ _ M2 (res_old_mem _ _ _ _ _ Rs0)).
  pose proof Mso as (So & _ & _ & Sl & _ & Sn & _).
  assert (Ho0 : alook (objt s) o = Some ob) by (rewrite <- So; exact Ho).

  assert (Cv : cellv s2 (fst (fst r)) = Some x0) by (unfold cellv; fold o q; rewrite Mo, Ho0, Al; exact Hq).
  assert (Loc : OriginGhost.locate e pl' s2 = Some (o, q)).
  { unfold OriginGhost.locate. rewrite Rs0. unfold o, q. destruct r as [[[a b] c] d]. reflexivity. }
  assert (Ck : match alook (objt s2) o with Some ob0 => match plook (cells ob0) q with Some x => vkind x | None => None end | None => None end = Some k).
  { rewrite Mo, Ho0, Hq. reflexivity. }
  pose proof (st_same St) as Sf. pose proof Sf as (V1 & _ & Rs1 & N1).
  pose proof (st_books St) as B1. pose proof (st_bc St) as C1.
  assert (Rl1 : Rel (tr ++ tr1) (vm g) (rslot g) gh1 e s) by exact (rel_mem_back M2 (st_rel St)).
  set (tk := vtk e v). set (sig := Rule.V (HVar fr v) 0).
  cbn [atom OriginGhost.gstep]. rewrite Tp, El, Wy, Loc. cbv zeta. rewrite Ck, Cv. fold tk sig.
  assert (Ic : In (eloc (fst (fst r)), x0) (Hall e g s O')) by (apply HC; unfold cellv; fold o q; rewrite Mo, Ho0, Al; exact Hq).
  change (eloc (fst (fst r))) with (oobj o, q) in Ic.
  (* the state of the run after the load *)
  assert (Fin : exists cell' s4, define e v cell' s4 = (Some e', s') /\
       (match conv tk x0 with
        | VRef k0 cl lm cf =>
            if xfer tk x0 then _ <- del_cell o q ;; _ <- add_write (S (clk s1)) (fst (fst r)) (snd (fst r)) (snd r) ;; mret (VRef k0 cl lm cf)
            else mret (VRef k0 cl (if isX x0 && match k0 with KR => false | _ => true end then lm ++ snd (fst r) else lm) cf)
        | VDead => mret VDead end) {| clk := S (clk s1); objt := objt s1; nid := nid s1; gid := gid s1; litid := litid s1; leases := leases s1; nl := nl s1;
            Sem.uses := Sem.uses s1; Sem.writes := Sem.writes s1; dang := dang s1; prem := prem s1; Sem.ch := Sem.ch s1; nm := nm s1; dangx := dangx s1; otys := otys s1 |}
       = (Some cell', s4)).
  { unfold mbind at 1 in H.
    match type of H with context [match ?m ?st with _ => _ end] => destruct (m st) as [[cell'|] s4] eqn:Mc; [|discriminate H] end.
    exists cell', s4. split; [exact H|exact Mc]. }
  clear H. destruct Fin as (cell' & s4 & Df & Mc). destruct (define_spec _ _ _ _ _ _ Df) as [-> ->]. clear Df. fold tk.
  destruct (conv_vref tk k l lam f0) as (lam2 & Cx). fold x0 in Cx. rewrite Cx in Mc. change (xfer tk x0) with (xfer tk (VRef k l lam f0)) in Mc. rewrite isX_transfer in Mc.
  assert (Eff : sub_heap s s4 /\ litid s4 = litid s /\ nid s4 = nid s /\
             (is_transfer k tk = true -> ~ held_at g s4 (oobj o, q)) /\
             (forall z, OriginGhost.managedv (conv tk cell') = Some z -> k <> KR /\ kind_to k tk <> KR)).
  { assert (Mg : forall lm z, OriginGhost.managedv (conv tk (VRef (kind_to k tk) l lm f0)) = Some z -> k <> KR /\ kind_to k tk <> KR).
    { intros lm z Mz. apply conv_managed_iff in Mz as [A B].
      assert (N : kind_to k tk <> KR) by exact A. split; [|exact N]. intros ->. apply N. unfold kind_to. destruct tk as [[]|]; reflexivity. }
    destruct (is_transfer k tk) eqn:Kx.
    -   unfold mbind at 1 in Mc. unfold del_cell at 1 in Mc.
      match type of Mc with context [modobj ?i ?gg ?st] => destruct (modobj i gg st) as [[[]|] s5] eqn:Md; [|discriminate Mc] end.
      unfold mbind, add_write, mmod, mret in Mc. cbv beta iota in Mc. injection Mc as <- <-.
      assert (Nd : NoDup (map fst (cells ob))) by exact (proj2 (w_heap _ _ _ _ _ _ W) _ _ (alook_In _ _ Ho0)).
      destruct (sub_mod _ _ _ Md) as (Sb & L5 & N5).
      { intros ob1 q1 y Hob1 A B. cbn [objt] in Hob1. cbn [alive cells] in A, B. split; [exact A|]. assert (ob1 = ob) by congruence. subst ob1.
        exact (OriginInvPlaces.pdel_look _ _ _ Nd B). }
      cbn [litid nid] in L5, N5.
      split. { intros o1 ob1 q1 y Ho1 A1 P1. cbn [objt] in Ho1. destruct (Sb _ _ _ _ Ho1 A1 P1) as (ob2 & H2 & A2 & P2). cbn [objt] in H2. rewrite So in H2. eauto. }
      split; [cbn [litid]; congruence|]. split; [cbn [nid]; congruence|]. split.
      + intros _ [(c1 & E & _)|(o1 & ob1 & p1 & y & Ho1 & A1 & P1 & E)]; [injection E as E _; unfold oobj, vobj in E; lia|].
        injection E as Eo <-. assert (o1 = o) by (unfold oobj in Eo; lia). subst o1. cbn [objt] in Ho1.
        unfold modobj in Md. cbn [objt] in Md. rewrite Ho in Md. injection Md as <-. cbn [objt] in Ho1. rewrite alook_aset_, Nat.eqb_refl in Ho1.
        injection Ho1 as <-. cbn [cells] in P1. exact (plook_pdel_same _ _ Nd P1).
      + intros z Mz. exact (Mg _ _ Mz).
    - unfold mret in Mc. injection Mc as <- <-.
      split; [apply sub_same; cbn [objt]; exact So|]. split; [cbn [litid]; exact Sl|]. split; [cbn [nid]; exact Sn|]. split.
      + discriminate.
      + intros z Mz. exact (Mg _ _ Mz). }
  destruct Eff as (Sb & Li & Ni & Gone & My).
  change (fst (via_,vis_)) with via_. change (snd (via_,vis_)) with vis_.
  (* the two ghosts after the way *)
  assert (Nvg : nv g <= nv g1) by exact N1.
  assert (Ly : forall z, look (tmem (tr ++ tr1)) (oobj o, q) = Some z -> k <> KR -> tribe_ok (tr ++ tr1) k z = true).
  { intros z Lz Nk. exact (@cell_tribe _ _ _ _ _ _ _ _ R1 Ic Nk Lz). }
  destruct (match k with KR => true | _ => false end) eqn:Kr.
  - (* a `%` cell *)
    assert (k = KR) as Ek by (destruct k; try discriminate Kr; reflexivity).
    assert (None_ : look (tmem (tr ++ tr1)) (oobj o, q) = None).
    { pose proof (R1 _ Ic) as V. unfold val_ok, x0 in V. rewrite Ek in V. cbn [fst snd] in V.
      unfold tmem. destruct (look (sm (Trace.st (tr ++ tr1) (length (tr ++ tr1)))) (oobj o, q)); [discriminate V|reflexivity]. }
    assert (Tl : tload g1 lc0 = (g1, lc0)).
    { apply (@tload_none g1 lc0 (tr ++ tr1) (oobj o, q) B1); [exists ds; exact E1|exact None_]. }
    rewrite Tl. unfold x0. rewrite Ek.
    assert (Le : load_ev g1 lc0 v KR tk = emit g1 [ERead lc0; EWrite (vloc_ cv)]).
    { assert (Vg : vc g1 v = cv) by (unfold vc; rewrite V1, Vc; reflexivity). rewrite load_ev_eq. unfold ld_g, ld_evs, move_ev. rewrite Vg.
      destruct tk as [[]|]; reflexivity. }
    rewrite Le.
    destruct (raw_sim lc0 cv (rl_tab Rl1)) as (Tb2 & G2 & Mem & Mk).
    apply (@finish g (emit g1 [ERead lc0; EWrite (vloc_ cv)]) tr (tr1 ++ [ERead lc0; EWrite (vloc_ cv)]) (OriginGhost.setv v None gh1) (env_set e v (conv tk cell')) s4 K).
    + rewrite app_assoc. exact (books_emit _ _ _ B1).
    + rewrite app_assoc. exact (bc_emit _ B1 C1).
    + rewrite app_assoc. apply (@set_var2 (tr ++ tr1) [ERead lc0; EWrite (vloc_ cv)] g gh1 gh1 e s s4 v cv (conv tk cell') None K Rl1 (st_kept St) Aw Lw Tb2 G2 Vc
                (w_objs_vm W) (w_vm _ _ _ _ _ _ W) Rn); auto.
      * intros q0 _ N. rewrite Mem, (pleqb_no N). reflexivity.
      * lia.
      * exact (@otok_app _ (tr ++ tr1) _ gh1 gh1 (rl_tab Rl1) eq_refl eq_refl (og_tok (rl_org Rl1))).
      * intros z Mz. destruct (My _ Mz) as [Q _]. contradiction.
    + exact Lw.
    + exact (away_olds Aw).
    + exact V1.
    + exact Rs1.
  - assert (Nk : k <> KR) by (destruct k; try discriminate Kr; discriminate).
    assert (Mx : OriginGhost.managedv x0 = Some l) by (unfold x0; destruct k; try reflexivity; congruence).
    assert (Low1 : Low g1 e) by exact (low_same Sf Lw).
    assert (Al1 : alive ob = true) by exact Al.
    assert (L2 : litid s2 = litid s) by (pose proof M2 as (_ & _ & _ & L2 & _); exact L2).
    assert (Wo1 : osound (litid s) (tr ++ tr1) gh1 wo \/ (image (tr ++ tr1) wo = Some (TraceSem.ON (oobj (litid s))) /\ o = litid s)).
    { rewrite <- L2. destruct Wo1n as [Wa|(Im & Qo & _)]; [left; exact Wa|right; split; [exact Im|exact Qo]]. }
    assert (Nx1 : o = litid s -> forall u, look (tmem (tr ++ tr1)) (oobj o, q) = Some u -> excl (tr ++ tr1) u = false).
    { intros Qo u Lu. pose proof (Ly _ Lu Nk) as Tr0. unfold tribe_ok in Tr0. destruct (kx k) eqn:Kx.
      { exfalso. apply (Lx ob q k l lam f0 Kx); [rewrite <- Qo; exact Ho0|exact Hq]. }
      destruct k; try discriminate Kx; [| |congruence]; (apply andb_prop in Tr0 as [_ X]; apply negb_true_iff in X; exact X). }
    destruct (tload g1 lc0) as [g2 lc2] eqn:Tl.
    destruct (OriginGhost.load_cell gh1 wo (OriginGhost.passed vis_ o q) o q (clk s)) as [gh2 t] eqn:Ld.
    assert (Rl1' : Rel (tr ++ tr1) (vm g1) (rslot g1) gh1 e s) by (rewrite V1, Rs1; exact Rl1).
    destruct (@load_sim g1 (tr ++ tr1) gh1 e s K lc0 o q ob x0 l wo via_ ds (clk s) g2 lc2 gh2 t vis_
                B1 C1 Rl1' (st_kept St) Low1 (olds_same Sf (away_olds Aw)) Ho0 Al1 Hq Mx E1 Po Wo1 Nx1 In1 Tl Ld Vi1)
      as (tr2 & j & q2 & ds2 & S2 & -> & Rj & E2 & L2_ & In2 & Q2 & Sj & _).
    pose proof (st_same S2) as (V2 & _ & R2 & N2).
    assert (Vg2 : vm g2 = vm g) by congruence. assert (Rg2 : rslot g2 = rslot g) by congruence. assert (Ng2 : nv g <= nv g2) by lia.
    assert (Rl2 : Rel ((tr ++ tr1) ++ tr2) (vm g) (rslot g) gh2 e s) by (rewrite <- V1, <- Rs1; exact (st_rel S2)).
    set (tr12 := (tr ++ tr1) ++ tr2) in *.
    assert (Hj : holds tr12 gh2 q2 (Some j)) by (exists j; auto).
    assert (Sx : kx k = true \/ k = KM -> wide tr12 (mk tr12 j) = true).
    { intro Kk. destruct (rl_cell Rl1 _ _ Ho0 Al Hq Mx) as ((k0 & _ & _ & Lk0) & _).
      rewrite (Sj _ Lk0). exact (@tribe_stor _ _ _ Kk (Ly _ Lk0 Nk)). }
    destruct (gdec via_ k tk sig (clk s) gh2 (Some j)) as [gh3 t3] eqn:Gd.
    assert (Gs : (if OriginGhost.is_dec (Some k) tk
                  then let '(g3, i) := OriginGhost.new_tok sig (match k with KX | KN => via_ | _ => [] end ++ OriginGhost.gtok gh2 (Some j)) (OriginGhost.xto tk) (clk s)
                                         (fun _ => OriginGhost.torig_of gh2 (Some j)) gh2 in OriginGhost.setv v (Some i) g3
                  else OriginGhost.setv v (Some j) gh2) = OriginGhost.setv v t3 gh3).
    { unfold gdec in Gd. destruct (OriginGhost.is_dec (Some k) tk).
      - destruct (OriginGhost.new_tok sig _ (OriginGhost.xto tk) (clk s) _ gh2) as [g3 i]. injection Gd as <- <-. reflexivity.
      - injection Gd as <- <-. reflexivity. }
    assert (Goal_ : forall gw, vm gw = vm (load_ev g2 lc2 v k tk) -> rslot gw = rslot (load_ev g2 lc2 v k tk) ->
       books gw (tr12 ++ ld_evs g2 lc2 v k tk) -> Bc gw (tr12 ++ ld_evs g2 lc2 v k tk) ->
       exists l0, rev (evs (gtemps (nv g) gw)) = tr ++ l0 /\ Bc (gtemps (nv g) gw) (tr ++ l0) /\
         Rel (tr ++ l0) (vm (gtemps (nv g) gw)) (rslot (gtemps (nv g) gw)) (OriginGhost.setv v t3 gh3) (env_set e v (conv tk cell')) s4 /\
         Kept (tr ++ l0) (OriginGhost.setv v t3 gh3) K).
    { intros gw Vw Rw Bw Cw.
      destruct (@into_var g g2 lc2 tr12 gh2 e s s4 K v cv q2 ds2 j via_ k tk sig (clk s) gh3 t3 (conv tk cell') o ob q x0
                  (st_books S2) (st_bc S2) Vg2 Rg2 Ng2 Rl2 (st_kept S2) Aw Lw Vc (w_objs_vm W) (w_vm _ _ _ _ _ _ W) Rn E2 Hj In2 Nk Sx Gd)
        with (gw := gw) as (l1 & A1 & A2 & A3 & A4); auto.
      - destruct Q2 as [Q2|(c0 & Q2 & A & _)]; [left; exact Q2|right; exists c0; split; [exact Q2|lia]].
      - lia.
      - intros z Mz. exact (proj2 (My _ Mz)).
      - unfold tr12 in A1, A2, A3, A4. rewrite <- !app_assoc in A1, A2, A3, A4. eexists. split; [exact A1|]. split; [exact A2|]. split; [exact A3|exact A4]. }
    rewrite Gs.
    destruct (loaded_ghost lc2 v k tk (st_books S2) (st_bc S2)) as (B3 & C3 & _ & _). fold tr12 in B3, C3.
    set (g3 := load_ev g2 lc2 v k tk) in *.
    unfold x0. cbv iota.
    match goal with |- context [gtemps (nv g) ?X] => set (gw0 := X) end.
    assert (Q0 : vm gw0 = vm g3 /\ rslot gw0 = rslot g3 /\ books gw0 (tr12 ++ ld_evs g2 lc2 v k tk) /\ Bc gw0 (tr12 ++ ld_evs g2 lc2 v k tk)).
    { unfold gw0. clearbody x0. clear - B3 C3. match goal with |- context [if ?c then _ else _] => destruct c end; (split; [reflexivity|split; [reflexivity|split; [exact B3|exact C3]]]). }
    destruct Q0 as (Q1 & Q2' & Q3 & Q4).
    match goal with |- context [match k with KX => ?u | KM => _ | KS => _ | KR => ?w | KN => _ end] =>
      replace (match k with KX => u | KM => u | KS => u | KR => w | KN => u end) with u by (destruct k; try reflexivity; congruence) end.
    exact (Goal_ gw0 Q1 Q2' Q3 Q4). Qed.
End WithTable.

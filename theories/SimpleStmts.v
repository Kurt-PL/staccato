(** SimpleStmts.v -- the statements that are not compound: each keeps the frame's facts [Fr] and turns [Sem]'s holdings before it into those after it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceProof TraceSem SimInv CoreInv PlaceLemma.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- the heap ---------- *)
Definition heap_ok (sg:Sem.st) : Prop :=
  NoDup (map fst (objt sg)) /\ (forall o ob, In (o,ob) (objt sg) -> NoDup (map fst (cells ob))).
Lemma heap_same : forall s s', objt s' = objt s -> heap_ok s -> heap_ok s'.
Proof. intros s s' E H. unfold heap_ok in *. rewrite E. exact H. Qed.
Lemma cells_same : forall s s', objt s' = objt s -> h_cells s' = h_cells s.
Proof. intros s s' E. unfold h_cells. rewrite E. reflexivity. Qed.
Lemma in_pset : forall {A} (l:list (fpath*A)) k x k' y, NoDup (map fst l) -> In (k',y) (pset l k x) -> (k' = k /\ y = x) \/ (k' <> k /\ In (k',y) l).
Proof. induction l as [|[a z] r IH]; intros k x k' y N I; cbn in I.
  - destruct I as [I|[]]. injection I as <- <-. auto.
  - cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (peq a k) eqn:E.
    + apply peq_eq in E. subst a. destruct I as [I|I]; [injection I as <- <-; auto|].
      right. split; [|right; exact I]. intros ->. apply Na. apply in_map_iff. exists (k,y). auto.
    + destruct I as [I|I]; [injection I as <- <-; right; split; [intros ->; rewrite (proj2 (peq_eq _ _) eq_refl) in E; discriminate|left; reflexivity]|].
      destruct (IH _ _ _ _ Nr I) as [?|[? ?]]; [auto|right; split; auto; right; exact H0]. Qed.
Lemma in_pdel : forall {A} (l:list (fpath*A)) k k' y, NoDup (map fst l) -> In (k',y) (pdel l k) -> k' <> k /\ In (k',y) l.
Proof. induction l as [|[a z] r IH]; intros k k' y N I; cbn in I; [contradiction|]. cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (peq a k) eqn:E.
  - apply peq_eq in E. subst a. split; [|right; exact I]. intros ->. apply Na. apply in_map_iff. exists (k,y). auto.
  - destruct I as [I|I]; [injection I as <- <-; split; [intros ->; rewrite (proj2 (peq_eq _ _) eq_refl) in E; discriminate|left; reflexivity]|].
    destruct (IH _ _ _ Nr I). split; auto. right. assumption. Qed.
Lemma nodup_pset : forall {A} (l:list (fpath*A)) k x, NoDup (map fst l) -> NoDup (map fst (pset l k x)).
Proof. induction l as [|[a z] r IH]; intros k x N; cbn; [constructor; [intros []|constructor]|]. cbn in N. inversion N as [|? ? Na Nr]; subst.
  destruct (peq a k) eqn:E; cbn; constructor; auto. intros J. apply in_map_iff in J. destruct J as [[a' b'] [<- J]]. cbn [fst] in *.
  destruct (in_pset _ _ _ _ _ Nr J) as [[-> _]|[_ K]]; [rewrite (proj2 (peq_eq _ _) eq_refl) in E; discriminate|]. apply Na. apply in_map_iff. exists (a',b'). auto. Qed.
Lemma nodup_pdel : forall {A} (l:list (fpath*A)) k, NoDup (map fst l) -> NoDup (map fst (pdel l k)).
Proof. induction l as [|[a z] r IH]; intros k N; cbn; [constructor|]. cbn in N. inversion N as [|? ? Na Nr]; subst.
  destruct (peq a k); [exact Nr|]. cbn. constructor; auto. intros J. apply in_map_iff in J. destruct J as [[a' b'] [<- J]]. cbn [fst] in *.
  apply in_pdel in J; [|exact Nr]. destruct J as [_ J]. apply Na. apply in_map_iff. exists (a',b'). auto. Qed.
Lemma nodup_aset : forall {A} (l:list (nat*A)) k x, NoDup (map fst l) -> NoDup (map fst (aset l k x)).
Proof. induction l as [|[a z] r IH]; intros k x N; cbn; [constructor; [intros []|constructor]|]. cbn in N. inversion N as [|? ? Na Nr]; subst.
  destruct (Nat.eqb a k) eqn:E; cbn; constructor; auto. intros J. apply in_map_iff in J. destruct J as [[a' b'] [<- J]]. cbn [fst] in *.
  destruct (in_aset _ _ _ _ _ Nr J) as [[-> _]|[_ K]]; [rewrite Nat.eqb_refl in E; discriminate|]. apply Na. apply in_map_iff. exists (a',b'). auto. Qed.
(** the cells after one object's cells are changed *)
Lemma cells_mod : forall i (f:obj -> obj) s s' (P:holding -> Prop), heap_ok s -> modobj i f s = (Some tt, s') ->
  (forall ob, alive (f ob) = alive ob) ->
  (forall ob k x, In (i,ob) (objt s) -> alive ob = true -> In (k,x) (cells (f ob)) -> P ((oobj i, k), x)) ->
  (forall h, In h (h_cells s) -> fst (fst h) <> oobj i -> P h) -> forall h, In h (h_cells s') -> P h.
Proof.
  intros i f s s' P [N _] M Al In1 Other h I. unfold modobj in M. destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection M as <-.
  apply in_cells in I. destruct I as (o&ob'&k&x&J&A&K&->). cbn [objt] in J. destruct (in_aset _ _ _ _ _ N J) as [[-> ->]|[Ne J']].
  - rewrite Al in A. apply In1 with ob; auto. apply alook_some_in; exact E.
  - apply Other; [apply in_cells; exists o, ob', k, x; auto|]. cbn [fst]. unfold oobj. lia. Qed.
Lemma heap_mod : forall i (f:obj -> obj) s s', heap_ok s -> modobj i f s = (Some tt, s') -> (forall ob, NoDup (map fst (cells ob)) -> NoDup (map fst (cells (f ob)))) -> heap_ok s'.
Proof. intros i f s s' [N C] M F. unfold modobj in M. destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection M as <-.
  split; cbn [objt]; [apply nodup_aset; exact N|]. intros o ob' J. destruct (in_aset _ _ _ _ _ N J) as [[-> ->]|[_ J']]; [|eapply C; eauto].
  apply F. eapply C. apply alook_some_in; exact E. Qed.

(* ---------- the facts of a running frame ---------- *)
Definition Hall (e:env) (g:ghost) (sg:Sem.st) (O:list holding) : list holding := h_frame e (vm g) ++ h_cells sg ++ O.
Definition keys (e:env) (vs:list nat) : list nat := vs ++ map fst (ev e).
(** [O] is the rest: suspended frames, hidden bindings, result slots; [vs] the identifiers that have an object in the frame *)
Record Fr (g:ghost) (tr:trace) (e:env) (sg:Sem.st) (O:list holding) (vs:list nat) : Prop := {
  fr_books : books g tr; fr_good : Good tr; fr_rep : Rep tr (Hall e g sg O); fr_unused : unused g (Hall e g sg O);
  fr_sep : separate e (vm g) vs O; fr_old : forall v, In v (keys e vs) -> vc_ (vm g) v < nv g; fr_heap : heap_ok sg;
  fr_rest : forall h, In h O -> exists c, fst h = vplace c;
  fr_full : FullC tr sg }.

Lemma var_cell : forall vm v l, vp vm v <> eloc l.
Proof. intros. apply var_not_cell. Qed.
Lemma sep_cells : forall e vm vs O sg, separate e vm vs O -> separate e vm vs (h_cells sg ++ O).
Proof. intros e vm vs O sg (N&I&D). split; [exact N|]. split; [exact I|]. intros h v J K. apply in_app_or in J. destruct J as [J|J]; [|apply D; assumption].
  apply in_cells in J. destruct J as (o&ob&k&x&_&_&_&->). cbn [fst]. intros E. symmetry in E. exact (var_cell vm v (o,k) E). Qed.
Lemma fr_vars : forall g tr e sg O vs, Fr g tr e sg O vs -> vars_held e g (Hall e g sg O).
Proof. intros g tr e sg O vs _ v x E _. apply held_var. exact E. Qed.
Lemma fr_cells : forall g e sg sg' O, objt sg' = objt sg -> cells_held sg' (Hall e g sg O).
Proof. intros g e sg sg' O E l x C. apply in_or_app. right. apply in_or_app. left. apply held_cells. unfold cellv in *. rewrite E in C. exact C. Qed.
Lemma keys_set : forall e v x vs u, NoDup (map fst (ev e)) -> In v vs -> In u (keys (env_set e v x) vs) -> In u (keys e vs).
Proof. intros e v x vs u N Iv J. unfold keys in *. apply in_app_or in J. destruct J as [J|J]; [apply in_or_app; auto|].
  apply in_map_iff in J. destruct J as [[a b] [<- J]]. cbn [env_set ev fst] in *. destruct (in_aset _ _ _ _ _ N J) as [[-> _]|[_ K]]; apply in_or_app.
  - left. exact Iv.
  - right. apply in_map_iff. exists (a,b). auto. Qed.
Lemma sep_set : forall e v x vm vs O, separate e vm vs O -> In v vs -> separate (env_set e v x) vm vs O.
Proof. intros e v x vm vs O (N&Inj&Dis) Iv. split; [|split].
  - cbn [env_set ev]. apply nodup_aset. exact N.
  - intros u u' J J'. apply Inj; eapply keys_set; eauto.
  - intros h u J J'. apply Dis; [exact J|]. eapply keys_set; eauto. Qed.
Lemma unused_frame : forall g g' e vs H H', same_frame g g' -> unused g H -> (forall v, In v (keys e vs) -> vc_ (vm g) v < nv g) ->
  (forall h, In h H' -> (exists h0, In h0 H /\ fst h0 = fst h) \/ (exists v, In v (keys e vs) /\ fst h = vp (vm g) v) \/ (exists l, fst h = eloc l)) ->
  unused g' H'.
Proof. intros g g' e vs H H' (_&_&_&L) U Old S h c I C E. destruct (S _ I) as [(h0&J&Q)|[(v&J&Q)|(l&Q)]].
  - apply (U h0 c J); [lia|congruence].
  - rewrite Q in E. unfold vp, vplace, vobj in E. cbn [fst] in E. pose proof (Old _ J). lia.
  - rewrite Q in E. unfold eloc, oobj, vobj in E. cbn [fst] in E. lia. Qed.

(* ---------- resolving, from a frame ---------- *)
Lemma elems_mem : forall pl s r s', elems_pl pl s = (r, s') -> same_mem s s'.
Proof.
  assert (C : forall q s r s', elems q s = (r, s') -> same_mem s s').
  { induction q as [|x q IH]; intros s r s' E; cbn [elems] in E.
    - unfold mret in E. injection E as _ <-. apply sm_refl.
    - destruct (Nat.eqb x fE).
      + unfold mbind in E. destruct (choose_any s) as [[c|] s2] eqn:Ec.
        * assert (M : same_mem s s2). { unfold choose_any in Ec; destruct (Sem.ch s); injection Ec as _ <-; repeat split. }
          destruct (elems q s2) as [[r'|] s3] eqn:Er; unfold mret in E; injection E as _ <-; eapply sm_trans; [exact M|eauto|exact M|eauto].
        * unfold choose_any in Ec. destruct (Sem.ch s); discriminate.
      + unfold mbind in E. destruct (elems q s) as [[r'|] s2] eqn:Er; unfold mret in E; injection E as _ <-; eauto. }
  induction pl as [o p|v p|c IH p]; intros s r s' E; cbn [elems_pl] in E; unfold mbind in E.
  - destruct (elems p s) as [[p'|] s2] eqn:Er; unfold mret in E; injection E as _ <-; eauto.
  - destruct (elems p s) as [[p'|] s2] eqn:Er; unfold mret in E; injection E as _ <-; eauto.
  - destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|injection E as _ <-; eauto].
    destruct (elems p s2) as [[p'|] s3] eqn:Er; unfold mret in E; injection E as _ <-; eapply sm_trans; [eauto|eauto|eauto|eauto]. Qed.
(** a place resolved by the run, seen from the frame [e] whose variables are held *)
Lemma resolve_fr : forall e pl g sg r s1 tr H, res e pl sg = (Some r, s1) -> books g tr -> Good tr -> Rep tr H -> unused g H ->
  vars_held e g H -> cells_held sg H ->
  exists g' lc0 orig sg2 tr', tplace e g pl sg = (g', lc0, Some (fst (fst r), orig), sg2) /\ books g' (tr ++ tr') /\ same_frame g g'
    /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H /\ runs_at (tr ++ tr') lc0 (eloc (fst (fst r))) /\ same_mem sg sg2 /\ same_mem sg s1
    /\ (FullC tr sg -> FullC (tr ++ tr') sg2) /\ (lives e sg -> aliveat sg (fst (fst (fst r)))).
Proof.
  intros e pl g sg r s1 tr H E B G R U HV HC. unfold res, mbind in E. destruct (elems_pl pl sg) as [[pl'|] s2] eqn:El; [|discriminate].
  pose proof (elems_mem _ _ _ _ El) as M. pose proof M as (Mo&_).
  assert (HC2 : cells_held s2 H). { intros l x C. apply HC. unfold cellv in *. rewrite Mo in C. exact C. }
  destruct (place_ok e pl' g s2 r s1 tr H E B G R U HV HC2) as (g'&lc0&orig&tr'&T&B'&S&G'&R'&Ru&Fc).
  exists g', lc0, orig, s2, tr'. unfold tplace, chosen. rewrite El. split; [exact T|]. repeat (split; [assumption|]).
  split; [eapply sm_trans; [exact M|]; eapply res_old_mem; eauto|].
  split; [intros F0; apply Fc; apply fc_heap with sg; [exact F0|exact Mo]|].
  intros Lv ob A. apply (res_old_alive _ _ _ _ _ E).
  + destruct Lv as (L1 & L2 & L3). unfold lives, aliveat. rewrite Mo. destruct M as (_&_&_&Ml&Mg&_). rewrite Ml, Mg. auto.
  + rewrite Mo. exact A. Qed.

(* ---------- SRead, SSetk ---------- *)
Lemma quiet_fr : forall g tr e sg sg' O vs g' tr', Fr g tr e sg O vs -> books g' (tr ++ tr') -> same_frame g g' -> Good (tr ++ tr') ->
  Rep (tr ++ tr') (Hall e g sg O) -> objt sg' = objt sg -> FullC (tr ++ tr') sg -> Fr g' (tr ++ tr') e sg' O vs.
Proof. intros g tr e sg sg' O vs g' tr' F B S G R E Fc. destruct F. pose proof S as (V&_&_&L).
  assert (Q : Hall e g' sg' O = Hall e g sg O). { unfold Hall. rewrite V, (cells_same _ _ E). reflexivity. }
  constructor; auto.
  - rewrite Q. exact R.
  - rewrite Q. eapply unused_mono; eauto.
  - rewrite V. assumption.
  - intros v I. rewrite V. pose proof (fr_old0 v I). lia.
  - eapply heap_same; eauto.
  - apply fc_heap with sg; [exact Fc|exact E]. Qed.

Theorem step_SRead : forall P f pl e e' g sg sg' tr O vs, Fr g tr e sg O vs -> exec_s P (S f) (SRead pl) e sg = (Some e', sg') ->
  exists tr', e' = e /\ Fr (atom (SRead pl) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f pl e e' g sg sg' tr O vs F H. cbn [exec_s] in H. unfold mbind in H. destruct (res e pl sg) as [[r|] s1] eqn:E; [|discriminate].
  unfold mret in H. injection H as <- <-.
  destruct (resolve_fr e pl g sg r s1 tr (Hall e g sg O) E (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F)
    (fr_vars _ _ _ _ _ _ F) (fr_cells g e sg sg O eq_refl)) as (g'&lc0&orig&s2&tr1&T&B&S&G&R&Ru&Ms2&M&Fc&Alv_).
  cbn [atom]. rewrite T. destruct (read_step _ _ _ _ G R Ru) as [G2 R2].
  exists (tr1 ++ [ERead lc0]). split; [reflexivity|]. rewrite app_assoc.
  assert (B2 : books (emit g' [ERead lc0]) ((tr ++ tr1) ++ [ERead lc0])) by (apply books_emit; exact B).
  assert (S2 : same_frame g (emit g' [ERead lc0])) by (eapply same_trans; [exact S|repeat split; cbn; auto]).
  rewrite <- app_assoc in B2, G2, R2 |- *.
  assert (Fc2 : FullC (tr ++ tr1 ++ [ERead lc0]) sg).
  { rewrite app_assoc. apply fc_same with s2; [exact (Fc (fr_full _ _ _ _ _ _ F))|apply ek_quiet; reflexivity|symmetry; exact (proj1 Ms2)]. }
  eapply quiet_fr; eauto. apply M. Qed.
Theorem step_SSetk : forall P f pl e e' g sg sg' tr O vs, Fr g tr e sg O vs -> exec_s P (S f) (SSetk pl) e sg = (Some e', sg') ->
  exists tr', e' = e /\ Fr (atom (SSetk pl) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f pl e e' g sg sg' tr O vs F H. cbn [exec_s] in H. unfold mbind in H. destruct (res e pl sg) as [[r|] s1] eqn:E; [|discriminate].
  unfold tick, add_write, mmod, mret in H. cbv beta iota in H. injection H as <- <-.
  destruct (resolve_fr e pl g sg r s1 tr (Hall e g sg O) E (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F)
    (fr_vars _ _ _ _ _ _ F) (fr_cells g e sg sg O eq_refl)) as (g'&lc0&orig&s2&tr1&T&B&S&G&R&Ru&Ms2&M&Fc&Alv_).
  cbn [atom]. rewrite T.
  assert (G2 : Good ((tr ++ tr1) ++ [ETouch lc0])).
  { apply good_snoc; [exact G| |discriminate]. destruct Ru as [ds Ru]. cbn [main_accs map fst]. intros lc1 [<-|[]]. rewrite Ru. discriminate. }
  assert (R2 : Rep ((tr ++ tr1) ++ [ETouch lc0]) (Hall e g sg O)) by (apply quiet_rep with (Hall e g sg O); auto).
  exists (tr1 ++ [ETouch lc0]). split; [reflexivity|]. rewrite app_assoc.
  assert (B2 : books (add_w (emit g' [ETouch lc0])) ((tr ++ tr1) ++ [ETouch lc0])).
  { change (books (emit g' [ETouch lc0]) ((tr ++ tr1) ++ [ETouch lc0])). apply books_emit. exact B. }
  assert (S2 : same_frame g (add_w (emit g' [ETouch lc0]))) by (eapply same_trans; [exact S|repeat split; cbn; auto]).
  rewrite <- app_assoc in B2, G2, R2 |- *.
  assert (Fc2 : FullC (tr ++ tr1 ++ [ETouch lc0]) sg).
  { rewrite app_assoc. apply fc_same with s2; [exact (Fc (fr_full _ _ _ _ _ _ F))|apply ek_quiet; reflexivity|symmetry; exact (proj1 Ms2)]. }
  eapply quiet_fr; eauto. apply M. Qed.

(* ---------- what a value is, up to the books of [Sem] ---------- *)
Definition sim (x y:val) : Prop :=
  match x, y with
  | VRef k l _ _, VRef k' l' _ _ => k = k' /\ l = l'
  | _, _ => managed_val x = false /\ managed_val y = false
  end.
Lemma val_sim : forall tr q x y, sim x y -> val_ok tr (q,x) = true -> val_ok tr (q,y) = true.
Proof. intros tr q [|k l lam f] [|k' l' lam' f'] S V; cbn [sim managed_val] in S; destruct S as [A B].
  - exact V.
  - destruct k'; try discriminate. exact V.
  - destruct k; try discriminate. exact V.
  - subst. exact V. Qed.
Lemma sim_refl : forall x, sim x x. Proof. intros [|k l lam f]; cbn; auto. Qed.

(* ---------- setting a variable ---------- *)
Lemma in_set_all : forall g e v y sg O vs h, separate e (vm g) vs O -> In v vs -> In h (Hall (env_set e v y) g sg O) ->
  h = (vp (vm g) v, y) \/ (In h (Hall e g sg O) /\ fst h <> vp (vm g) v).
Proof. intros g e v y sg O vs h Sp Iv I. apply (in_set e (vm g) vs (h_cells sg ++ O) v y h (sep_cells _ _ _ _ sg Sp) Iv). exact I. Qed.
Lemma set_fr : forall g tr e sg O vs v y g' tr' sg', Fr g tr e sg O vs -> In v vs -> books g' (tr ++ tr') -> same_frame g g' -> Good (tr ++ tr') ->
  (forall H', (forall h, In h H' -> h = (vp (vm g) v, y) \/ (In h (Hall e g sg O) /\ fst h <> vp (vm g) v)) -> Rep (tr ++ tr') H') ->
  objt sg' = objt sg -> FullC (tr ++ tr') sg' -> Fr g' (tr ++ tr') (env_set e v y) sg' O vs.
Proof.
  intros g tr e sg O vs v y g' tr' sg' F Iv B S G R E Fc. destruct F. pose proof S as (V&_&_&L).
  assert (Q : Hall (env_set e v y) g' sg' O = Hall (env_set e v y) g sg O). { unfold Hall. rewrite V, (cells_same _ _ E). reflexivity. }
  constructor; auto.
  - rewrite Q. apply R. intros h I. eapply in_set_all; eauto.
  - rewrite Q. apply (unused_frame g g' e vs (Hall e g sg O)); auto. intros h I. destruct (in_set_all _ _ _ _ _ _ _ _ fr_sep0 Iv I) as [->|[J _]].
    + right. left. exists v. split; [apply in_or_app; left; exact Iv|reflexivity].
    + left. exists h. auto.
  - rewrite V. apply sep_set; assumption.
  - intros u J. rewrite V. pose proof (fr_old0 u (keys_set _ _ _ _ _ (proj1 fr_sep0) Iv J)). lia.
  - eapply heap_same; eauto. Qed.
(* ---------- a new reference into a binding: [def_new] ---------- *)
Lemma def_new_ok : forall g v k tk mk tr H l lam f,
  books g tr -> Good tr -> Rep tr H -> unused g H -> k <> KR ->
  (forall d pd H', runs_at tr d pd -> (forall h, In h H' -> (In h H /\ fst h <> pd) \/ h = (pd, VRef k l lam f)) ->
                   Good (tr ++ mk d) /\ Rep (tr ++ mk d) H') ->
  (forall d pd, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr (mk d)) ->
  exists tr', books (def_new g v k tk mk) (tr ++ tr') /\ same_frame g (def_new g v k tk mk) /\ Good (tr ++ tr') /\
    (forall H', (forall h, In h H' -> h = (vp (vm g) v, conv tk (VRef k l lam f)) \/ (In h H /\ fst h <> vp (vm g) v)) -> Rep (tr ++ tr') H')
    /\ ekeep tr tr'.
Proof.
  intros g v k tk mk tr H l lam f B G R U NK Mk Ek. unfold def_new.
  assert (Direct : conv tk (VRef k l lam f) = VRef k l lam f -> exists tr',
    books (emit g (mk (vloc_ (vc g v)))) (tr ++ tr') /\ same_frame g (emit g (mk (vloc_ (vc g v)))) /\ Good (tr ++ tr') /\
    (forall H', (forall h, In h H' -> h = (vp (vm g) v, conv tk (VRef k l lam f)) \/ (In h H /\ fst h <> vp (vm g) v)) -> Rep (tr ++ tr') H')
    /\ ekeep tr tr').
  { intros C. exists (mk (vloc_ (vc g v))). split; [apply books_emit; exact B|]. split; [repeat split; cbn; auto|].
    split. { apply (Mk (vloc_ (vc g v)) (vp (vm g) v) [] (runs_var _ _)). intros h []. }
    split; [|apply (Ek _ _ (runs_var _ _) (vplace_odd _))].
    intros H' S. apply (Mk (vloc_ (vc g v)) (vp (vm g) v) H' (runs_var _ _)). intros h I. rewrite C in S. destruct (S _ I); auto. }
  destruct tk as [k'|]; [|apply Direct; reflexivity].
  destruct (kd_decays k k') eqn:D; [|apply Direct; unfold conv; rewrite D; reflexivity].
  set (c := nv g). set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)).
  change (gfresh g) with (c, g1). cbv beta iota.
  set (H1 := (vplace c, VRef k l lam f) :: H).
  assert (B1 : books g1 tr) by exact B.
  assert (M : Good (tr ++ mk (vloc_ c)) /\ Rep (tr ++ mk (vloc_ c)) H1).
  { apply (Mk (vloc_ c) (vplace c) H1 (runs_var _ _)). intros h [<-|I]; [right; reflexivity|left]. split; [exact I|]. intro E9. apply (U h c I); [unfold c; lia|rewrite E9; reflexivity]. }
  destruct M as [G1 R1].
  assert (Mv : forall H', (forall h, In h H' -> h = (vp (vm g) v, conv (Some k') (VRef k l lam f)) \/ (In h H /\ fst h <> vp (vm g) v)) ->
     Good ((tr ++ mk (vloc_ c)) ++ move_ev (vloc_ c) (vloc_ (vc g v)) k (Some k')) /\ Rep ((tr ++ mk (vloc_ c)) ++ move_ev (vloc_ c) (vloc_ (vc g v)) k (Some k')) H').
  { intros H' S. apply (move_rep _ (vloc_ c) (vloc_ (vc g v)) (vplace c) (vp (vm g) v) k l lam f (Some k') H1 H' G1 R1 (runs_var _ _) (runs_var _ _) (or_introl eq_refl) NK).
    intros h I. destruct (S _ I) as [->|[J N]]; [right; left; reflexivity|]. left. split; [right; exact J|]. split; [exact N|].
    intros T E9. apply (U h c J); [unfold c; lia|rewrite E9; reflexivity]. }
  exists (mk (vloc_ c) ++ move_ev (vloc_ c) (vloc_ (vc g v)) k (Some k')). rewrite app_assoc.
  change (vc g1 v) with (vc g v).
  split. { rewrite <- app_assoc. apply books_emit. exact B1. }
  split. { repeat split; cbn; auto. }
  split. { apply (Mv []). intros h []. }
  split. { intros H' S0. apply (Mv H'). exact S0. }
  apply ek_app; [apply (Ek _ _ (runs_var _ _) (vplace_odd _))|]. eapply ek_move; [apply runs_var|apply vplace_odd].
Qed.

(* ---------- SRef ---------- *)
Theorem step_SRef : forall P f v k pl e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs ->
  exec_s P (S f) (SRef v k pl) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SRef v k pl) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v k pl e e' g sg sg' tr O vs F Iv H. cbn [exec_s] in H. unfold mbind at 1 in H. destruct (res e pl sg) as [[r|] s1] eqn:E; [|discriminate].
  destruct (resolve_fr e pl g sg r s1 tr (Hall e g sg O) E (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F)
    (fr_vars _ _ _ _ _ _ F) (fr_cells g e sg sg O eq_refl)) as (g1&lc0&orig&s2&tr1&T&B&S&G&R&Ru&Ms2&M&Fc&Alv_).
  pose proof M as (Mo&_).
  assert (Fc1 : FullC (tr ++ tr1) sg).
  { apply fc_heap with s2; [exact (Fc (fr_full _ _ _ _ _ _ F))|symmetry; exact (proj1 Ms2)]. }
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|]; [|discriminate].
  destruct (alive ob); cbn [negb] in H; [|unfold deadderef in H; discriminate].
  unfold mbind in H.
  match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[lam|] s3] eqn:EL; [|discriminate] end.
  assert (M3 : objt s3 = objt s1).
  { destruct k; unfold newlease in EL; unfold mbind, tick, mret in EL; cbv beta iota in EL; injection EL as _ <-; reflexivity. }
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  set (y := VRef k (fst (fst r)) lam (snd r)). set (l := fst (fst r)) in *.
  assert (O3 : objt s3 = objt sg) by (rewrite M3; exact Mo).
  assert (V1 : vm g1 = vm g) by (exact (proj1 S)).
  assert (U1 : unused g1 (Hall e g sg O)) by (eapply unused_mono; [exact S|exact (fr_unused _ _ _ _ _ _ F)]).
  cbn [atom]. rewrite T.
  destruct k; try (
    (* a managed reference *)
    match goal with |- context [def_new ?gx v ?kk (vtk e v) ?mk] =>
      assert (NKR : kk <> KR) by discriminate;
      assert (Bx : books gx (tr ++ tr1)) by exact B;
      assert (Sx : same_frame g gx) by (exact S);
      assert (Ux : unused gx (Hall e g sg O)) by (exact U1);
      assert (Vx : vc gx v = vc g v) by (unfold vc; change (vm gx) with (vm g1); rewrite V1; reflexivity);
      destruct (def_new_ok gx v kk (vtk e v) mk (tr ++ tr1) (Hall e g sg O) l lam (snd r) Bx G R Ux NKR) as (tr2&B2&S2&G2&R2&E2)
    end;
    [ intros d pd H' Rd Sh; apply (make_rep (tr ++ tr1) d lc0 pd (eloc l) _ l lam (snd r) (Hall e g sg O) H' G R Rd Ru NKR eq_refl Sh)
    | intros d pd Rd Od; eapply ek_make; eassumption
    | exists (tr1 ++ tr2);
      apply (set_fr g tr e sg O vs v _ _ (tr1 ++ tr2) s3 F Iv); rewrite ?app_assoc;
      [ exact B2
      | eapply same_trans; [exact Sx|exact S2]
      | exact G2
      | intros H' Sh; apply R2; intros h I; match goal with |- context [vm ?gx] => change (vm gx) with (vm g1) end; rewrite V1; exact (Sh h I)
      | exact O3
      | apply fc_same with sg; [exact Fc1|exact E2|exact O3] ] ]; fail).
  (* `%`: nothing is referred to by a token *)
  assert (Hc : conv (vtk e v) y = y) by (unfold y, conv; destruct (vtk e v) as [k'|]; [destruct k'; reflexivity|reflexivity]).
  destruct (read_step _ _ _ _ G R Ru) as [G2 R2].
  assert (B2 : books (emit g1 [ERead lc0; EWrite (vloc_ (vc g1 v))]) ((tr ++ tr1) ++ [ERead lc0; EWrite (vloc_ (vc g1 v))])) by (apply books_emit; exact B).
  exists (tr1 ++ [ERead lc0; EWrite (vloc_ (vc g1 v))]). rewrite Hc.
  apply (set_fr g tr e sg O vs v y _ _ s3 F Iv); rewrite ?app_assoc.
  - exact B2.
  - eapply same_trans; [exact S|repeat split; cbn; auto].
  - change [ERead lc0; EWrite (vloc_ (vc g1 v))] with ([ERead lc0] ++ [EWrite (vloc_ (vc g1 v))]). rewrite app_assoc.
    apply (write_rep _ (vloc_ (vc g1 v)) (vp (vm g) v) (Hall e g sg O) [] G2 R2).
    + unfold vc, vp, vc_. rewrite V1. apply runs_var.
    + intros h [].
  - intros H' Sh. change [ERead lc0; EWrite (vloc_ (vc g1 v))] with ([ERead lc0] ++ [EWrite (vloc_ (vc g1 v))]). rewrite app_assoc.
    apply (write_rep _ (vloc_ (vc g1 v)) (vp (vm g) v) (Hall e g sg O) H' G2 R2).
    + unfold vc, vp, vc_. rewrite V1. apply runs_var.
    + intros h I. destruct (Sh _ I) as [->|[J N]]; [right; split; reflexivity|left; auto].
  - exact O3.
  - apply fc_same with sg; [exact Fc1| |exact O3].
    change [ERead lc0; EWrite (vloc_ (vc g1 v))] with ([ERead lc0] ++ [EWrite (vloc_ (vc g1 v))]). apply ek_app; [apply ek_quiet; reflexivity|apply ek_write].
Qed.

(** the cells after a store: the one stored is there, the others stay *)
Lemma in_aset_has : forall {A} (l:list (nat*A)) k x, In (k,x) (aset l k x).
Proof. intros A. induction l as [|[a y] r IH]; intros k x; cbn [aset]; [left; reflexivity|]. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. subst a. left. reflexivity.
  - right. apply IH. Qed.
Lemma in_aset_keeps : forall {A} (l:list (nat*A)) k x a y, In (a,y) l -> a <> k -> In (a,y) (aset l k x).
Proof. intros A. induction l as [|[b z] r IH]; intros k x a y I N; [destruct I|]. cbn [aset]. destruct (Nat.eqb b k) eqn:E.
  - apply Nat.eqb_eq in E. destruct I as [I|I]; [injection I as -> ->; contradiction|right; exact I].
  - destruct I as [I|I]; [left; exact I|right; apply IH; assumption]. Qed.
Lemma in_pset_has : forall {A} (l:list (fpath*A)) k x, In k (map fst (pset l k x)).
Proof. intros A. induction l as [|[a y] r IH]; intros k x; cbn [pset]; [left; reflexivity|]. destruct (peq a k) eqn:E.
  - apply peq_eq in E. subst a. left. reflexivity.
  - right. apply IH. Qed.
Lemma in_pset_keeps : forall {A} (l:list (fpath*A)) k x a, In a (map fst l) -> In a (map fst (pset l k x)).
Proof. intros A. induction l as [|[b z] r IH]; intros k x a I; [destruct I|]. cbn [pset]. destruct (peq b k) eqn:E; [exact I|].
  destruct I as [I|I]; [left; exact I|right; apply IH; exact I]. Qed.
Lemma cp_in : forall sg o ob k x, In (o,ob) (objt sg) -> alive ob = true -> In (k,x) (cells ob) -> In (oobj o, k) (cplaces sg).
Proof. intros sg o ob k x I A K. apply (in_map fst (h_cells sg) ((oobj o,k),x)). apply in_cells. exists o, ob, k, x. auto. Qed.
Lemma cp_out : forall sg q, In q (cplaces sg) -> exists o ob k x, In (o,ob) (objt sg) /\ alive ob = true /\ In (k,x) (cells ob) /\ q = (oobj o, k).
Proof. intros sg q I. apply in_map_iff in I as ([q' v] & Q & I). cbn [fst] in Q. subst q'. apply in_cells in I as (o&ob&k&x&J&A&K&E).
  injection E as -> ->. exists o, ob, k, x. auto. Qed.
Lemma cp_mod : forall i (f:obj -> obj) s s', NoDup (map fst (objt s)) -> modobj i f s = (Some tt, s') ->
  exists ob, alook (objt s) i = Some ob /\ In (i, f ob) (objt s') /\
    forall q, In q (cplaces s) -> (alive ob = true /\ In q (map (fun c => (oobj i, fst c)) (cells ob))) \/ (fst q <> oobj i /\ In q (cplaces s')).
Proof.
  intros i f s s' N M. unfold modobj in M. destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection M as <-.
  exists ob. split; [reflexivity|]. cbn [objt]. split; [apply in_aset_has|]. intros q I.
  apply cp_out in I as (a & ob' & k & x & J & A & K & ->). destruct (Nat.eq_dec a i) as [->|Ne].
  - left. assert (ob' = ob).
    { clear - N J E. induction (objt s) as [|[b z] r IH]; [destruct J|]. cbn [map fst] in N. inversion N as [|? ? Nb Nr]; subst. cbn [alook] in E.
      destruct (Nat.eqb b i) eqn:Q.
      - apply Nat.eqb_eq in Q. subst b. injection E as ->. destruct J as [J|J]; [injection J; auto|]. exfalso. apply Nb. apply (in_map fst _ _ J).
      - destruct J as [J|J]; [injection J as -> ->; rewrite Nat.eqb_refl in Q; discriminate|]. exact (IH Nr E J). }
    subst ob'. split; [exact A|]. apply in_map_iff. exists (k,x). auto.
  - right. split; [cbn [fst]; unfold oobj; lia|]. apply cp_in with ob' x; [cbn [objt]; apply in_aset_keeps; assumption|exact A|exact K]. Qed.
Lemma stored_places : forall i key w f0 s s', NoDup (map fst (objt s)) -> store_cell i key w f0 s = (Some tt, s') ->
  (forall ob, alook (objt s) i = Some ob -> alive ob = true) ->
  In (eloc (i,key)) (cplaces s') /\ (forall q, In q (cplaces s) -> In q (cplaces s')).
Proof.
  intros i key w f0 s s' N St Al. destruct (cp_mod _ _ _ _ N St) as (ob & E & In_ & Old).
  assert (Here : forall a, In a (map fst (pset (cells ob) key w)) -> In (oobj i, a) (cplaces s')).
  { intros a I. apply in_map_iff in I as ([k x] & Q & I). cbn [fst] in Q. subst k. eapply cp_in; [exact In_| |exact I]. cbn [alive]. exact (Al _ E). }
  split; [apply Here, in_pset_has|]. intros q I. destruct (Old q I) as [[_ K]|[_ K]]; [|exact K].
  apply in_map_iff in K as (c & <- & K). apply Here, in_pset_keeps, (in_map fst _ _ K). Qed.
(** the end of an object takes its own places only *)
Lemma killed_places : forall i s s', NoDup (map fst (objt s)) -> kill i s = (Some tt, s') -> forall q, In q (cplaces s) -> fst q <> oobj i -> In q (cplaces s').
Proof. intros i s s' N K q I Ne. unfold kill in K. destruct (cp_mod _ _ _ _ N K) as (ob & _ & _ & Old).
  destruct (Old q I) as [[_ Kq]|[_ Kq]]; [|exact Kq]. apply in_map_iff in Kq as (c & <- & _). cbn [fst] in Ne. congruence. Qed.
(** after a cell is taken out, the other cells stay *)
Lemma in_pdel_keeps : forall {A} (l:list (fpath*A)) k a, In a (map fst l) -> a <> k -> In a (map fst (pdel l k)).
Proof. intros A. induction l as [|[b z] r IH]; intros k a I N; [destruct I|]. cbn [pdel]. destruct (peq b k) eqn:E.
  - apply peq_eq in E. destruct I as [I|I]; [cbn [fst] in I; congruence|exact I].
  - destruct I as [I|I]; [left; exact I|right; apply IH; assumption]. Qed.
Lemma emptied_places : forall i key s s', NoDup (map fst (objt s)) -> del_cell i key s = (Some tt, s') ->
  forall q, In q (cplaces s) -> q <> eloc (i,key) -> In q (cplaces s').
Proof.
  intros i key s s' N D q I Ne. destruct (cp_mod _ _ _ _ N D) as (ob & _ & In_ & Old). destruct (Old q I) as [[A K]|[_ K]]; [|exact K].
  apply in_map_iff in K as (c & <- & K).
  assert (Ck : fst c <> key) by (intros Q; apply Ne; unfold eloc; cbn [fst snd]; congruence).
  pose proof (in_pdel_keeps (cells ob) key (fst c) (in_map fst _ _ K) Ck) as Z. apply in_map_iff in Z as ([k' x'] & Q & Z). cbn [fst] in Q. subst k'.
  eapply cp_in; [exact In_|exact A|exact Z]. Qed.

(* ---------- the cells after a store and after an emptying ---------- *)
Lemma stored : forall i key w f0 s s' h, heap_ok s -> store_cell i key w f0 s = (Some tt, s') -> In h (h_cells s') ->
  h = (eloc (i,key), w) \/ (In h (h_cells s) /\ fst h <> eloc (i,key)).
Proof.
  intros i key w f0 s s' h Ho M I. revert h I. unfold store_cell in M.
  apply (cells_mod i _ s s' _ Ho M); [reflexivity| |].
  - intros ob k x J A K. cbn [cells] in K. destruct Ho as [_ C]. destruct (in_pset _ _ _ _ _ (C _ _ J) K) as [[-> ->]|[Ne K']].
    + left. reflexivity.
    + right. split; [apply in_cells; exists i, ob, k, x; auto|]. unfold eloc. cbn [fst snd]. congruence.
  - intros h I N. right. split; [exact I|]. intros E. apply N. rewrite E. reflexivity. Qed.
Lemma heap_stored : forall i key w f0 s s', heap_ok s -> store_cell i key w f0 s = (Some tt, s') -> heap_ok s'.
Proof. intros. unfold store_cell in H0. eapply heap_mod; eauto. intros ob N. cbn [cells]. apply nodup_pset. exact N. Qed.
Lemma emptied : forall i key s s' h, heap_ok s -> del_cell i key s = (Some tt, s') -> In h (h_cells s') -> In h (h_cells s) /\ fst h <> eloc (i,key).
Proof.
  intros i key s s' h Ho M I. revert h I. unfold del_cell in M.
  apply (cells_mod i _ s s' _ Ho M); [reflexivity| |].
  - intros ob k x J A K. cbn [cells] in K. destruct Ho as [_ C]. destruct (in_pdel _ _ _ _ (C _ _ J) K) as [Ne K'].
    split; [apply in_cells; exists i, ob, k, x; auto|]. unfold eloc. cbn [fst snd]. congruence.
  - intros h I N. split; [exact I|]. intros E. apply N. rewrite E. reflexivity. Qed.
Lemma heap_emptied : forall i key s s', heap_ok s -> del_cell i key s = (Some tt, s') -> heap_ok s'.
Proof. intros. unfold del_cell in H0. eapply heap_mod; eauto. intros ob N. cbn [cells]. apply nodup_pdel. exact N. Qed.

Lemma same_heap_fr : forall g tr e s' O vs s2, objt s2 = objt s' -> Fr g tr e s' O vs -> Fr g tr e s2 O vs.
Proof. intros g tr e s' O vs s2 E F. destruct F.
  assert (Q : Hall e g s2 O = Hall e g s' O) by (unfold Hall; rewrite (cells_same _ _ E); reflexivity).
  constructor; auto; [rewrite Q; assumption|rewrite Q; assumption|eapply heap_same; eauto|apply fc_heap with s'; [assumption|exact E]]. Qed.
(** the frame after a change of the environment to [e'] and of the heap to [sg'] *)
Lemma new_fr : forall g tr e sg O vs e' g' tr' sg', Fr g tr e sg O vs -> books g' (tr ++ tr') -> same_frame g g' -> Good (tr ++ tr') ->
  Rep (tr ++ tr') (Hall e' g sg' O) -> separate e' (vm g) vs O -> (forall u, In u (keys e' vs) -> In u (keys e vs)) -> heap_ok sg' ->
  FullC (tr ++ tr') sg' -> Fr g' (tr ++ tr') e' sg' O vs.
Proof.
  intros g tr e sg O vs e' g' tr' sg' F B S G R Sp K Ho Fc. destruct F. pose proof S as (V&_&_&L).
  assert (Q : Hall e' g' sg' O = Hall e' g sg' O) by (unfold Hall; rewrite V; reflexivity).
  constructor; auto.
  - rewrite Q. exact R.
  - rewrite Q. apply (unused_frame g g' e vs (Hall e g sg O)); auto. intros h I. unfold Hall in I.
    apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]].
    + apply in_frame in I. destruct I as (u&x&J&->). right. left. exists u. split; [|reflexivity]. apply K. apply in_or_app. right. apply in_map_iff. exists (u,x). auto.
    + right. right. apply in_cells in I. destruct I as (o&ob&k&x&_&_&_&->). exists (o,k). reflexivity.
    + left. exists h. split; [apply in_or_app; right; apply in_or_app; right; exact I|reflexivity].
  - rewrite V. exact Sp.
  - intros u J. rewrite V. pose proof (fr_old0 u (K _ J)). lia.
Qed.

(* ---------- moving the value of a variable into a cell ([SStore], [SGst]) ---------- *)
Lemma rdt_mem : forall e w tk s r s', rdt e w tk s = (Some r, s') -> same_mem s s'.
Proof. intros e w tk s r s' H. unfold rdt in H. destruct (alook (ev e) w) as [[|k l lam f]|]; try (unfold mabort in H; discriminate).
  unfold mbind, tick, add_use, mmod, mret in H. cbv beta iota in H. injection H as _ <-. repeat split. Qed.
Definition env_moved (e:env) (w:nat) (k:kd) (tk:option kd) : env := if is_transfer k tk then env_set e w VDead else e.
Lemma env_moved_vars : forall e w k tk v x, NoDup (map fst (ev e)) -> alook (ev (env_moved e w k tk)) v = Some x -> x <> VDead -> alook (ev e) v = Some x.
Proof. intros e w k tk v x N H D. unfold env_moved in H. destruct (is_transfer k tk); [|exact H]. cbn [env_set ev] in H.
  assert (G : forall (l:list (nat*val)), alook (aset l w VDead) v = Some x -> alook l v = Some x).
  { induction l as [|[a y] r IH]; cbn; intros A.
    - destruct (Nat.eqb w v); [injection A as <-; contradiction|discriminate].
    - destruct (Nat.eqb a w) eqn:Q; cbn in A |- *; destruct (Nat.eqb a v) eqn:Q'; auto. injection A as <-; contradiction. }
  apply G. exact H. Qed.
Lemma store_move : forall g tr e sg O vs w k l0 lam f tk g1 tr1 lc0 l s3 s4 wf_ newv,
  Fr g tr e sg O vs -> In w vs -> alook (ev e) w = Some (VRef k l0 lam f) ->
  books g1 (tr ++ tr1) -> same_frame g g1 -> Good (tr ++ tr1) -> Rep (tr ++ tr1) (Hall e g sg O) -> runs_at (tr ++ tr1) lc0 (eloc l) ->
  objt s3 = objt sg -> store_cell (fst l) (snd l) newv wf_ s3 = (Some tt, s4) -> newv = conv tk (VRef k l0 lam f) ->
  FullC (tr ++ tr1) sg -> aliveat sg (fst l) ->
  Fr (add_w (emit g1 (move_ev (vloc_ (vc g w)) lc0 k tk))) (tr ++ (tr1 ++ move_ev (vloc_ (vc g w)) lc0 k tk)) (env_moved e w k tk) s4 O vs.
Proof.
  intros g tr e sg O vs w k l0 lam f tk g1 tr1 lc0 l s3 s4 wf_ newv F Iw Ex B S G R Ru M3 St Nv Fc0 Al0.
  set (evs_ := move_ev (vloc_ (vc g w)) lc0 k tk). set (e1 := env_moved e w k tk).
  assert (Ho3 : heap_ok s3) by (eapply heap_same; [exact M3|exact (fr_heap _ _ _ _ _ _ F)]).
  assert (Sp1 : separate e1 (vm g) vs O).
  { unfold e1, env_moved. destruct (is_transfer k tk); [apply sep_set; [exact (fr_sep _ _ _ _ _ _ F)|exact Iw]|exact (fr_sep _ _ _ _ _ _ F)]. }
  assert (K1 : forall u, In u (keys e1 vs) -> In u (keys e vs)).
  { intros u J. unfold e1, env_moved in J. destruct (is_transfer k tk); [|exact J]. eapply keys_set; [exact (proj1 (fr_sep _ _ _ _ _ _ F))|exact Iw|exact J]. }
  assert (A : runs_at (tr ++ tr1) (vloc_ (vc g w)) (vp (vm g) w)) by apply runs_var.
  assert (Src : In (vp (vm g) w, VRef k l0 lam f) (Hall e g sg O)) by (apply held_var; exact Ex).
  (* every holding afterwards *)
  assert (Sh : forall h, In h (Hall e1 g s4 O) ->
    h = (eloc l, conv tk (VRef k l0 lam f)) \/
    (In h (Hall e g sg O) /\ fst h <> eloc l /\ (is_transfer k tk = true -> fst h <> vp (vm g) w)) \/
    (is_transfer k tk = true /\ fst h = vp (vm g) w /\ vp (vm g) w <> eloc l /\ managed_val (snd h) = false)).
  { intros h I. unfold Hall in I. apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]].
    - assert (J : In h (Hall e1 g sg O)) by (apply in_or_app; left; exact I).
      assert (Ne : fst h <> eloc l). { apply in_frame in I. destruct I as (u&x&_&->). apply var_cell. }
      unfold e1, env_moved in J. destruct (is_transfer k tk) eqn:T.
      + destruct (in_set_all _ _ _ _ _ _ _ _ (fr_sep _ _ _ _ _ _ F) Iw J) as [->|[J' N']].
        * right. right. split; [reflexivity|]. split; [reflexivity|]. split; [apply var_cell|reflexivity].
        * right. left. split; [exact J'|]. split; [exact Ne|]. intros _. exact N'.
      + right. left. split; [exact J|]. split; [exact Ne|discriminate].
    - destruct (stored _ _ _ _ _ _ _ Ho3 St I) as [->|[J N]].
      + left. rewrite Nv. unfold eloc. reflexivity.
      + right. left. rewrite (cells_same _ _ M3) in J. split; [apply in_or_app; right; apply in_or_app; left; exact J|].
        split; [unfold eloc; exact N|]. intros _ E. apply in_cells in J. destruct J as (o&ob&ky&x&_&_&_&->). cbn [fst] in E. symmetry in E.
        exact (var_cell _ _ (o,ky) E).
    - assert (J : In h (Hall e g sg O)) by (apply in_or_app; right; apply in_or_app; right; exact I).
      destruct (fr_rest _ _ _ _ _ _ F h I) as [c Ec]. right. left. split; [exact J|].
      split; [rewrite Ec; apply var_not_cell|]. intros _. apply (proj2 (proj2 (fr_sep _ _ _ _ _ _ F)) h w I). apply in_or_app. left. exact Iw. }
  assert (GR : Good ((tr ++ tr1) ++ evs_) /\ Rep ((tr ++ tr1) ++ evs_) (Hall e1 g s4 O)).
  { destruct (kd_eqb k KR) eqn:Kr.
    - assert (k = KR) by (destruct k; try discriminate; reflexivity). subst k. unfold evs_, move_ev.
      assert (Ev : match tk with Some k' => if kd_decays KR k' then k' else KR | None => KR end = KR) by (destruct tk as [[]|]; reflexivity).
      apply (move_raw (tr ++ tr1) (vloc_ (vc g w)) lc0 (vp (vm g) w) (eloc l) (Hall e g sg O) _ G R A Ru).
      intros h I. destruct (Sh _ I) as [->|[(J&N&_)|(T&_)]].
      + right. split; [reflexivity|]. cbn [snd]. apply conv_raw. unfold kind_to. destruct tk as [[]|]; reflexivity.
      + left. auto.
      + unfold is_transfer in T. discriminate.
    - assert (NK : k <> KR) by (intros ->; discriminate).
      apply (move_rep (tr ++ tr1) (vloc_ (vc g w)) lc0 (vp (vm g) w) (eloc l) k l0 lam f tk (Hall e g sg O) _ G R A Ru Src NK).
      intros h I. destruct (Sh _ I) as [->|[?|?]]; [right; left; reflexivity|left; assumption|right; right; assumption]. }
  destruct GR as [G' R'].
  assert (V1 : vm g1 = vm g) by (exact (proj1 S)).
  assert (B2 : books (add_w (emit g1 evs_)) (tr ++ (tr1 ++ evs_))).
  { change (books (emit g1 evs_) (tr ++ (tr1 ++ evs_))). rewrite app_assoc. apply books_emit. exact B. }
  assert (S2 : same_frame g (add_w (emit g1 evs_))) by (eapply same_trans; [exact S|repeat split; cbn; auto]).
  assert (Fc2 : FullC ((tr ++ tr1) ++ evs_) s4).
  { intros q v Ev L. destruct (stored_places _ _ _ _ _ _ (proj1 Ho3) St) as [Here Stay].
    { intros ob_ Ab_. apply Al0. rewrite <- M3. exact Ab_. }
    destruct (pleqb (eloc l) q) eqn:Q.
    - apply pleqb_eq in Q. subst q. destruct l. exact Here.
    - apply Stay. rewrite (cp_objt _ _ M3). apply (Fc0 q v Ev).
      refine (on_move (tr ++ tr1) (vloc_ (vc g w)) lc0 (eloc l) k tk Ru q v _ L). intros ->. rewrite pleqb_refl in Q. discriminate Q. }
  rewrite <- app_assoc in G', R', Fc2.
  exact (new_fr g tr e sg O vs e1 _ (tr1 ++ evs_) s4 F B2 S2 G' R' Sp1 K1 (heap_stored _ _ _ _ _ _ Ho3 St) Fc2).
Qed.

Theorem step_SStore : forall P f pl w e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In w vs ->
  exec_s P (S f) (SStore pl w) e sg = (Some e', sg') -> lives e sg ->
  exists tr', Fr (atom (SStore pl w) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f pl w e e' g sg sg' tr O vs F Iw H Lv0. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (rdt e w (ptk e pl) sg) as [[xe|] s0_] eqn:Er; [|discriminate].
  destruct (rdt_spec _ _ _ _ _ _ Er) as (x & Ex & Nd & Fx & Sx). pose proof (rdt_mem _ _ _ _ _ _ Er) as M0. pose proof M0 as (Mo0&_).
  destruct x as [|k l0 lam fm]; [congruence|].
  assert (E1 : snd xe = env_moved e w k (ptk e pl)). { rewrite Sx, isX_conv. reflexivity. }
  unfold mbind at 1 in H. destruct (res (snd xe) pl s0_) as [[r|] s1] eqn:E; [|discriminate].
  unfold tick, add_write, mbind at 1 2, mmod in H. cbv beta iota in H. unfold mbind at 1 in H.
  match type of H with context [store_cell ?i ?key ?val ?fm0 ?st3] => destruct (store_cell i key val fm0 st3) as [[[]|] s4] eqn:St; [|discriminate] end.
  unfold mret in H. injection H as <- <-.
  assert (HV : vars_held (snd xe) g (Hall e g sg O)).
  { intros v y Hy Dy. rewrite E1 in Hy. apply held_var. eapply env_moved_vars; eauto. exact (proj1 (fr_sep _ _ _ _ _ _ F)). }
  destruct (resolve_fr (snd xe) pl g s0_ r s1 tr (Hall e g sg O) E (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F)
    HV (fr_cells g e sg s0_ O Mo0)) as (g1&lc0&orig&s2&tr1&T&B&S&G&R&Ru&Ms2&M&Fc&Alv_).
  pose proof M as (Mo&_).
  cbn [atom]. rewrite Er, T. unfold mv_var, vkd. rewrite Ex.
  assert (Vw : vc g1 w = vc g w) by (unfold vc; rewrite (proj1 S); reflexivity). rewrite Vw.
  exists (tr1 ++ move_ev (vloc_ (vc g w)) lc0 k (ptk e pl)). rewrite E1.
  eapply (store_move g tr e sg O vs w k l0 lam fm (ptk e pl) g1 tr1 lc0 (fst (fst r)) _ s4 _ (fst xe));
    [exact F|exact Iw|exact Ex|exact B|exact S|exact G|exact R|exact Ru| |exact St|exact Fx| |].
  { cbn [objt]. rewrite Mo. exact Mo0. }
  apply fc_heap with s2.
  - apply Fc. apply fc_heap with sg; [exact (fr_full _ _ _ _ _ _ F)|exact Mo0].
  - rewrite (proj1 Ms2). symmetry. exact Mo0.
  - assert (Lv1 : lives (snd xe) s0_).
    { destruct Lv0 as (L1 & L2 & L3). pose proof M0 as (Mo_&_&_&Ml&Mg&_). unfold lives, aliveat. rewrite Mo_, Ml, Mg.
      split; [|split; assumption]. intros v o A. apply (L1 v). rewrite E1 in A. unfold env_moved in A. destruct (is_transfer k (ptk e pl)); exact A. }
    intros ob A. apply (Alv_ Lv1). rewrite Mo0. exact A.
Qed.

(* ---------- loading from a cell ([SLoad], [SGld]) ---------- *)
Lemma tload_none : forall g lc0 tr q, books g tr -> runs_at tr lc0 q -> look (mem_of tr) q = None -> tload g lc0 = (g, lc0).
Proof. intros g lc0 tr q (E&S&N) [ds R] L. unfold tload. rewrite S, R. unfold mem_of in L. rewrite L. reflexivity. Qed.
Lemma sim_of_conv : forall tk x y, sim x y -> sim (conv tk x) (conv tk y).
Proof. intros tk [|k l lam f] [|k' l' lam' f'] S; cbn [sim] in S.
  - destruct tk; cbn; split; reflexivity.
  - destruct S as [_ N]. destruct k'; try discriminate. destruct tk as [t|]; cbn; [destruct (kd_decays KR t) eqn:D|]; try (split; reflexivity).
  - destruct S as [N _]. destruct k; try discriminate. destruct tk as [t|]; cbn; [destruct (kd_decays KR t) eqn:D|]; try (split; reflexivity).
  - destruct S as [-> ->]. unfold conv. destruct tk as [t|]; [|cbn; auto]. destruct (kd_decays k' t); cbn; auto. Qed.
(** [TraceSem.load_ev] as events: a [&mut] that decays is copied into the fresh binding [nv g] first *)
Definition ld_evs (g:ghost) (a:locus) (v:nat) (k:kd) (tk:option kd) : list event :=
  match k, tk with
  | KM, Some KS => ECopy a (vloc_ (nv g)) :: move_ev (vloc_ (nv g)) (vloc_ (vc g v)) KM (Some KS)
  | _, _ => move_ev a (vloc_ (vc g v)) k tk
  end.
Definition ld_g (g:ghost) (k:kd) (tk:option kd) : ghost := match k, tk with KM, Some KS => snd (gfresh g) | _, _ => g end.
Lemma load_ev_eq : forall g a v k tk, load_ev g a v k tk = emit (ld_g g k tk) (ld_evs g a v k tk).
Proof. intros g a v k tk. destruct k, tk as [[]|]; reflexivity. Qed.
Lemma load_step : forall g tr e sg O vs v k l0 lam f l tk g1 tr1 lc0 s3 sg' y,
  Fr g tr e sg O vs -> In v vs -> books g1 (tr ++ tr1) -> same_frame g g1 -> Good (tr ++ tr1) -> Rep (tr ++ tr1) (Hall e g sg O) ->
  runs_at (tr ++ tr1) lc0 (eloc l) -> cellv sg l = Some (VRef k l0 lam f) -> tk = vtk e v ->
  objt s3 = objt sg -> sim (conv tk (VRef k l0 lam f)) y ->
  ((is_transfer k tk = true /\ del_cell (fst l) (snd l) s3 = (Some tt, sg')) \/ (is_transfer k tk = false /\ objt sg' = objt sg)) ->
  FullC (tr ++ tr1) sg -> (is_transfer k tk = true -> names (snd lc0) = true) ->
  exists g3 tr', (forall g2 lc2, tload g1 lc0 = (g2, lc2) -> g3 = load_ev g2 lc2 v k tk) /\
    Fr g3 (tr ++ tr') (env_set e v y) sg' O vs.
Proof.
  intros g tr e sg O vs v k l0 lam f l tk g1 tr1 lc0 s3 sg' y F Iv B S G R Ru Cv Etk M3 Sy Cs Fc0 Nm.
  destruct (tload g1 lc0) as [g2 lc2] eqn:Tl.
  exists (load_ev g2 lc2 v k tk).
  assert (Ho3 : heap_ok s3) by (eapply heap_same; [exact M3|exact (fr_heap _ _ _ _ _ _ F)]).
  assert (Cell : In (eloc l, VRef k l0 lam f) (Hall e g sg O)).
  { apply in_or_app. right. apply in_or_app. left. apply held_cells. exact Cv. }
  assert (U1 : unused g1 (Hall e g sg O)) by (eapply unused_mono; [exact S|exact (fr_unused _ _ _ _ _ _ F)]).
  (* the load: what reaches the value, and the events *)
  assert (Ld : exists tr2 pa, books g2 (tr ++ (tr1 ++ tr2)) /\ same_frame g g2 /\ Good (tr ++ (tr1 ++ tr2))
      /\ Rep (tr ++ (tr1 ++ tr2)) ((pa, VRef k l0 lam f) :: Hall e g sg O) /\ runs_at (tr ++ (tr1 ++ tr2)) lc2 pa
      /\ (is_transfer k tk = true -> pa = eloc l) /\ (pa = eloc l \/ exists c, pa = own_p c /\ nv g1 <= c /\ c < nv g2)
      /\ FullC (tr ++ (tr1 ++ tr2)) sg).
  { destruct (kd_eqb k KR) eqn:Kr.
    - assert (k = KR) by (destruct k; try discriminate; reflexivity). subst k.
      assert (L : look (mem_of (tr ++ tr1)) (eloc l) = None).
      { pose proof (R _ Cell) as V. unfold val_ok in V. cbn [fst snd] in V. unfold mem_of.
        destruct (look (sm (Trace.st (tr ++ tr1) (length (tr ++ tr1)))) (eloc l)); [discriminate|reflexivity]. }
      rewrite (tload_none g1 lc0 (tr ++ tr1) (eloc l) B Ru L) in Tl. injection Tl as <- <-.
      exists [], (eloc l). rewrite app_nil_r. split; [exact B|]. split; [exact S|]. split; [exact G|].
      split; [intros h [<-|J]; [apply R; exact Cell|apply R; exact J]|]. split; [exact Ru|]. split; [reflexivity|]. split; [left; reflexivity|exact Fc0].
    - assert (NK : k <> KR) by (intros ->; discriminate).
      destruct (tload_ok g1 lc0 g2 lc2 (tr ++ tr1) (Hall e g sg O) (eloc l) k l0 lam f Tl B G R U1 Ru Cell NK)
        as (tr2&pa&B2&S2&G2&R2&Ru2&Where&Kx).
      exists tr2, pa. rewrite app_assoc. split; [exact B2|]. split; [exact (same_trans _ _ _ S S2)|]. split; [exact G2|]. split; [exact R2|].
      split; [exact Ru2|]. split.
      { intros T. apply Kx; [|exact (Nm T)]. unfold is_transfer in T. destruct k; try discriminate; reflexivity. }
      split; [destruct Where as [->|(c&->&L&L2)]; [left; reflexivity|right; exists c; auto]|].
      try rewrite app_assoc; apply (proj2 Kx); [right; exact (cell_place _ _ _ Cv)|exact Fc0]. }
  destruct Ld as (tr2&pa&B2&S2&G2&R2&Ru2&Tp&Where&Fc2).
  assert (V2 : vc g2 v = vc g v) by (unfold vc; rewrite (proj1 S2); reflexivity).
  set (evs_ := ld_evs g2 lc2 v k tk).
  assert (Dst : runs_at (tr ++ (tr1 ++ tr2)) (vloc_ (vc g v)) (vp (vm g) v)) by apply runs_var.
  assert (Pd : pa <> vp (vm g) v).
  { destruct Where as [->|(c&->&L&_)].
    - intros E. symmetry in E. exact (var_cell _ _ _ E).
    - intros E. discriminate E. }
  assert (One : forall h, In h (Hall (env_set e v y) g sg' O) ->
     h = (vp (vm g) v, y) \/ (In h (Hall e g sg O) /\ fst h <> vp (vm g) v /\ (is_transfer k tk = true -> fst h <> eloc l))).
  { intros h I. unfold Hall in I. apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]].
    - assert (J : In h (Hall (env_set e v y) g sg O)) by (apply in_or_app; left; exact I).
      destruct (in_set_all _ _ _ _ _ _ _ _ (fr_sep _ _ _ _ _ _ F) Iv J) as [->|[J' N']]; [left; reflexivity|].
      right. split; [exact J'|]. split; [exact N'|]. intros _ E. apply in_frame in I. destruct I as (u&x&_&->). cbn [fst] in E. exact (var_cell _ _ _ E).
    - right.
      assert (J : In h (h_cells sg) /\ (is_transfer k tk = true -> fst h <> eloc l)).
      { destruct Cs as [(T&D)|(T&Mo)].
        - destruct (emptied _ _ _ _ _ Ho3 D I) as [J N]. rewrite (cells_same _ _ M3) in J. split; [exact J|]. intros _. unfold eloc. exact N.
        - rewrite (cells_same _ _ Mo) in I. split; [exact I|]. intros T'. congruence. }
      destruct J as [J N]. split; [apply in_or_app; right; apply in_or_app; left; exact J|]. split; [|exact N].
      apply in_cells in J. destruct J as (o&ob&ky&x&_&_&_&->). cbn [fst]. intros E. symmetry in E. exact (var_cell _ _ (o,ky) E).
    - right. assert (J : In h (Hall e g sg O)) by (apply in_or_app; right; apply in_or_app; right; exact I).
      destruct (fr_rest _ _ _ _ _ _ F h I) as [c Ec]. split; [exact J|]. split.
      + apply (proj2 (proj2 (fr_sep _ _ _ _ _ _ F)) h v I). apply in_or_app. left. exact Iv.
      + intros _. rewrite Ec. apply var_not_cell. }
  assert (Mv : forall H', (forall h, In h H' -> (In h ((pa, VRef k l0 lam f) :: Hall e g sg O) /\ fst h <> vp (vm g) v /\ (is_transfer k tk = true -> fst h <> pa))
                                          \/ h = (vp (vm g) v, conv tk (VRef k l0 lam f))) ->
     Good ((tr ++ (tr1 ++ tr2)) ++ evs_) /\ Rep ((tr ++ (tr1 ++ tr2)) ++ evs_) H').
  { intros H' Shp.
    assert (Ld_ : (k = KM /\ tk = Some KS) \/ evs_ = move_ev lc2 (vloc_ (vc g v)) k tk).
    { unfold evs_, ld_evs. rewrite V2. destruct k, tk as [[]|]; auto. }
    destruct Ld_ as [[Km Ks]|Ev_].
    { (* a [&mut] that decays: copied into a binding of its own first *)
      set (c := nv g2). set (x := VRef k l0 lam f) in *.
      assert (Ec : evs_ = move_ev lc2 (vloc_ c) KM None ++ move_ev (vloc_ c) (vloc_ (vc g v)) KM (Some KS)).
      { unfold evs_, ld_evs. rewrite Km, Ks, V2. reflexivity. }
      assert (U2 : unused g2 (Hall e g sg O)) by (eapply unused_mono; [exact S2|exact (fr_unused _ _ _ _ _ _ F)]).
      assert (Pc : pa <> vplace c).
      { destruct Where as [->|(c0&->&_&L)]; [intros E; symmetry in E; exact (var_not_cell _ _ E)|intros E; discriminate E]. }
      assert (C1 : Good ((tr ++ (tr1 ++ tr2)) ++ move_ev lc2 (vloc_ c) KM None)
                   /\ Rep ((tr ++ (tr1 ++ tr2)) ++ move_ev lc2 (vloc_ c) KM None) ((vplace c, x) :: (pa, x) :: Hall e g sg O)).
      { apply (move_rep _ lc2 (vloc_ c) pa (vplace c) KM l0 lam f None ((pa, x) :: Hall e g sg O) _ G2 R2 Ru2 (runs_var _ _)).
        - left. unfold x. rewrite Km. reflexivity.
        - discriminate.
        - intros h [<-|I]; [right; left; unfold x; rewrite Km; reflexivity|left]. split; [exact I|]. split; [|discriminate].
          destruct I as [<-|I]; [exact Pc|]. apply (unused_at _ _ _ _ U2 I). unfold c. lia. }
      destruct C1 as [G4 R4]. rewrite Ec, app_assoc.
      apply (move_rep _ (vloc_ c) (vloc_ (vc g v)) (vplace c) (vp (vm g) v) KM l0 lam f (Some KS)
               ((vplace c, x) :: (pa, x) :: Hall e g sg O) H' G4 R4 (runs_var _ _) (runs_var _ _)).
      - left. unfold x. rewrite Km. reflexivity.
      - discriminate.
      - intros h I. destruct (Shp _ I) as [(J&N&_)| ->]; [left; split; [right; exact J|split; [exact N|discriminate]]|right; left].
        unfold x. rewrite Km, Ks. reflexivity. }
    rewrite Ev_. destruct (kd_eqb k KR) eqn:Kr.
    - assert (k = KR) by (destruct k; try discriminate; reflexivity). subst k. unfold move_ev.
      apply (move_raw (tr ++ (tr1 ++ tr2)) lc2 (vloc_ (vc g v)) pa (vp (vm g) v) ((pa, VRef KR l0 lam f) :: Hall e g sg O) H' G2 R2 Ru2 Dst).
      intros h I. destruct (Shp _ I) as [(J&N&_)| ->]; [left; auto|right]. split; [reflexivity|]. cbn [snd]. apply conv_raw. unfold kind_to. destruct tk as [[]|]; reflexivity.
    - assert (NK : k <> KR) by (intros ->; discriminate).
      apply (move_rep (tr ++ (tr1 ++ tr2)) lc2 (vloc_ (vc g v)) pa (vp (vm g) v) k l0 lam f tk ((pa, VRef k l0 lam f) :: Hall e g sg O) H' G2 R2 Ru2 Dst (or_introl eq_refl) NK).
      intros h I. destruct (Shp _ I) as [?| ->]; [left; assumption|right; left; reflexivity]. }
  assert (G' : Good ((tr ++ (tr1 ++ tr2)) ++ evs_)) by (apply (Mv []); intros h []).
  assert (R' : Rep ((tr ++ (tr1 ++ tr2)) ++ evs_) (Hall (env_set e v y) g sg' O)).
  { intros h I. destruct (One _ I) as [->|(J&N&T)].
    - apply (val_sim _ _ _ _ Sy). apply (proj2 (Mv [(vp (vm g) v, conv tk (VRef k l0 lam f))] ltac:(intros h0 [<-|[]]; right; reflexivity))). left. reflexivity.
    - apply (proj2 (Mv [h] ltac:(intros h0 [<-|[]]; left; split; [right; exact J|split; [exact N|intros Tr; rewrite (Tp Tr); exact (T Tr)]]))). left. reflexivity. }
  exists ((tr1 ++ tr2) ++ evs_). split; [intros g2' lc2' E; injection E as <- <-; reflexivity|].
  assert (Bl : books (ld_g g2 k tk) (tr ++ (tr1 ++ tr2))) by (unfold ld_g; destruct k, tk as [[]|]; exact B2).
  assert (B3 : books (load_ev g2 lc2 v k tk) (tr ++ ((tr1 ++ tr2) ++ evs_))) by (rewrite load_ev_eq, app_assoc; apply books_emit; exact Bl).
  assert (S3 : same_frame g (load_ev g2 lc2 v k tk)).
  { eapply same_trans; [exact S2|]. rewrite load_ev_eq; unfold ld_g. destruct k, tk as [[]|]; repeat split; cbn; auto. }
  assert (Fc3 : FullC ((tr ++ (tr1 ++ tr2)) ++ evs_) sg').
  { assert (K : ekeep (tr ++ (tr1 ++ tr2)) evs_).
    { unfold evs_, ld_evs. rewrite V2. destruct k, tk as [[]|];
        first [ eapply ek_move; [apply runs_var|apply vplace_odd]
              | match goal with |- ekeep _ (ECopy ?x ?y :: ?r) => change (ECopy x y :: r) with ([ECopy x y] ++ r) end;
                apply ek_app; [eapply ek_copy; [apply runs_var|apply vplace_odd]|eapply ek_move; [apply runs_var|apply vplace_odd]] ]. }
    intros q w Ev L. pose proof (Fc2 q w Ev (K q w Ev L)) as I. destruct Cs as [(T&D)|(T&Mo)].
    - apply (emptied_places _ _ _ _ (proj1 Ho3) D); [rewrite (cp_objt _ _ M3); exact I|]. intros Q.
      assert (Ql : q = eloc l) by (rewrite Q; destruct l; reflexivity). clear Q. exfalso.
      assert (Ee : evs_ = [EMove lc2 (vloc_ (vc g v))]).
      { unfold is_transfer, kind_to in T. unfold evs_, ld_evs. rewrite V2. destruct k; try discriminate T;
        (destruct tk as [[]|]; cbn in T |- *; try discriminate T; reflexivity). }
      rewrite Ee, mem_snoc in L. cbn [exec1 sm] in L. fold (here (tr ++ (tr1 ++ tr2)) lc2) in L.
      fold (here (tr ++ (tr1 ++ tr2)) (vloc_ (vc g v))) in L. rewrite (runs_here _ _ _ Ru2), (Tp T), (runs_here _ _ _ Dst) in L.
      assert (Ne : pleqb (vp (vm g) v) q = false) by (rewrite Ql; apply pleqb_neq; apply var_cell).
      destruct (look (sm (Trace.st (tr ++ (tr1 ++ tr2)) (length (tr ++ (tr1 ++ tr2))))) (eloc l)).
      + rewrite look_put, Ne, look_del, Ql, pleqb_refl in L. discriminate L.
      + cbn [put] in L. rewrite !look_del, Ql, pleqb_refl in L. destruct (pleqb (vp (vm g) v) (eloc l)); discriminate L.
    - rewrite (cp_objt _ _ Mo). exact I. }
  rewrite <- app_assoc in G', R', Fc3.
  apply (new_fr g tr e sg O vs (env_set e v y) _ ((tr1 ++ tr2) ++ evs_) sg' F B3 S3 G' R').
  - apply sep_set; [exact (fr_sep _ _ _ _ _ _ F)|exact Iv].
  - intros u J. eapply keys_set; [exact (proj1 (fr_sep _ _ _ _ _ _ F))|exact Iv|exact J].
  - destruct Cs as [(_&D)|(_&Mo)]; [eapply heap_emptied; eauto|eapply heap_same; [exact Mo|exact (fr_heap _ _ _ _ _ _ F)]].
  - exact Fc3.
Qed.

Theorem step_SLoad : forall P f v pl e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs ->
  exec_s P (S f) (SLoad v pl) e sg = (Some e', sg') ->
  (forall r s1 ob k l lam f0, res e pl sg = (Some r, s1) -> alook (objt s1) (fst (fst (fst r))) = Some ob ->
     plook (cells ob) (snd (fst (fst r))) = Some (VRef k l lam f0) -> is_transfer k (vtk e v) = true -> exists o p, pl = PObj o p) ->
  exists tr', Fr (atom (SLoad v pl) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v pl e e' g sg sg' tr O vs F Iv H Nt. cbn [exec_s] in H. unfold mbind at 1 in H. destruct (res e pl sg) as [[r|] s1] eqn:E; [|discriminate].
  destruct (resolve_fr e pl g sg r s1 tr (Hall e g sg O) E (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F)
    (fr_vars _ _ _ _ _ _ F) (fr_cells g e sg sg O eq_refl)) as (g1&lc0&orig&s2&tr1&T&B&S&G&R&Ru&M2&M&Fc&Alv_).
  pose proof M as (Mo&_). pose proof M2 as (Mo2&_).
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|] eqn:Ob; [|discriminate].
  destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold deadderef in H; discriminate].
  destruct (plook (cells ob) (snd (fst (fst r)))) as [[|k l0 lam f0]|] eqn:Pl; try (unfold mabort in H; discriminate).
  assert (Nm : is_transfer k (vtk e v) = true -> names (snd lc0) = true).
  { intros Tr_. destruct (Nt _ _ _ _ _ _ _ eq_refl Ob Pl Tr_) as (o9&p9&->). clear -T. unfold tplace, chosen in T. cbn [elems_pl] in T. unfold mbind in T.
    destruct (elems p9 sg) as [[p'|] s9]; unfold mret in T; cbn [tres] in T; injection T as _ <- _ _; apply names_F. }
  set (l := fst (fst r)) in *.
  assert (Cv : cellv sg l = Some (VRef k l0 lam f0)). { unfold cellv. rewrite Mo in Ob. rewrite Ob, Al. exact Pl. }
  assert (Cv2 : cellv s2 l = Some (VRef k l0 lam f0)). { unfold cellv. rewrite Mo2. rewrite Mo in Ob. rewrite Ob, Al. exact Pl. }
  unfold mbind at 1, tick in H. cbv beta iota in H. unfold mbind at 1 in H.
  match type of H with context [match ?m ?st3 with _ => _ end] => destruct (m st3) as [[cell'|] s4] eqn:EL; [|discriminate] end.
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  set (tk := vtk e v) in *. set (y := conv tk cell').
  match type of EL with _ ?st3 = _ => set (s3 := st3) in * end.
  assert (M3 : objt s3 = objt sg) by (cbn [s3 objt]; exact Mo).
  (* the two cases: the value leaves the cell, or it stays *)
  destruct (conv tk (VRef k l0 lam f0)) as [|kc cl lamc cf] eqn:Cn.
  { exfalso. unfold conv in Cn. destruct tk as [k'|]; [destruct (kd_decays k k')|]; discriminate. }
  assert (Tr : is_transfer k tk = xfer tk (VRef k l0 lam f0)) by (symmetry; apply isX_conv).
  assert (Sy : forall lam2, sim (conv tk (VRef k l0 lam f0)) (conv tk (VRef kc cl lam2 cf))).
  { intros lam2. assert (Q : conv tk (conv tk (VRef k l0 lam f0)) = conv tk (VRef k l0 lam f0)) by apply conv_conv.
    rewrite <- Q at 1. apply sim_of_conv. rewrite Cn. split; reflexivity. }
  assert (Cs : (exists lam2, cell' = VRef kc cl lam2 cf) /\ exists s6, objt s4 = objt s6 /\
    ((is_transfer k tk = true /\ del_cell (fst l) (snd l) s3 = (Some tt, s6)) \/ (is_transfer k tk = false /\ objt s6 = objt sg))).
  { rewrite Tr. match type of EL with context [if ?c then _ else _] => change c with (xfer tk (VRef k l0 lam f0)) in EL end.
    destruct (xfer tk (VRef k l0 lam f0)).
    - unfold mbind in EL. destruct (del_cell (fst l) (snd l) s3) as [[[]|] s5] eqn:D; [|discriminate].
      unfold add_write, mmod, mret in EL. cbv beta iota in EL. injection EL as <- <-. split; [eauto|]. exists s5. split; [reflexivity|]. left. split; reflexivity.
    - unfold mret in EL. injection EL as <- <-. split; [eauto|]. exists s3. split; [reflexivity|]. right. split; [reflexivity|exact M3]. }
  destruct Cs as [[lam2 Ec] (s6 & O6 & Cs)].
  assert (Sy2 : sim (conv tk (VRef k l0 lam f0)) y) by (unfold y; rewrite Ec; apply Sy).
  assert (Fc1 : FullC (tr ++ tr1) sg).
  { apply fc_heap with s2; [exact (Fc (fr_full _ _ _ _ _ _ F))|symmetry; exact Mo2]. }
  destruct (load_step g tr e sg O vs v k l0 lam f0 l tk g1 tr1 lc0 s3 s6 y F Iv B S G R Ru Cv eq_refl M3 Sy2 Cs Fc1 Nm) as (g3&tr'&At&F').
  apply (same_heap_fr _ _ _ _ _ _ s4 O6) in F'.
  exists tr'. cbn [atom]. rewrite T. fold l. rewrite Cv2.
  destruct (tload g1 lc0) as [g2 lc2] eqn:Tl. fold tk. rewrite <- (At g2 lc2 eq_refl).
  match goal with |- context [if ?c then _ else _] => destruct c end; try exact F'; destruct F'; constructor; assumption.
Qed.

(* ---------- the small statements ---------- *)

Theorem step_SKill : forall P f v e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> exec_s P (S f) (SKill v) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SKill v) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v e e' g sg sg' tr O vs F Iv H. cbn [exec_s] in H. cbn [atom].
  destruct (alook (ev e) v) as [x|] eqn:E; unfold mret in H; injection H as <- <-.
  - destruct x as [|kx lx lamx fx].
    { (* uninitialized already: nothing happens *)
      exists []. rewrite app_nil_r.
      assert (A : forall l:list (nat*val), alook l v = Some VDead -> aset l v VDead = l).
      { induction l as [|[a y] r IH]; intro Q; [discriminate Q|]. cbn in Q |- *. destruct (Nat.eqb_spec a v) as [->|]; [injection Q as ->; reflexivity|rewrite IH; auto]. }
      replace (env_set e v VDead) with e; [exact F|]. destruct e. unfold env_set. cbn in E |- *. rewrite (A _ E). reflexivity. }
    assert (W : forall H', (forall h, In h H' -> h = (vp (vm g) v, VDead) \/ (In h (Hall e g sg O) /\ fst h <> vp (vm g) v)) ->
      Good (tr ++ [EWrite (vloc_ (vc g v))]) /\ Rep (tr ++ [EWrite (vloc_ (vc g v))]) H').
    { intros H' Sh. apply (write_rep tr (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) H' (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (runs_var _ _)).
      intros h I. destruct (Sh _ I) as [->|[J N]]; [right; split; reflexivity|left; auto]. }
    exists [EWrite (vloc_ (vc g v))]. apply (set_fr g tr e sg O vs v VDead _ _ sg F Iv).
    + apply books_emit. exact (fr_books _ _ _ _ _ _ F).
    + repeat split; cbn; auto.
    + apply (W []). intros h [].
    + intros H' Sh. apply (W H'). exact Sh.
    + reflexivity.
    + apply fc_same with sg; [exact (fr_full _ _ _ _ _ _ F)|apply ek_write|reflexivity].
  - exists []. rewrite app_nil_r. exact F.
Qed.

(* ---------- [SCopy]: copy, transfer, decay, `%` ---------- *)
Theorem step_SCopy : forall P f v w e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> In w vs ->
  exec_s P (S f) (SCopy v w) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SCopy v w) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v w e e' g sg sg' tr O vs F Iv Iw H. cbn [exec_s] in H. unfold mbind in H.
  destruct (rdt e w (vtk e v) sg) as [[xe|] s1] eqn:Er; [|discriminate].
  destruct (rdt_spec _ _ _ _ _ _ Er) as (x & Ex & Nd & Fx & Sx). destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  pose proof (rdt_mem _ _ _ _ _ _ Er) as (Mo&_). destruct x as [|k l0 lam fm]; [congruence|].
  set (tk := vtk e v) in *.
  assert (E1 : snd xe = env_moved e w k tk). { rewrite Sx, isX_conv. reflexivity. }
  assert (Vt : vtk (snd xe) v = tk). { rewrite E1. unfold env_moved. destruct (is_transfer k tk); reflexivity. }
  rewrite Vt, Fx, conv_conv, E1. cbn [atom]. unfold mv_var, vkd. rewrite Ex. fold tk.
  set (e1 := env_moved e w k tk). set (evs_ := move_ev (vloc_ (vc g w)) (vloc_ (vc g v)) k tk).
  assert (Sp : separate e (vm g) vs O) by exact (fr_sep _ _ _ _ _ _ F).
  assert (Sp1 : separate e1 (vm g) vs O).
  { unfold e1, env_moved. destruct (is_transfer k tk); [apply sep_set; assumption|assumption]. }
  assert (K1 : forall u, In u (keys e1 vs) -> In u (keys e vs)).
  { intros u J. unfold e1, env_moved in J. destruct (is_transfer k tk); [|exact J]. eapply keys_set; [exact (proj1 Sp)|exact Iw|exact J]. }
  assert (Src : In (vp (vm g) w, VRef k l0 lam fm) (Hall e g sg O)) by (apply held_var; exact Ex).
  assert (Sh : forall h, In h (Hall (env_set e1 v (conv tk (VRef k l0 lam fm))) g sg O) ->
     h = (vp (vm g) v, conv tk (VRef k l0 lam fm)) \/
     (In h (Hall e g sg O) /\ fst h <> vp (vm g) v /\ (is_transfer k tk = true -> fst h <> vp (vm g) w)) \/
     (is_transfer k tk = true /\ fst h = vp (vm g) w /\ vp (vm g) w <> vp (vm g) v /\ managed_val (snd h) = false)).
  { intros h I. destruct (in_set_all _ _ _ _ _ _ _ _ Sp1 Iv I) as [->|[J N]]; [left; reflexivity|].
    unfold e1, env_moved in J. destruct (is_transfer k tk) eqn:T.
    - destruct (in_set_all _ _ _ _ _ _ _ _ Sp Iw J) as [->|[J' N']].
      + right. right. split; [reflexivity|]. split; [reflexivity|]. split; [exact N|reflexivity].
      + right. left. split; [exact J'|]. split; [exact N|]. intros _. exact N'.
    - right. left. split; [exact J|]. split; [exact N|discriminate]. }
  assert (A : runs_at tr (vloc_ (vc g w)) (vp (vm g) w)) by apply runs_var.
  assert (Bv : runs_at tr (vloc_ (vc g v)) (vp (vm g) v)) by apply runs_var.
  assert (GR : forall H', (forall h, In h H' -> In h (Hall (env_set e1 v (conv tk (VRef k l0 lam fm))) g sg O)) ->
     Good (tr ++ evs_) /\ Rep (tr ++ evs_) H').
  { intros H' Sub. pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R.
    destruct (kd_eqb k KR) eqn:Kr.
    - assert (k = KR) by (destruct k; try discriminate; reflexivity). subst k. unfold evs_, move_ev.
      apply (move_raw tr (vloc_ (vc g w)) (vloc_ (vc g v)) (vp (vm g) w) (vp (vm g) v) (Hall e g sg O) H' G R A Bv).
      intros h I. destruct (Sh _ (Sub _ I)) as [->|[(J&N&_)|(T&_)]].
      + right. split; [reflexivity|]. cbn [snd]. apply conv_raw. unfold kind_to. destruct tk as [[]|]; reflexivity.
      + left. auto.
      + unfold is_transfer in T. discriminate.
    - assert (NK : k <> KR) by (intros ->; discriminate).
      apply (move_rep tr (vloc_ (vc g w)) (vloc_ (vc g v)) (vp (vm g) w) (vp (vm g) v) k l0 lam fm tk (Hall e g sg O) H' G R A Bv Src NK).
      intros h I. destruct (Sh _ (Sub _ I)) as [->|[?|?]]; [right; left; reflexivity|left; assumption|right; right; assumption]. }
  exists evs_.
  assert (B2 : books (emit g evs_) (tr ++ evs_)) by (apply books_emit; exact (fr_books _ _ _ _ _ _ F)).
  apply (new_fr g tr e sg O vs (env_set e1 v (conv tk (VRef k l0 lam fm))) _ evs_ s1 F B2).
  - repeat split; cbn; auto.
  - apply (GR []). intros h [].
  - intros h I. assert (J : In h (Hall (env_set e1 v (conv tk (VRef k l0 lam fm))) g sg O)).
    { unfold Hall in *. rewrite (cells_same _ _ Mo) in I. exact I. }
    apply (proj2 (GR [h] ltac:(intros h0 [<-|[]]; exact J))). left. reflexivity.
  - apply sep_set; assumption.
  - intros u J. apply K1. eapply keys_set; [exact (proj1 Sp1)|exact Iv|exact J].
  - eapply heap_same; [exact Mo|exact (fr_heap _ _ _ _ _ _ F)].
  - apply fc_same with sg; [exact (fr_full _ _ _ _ _ _ F)| |exact Mo]. unfold evs_. eapply ek_move; [apply runs_var|apply vplace_odd].
Qed.

(* ---------- [%]: [SUnm], [SRaw], [SMng] ---------- *)
Lemma unmanaged_to : forall g tr e sg O vs v y g' tr' sg', Fr g tr e sg O vs -> In v vs -> books g' (tr ++ tr') -> same_frame g g' ->
  managed_val y = false -> (forall h, In h (h_cells sg') -> In h (h_cells sg)) -> heap_ok sg' ->
  (forall H', (forall h, In h H' -> (In h (Hall e g sg O) /\ fst h <> vp (vm g) v) \/ (fst h = vp (vm g) v /\ managed_val (snd h) = false)) ->
              Good (tr ++ tr') /\ Rep (tr ++ tr') H') ->
  FullC (tr ++ tr') sg' -> Fr g' (tr ++ tr') (env_set e v y) sg' O vs.
Proof.
  intros g tr e sg O vs v y g' tr' sg' F Iv B S My Sub Ho W Fc.
  apply (new_fr g tr e sg O vs (env_set e v y) g' tr' sg' F B S).
  - apply (W []). intros h [].
  - intros h I. apply (proj2 (W [h] ltac:(
      intros h0 [<-|[]]; unfold Hall in I; apply in_app_or in I; destruct I as [I|I];
      [ assert (J : In h (Hall (env_set e v y) g sg O)) by (apply in_or_app; left; exact I);
        destruct (in_set_all _ _ _ _ _ _ _ _ (fr_sep _ _ _ _ _ _ F) Iv J) as [->|?]; [right; split; [reflexivity|exact My]|left; assumption]
      | left; apply in_app_or in I; destruct I as [I|I];
        [ apply Sub in I; split; [apply in_or_app; right; apply in_or_app; left; exact I|];
          apply in_cells in I; destruct I as (o&ob&ky&x&_&_&_&->); cbn [fst]; intros Q; symmetry in Q; exact (var_cell _ _ (o,ky) Q)
        | split; [apply in_or_app; right; apply in_or_app; right; exact I|];
          apply (proj2 (proj2 (fr_sep _ _ _ _ _ _ F)) h v I); apply in_or_app; left; exact Iv ] ]))). left. reflexivity.
  - apply sep_set; [exact (fr_sep _ _ _ _ _ _ F)|exact Iv].
  - intros u J. eapply keys_set; [exact (proj1 (fr_sep _ _ _ _ _ _ F))|exact Iv|exact J].
  - exact Ho.
  - exact Fc.
Qed.
Lemma conv_KR : forall tk l lam f, conv tk (VRef KR l lam f) = VRef KR l lam f.
Proof. intros [[]|] l lam f; reflexivity. Qed.

Theorem step_SUnm : forall P f v w e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> exec_s P (S f) (SUnm v w) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SUnm v w) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v w e e' g sg sg' tr O vs F Iv H. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (rd e w false sg) as [[[x e1]|] s1] eqn:Er; [|discriminate].
  destruct (rd_spec _ _ _ _ _ _ Er) as (Ex&Nd&(Mo&_)).
  assert (E1 : e1 = e). { unfold rd in Er. rewrite Ex in Er. destruct x; [congruence|]. unfold mbind, tick, add_use, mmod, mret in Er. cbv beta iota zeta delta [andb] in Er. injection Er. intros; match goal with E : e = _ |- _ => symmetry; exact E end. }
  subst e1. destruct (any_place_run (vloc x) s1) as (pl0&c0&Ap). cbn [fst] in H. unfold mbind in H. rewrite Ap in H. unfold freshM in H.
  cbv beta iota in H. destruct (define_spec _ _ _ _ _ _ H) as [-> ->]. cbn [snd fst]. rewrite conv_KR. cbn [atom].
  pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R.
  destruct (read_step tr (vloc_ (vc g w)) (vp (vm g) w) (Hall e g sg O) G R (runs_var _ _)) as [G1 R1].
  exists [ERead (vloc_ (vc g w)); EWrite (vloc_ (vc g v))].
  eapply (unmanaged_to g tr e sg O vs v _ _ _ _ F Iv).
  - apply books_emit. exact (fr_books _ _ _ _ _ _ F).
  - repeat split; cbn; auto.
  - reflexivity.
  - cbn [objt set_ch]. intros h I. unfold h_cells in *. cbn [objt set_ch] in I. rewrite Mo in I. exact I.
  - eapply heap_same; [|exact (fr_heap _ _ _ _ _ _ F)]. cbn [objt set_ch]. exact Mo.
  - intros H' Sh. change [ERead (vloc_ (vc g w)); EWrite (vloc_ (vc g v))] with ([ERead (vloc_ (vc g w))] ++ [EWrite (vloc_ (vc g v))]). rewrite app_assoc.
    apply (write_rep _ (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) H' G1 R1); [apply runs_var|].
    intros h I. destruct (Sh _ I); auto.
  - apply fc_same with sg; [exact (fr_full _ _ _ _ _ _ F)|apply ek_rw|cbn [objt set_ch]; exact Mo].
Qed.
Theorem step_SRaw : forall P f v s e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> exec_s P (S f) (SRaw v s) e sg = (Some e', sg') ->
  (forall o ob, In (o,ob) (objt sg) -> o <= nid sg) ->
  exists tr', Fr (atom (SRaw v s) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v s e e' g sg sg' tr O vs F Iv H Hn. cbn [exec_s] in H. unfold mbind in H. destruct (choose_any_run sg) as (t0&c0&Ec). rewrite Ec in H.
  unfold mkobj in H. cbv beta iota in H.
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->]. rewrite conv_KR. cbn [atom].
  pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R. destruct (fr_heap _ _ _ _ _ _ F) as [N C].
  exists [EWrite (vloc_ (vc g v))]. eapply (unmanaged_to g tr e sg O vs v _ _ _ _ F Iv).
  - apply books_emit. exact (fr_books _ _ _ _ _ _ F).
  - repeat split; cbn; auto.
  - reflexivity.
  - intros h I. apply in_cells in I. destruct I as (o&ob&ky&x&J&A&K&->). cbn [objt set_ch] in J. destruct (in_aset _ _ _ _ _ N J) as [[_ ->]|[_ J']]; [destruct K|].
    apply in_cells. exists o, ob, ky, x. auto.
  - split; cbn [objt set_ch]; [apply nodup_aset; exact N|]. intros o ob J. destruct (in_aset _ _ _ _ _ N J) as [[_ ->]|[_ J']]; [constructor|eauto].
  - intros H' Sh. apply (write_rep tr (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) H' G R (runs_var _ _)). intros h I. destruct (Sh _ I); auto.
  - apply fc_keep with sg; [exact (fr_full _ _ _ _ _ _ F)|apply ek_write|]. intros q I. apply cp_out in I as (o&ob&k&x&J&A&K&->).
    apply cp_in with ob x; [|exact A|exact K]. cbn [objt set_ch]. apply in_aset_keeps; [exact J|]. pose proof (Hn _ _ J). cbn [nid set_ch]. lia.
Qed.
Lemma wild_rep : forall tr dst pd k l lam f H H', Good tr -> Rep tr H -> runs_at tr dst pd -> k <> KR ->
  (forall h, In h H' -> (In h H /\ fst h <> pd) \/ h = (pd, VRef k l lam f)) ->
  Good (tr ++ [EWild dst (tribe_of k) (eloc l)]) /\ Rep (tr ++ [EWild dst (tribe_of k) (eloc l)]) H'.
Proof.
  intros tr dst pd k l lam f H H' G R D NK S. set (e := EWild dst (tribe_of k) (eloc l)). pose proof (runs_here _ _ _ D) as Hd. split.
  - apply good_snoc; [exact G| |discriminate]. destruct D as [ds D]. subst e. cbn [main_accs map fst]. intros lc1 [<-|[]]. rewrite D. discriminate.
  - assert (M : forall q, look (mem_of (tr ++ [e])) q = if pleqb pd q then Some (length tr) else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. subst e. cbn [exec1 sm]. rewrite look_put. fold (here tr dst). rewrite Hd. reflexivity. }
    apply step_general with H; [exact R|]. intros [q x] I. destruct (S _ I) as [[J N]|E].
    + left. split; [exact J|]. cbn [fst] in *. rewrite M, pleqb_neq by congruence. reflexivity.
    + right. injection E as -> ->. apply new_val.
      * unfold tok. rewrite nth_new. reflexivity.
      * rewrite M, pleqb_refl. reflexivity.
      * exact NK.
      * rewrite des_new. subst e. cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * unfold excl. rewrite nth_new. subst e. destruct k; try reflexivity; congruence.
      * unfold stor. rewrite nth_new. subst e. destruct k; try reflexivity; congruence.
Qed.

(* ---------- [SLit], [SMng] ---------- *)
Lemma after_def_new : forall g tr e sg O vs v k tk mk l lam f gx s',
  Fr g tr e sg O vs -> In v vs -> k <> KR -> books gx tr -> same_frame g gx -> objt s' = objt sg ->
  (forall d pd H', runs_at tr d pd -> (forall h, In h H' -> (In h (Hall e g sg O) /\ fst h <> pd) \/ h = (pd, VRef k l lam f)) ->
                   Good (tr ++ mk d) /\ Rep (tr ++ mk d) H') ->
  (forall d pd, runs_at tr d pd -> Nat.odd (fst pd) = true -> ekeep tr (mk d)) ->
  exists tr', Fr (def_new gx v k tk mk) (tr ++ tr') (env_set e v (conv tk (VRef k l lam f))) s' O vs.
Proof.
  intros g tr e sg O vs v k tk mk l lam f gx s' F Iv NK B S E Mk Ek.
  assert (U : unused gx (Hall e g sg O)) by (eapply unused_mono; [exact S|exact (fr_unused _ _ _ _ _ _ F)]).
  destruct (def_new_ok gx v k tk mk tr (Hall e g sg O) l lam f B (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) U NK Mk Ek) as (tr'&B2&S2&G2&R2&E2).
  exists tr'. apply (set_fr g tr e sg O vs v _ _ tr' s' F Iv B2).
  - eapply same_trans; [exact S|exact S2].
  - exact G2.
  - intros H' Sh. apply R2. intros h I. replace (vm gx) with (vm g) by (symmetry; exact (proj1 S)). exact (Sh h I).
  - exact E.
  - apply fc_same with sg; [exact (fr_full _ _ _ _ _ _ F)|exact E2|exact E].
Qed.
Theorem step_SLit : forall P f v e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> exec_s P (S f) (SLit v) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SLit v) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v e e' g sg sg' tr O vs F Iv H. cbn [exec_s] in H. unfold mbind, mget in H. destruct (define_spec _ _ _ _ _ _ H) as [-> ->]. cbn [atom].
  apply (after_def_new g tr e sg O vs v KS (vtk e v) _ (litid sg, []) [] (FN (litid sg)) g sg F Iv).
  - discriminate.
  - exact (fr_books _ _ _ _ _ _ F).
  - apply same_refl.
  - reflexivity.
  - intros d pd H' D Sh. apply (make_rep tr d (oobj (litid sg), []) pd (eloc (litid sg, [])) KS (litid sg, []) [] (FN (litid sg)) (Hall e g sg O) H'
      (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) D).
    + exists []. reflexivity.
    + discriminate.
    + reflexivity.
    + exact Sh.
  - intros d pd D Od. eapply ek_make; eassumption.
Qed.
Theorem step_SMng : forall P f v k r e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> exec_s P (S f) (SMng v k r) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SMng v k r) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v k r e e' g sg sg' tr O vs F Iv H. cbn [exec_s] in H. destruct (alook (ev e) r) as [[|kx lx lamx fx]|] eqn:Er; try (unfold mabort in H; discriminate).
  cbn [vloc] in H. unfold mbind at 1, getobj in H. destruct (alook (objt sg) (fst lx)) as [ob|] eqn:Ob; [|discriminate].
  unfold mbind at 1 in H.
  match type of H with context [match ?m sg with _ => _ end] => destruct (m sg) as [[u|] s1] eqn:E1; [|discriminate] end.
  assert (M1 : objt s1 = objt sg).
  { match type of E1 with (if ?c then _ else _) _ = _ => destruct c end; unfold set_prem, mmod, mret in E1; inversion E1; reflexivity. }
  (* the vouching for the type changes nothing where the run goes on *)
  unfold mbind at 1, mget in H. unfold mbind at 1 in H.
  match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u2|] s1v] eqn:Sv; [|discriminate] end.
  assert (s1v = s1).
  { destruct k; try (destruct (vouches e r s1 lx); [|unfold mbind, set_prem, mmod, mabort in Sv; discriminate Sv]); unfold mret in Sv; injection Sv; auto. }
  subst s1v.
  unfold mbind at 1, bump_mng, modobj in H. destruct (alook (objt s1) (fst lx)) as [ob1|] eqn:Ob1; [|discriminate].
  unfold mbind at 1, freshM in H. cbv beta iota in H. unfold mbind in H.
  match type of H with context [match ?m ?st2 with _ => _ end] => destruct (m st2) as [[lam|] s3] eqn:EL; [|discriminate] end.
  assert (C3 : h_cells s3 = h_cells sg \/ (forall h, In h (h_cells s3) -> In h (h_cells sg))).
  { right. intros h I. assert (Q : objt s3 = aset (objt s1) (fst lx) {| alive := alive ob1; cells := cells ob1; mngc := S (mngc ob1); named := named ob1; sby := sby ob1 |}).
    { destruct k; unfold newlease in EL; unfold mbind, tick, mret in EL; cbv beta iota in EL; injection EL as _ <-; reflexivity. }
    destruct (fr_heap _ _ _ _ _ _ F) as [N _]. apply in_cells in I. destruct I as (o&ob'&ky&x&J&A&K&->). rewrite Q, M1 in J.
    destruct (in_aset _ _ _ _ _ N J) as [[-> ->]|[_ J']].
    - cbn [alive cells] in A, K. apply in_cells. exists (fst lx), ob1, ky, x. split; [rewrite <- M1; apply alook_some_in; exact Ob1|auto].
    - apply in_cells. exists o, ob', ky, x. auto. }
  assert (Hp : heap_ok s3).
  { destruct (fr_heap _ _ _ _ _ _ F) as [N C].
    assert (Q : objt s3 = aset (objt s1) (fst lx) {| alive := alive ob1; cells := cells ob1; mngc := S (mngc ob1); named := named ob1; sby := sby ob1 |}).
    { destruct k; unfold newlease in EL; unfold mbind, tick, mret in EL; cbv beta iota in EL; injection EL as _ <-; reflexivity. }
    split; rewrite Q, M1; [apply nodup_aset; exact N|]. intros o ob' J. destruct (in_aset _ _ _ _ _ N J) as [[_ ->]|[_ J']]; [|eauto].
    cbn [cells]. eapply C. rewrite <- M1. apply alook_some_in. exact Ob1. }
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  (* the objects changed only in the count: the frame first *)
  assert (Ff : forall vv y g' tr', In vv vs -> books g' (tr ++ tr') -> same_frame g g' -> Good (tr ++ tr') ->
    (forall H', (forall h, In h H' -> h = (vp (vm g) vv, y) \/ (In h (Hall e g sg O) /\ fst h <> vp (vm g) vv)) -> Rep (tr ++ tr') H') ->
    ekeep tr tr' ->
    Fr g' (tr ++ tr') (env_set e vv y) s3 O vs).
  { assert (Cp : forall q, In q (cplaces sg) -> In q (cplaces s3)).
    { intros q I. apply cp_out in I as (o&ob'&k0&x0&J&A&K&->).
      assert (Q : objt s3 = aset (objt s1) (fst lx) {| alive := alive ob1; cells := cells ob1; mngc := S (mngc ob1); named := named ob1; sby := sby ob1 |}).
      { destruct k; unfold newlease in EL; unfold mbind, tick, mret in EL; cbv beta iota in EL; injection EL as _ <-; reflexivity. }
      destruct (Nat.eq_dec o (fst lx)) as [->|Ne].
      - assert (ob' = ob1) as ->.
        { destruct (fr_heap _ _ _ _ _ _ F) as [N _]. rewrite M1 in Ob1. clear - N J Ob1. induction (objt sg) as [|[b z] r IH]; [destruct J|].
          cbn [map fst] in N. inversion N as [|? ? Nb Nr]; subst. cbn [alook] in Ob1. destruct (Nat.eqb b (fst lx)) eqn:Qb.
          + apply Nat.eqb_eq in Qb. subst b. injection Ob1 as ->. destruct J as [J|J]; [injection J; auto|]. exfalso. apply Nb. apply (in_map fst _ _ J).
          + destruct J as [J|J]; [injection J as -> ->; rewrite Nat.eqb_refl in Qb; discriminate|]. exact (IH Ob1 J Nr). }
        eapply cp_in; [rewrite Q; apply in_aset_has| |exact K]. exact A.
      - apply cp_in with ob' x0; [rewrite Q, M1; apply in_aset_keeps; assumption|exact A|exact K]. }
    intros vv y g' tr' Ivv B S G R Ek. apply (new_fr g tr e sg O vs (env_set e vv y) g' tr' s3 F B S G).
    - intros h I. assert (J : In h (Hall (env_set e vv y) g sg O)).
      { unfold Hall in *. apply in_app_or in I. apply in_or_app. destruct I as [I|I]; [auto|right]. apply in_app_or in I. apply in_or_app. destruct I as [I|I]; [left|auto].
        destruct C3 as [Q|Q]; [rewrite <- Q; exact I|apply Q; exact I]. }
      apply (R [h]); [|left; reflexivity]. intros h0 [<-|[]]. eapply in_set_all; [exact (fr_sep _ _ _ _ _ _ F)|exact Ivv|exact J].
    - apply sep_set; [exact (fr_sep _ _ _ _ _ _ F)|exact Ivv].
    - intros w J. eapply keys_set; [exact (proj1 (fr_sep _ _ _ _ _ _ F))|exact Ivv|exact J].
    - exact Hp.
    - apply fc_keep with sg; [exact (fr_full _ _ _ _ _ _ F)|exact Ek|exact Cp]. }
  cbn [atom]. rewrite Er. cbn [vloc].
  pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R.
  destruct k; try (
    match goal with |- context [def_new ?gx v ?kk (vtk e v) ?mk] =>
      assert (NKR : kk <> KR) by discriminate;
      assert (Bx : books gx tr) by exact (fr_books _ _ _ _ _ _ F);
      assert (Sx : same_frame g gx) by (repeat split; cbn; auto);
      assert (Ux : unused gx (Hall e g sg O)) by (eapply unused_mono; [exact Sx|exact (fr_unused _ _ _ _ _ _ F)]);
      destruct (def_new_ok gx v kk (vtk e v) mk tr (Hall e g sg O) lx lam (FM (Datatypes.S (nm s1))) Bx G R Ux NKR) as (tr'&B2&S2&G2&R2&E2)
    end;
    [ intros d pd H' D Sh; apply (wild_rep tr d pd _ lx lam (FM (Datatypes.S (nm s1))) (Hall e g sg O) H' G R D NKR Sh)
    | intros d pd D Od; eapply ek_wild; eassumption
    | exists tr'; apply (Ff v _ _ tr' Iv B2);
      [ eapply same_trans; [exact Sx|exact S2]
      | exact G2
      | intros H' Sh; apply R2; intros h I; match goal with |- context [vm ?gx] => change (vm gx) with (vm g) end; exact (Sh h I)
      | exact E2 ] ]; fail).
  exists [EWrite (vloc_ (vc g v))]. rewrite conv_KR. apply (Ff v _ _ _ Iv).
  - apply books_emit. exact (fr_books _ _ _ _ _ _ F).
  - repeat split; cbn; auto.
  - apply (write_rep tr (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) [] G R (runs_var _ _)). intros h [].
  - intros H' Sh. apply (write_rep tr (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) H' G R (runs_var _ _)).
    intros h I. destruct (Sh _ I) as [->|[J N]]; [right; split; reflexivity|left; auto].
  - apply ek_write.
Qed.

(* ---------- [SGst], [SGld]: the cell of [static] ---------- *)
Theorem step_SGst : forall P f w e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In w vs -> exec_s P (S f) (SGst w) e sg = (Some e', sg') -> lives e sg ->
  exists tr', Fr (atom (SGst w) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f w e e' g sg sg' tr O vs F Iw H Lv0. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (rdt e w (tkind (Some global_ty)) sg) as [[xe|] s0_] eqn:Er; [|discriminate].
  destruct (rdt_spec _ _ _ _ _ _ Er) as (x & Ex & Nd & Fx & Sx). pose proof (rdt_mem _ _ _ _ _ _ Er) as (Mo0&_&_&_&Gd&_).
  destruct x as [|k l0 lam fm]; [congruence|].
  unfold mbind at 1, mget, tick, add_write, mbind at 1 2, mmod in H. cbv beta iota in H. unfold mbind in H.
  match type of H with context [store_cell ?i ?key ?val ?fm0 ?st3] => destruct (store_cell i key val fm0 st3) as [[[]|] s4] eqn:St; [|discriminate] end.
  unfold mret in H. injection H as <- <-.
  assert (E1 : snd xe = env_moved e w k (tkind (Some global_ty))). { rewrite Sx, isX_conv. reflexivity. }
  cbn [atom]. unfold mv_var, vkd. rewrite Ex. rewrite E1.
  assert (Ru : runs_at tr (oobj (gid sg), []) (eloc (gid sg, []))) by (exists []; reflexivity).
  exists (move_ev (vloc_ (vc g w)) (oobj (gid sg), []) k (tkind (Some global_ty))).
  assert (B0 : books g (tr ++ [])) by (rewrite app_nil_r; exact (fr_books _ _ _ _ _ _ F)).
  assert (G0 : Good (tr ++ [])) by (rewrite app_nil_r; exact (fr_good _ _ _ _ _ _ F)).
  assert (R0 : Rep (tr ++ []) (Hall e g sg O)) by (rewrite app_nil_r; exact (fr_rep _ _ _ _ _ _ F)).
  assert (Ru0 : runs_at (tr ++ []) (oobj (gid sg), []) (eloc (gid sg, []))) by (rewrite app_nil_r; exact Ru).
  rewrite Gd in St.
  match type of St with store_cell _ _ _ ?fm0 ?st3 = _ =>
    exact (store_move g tr e sg O vs w k l0 lam fm (tkind (Some global_ty)) g [] (oobj (gid sg), []) (gid sg, []) st3 s4 fm0 (fst xe)
             F Iw Ex B0 (same_refl g) G0 R0 Ru0 Mo0 St Fx ltac:(rewrite app_nil_r; exact (fr_full _ _ _ _ _ _ F)) (proj2 (proj2 Lv0))) end.
Qed.
Theorem step_SGld : forall P f v e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs ->
  (forall k l lam fm, kx k = true -> cellv sg (gid sg, []) <> Some (VRef k l lam fm)) ->
  exec_s P (S f) (SGld v) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SGld v) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v e e' g sg sg' tr O vs F Iv NX H. cbn [exec_s] in H. unfold mbind, mget, getobj in H.
  destruct (alook (objt sg) (gid sg)) as [ob|] eqn:Ob; [|discriminate]. destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold deadderef in H; discriminate].
  destruct (plook (cells ob) []) as [[|k l0 lam fm]|] eqn:Pl; try (unfold mabort in H; discriminate).
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  assert (Cv : cellv sg (gid sg, []) = Some (VRef k l0 lam fm)). { unfold cellv. cbn [fst snd]. rewrite Ob, Al. exact Pl. }
  assert (NK : is_transfer k (vtk e v) = false).
  { unfold is_transfer. destruct k; try reflexivity; exfalso; refine (NX _ _ _ _ _ Cv); reflexivity. }
  assert (Ru : runs_at (tr ++ []) (oobj (gid sg), []) (eloc (gid sg, []))) by (exists []; reflexivity).
  assert (B0 : books g (tr ++ [])) by (rewrite app_nil_r; exact (fr_books _ _ _ _ _ _ F)).
  assert (G0 : Good (tr ++ [])) by (rewrite app_nil_r; exact (fr_good _ _ _ _ _ _ F)).
  assert (R0 : Rep (tr ++ []) (Hall e g sg O)) by (rewrite app_nil_r; exact (fr_rep _ _ _ _ _ _ F)).
  destruct (load_step g tr e sg O vs v k l0 lam fm (gid sg, []) (vtk e v) g [] (oobj (gid sg), []) sg sg (conv (vtk e v) (VRef k l0 lam fm))
              F Iv B0 (same_refl g) G0 R0 Ru Cv eq_refl eq_refl (sim_refl _) (or_intror (conj NK eq_refl))
              ltac:(rewrite app_nil_r; exact (fr_full _ _ _ _ _ _ F)) (fun _ => eq_refl)) as (g3&tr'&At&F').
  exists tr'. cbn [atom]. rewrite Cv. change (eloc (gid sg, [])) with (oobj (gid sg), @nil nat) in *.
  destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. rewrite <- (At g2 lc2 eq_refl). exact F'.
Qed.
(* ---------- loads and stores through [%] ---------- *)
Lemma elems_objt : forall p s q s1, elems p s = (Some q, s1) -> objt s1 = objt s.
Proof. induction p as [|f r IH]; intros s q s1 H; cbn [elems] in H; [unfold mret in H; injection H as _ <-; reflexivity|].
  destruct (Nat.eqb f fE).
  - unfold mbind, choose_any in H. destruct (Sem.ch s); match type of H with context [elems r ?st] => destruct (elems r st) as [[x|] a] eqn:E end;
      try discriminate; unfold mret in H; injection H as _ <-; rewrite (IH _ _ _ E); reflexivity.
  - unfold mbind in H. destruct (elems r s) as [[x|] a] eqn:E; [|discriminate]. unfold mret in H. injection H as _ <-. exact (IH _ _ _ E). Qed.
Lemma raw_loc_objt : forall e r q b s l s1, raw_loc_ e r q b s = (Some l, s1) -> objt s1 = objt s.
Proof. intros e r q b s l s1 H. unfold raw_loc_ in H. destruct b as [l0|]; [|unfold mabort in H; discriminate]. unfold mbind in H.
  destruct (elems q s) as [[x|] a] eqn:E; [|discriminate]. unfold mret in H. injection H as _ <-. exact (elems_objt _ _ _ _ E). Qed.
(** the frame speaks of the cells only *)
Lemma fr_cells_eq : forall g tr e s s' O vs, Fr g tr e s O vs -> h_cells s' = h_cells s -> heap_ok s' -> Fr g tr e s' O vs.
Proof. intros g tr e s s' O vs F E Ho. destruct F. assert (Q : Hall e g s' O = Hall e g s O) by (unfold Hall; rewrite E; reflexivity).
  constructor; auto; rewrite ?Q; auto. intros q v Ev L. unfold cplaces. rewrite E. exact (fr_full0 q v Ev L). Qed.
Lemma count_cells : forall (F:nat*obj -> list holding) l i o o', alook l i = Some o -> (forall j, F (j,o') = F (j,o)) ->
  flat_map F (aset l i o') = flat_map F l.
Proof. intros F l i o o'. induction l as [|[a z] r IH]; intros H E; cbn [alook] in H; [discriminate|]. cbn [aset]. destruct (Nat.eqb a i) eqn:Q.
  - injection H as ->. cbn [flat_map]. rewrite E. reflexivity.
  - cbn [flat_map]. rewrite (IH H E). reflexivity. Qed.
Theorem step_SRSet : forall P f r q e e' g sg sg' tr O vs, Fr g tr e sg O vs -> exec_s P (S f) (SRSet r q) e sg = (Some e', sg') ->
  Fr (atom (SRSet r q) e g sg e' sg') (tr ++ []) e' sg' O vs.
Proof.
  intros P f r q e e' g sg sg' tr O vs F H. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (raw_loc_ e r q (raw_base e r) sg) as [[lc|] s1] eqn:L; [|discriminate]. apply raw_loc_objt in L.
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|]; [|discriminate].
  destruct (alive ob && negb (hits_ref (fst lc) (cells ob) (snd lc))); [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
  unfold mret in H. injection H as <- <-. cbn [atom]. rewrite app_nil_r.
  apply fr_cells_eq with sg; [exact F|exact (cells_same _ _ L)|exact (heap_same _ _ L (fr_heap _ _ _ _ _ _ F))].
Qed.
Lemma put_rep : forall tr pd k l lam f H H', Good tr -> Rep tr H -> k <> KR ->
  (forall h, In h H' -> (In h H /\ fst h <> pd) \/ h = (pd, VRef k l lam f)) ->
  Good (tr ++ [EPut pd (tribe_of k) (eloc l)]) /\ Rep (tr ++ [EPut pd (tribe_of k) (eloc l)]) H'.
Proof.
  intros tr pd k l lam f H H' G R NK S. set (e := EPut pd (tribe_of k) (eloc l)). split.
  - apply good_snoc; [exact G| |discriminate]. intros lc1 [].
  - assert (M : forall q, look (mem_of (tr ++ [e])) q = if pleqb pd q then Some (length tr) else look (mem_of tr) q).
    { intros q. rewrite mem_snoc. subst e. cbn [exec1 sm]. rewrite look_put. reflexivity. }
    apply step_general with H; [exact R|]. intros [q x] I. destruct (S _ I) as [[J N]|E].
    + left. split; [exact J|]. cbn [fst] in *. rewrite M, pleqb_neq by congruence. reflexivity.
    + right. injection E as -> ->. apply new_val.
      * unfold tok. rewrite nth_new. reflexivity.
      * rewrite M, pleqb_refl. reflexivity.
      * exact NK.
      * rewrite des_new. subst e. cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. reflexivity.
      * unfold excl. rewrite nth_new. subst e. destruct k; try reflexivity; congruence.
      * unfold stor. rewrite nth_new. subst e. destruct k; try reflexivity; congruence.
Qed.
Theorem step_SRTake : forall P f v k r q e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In v vs -> exec_s P (S f) (SRTake v k r q) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SRTake v k r q) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f v k r q e e' g sg sg' tr O vs F Iv H. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (raw_loc_ e r q (raw_base e r) sg) as [[lc|] s1] eqn:L; [|discriminate]. pose proof (raw_loc_objt _ _ _ _ _ _ _ L) as M1.
  cbn [atom]. rewrite L.
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst lc)) as [ob|] eqn:Ob; [|discriminate].
  destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
  destruct (plook (cells ob) (snd lc)) as [[|k0 cl lam cf]|] eqn:Pl; [unfold mabort in H; discriminate H| |unfold mabort in H; discriminate H].
  assert (Cv : cellv sg lc = Some (VRef k0 cl lam cf)). { unfold cellv. rewrite <- M1, Ob, Al. exact Pl. }
  rewrite Cv.
  destruct (match k0 with KR => true | _ => false end); [unfold mabort in H; discriminate H|].
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst cl)) as [ob2|] eqn:Ob2; [|discriminate].
  unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u|] s2] eqn:Sp; [|discriminate H] end.
  assert (M2 : objt s2 = objt s1). { destruct (negb (alive ob2)); unfold set_prem, mmod, mret in Sp; injection Sp as _ <-; reflexivity. }
  unfold mbind at 1, mget in H. unfold mbind at 1 in H.
  match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[uv|] sv] eqn:Sv; [|discriminate H] end.
  assert (sv = s2). { destruct (vouches e v s2 cl); [|unfold mbind, set_prem, mmod, mabort in Sv; discriminate Sv]; unfold mret in Sv; injection Sv; auto. }
  subst sv.
  unfold mbind at 1, bump_mng, modobj in H. destruct (alook (objt s2) (fst cl)) as [ob3|] eqn:Ob3; [|discriminate].
  unfold mbind at 1, freshM in H. cbv beta iota in H. destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  match goal with |- context [env_set e v ?y] => set (val_ := y) end.
  match goal with |- exists tr', Fr _ _ _ ?st O vs => set (s4 := st) end.
  assert (C4 : h_cells s4 = h_cells sg).
  { unfold h_cells, s4. cbn [objt]. rewrite (count_cells _ _ _ _ _ Ob3); [rewrite M2, M1; reflexivity|]. intros j. reflexivity. }
  assert (H4 : heap_ok s4).
  { destruct (fr_heap _ _ _ _ _ _ F) as [N C]. unfold s4. split; cbn [objt]; rewrite M2, M1; [apply nodup_aset; exact N|]. intros o ob' J.
    destruct (in_aset _ _ _ _ _ N J) as [[-> ->]|[_ J']]; [|eauto]. cbn [cells]. apply (C (fst cl)). rewrite <- M1, <- M2. apply alook_some_in. exact Ob3. }
  cut (exists tr', Fr (match k with
                       | KR => emit g [EWrite (vloc_ (vc g v))]
                       | KM | KS => def_new g v k (vtk e v) (fun d => [EWild d (tribe_of k) (eloc cl)])
                       | _ => def_new (add_lease g (Datatypes.S (nl sg)) (tn (bks g))) v k (vtk e v) (fun d => [EWild d (tribe_of k) (eloc cl)]) end)
                      (tr ++ tr') (env_set e v val_) sg O vs).
  { intros (tr'&F'). exists tr'. exact (fr_cells_eq _ _ _ _ _ _ _ F' C4 H4). }
  subst val_. clear H4 C4 s4 H.
  pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R.
  assert (Mk : forall kk gx, kk <> KR -> books gx tr -> same_frame g gx ->
    exists tr', Fr (def_new gx v kk (vtk e v) (fun d => [EWild d (tribe_of kk) (eloc cl)])) (tr ++ tr') (env_set e v (conv (vtk e v) (VRef kk cl [] (FM (Datatypes.S (nm s2)))))) sg O vs).
  { intros kk gx NK Bx Sx. apply (after_def_new g tr e sg O vs v kk (vtk e v) _ cl [] (FM (Datatypes.S (nm s2))) gx sg F Iv NK Bx Sx eq_refl).
    - intros d pd H' D Sh. apply (wild_rep tr d pd _ cl [] (FM (Datatypes.S (nm s2))) (Hall e g sg O) H' G R D NK Sh).
    - intros d pd D Od. eapply ek_wild; eassumption. }
  destruct k.
  - apply Mk; [discriminate|exact (fr_books _ _ _ _ _ _ F)|repeat split; cbn; auto].
  - apply Mk; [discriminate|exact (fr_books _ _ _ _ _ _ F)|apply same_refl].
  - apply Mk; [discriminate|exact (fr_books _ _ _ _ _ _ F)|apply same_refl].
  - exists [EWrite (vloc_ (vc g v))]. rewrite conv_KR. apply (set_fr g tr e sg O vs v _ _ _ sg F Iv).
    + apply books_emit. exact (fr_books _ _ _ _ _ _ F).
    + repeat split; cbn; auto.
    + apply (write_rep tr (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) [] G R (runs_var _ _)). intros h [].
    + intros H' Sh. apply (write_rep tr (vloc_ (vc g v)) (vp (vm g) v) (Hall e g sg O) H' G R (runs_var _ _)).
      intros h I. destruct (Sh _ I) as [->|[J N]]; [right; split; reflexivity|left; auto].
    + reflexivity.
    + apply fc_same with sg; [exact (fr_full _ _ _ _ _ _ F)|apply ek_write|reflexivity].
  - apply Mk; [discriminate|exact (fr_books _ _ _ _ _ _ F)|repeat split; cbn; auto].
Qed.
Theorem step_SRPut : forall P f r q w e e' g sg sg' tr O vs, Fr g tr e sg O vs -> In w vs -> exec_s P (S f) (SRPut r q w) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SRPut r q w) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f r q w e e' g sg sg' tr O vs F Iw H. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (raw_loc_ e r q (raw_base e r) sg) as [[lc|] s1] eqn:L; [|discriminate]. pose proof (raw_loc_objt _ _ _ _ _ _ _ L) as M1.
  cbn [atom]. rewrite L. unfold mbind at 1 in H.
  destruct (rdt e w (raw_tk e r q) s1) as [[xe|] s2] eqn:Er; [|discriminate].
  destruct (rdt_spec _ _ _ _ _ _ Er) as (x & Ex & Nd & Fx & Sx). pose proof (rdt_mem _ _ _ _ _ _ Er) as (M2&_).
  destruct x as [|k0 l0 lam fm]; [congruence|]. set (tk := raw_tk e r q) in *.
  unfold mbind at 1, getobj in H. destruct (alook (objt s2) (fst lc)) as [ob|] eqn:Ob; [|discriminate].
  unfold mbind at 1, mget in H.
  destruct (alive ob && typed_cell s2 lc (raw_ty e r q) && Trace.viewfree (snd lc)) eqn:Cn; [|unfold mbind, set_prem, mmod, mabort in H; discriminate H].
  apply andb_prop in Cn as [Cn _]. apply andb_prop in Cn as [Al _].
  unfold mbind at 1, freshM in H. cbv beta iota in H. unfold mbind in H.
  match type of H with context [store_cell ?i ?key ?y ?fm0 ?st] => destruct (store_cell i key y fm0 st) as [[[]|] s4] eqn:St; [|discriminate];
    assert (M3 : objt st = objt sg) by (cbn [objt]; congruence); set (s3 := st) in * end.
  unfold mret in H. injection H as <- <-.
  assert (E1 : snd xe = env_moved e w k0 tk). { rewrite Sx, isX_conv. reflexivity. }
  rewrite Fx. rewrite E1.
  assert (Cx : exists k, conv tk (VRef k0 l0 lam fm) = VRef k l0 (match conv tk (VRef k0 l0 lam fm) with VRef _ _ a _ => a | VDead => [] end) fm /\ (k = KR -> is_transfer k0 tk = false)).
  { unfold conv, is_transfer, kind_to. destruct tk as [k'|]; [destruct (kd_decays k0 k') eqn:D; destruct k0, k'; try discriminate D|destruct k0]; eexists; (split; [reflexivity|intro Z; try discriminate Z; reflexivity]). }
  destruct Cx as (k & Cx & Tr). rewrite Fx, Cx in St. cbv beta iota in St. rewrite Cx. cbv beta iota.
  set (pd := eloc (fst lc, snd lc)). set (e1 := env_moved e w k0 tk).
  pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R.
  assert (Ho3 : heap_ok s3) by (eapply heap_same; [exact M3|exact (fr_heap _ _ _ _ _ _ F)]).
  assert (Ho4 : heap_ok s4) by (exact (heap_stored _ _ _ _ _ _ Ho3 St)).
  assert (Al3 : forall ob0, alook (objt s3) (fst lc) = Some ob0 -> alive ob0 = true).
  { intros ob0 Q. rewrite M3, <- M1, <- M2, Ob in Q. injection Q as <-. exact Al. }
  destruct (stored_places _ _ _ _ _ _ (proj1 Ho3) St Al3) as [Here Stay].
  assert (Sp1 : separate e1 (vm g) vs O).
  { unfold e1, env_moved. destruct (is_transfer k0 tk); [apply sep_set; [exact (fr_sep _ _ _ _ _ _ F)|exact Iw]|exact (fr_sep _ _ _ _ _ _ F)]. }
  assert (K1 : forall u, In u (keys e1 vs) -> In u (keys e vs)).
  { intros u J. unfold e1, env_moved in J. destruct (is_transfer k0 tk); [|exact J]. eapply keys_set; [exact (proj1 (fr_sep _ _ _ _ _ _ F))|exact Iw|exact J]. }
  (* the holdings once the cell is written, the source not yet emptied *)
  assert (Cells : forall val_ h, store_cell (fst lc) (snd lc) val_ (FM (Datatypes.S (nm s2))) s3 = (Some tt, s4) -> In h (Hall e g s4 O) ->
    (In h (Hall e g sg O) /\ fst h <> pd) \/ h = (pd, val_)).
  { intros val_ h Sv I. unfold Hall in I. apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]].
    - left. split; [apply in_or_app; left; exact I|]. apply in_frame in I. destruct I as (u&z&_&->). apply var_cell.
    - destruct (stored _ _ _ _ _ _ _ Ho3 Sv I) as [->|[J N]]; [right; reflexivity|]. left. rewrite (cells_same _ _ M3) in J.
      split; [apply in_or_app; right; apply in_or_app; left; exact J|exact N].
    - left. split; [apply in_or_app; right; apply in_or_app; right; exact I|]. destruct (fr_rest _ _ _ _ _ _ F h I) as [c Ec]. rewrite Ec. apply var_not_cell. }
  assert (Cp : forall q0, In q0 (cplaces sg) -> In q0 (cplaces s4)) by (intros q0 I; apply Stay; rewrite (cp_objt _ _ M3); exact I).
  assert (Moved : is_transfer k0 tk = true -> forall h, In h (Hall e1 g s4 O) ->
     (In h (Hall e g s4 O) /\ fst h <> vp (vm g) w) \/ (fst h = vp (vm g) w /\ managed_val (snd h) = false)).
  { intros T h I. unfold e1, env_moved in I. rewrite T in I. unfold Hall in I. apply in_app_or in I. destruct I as [I|I].
    - assert (J : In h (Hall (env_set e w VDead) g sg O)) by (apply in_or_app; left; exact I).
      destruct (in_set_all _ _ _ _ _ _ _ _ (fr_sep _ _ _ _ _ _ F) Iw J) as [->|[J' N']]; [right; split; reflexivity|].
      left. split; [apply in_or_app; left|exact N']. unfold Hall in J'. apply in_app_or in J'. destruct J' as [J'|J']; [exact J'|].
      apply in_frame in I. destruct I as (u&z&Eu&Q0). subst h. cbn [fst] in *. exfalso. apply in_app_or in J'. destruct J' as [J'|J'].
      + apply in_cells in J'. destruct J' as (o&ob0&ky&y&_&_&_&Q1). injection Q1 as Q1 _. unfold vobj, oobj in Q1. lia.
      + destruct (fr_rest _ _ _ _ _ _ F _ J') as [c Ec]. cbn [fst] in Ec. apply (proj2 (proj2 (fr_sep _ _ _ _ _ _ F)) _ u J').
        * eapply keys_set; [exact (proj1 (fr_sep _ _ _ _ _ _ F))|exact Iw|]. unfold keys. apply in_or_app. right.
          apply in_map_iff. exists (u,z). split; [reflexivity|exact Eu].
        * reflexivity.
    - assert (J : In h (Hall e g s4 O)) by (apply in_or_app; right; exact I). left. split; [exact J|].
      apply in_app_or in I. destruct I as [I|I].
      + apply in_cells in I. destruct I as (o&ob0&ky&y&_&_&_&->). cbn [fst]. intro Q0. symmetry in Q0. exact (var_cell _ _ (o,ky) Q0).
      + apply (proj2 (proj2 (fr_sep _ _ _ _ _ _ F)) h w I). unfold keys. apply in_or_app. left. exact Iw. }
  (* the variable is read, the cell is written by a reference, then the source of a transfer is emptied *)
  set (rd_ := ERead (vloc_ (vc g w))). set (g0 := emit g [rd_]). set (tr0 := tr ++ [rd_]).
  assert (F0 : Fr g0 tr0 e sg O vs).
  { apply (quiet_fr g tr e sg sg O vs g0 [rd_] F).
    - apply books_emit. exact (fr_books _ _ _ _ _ _ F).
    - repeat split; cbn; auto.
    - exact (proj1 (read_step _ _ _ _ G R (runs_var _ _))).
    - exact (proj2 (read_step _ _ _ _ G R (runs_var _ _))).
    - reflexivity.
    - apply fc_same with sg; [exact (fr_full _ _ _ _ _ _ F)|apply ek_quiet; reflexivity|reflexivity]. }
  assert (Ref : forall kk, kk <> KR -> kk = k ->
    exists tr', Fr (let g1 := emit g0 [EPut (eloc lc) (tribe_of kk) (eloc l0)] in if is_transfer k0 tk then emit g1 [EWrite (vloc_ (vc g1 w))] else g1) (tr0 ++ tr') e1 s4 O vs).
  { intros kk NK Ek. subst kk.
    assert (Pd : eloc lc = pd) by (unfold pd; destruct lc; reflexivity). rewrite Pd.
    destruct (put_rep tr0 pd k l0 [] (FM (Datatypes.S (nm s2))) (Hall e g sg O) (Hall e g s4 O) (fr_good _ _ _ _ _ _ F0) (fr_rep _ _ _ _ _ _ F0) NK) as [G1 R1].
    { intros h I. exact (Cells _ _ St I). }
    assert (Fc1 : FullC (tr0 ++ [EPut pd (tribe_of k) (eloc l0)]) s4).
    { intros q0 v0 Ev Lk. rewrite mem_snoc in Lk. cbn [exec1 sm] in Lk. rewrite look_put in Lk. destruct (pleqb pd q0) eqn:Q0.
      - apply pleqb_eq in Q0. subst q0. exact Here.
      - exact (Cp _ (fr_full _ _ _ _ _ _ F0 q0 v0 Ev Lk)). }
    assert (B1 : books (emit g0 [EPut pd (tribe_of k) (eloc l0)]) (tr0 ++ [EPut pd (tribe_of k) (eloc l0)])) by (apply books_emit; exact (fr_books _ _ _ _ _ _ F0)).
    cbv zeta. destruct (is_transfer k0 tk) eqn:T.
    - destruct (write_rep _ (vloc_ (vc g w)) (vp (vm g) w) (Hall e g s4 O) (Hall e1 g s4 O) G1 R1 (runs_var _ _) (Moved eq_refl)) as [G2 R2].
      exists [EPut pd (tribe_of k) (eloc l0); EWrite (vloc_ (vc g w))].
      change [EPut pd (tribe_of k) (eloc l0); EWrite (vloc_ (vc g w))] with ([EPut pd (tribe_of k) (eloc l0)] ++ [EWrite (vloc_ (vc g w))]).
      apply (new_fr g0 tr0 e sg O vs e1 _ _ s4 F0).
      + rewrite app_assoc. change (vc (emit g0 [EPut pd (tribe_of k) (eloc l0)]) w) with (vc g w). apply books_emit. exact B1.
      + repeat split; cbn; auto.
      + rewrite app_assoc. exact G2.
      + rewrite app_assoc. exact R2.
      + exact Sp1.
      + exact K1.
      + exact Ho4.
      + rewrite app_assoc. apply fc_keep with s4; [exact Fc1|apply ek_write|auto].
    - exists [EPut pd (tribe_of k) (eloc l0)].
      apply (new_fr g0 tr0 e sg O vs e1 _ _ s4 F0 B1); [repeat split; cbn; auto|exact G1| |exact Sp1|exact K1|exact Ho4|exact Fc1].
      unfold e1, env_moved. rewrite T. exact R1. }
  assert (Vk : vkd e w = Some k0) by (unfold vkd; rewrite Ex; reflexivity). rewrite Vk.
  assert (Ref' : forall kk, kk <> KR -> kk = k ->
    exists tr', Fr (let g1 := emit g0 [EPut (eloc lc) (tribe_of kk) (eloc l0)] in if is_transfer k0 tk then emit g1 [EWrite (vloc_ (vc g1 w))] else g1) (tr ++ tr') e1 s4 O vs).
  { intros kk NK Ek. destruct (Ref kk NK Ek) as (tr' & F'). exists ([rd_] ++ tr'). rewrite app_assoc. exact F'. }
  destruct k; [exact (Ref' KX ltac:(discriminate) eq_refl)|exact (Ref' KM ltac:(discriminate) eq_refl)|exact (Ref' KS ltac:(discriminate) eq_refl)| |exact (Ref' KN ltac:(discriminate) eq_refl)].
  (* a value that is no managed reference: the cell is written *)
  exists [EWrite (oobj (fst lc), fields (snd lc))].
  assert (Ru : runs_at tr (oobj (fst lc), fields (snd lc)) pd).
  { exists []. unfold evl. cbn [fst snd]. unfold fields, pd, eloc. rewrite eval_F. reflexivity. }
  destruct (write_rep tr (oobj (fst lc), fields (snd lc)) pd (Hall e g sg O) (Hall e1 g s4 O) G R Ru) as [G1 R1].
  { intros h I. unfold e1, env_moved in I. rewrite (Tr eq_refl) in I. destruct (Cells _ _ St I) as [A| ->]; [left; exact A|right; split; reflexivity]. }
  apply (new_fr g tr e sg O vs e1 _ _ s4 F); [apply books_emit; exact (fr_books _ _ _ _ _ _ F)|repeat split; cbn; auto|exact G1|exact R1|exact Sp1|exact K1|exact Ho4|].
  apply fc_keep with sg; [exact (fr_full _ _ _ _ _ _ F)|apply ek_write|exact Cp].
Qed.
End WithTable.

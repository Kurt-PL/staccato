(** LockstepLeaves.v -- the leaf statements in lockstep, on [LockstepWay.way_sim]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceProof TraceSem SimInv CoreInv PlaceLemma SimpleStmts FrameWalk RunKinds TypedTrace TypedPlace TypedStmts RunWalk GhostTraceRel LockstepBase LockstepWay.
From Staccato Require OriginGhost OriginInv OriginInvPlaces.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the typing that [RunWalk.walk2] carries *)
Definition Typ (P:prog) (x:stmt) (e:env) (s:Sem.st) (g:TraceSem.ghost) : Prop :=
  exists O I rt, TyE O I rt e /\ TyH O s /\ body_ok P I rt x /\ TY g.

(** an atom that keeps the frame: from a boundary that satisfies [Rel], the same after it, with the temporaries of the statement ended *)
Definition ASim (x:stmt) : Prop := forall P f fr R e s e' s' g gh tr O K,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  (forall ts v, targets x = Some ts -> In v ts -> In v (map fst (vm g))) ->
  exec_s P (S f) x e s = (Some e', s') -> Typ P x e s g ->
  let g' := gtemps (nv g) (atom x e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.

Lemma low_eq : forall g e e1, eret e1 = eret e -> Low g e -> Low g e1.
Proof. intros g e e1 Q (A & B & C). split; [exact A|]. split; [exact B|]. intros ys H. apply C. rewrite <- Q. exact H. Qed.
Lemma slots_same : forall g g' e, same_frame g g' -> Slots g e -> Slots g' e.
Proof. intros g g' e (V & Sa & R & L) (A & B & C). split; [rewrite R; lia|]. split; [|exact C]. intros c Rg. unfold objs. rewrite V, Sa. apply B. rewrite R in Rg. exact Rg. Qed.
(** the entries of the result do not take part in a movement *)
Lemma pass_setr : forall ts gh a b c d f, OriginGhost.pass (OriginGhost.setr ts gh) a b c d f = (OriginGhost.setr ts (fst (OriginGhost.pass gh a b c d f)), snd (OriginGhost.pass gh a b c d f)).
Proof. intros. unfold OriginGhost.pass. destruct (OriginGhost.is_dec b c); reflexivity. Qed.
Lemma low_wk : forall g tr e s O, Wk g tr e s O -> Slots g e -> Low g e.
Proof. intros g tr e s O W Sl. split; [|split; [exact (slots_lt Sl)|intros ys Q; destruct Sl as (L & _ & Ln); specialize (Ln _ Q); lia]]. intros u c H. apply (w_lt _ _ _ _ _ _ W). unfold objs. apply in_or_app. left.
  apply alook_some_in in H. apply in_map_iff. exists (u,c). auto. Qed.

(** what does not change the holders: the cells and results, the ghost's tokens, the marks, and the memory away from binding cells to come *)
Theorem rel_fresh : forall tr l g gh e s e' s' K,
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Low g e -> Olds g K -> Tab (tr ++ l) gh ->
  (forall q, (forall c, nv g <= c -> q <> (vobj c, [])) -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  (forall q, mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q) ->
  objt s' = objt s -> ev e' = ev e -> eret e' = eret e -> litid s' = litid s -> nid s' = nid s -> eo e' = eo e ->
  Rel (tr ++ l) (vm g) (rslot g) gh e' s' /\ Kept (tr ++ l) gh K.
Proof.
  intros tr l g gh e s e' s' K Rl Kp (Lv & Lr & Ls) Aw Tb' Mem Mk Ob Ev Er Li Ni Eo. pose proof (rl_tab Rl) as Tb.
  assert (G : Grows tr gh (tr ++ l) gh) by (apply grows_of; [exact Tb|lia]).
  assert (Old : forall c t, c < nv g -> holds tr gh (vobj c, []) t -> holds (tr ++ l) gh (vobj c, []) t).
  { intros c t L H. apply (holds_grows G); [|exact H]. apply Mem. intros c' L' Q. apply vplace_inj in Q. lia. }
  assert (Obj : forall o q t, holds tr gh (oobj o, q) t -> holds (tr ++ l) gh (oobj o, q) t).
  { intros o q t H. apply (holds_grows G); [|exact H]. apply Mem. intros c' _ Q. injection Q as Q _. unfold oobj, vobj in Q. lia. }
  split.
  - constructor.
    + exact Tb'.
    + intros u x y Hu M. rewrite Ev in Hu. destruct (rl_var Rl _ Hu M) as (c & Vc & H). exists c. split; [exact Vc|]. exact (Old _ _ (Lv _ _ Vc) H).
    + intros o ob q x y Ho Al Hq M. rewrite Ob in Ho. destruct (rl_cell Rl _ _ Ho Al Hq M) as (H & Im & Rg). split; [exact (Obj _ _ _ H)|]. split; [|exact Rg].
      rewrite (@image_app tr l gh _ Tb Rg), Mk. exact Im.
    + apply (@origs_same tr l gh gh e e' s s' Tb (le_n _) (rl_org Rl)); auto; try lia.
      apply (@otok_app _ tr l gh gh Tb eq_refl eq_refl). exact (og_tok (rl_org Rl)).
    + intros xs i x y Hx N M. rewrite Er in Hx. assert (i < length xs) by (apply nth_error_Some; congruence). pose proof (Ls _ Hx).
      refine (Old (rslot g + i) _ _ (rl_res Rl i Hx N M)). lia.
  - intros q k I. destruct (Aw _ _ I) as (c & -> & Lc). exact (Old _ _ Lc (Kp _ _ I)). Qed.

Lemma rel_state : forall tr vm_ rs gh e s s', objt s' = objt s -> litid s' = litid s -> nid s' = nid s ->
  Rel tr vm_ rs gh e s -> Rel tr vm_ rs gh e s'.
Proof. intros tr vm_ rs gh e s s' O L N [A B C [D1 D2 D3 D4] E]. constructor; rewrite ?O; try assumption.
  constructor; unfold Ocell; rewrite ?L, ?N, ?O; assumption. Qed.

Lemma rel_mem : forall tr vm_ rs gh e s s', same_mem s s' -> Rel tr vm_ rs gh e s -> Rel tr vm_ rs gh e s'.
Proof. intros tr vm_ rs gh e s s' (A & _ & _ & B & _ & C & _). apply rel_state; assumption. Qed.
Lemma rel_mem_back : forall tr vm_ rs gh e s s', same_mem s s' -> Rel tr vm_ rs gh e s' -> Rel tr vm_ rs gh e s.
Proof. intros tr vm_ rs gh e s s' (A & _ & _ & B & _ & C & _). apply rel_state; congruence. Qed.

Lemma tyh_same : forall O s s', same_mem s s' -> TyH O s -> TyH O s'.
Proof. intros O s s' (A & _ & _ & B & C & D & _ & E) [H1 H2 H3 H4 H5 H6 H7]. constructor; rewrite ?A, ?B, ?C, ?D, ?E; assumption. Qed.

(** where the way is [storable], the last reference read on it permits stores ([TypedStmts.place_step]) *)
Lemma way_stor : forall P x e s g tr Or vs pl r s1 g1 lc0 orig s2 tr1 q ds,
  Typ P x e s g -> Fr g tr e s Or vs -> (forall I rt, body_ok P I rt x -> exists t, wf_place I pl = Some t /\ (storable I pl = true \/ excl_path I pl = true)) ->
  res e pl s = (Some r, s1) -> tplace e g pl s = (g1, lc0, Some (fst (fst r), orig), s2) -> books g1 (tr ++ tr1) ->
  evl (Trace.st (tr ++ tr1) (length (tr ++ tr1))) lc0 = Some (q, ds) -> forall u r0, ds = u :: r0 -> wide (tr ++ tr1) u = true.
Proof.
  intros P x e s g tr Or vs pl r s1 g1 lc0 orig s2 tr1 q ds (O & I & rt & E & Hh & Bo & Ty) F Wf Rs Tp B Ev.
  destruct (Wf _ _ Bo) as (t & W & St).
  destruct (@place_step _ O I rt g tr e s Or vs pl t r s1 F E Hh W Rs Ty) as (g' & lc' & orig' & s2' & tr' & ds' & H).
  destruct H as (Tp' & B' & _ & _ & _ & _ & Ev' & _ & _ & Xc & Sto & _).
  rewrite Tp in Tp'. injection Tp' as <- <- _ _.
  assert (tr' = tr1) as -> by (destruct B as (A1 & _), B' as (A2 & _); apply (app_inv_head tr); congruence).
  unfold now in Ev'. rewrite Ev in Ev'. injection Ev' as _ <-. intros u r0 Eds. subst ds.
  destruct St as [St|St]; [apply stor_wide; exact (proj1 (Sto St))|apply excl_wide]. specialize (Xc St). cbn [forallb] in Xc. apply andb_prop in Xc as [Xc _]. exact Xc. Qed.

(** events that read, touch or end a binding cell to come *)
Definition soft (g:TraceSem.ghost) (ev:event) : Prop :=
  match ev with ERead _ | ETouch _ => True | EEnd o => exists c, o = vobj c /\ nv g <= c | _ => False end.
Lemma soft_step : forall g tr ev gh, soft g ev -> Tab tr gh ->
  Tab (tr ++ [ev]) gh /\
  (forall q, (forall c, nv g <= c -> q <> (vobj c, [])) -> look (tmem (tr ++ [ev])) q = look (tmem tr) q \/ (exists c, nv g <= c /\ fst q = vobj c)) /\
  (forall q, mlook (marks (books_of (tr ++ [ev]))) q = mlook (marks (books_of tr)) q).
Proof. intros g tr ev gh So Tb. split.
  { apply (@tab_quiet tr ev gh gh); [destruct ev; try reflexivity; destruct So|split; reflexivity|exact Tb]. }
  split.
  - intros q _. unfold tmem. rewrite state_snoc. destruct ev; try destruct So; cbn [exec1 sm]; try (left; reflexivity).
    destruct H as [Q L]. subst o. rewrite look_wipe. destruct (isunder (vobj x, []) q) eqn:U; [|left; reflexivity].
    right. exists x. split; [exact L|]. unfold isunder, under in U. cbn [fst] in U. destruct (Nat.eqb_spec (vobj x) (fst q)); [congruence|discriminate U].
  - intro q. rewrite books_snoc. destruct ev; try destruct So; reflexivity. Qed.
(** ... keep the relation: only cells of bindings to come are wiped (with their fields) *)
Theorem rel_soft : forall l tr g gh e s e' s' K, (forall ev, In ev l -> soft g ev) ->
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Low g e -> Olds g K -> objt s' = objt s -> ev e' = ev e -> eret e' = eret e ->
  litid s' = litid s -> nid s' = nid s -> eo e' = eo e ->
  Rel (tr ++ l) (vm g) (rslot g) gh e' s' /\ Kept (tr ++ l) gh K.
Proof.
  induction l as [|a l IH]; intros tr g gh e s e' s' K So Rl Kp Lw Aw Ob Ev Er Li Ni Eo.
  - pose proof (@rel_fresh tr [] g gh e s e' s' K Rl Kp Lw Aw) as Z. rewrite app_nil_r in Z |- *.
    apply Z; try assumption; try (intros; reflexivity); exact (rl_tab Rl).
  - assert (Sa : soft g a) by (apply So; left; reflexivity).
    destruct (soft_step g a Sa (rl_tab Rl)) as (Tb1 & Mem & Mk).
    pose proof (rl_tab Rl) as Tb.
    assert (G : Grows tr gh (tr ++ [a]) gh) by (apply grows_of; [exact Tb|lia]).
    assert (Keep : forall q t, (forall c, nv g <= c -> fst q <> vobj c) -> holds tr gh q t -> holds (tr ++ [a]) gh q t).
    { intros q t N H. apply (holds_grows G); [|exact H]. destruct (Mem q) as [E|(c & L & Q)]; [|exact E|destruct (N c L Q)].
      intros c L Q. apply (N c L). rewrite Q. reflexivity. }
    assert (Low_ : forall c, c < nv g -> forall c', nv g <= c' -> fst (vobj c, @nil nat) <> vobj c').
    { intros c L c' L' Q. cbn [fst] in Q. unfold vobj in Q. lia. }
    assert (One : Rel (tr ++ [a]) (vm g) (rslot g) gh e s /\ Kept (tr ++ [a]) gh K).
    { destruct Lw as (Lv & Lr & Ls). split.
      - constructor.
        + exact Tb1.
        + intros u x y Hu M. destruct (rl_var Rl _ Hu M) as (c & Vc & H). exists c. split; [exact Vc|]. apply Keep; [exact (Low_ c (Lv _ _ Vc))|exact H].
        + intros o ob q x y Ho Al Hq M. destruct (rl_cell Rl _ _ Ho Al Hq M) as (H & Im & Rg). split; [|split; [|exact Rg]].
          * apply Keep; [|exact H]. intros c _ Q. cbn [fst] in Q. unfold oobj, vobj in Q. lia.
          * rewrite (@image_app tr [a] gh _ Tb Rg), Mk. exact Im.
        + apply (@origs_same tr [a] gh gh e e s s Tb (le_n _) (rl_org Rl)); auto; try lia.
          apply (@otok_app _ tr [a] gh gh Tb eq_refl eq_refl). exact (og_tok (rl_org Rl)).
        + intros xs i x y Hx N M. apply Keep; [|exact (rl_res Rl i Hx N M)]. apply Low_. assert (i < length xs) by (apply nth_error_Some; congruence). pose proof (Ls _ Hx). lia.
      - intros q k I. destruct (Aw _ _ I) as (c & -> & Lc). apply Keep; [exact (Low_ c Lc)|exact (Kp _ _ I)]. }
    destruct One as [R1 K1]. change (a :: l) with ([a] ++ l). rewrite app_assoc.
    apply (IH (tr ++ [a]) g gh e s e' s' K); auto. intros ev0 I. apply So. right. exact I. Qed.

(** the temporaries of the statement *)
Lemma temps_sim : forall g g2 tr2 gh e s K, books g2 tr2 -> Bc g2 tr2 -> Rel tr2 (vm g) (rslot g) gh e s -> Kept tr2 gh K ->
  Low g e -> Olds g K ->
  exists l, rev (evs (gtemps (nv g) g2)) = tr2 ++ l /\ Bc (gtemps (nv g) g2) (tr2 ++ l) /\
            Rel (tr2 ++ l) (vm g) (rslot g) gh e s /\ Kept (tr2 ++ l) gh K.
Proof. intros g g2 tr2 gh e s K B C Rl Kp Lw Aw. unfold gtemps. set (l := map _ _). exists l.
  split; [exact (proj1 (books_emit g2 l tr2 B))|]. split; [exact (bc_emit l B C)|].
  apply (@rel_soft l tr2 g gh e s e s K); auto.
  intros ev I. unfold l in I. apply in_map_iff in I as (c & <- & I). apply filter_In in I as [I _]. apply in_seq in I.
  exists c. split; [reflexivity|]. apply I. Qed.

(** SRead and SSetk: the way, then one event that reads or touches *)
Lemma way_atom : forall (mke:locus -> event) (gmod:TraceSem.ghost -> TraceSem.ghost) pl fr R e s s' e' g gh tr O K x,
  (forall g0 l, soft g0 (mke l)) ->
  (forall g0, evs (gmod g0) = evs g0 /\ TraceSem.torig (bks (gmod g0)) = TraceSem.torig (bks g0) /\ marks (bks (gmod g0)) = marks (bks g0)
              /\ tst (bks (gmod g0)) = tst (bks g0) /\ tn (bks (gmod g0)) = tn (bks g0) /\ nv (gmod g0) = nv g0 /\ vm (gmod g0) = vm g0 /\ vstack (gmod g0) = vstack g0) ->
  atom x e g s e' s' = (let '(g1, lc, _, _) := tplace e g pl s in gmod (emit g1 [mke lc])) ->
  OriginGhost.gstep fr R x e s gh = match elems_pl pl s with (Some pl', s1) => fst (fst (OriginGhost.way gh e pl' s1)) | _ => gh end ->
  (exists r s1, res e pl s = (Some r, s1) /\ (objt s' = objt s1 /\ litid s' = litid s1 /\ nid s' = nid s1) /\ e' = e) ->
  lit_noX s -> Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  let g' := gtemps (nv g) (atom x e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.
Proof.
  intros mke gmod pl fr R e s s' e' g gh tr O K x Soft Gm At Gs (r & s1 & Rs & (Os1 & Ls1 & Ns1) & ->) Lx W Rn Rsl Cb Rl Kp Aw g'.
  pose proof (wc_fr _ _ _ _ _ W) as F. set (O' := h_hidden (decl e) (vstack g) ++ O) in *.
  unfold res, mbind in Rs. destruct (elems_pl pl s) as [[pl'|] s2] eqn:El; [|discriminate Rs].
  pose proof (elems_mem _ _ _ _ El) as M2. pose proof M2 as (Mo & _).
  assert (HC : cells_held s2 (Hall e g s O')) by (apply fr_cells; exact Mo).
  pose proof (low_wk W Rn) as Lw.
  destruct (@way_sim e pl' g s2 r s1 tr gh K (Hall e g s O') Rs (fr_books _ _ _ _ _ _ F) Cb (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F)
              (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) HC (rel_mem M2 Rl) Kp Lw (away_olds Aw)
              (@lit_noX_same s s2 Mo (proj1 (proj2 (proj2 (proj2 M2)))) Lx))
    as (g1 & lc0 & orig & tr1 & ds & gh1 & wo & [via_ vis_] & T & Wy & S & G1 & R1 & E1 & Vi1 & In1 & Po & Wo1n & Wor); cbn [fst snd] in Vi1, In1.
  assert (Tp : tplace e g pl s = (g1, lc0, Some (fst (fst r), orig), s2)) by (unfold tplace, chosen; rewrite El; exact T).
  assert (A : atom x e g s e s' = gmod (emit g1 [mke lc0])) by (rewrite At, Tp; reflexivity).
  assert (Gh : OriginGhost.gstep fr R x e s gh = gh1) by (rewrite Gs, Wy; reflexivity).
  rewrite Gh. set (g2 := gmod (emit g1 [mke lc0])) in *.
  pose proof (bc_emit [mke lc0] (st_books S) (st_bc S)) as Cb2.
  pose proof (books_emit g1 [mke lc0] (tr ++ tr1) (st_books S)) as B2.
  destruct (Gm (emit g1 [mke lc0])) as (Ge & Gt & Gmk & Gst & Gtn & _).
  assert (B3 : books g2 ((tr ++ tr1) ++ [mke lc0])).
  { destruct B2 as (a & b & c). unfold g2, books. rewrite Ge, Gst, Gtn. auto. }
  assert (C3 : Bc g2 ((tr ++ tr1) ++ [mke lc0])). { destruct Cb2 as [a b]. unfold g2, Bc. rewrite Gt, Gmk. auto. }
  pose proof (st_same S) as Sf. pose proof Sf as (V1 & _ & Rs1 & _).
  assert (Lw1 : Low g1 e) by exact (low_same Sf Lw).
  assert (Msf : same_mem s s1) by exact (sm_trans _ _ _ M2 (res_old_mem _ _ _ _ _ Rs)).
  pose proof Msf as (So & _ & _ & Sl & _ & Sn & _).
  assert (Fo : objt s' = objt s) by congruence. assert (Fl : litid s' = litid s) by congruence. assert (Fn_ : nid s' = nid s) by congruence.
  destruct (@rel_soft [mke lc0] (tr ++ tr1) g1 gh1 e s e s' K) as [R3 K3].
  { intros ev [<-|[]]. apply Soft. }
  { rewrite V1, Rs1. exact (rel_mem_back M2 (st_rel S)). } { exact (st_kept S). } { exact Lw1. } { exact (olds_same Sf (away_olds Aw)). }
  { exact Fo. } { reflexivity. } { reflexivity. } { exact Fl. } { exact Fn_. } { reflexivity. }
  rewrite V1, Rs1 in R3.
  destruct (@temps_sim g g2 _ gh1 e s' K B3 C3 R3 K3 Lw (away_olds Aw)) as (l2 & E2 & C4 & R4 & K4).
  assert (Q : ((tr ++ tr1) ++ [mke lc0]) ++ l2 = tr ++ (tr1 ++ [mke lc0] ++ l2)) by (rewrite <- !app_assoc; reflexivity).
  rewrite Q in E2, C4, R4, K4. exists (tr1 ++ [mke lc0] ++ l2). unfold g'. rewrite A. auto. Qed.

Theorem sim_SRead : forall pl, ASim (SRead pl).
Proof. intros pl P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw _ H (Oy & Iy & rty & _ & Ty_ & _).
  pose proof (lit_noX_ty Ty_) as Lx.
  assert (X : exists r s1, res e pl s = (Some r, s1) /\ (objt s' = objt s1 /\ litid s' = litid s1 /\ nid s' = nid s1) /\ e' = e).
  { cbn [exec_s] in H. unfold mbind in H. destruct (res e pl s) as [[r|] s1] eqn:E; [|discriminate H]. unfold mret in H. injection H as <- <-.
    eexists _, _. split; [reflexivity|]. split; [repeat split|reflexivity]. }
  apply (@way_atom ERead (fun g0 => g0) pl fr R e s s' e' g gh tr O K (SRead pl)); auto.
  - intros. exact I.
  - intros. repeat split. Qed.
Theorem sim_SSetk : forall pl, ASim (SSetk pl).
Proof. intros pl P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw _ H (Oy & Iy & rty & _ & Ty_ & _).
  pose proof (lit_noX_ty Ty_) as Lx.
  assert (X : exists r s1, res e pl s = (Some r, s1) /\ (objt s' = objt s1 /\ litid s' = litid s1 /\ nid s' = nid s1) /\ e' = e).
  { cbn [exec_s] in H. unfold mbind in H. destruct (res e pl s) as [[r|] s1] eqn:E; [|discriminate H].
    unfold tick, add_write, mmod, mret in H. cbv beta iota in H. injection H as <- <-. eexists _, _. split; [reflexivity|]. split; [repeat split|reflexivity]. }
  apply (@way_atom ETouch add_w pl fr R e s s' e' g gh tr O K (SSetk pl)); auto.
  - intros. exact I.
  - intros. repeat split. Qed.

(** SKill and SCopy ([B1]) in this form *)
Lemma emit_atom : forall x (l0:list event) fr R e s e' s' g gh tr O K,
  atom x e g s e' s' = emit g l0 -> Wk g tr e s O -> Bc g tr ->
  (exists l, rev (evs (gtemps (nv g) (atom x e g s e' s'))) = tr ++ l /\
     Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K) ->
  let g' := gtemps (nv g) (atom x e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.
Proof. intros x l0 fr R e s e' s' g gh tr O K A W Cb (l & E & Rl & Kp) g'. exists l. split; [exact E|]. split; [|auto].
  unfold g'. unfold gtemps at 1. rewrite A. change (nv (emit g l0)) with (nv g). rewrite Nat.sub_diag. cbn [filter seq map].
  pose proof (books_emit g l0 tr (w_books _ _ _ _ _ _ W)) as B. pose proof (bc_emit l0 (w_books _ _ _ _ _ _ W) Cb) as C.
  assert (Q : l = l0). { rewrite A, gtemps_none in E. rewrite (proj1 B) in E. apply app_inv_head in E. congruence. }
  subst l. exact (bc_emit [] B C) || (pose proof (bc_emit [] B C) as Z; rewrite app_nil_r in Z; exact Z). Qed.
Theorem asim_SKill : forall v, ASim (SKill v).
Proof. intros v P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H _.
  assert (A : exists l0, atom (SKill v) e g s e' s' = emit g l0).
  { cbn [atom]. destruct (alook (ev e) v) as [[|]|]; try (eexists; reflexivity); exists []; destruct g; reflexivity. }
  destruct A as [l0 A].
  exact (@emit_atom (SKill v) l0 fr R e s e' s' g gh tr O K A W Cb (@sim_SKill _ v P f fr R e s e' s' g gh tr O K W Rn Rl Kp Aw Sub H)). Qed.
Theorem asim_SCopy : forall v w, ASim (SCopy v w).
Proof. intros v w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H _.
  exact (@emit_atom (SCopy v w) _ fr R e s e' s' g gh tr O K eq_refl W Cb (@sim_SCopy _ v w P f fr R e s e' s' g gh tr O K W Rn Rl Kp Aw Sub H)). Qed.

(** an access to a whole place: the read is [SRead]'s, the write and the transfer are [SSetk]'s *)
Theorem sim_SAcc : forall m pl, ASim (SAcc m pl).
Proof. intros m pl P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw _ H (Oy & Iy & rty & _ & Ty_ & _).
  pose proof (lit_noX_ty Ty_) as Lx.
  assert (X : exists r s1, res e pl s = (Some r, s1) /\ (objt s' = objt s1 /\ litid s' = litid s1 /\ nid s' = nid s1) /\ e' = e).
  { cbn [exec_s] in H. unfold mbind in H. destruct (res e pl s) as [[r|] s1] eqn:E; [|discriminate H].
    exists r, s1. split; [reflexivity|]. destruct m; unfold tick, add_write, mmod, mret in H; cbv beta iota in H; injection H as <- <-; (split; [repeat split|reflexivity]). }
  destruct m.
  - apply (@way_atom ERead (fun g0 => g0) pl fr R e s s' e' g gh tr O K (SAcc AR pl)); auto.
    + intros. exact I.
    + intros. repeat split.
  - apply (@way_atom ETouch add_w pl fr R e s s' e' g gh tr O K (SAcc AW pl)); auto.
    + intros. exact I.
    + intros. repeat split.
  - apply (@way_atom ETouch add_w pl fr R e s s' e' g gh tr O K (SAcc AV pl)); auto.
    + intros. exact I.
    + intros. repeat split. Qed.

(** a reinterpretation of a [%] value: the run, the atom and the step of the walk are those of a copy *)

(* ====================== a new reference ====================== *)
(** tokens are added, and only binding cells to come are written *)
Theorem rel_new : forall tr l g gh gh' e s K,
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Low g e -> Olds g K -> Tab (tr ++ l) gh' -> Grows tr gh (tr ++ l) gh' ->
  same_ghost gh gh' -> OriginGhost.gc gh' = OriginGhost.gc gh -> OriginGhost.gco gh' = OriginGhost.gco gh ->
  (forall q, (forall c, nv g <= c -> q <> (vobj c, [])) -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  (forall q, Nat.even (fst q) = true -> mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q) ->
  Otok (litid s) (tr ++ l) gh' ->
  Rel (tr ++ l) (vm g) (rslot g) gh' e s /\ Kept (tr ++ l) gh' K.
Proof.
  intros tr l g gh gh' e s K Rl Kp (Lv & Lr & Ls) Aw Tb' G (Gv & Gr & _) Gc Gco Mem Mk Ot. pose proof (rl_tab Rl) as Tb.
  assert (Old : forall c t, c < nv g -> holds tr gh (vobj c, []) t -> holds (tr ++ l) gh' (vobj c, []) t).
  { intros c t L H. apply (holds_grows G); [|exact H]. apply Mem. intros c' L' Q. apply vplace_inj in Q. lia. }
  assert (Obj : forall o q t, holds tr gh (oobj o, q) t -> holds (tr ++ l) gh' (oobj o, q) t).
  { intros o q t H. apply (holds_grows G); [|exact H]. apply Mem. intros c' _ Q. injection Q as Q _. unfold oobj, vobj in Q. lia. }
  assert (Co : forall o q, OriginGhost.corig gh' o q = OriginGhost.corig gh o q) by (intros; unfold OriginGhost.corig; rewrite Gco; reflexivity).
  split.
  - constructor.
    + exact Tb'.
    + intros u x y Hu M. destruct (rl_var Rl _ Hu M) as (c & Vc & H). exists c. split; [exact Vc|]. rewrite Gv. exact (Old _ _ (Lv _ _ Vc) H).
    + intros o ob q x y Ho Al Hq M. destruct (rl_cell Rl _ _ Ho Al Hq M) as (H & Im & Rg).
      assert (Ct : OriginGhost.ctok gh' o q = OriginGhost.ctok gh o q) by (unfold OriginGhost.ctok, OriginGhost.cells_of; rewrite Gc; reflexivity).
      rewrite Co, Ct. split; [exact (Obj _ _ _ H)|]. split.
      * rewrite (@image_app tr l gh _ Tb Rg), Mk; [exact Im|]. cbn [fst]. unfold oobj. rewrite Nat.even_mul. reflexivity.
      * intros j Q. specialize (Rg j Q). destruct G. lia.
    + apply (@origs_keep tr l gh gh' e e s s Tb (proj1 G) (rl_org Rl) Ot); auto.
      intros o ob q x y Ho Al Hq _. left. split; [apply Co|eauto].
    + intros xs i x y Hx N M. rewrite Gr. assert (i < length xs) by (apply nth_error_Some; congruence). pose proof (Ls _ Hx).
      refine (Old (rslot g + i) _ _ (rl_res Rl i Hx N M)). lia.
  - intros q k I. destruct (Aw _ _ I) as (c & -> & Lc). exact (Old _ _ Lc (Kp _ _ I)). Qed.

(** both sides make a reference from the way [lc] (through [ds], by the origin [w]) into the place [pd] *)
Theorem make_sim : forall tr gh d pd lc q ds via_ w k sig c gh' i,
  Tab tr gh -> evl (Trace.st tr (length tr)) lc = Some (q, ds) -> within tr gh via_ lc ds -> (forall j, w = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn gh) ->
  Some (path_orig (books_of tr) lc) = image tr w -> runs_at tr d pd -> k <> KR ->
  OriginGhost.new_tok sig via_ (kx k) c (fun _ => w) gh = (gh', i) ->
  let tr' := tr ++ [EMake d lc (tribe_of k)] in
  Tab tr' gh' /\ Grows tr gh tr' gh' /\ holds tr' gh' pd (Some i) /\ tokonly gh gh' /\
  (forall q', look (tmem tr') q' = if pleqb pd q' then Some (mk tr' i) else look (tmem tr) q') /\
  (forall q', mlook (marks (books_of tr')) q' = if pleqb pd q' then Some (path_orig (books_of tr) d) else mlook (marks (books_of tr)) q') /\
  des tr' (length tr) = q /\
  (forall L, Otok L tr gh -> (osound L tr gh w \/ lit_ok L tr' w (length tr)) -> Otok L tr' gh').
Proof.
  intros tr gh d pd lc q ds via_ w k sig c gh' i Tb Ev [[Vr Vd] Vb] Wo Po Rd Nk Nt tr'.
  pose proof (runs_here _ _ _ Rd) as Hd. unfold here in Hd.
  set (ev := EMake d lc (tribe_of k)) in *.
  assert (Gn : i = S (OriginGhost.gn gh) /\ OriginGhost.gn gh' = i /\ tokonly gh gh').
  { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. }
  destruct Gn as (Ei & Gn & To).
  assert (Via : via tr' (length tr) = ds).
  { unfold tr', via, Trace.lc. rewrite nth_new. unfold ev. unfold derefs_l. rewrite st_app by lia. rewrite Ev. reflexivity. }
  assert (Img : image tr' w = alook (TraceSem.torig (books_of tr')) (length tr)).
  { unfold tr'. rewrite books_snoc. unfold ev. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl, Po.
    apply (@image_app tr _ gh w Tb). intros j Q. exact (Wo j Q). }
  assert (Tk : tok tr' (length tr) = true) by (unfold tok, tr'; rewrite nth_new; reflexivity).
  assert (Mi : mk tr' i = length tr).
  { unfold mk, tr'. rewrite Ei. cbn [pred]. rewrite mks_snoc. unfold tr' in Tk. rewrite Tk, <- (tb_n Tb), app_nth2, Nat.sub_diag by lia. reflexivity. }
  assert (G : Grows tr gh tr' gh') by (apply grows_of; [exact Tb|lia]).
  assert (T : Tab tr' gh').
  { refine (proj1 (tab_make ev Tb Nt _ _ _ _ _ _)).
    - reflexivity.
    - fold tr'. unfold excl, tr'. rewrite nth_new. unfold ev. destruct k; try reflexivity; congruence.
    - exact Vr.
    - fold tr'. intros u I. unfold Trace.made in I. rewrite Via in I. apply in_app_iff in I as [I|I]; [exact (Vd u I)|].
      unfold tr', Trace.lc in I. rewrite nth_new in I. unfold ev in I. rewrite before_app in I by apply le_n. exact (Vb _ u I).
    - exact Img.
    - intros j Q. pose proof (Wo j Q). lia. }
  assert (M : forall q', look (tmem tr') q' = if pleqb pd q' then Some (mk tr' i) else look (tmem tr) q').
  { intro q'. rewrite Mi. unfold tmem, tr'. rewrite state_snoc. unfold ev. cbn [exec1 sm]. rewrite look_put, Hd. reflexivity. }
  split; [exact T|]. split; [exact G|]. split.
  { exists i. split; [reflexivity|]. split; [lia|]. rewrite M, pleqb_refl. reflexivity. }
  split; [exact To|]. split; [exact M|].
  split.
  { intro q'. unfold tr'. rewrite books_snoc. unfold ev. cbn [book marks]. rewrite mlook_cons, tst_books, Hd. reflexivity. }
  split.
  { unfold tr'. rewrite des_new. unfold ev. cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. unfold plc. rewrite Ev. reflexivity. }
  intros L O Wo_. unfold tr'. apply (otok_new ev Tb Nt O).
  fold tr'. rewrite Mi. destruct Wo_ as [S_|I_]; [left; exact (@osound_app L tr [ev] gh gh' w Tb ltac:(lia) S_)|right; exact I_]. Qed.

(* ====================== SRef ====================== *)
(** a new value in a binding: the relation from the one before the statement, when only the cell of [v] is written after [tr] *)
Lemma set_var : forall tr l g gh gh' e s s' v cv y t K,
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K -> Tab (tr ++ l) gh' -> Grows tr gh (tr ++ l) gh' ->
  alook (vm g) v = Some cv -> NoDup (map snd (vm g)) -> NoDup (map fst (vm g)) -> Slots g e ->
  (forall q, q <> (vobj cv, []) -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  (forall q, Nat.even (fst q) = true -> mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q) ->
  OriginGhost.gv gh' = OriginGhost.gv gh -> OriginGhost.gc gh' = OriginGhost.gc gh -> OriginGhost.gco gh' = OriginGhost.gco gh -> OriginGhost.gr gh' = OriginGhost.gr gh ->
  objt s' = objt s -> litid s' = litid s -> nid s' = nid s -> Otok (litid s) (tr ++ l) gh' -> OriginGhost.gn gh <= OriginGhost.gn gh' ->
  (forall z, OriginGhost.managedv y = Some z -> holds (tr ++ l) gh' (vobj cv, []) t) ->
  Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.setv v t gh') (env_set e v y) s' /\ Kept (tr ++ l) (OriginGhost.setv v t gh') K.
Proof.
  intros tr l g gh gh' e s s' v cv y t K Rl Kp Aw Tb' G Vc Ns Nf Rn Mem Mk Gv Gc Gco Gr Ob Li Ni Ot Le New.
  assert (Mem' : forall q, (forall u c0, In u [v] -> alook (vm g) u = Some c0 -> q <> (vobj c0, [])) -> look (tmem (tr ++ l)) q = look (tmem tr) q).
  { intros q N. apply Mem, (N v cv); [left; reflexivity|exact Vc]. }
  split.
  - apply (@rel_locals [v] tr l (vm g) (rslot g) gh (OriginGhost.setv v t gh') e (env_set e v y) s s' Rl); auto.
    + apply (tab_gkeep (g:=gh')); [split; reflexivity|exact Tb'].
    + apply (@origs_same tr l gh (OriginGhost.setv v t gh') e (env_set e v y) s s' (rl_tab Rl) Le (rl_org Rl)); auto; try lia.
      intros o q. unfold OriginGhost.corig. cbn [OriginGhost.setv OriginGhost.gco]. rewrite Gco. reflexivity.
    + exact (slot_free Rn).
    + intros u Nu. assert (Nv : v <> u) by (intros ->; apply Nu; left; reflexivity). split.
      * cbn [env_set ev]. rewrite alook_aset_. destruct (Nat.eqb_spec v u); [contradiction|reflexivity].
      * rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u); [contradiction|]. rewrite Gv. reflexivity.
    + intros u x z [<-|[]] Hu M. cbn [env_set ev] in Hu. rewrite alook_aset_, Nat.eqb_refl in Hu. injection Hu as <-.
      exists cv. split; [exact Vc|]. destruct (New _ M) as (k & -> & Rk & Lk). exists k. rewrite OriginInv.alook_setv, Nat.eqb_refl. auto.
  - apply (@kept_locals tr l g gh (OriginGhost.setv v t gh') K [v]); auto. Qed.

Lemma nodec_pass : forall gh i k tk sig c, k <> KR -> (match tk with Some k' => kd_decays k k' | None => false end) = false ->
  OriginGhost.pass gh (Some i) (Some k) tk sig c = (gh, Some i).
Proof. intros gh i k tk sig c N D. unfold OriginGhost.pass.
  assert (OriginGhost.is_dec (Some k) tk = false) by (destruct k, tk as [[]|]; cbn in D |- *; try reflexivity; discriminate D). rewrite H. reflexivity. Qed.
Lemma dec_no_transfer : forall k k', kd_decays k k' = true -> is_transfer k (Some k') = false.
Proof. intros [] [] H; try discriminate H; reflexivity. Qed.

Theorem sim_SRef : forall v k pl, ASim (SRef v k pl).
Proof.
  intros v k pl P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H Ty.
  assert (Lx : lit_noX s) by (destruct Ty as (Oy & Iy & rty & _ & Ty_ & _); exact (lit_noX_ty Ty_)).
  pose proof (Sub [v] v eq_refl (or_introl eq_refl)) as Iv. destruct (vc_in (vm g) v Iv) as [_ Vc]. set (cv := vc_ (vm g) v) in *.
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (res e pl s) as [[r|] s1] eqn:Rs; [|discriminate H].
  unfold mbind at 1, getobj in H. destruct (alook (objt s1) (fst (fst (fst r)))) as [ob|]; [|discriminate H].
  destruct (alive ob); cbn [negb] in H; [|unfold deadderef in H; discriminate H].
  unfold mbind in H.
  match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[lam|] s3] eqn:EL; [|discriminate H] end.
  assert (M3 : objt s3 = objt s1 /\ litid s3 = litid s1 /\ nid s3 = nid s1).
  { destruct k; unfold newlease in EL; unfold mbind, tick, mret in EL; cbv beta iota in EL; injection EL as _ <-; repeat split. }
  destruct M3 as (M3 & M3l & M3n).
  destruct (define_spec _ _ _ _ _ _ H) as [-> ->].
  set (tk := vtk e v). set (y := VRef k (fst (fst r)) lam (snd r)).
  (* the way *)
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
  assert (Ob : objt s3 = objt s) by congruence. assert (Li : litid s3 = litid s) by congruence. assert (Ni : nid s3 = nid s) by congruence.
  pose proof (st_same St) as Sf. pose proof Sf as (V1 & _ & Rs1 & Nv1).
  assert (Rl1 : Rel (tr ++ tr1) (vm g) (rslot g) gh1 e s) by exact (rel_mem_back M2 (st_rel St)).
  pose proof (st_kept St) as K1. pose proof (st_books St) as B1_. pose proof (st_bc St) as C1.
  assert (Tb1 : Tab (tr ++ tr1) gh1) by exact (rl_tab Rl1).
  cbn [atom]. rewrite Tp. cbn [OriginGhost.gstep]. rewrite El, Wy.
  assert (Ns : NoDup (map snd (vm g))) by exact (w_objs_vm W).
  assert (Nf : NoDup (map fst (vm g))) by exact (w_vm _ _ _ _ _ _ W).
  assert (Vg1 : vc g1 v = cv) by (unfold vc; rewrite V1, Vc; reflexivity).
  (* the end of the proof, for a ghost [g2] whose events are [tr ++ tr1 ++ l] *)
  assert (Fin : forall (g2:TraceSem.ghost) l gh' , books g2 ((tr ++ tr1) ++ l) -> Bc g2 ((tr ++ tr1) ++ l) ->
     Rel ((tr ++ tr1) ++ l) (vm g) (rslot g) gh' (env_set e v (conv tk y)) s3 /\ Kept ((tr ++ tr1) ++ l) gh' K ->
     exists l0, rev (evs (gtemps (nv g) g2)) = tr ++ l0 /\ Bc (gtemps (nv g) g2) (tr ++ l0) /\
       Rel (tr ++ l0) (vm g) (rslot g) gh' (env_set e v (conv tk y)) s3 /\ Kept (tr ++ l0) gh' K).
  { intros g2 l gh' B2 C2 [R2 K2]. destruct (@temps_sim g g2 _ gh' _ s3 K B2 C2 R2 K2 Lw (away_olds Aw)) as (l2 & E2 & C3 & R3 & K3).
    assert (Q : ((tr ++ tr1) ++ l) ++ l2 = tr ++ (tr1 ++ l ++ l2)) by (rewrite <- !app_assoc; reflexivity).
    rewrite Q in E2, C3, R3, K3. exists (tr1 ++ l ++ l2). auto. }
  set (loc_ := fst (fst r)) in *.
  assert (Sto : kx k = true \/ k = KM -> osound (litid s) (tr ++ tr1) gh1 wo).
  { intros Kk. assert (L2 : litid s2 = litid s) by (pose proof M2 as (_ & _ & _ & L2 & _); exact L2).
    destruct Wo1n as [W1|(_ & _ & u & ds0 & Eds & St0)]; [rewrite <- L2; exact W1|].
    assert (Hd : forall u r0, ds = u :: r0 -> wide (tr ++ tr1) u = true).
    { apply (@way_stor P (SRef v k pl) e s g tr O' (map fst (vm g)) pl r s1 g1 lc0 orig s2 tr1 (eloc loc_) ds Ty F); auto.
      intros I rt Bo. destruct (Bo (SRef v k pl)) as [Wf _]; [left; reflexivity|]. cbn [wf_stmt] in Wf.
      destruct (wf_place I pl) as [t0|]; [|discriminate Wf]. apply andb_prop in Wf as [_ Wf]. exists t0. split; [reflexivity|].
      destruct Kk as [Kx| ->]; [right|left; exact Wf]. destruct k; try discriminate Kx; [apply andb_prop in Wf; apply Wf|exact Wf]. }
    pose proof (Hd _ _ Eds) as S1. rewrite S1 in St0. discriminate St0. }
  assert (L2 : litid s2 = litid s) by (pose proof M2 as (_ & _ & _ & L2 & _); exact L2).
  assert (Otk : Otok (litid s) (tr ++ tr1) gh1) by exact (og_tok (rl_org Rl1)).
  destruct (match k with KR => true | _ => false end) eqn:Kr.
  - (* an unmanaged reference *)
    assert (k = KR) by (destruct k; try discriminate Kr; reflexivity). subst k. cbn [OriginGhost.gstep].
    set (l := [ERead lc0; EWrite (vloc_ (vc g1 v))]).
    apply (Fin (emit g1 l) l (OriginGhost.setv v None gh1)).
    + exact (books_emit g1 l _ B1_).
    + exact (bc_emit l B1_ C1).
    + unfold l. rewrite Vg1. destruct (raw_sim lc0 cv Tb1) as (Tb2 & G2 & Mem & Mk).
      apply (@set_var (tr ++ tr1) [ERead lc0; EWrite (vloc_ cv)] g gh1 gh1 e s s3 v cv (conv tk y) None K); auto; try exact (@otok_app _ (tr ++ tr1) [ERead lc0; EWrite (vloc_ cv)] gh1 gh1 Tb1 eq_refl eq_refl Otk).
      * intros q N. rewrite Mem, (pleqb_no N). reflexivity.
      * intros z Mz. unfold y in Mz. apply conv_managed_iff in Mz as [Q _]. contradiction.
  - assert (Nk : k <> KR) by (destruct k; try discriminate Kr; discriminate).
    set (gx := if kx k then add_lease g1 (S (nl s)) (tn (bks g1)) else g1).
    set (mke := fun d => [EMake d lc0 (tribe_of k)]).
    match goal with |- context [gtemps (nv g) ?X] =>
      replace X with (def_new gx v k tk mke) by (unfold gx, mke, tk; destruct k; try reflexivity; congruence) end.
    assert (Gx : evs gx = evs g1 /\ core (bks gx) = core (bks g1) /\ nv gx = nv g1 /\ vm gx = vm g1).
    { unfold gx. destruct k; repeat split. }
    destruct Gx as (Xe & Xc & Xn & Xv).
    assert (Bx : books gx (tr ++ tr1)).
    { destruct B1_ as (a & b & c). unfold core in Xc. injection Xc as Q1 Q2 _ _. unfold books. rewrite Xe, Q1, Q2. auto. }
    assert (Cx : Bc gx (tr ++ tr1)).
    { destruct C1 as [a b]. unfold core in Xc. injection Xc as _ _ Q3 Q4. unfold Bc. rewrite Q3, Q4. auto. }
    assert (Gs : (let '(g2, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) via_ (kx k) (clk s) (fun _ => wo) gh1 in
                  let '(g3, t) := OriginGhost.pass g2 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk s) in OriginGhost.setv v t g3) =
                 match k with KR => OriginGhost.setv v None gh1 | _ =>
                   let '(g2, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) via_ (kx k) (clk s) (fun _ => wo) gh1 in
                   let '(g3, t) := OriginGhost.pass g2 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk s) in OriginGhost.setv v t g3 end)
      by (destruct k; try reflexivity; congruence).
    match goal with |- context [exists l0, _ /\ _ /\ Rel _ _ _ ?G0 _ _ /\ _] =>
      replace G0 with (let '(g2, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) via_ (kx k) (clk s) (fun _ => wo) gh1 in
                       let '(g3, t) := OriginGhost.pass g2 (Some i) (Some k) tk (Rule.V (HVar fr v) 0) (clk s) in OriginGhost.setv v t g3)
        by (unfold tk; destruct k; try reflexivity; congruence) end.
    clear Gs. set (sig := Rule.V (HVar fr v) 0).
    destruct (OriginGhost.new_tok sig via_ (kx k) (clk s) (fun _ => wo) gh1) as [gh2 i] eqn:Nt.
      assert (New1 : forall ev_, des ((tr ++ tr1) ++ [ev_]) (length (tr ++ tr1)) = eloc loc_ ->
              wide ((tr ++ tr1) ++ [ev_]) (length (tr ++ tr1)) = tw (tribe_of k) ->
              osound (litid s) (tr ++ tr1) gh1 wo \/ lit_ok (litid s) ((tr ++ tr1) ++ [ev_]) wo (length (tr ++ tr1))).
    { intros ev_ Ds_ St_. destruct Wo1n as [W1|(Im & Qo & u & ds0 & Eds & St0)]; [left; rewrite <- L2; exact W1|].
      assert (Nk2 : k = KS).
      { destruct k; try reflexivity; try congruence; exfalso;
          (assert (Ws : osound (litid s) (tr ++ tr1) gh1 wo) by (apply Sto; auto));
          (destruct (wo) as [o0|j0]; [cbn in Ws, Im; injection Im as Im; unfold oobj in Im; apply Ws; lia|
             destruct Ws as [_ Q]; rewrite Q in Im; discriminate Im]). }
      right. split; [|split].
      - rewrite (@image_app (tr ++ tr1) [ev_] gh1 _ Tb1 Wor), <- L2. exact Im.
      - unfold inL. rewrite Ds_. unfold eloc. cbn [fst]. rewrite <- L2. rewrite Qo. reflexivity.
      - rewrite St_, Nk2. reflexivity. }
  destruct (match tk with Some k' => kd_decays k k' | None => false end) eqn:Dc.
    + (* into a binding of its own first, and decayed from there *)
      destruct tk as [k'|] eqn:Tk; [|discriminate Dc].
      set (c := nv gx). set (gy := TraceSem.mkG (evs gx) (vm gx) (vstack gx) (S (nv gx)) (rslot gx) (bks gx)).
      assert (Df : def_new gx v k (Some k') mke = emit gy (mke (vloc_ c) ++ move_ev (vloc_ c) (vloc_ (vc gy v)) k (Some k'))).
      { unfold def_new. rewrite Dc. reflexivity. }
      rewrite Df. change (vc gy v) with (vc gx v). assert (Vx : vc gx v = cv) by (unfold vc; rewrite Xv; exact Vg1). rewrite Vx.
      set (lm_ := move_ev (vloc_ c) (vloc_ cv) k (Some k')).
      assert (By : books gy (tr ++ tr1)) by exact Bx. assert (Cy : Bc gy (tr ++ tr1)) by exact Cx.
      destruct (@make_sim (tr ++ tr1) gh1 (vloc_ c) (vobj c, []) lc0 _ ds via_ wo k sig (clk s) gh2 i Tb1 E1 In1 Wor Po (runs_var _ _) Nk Nt)
        as (Tb2 & G2 & H2 & To2 & Mem2 & Mk2 & Ds2 & Ot2).
      set (tr2 := (tr ++ tr1) ++ [EMake (vloc_ c) lc0 (tribe_of k)]) in *.
      assert (Lc : nv g <= c) by (unfold c; rewrite Xn; exact Nv1).
      destruct To2 as (Tv & Tc & Tco & Tr_ & Ta & _).
      assert (Stn : wide tr2 (length (tr ++ tr1)) = tw (tribe_of k)) by (unfold wide, excl, stor, tr2; rewrite nth_new; reflexivity).
      pose proof (Ot2 _ Otk (New1 _ Ds2 Stn)) as Ot2'.
      destruct (@rel_new (tr ++ tr1) [EMake (vloc_ c) lc0 (tribe_of k)] g gh1 gh2 e s K Rl1 K1 Lw (away_olds Aw) Tb2 G2) as [R2 K2].
      { split; [exact Tv|split; assumption]. } { exact Tc. } { exact Tco. }
      { intros q N. fold tr2. rewrite Mem2, (pleqb_no (N c Lc)). reflexivity. }
      { intros q Ev. fold tr2. rewrite Mk2, pleqb_no; [reflexivity|]. intros ->. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate Ev. }
      { exact Ot2'. }
      fold tr2 in R2, K2.
      destruct (OriginGhost.pass gh2 (Some i) (Some k) (Some k') sig (clk s)) as [gh3 t] eqn:Ps.
      assert (Sx : kx k = true -> forall u, look (tmem tr2) (vobj c, []) = Some u -> wide tr2 u = true).
      { intros Kx u Lu.
        assert (Q : look (tmem tr2) (vobj c, []) = Some (length (tr ++ tr1))).
        { unfold tmem, tr2. rewrite state_snoc. cbn [exec1 sm]. rewrite look_put.
          change (plc (Trace.st (tr ++ tr1) (length (tr ++ tr1))) (vloc_ c)) with (vobj c, @nil nat). rewrite pleqb_refl. reflexivity. }
        assert (Qu : u = length (tr ++ tr1)).
        { apply (f_equal (fun z => match z with Some y0 => y0 | None => 0 end) (eq_trans (eq_sym Lu) Q)). }
        rewrite Qu, Stn. destruct k; try discriminate Kx; reflexivity. }
      destruct (@var_move_sim tr2 gh2 c cv k (Some k') loc_ lam (snd r) sig (clk s) gh3 t (Some i) Tb2 (fun _ => H2) Sx Ps)
        as (Tb3 & G3 & To3 & Mem3 & Mk3 & New & Ot3).
      fold lm_ in Tb3, G3, Mem3, Mk3, New. destruct To3 as (Tv3 & Tc3 & Tco3 & Tr3 & _ & _).
      set (l := [EMake (vloc_ c) lc0 (tribe_of k)] ++ lm_).
      assert (El_ : (tr ++ tr1) ++ l = tr2 ++ lm_) by (unfold tr2, l; rewrite <- !app_assoc; reflexivity).
      apply (Fin (emit gy (mke (vloc_ c) ++ lm_)) l (OriginGhost.setv v t gh3)).
      * exact (books_emit gy l _ By).
      * exact (bc_emit l By Cy).
      * rewrite El_. apply (@set_var tr2 lm_ g gh2 gh3 e s s3 v cv (conv (Some k') y) t K); auto; try exact (Ot3 _ Ot2'); try exact (proj1 G3).
        -- intros q N. apply Mem3; [exact N|]. rewrite (dec_no_transfer _ _ Dc). discriminate.
    + (* straight into the variable *)
      assert (Ps : OriginGhost.pass gh2 (Some i) (Some k) tk sig (clk s) = (gh2, Some i)) by (apply nodec_pass; assumption).
      rewrite Ps.
      assert (Df : def_new gx v k tk mke = emit gx (mke (vloc_ (vc gx v)))).
      { unfold def_new. destruct tk as [k'|]; [rewrite Dc|]; reflexivity. }
      assert (Vx : vc gx v = cv) by (unfold vc; rewrite Xv; exact Vg1). rewrite Df, Vx.
      destruct (@make_sim (tr ++ tr1) gh1 (vloc_ cv) (vobj cv, []) lc0 _ ds via_ wo k sig (clk s) gh2 i Tb1 E1 In1 Wor Po (runs_var _ _) Nk Nt)
        as (Tb2 & G2 & H2 & To2 & Mem2 & Mk2 & Ds2 & Ot2).
      assert (Stn : wide ((tr ++ tr1) ++ [EMake (vloc_ cv) lc0 (tribe_of k)]) (length (tr ++ tr1)) = tw (tribe_of k))
        by (unfold wide, excl, stor; rewrite nth_new; reflexivity).
      pose proof (Ot2 _ Otk (New1 _ Ds2 Stn)) as Ot2'.
      destruct To2 as (Tv & Tc & Tco & Tr_ & _ & _).
      apply (Fin (emit gx (mke (vloc_ cv))) (mke (vloc_ cv)) (OriginGhost.setv v (Some i) gh2)).
      * exact (books_emit gx _ _ Bx).
      * exact (bc_emit _ Bx Cx).
      * assert (C : conv tk y = y). { unfold y, conv. destruct tk as [k'|]; [rewrite Dc|]; reflexivity. }
        rewrite C. unfold mke. apply (@set_var (tr ++ tr1) _ g gh1 gh2 e s s3 v cv y (Some i) K); auto; try exact Ot2'; try exact (proj1 G2).
        -- intros q N. rewrite Mem2, (pleqb_no N). reflexivity.
        -- intros q Ev. rewrite Mk2, pleqb_no; [reflexivity|]. intros ->. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate Ev.
Qed.

(* ====================== a movement of a variable's value into any place ====================== *)
Theorem var_move_gen : forall tr gh cw b pb sk tk l lam f sig c gh' t' (tw:option nat),
  Tab tr gh -> runs_at tr b pb -> (sk <> KR -> holds tr gh (vobj cw, []) tw) ->
  (kx sk = true -> forall u, look (tmem tr) (vobj cw, []) = Some u -> wide tr u = true) ->
  OriginGhost.pass gh tw (Some sk) tk sig c = (gh', t') ->
  let tr' := tr ++ move_ev (vloc_ cw) b sk tk in
  Tab tr' gh' /\ Grows tr gh tr' gh' /\ tokonly gh gh' /\
  (forall q, q <> pb -> (is_transfer sk tk = true -> q <> (vobj cw, [])) -> look (tmem tr') q = look (tmem tr) q) /\
  (forall q, pleqb pb q = false -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
  (forall y, OriginGhost.managedv (conv tk (VRef sk l lam f)) = Some y ->
     holds tr' gh' pb t' /\ mlook (marks (books_of tr')) pb = Some (path_orig (books_of tr) b)) /\
  (forall L, Otok L tr gh -> Otok L tr' gh').
Proof.
  intros tr gh cw b pb sk tk l lam f sig c gh' t' tw Tb Rb Hw Sx Ps tr'.
  assert (D : (sk <> KR /\ kind_to sk tk <> KR) \/ (sk = KR \/ kind_to sk tk = KR)).
  { destruct sk; [| | |right; left; reflexivity|]; destruct (kind_to _ tk) eqn:K; (left; split; discriminate) || (right; right; reflexivity). }
  destruct D as [[Ns Nk]|Raw].
  - destruct (Hw Ns) as (k & -> & Rk & Lk).
    destruct (@move_sim tr gh (vloc_ cw) b (vobj cw, []) pb sk tk k sig c gh' t' Tb
                (runs_var tr cw) Rb (conj eq_refl (on_own_nil _)) Ns Nk (ex_intro _ k (conj eq_refl (conj Rk Lk))) Sx Ps)
      as (Tb' & G & H & To & M & Mk & Ot).
    fold tr' in Tb', G, H, M, Mk, Ot. split; [exact Tb'|]. split; [exact G|]. split; [exact To|]. split; [|split; [|split]].
    4:{ exact Ot. }
    + intros q N1 N2. rewrite M, (pleqb_no N1). destruct (is_transfer sk tk) eqn:T; [|reflexivity].
      rewrite (pleqb_no (N2 eq_refl)). reflexivity.
    + intros q N. rewrite Mk, N. reflexivity.
    + intros y _. split; [exact H|]. rewrite Mk, pleqb_refl. reflexivity.
  - assert (Ev : move_ev (vloc_ cw) b sk tk = [ERead (vloc_ cw); EWrite b]).
    { rewrite move_ev_eq. destruct Raw as [->|Kr]; [reflexivity|]. destruct sk; try reflexivity; rewrite Kr; reflexivity. }
    assert (Nd : OriginGhost.is_dec (Some sk) tk = false).
    { destruct Raw as [->|Kr]; [destruct tk as [[]|]; reflexivity|].
      destruct sk, tk as [[]|]; cbn in Kr |- *; try reflexivity; discriminate Kr. }
    unfold OriginGhost.pass in Ps. rewrite Nd in Ps. injection Ps as <- <-.
    assert (E2 : tr' = (tr ++ [ERead (vloc_ cw)]) ++ [EWrite b]) by (unfold tr'; rewrite Ev, <- app_assoc; reflexivity).
    assert (Pb : plc (Trace.st (tr ++ [ERead (vloc_ cw)]) (length (tr ++ [ERead (vloc_ cw)]))) b = pb).
    { rewrite state_snoc. cbn [exec1]. exact (runs_here _ _ _ Rb). }
    split; [rewrite E2; apply (@tab_quiet _ _ gh gh); [reflexivity|split; reflexivity|apply (@tab_quiet _ _ gh gh); [reflexivity|split; reflexivity|exact Tb]]|].
    split; [apply grows_of; [exact Tb|lia]|]. split; [repeat split|]. split; [|split; [|split]].
    4:{ intros L O. apply (@otok_app L tr _ gh gh Tb eq_refl eq_refl O). }
    + intros q N _. unfold tmem. rewrite E2, state_snoc. cbn [exec1 sm]. rewrite Pb, look_del, (pleqb_no N), state_snoc. reflexivity.
    + intros q _. rewrite E2, !books_snoc. reflexivity.
    + intros y H. apply conv_managed_iff in H as [A B]. destruct Raw as [R|R]; contradiction. Qed.

(* ====================== SRet, SGst ====================== *)
Lemma rdt_spec_ : forall e w tk s x1 e1 s1, rdt e w tk s = (Some (x1,e1), s1) ->
  exists sk l lam f, alook (ev e) w = Some (VRef sk l lam f) /\ x1 = conv tk (VRef sk l lam f) /\
    e1 = (if xfer tk (VRef sk l lam f) then mkEnv7 (aset (ev e) w VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e) else e) /\
    objt s1 = objt s /\ clk s1 = S (clk s).
Proof. intros e w tk s x1 e1 s1 H. unfold rdt in H. destruct (alook (ev e) w) as [[|sk l lam f]|] eqn:X; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. injection H as <- <- <-. exists sk, l, lam, f. repeat split. Qed.

(** the environment with the leaves read so far *)
Definition setres (e:env) (acc:list val) : env := mkEnv7 (ev e) (eo e) (decl e) (Some (WRet acc)) (eti e) (ert e).
Lemma rel_setres : forall tr vm_ rs gh e s ts xs, Rel tr vm_ rs gh e s ->
  (forall i x l, nth_error xs i = Some x -> OriginGhost.managedv x = Some l -> holds tr gh (vobj (rs + i), []) (nth i ts None)) ->
  Rel tr vm_ rs (OriginGhost.setr ts gh) (setres e xs) s.
Proof. intros tr vm_ rs gh e s ts xs [Tb Rv Rc [Ot Oc Ol Oe] Rr] H. constructor.
  - apply (tab_gkeep (g:=gh)); [split; reflexivity|exact Tb].
  - exact Rv.
  - exact Rc.
  - constructor; assumption.
  - intros xs0 i x l Q N M. cbn [setres eret ewhy] in Q. injection Q as <-. exact (H i x l N M). Qed.

(** one leaf of a [return] moves into its slot *)
Lemma ret_step : forall g tr e s gh acc ts v tk R c x1 e1 s1 K gh1 t,
  Rel tr (vm g) (rslot g) (OriginGhost.setr ts gh) (setres e acc) s -> Kept tr (OriginGhost.setr ts gh) K -> Away g K ->
  length ts = length acc ->
  NoDup (map snd (vm g)) -> NoDup (map fst (vm g)) ->
  (forall j, j <= length acc -> ~ In (rslot g + j) (map snd (vm g))) ->
  (forall w u, alook (ev e) w = Some u -> In w (map fst (vm g))) ->
  (forall w k l lam f cw, kx k = true -> alook (ev e) w = Some (VRef k l lam f) -> alook (vm g) w = Some cw -> forall u, look (tmem tr) (vobj cw, []) = Some u -> wide tr u = true) ->
  rdt e v tk s = (Some (x1,e1), s1) ->
  OriginGhost.pass gh (alook (OriginGhost.gv gh) v) (OriginGhost.vk e v) tk R c = (gh1, t) ->
  exists cv l0, alook (vm g) v = Some cv /\ (forall g', vm g' = vm g -> mv_var e g' v (vloc_ (rslot g + length acc)) tk = l0) /\
    Rel (tr ++ l0) (vm g) (rslot g) (OriginGhost.setr (ts ++ [t]) gh1) (setres e1 (acc ++ [x1])) s1 /\ Kept (tr ++ l0) (OriginGhost.setr (ts ++ [t]) gh1) K /\
    (forall w u, alook (ev e1) w = Some u -> In w (map fst (vm g))) /\
    (forall w k l lam f cw, kx k = true -> alook (ev e1) w = Some (VRef k l lam f) -> alook (vm g) w = Some cw -> forall u, look (tmem (tr ++ l0)) (vobj cw, []) = Some u -> wide (tr ++ l0) u = true) /\
    eret e1 = eret e /\ ert e1 = ert e /\ litid s1 = litid s /\ nid s1 = nid s.
Proof.
  intros g tr e s gh acc ts v tk R c x1 e1 s1 K gh1 t Rl Kp Aw Ln Ns Nf Sf Ke Sx0 Rd Ps.
  destruct (rdt_spec_ _ _ _ _ Rd) as (sk & l & lam & f0 & Xv & Ex1 & Ee1 & Ob & _).
  assert (Iv : In v (map fst (vm g))) by exact (Ke _ _ Xv).
  destruct (vc_in (vm g) v Iv) as [_ Vc]. set (cv := vc_ (vm g) v) in *. set (i := length acc) in *. set (b := vloc_ (rslot g + i)).
  exists cv. assert (Vk : OriginGhost.vk e v = Some sk) by (unfold OriginGhost.vk; rewrite Xv; reflexivity). rewrite Vk in Ps.
  set (l0 := move_ev (vloc_ cv) b sk tk). exists l0. split; [exact Vc|]. split.
  { intros g' V. unfold mv_var, vkd, vc. rewrite Xv, V, Vc. reflexivity. }
  pose proof (rl_tab Rl) as Tb.
  assert (Ps' : OriginGhost.pass (OriginGhost.setr ts gh) (alook (OriginGhost.gv (OriginGhost.setr ts gh)) v) (Some sk) tk R c = (OriginGhost.setr ts gh1, t)).
  { rewrite pass_setr. change (OriginGhost.gv (OriginGhost.setr ts gh)) with (OriginGhost.gv gh). rewrite Ps. reflexivity. }
  assert (Hw : sk <> KR -> holds tr (OriginGhost.setr ts gh) (vobj cv, []) (alook (OriginGhost.gv (OriginGhost.setr ts gh)) v)).
  { intro N. assert (M : OriginGhost.managedv (VRef sk l lam f0) = Some l) by (destruct sk; try reflexivity; congruence).
    destruct (rl_var Rl v Xv M) as (c0 & Vc0 & Hd). assert (c0 = cv) by congruence. subst c0. exact Hd. }
  assert (Sx : kx sk = true -> forall u, look (tmem tr) (vobj cv, []) = Some u -> wide tr u = true).
  { intro Kx. exact (Sx0 v sk l lam f0 cv Kx Xv Vc). }
  destruct (@var_move_gen tr (OriginGhost.setr ts gh) cv b (vobj (rslot g + i), []) sk tk l lam f0 R c (OriginGhost.setr ts gh1) t _ Tb (runs_var _ _) Hw Sx Ps')
    as (Tb' & G & To & Mem & Mk & New & Ot). fold l0 in Tb', G, Mem, Mk, New, Ot.
  destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
  assert (Li : litid s1 = litid s /\ nid s1 = nid s).
  { unfold rdt in Rd. rewrite Xv in Rd. unfold mbind, tick, add_use, mmod, mret in Rd. apply (f_equal snd) in Rd. cbn [snd] in Rd. rewrite <- Rd. split; reflexivity. }
  destruct Li as [Li Ni].
  assert (NotV : forall j u c0, j <= i -> alook (vm g) u = Some c0 -> (vobj c0, @nil nat) <> (vobj (rslot g + j), [])).
  { intros j u c0 Lj V Q. apply vplace_inj in Q. apply (Sf j Lj). rewrite <- Q. apply alook_some_in in V. apply in_map_iff. exists (u,c0). auto. }
  assert (Ev1 : forall u x, alook (ev e1) u = Some x -> x <> VDead -> alook (ev e) u = Some x /\ (is_transfer sk tk = true -> u <> v)).
  { intros u x Hu Nd. rewrite Ee1 in Hu. match type of Hu with context [if ?c then _ else _] => change c with (is_transfer sk tk) in Hu end. destruct (is_transfer sk tk) eqn:T.
    - cbn [ev] in Hu. rewrite alook_aset_ in Hu. destruct (Nat.eqb_spec v u) as [<-|N]; [injection Hu as <-; contradiction|]. auto.
    - split; [exact Hu|discriminate]. }
  assert (Src : forall u x cw, alook (ev e) u = Some x -> alook (vm g) u = Some cw -> (is_transfer sk tk = true -> u <> v) ->
            look (tmem (tr ++ l0)) (vobj cw, []) = look (tmem tr) (vobj cw, [])).
  { intros u x cw Hu V N. apply Mem; [exact (NotV i u cw (le_n _) V)|]. intros T Q. apply vplace_inj in Q. apply (N T). apply (snd_inj (vm g) u v cv Nf Ns); congruence. }
  assert (Ke1 : forall w u, alook (ev e1) w = Some u -> In w (map fst (vm g))).
  { intros w u Hw1. rewrite Ee1 in Hw1. match type of Hw1 with context [if ?c then _ else _] => destruct c end; [|exact (Ke _ _ Hw1)]. cbn [ev] in Hw1. rewrite alook_aset_ in Hw1.
    destruct (Nat.eqb_spec v w) as [<-|N]; [exact Iv|exact (Ke _ _ Hw1)]. }
  assert (Rl1 : Rel (tr ++ l0) (vm g) (rslot g) (OriginGhost.setr ts gh1) (setres e1 acc) s1).
  { constructor.
    - exact Tb'.
    - intros u x y Hu M. cbn [setres ev] in Hu. change (OriginGhost.gv (OriginGhost.setr ts gh1)) with (OriginGhost.gv gh1).
      assert (Nd : x <> VDead) by (intros ->; discriminate M). destruct (Ev1 _ _ Hu Nd) as (Hu0 & N).
      change (OriginGhost.gv (OriginGhost.setr ts gh1)) with (OriginGhost.gv (OriginGhost.setr ts gh1)) in Tgv.
      destruct (rl_var Rl u Hu0 M) as (c0 & Vc0 & Hd). exists c0. split; [exact Vc0|]. change (OriginGhost.gv gh1) with (OriginGhost.gv (OriginGhost.setr ts gh1)). rewrite Tgv.
      apply (holds_grows G); [|exact Hd]. apply Mem; [exact (NotV i _ _ (le_n _) Vc0)|].
      intros T Q. apply vplace_inj in Q. apply (N T). apply (snd_inj (vm g) u v cv Nf Ns); congruence.
    - intros o ob q x y Ho Al Hq M. rewrite Ob in Ho.
      destruct (rl_cell Rl _ _ Ho Al Hq M) as (Hd & Im & Rg).
      assert (Co : OriginGhost.corig (OriginGhost.setr ts gh1) o q = OriginGhost.corig (OriginGhost.setr ts gh) o q) by (unfold OriginGhost.corig; rewrite Tgco; reflexivity).
      assert (Ct : OriginGhost.ctok (OriginGhost.setr ts gh1) o q = OriginGhost.ctok (OriginGhost.setr ts gh) o q) by (unfold OriginGhost.ctok, OriginGhost.cells_of; rewrite Tgc; reflexivity).
      assert (Nq : (oobj o, q) <> (vobj (rslot g + i), [])) by (intros Q; injection Q as Q _; unfold oobj, vobj in Q; lia).
      rewrite Co, Ct. split; [|split].
      + apply (holds_grows G); [|exact Hd]. apply Mem; [exact Nq|]. intros _ Q. injection Q as Q _. unfold oobj, vobj in Q. lia.
      + rewrite (@image_app tr l0 _ _ Tb Rg), Mk; [exact Im|]. apply pleqb_no. exact Nq.
      + intros j Q. specialize (Rg j Q). destruct G. lia.
    - assert (Eo1 : eo e1 = eo e) by (rewrite Ee1; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity).
      apply (@origs_same tr l0 (OriginGhost.setr ts gh) (OriginGhost.setr ts gh1) (setres e acc) (setres e1 acc) s s1 Tb (proj1 G) (rl_org Rl)); auto; try lia.
      + exact (Ot _ (og_tok (rl_org Rl))).
      + intros o q. unfold OriginGhost.corig. rewrite Tgco. reflexivity.
    - intros xs j x y Hx N M. cbn [setres eret ewhy] in Hx. injection Hx as <-. change (OriginGhost.gr (OriginGhost.setr ts gh1)) with ts.
      assert (Lj : j < i) by (apply nth_error_Some; congruence).
      pose proof (rl_res Rl j (xs := acc) eq_refl N M) as Hd. change (OriginGhost.gr (OriginGhost.setr ts gh)) with ts in Hd.
      apply (holds_grows G); [|exact Hd]. apply Mem.
      * intros Q. apply vplace_inj in Q. lia.
      * intros _ Q. apply vplace_inj in Q. apply (Sf j); [lia|]. rewrite Q. apply alook_some_in in Vc. apply in_map_iff. exists (v,cv). auto. }
  assert (Kp1 : Kept (tr ++ l0) (OriginGhost.setr (ts ++ [t]) gh1) K).
  { intros q k I. destruct (Aw _ _ I) as (c0 & -> & Lc & No & Nr).
    change (holds (tr ++ l0) (OriginGhost.setr ts gh1) (vobj c0, []) (Some k)). apply (holds_grows G); [|exact (Kp _ _ I)]. apply Mem.
    - intros Q. apply vplace_inj in Q. lia.
    - intros _ Q. apply vplace_inj in Q. subst c0. apply No. unfold objs. apply in_or_app. left.
      apply alook_some_in in Vc. apply in_map_iff. exists (v,cv). auto. }
  split.
  { assert (E : setres e1 (acc ++ [x1]) = setres (setres e1 acc) (acc ++ [x1])) by reflexivity. rewrite E.
    change (OriginGhost.setr (ts ++ [t]) gh1) with (OriginGhost.setr (ts ++ [t]) (OriginGhost.setr ts gh1)). apply rel_setres; [exact Rl1|].
    intros j x y N M. change (holds (tr ++ l0) (OriginGhost.setr ts gh1) (vobj (rslot g + j), []) (nth j (ts ++ [t]) None)).
    destruct (Nat.lt_ge_cases j i) as [Lj|Lj].
    - rewrite nth_error_app1 in N by exact Lj. rewrite app_nth1 by lia. exact (rl_res Rl1 j (xs := acc) eq_refl N M).
    - rewrite nth_error_app2 in N by exact Lj. fold i in N. destruct (j - i) as [|k0] eqn:D; [|destruct k0; discriminate N]. injection N as <-.
      assert (j = i) by lia. subst j. rewrite app_nth2 by lia. replace (i - length ts) with 0 by lia. cbn [nth].
      rewrite Ex1 in M. exact (proj1 (New _ M)). }
  split; [exact Kp1|]. split; [exact Ke1|]. split.
  { intros w k1 l1 lam1 f1 cw Kx1 Hw1 Vw u Lu. destruct (Ev1 _ _ Hw1) as (Hw0 & N); [discriminate|].
    rewrite (Src w _ cw Hw0 Vw N) in Lu. rewrite wide_app; [exact (Sx0 _ _ _ _ _ _ Kx1 Hw0 Vw _ Lu)|]. exact (proj1 (mem_tok _ _ _ _ Lu)). }
  split; [rewrite Ee1; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity|]. split; [rewrite Ee1; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity|]. split; [exact Li|exact Ni]. Qed.

Theorem sim_SRet : forall vs, ASim (SRet vs).
Proof.
  intros vs P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H Ty.
  cbn [exec_s] in H. unfold mbind in H. destruct (rdrets e 0 vs s) as [[[ys en]|] s1] eqn:Rd; [|discriminate H]. cbn [fst snd] in H.
  unfold mret in H. injection H as <- <-. cbn [atom OriginGhost.gstep].
  destruct Ty as (O_ & I_ & rt_ & Te & _ & Bo & _). destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx.
  apply andb_prop in Wx as [Ln _]. apply Nat.eqb_eq in Ln.
  assert (Nr : length vs <= RunWalk.nres e) by (unfold RunWalk.nres; rewrite (te_ert Te); lia).
  assert (Ns : NoDup (map snd (vm g))) by exact (w_objs_vm W). assert (Nf : NoDup (map fst (vm g))) by exact (w_vm _ _ _ _ _ _ W).
  assert (Slot : forall j, j < RunWalk.nres e -> ~ In (rslot g + j) (map snd (vm g))).
  { intros j Lj I. destruct Rn as (_ & Fr_ & _). apply (Fr_ (rslot g + j)); [lia|]. unfold objs. apply in_or_app. left. exact I. }
  (* the leaves, one after the other *)
  assert (Loop : forall l i e0 s0 ts acc gh0 ls ys0 en0 s2,
     rdrets e0 i l s0 = (Some (ys0, en0), s2) -> i = length acc -> length ts = length acc -> i + length l <= RunWalk.nres e ->
     Rel (tr ++ ls) (vm g) (rslot g) (OriginGhost.setr ts gh0) (setres e0 acc) s0 -> Kept (tr ++ ls) (OriginGhost.setr ts gh0) K ->
     (forall w u, alook (ev e0) w = Some u -> In w (map fst (vm g))) ->
     (forall w k l1 lam f1 cw, kx k = true -> alook (ev e0) w = Some (VRef k l1 lam f1) -> alook (vm g) w = Some cw -> forall u, look (tmem (tr ++ ls)) (vobj cw, []) = Some u -> wide (tr ++ ls) u = true) ->
     exists l2, ret_evs e0 (emit g ls) i l s0 = emit g (ls ++ l2) /\
       Rel (tr ++ ls ++ l2) (vm g) (rslot g) (OriginGhost.rghost R i l e0 s0 gh0 ts) (setres en0 (acc ++ ys0)) s2 /\
       Kept (tr ++ ls ++ l2) (OriginGhost.rghost R i l e0 s0 gh0 ts) K /\ length (acc ++ ys0) = i + length l).
  { induction l as [|v r IH]; intros i e0 s0 ts acc gh0 ls ys0 en0 s2 Q Ei Lt Lb Rl0 Kp0 Ke0 Sx0; cbn [rdrets] in Q.
    - unfold mret in Q. injection Q as <- <- <-. exists []. rewrite !app_nil_r. cbn [ret_evs OriginGhost.rghost]. split; [reflexivity|]. split; [exact Rl0|]. split; [exact Kp0|cbn; lia].
    - unfold mbind at 1 in Q. fold (rtk e0 i) in Q. destruct (rdt e0 v (rtk e0 i) s0) as [[[x1 e1]|] sa] eqn:Rd1; [|discriminate Q]. cbn [fst snd] in Q.
      unfold mbind at 1 in Q. destruct (rdrets e1 (S i) r sa) as [[[yr er]|] sb] eqn:Rd2; [|discriminate Q]. unfold mret in Q. cbn [fst snd] in Q. injection Q as <- <- <-.
      destruct (OriginGhost.pass gh0 (alook (OriginGhost.gv gh0) v) (OriginGhost.vk e0 v) (rtk e0 i) R (clk s0)) as [gh1 t] eqn:Ps.
      cbn [length] in Lb.
      destruct (@ret_step g (tr ++ ls) e0 s0 gh0 acc ts v (rtk e0 i) R (clk s0) x1 e1 sa K gh1 t Rl0 Kp0 Aw Lt Ns Nf) as (cv & l0 & Vc & Mv & Rl1 & Kp1 & Ke1 & Sx1 & _ & _ & _ & _); try assumption.
      { intros j Lj. apply Slot. lia. }
      destruct (IH (S i) e1 sa (ts ++ [t]) (acc ++ [x1]) gh1 (ls ++ l0) yr er sb Rd2) as (l2 & E2 & R2 & K2 & L2).
      { rewrite length_app. cbn. lia. } { rewrite !length_app. cbn. lia. } { lia. }
      { rewrite app_assoc. exact Rl1. } { rewrite app_assoc. exact Kp1. } { exact Ke1. } { rewrite app_assoc. exact Sx1. }
      exists (l0 ++ l2). cbn [ret_evs OriginGhost.rghost]. fold (rtk e0 i). rewrite Ps, Rd1. cbn [fst snd]. split.
      { change (rslot (emit g ls)) with (rslot g). unfold rloc. rewrite Ei at 1. rewrite (Mv (emit g ls) eq_refl). rewrite emit_app. rewrite E2, <- app_assoc. reflexivity. }
      rewrite <- !app_assoc in *. cbn [app] in *. split; [exact R2|]. split; [exact K2|]. rewrite length_app in *. cbn [length] in *. lia. }
  assert (St : Rel (tr ++ []) (vm g) (rslot g) (OriginGhost.setr [] gh) (setres e []) s).
  { rewrite app_nil_r. apply rel_setres; [exact Rl|]. intros [|i] x y N; discriminate N. }
  assert (Kp0 : Kept (tr ++ []) (OriginGhost.setr [] gh) K) by (rewrite app_nil_r; exact Kp).
  destruct (Loop vs 0 e s [] [] gh [] ys en s1 Rd eq_refl eq_refl) as (l2 & E2 & R2 & K2 & L2); try assumption.
  { intros w u Hw. apply (w_keys _ _ _ _ _ _ W). exact (key_alook _ _ _ Hw). }
  { rewrite app_nil_r. intros w k1 l1 lam f1 cw Kx1 Hw Vw. exact (@var_stor _ _ _ _ _ _ _ _ _ _ _ W Kx1 Hw Vw). }
  cbn [app] in E2, R2, K2, L2. rewrite emit_nil_ in E2. rewrite E2.
  set (e' := setres en ys) in *.
  change (mkEnv7 (ev en) (eo en) (decl en) (Some (WRet ys)) (eti en) (ert en)) with e'.
  assert (B : books (emit g l2) (tr ++ l2)) by exact (books_emit g l2 tr (w_books _ _ _ _ _ _ W)).
  assert (Cb2 : Bc (emit g l2) (tr ++ l2)) by exact (bc_emit l2 (w_books _ _ _ _ _ _ W) Cb).
  assert (Lw : Low g e').
  { destruct (low_wk W Rn) as (Lv & Lr & _). split; [exact Lv|]. split; [exact Lr|]. intros zs Q. cbn [e' setres eret ewhy] in Q. injection Q as <-.
    destruct Rn as (Lt & _). lia. }
  destruct (@temps_sim g (emit g l2) _ (OriginGhost.rghost R 0 vs e s gh []) e' s1 K B Cb2 R2 K2 Lw (away_olds Aw)) as (l3 & E3 & C3 & R3 & K3).
  exists (l2 ++ l3). rewrite app_assoc. auto. Qed.

(** ... into a cell of an object, which the run writes ([store_cell]) *)
Lemma cell_after : forall o q (y:val) fm s s' o' ob' q' x, store_cell o q y fm s = (Some tt, s') ->
  alook (objt s') o' = Some ob' -> alive ob' = true -> plook (cells ob') q' = Some x ->
  (o' = o /\ peq q q' = true /\ x = y) \/
  (exists ob, alook (objt s) o' = Some ob /\ alive ob = true /\ plook (cells ob) q' = Some x /\ (o <> o' \/ peq q q' = false)).
Proof.
  intros o q y fm s s' o' ob' q' x St Ho Al Hq. unfold store_cell, modobj in St. destruct (alook (objt s) o) as [ob0|] eqn:E; [|discriminate St].
  injection St as <-. cbn [objt] in Ho. rewrite alook_aset_ in Ho. destruct (Nat.eqb_spec o o') as [<-|N].
  - injection Ho as <-. cbn [cells alive] in Hq, Al. destruct (peq q q') eqn:Pq.
    + left. apply OriginInvPlaces.peq_eq in Pq as Q. subst q'. rewrite OriginInvPlaces.plook_pset_same in Hq. injection Hq as <-. auto.
    + right. rewrite OriginInvPlaces.plook_pset_other in Hq by exact Pq. exists ob0. auto.
  - right. exists ob'. auto 6. Qed.

Theorem cell_move : forall tr g gh e s e' s' v cv b o q sk tk l lam f sig c gh1 t wo st0 K fm,
  Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  alook (ev e) v = Some (VRef sk l lam f) -> alook (vm g) v = Some cv -> NoDup (map snd (vm g)) -> NoDup (map fst (vm g)) ->
  runs_at tr b (oobj o, q) -> Some (path_orig (books_of tr) b) = image tr wo ->
  OriginGhost.pass gh (alook (OriginGhost.gv gh) v) (Some sk) tk sig c = (gh1, t) ->
  objt st0 = objt s -> store_cell o q (conv tk (VRef sk l lam f)) fm st0 = (Some tt, s') -> Slots g e ->
  (kx sk = true -> forall u, look (tmem tr) (vobj cv, []) = Some u -> wide tr u = true) ->
  osound (litid s) tr gh wo -> litid s' = litid s -> nid s' = nid s ->
  e' = (if xfer tk (VRef sk l lam f) then mkEnv7 (aset (ev e) v VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e) else e) ->
  let l0 := move_ev (vloc_ cv) b sk tk in
  let gh2 := OriginGhost.setco o q wo (OriginGhost.setc o q t gh1) in
  Rel (tr ++ l0) (vm g) (rslot g) gh2 e' s' /\ Kept (tr ++ l0) gh2 K.
Proof.
  intros tr g gh e s e' s' v cv b o q sk tk l lam f sig c gh1 t wo st0 K fm Rl Kp Aw Xv Vc Ns Nf Rb Po Ps Ob St Rn Sx Wo Li Ni Ee l0 gh2.
  pose proof (rl_tab Rl) as Tb.
  assert (Hw : sk <> KR -> holds tr gh (vobj cv, []) (alook (OriginGhost.gv gh) v)).
  { intro N. assert (M : OriginGhost.managedv (VRef sk l lam f) = Some l) by (destruct sk; try reflexivity; congruence).
    destruct (rl_var Rl _ Xv M) as (c0 & Vc0 & Hd). assert (c0 = cv) by congruence. subst c0. exact Hd. }
  destruct (@var_move_gen tr gh cv b (oobj o, q) sk tk l lam f sig c gh1 t _ Tb Rb Hw Sx Ps) as (Tb' & G & To & Mem & Mk & New & Ot).
  fold l0 in Tb', G, Mem, Mk, New. destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
  assert (G2 : Grows tr gh (tr ++ l0) gh2) by exact G.
  assert (Cell : forall o' q', pleqb (oobj o, q) (oobj o', q') = Nat.eqb o o' && peq q q').
  { intros o' q'. unfold pleqb. cbn [fst snd]. change (peqb q q') with (peq q q'). f_equal.
    unfold oobj. destruct (Nat.eqb_spec o o') as [->|N]; [apply Nat.eqb_refl|apply Nat.eqb_neq; lia]. }
  assert (Bind : forall c0 t0, (is_transfer sk tk = true -> c0 <> cv) -> holds tr gh (vobj c0, []) t0 -> holds (tr ++ l0) gh2 (vobj c0, []) t0).
  { intros c0 t0 N H. apply (holds_grows G2); [|exact H]. apply Mem.
    - intros Q. injection Q as Q. unfold oobj, vobj in Q. lia.
    - intros T Q. apply vplace_inj in Q. exact (N T Q). }
  assert (Im : forall w0, (forall i, w0 = OriginGhost.OW i -> 1 <= i <= OriginGhost.gn gh) -> image (tr ++ l0) w0 = image tr w0).
  { intros w0 H. exact (@image_app tr l0 gh w0 Tb H). }
  assert (Wr : forall i, wo = OriginGhost.OW i -> 1 <= i <= OriginGhost.gn gh). { intros i Qi. rewrite Qi in Wo. exact (proj1 Wo). }
  assert (Wo2 : osound (litid s) (tr ++ l0) gh2 wo) by exact (@osound_app _ tr l0 gh gh2 wo Tb (proj1 G) Wo).
  assert (Cor : forall o' q', OriginGhost.corig gh2 o' q' = if Nat.eqb o o' && peq q q' then wo else OriginGhost.corig gh o' q').
  { intros o' q'. unfold gh2. rewrite OriginInvPlaces.corig_set. destruct (Nat.eqb o o' && peq q q'); [reflexivity|].
    unfold OriginGhost.corig. cbn [OriginGhost.setc OriginGhost.gco]. rewrite Tgco. reflexivity. }
  assert (Src : forall o' ob' q' x y, alook (objt s') o' = Some ob' -> alive ob' = true -> plook (cells ob') q' = Some x ->
            OriginGhost.managedv x = Some y ->
            (Nat.eqb o o' && peq q q' = true /\ o' = o /\ q' = q /\ OriginGhost.managedv (conv tk (VRef sk l lam f)) = Some y) \/
            (Nat.eqb o o' && peq q q' = false /\ exists ob, alook (objt s) o' = Some ob /\ alive ob = true /\ plook (cells ob) q' = Some x)).
  { intros o' ob' q' x y Ho Al Hq M. destruct (@cell_after _ _ _ _ _ _ _ _ _ _ St Ho Al Hq) as [(-> & Pq & ->)|(ob & Ho0 & Al0 & Hq0 & N)].
    - left. rewrite Nat.eqb_refl, Pq. apply OriginInvPlaces.peq_eq in Pq. subst q'. auto 6.
    - right. split; [destruct N as [N|N]; [destruct (Nat.eqb_spec o o'); [contradiction|reflexivity]|rewrite N; apply andb_false_r]|].
      exists ob. rewrite <- Ob. auto. }
  split.
  - constructor.
    + apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb'].
    + intros u x y Hu M. change (OriginGhost.gv gh2) with (OriginGhost.gv gh1). rewrite Tgv.
      assert (Hu0 : alook (ev e) u = Some x /\ (is_transfer sk tk = true -> u <> v)).
      { rewrite Ee in Hu. match type of Hu with context [if ?c then _ else _] => change c with (is_transfer sk tk) in Hu end. destruct (is_transfer sk tk) eqn:T.
        - cbn [ev] in Hu. rewrite alook_aset_ in Hu. destruct (Nat.eqb_spec v u) as [<-|N]; [injection Hu as <-; discriminate M|]. auto.
        - split; [exact Hu|discriminate]. }
      destruct Hu0 as [Hu0 N]. destruct (rl_var Rl _ Hu0 M) as (c0 & Vc0 & Hd). exists c0. split; [exact Vc0|]. apply Bind; [|exact Hd].
      intros T Q. apply (N T). apply (snd_inj (vm g) u v cv Nf Ns); congruence.
    + intros o' ob' q' x y Ho Al Hq M. rewrite Cor.
      destruct (Src _ _ _ _ _ Ho Al Hq M) as [(Same & -> & -> & My)|(Diff & ob & Ho0 & Al0 & Hq0)].
      * rewrite Same. destruct (New _ My) as [Hn Mn].
        assert (Ct : OriginGhost.ctok gh2 o q = t).
        { destruct Hn as (k & -> & _). exact (OriginInvPlaces.ctok_setc_same gh1 o q k). }
        rewrite Ct. split; [exact Hn|]. split; [refine (eq_trans (Im _ Wr) (eq_trans (eq_sym Po) (eq_sym Mn)))|].
        intros j Q. rewrite Q in Wo2. exact (proj1 Wo2).
      * rewrite Diff. destruct (rl_cell Rl _ _ Ho0 Al0 Hq0 M) as (Hd & Imc & Rg).
        assert (Ct : OriginGhost.ctok gh2 o' q' = OriginGhost.ctok gh o' q').
        { change (OriginGhost.ctok gh2 o' q') with (OriginGhost.ctok (OriginGhost.setc o q t gh1) o' q'). rewrite OriginInvPlaces.ctok_setc_other.
          - unfold OriginGhost.ctok, OriginGhost.cells_of. rewrite Tgc. reflexivity.
          - destruct (Nat.eq_dec o o') as [<-|N]; [right|left; exact N]. rewrite Nat.eqb_refl in Diff. exact Diff. }
        rewrite Ct. split; [|split].
        -- apply (holds_grows G2); [|exact Hd]. apply Mem.
           ++ intros Q. assert (pleqb (oobj o, q) (oobj o', q') = true) by (rewrite Q; apply pleqb_refl). rewrite Cell, Diff in H. discriminate H.
           ++ intros _ Q. injection Q as Q _. unfold oobj, vobj in Q. lia.
        -- rewrite (Im _ Rg), Mk; [exact Imc|]. rewrite Cell. exact Diff.
        -- intros j Q. specialize (Rg j Q). destruct G. change (OriginGhost.gn gh2) with (OriginGhost.gn gh1). lia.
    + assert (Eo' : eo e' = eo e) by (rewrite Ee; match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity).
      apply (@origs_keep tr l0 gh gh2 e e' s s' Tb (proj1 G) (rl_org Rl)); auto; try lia.
      * exact (Ot _ (og_tok (rl_org Rl))).
      * intros o' ob' q' x y Ho Al Hq M. destruct (Src _ _ _ _ _ Ho Al Hq M) as [(Same & -> & -> & _)|(Diff & ob & Ho0 & Al0 & Hq0)].
        -- right. rewrite Cor, Same. exact Wo2.
        -- left. split; [rewrite Cor, Diff; reflexivity|eauto].
      * intros v0 oid Q. rewrite Eo' in Q. exact Q.
    + intros xs i x y Hx N M. change (OriginGhost.gr gh2) with (OriginGhost.gr gh1). rewrite Tgr.
      assert (Hx0 : eret e = Some xs) by (rewrite Ee in Hx; match type of Hx with context [if ?c then _ else _] => destruct c end; exact Hx).
      pose proof (rl_res Rl i Hx0 N M) as Hd. apply (holds_grows G2); [|exact Hd]. apply Mem.
      * intros Q. injection Q as Q. unfold oobj, vobj in Q. lia.
      * intros _ Q. apply vplace_inj in Q. assert (Li_ : i < length xs) by (apply nth_error_Some; congruence).
        apply (slot_free Rn Hx0 (c := cv)); [lia|]. rewrite <- Q. apply alook_some_in in Vc. apply in_map_iff. exists (v,cv). auto.
  - intros q0 k I. destruct (Aw _ _ I) as (c0 & -> & Lc & No & Nr). apply Bind; [|exact (Kp _ _ I)].
    intros _ Q. subst c0. apply No. unfold objs. apply in_or_app. left. apply alook_some_in in Vc. apply in_map_iff. exists (v,cv). auto. Qed.

(* ====================== SGst ====================== *)
Theorem sim_SGst : forall w, ASim (SGst w).
Proof.
  intros w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H Ty.
  cbn [exec_s] in H. unfold mbind in H. destruct (rdt e w (tkind (Some global_ty)) s) as [[[x1 e1]|] s1] eqn:Rd; [|discriminate H].
  unfold mget, tick, add_write, mmod in H. cbn [fst snd] in H. cbv beta iota in H.
  match type of H with context [store_cell ?i ?key ?val ?fm0 ?st3] => destruct (store_cell i key val fm0 st3) as [[[]|] s4] eqn:St; [|discriminate H]; set (st0 := st3) in * end.
  unfold mret in H. injection H as <- <-.
  destruct (rdt_spec_ _ _ _ _ Rd) as (sk & l & lam & f0 & Xv & -> & Ee & Ob & _).
  set (tk := tkind (Some global_ty)) in *.
  assert (Iv : In w (map fst (vm g))) by (apply (w_keys _ _ _ _ _ _ W); exact (key_alook _ _ _ Xv)).
  destruct (vc_in (vm g) w Iv) as [_ Vc]. set (cv := vc_ (vm g) w) in *.
  assert (Gi : gid s1 = gid s). { unfold rdt in Rd. rewrite Xv in Rd. unfold mbind, tick, add_use, mmod, mret in Rd. apply (f_equal snd) in Rd. cbn [snd] in Rd. rewrite <- Rd. reflexivity. }
  cbn [atom OriginGhost.gstep].
  assert (Mv : mv_var e g w (oobj (gid s), []) (tkind (Some global_ty)) = move_ev (vloc_ cv) (oobj (gid s), []) sk tk).
  { unfold mv_var, vkd. rewrite Xv. reflexivity. }
  rewrite Mv. change (OriginGhost.vk e w) with (match alook (ev e) w with Some x => vkind x | None => None end). rewrite Xv. cbn [vkind].
  change (Some KM) with tk.
  destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) w) (Some sk) tk (Rule.V HStat 0) (clk s)) as [gh1 t] eqn:Ps.
  set (l0 := move_ev (vloc_ cv) (oobj (gid s), []) sk tk) in *.
  pose proof (low_wk W Rn) as Lw.
  assert (Rb : runs_at tr (oobj (gid s), []) (oobj (gid s), [])) by (exists []; reflexivity).
  assert (Po : Some (path_orig (books_of tr) (oobj (gid s), [])) = image tr (OriginGhost.ON (gid s))) by reflexivity.
  assert (Gl : gid s <> litid s).
  { destruct Ty as (O_ & I_ & rt_ & _ & Hh & _). intro Q. pose proof (th_gid Hh) as A. pose proof (th_lit Hh) as B. rewrite Q, B in A. discriminate A. }
  assert (Wo : osound (litid s) tr gh (OriginGhost.ON (gid s))) by exact Gl.
  assert (Sx : kx sk = true -> forall u, look (tmem tr) (vobj cv, []) = Some u -> wide tr u = true).
  { intro Kx. exact (@var_stor _ _ _ _ _ _ _ _ _ _ _ W Kx Xv Vc). }
  assert (Li : litid s4 = litid s /\ nid s4 = nid s).
  { assert (A : litid s4 = litid st0 /\ nid s4 = nid st0).
    { unfold store_cell, modobj in St. destruct (alook (objt st0) (gid s1)); [|discriminate St]. injection St as <-. split; reflexivity. }
    destruct A as [A B]. rewrite A, B. unfold rdt in Rd. rewrite Xv in Rd. unfold mbind, tick, add_use, mmod, mret in Rd.
    apply (f_equal snd) in Rd. cbn [snd] in Rd. unfold st0. cbn [litid nid]. rewrite <- Rd. split; reflexivity. }
  destruct Li as [Li Ni].
  assert (St' : store_cell (gid s) [] (conv tk (VRef sk l lam f0)) (FN (gid s)) st0 = (Some tt, s4)) by (rewrite <- Gi; exact St).
  destruct (@cell_move tr g gh e s e1 s4 w cv (oobj (gid s), []) (gid s) [] sk tk l lam f0 (Rule.V HStat 0) (clk s) gh1 t (OriginGhost.ON (gid s)) st0 K (FN (gid s))
              Rl Kp Aw Xv Vc (w_objs_vm W) (w_vm _ _ _ _ _ _ W) Rb Po Ps Ob St' Rn Sx Wo Li Ni Ee) as [R2 K2].
  fold l0 in R2, K2.
  set (g2 := add_w (emit g l0)).
  assert (B : books g2 (tr ++ l0)) by exact (books_emit g l0 tr (w_books _ _ _ _ _ _ W)).
  assert (C : Bc g2 (tr ++ l0)) by exact (bc_emit l0 (w_books _ _ _ _ _ _ W) Cb).
  assert (Lw1_ : Low g e1) by (apply (@low_eq g e); [repeat match goal with H : e1 = _ |- _ => rewrite H end; repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity|exact Lw]).
  destruct (@temps_sim g g2 _ _ e1 s4 K B C R2 K2 Lw1_ (away_olds Aw)) as (l2 & E2 & C3 & R3 & K3).
  exists (l0 ++ l2). rewrite app_assoc. auto. Qed.

(* ====================== SStore ====================== *)
(** a way that the run can go with the operand already taken, it goes without *)
Definition dead (e:env) (w:nat) : env := mkEnv7 (aset (ev e) w VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e).
Lemma force_dead : forall e w x o, alook (ev e) w = Some x -> in_force (dead e w) o = in_force e o.
Proof. intros e w x o X. unfold in_force, in_decl, dead. cbn [ev eo decl]. rewrite alook_aset_. destruct (Nat.eqb_spec w o) as [<-|N]; [rewrite X|]; reflexivity. Qed.
Lemma way_dead : forall e w x pl s r s1, alook (ev e) w = Some x -> res_old (dead e w) pl s = (Some r, s1) ->
  res_old e pl s = (Some r, s1) /\ (forall g, tres (dead e w) g pl s = tres e g pl s) /\ (forall gh, OriginGhost.way gh (dead e w) pl s = OriginGhost.way gh e pl s).
Proof.
  intros e w x0 pl. induction pl as [o p|v p|c IH p]; intros s r s1 X0 H.
  - pose proof (@force_dead e w x0 o X0) as Fd. split; [|split].
    + cbn [res_old] in H |- *. rewrite Fd in H. exact H.
    + intro g. cbn [tres]. rewrite Fd. reflexivity.
    + intro gh. cbn [OriginGhost.way]. rewrite Fd. reflexivity.
  - cbn [res_old] in H. unfold mbind in H. destruct (rd (dead e w) v false s) as [[[x e2]|] s2] eqn:Rd; [|discriminate H].
    pose proof Rd as Rd0. unfold rd in Rd0. cbn [dead ev] in Rd0. rewrite alook_aset_ in Rd0.
    destruct (Nat.eqb_spec w v) as [->|N]; [discriminate Rd0|].
    assert (A : alook (ev (dead e w)) v = alook (ev e) v).
    { cbn [dead ev]. rewrite alook_aset_. destruct (Nat.eqb_spec w v); [contradiction|reflexivity]. }
    split; [|split].
    + cbn [res_old]. unfold mbind. unfold rd in Rd |- *. rewrite A in Rd. destruct (alook (ev e) v) as [[|k l lam f]|]; try discriminate Rd.
      unfold mbind, tick, add_use, mmod, mret in Rd |- *. cbn [andb] in Rd |- *. injection Rd as <- _ <-. exact H.
    + intro g. cbn [tres]. rewrite A. reflexivity.
    + intro gh. reflexivity.
  - cbn [res_old] in H. unfold mbind in H. destruct (res_old (dead e w) c s) as [[le|] s2] eqn:E; [|discriminate H].
    destruct (IH s le s2 X0 E) as (A & B & C). split; [|split].
    + cbn [res_old]. unfold mbind. rewrite A. exact H.
    + intro g. cbn [tres]. rewrite B. reflexivity.
    + intro gh. cbn [OriginGhost.way]. rewrite C. unfold OriginGhost.locate. rewrite E, A. reflexivity. Qed.

Theorem sim_SStore : forall pl w, ASim (SStore pl w).
Proof.
  intros pl w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H Ty.
  assert (Lx : lit_noX s) by (destruct Ty as (Oy & Iy & rty & _ & Ty_ & _); exact (lit_noX_ty Ty_)).
  cbn [exec_s] in H. unfold mbind at 1 in H. destruct (rdt e w (ptk e pl) s) as [[[x1 e1]|] s0_] eqn:Rd; [|discriminate H].
  destruct (rdt_spec_ _ _ _ _ Rd) as (sk & l & lam & f0 & Xv & Ex1 & Ee & Ob0 & _).
  set (tk := ptk e pl) in *. cbn [fst snd] in H.
  unfold mbind at 1 in H. destruct (res e1 pl s0_) as [[r|] s2] eqn:Rs; [|discriminate H].
  unfold tick, add_write, mbind at 1 2, mmod in H. cbv beta iota in H. unfold mbind at 1 in H.
  match type of H with context [store_cell ?i ?key ?val ?fm0 ?st3] => destruct (store_cell i key val fm0 st3) as [[[]|] s4] eqn:St; [|discriminate H]; set (st0 := st3) in * end.
  unfold mret in H. injection H as <- <-.
  assert (Iv : In w (map fst (vm g))) by (apply (w_keys _ _ _ _ _ _ W); exact (key_alook _ _ _ Xv)).
  destruct (vc_in (vm g) w Iv) as [_ Vc]. set (cv := vc_ (vm g) w) in *.
  pose proof (wc_fr _ _ _ _ _ W) as F. set (O' := h_hidden (decl e) (vstack g) ++ O) in *.
  pose proof Rs as Rs0. unfold res, mbind in Rs0. destruct (elems_pl pl s0_) as [[pl'|] s3] eqn:El; [|discriminate Rs0].
  pose proof (elems_mem _ _ _ _ El) as M2. pose proof M2 as (Mo & _).
  assert (Mo3 : objt s3 = objt s) by (rewrite Mo; exact Ob0).
  assert (HC : cells_held s3 (Hall e g s O')) by (apply fr_cells; exact Mo3).
  pose proof (low_wk W Rn) as Lw.
  assert (M0 : same_mem s s0_).
  { unfold rdt in Rd. rewrite Xv in Rd. unfold mbind, tick, add_use, mmod, mret in Rd.
    apply (f_equal snd) in Rd. cbn [snd] in Rd. rewrite <- Rd. repeat split. }
  assert (Msf : same_mem s s3) by exact (sm_trans _ _ _ M0 M2).
  assert (D : res_old e pl' s3 = (Some r, s2) /\ (forall g0, tres e1 g0 pl' s3 = tres e g0 pl' s3) /\
              (forall gh0, OriginGhost.way gh0 e1 pl' s3 = OriginGhost.way gh0 e pl' s3)).
  { match type of Ee with context [if ?c then _ else _] => destruct c end; [change (mkEnv7 (aset (ev e) w VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e)) with (dead e w) in Ee|]; subst e1.
    - destruct (@way_dead e w _ _ _ _ _ Xv Rs0) as (A & B & C). auto.
    - auto. }
  destruct D as (Re & Dt & Dw).
  destruct (@way_sim e pl' g s3 r s2 tr gh K (Hall e g s O') Re (fr_books _ _ _ _ _ _ F) Cb (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F)
              (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) HC (rel_mem Msf Rl) Kp Lw (away_olds Aw)
              (@lit_noX_same s s3 (proj1 Msf) (proj1 (proj2 (proj2 (proj2 Msf)))) Lx))
    as (g1 & lc0 & orig & tr1 & ds & gh1 & wo & [via_ vis_] & T & Wy & Sp & G1 & R1 & E1 & Vi1 & In1 & Po & Wo1n & Wor); cbn [fst snd] in Vi1, In1.
  assert (Tp : tplace e1 g pl s0_ = (g1, lc0, Some (fst (fst r), orig), s3)) by (unfold tplace, chosen; rewrite El, Dt; exact T).
  set (o := fst (fst (fst r))). set (q := snd (fst (fst r))).
  assert (Lc : OriginGhost.locate e1 pl' s3 = Some (o, q)).
  { unfold OriginGhost.locate. rewrite Rs0. unfold o, q. destruct r as [[[a b] c] d]. reflexivity. }
  cbn [atom]. fold tk. rewrite Rd. cbn [fst snd]. fold tk. rewrite Tp.
  pose proof (st_same Sp) as Sf. pose proof Sf as (V1 & _ & Rs1 & _).
  assert (Vg1 : vc g1 w = cv) by (unfold vc; rewrite V1, Vc; reflexivity).
  assert (Mv : mv_var e g1 w lc0 tk = move_ev (vloc_ cv) lc0 sk tk).
  { unfold mv_var, vkd. rewrite Xv, Vg1. reflexivity. }
  rewrite Mv. cbn [OriginGhost.gstep]. fold tk. rewrite Rd. cbn [snd fst]. rewrite El, Dw, Wy.
  change (OriginGhost.vk e w) with (match alook (ev e) w with Some x => vkind x | None => None end). rewrite Xv. cbn [vkind].
  match goal with |- context [OriginGhost.pass gh1 _ _ tk ?sg0 _] => set (sig := sg0) end.
  destruct (OriginGhost.pass gh1 (alook (OriginGhost.gv gh1) w) (Some sk) tk sig (clk s)) as [gh2 t] eqn:Ps.
  rewrite Lc.
  set (l0 := move_ev (vloc_ cv) lc0 sk tk).
  assert (Rb : runs_at (tr ++ tr1) lc0 (oobj o, q)) by (exists ds; exact E1).
  assert (Ob1 : objt st0 = objt s3).
  { change (objt st0) with (objt s2). pose proof (res_old_mem _ _ _ _ _ Re) as (Q & _). exact Q. }
  assert (St' : store_cell o q (conv tk (VRef sk l lam f0)) (snd r) st0 = (Some tt, s4)) by (rewrite <- Ex1; exact St).
  pose proof (st_rel Sp) as Rl1. rewrite <- V1, <- Rs1 in Rl1.
  assert (Aw1 : Away g1 K).
  { intros q0 k0 I. destruct (Aw _ _ I) as (c0 & Qc & Lc0 & No & Nr). exists c0. destruct Sf as (Va & Sa & Ra & La).
    split; [exact Qc|]. split; [lia|]. split; [unfold objs in *; rewrite Va, Sa; exact No|rewrite Ra; exact Nr]. }
  assert (Vc1 : alook (vm g1) w = Some cv) by (rewrite V1; exact Vc).
  assert (Ns1 : NoDup (map snd (vm g1))) by (rewrite V1; exact (w_objs_vm W)).
  assert (Nf1 : NoDup (map fst (vm g1))) by (rewrite V1; exact (w_vm _ _ _ _ _ _ W)).
  assert (Rn1 : Slots g1 e) by exact (slots_same Sf Rn).
  assert (Sx : kx sk = true -> forall u, look (tmem (tr ++ tr1)) (vobj cv, []) = Some u -> wide (tr ++ tr1) u = true).
  { intros Kx u Lu.
    assert (I : In (vp (vm g) w, VRef sk l lam f0) (Hall e g s O')) by (apply held_var; exact Xv).
    destruct (val_at _ _ _ _ _ _ (R1 _ I) ltac:(intros ->; discriminate Kx)) as (t0 & Lt & _ & Tr_ & _).
    assert (Q : vp (vm g) w = (vobj cv, [])) by (unfold vp, vplace, vc_; rewrite Vc; reflexivity).
    rewrite Q in Lt. unfold mem_of in Lt. unfold tmem in Lu.
    assert (Qu : t0 = u) by (apply (f_equal (fun z => match z with Some y0 => y0 | None => 0 end) (eq_trans (eq_sym Lt) Lu))).
    subst u. apply excl_wide. unfold tribe_ok in Tr_. destruct sk; try discriminate Kx; apply andb_prop in Tr_ as [A9 _]; exact A9. }
  assert (L3 : litid s3 = litid s) by (pose proof Msf as (_ & _ & _ & L & _); exact L).
  assert (Wos : osound (litid s3) (tr ++ tr1) gh1 wo).
  { destruct Wo1n as [W1|(_ & _ & u & ds0 & Eds & St0)]; [exact W1|].
    assert (Hd : forall u r0, ds = u :: r0 -> wide (tr ++ tr1) u = true).
    { assert (Rs' : res e pl s0_ = (Some r, s2)) by (unfold res, mbind; rewrite El; exact Re).
      assert (Fr0 : Fr g tr e s0_ O' (map fst (vm g))).
      { pose proof (@quiet_fr g tr e s s0_ O' (map fst (vm g)) g [] F) as Z. rewrite !app_nil_r in Z. apply Z.
        - exact (fr_books _ _ _ _ _ _ F).
        - apply same_refl.
        - exact (fr_good _ _ _ _ _ _ F).
        - exact (fr_rep _ _ _ _ _ _ F).
        - exact Ob0.
        - exact (fr_full _ _ _ _ _ _ F). }
      assert (Ty0 : Typ P (SStore pl w) e s0_ g).
      { destruct Ty as (O_ & I_ & rt_ & A & B & C & D). exists O_, I_, rt_. split; [exact A|]. split; [exact (tyh_same M0 B)|]. split; [exact C|exact D]. }
      apply (@way_stor P (SStore pl w) e s0_ g tr O' (map fst (vm g)) pl r s2 g1 lc0 orig s3 tr1 (eloc (fst (fst r))) ds Ty0 Fr0); auto.
      - intros I rt Bo. destruct (Bo (SStore pl w)) as [Wf _]; [left; reflexivity|]. cbn [wf_stmt] in Wf. apply andb_prop in Wf as [Wa St_].
        destruct (wf_place I pl) as [t0|]; [eauto|]. exfalso. destruct (tlookup (vars I) w); discriminate Wa.
      - unfold tplace, chosen. rewrite El. exact T.
      - exact (st_books Sp). }
    pose proof (Hd _ _ Eds) as S1. rewrite S1 in St0. discriminate St0. }
  assert (Li : litid s4 = litid s3 /\ nid s4 = nid s3).
  { assert (A : litid s4 = litid st0 /\ nid s4 = nid st0).
    { unfold store_cell, modobj in St. destruct (alook (objt st0) (fst (fst (fst r)))); [|discriminate St]. injection St as <-. split; reflexivity. }
    pose proof (res_old_mem _ _ _ _ _ Re) as (_ & _ & _ & L2_ & _ & N2_ & _). destruct A as [A B]. split.
    - rewrite A. unfold st0. cbn [litid]. exact L2_.
    - rewrite B. unfold st0. cbn [nid]. exact N2_. }
  destruct Li as [Li Ni].
  destruct (@cell_move (tr ++ tr1) g1 gh1 e s3 e1 s4 w cv lc0 o q sk tk l lam f0 sig (clk s) gh2 t wo st0 K (snd r)
              Rl1 (st_kept Sp) Aw1 Xv Vc1 Ns1 Nf1 Rb Po Ps Ob1 St' Rn1 Sx Wos Li Ni Ee) as [R2 K2].
  fold l0 in R2, K2. rewrite V1, Rs1 in R2.
  set (g2 := add_w (emit g1 l0)).
  assert (B : books g2 ((tr ++ tr1) ++ l0)) by exact (books_emit g1 l0 _ (st_books Sp)).
  assert (C : Bc g2 ((tr ++ tr1) ++ l0)) by exact (bc_emit l0 (st_books Sp) (st_bc Sp)).
  assert (Lw1_ : Low g e1) by (apply (@low_eq g e); [repeat match goal with H : e1 = _ |- _ => rewrite H end; repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity|exact Lw]).
  destruct (@temps_sim g g2 _ _ e1 s4 K B C R2 K2 Lw1_ (away_olds Aw)) as (l2 & E2 & C3 & R3 & K3).
  assert (Q : ((tr ++ tr1) ++ l0) ++ l2 = tr ++ (tr1 ++ l0 ++ l2)) by (rewrite <- !app_assoc; reflexivity).
  rewrite Q in E2, C3, R3, K3. exists (tr1 ++ l0 ++ l2). auto. Qed.
End WithTable.

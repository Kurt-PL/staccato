(** LifetimeCover.v -- (1): at every step of the run, the position of the walk lies in the lifetime that the walk gives to every binding in scope, in every
    live frame, that holds something; or the binding is an object whose end ([SKill]) lies behind ([gone]).  One induction over the run ([LoggedRun.uexec]) beside the walk. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Ways Stops CallContract Wf Resolve TokenGhost UnfoldedFacts WalkCounters FrameNames Trace TraceSem TraceExec LoggedRun RunKinds.
Import ListNotations.
Set Implicit Arguments.
Abbreviation alk := Sem.alook.
Section WithTable.
Context {TB:Table}.

(* ====================================================================================================================================
   holding and covering
   ==================================================================================================================================== *)
Definition holds (e:env) (v:nat) : Prop := exists k l lam f, alk (ev e) v = Some (VRef k l lam f).
Definition spans (w:facts) (h:hid) (p:nat) (c:cover) : bool :=
  hid_eqb (chid c) h && Nat.leb (clo c) p && match fst (cov_end w c) with None => true | Some x => Nat.leb p x end.
Definition covered (w:facts) (h:hid) (p:nat) : bool := existsb (spans w h p) (fC w).
Definition cov (w:facts) (h:hid) (lo hi:nat) : Prop := forall q, lo <= q <= hi -> covered w h q = true.
Lemma cov_sub : forall w h a b a' b', cov w h a b -> a <= a' -> b' <= b -> cov w h a' b'.
Proof. intros w h a b a' b' H A B q Q. apply H. lia. Qed.
Lemma covd_dec : forall w h a b, {cov w h a b} + {~ cov w h a b}.
Proof. intros w h a b. destruct (forallb (covered w h) (seq a (S b - a))) eqn:E.
  - left. intros q Q. rewrite forallb_forall in E. apply E, in_seq. lia.
  - right. intro C. assert (K : forallb (covered w h) (seq a (S b - a)) = true) by (apply forallb_forall; intros q I; apply C; apply in_seq in I; lia). congruence. Qed.
Lemma hid_refl : forall h, hid_eqb h h = true.
Proof. destruct h; cbn; rewrite ?Nat.eqb_refl; reflexivity. Qed.
Lemma cov_by : forall w h lo hi c x, In c (fC w) -> chid c = h -> clo c <= lo -> fst (cov_end w c) = Some x -> hi <= x -> cov w h lo hi.
Proof. intros w h lo hi c x I E A B C q Q. unfold covered. apply existsb_exists. exists c. split; [exact I|].
  unfold spans. rewrite E, B, hid_refl. cbn [andb]. apply andb_true_iff. split; apply Nat.leb_le; lia. Qed.

(** the end of the object [v] of the frame [f], which is [o] now, is written before the position [q], and the run [L] has been there *)
Definition gone (w:facts) (L:ulog) (f v o q:nat) : Prop := exists pk z e, In (Ends f v pk) (falt w) /\ pk < q /\
  In z L /\ epos z = pk /\ elap z = None /\ (exists K, efr z = (f,e) :: K) /\ ewhy e = None /\ alk (eo e) v = Some o.
Lemma gone_le : forall w L L' f v o q q', gone w L f v o q -> incl L L' -> q <= q' -> gone w L' f v o q'.
Proof. intros w L L' f v o q q' (pk & z & e & I & Lt & Iz & R) Li Le. exists pk, z, e. split; [exact I|]. split; [lia|]. split; [exact (Li _ Iz)|exact R]. Qed.
Definition frame_ok_ (w:facts) (L:ulog) (q:nat) (f:nat * env) : Prop :=
  (forall v o, alk (eo (snd f)) v = Some o -> covered w (HObj (fst f) v) q = true \/ gone w L (fst f) v o q) /\
  (forall v, holds (snd f) v -> covered w (HVar (fst f) v) q = true).
(** [L]: the entries before [x] *)
Definition good_ (w:facts) (L:ulog) (x:lentry) : Prop := Forall (frame_ok_ w L (epos x)) (efr x).
Fixpoint goodL (w:facts) (L:ulog) : Prop := match L with [] => True | x :: r => good_ w r x /\ goodL w r end.
Lemma good_note : forall w g q lap fs L, Forall (frame_ok_ w L q) fs -> goodL w L -> goodL w (note g q lap fs L).
Proof. intros. split; assumption. Qed.
Lemma goodL_at : forall w A x r, goodL w (A ++ x :: r) -> good_ w r x.
Proof. intros w A x r. induction A as [|a A IH]; intros [H K]; [exact H|exact (IH K)]. Qed.
Definition kframes (w:facts) (L:ulog) (lo hi:nat) (K:list (nat*env)) : Prop := forall q, lo <= q <= hi -> Forall (frame_ok_ w L q) K.
Lemma kframes_sub : forall w L L' K a b a' b', kframes w L a b K -> incl L L' -> a <= a' -> b' <= b -> kframes w L' a' b' K.
Proof. intros w L L' K a b a' b' H I A B q Hq. eapply Forall_impl; [|exact (H q ltac:(lia))]. intros [f e] [X Y]. split; [|exact Y].
  intros v o Hv. destruct (X v o Hv) as [C|C]; [left; exact C|right; exact (gone_le C I (le_n _))]. Qed.

(* ====================================================================================================================================
   the facts to come
   ==================================================================================================================================== *)
Definition Fut (Os:list nat) (w ws:facts) : Prop :=
  app_of (fC w) (fC ws) /\ (fnblk w <= fnblk ws /\ incl (falt w) (falt ws)) /\
  forall i, i < fnblk w -> (In i Os -> bs (blook ws i) = bs (blook w i)) /\ (~ In i Os -> blook ws i = blook w i).
Lemma Fut_ext : forall Os n m w w1 ws, WalkCounters.ext n m w w1 -> Fut Os w1 ws -> Fut Os w ws.
Proof. intros Os n m w w1 ws E (A & B & C). split; [eapply app_trans; [apply (ext_C E)|exact A]|].
  split; [split; [pose proof (ext_nb E); lia|exact (incl_tran (ext_F E) (proj2 B))]|]. intros i Hi.
  assert (Hi1 : i < fnblk w1) by (pose proof (ext_nb E); lia). destruct (C i Hi1) as [C1 C2].
  rewrite <- (ext_B E Hi). split; assumption. Qed.
Lemma Fut_alt : forall Os r w ws, Fut Os (with_alt r w) ws -> Fut Os w ws.
Proof. intros Os r w ws. exact (Fut_ext (e_alt r w)). Qed.

Lemma blook_close_same : forall i w, blook (close_blk i w) i = Rule.mkB (bpar (blook w i)) (bloop (blook w i)) (bs (blook w i)) (fpos w).
Proof. intros i w. unfold close_blk. cbv zeta. unfold blook at 1, alook_. cbn [fblk find fst snd]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma blook_close_other : forall i j w, i <> j -> blook (close_blk j w) i = blook w i.
Proof. intros i j w N. eapply blook_cons; [reflexivity|exact N]. Qed.
(** leaving a block: the block is one of the open ones before it is closed *)
Lemma Fut_close : forall Os i w ws, i < fnblk w -> ~ In i Os -> Fut Os (close_blk i w) ws ->
  Fut (i :: Os) w ws /\ be (blook ws i) = fpos w /\ bs (blook ws i) = bs (blook w i).
Proof. intros Os i w ws Hi Ni (A & B & C).
  assert (Q : blook ws i = blook (close_blk i w) i) by (apply (proj2 (C i Hi)), Ni).
  rewrite blook_close_same in Q. split; [|rewrite Q; split; reflexivity].
  split; [exact A|]. split; [exact B|]. intros j Hj. destruct (C j Hj) as [C1 C2].
  destruct (Nat.eq_dec j i) as [->|N].
  - split; [intros _; rewrite Q; reflexivity|intro H; exfalso; apply H; left; reflexivity].
  - rewrite (blook_close_other w N) in C1, C2. split.
    + intros [E|I]; [congruence|exact (C1 I)].
    + intro H. apply C2. intro I. apply H. right. exact I. Qed.

(* ====================================================================================================================================
   the environment
   ==================================================================================================================================== *)
Definition names_ (l:list dent) : list nat := map dn l.
(** what changes of an environment by a statement that declares nothing: only the variables of [X] may begin to hold something *)
Record Mod (e e1:env) (X:list nat) : Prop := mkMod {
  m_decl : decl e1 = decl e; m_eo : eo e1 = eo e;
  m_force : forall v, in_force e1 v = true -> in_force e v = true;
  m_holds : forall v, holds e1 v -> holds e v \/ In v X;
  m_nd : nd e -> nd e1 }.
Lemma mod_refl : forall e X, Mod e e X.
Proof. intros. constructor; auto. Qed.
Lemma mod_weak : forall e e1 X Y, Mod e e1 X -> (forall v, In v X -> In v Y) -> Mod e e1 Y.
Proof. intros e e1 X Y [A B C D E] H. constructor; auto. intros v K. destruct (D v K); auto. Qed.
Lemma mod_trans : forall a b c X Y, Mod a b X -> Mod b c Y -> Mod a c (X ++ Y).
Proof. intros a b c X Y [A B C D E] [A' B' C' D' E']. constructor; try congruence; auto.
  intros v H. destruct (D' v H) as [H1|H1]; [destruct (D v H1)|]; auto using in_or_app. Qed.

Lemma in_force_aset : forall e v x u, alk (ev e) v <> None \/ in_force e v = true ->
  in_force (mkEnv7 (aset (ev e) v x) (eo e) (decl e) (ewhy e) (eti e) (ert e)) u = true -> in_force e u = true.
Proof. intros e v x u Hv H. unfold in_force, in_decl in *. cbn [decl ev eo] in H. rewrite alook_aset in H.
  destruct (Nat.eqb_spec v u) as [->|N]; [|exact H].
  destruct Hv as [Hv|Hv]; [|exact Hv]. destruct (alk (ev e) u); [|congruence]. rewrite orb_true_r. reflexivity. Qed.
Lemma holds_aset : forall e v x u e', ev e' = aset (ev e) v x -> holds e' u -> (u = v /\ exists k l lam f, x = VRef k l lam f) \/ (u <> v /\ holds e u).
Proof. intros e v x u e' E (k & l & lam & f & H). rewrite E, alook_aset in H. destruct (Nat.eqb_spec v u) as [->|N].
  - injection H as ->. left. split; [reflexivity|eauto].
  - right. split; [congruence|]. exists k, l, lam, f. exact H. Qed.

Definition dead (e:env) (w:nat) : env := mkEnv7 (aset (ev e) w VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e).
Lemma mod_dead : forall e w x, alk (ev e) w = Some x -> Mod e (dead e w) [] /\ ~ holds (dead e w) w.
Proof. intros e w x H. split.
  - constructor; try reflexivity.
    + intros v K. eapply in_force_aset; [left; rewrite H; discriminate|exact K].
    + intros v K. apply (@holds_aset e w VDead) in K; [|reflexivity]. destruct K as [[_ (k & l & lam & f & Q)]|[_ K]]; [discriminate Q|auto].
    + intros [A B]. split; cbn [dead ev eo]; [apply aset_nd, A|exact B].
  - intro K. apply (@holds_aset e w VDead) in K; [|reflexivity]. destruct K as [[_ (k & l & lam & f & Q)]|[N _]]; [discriminate Q|congruence]. Qed.

Lemma define_mod : forall e v x s e' s', define e v x s = (Some e', s') ->
  Mod e e' [v] /\ (forall u, u <> v -> alk (ev e') u = alk (ev e) u).
Proof. intros e v x s e' s' H. unfold define in H. destruct (in_force e v) eqn:F; [|unfold mabort in H; discriminate].
  unfold mret in H. injection H as <- <-. unfold env_set. split.
  - constructor; try reflexivity.
    + intros u K. eapply in_force_aset; [right; exact F|exact K].
    + intros u K. eapply holds_aset in K; [|reflexivity]. destruct K as [[-> _]|[_ K]]; [right; left; reflexivity|left; exact K].
    + intros [A B]. split; cbn [ev eo]; [apply aset_nd, A|exact B].
  - intros u N. cbn [ev]. rewrite alook_aset. destruct (Nat.eqb_spec v u); [congruence|reflexivity]. Qed.

Lemma rdt_mod : forall e w tk s xe s', rdt e w tk s = (Some xe, s') ->
  exists x, alk (ev e) w = Some x /\ x <> VDead /\ fst xe = conv tk x /\ Mod e (snd xe) [] /\ (xfer tk x = true -> ~ holds (snd xe) w).
Proof. intros e w tk s xe s' H. unfold rdt in H. destruct (alk (ev e) w) as [x|] eqn:Hw; [|unfold mabort in H; discriminate].
  assert (N : x <> VDead). { intros ->. unfold mabort in H. discriminate. }
  exists x. split; [reflexivity|]. split; [exact N|]. destruct x as [|k l lam f]; [congruence|].
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- _. cbn [fst snd]. split; [reflexivity|].
  change (is_transfer k tk) with (xfer tk (VRef k l lam f)). destruct (xfer tk (VRef k l lam f)).
  - destruct (@mod_dead e w _ Hw) as [A B]. split; [exact A|intros _; exact B].
  - split; [apply mod_refl|discriminate]. Qed.
Lemma rd_mod : forall e w mv s xe s', rd e w mv s = (Some xe, s') -> Mod e (snd xe) [].
Proof. intros e w mv s xe s' H. unfold rd in H. destruct (alk (ev e) w) as [x|] eqn:Hw; [|unfold mabort in H; discriminate].
  destruct x as [|k l lam f]; [unfold mabort in H; discriminate|].
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- _. cbn [fst snd].
  destruct (andb mv _); [apply (@mod_dead e w _ Hw)|apply mod_refl]. Qed.

(* ====================================================================================================================================
   the walk keeps the typing of the frame
   ==================================================================================================================================== *)
Definition sameT (F F':Rule.frame) : Prop := ffid F' = ffid F /\ fty F' = fty F /\ fret F' = fret F.
Lemma sameT_refl : forall F, sameT F F. Proof. repeat split. Qed.
Lemma sameT_trans : forall a b c, sameT a b -> sameT b c -> sameT a c.
Proof. intros a b c (A & B & C) (A' & B' & C'). repeat split; congruence. Qed.
Lemma transfers_same : forall P F F' s v, sameT F F' -> transfers P F' s v = transfers P F s v.
Proof. intros P F F' s v (_ & B & C). destruct s; cbn [transfers]; unfold isx, vtype; rewrite ?B, ?C; reflexivity. Qed.
Lemma empties_same : forall P F F' v, sameT F F' -> forall s, s5_empties P F' s v = s5_empties P F s v.
Proof. intros P F F' v T s. apply empties_ext. intros x _ _. exact (transfers_same P x v T). Qed.
(** a statement, a list may be left by the way [k] with [v] not emptied *)
Definition lv (P:prog) (F:Rule.frame) (v:nat) (s:stmt) (k:option nat) : bool := leaves_by (fun x => transfers P F x v) s k.
Definition lvl (P:prog) (F:Rule.frame) (v:nat) (l:list stmt) (k:option nat) : bool := list_by (fun x => transfers P F x v) l k.
Lemma lv_same : forall P F F' v s k, sameT F F' -> lv P F' v s k = lv P F v s k.
Proof. intros P F F' v s k T. apply leaves_ext. intros x _ _. exact (transfers_same P x v T). Qed.
Lemma lvl_cons : forall P F v s r k, lvl P F v (s :: r) k = (match k with Some _ => lv P F v s k | None => false end) || (lv P F v s None && lvl P F v r k).
Proof. reflexivity. Qed.
Lemma lvl_same : forall P F F' v l k, sameT F F' -> lvl P F' v l k = lvl P F v l k.
Proof. intros P F F' v l k T. induction l as [|s r IH]; [reflexivity|]. rewrite !lvl_cons, IH. destruct k; rewrite ?(lv_same P v s _ T); reflexivity. Qed.
Lemma lv_empties : forall P F v s, lv P F v s None = true -> s5_empties P F s v = false.
Proof. intros P F v s H. unfold s5_empties. unfold lv in H. rewrite H. reflexivity. Qed.

Definition defsl (l:list stmt) : list nat := flat_map st_defs l.
Lemma defs_blk : forall b, st_defs (SBlk b) = defsl b.
Proof. induction b as [|x r IH]; [reflexivity|]. unfold defsl in *. cbn [flat_map]. rewrite <- IH. reflexivity. Qed.
Lemma defs_loop : forall b, st_defs (SLoop b) = defsl b.
Proof. exact defs_blk. Qed.
Lemma defs_if : forall a b, st_defs (SIf a b) = defsl a ++ defsl b.
Proof. intros. rewrite <- !defs_blk. reflexivity. Qed.

Definition ments (v:nat) (l:list stmt) : bool := existsb (fun s => mentions s v) l.
Lemma last_fold : forall v l m, fold_left (fun m s => if mentions s v then Some s else m) l m =
  if ments v l then last_mention l v else m.
Proof. intros v. induction l as [|a r IH]; intro m; [reflexivity|]. unfold last_mention, ments in *. cbn [fold_left existsb].
  rewrite IH. rewrite (IH (if mentions a v then Some a else None)).
  destruct (existsb (fun s => mentions s v) r); [rewrite orb_true_r; reflexivity|]. rewrite orb_false_r.
  destruct (mentions a v); reflexivity. Qed.
Lemma last_cons : forall v a r, last_mention (a :: r) v = if ments v r then last_mention r v else if mentions a v then Some a else None.
Proof. intros. unfold last_mention at 1. cbn [fold_left]. apply last_fold. Qed.
Lemma defs_mention : forall s v, In v (st_defs s) -> mentions s v = true.
Proof. intros s v H. unfold mentions. apply orb_true_iff. left. unfold smem_. apply existsb_exists. exists v. split; [exact H|apply Nat.eqb_refl]. Qed.
Lemma smem_true : forall v l, smem_ v l = true <-> In v l.
Proof. intros. unfold smem_. rewrite existsb_exists. split.
  - intros (x & I & E). apply Nat.eqb_eq in E. subst. exact I.
  - intro I. exists v. split; [exact I|apply Nat.eqb_refl]. Qed.

(* ====================================================================================================================================
   the static form of a resolved function: every binder has a number of its own
   ==================================================================================================================================== *)
Record Stat (h:fn) : Prop := {
  st_nd : NoDup (dnl (body h));
  st_disj : forall v, In v (map fst (params h)) -> ~ In v (dnl (body h));
  st_nolet : nolet_l (body h) }.
Lemma stat_resolve : forall g, Stat (resolve_fn g).
Proof. intro g. destruct (resolve_facts g) as (out & c' & _ & E & _ & R1 & _ & _ & R2 & N2 & Nl).
  assert (M : mono [] (pcnt g)).
  { unfold pcnt. destruct (b_params (bstride g) (params g) [] []) as [[rps vis] c0] eqn:Eq. cbn [snd].
    exact (proj1 (params_good _ _ _ _ _ _ _ (bstride_div g) (params_low g) cpos_nil Eq)). }
  constructor; cbn [resolve_fn body params]; rewrite E.
  - exact N2.
  - intros v Hv. exact (rng_disj (bstride g) [] (pcnt g) c' _ _ M R1 R2 v Hv).
  - exact Nl. Qed.
Lemma find_resolved : forall P n h, find_fn (res_prog P) n = Some h -> Stat h.
Proof. intros P n h H. unfold res_prog, find_fn in H. apply find_some in H as [I _]. apply in_map_iff in I as (g & <- & _). apply stat_resolve. Qed.

(* ====================================================================================================================================
   the walk
   ==================================================================================================================================== *)
Section W.
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.
  Variable ws : facts.          (* the final facts *)

  Definition WL (d:nat) := walk_list Q no_dtor (call_u Q no_dtor d) (walk_s Q no_dtor (call_u Q no_dtor d)).
  Definition WS (d:nat) := walk_s Q no_dtor (call_u Q no_dtor d).
  Definition WF (d:nat) (s:stmt) (rest:list stmt) (b:nat) (F:Rule.frame) (w:facts) : Rule.frame * facts :=
    if compound s then WS d s b F w else s_leaf no_dtor (call_u Q no_dtor d) s rest b F w.

  Lemma WL_decl : forall d v t r b D F w, WL d (SDecl v t :: r) b D F w =
    let '(F1,w1) := s5_declare F w b (decl_seq w b r v) v (s5_early Q F r v) in WL d r b (v :: D) F1 w1.
  Proof. reflexivity. Qed.
  Lemma WL_comp : forall d s r b D F w, compound s = true -> WL d (s :: r) b D F w =
    let '(F1,w1) := WS d s b F w in WL d r b D F1 (s5_ended Q F1 w1 b s r D).
  Proof. intros d s r b D F w C. destruct s; try discriminate C; reflexivity. Qed.
  Lemma WL_leaf : forall d s r b D F w, compound s = false -> (forall v t, s <> SDecl v t) -> WL d (s :: r) b D F w =
    let '(F1,w1) := s_leaf no_dtor (call_u Q no_dtor d) s r b F (s5_ended Q F (tickw w) b s r D) in WL d r b D F1 w1.
  Proof. intros d s r b D F w C N. destruct s; try discriminate C; try reflexivity. exfalso. eapply N. reflexivity. Qed.

  Lemma wl_ext : forall d l b D F w, ext2 (nposl Q d l) (nframesl Q d l) (ncallsl Q l) F w (WL d l b D F w).
  Proof. intros. apply (walk_body_ok no_dtor (call_u_ok Q no_dtor d)). Qed.
  Lemma ws_ext : forall d s b F w, compound s = true -> ext2 (npos Q d s) (nframes Q d s) (ncalls Q s) F w (WS d s b F w).
  Proof. intros d s b F w C. pose proof (proj2 (walk_all no_dtor (call_u_ok Q no_dtor d) s)) as H. unfold walk_ext in H. rewrite C in H. apply H. Qed.
  Lemma lf_ext : forall d s rest b F w, compound s = false -> (forall v t, s <> SDecl v t) ->
    ext2 (npos Q d s - 1) (nframes Q d s) (ncalls Q s) F w (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w).
  Proof. intros d s rest b F w C N. pose proof (proj1 (walk_all no_dtor (call_u_ok Q no_dtor d) s) C rest b F w C) as H.
    destruct s; try exact H. exfalso. eapply N. reflexivity. Qed.

  (** the typing of the frame is kept *)
  Lemma sameT_define : forall F w v, sameT F (fst (s1_define F w v)).
  Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); repeat split. Qed.
  Lemma sameT_recvs : forall R Fz l Fw, sameT Fz (fst Fw) -> sameT Fz (fst (fold_left (recv_one R) l Fw)).
  Proof. intros R Fz l Fw H. apply (recvs_inv (fun Y => sameT Fz (fst Y)) R); [|exact H]. intros [F0 u0] x K. unfold recv_one.
    pose proof (sameT_define F0 u0 x) as D. destruct (s1_define F0 u0 x) as [F1 w1]. cbn [fst] in *. exact (sameT_trans K D). Qed.
  Lemma sameT_params : forall P g b F w, sameT F (fst (declare_params P g b F w)).
  Proof. intros. unfold declare_params.
    assert (H : forall (f:Rule.frame*facts -> nat*ty -> Rule.frame*facts), (forall x p, sameT (fst x) (fst (f x p))) ->
                forall l x, sameT (fst x) (fst (fold_left f l x))).
    { intros f Hf. induction l as [|p r IH]; intro x; [apply sameT_refl|]. cbn [fold_left]. eapply sameT_trans; [apply Hf|apply IH]. }
    apply H with (x := (F,w)). intros [G u] p. unfold s5_declare. cbn. repeat split. Qed.
  Definition keepsT (s:stmt) (d:nat) : Prop :=
    (compound s = false -> forall rest b F w, sameT F (fst (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w))) /\
    (compound s = true -> forall b F w, sameT F (fst (WS d s b F w))).
  Lemma keepsT_list : forall d l, Forall (fun s => keepsT s d) l -> forall b D F w, sameT F (fst (WL d l b D F w)).
  Proof. intros d l H. induction H as [|s r [Hl Hc] _ IH]; intros b D F w; [apply sameT_refl|].
    destruct (compound s) eqn:C.
    - rewrite WL_comp by exact C. specialize (Hc eq_refl b F w). destruct (WS d s b F w) as [F1 w1].
      eapply sameT_trans; [exact Hc|apply IH].
    - destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
      + destruct s; try discriminate Ds. rewrite WL_decl. unfold s5_declare. eapply sameT_trans; [|apply IH]. repeat split.
      + rewrite WL_leaf by (try exact C; intros v t ->; discriminate Ds).
        specialize (Hl eq_refl r b F (s5_ended Q F (tickw w) b s r D)). destruct (s_leaf _ _ _ _ _ _ _) as [F1 w1].
        eapply sameT_trans; [exact Hl|apply IH]. Qed.
  Lemma keepsT_all : forall d s, keepsT s d.
  Proof. induction d as [d IHd] using lt_wf_ind. apply (@stmt_ind2 (fun s => keepsT s d)).
    - intros s C. split; [|congruence]. intros _ rest b F w.
      assert (D0 : forall w0 v, sameT F (fst (s1_define F w0 v))) by (intros; apply sameT_define).
      destruct s; try discriminate C; cbn [s_leaf].
      all: [> try (cbn [fst]; apply sameT_refl) .. ].
      all: [> try (repeat split; fail) .. ].
      all: [> try (apply D0) .. ].
      all: [> try (destruct k; cbv zeta; try apply D0) .. ].
      all: cbv zeta.
      all: [> try (match goal with |- context [s1_define ?Fr ?x ?vq] => generalize (D0 x vq); destruct (s1_define Fr x vq); intro Hz;
                    try (match goal with |- context [if ?c then _ else _] => destruct c end); cbn [fst] in Hz |- *; exact Hz end) .. ].
      all: [> try (destruct (fR F); apply sameT_refl) .. ].
      all: [> try apply sameT_refl .. ].
      (* SCall *)
      all: assert (Cl : forall Fz wz vz gz asz, sameT Fz (fst (call_u Q no_dtor d Fz wz vz gz asz b)))
        by (intros Fz wz vz gz asz;
            assert (Dn : sameT Fz (fr_call Fz)) by (repeat split);
            destruct d as [|d']; cbn [call_s]; destruct (find_fn Q gz) as [h|]; try apply sameT_refl; cbv zeta;
            apply sameT_recvs; exact Dn).
      all: apply Cl.
    - intros a b Ha Hb. split; [discriminate|]. intros _ bb F w. unfold WS. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf a ?i [] F ?x] => pose proof (@keepsT_list d a Ha i [] F x) as H1; unfold WL in H1; destruct (walk_list P0 dt c wsf a i [] F x) as [F1 w1] end.
      cbn [fst] in H1.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf b ?i [] ?G ?x] => pose proof (@keepsT_list d b Hb i [] G x) as H2; unfold WL in H2; destruct (walk_list P0 dt c wsf b i [] G x) as [F2 w2] end.
      cbn [fst] in *. exact (sameT_trans H1 H2).
    - intros b Hb. split; [discriminate|]. intros _ bb F w. unfold WS. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf b ?i [] F ?x] => pose proof (@keepsT_list d b Hb i [] F x) as H1; unfold WL in H1; destruct (walk_list P0 dt c wsf b i [] F x) as [F1 w1] end.
      exact H1.
    - intros b Hb. split; [discriminate|]. intros _ bb F w. unfold WS. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf b ?i [] F ?x] => pose proof (@keepsT_list d b Hb i [] F x) as H1; unfold WL in H1; destruct (walk_list P0 dt c wsf b i [] F x) as [F1 w1] end.
      exact H1.
    - intros l b [_ Hb]. split; [discriminate|]. intros _ bb F w. unfold WS.
      change (walk_s Q no_dtor (call_u Q no_dtor d) (SLab l b) bb F w) with
        (let '(F1,w1) := walk_s Q no_dtor (call_u Q no_dtor d) (SBlk b) bb F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some l) (fpos w1)) w1)).
      pose proof (Hb eq_refl bb F w) as H1. unfold WS in H1. destruct (walk_s Q no_dtor (call_u Q no_dtor d) (SBlk b) bb F w) as [F1 w1].
      exact H1.
  Qed.
  Lemma wl_sameT : forall d l b D F w, sameT F (fst (WL d l b D F w)).
  Proof. intros. apply keepsT_list, Forall_forall. intros. apply keepsT_all. Qed.

  Lemma ended_in : forall F w b st rest D v, In v D -> ends_here Q F st rest v = true ->
    In (mkC (vhid F v) (bs (blook w b)) (inr (Some (fpos w))) (Some (snd (born_var F w v)))) (fC (s5_ended Q F w b st rest D)).
  Proof. intros F w b st rest D v I E. unfold s5_ended.
    set (f := fun (u:facts) (v:nat) => if ends_here Q F st rest v then with_C (mkC (vhid F v) (bs (blook u b)) (inr (Some (fpos u))) (Some (snd (born_var F u v)))) u else u).
    change (In (mkC (vhid F v) (bs (blook w b)) (inr (Some (fpos w))) (Some (snd (born_var F w v)))) (fC (fold_left f D w))).
    assert (K : forall u x, app_of (fC u) (fC (f u x)) /\ fblk (f u x) = fblk u /\ fpos (f u x) = fpos u).
    { intros u x. unfold f. destruct (ends_here Q F st rest x); (split; [|split; reflexivity]); [apply app_one|apply app_refl]. }
    assert (M : forall l u c, In c (fC u) -> In c (fC (fold_left f l u))).
    { induction l as [|x r IH]; intros u c Hc; [exact Hc|]. cbn [fold_left]. apply IH. exact (app_In c (proj1 (K u x)) Hc). }
    assert (G : forall l u, In v l -> fblk u = fblk w -> fpos u = fpos w ->
      In (mkC (vhid F v) (bs (blook w b)) (inr (Some (fpos w))) (Some (snd (born_var F w v)))) (fC (fold_left f l u))).
    { induction l as [|x r IH]; intros u Hv B P0; [destruct Hv|]. cbn [fold_left]. destruct Hv as [->|Hv].
      - apply M. unfold f. rewrite E. cbn [with_C fC]. apply in_or_app. right. left. unfold blook, born_var. rewrite B, P0. reflexivity.
      - destruct (K u x) as (_ & B1 & P1). apply IH; [exact Hv|congruence|congruence]. }
    apply G; auto. Qed.

  Lemma early_cover : forall d v b l st D F w, l <> [] -> hd (SKill 0) l = st -> In v D -> b < fnblk w ->
    ments v l = true -> (forall s, last_mention l v = Some s -> ~ In v (st_defs s) /\ s5_empties Q F s v = true) ->
    exists c x, In c (fC (snd (WL d l b D F w))) /\ chid c = vhid F v /\ clo c = bs (blook w b) /\ chi_blk c = inr (Some x)
      /\ S (fpos w) <= x /\ (ments v (tl l) = true \/ compound st = true -> fpos (snd (WF d st (tl l) b F (if compound st then w else s5_ended Q F (tickw w) b st (tl l) D))) <= x).
  Proof.
    intros d v b l. induction l as [|a r IH]; intros st D F w Ne Hd Iv Hb M LM; [congruence|]. cbn [hd] in Hd. subst st. cbn [tl].
    assert (LMr : ments v r = true -> forall s, last_mention r v = Some s -> ~ In v (st_defs s) /\ s5_empties Q F s v = true).
    { intros Mr s Hs. apply LM. rewrite last_cons, Mr. exact Hs. }
    assert (Ra : ments v r = false -> mentions a v = true /\ ~ In v (st_defs a) /\ s5_empties Q F a v = true).
    { intro Mr. unfold ments in M. cbn [existsb] in M. unfold ments in Mr. rewrite Mr, orb_false_r in M. split; [exact M|].
      apply LM. rewrite last_cons. unfold ments. rewrite Mr, M. reflexivity. }
    assert (End : forall G, sameT F G -> ments v r = false -> ends_here Q G a r v = true).
    { intros G T Mr. destruct (Ra Mr) as (Ma & Nd & Em). unfold ends_here. rewrite Ma, (empties_same Q v T), Em.
      unfold ments in Mr. rewrite Mr. destruct (smem_ v (st_defs a)) eqn:S0; [apply smem_true in S0; contradiction|reflexivity]. }
    assert (IHr : forall D1 F1 w1, In v D1 -> sameT F F1 -> b < fnblk w1 -> ments v r = true ->
      exists c x, In c (fC (snd (WL d r b D1 F1 w1))) /\ chid c = vhid F v /\ clo c = bs (blook w1 b) /\ chi_blk c = inr (Some x) /\ S (fpos w1) <= x).
    { intros D1 F1 w1 Iv1 T Hb1 Mr. destruct r as [|a2 r2]; [discriminate Mr|].
      destruct (IH a2 D1 F1 w1) as (c & x & A & B & C & E & G & _).
      - discriminate.
      - reflexivity.
      - exact Iv1.
      - exact Hb1.
      - exact Mr.
      - intros s Hs. destruct (LMr Mr s Hs) as [N Em]. split; [exact N|]. rewrite (empties_same Q v T). exact Em.
      - exists c, x. split; [exact A|]. split; [|auto]. rewrite B. unfold vhid. rewrite (proj1 T). reflexivity. }
    destruct (compound a) eqn:Ca.
    - rewrite WL_comp by exact Ca. unfold WF. rewrite Ca.
      pose proof (@ws_ext d a b F w Ca) as E1. pose proof (proj2 (keepsT_all d a) Ca b F w) as T1.
      destruct (WS d a b F w) as [F1 w1]. cbn [snd fst] in *. destruct E1 as [_ E1]. cbn [snd] in E1.
      assert (Hb1 : b < fnblk w1) by (pose proof (ext_nb E1); lia).
      assert (Bs : bs (blook w1 b) = bs (blook w b)) by (rewrite (ext_B E1 Hb); reflexivity).
      assert (P1 : S (fpos w) <= fpos w1).
      { rewrite (ext_pos E1). destruct a; try discriminate Ca; rewrite ?npos_sif, ?npos_sloop, ?npos_slab, ?npos_sblk; lia. }
      destruct (ments v r) eqn:Mr.
      + pose proof (e_ended Q F1 w1 b a r D) as E2.
        destruct (IHr D F1 (s5_ended Q F1 w1 b a r D)) as (c & x & A & B & C & Ec & G).
        * exact Iv.
        * exact T1.
        * pose proof (ext_nb E2). lia.
        * reflexivity.
        * exists c, x. split; [exact A|]. split; [exact B|]. split; [rewrite C, (ext_B E2 Hb1); exact Bs|]. split; [exact Ec|].
          rewrite (ext_pos E2) in G. split; [lia|intros _; lia].
      + pose proof (@ended_in F1 w1 b a r D v Iv (End F1 T1 eq_refl)) as I.
        pose proof (wl_ext d r b D F1 (s5_ended Q F1 w1 b a r D)) as [_ E3].
        exists (mkC (vhid F1 v) (bs (blook w1 b)) (inr (Some (fpos w1))) (Some (snd (born_var F1 w1 v)))), (fpos w1).
        split; [exact (app_In _ (ext_C E3) I)|]. split; [cbn [chid]; unfold vhid; rewrite (proj1 T1); reflexivity|].
        split; [exact Bs|]. split; [reflexivity|]. split; [exact P1|intros _; lia].
    - destruct (match a with SDecl _ _ => true | _ => false end) eqn:Ds.
      + assert (Ex : exists u t, a = SDecl u t) by (destruct a; try discriminate Ds; eauto). destruct Ex as (u & t & ->).
        assert (Mr : ments v r = true) by (unfold ments in M; cbn [existsb] in M; exact M).
        rewrite WL_decl. unfold s5_declare.
        match goal with |- context [WL d r b (u :: D) ?F1 ?w1] =>
          assert (E1 : WalkCounters.ext 0 0 w w1) by (destruct (s5_early Q F r u); [apply WalkCounters.ext_refl|apply e_C]);
          destruct (IHr (u :: D) F1 w1) as (c & x & A & B & C & Ec & G) end.
        * right. exact Iv.
        * repeat split.
        * pose proof (ext_nb E1). lia.
        * exact Mr.
        * exists c, x. split; [exact A|]. split; [exact B|]. split; [rewrite C, (ext_B E1 Hb); reflexivity|]. split; [exact Ec|].
          rewrite (ext_pos E1) in G. split; [lia|]. intros _. unfold WF. cbn [compound s_leaf snd with_bad s5_ended].
          pose proof (e_ended Q F (tickw w) b (SDecl u t) r D) as E2.
          cbn [with_bad fpos]. rewrite (ext_pos E2). cbn [tickw fpos]. lia.
      + assert (Nd : forall u t, a <> SDecl u t) by (intros u t ->; discriminate Ds).
        rewrite WL_leaf by assumption. unfold WF. rewrite Ca.
        set (w0 := s5_ended Q F (tickw w) b a r D).
        pose proof (e_ended Q F (tickw w) b a r D) as E0. fold w0 in E0.
        pose proof (@lf_ext d a r b F w0 Ca Nd) as E1. pose proof (proj1 (keepsT_all d a) Ca r b F w0) as T1.
        destruct (s_leaf _ _ _ _ _ _ _) as [F1 w1]. cbn [snd fst] in *. destruct E1 as [_ E1]. cbn [snd] in E1.
        assert (H0 : b < fnblk w0) by (pose proof (ext_nb E0); cbn in *; lia).
        assert (Hb1 : b < fnblk w1) by (pose proof (ext_nb E1); lia).
        assert (B0 : blook w0 b = blook w b) by (rewrite (ext_B E0); [reflexivity|exact Hb]).
        assert (P0 : fpos w0 = S (fpos w)) by (rewrite (ext_pos E0); cbn [tickw fpos]; lia).
        assert (P1 : fpos w0 <= fpos w1) by (rewrite (ext_pos E1); lia).
        destruct (ments v r) eqn:Mr.
        * destruct (IHr D F1 w1) as (c & x & A & B & C & Ec & G); [exact Iv|exact T1|exact Hb1|reflexivity|].
          exists c, x. split; [exact A|]. split; [exact B|]. split; [rewrite C, (ext_B E1 H0), B0; reflexivity|]. split; [exact Ec|].
          split; [lia|intros _; lia].
        * pose proof (@ended_in F (tickw w) b a r D v Iv (End F (sameT_refl F) eq_refl)) as I. fold w0 in I.
          pose proof (wl_ext d r b D F1 w1) as [_ E3].
          exists (mkC (vhid F v) (bs (blook (tickw w) b)) (inr (Some (fpos (tickw w)))) (Some (snd (born_var F (tickw w) v)))), (S (fpos w)).
          split; [exact (app_In _ (app_trans (ext_C E1) (ext_C E3)) I)|]. split; [reflexivity|].
          split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. intros [H|H]; discriminate H.
  Qed.

  (* ====================================================================================================================================
     the statements of the induction
     ==================================================================================================================================== *)
  (** what a statement or a list leaves in the environment; [X]: what it may define, [N]: what it may declare *)
  Definition Post (sc X N:list nat) (e e1:env) : Prop :=
    nd e1 /\
    (exists ds, decl e1 = decl e ++ ds /\ Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds
                /\ forall v, in_force e1 v = true -> In v sc \/ In v (names_ ds)) /\
    (forall v, In v sc -> holds e1 v -> holds e v \/ In v X) /\
    (forall v, In v sc -> alk (eo e1) v = alk (eo e) v).
  Definition empties_post (F:Rule.frame) (sc:list nat) (s:stmt) (e1:env) : Prop :=
    forall v, In v sc -> ~ In v (st_defs s) -> holds e1 v -> forall k, way_of e1 = Some k -> lv Q F v s k = true.

  (** a statement that is no declaration of a variable brings only the object it declares into force, holding nothing *)
  Definition objn (s:stmt) : list nat := match s with SObj v _ => [v] | _ => [] end.
  Definition new_post (sc:list nat) (s:stmt) (e1:env) : Prop :=
    (forall v, in_force e1 v = true -> In v sc \/ In v (objn s)) /\ (forall v, holds e1 v -> In v sc) /\
    (forall v, In v (objn s) -> In v (names_ (decl e1))).

  Definition obj_ok (L:ulog) (fr:nat) (e:env) (lo hi:nat) : Prop := forall v o, alk (eo e) v = Some o -> cov ws (HObj fr v) lo hi \/ gone ws L fr v o lo.
  Lemma obj_sub : forall L L' fr e lo hi lo' hi', obj_ok L fr e lo hi -> incl L L' -> lo <= lo' -> hi' <= hi -> obj_ok L' fr e lo' hi'.
  Proof. intros L L' fr e lo hi lo' hi' H I A B v o Hv. destruct (H v o Hv) as [C|C]; [left; eapply cov_sub; eassumption|right; exact (gone_le C I A)]. Qed.
  Lemma obj_here : forall L L' fr e lo hi q v o, obj_ok L fr e lo hi -> incl L L' -> lo <= q <= hi -> alk (eo e) v = Some o -> covered ws (HObj fr v) q = true \/ gone ws L' fr v o q.
  Proof. intros L L' fr e lo hi q v o H I Lq Hv. destruct (H v o Hv) as [C|C]; [left; exact (C q Lq)|right; exact (gone_le C I (proj1 Lq))]. Qed.
  (** the log only grows *)
  Definition grw (f:nat) : Prop := forall p fr base d K s e g sg L, incl L (snd (uexec Q f p fr base d K s e g sg L)).
  Lemma incl_note : forall g q lap fs L, incl L (note g q lap fs L). Proof. intros g q lap fs L x I. right. exact I. Qed.
  Lemma incl_go : forall f, grw f -> forall fr d K l p base e g sg L, incl L (snd ((fix go (l:list stmt) (p base:nat) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) {struct l} : res_ :=
        match l with
        | [] => ((Some e, sg), g, L)
        | s :: r => match uexec Q f p fr base d K s e g sg L with
                    | ((Some e1, sg1), g1, L1) => if retstop s e1 then ((Some e1, sg1), g1, L1)
                                                  else go r (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) e1 g1 sg1 L1
                    | bad => bad end
        end) l p base e g sg L)).
  Proof. intros f G fr d K. induction l as [|a r IHr]; intros p base e g sg L; [apply incl_refl|]. pose proof (G p fr base d K a e g sg L) as H.
    destruct (uexec Q f p fr base d K a e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [snd] in *; [|exact H].
    destruct (retstop a e1); [exact H|exact (incl_tran H (IHr _ _ _ _ _ _))]. Qed.
  Lemma uexec_grows : forall f, grw f.
  Proof. induction f as [|f IH]; intros p fr base d K s e g sg L; [apply incl_refl|].
    destruct s; try (cbn [uexec]; match goal with |- context [exec_s ?P0 (S f) ?s0 ?e0 ?sg0] => destruct (exec_s P0 (S f) s0 e0 sg0) as [[?|] ?] end;
      cbn [snd]; intros x I; first [exact I|right; exact I|right; right; exact I]).
    - cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0]; [|apply incl_refl]. destruct (Nat.eqb c 0).
      + pose proof (incl_go IH fr d K a p base e g sg0 L) as H. match goal with |- context [match ?x with _ => _ end] => destruct x as [[[[e1|] sg1] g1] L1] end; [|exact H].
        cbn [snd] in *. destruct (kill_decl _ _ _) as [[?|] ?]; [exact (incl_tran H (incl_note _ _ _ _ _))|exact H].
      + pose proof (incl_go IH fr d K b (p + pl_ Q d a + 1) (base + fl_ Q d a) e g sg0 L) as H. match goal with |- context [match ?x with _ => _ end] => destruct x as [[[[e1|] sg1] g1] L1] end; [|exact H].
        cbn [snd] in *. destruct (kill_decl _ _ _) as [[?|] ?]; [exact (incl_tran H (incl_note _ _ _ _ _))|exact H].
    - cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0]; [|apply incl_refl]. destruct (Nat.eqb c 1); [|apply incl_refl].
      pose proof (IH p fr base d K (SBlk b) e g sg0 L) as H. destruct (uexec Q f p fr base d K (SBlk b) e g sg0 L) as [[[[e1|] sg1] g1] L1]; [|exact H]. cbn [snd] in H.
      destruct (retstop (SBlk b) e1); [exact H|]. exact (incl_tran (incl_tran H (incl_note _ _ _ _ _)) (IH _ _ _ _ _ _ _ _ _ _)).
    - cbn [uexec]. pose proof (incl_go IH fr d K b p base e g sg L) as H. match goal with |- context [match ?x with _ => _ end] => destruct x as [[[[e1|] sg1] g1] L1] end; [|exact H].
      cbn [snd] in *. destruct (kill_decl _ _ _) as [[?|] ?]; [exact (incl_tran H (incl_note _ _ _ _ _))|exact H].
    - cbn [uexec]. destruct (find_fn Q f0) as [callee|]; [|apply incl_refl]. cbv zeta.
      destruct (targs args (params callee) e g sg []) as [g1 pm].
      match goal with |- context [match ?m sg with _ => _ end] => destruct (m sg) as [[ae|] sg1] end; [|apply incl_note].
      destruct (gfreshn (length (ret_tys (ret callee))) g1) as [rs g2].
      match goal with |- context [note ?gg (S p) None ((S base,?ne)::?K1) ?LL] => set (gin := gg); set (L2 := note gin (S p) None ((S base,ne)::K1) LL);
         pose proof (incl_go IH (S base) (pred d) K1 (body callee) (S p) (S base) ne gin sg1 L2) as H end.
      assert (H2 : incl L L2) by (exact (incl_tran (incl_note _ _ _ _ _) (incl_note _ _ _ _ _))).
      match goal with |- context [match ?x with _ => _ end] => destruct x as [[[[ne|] sg2] g3] L3] end; cbn [snd] in *; [|exact (incl_tran H2 H)].
      match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e4|] sg3] end; cbn [snd];
        [exact (incl_tran (incl_tran H2 H) (incl_note _ _ _ _ _))|exact (incl_tran H2 H)].
    - cbn [uexec]. pose proof (IH p fr base d K (SBlk b) e g sg L) as H. destruct (uexec Q f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; exact H. Qed.
  (** the end of an object makes an entry *)
  Lemma kill_entry : forall f p fr base d K v e g sg L e1 sg1 g1 L1, uexec Q f p fr base d K (SKill v) e g sg L = ((Some e1,sg1),g1,L1) ->
    exists z, In z L1 /\ epos z = S p /\ elap z = None /\ efr z = (fr,e) :: K.
  Proof. intros f p fr base d K v e g sg L e1 sg1 g1 L1 H. destruct f as [|f]; [discriminate H|]. cbn [uexec] in H. destruct (exec_s Q (S f) (SKill v) e sg) as [[e2|] sg2]; [|discriminate H].
    injection H as <- _ _ <-. eexists. split; [right; left; reflexivity|]. split; [reflexivity|]. split; reflexivity. Qed.
  (** in a list there may also be objects of this block whose end is among the items to come *)
  Definition pend (F:Rule.frame) (b:nat) (l:list stmt) (v:nat) : Prop := existsb (kills_o v) l = true /\ exists so, alook_ (fobj F) v = Some (b,so).
  Definition obj_okl (L:ulog) (F:Rule.frame) (b:nat) (l:list stmt) (fr:nat) (e:env) (lo hi:nat) : Prop :=
    forall v o, alk (eo e) v = Some o -> cov ws (HObj fr v) lo hi \/ gone ws L fr v o lo \/ pend F b l v.

  (** the precondition of one statement: [p] the position before it, [H] the position after it *)
  Record SPre (F:Rule.frame) (fr:nat) (sc:list nat) (s:stmt) (e:env) (L:ulog) (p H:nat) : Prop := {
    s_now : forall v, In v sc -> holds e v -> cov ws (HVar fr v) (S p) (S p);
    s_keep : forall v, In v sc -> holds e v -> transfers Q F s v = false -> cov ws (HVar fr v) (S p) H;
    s_defs : forall v, In v sc -> In v (st_defs s) -> cov ws (HVar fr v) (S p) H;
    s_obj : obj_ok L fr e (S p) H }.

  Record Ctx (F:Rule.frame) (O:oty) (e:env) (sg:Sem.st) (sc N:list nat) : Prop := {
    c_ty : TyE O (fty F) (fret F) e; c_heap : TyH O sg; c_nd : nd e;
    c_sc : forall v, in_force e v = true -> In v sc;
    c_fresh : forall v, In v sc -> ~ In v N;
    c_uniq : NoDup N;
    c_go : ewhy e = None }.

  Definition StmtOk (fu:nat) : Prop :=
    forall s rest fr base d K e g sg L F w b Os O sc,
      fu <= d -> (forall v t, s <> SDecl v t) -> ffid F = fr -> fnf w = (if compound s then base else base) ->
      Ctx F O e sg sc (dnums s) -> body_ok Q (fty F) (fret F) s -> nolet s ->
      Forall (fun i => i < fnblk w) (b :: Os) -> NoDup (b :: Os) ->
      let p := if compound s then fpos w else pred (fpos w) in
      let w' := snd (WF d s rest b F w) in
      1 <= fpos w -> Fut (b :: Os) w' ws -> bs (blook ws b) <= S p -> fpos w' <= be (blook ws b) ->
      SPre F fr sc s e L p (fpos w') -> kframes ws L (S p) (fpos w') K -> goodL ws L ->
      (forall v t, s = SObj v t -> existsb (kills_o v) rest = true -> cov ws (HObj fr v) (S p) (S p)) ->
      let x := uexec Q fu p fr base d K s e g sg L in
      goodL ws (snd x) /\
      forall e1, fst (fst (fst x)) = Some e1 -> Post sc (st_defs s) (dnums s) e e1 /\ new_post sc s e1 /\ empties_post F sc s e1 /\
        (forall v o, alk (eo e1) v = Some o -> (In v sc /\ alk (eo e) v = Some o) \/
                                        (exists t, s = SObj v t /\ (cov ws (HObj fr v) (S p) (be (blook ws b)) \/ existsb (kills_o v) rest = true))).

  (** a binding in a list: it holds something only while its lifetime covers; or it is emptied early: then it is mentioned as long as it holds *)
  Definition VOk (F:Rule.frame) (fr:nat) (D:list nat) (l:list stmt) (e:env) (p H v:nat) : Prop :=
    ((holds e v -> cov ws (HVar fr v) (S p) H) /\ (In v (defsl l) -> cov ws (HVar fr v) (S p) H)) \/
    (In v D /\ (holds e v -> ments v l = true) /\
     (ments v l = true -> forall s, last_mention l v = Some s -> ~ In v (st_defs s) /\ s5_empties Q F s v = true)).

  Definition ugo (f fr d:nat) (K:list (nat*env)) :=
    fix go (l:list stmt) (p base:nat) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) {struct l} : res_ :=
      match l with
      | [] => ((Some e, sg), g, L)
      | s :: r => match uexec Q f p fr base d K s e g sg L with
                  | ((Some e1, sg1), g1, L1) => if retstop s e1 then ((Some e1, sg1), g1, L1)
                                                else go r (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) e1 g1 sg1 L1
                  | bad => bad end
      end.

  Definition ListOk (f:nat) : Prop :=
    forall l fr base d K e g sg L F w b Os O D So,
      f <= d -> ffid F = fr -> fnf w = base ->
      let sc := D ++ So in
      Ctx F O e sg sc (dnl l) -> Forall (body_ok Q (fty F) (fret F)) l -> nolet_l l ->
      Forall (fun i => i < fnblk w) (b :: Os) -> NoDup (b :: Os) ->
      let p := fpos w in
      let w2 := snd (WL d l b D F w) in
      1 <= p -> Fut (b :: Os) w2 ws -> bs (blook ws b) <= S p -> fpos w2 <= be (blook ws b) ->
      (forall v, In v sc -> VOk F fr D l e p (fpos w2) v) -> obj_okl L F b l fr e (S p) (fpos w2) -> kframes ws L (S p) (fpos w2) K -> goodL ws L ->
      let x := ugo f fr d K l p base e g sg L in
      goodL ws (snd x) /\
      forall e1, fst (fst (fst x)) = Some e1 -> Post sc (defsl l) (dnl l) e e1 /\
        (forall v, In v sc -> ~ In v (defsl l) -> holds e1 v -> forall k, way_of e1 = Some k -> lvl Q F v l k = true).

  (* ---------- the run beside exec ---------- *)
  Lemma uexec_exec : forall fu p fr base d K s e g sg L, fst (fst (uexec Q fu p fr base d K s e g sg L)) = exec_s Q fu s e sg.
  Proof. intros. rewrite uexec_texec. apply texec_exec. Qed.
  Lemma run_typed : forall fu p fr base d K s e g sg L I rt O e1,
    body_ok Q I rt s -> TyE O I rt e -> TyH O sg -> fst (fst (fst (uexec Q fu p fr base d K s e g sg L))) = Some e1 ->
    exists O', TyE O' I rt e1 /\ TyH O' (snd (fst (fst (uexec Q fu p fr base d K s e g sg L)))).
  Proof. intros fu p fr base d K s e g sg L I rt O e1 B E H R. pose proof (uexec_exec fu p fr base d K s e g sg L) as X.
    destruct (uexec Q fu p fr base d K s e g sg L) as [[[r sg1] g1] L1]. cbn [fst snd] in *. subst r. symmetry in X.
    destruct (@kinds_exec _ Q Po fu s _ _ _ _ _ _ _ B E H X) as (O' & _ & E1 & H1). eauto. Qed.

  (* ---------- the lists ---------- *)
  Lemma def_typed : forall I rt s v, body_ok Q I rt s -> In v (st_defs s) -> tlookup (vars I) v <> None.
  Proof. intros I rt s v B H. revert H B. revert s.
    apply (@stmt_ind2 (fun s => In v (st_defs s) -> body_ok Q I rt s -> tlookup (vars I) v <> None)).
    - intros s C H B. destruct (B s (st_self s)) as [Wf0 _]. intro N.
      assert (A : forall a, asg a None = false) by (intros [a|]; reflexivity).
      destruct s; try discriminate C; cbn [st_defs] in H; try (destruct H; fail).
      all: [> try (match type of H with context [match ?o with Some _ => _ | None => _ end] => destruct o; [|destruct H] end) .. ].
      all: try (match type of H with In _ ?l => is_var l; apply In_nth_error in H as [j Hj]; cbn [wf_stmt] in Wf0;
             match type of Wf0 with context [find_fn Q ?g] => destruct (find_fn Q g) as [h|]; [|discriminate Wf0] end;
             apply andb_prop in Wf0 as [_ Wf0]; apply andb_prop in Wf0 as [Wf0 Wr]; apply andb_prop in Wf0 as [_ Ld]; apply Nat.leb_le in Ld;
             destruct (@forallb_nth (fun p => asg (Some (snd p)) (tlookup (vars I) (fst p))) l (ret_tys (ret h)) j v Ld Wr Hj) as (t & _ & As);
             cbn [fst snd] in As; rewrite N, A in As; discriminate As end).
      all: destruct H as [->|[]]; cbn [wf_stmt] in Wf0.
      all: [> try discriminate Wf0 .. ].
      all: [> repeat (first [ rewrite N in Wf0 | rewrite A in Wf0 | rewrite !andb_false_r in Wf0 | discriminate Wf0
                            | match type of Wf0 with context [match ?m with _ => _ end] => destruct m end
                            | match type of Wf0 with _ && _ = true => apply andb_prop in Wf0 as [_ Wf0] end ]) .. ].
    - intros a b Ha Hb H B. rewrite defs_if in H. apply in_app_or in H. destruct (body_ok_if B) as [Fa Fb].
      destruct H as [H|H]; apply in_flat_map in H as (x & Ix & Dx).
      + rewrite Forall_forall in Ha, Fa. exact (Ha x Ix Dx (Fa x Ix)).
      + rewrite Forall_forall in Hb, Fb. exact (Hb x Ix Dx (Fb x Ix)).
    - intros b Hb H B. rewrite defs_loop in H. destruct (body_ok_loop B) as [Fb _].
      apply in_flat_map in H as (x & Ix & Dx). rewrite Forall_forall in Hb, Fb. exact (Hb x Ix Dx (Fb x Ix)).
    - intros b Hb H B. rewrite defs_blk in H.
      assert (B' : body_ok Q I rt (SLoop b)).
      { intros y Iy. destruct Iy as [<-|Iy]; [split; [reflexivity|exact Logic.I]|]. apply B. right. exact Iy. }
      destruct (body_ok_loop B') as [Fb _].
      apply in_flat_map in H as (x & Ix & Dx). rewrite Forall_forall in Hb, Fb. exact (Hb x Ix Dx (Fb x Ix)).
    - intros l b Hb H B. exact (Hb H (body_ok_lab B)).
  Qed.

  Lemma Post_refl : forall sc X N e, nd e -> (forall v, in_force e v = true -> In v sc) -> Post sc X N e e.
  Proof. intros sc X N e A B. split; [exact A|]. split.
    - exists []. rewrite app_nil_r. split; [reflexivity|]. split; [constructor|auto].
    - split; auto. Qed.

  Lemma Post_seq : forall sc X N e e1 e2, Post sc X N e e1 -> Post sc X N e1 e2 -> Post sc X N e e2.
  Proof. intros sc X N e e1 e2 (_ & (ds1 & E1 & F1 & _) & H1 & O1) (A2 & (ds2 & E2 & F2 & S2) & H2 & O2).
    split; [exact A2|]. split.
    - exists (ds1 ++ ds2). split; [rewrite E2, E1, app_assoc; reflexivity|]. split; [apply Forall_app; split; assumption|].
      intros v Hv. destruct (S2 v Hv) as [I|I]; [left; exact I|right]. unfold names_. rewrite map_app. apply in_or_app. right. exact I.
    - split.
      + intros v Iv Hv. destruct (H2 v Iv Hv) as [H|H]; [exact (H1 v Iv H)|right; exact H].
      + intros v Iv. rewrite (O2 v Iv). exact (O1 v Iv). Qed.

  Lemma decl_exec : forall f v t e sg e1 sg1, exec_s Q f (SDecl v t) e sg = (Some e1, sg1) -> e1 = decl_var e v t /\ sg1 = sg.
  Proof. intros [|f] v t e sg e1 sg1 H; [discriminate H|]. cbn [exec_s] in H. unfold mret in H. injection H as <- <-. split; reflexivity. Qed.

  Lemma decl_env : forall e v t sc, nd e -> (forall u, in_force e u = true -> In u sc) -> ~ In v sc ->
    let e1 := decl_var e v t in
    nd e1 /\ decl e1 = decl e ++ [hidden_of e v] /\ dsv (hidden_of e v) = None /\ dso (hidden_of e v) = None /\ dn (hidden_of e v) = v /\
    (forall u, in_force e1 u = true -> In u sc \/ u = v) /\ (forall u, holds e1 u -> u <> v /\ holds e u) /\ (forall u, u <> v -> alk (eo e1) u = alk (eo e) u)
    /\ ~ holds e1 v /\ alk (eo e1) v = None.
  Proof. intros e v t sc [Na Nb] S0 Nv e1.
    assert (Ev : alk (ev e) v = None).
    { destruct (alk (ev e) v) eqn:E; [|reflexivity]. exfalso. apply Nv, S0. unfold in_force. rewrite E, orb_true_r. reflexivity. }
    assert (Eo : alk (eo e) v = None).
    { destruct (alk (eo e) v) eqn:E; [|reflexivity]. exfalso. apply Nv, S0. unfold in_force. rewrite E, orb_true_r. reflexivity. }
    assert (A : forall u, alk (ev e1) u = if Nat.eqb v u then None else alk (ev e) u) by (intro u; apply alook_adel, Na).
    assert (B : forall u, alk (eo e1) u = if Nat.eqb v u then None else alk (eo e) u) by (intro u; apply alook_adel, Nb).
    split. { split; [apply adel_nd, Na|apply adel_nd, Nb]. }
    split; [reflexivity|]. split; [exact Ev|]. split; [exact Eo|]. split; [reflexivity|]. split.
    { intros u H. destruct (Nat.eqb_spec v u) as [->|N]; [right; reflexivity|]. left. apply S0.
      unfold in_force, in_decl in *. change (decl e1) with (decl e ++ [hidden_of e v]) in H. rewrite existsb_app in H. cbn [existsb hidden_of dn] in H.
      destruct (Nat.eqb_spec v u); [congruence|]. rewrite !orb_false_r, A, B in H. destruct (Nat.eqb_spec v u); [congruence|]. exact H. }
    split.
    { intros u (k & l & lam & f & H). rewrite A in H. destruct (Nat.eqb_spec v u); [discriminate|]. split; [congruence|exists k, l, lam, f; exact H]. }
    split.
    { intros u N. rewrite B. destruct (Nat.eqb_spec v u); [congruence|reflexivity]. }
    split.
    { intros (k & l & lam & f & H). rewrite A, Nat.eqb_refl in H. discriminate. }
    { rewrite B, Nat.eqb_refl. reflexivity. } Qed.

  (** the end that an item to come writes *)
  Lemma early_obj : forall d v b so l D F w, existsb (kills_o v) l = true -> alook_ (fobj F) v = Some (b,so) -> ~ In v (dnl l) -> b < fnblk w ->
    exists c x, In c (fC (snd (WL d l b D F w))) /\ chid c = HObj (ffid F) v /\ clo c = bs (blook w b) /\ chi_blk c = inr (Some x) /\
      In (Ends (ffid F) v x) (falt (snd (WL d l b D F w))) /\ S (fpos w) <= x /\
      (if kills_o v (hd (SKill (S v)) l) then x = S (fpos w) else forall a r, l = a :: r -> fpos w + npos Q d a < x).
  Proof.
    intros d v b so. induction l as [|a r IH]; intros D F w Ex Fo Nd Hb; [discriminate Ex|]. cbn [hd].
    change (dnl (a :: r)) with (dnums a ++ dnl r) in Nd.
    assert (Na : ~ In v (dnums a)) by (intro I; apply Nd, in_or_app; left; exact I). assert (Nr : ~ In v (dnl r)) by (intro I; apply Nd, in_or_app; right; exact I).
    assert (Go : kills_o v a = false -> forall D1 F1 w1 n, WalkCounters.ext n (fnf w1 - fnf w) w w1 -> n = npos Q d a -> alook_ (fobj F1) v = Some (b,so) -> ffid F1 = ffid F ->
      exists c x, In c (fC (snd (WL d r b D1 F1 w1))) /\ chid c = HObj (ffid F) v /\ clo c = bs (blook w b) /\ chi_blk c = inr (Some x) /\
        In (Ends (ffid F) v x) (falt (snd (WL d r b D1 F1 w1))) /\ S (fpos w) <= x /\ (forall a0 r0, a :: r = a0 :: r0 -> fpos w + npos Q d a0 < x)).
    { intros Ka D1 F1 w1 n E1 -> Fo1 Fi1. cbn [existsb] in Ex. rewrite Ka in Ex. cbn [orb] in Ex.
      destruct (IH D1 F1 w1 Ex Fo1 Nr ltac:(pose proof (ext_nb E1); lia)) as (c & x & A & B & C & G & H & I & _). exists c, x. rewrite Fi1 in B, H.
      split; [exact A|]. split; [exact B|]. split; [rewrite C, (ext_B E1 Hb); reflexivity|]. split; [exact G|]. split; [exact H|]. rewrite (ext_pos E1) in I.
      split; [lia|]. intros a0 r0 Q0. injection Q0 as <- <-. lia. }
    destruct (kills_o v a) eqn:Ka.
    - destruct a; try discriminate Ka. cbn [kills_o] in Ka. apply Nat.eqb_eq in Ka. subst v0.
      rewrite WL_leaf by (try reflexivity; intros ? ? Q0; discriminate Q0). cbn [s_leaf].
      set (w0 := s5_ended Q F (tickw w) b (SKill v) r D).
      assert (E0 : WalkCounters.ext 1 0 w w0) by (eapply WalkCounters.ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]).
      set (w1 := end_obj F w0 v b r).
      assert (I1 : In (mkC (HObj (ffid F) v) (bs (blook w0 b)) (inr (Some (fpos w0))) (Some so)) (fC w1) /\ In (Ends (ffid F) v (fpos w0)) (falt w1)).
      { unfold w1, end_obj. rewrite Fo, Nat.eqb_refl. cbv zeta. match goal with |- context [if ?c then with_bad _ else _] => destruct c end; (split; [exact (in_or_app (fC w0) [_] _ (or_intror (or_introl eq_refl)))|exact (or_introl eq_refl)]). }
      pose proof (wl_ext d r b D F w1) as [_ E2].
      exists (mkC (HObj (ffid F) v) (bs (blook w0 b)) (inr (Some (fpos w0))) (Some so)), (fpos w0).
      split; [exact (app_In _ (ext_C E2) (proj1 I1))|]. split; [reflexivity|]. split; [cbn [clo]; rewrite (ext_B E0 Hb); reflexivity|]. split; [reflexivity|].
      split; [exact (ext_F E2 _ (proj2 I1))|]. rewrite (ext_pos E0). lia.
    - specialize (Go eq_refl). destruct (compound a) eqn:Ca.
      + rewrite WL_comp by exact Ca. pose proof (@ws_ext d a b F w Ca) as [_ E1]. pose proof (proj2 (@fex_all _ Q d a) Ca b F w) as X.
        change (fWS Q d a b F w) with (WS d a b F w) in X. destruct (WS d a b F w) as [F1 w1]. cbn [fst snd] in *.
        destruct X as (X1 & _ & _ & _ & _ & X6). pose proof (e_ended Q F1 w1 b a r D) as E2.
        apply (Go D F1 _ (npos Q d a)); [|reflexivity|rewrite (proj2 (X6 v Na)); exact Fo|exact X1].
        eapply WalkCounters.ext_trans; [exact E1|exact E2|lia|]. rewrite (ext_nf E2), (ext_nf E1). lia.
      + destruct (match a with SDecl _ _ => true | _ => false end) eqn:Ds.
        * destruct a; try discriminate Ds. rewrite WL_decl. unfold s5_declare. apply (Go _ _ _ 0); [|destruct d; reflexivity|exact Fo|reflexivity].
          destruct (s5_early Q F r v0); (eapply WalkCounters.ext_trans; [apply WalkCounters.ext_refl|first [apply WalkCounters.ext_refl|apply e_C]|reflexivity|cbn; lia]).
        * assert (Nc : forall u t, a <> SDecl u t) by (intros u t ->; discriminate Ds). rewrite WL_leaf by assumption.
          set (w0 := s5_ended Q F (tickw w) b a r D). assert (E0 : WalkCounters.ext 1 0 w w0) by (eapply WalkCounters.ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]).
          pose proof (@lf_ext d a r b F w0 Ca Nc) as [_ E1]. pose proof (proj1 (@fex_all _ Q d a) Ca Nc r b F w0) as X.
          destruct (s_leaf no_dtor (call_u Q no_dtor d) a r b F w0) as [F1 w1]. cbn [fst snd] in *. destruct X as (X1 & _ & _ & _ & _ & X6).
          assert (Np : 1 <= npos Q d a) by (destruct a; try discriminate Ds; try discriminate Ca; destruct d; cbn [npos]; try lia; match goal with |- context [find_fn Q ?gg] => destruct (find_fn Q gg) end; lia).
          apply (Go D F1 w1 (npos Q d a)); [|reflexivity|rewrite (proj2 (X6 v Na)); exact Fo|exact X1].
          eapply WalkCounters.ext_trans; [exact E0|exact E1|lia|]. rewrite (ext_nf E1), (ext_nf E0). lia.
  Qed.

  Lemma list_ok : forall f, StmtOk f -> ListOk f.
  Proof.
    intros f IH l. induction l as [|s r IHr]; intros fr base d K e g sg L F w b Os O D So Fd Fi Fn sc Cx Bo Nl Ob Nb p w2 Hp Fu Bs Be Vk Ok Kf Gl x.
    - subst x. cbn [ugo fst snd]. split; [exact Gl|]. intros e1 E. injection E as <-. split.
      + apply Post_refl; [exact (c_nd Cx)|exact (c_sc Cx)].
      + intros v _ _ _ k Wy. unfold way_of in Wy. rewrite (c_go Cx) in Wy. injection Wy as <-. reflexivity.
    - destruct Cx as [Ct Ch Cnd Csc Cfr Cu Cgo].
      inversion Bo as [|? ? Bs0 Br]; subst. inversion Nl as [|? ? Ns Nr]; subst.
      change (dnl (s :: r)) with (dnums s ++ dnl r) in Cfr, Cu.
      destruct (nodup_split _ _ _ Cu) as (Us & Ur & Dj).
      assert (Hb : b < fnblk w) by (inversion Ob; assumption).
      assert (ObL : forall i, In i (b :: Os) -> i < fnblk w) by (apply Forall_forall; exact Ob).
      destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
      + (* a declaration *)
        assert (Ex : exists v t, s = SDecl v t) by (destruct s; try discriminate Ds; eauto). destruct Ex as (v & t & ->).
        subst w2 p. rewrite WL_decl in *. unfold s5_declare in *. cbv zeta in *.
        set (early := s5_early Q F r v) in *. set (F1 := fr_var F v (b, decl_seq w b r v)) in *.
        set (w1 := if early then w else with_C (mkC (vhid F v) (bs (blook w b)) (inl b) (Some (decl_seq w b r v))) w) in *.
        assert (E1 : WalkCounters.ext 0 0 w w1) by (unfold w1; destruct early; [apply WalkCounters.ext_refl|apply e_C]).
        assert (P1 : fpos w1 = fpos w) by (rewrite (ext_pos E1); lia).
        assert (Fn1 : fnf w1 = fnf w) by (rewrite (ext_nf E1); lia).
        pose proof (wl_ext d r b (v :: D) F1 w1) as [_ E2].
        set (H := fpos (snd (WL d r b (v :: D) F1 w1))) in *.
        assert (Fu1 : Fut (b :: Os) w1 ws) by exact (Fut_ext E2 Fu).
        assert (Nv : ~ In v sc).
        { intro I. apply (Cfr v I). left. reflexivity. }
        subst x. cbn [ugo].
        destruct (uexec Q f (fpos w) (ffid F) (fnf w) d K (SDecl v t) e g sg L) as [[[ro sg1] g1] L1] eqn:Ux.
        pose proof (uexec_exec f (fpos w) (ffid F) (fnf w) d K (SDecl v t) e g sg L) as Xe. rewrite Ux in Xe. cbn [fst] in Xe.
        assert (Ll : L1 = L).
        { destruct f as [|f']; cbn [uexec] in Ux; [injection Ux as _ _ _ <-; reflexivity|].
          destruct (exec_s Q (S f') (SDecl v t) e sg) as [[?|] ?]; injection Ux as _ _ _ <-; reflexivity. }
        subst L1.
        destruct ro as [e1|]; [|split; [exact Gl|intros e1 E; discriminate E]].
        destruct (decl_exec f v t e sg (eq_sym Xe)) as [-> ->].
        destruct (retstop (SDecl v t) (decl_var e v t)) eqn:Rsd.
        { exfalso. unfold retstop in Rsd. cbn [decl_var ewhy] in Rsd. rewrite Cgo in Rsd. discriminate Rsd. }
        assert (Np : npos Q d (SDecl v t) = 0) by (destruct d; reflexivity). rewrite Np.
        assert (Nf : nframes Q d (SDecl v t) = 0) by (destruct d; reflexivity). rewrite Nf, !Nat.add_0_r. rewrite <- P1.
        destruct (@decl_env e v t sc Cnd Csc Nv) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
        set (e1 := decl_var e v t) in *.
        destruct (@run_typed f (fpos w) (ffid F) (fnf w) d K (SDecl v t) e g sg L _ _ O e1 Bs0 Ct Ch) as (O1 & Ty1 & Th1).
        { rewrite Ux. reflexivity. }
        rewrite Ux in Th1. cbn [fst snd] in Th1.
        assert (Ty1' : TyE O1 (fty F1) (fret F1) e1) by exact Ty1.
        assert (Br' : Forall (body_ok Q (fty F1) (fret F1)) r) by exact Br.
        assert (sc' : (v :: D) ++ So = v :: sc) by reflexivity.
        specialize (IHr (ffid F) (fnf w) d K e1 g1 sg L F1 w1 b Os O1 (v :: D) So Fd eq_refl Fn1).
        cbv zeta in IHr. rewrite sc' in IHr.
        assert (Cx1 : Ctx F1 O1 e1 sg (v :: sc) (dnl r)).
        { constructor; [exact Ty1'|exact Th1|exact A1| | |exact Ur|exact Cgo].
          - intros u Hu. destruct (A6 u Hu) as [I| ->]; [right; exact I|left; reflexivity].
          - intros u [<-|I] J; [exact (Dj v (or_introl eq_refl) J)|]. apply (Cfr u I). apply in_or_app. right. exact J. }
        assert (Bsw : bs (blook ws b) <= S (fpos w1)) by lia.
        assert (Ob1 : Forall (fun i => i < fnblk w1) (b :: Os)).
        { eapply Forall_impl; [|exact Ob]. intros i Hi. cbn in Hi. pose proof (ext_nb E1). lia. }
        assert (Cb : early = false -> cov ws (HVar (ffid F) v) (S (fpos w)) H).
        { intro Ee. eapply cov_by with (c := mkC (vhid F v) (bs (blook w b)) (inl b) (Some (decl_seq w b r v))).
          - apply (app_In _ (proj1 Fu1)). unfold w1. rewrite Ee. cbn [with_C fC]. apply in_or_app. right. left. reflexivity.
          - reflexivity.
          - cbn [clo]. assert (Bb : bs (blook ws b) = bs (blook w1 b)).
            { apply (proj2 (proj2 Fu1) b); [pose proof (ext_nb E1); lia|left; reflexivity]. }
            rewrite (ext_B E1 Hb) in Bb. lia.
          - cbn [cov_end chi_blk fst]. reflexivity.
          - exact Be. }
        assert (Vk1 : forall u, In u (v :: sc) -> VOk F1 (ffid F) (v :: D) r e1 (fpos w1) H u).
        { intros u [<-|Iu].
          - destruct early eqn:Ee.
            + right. split; [left; reflexivity|]. unfold early, s5_early in Ee. rename Ee into Lm.
              split; [intro Hh; contradiction|].
              intros _ s0 Hs. rewrite Hs in Lm. apply andb_prop in Lm as [Nd Em]. apply negb_true_iff in Nd.
              split; [intro I; apply smem_true in I; congruence|rewrite (@empties_same Q F F1 v); [exact Em|repeat split]].
            + left. split; [intro Hh; contradiction|]. intros _. rewrite P1. apply Cb. reflexivity.
          - assert (Nu : u <> v) by (intro; subst; contradiction).
            destruct (Vk u Iu) as [[Va Vb]|(ID & Vh & Vl)].
            + left. split.
              * intro Hh. rewrite P1. apply Va. exact (proj2 (A7 u Hh)).
              * intro I. rewrite P1. apply Vb. exact I.
            + right. split; [right; exact ID|]. split.
              * intro Hh. exact (Vh (proj2 (A7 u Hh))).
              * intros Mu s0 Hs. change (ments u r = true) in Mu.
                destruct (Vl Mu s0) as [Na Ea]; [rewrite last_cons, Mu; exact Hs|].
                split; [exact Na|]. rewrite (@empties_same Q F F1 u); [exact Ea|repeat split]. }
        assert (Ok1 : obj_okl L F1 b r (ffid F) e1 (S (fpos w1)) H).
        { intros u o Hu. destruct (Nat.eq_dec u v) as [->|N]; [rewrite A10 in Hu; discriminate|]. rewrite A8 in Hu by exact N. rewrite P1. exact (Ok u o Hu). }
        assert (Kf1 : kframes ws L (S (fpos w1)) H K) by (rewrite P1; exact Kf).
        specialize (IHr Cx1 Br' Nr Ob1 Nb ltac:(lia) Fu Bsw Be Vk1 Ok1 Kf1 Gl).
        destruct IHr as [G2 R2]. split; [exact G2|]. intros e2 E.
        destruct (R2 e2 E) as [(B1 & (ds & B2 & B3 & B4) & B5 & B6) B7].
        split.
        * split; [exact B1|]. split.
          { exists (hidden_of e v :: ds). split; [rewrite B2, A2, <- app_assoc; reflexivity|]. split.
            - constructor; [rewrite A3, A4, A5; split; [left; reflexivity|split; reflexivity]|].
              eapply Forall_impl; [|exact B3]. intros dd (I & J). split; [right; exact I|exact J].
            - intros u Hu. destruct (B4 u Hu) as [[<-|I]|I].
              + right. left. exact A5.
              + left. exact I.
              + right. right. exact I. }
          split.
          { intros u Iu Hu. destruct (B5 u (or_intror Iu) Hu) as [I|I]; [left; exact (proj2 (A7 u I))|right; exact I]. }
          { intros u Iu. rewrite B6 by (right; exact Iu). apply A8. intro; subst; contradiction. }
        * intros u Iu Nd Hu k Wy. pose proof (B7 u (or_intror Iu) Nd Hu k Wy) as Ex.
          assert (T : sameT F F1) by (repeat split). rewrite (lvl_same Q u r k T) in Ex.
          rewrite lvl_cons, Ex. unfold lv. cbn [leaves_by transfers]. rewrite andb_false_r. destruct k; reflexivity.
      + (* another statement *)
        assert (Nd : forall v t, s <> SDecl v t) by (intros v t ->; discriminate Ds).
        (* the walk of the statement: [wa] the state given to it, [wb] the state after it, [wc] the state given to the rest *)
        set (wa := if compound s then w else s5_ended Q F (tickw w) b s r D).
        assert (Ea : WalkCounters.ext (if compound s then 0 else 1) 0 w wa).
        { unfold wa. destruct (compound s); [apply WalkCounters.ext_refl|]. eapply WalkCounters.ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]. }
        assert (Pa : (if compound s then fpos wa else pred (fpos wa)) = fpos w).
        { rewrite (ext_pos Ea). destruct (compound s); [lia|]. lia. }
        assert (Eb : WalkCounters.ext (if compound s then npos Q d s else npos Q d s - 1) (nframes Q d s) wa (snd (WF d s r b F wa)) /\ sameT F (fst (WF d s r b F wa))).
        { unfold WF. destruct (compound s) eqn:C.
          - split; [apply (proj2 (@ws_ext d s b F wa C))|apply (proj2 (keepsT_all d s) C)].
          - split; [apply (proj2 (@lf_ext d s r b F wa C Nd))|apply (proj1 (keepsT_all d s) C)]. }
        set (F1 := fst (WF d s r b F wa)) in *. set (wb := snd (WF d s r b F wa)) in *.
        destruct Eb as [Eb T1].
        set (wc := if compound s then s5_ended Q F1 wb b s r D else wb).
        assert (Ec : WalkCounters.ext 0 0 wb wc) by (unfold wc; destruct (compound s); [apply e_ended|apply WalkCounters.ext_refl]).
        assert (Wq : WL d (s :: r) b D F w = WL d r b D F1 wc).
        { unfold wc, F1, wb, wa, WF. destruct (compound s) eqn:C.
          - rewrite WL_comp by exact C. destruct (WS d s b F w); reflexivity.
          - rewrite WL_leaf by assumption. destruct (s_leaf _ _ _ _ _ _ _); reflexivity. }
        assert (Np : 1 <= npos Q d s).
        { destruct s; try (discriminate Ds); destruct d; cbn [npos]; try lia; match goal with |- context [find_fn Q ?gg] => destruct (find_fn Q gg) end; lia. }
        assert (Pc : fpos wc = fpos w + npos Q d s).
        { rewrite (ext_pos Ec), (ext_pos Eb), (ext_pos Ea). destruct (compound s); lia. }
        assert (Pb : fpos wb = fpos wc) by (rewrite (ext_pos Ec); lia).
        pose proof (wl_ext d r b D F1 wc) as [_ Er].
        subst w2 p. rewrite Wq in Fu, Be, Vk, Ok, Kf. set (H := fpos (snd (WL d r b D F1 wc))) in *.
        assert (HH : fpos wc <= H) by (unfold H; rewrite (ext_pos Er); lia).
        assert (Fc : Fut (b :: Os) wc ws) by exact (Fut_ext Er Fu).
        assert (Fb : Fut (b :: Os) wb ws) by exact (Fut_ext Ec Fc).
        assert (Fna : fnf wa = fnf w) by (rewrite (ext_nf Ea); lia).
        assert (Cxs : Ctx F O e sg sc (dnums s)).
        { constructor; auto. intros v I J. apply (Cfr v I). apply in_or_app. left. exact J. }
        assert (Oba : Forall (fun i => i < fnblk wa) (b :: Os)).
        { eapply Forall_impl; [|exact Ob]. intros i Hi. cbn in Hi. pose proof (ext_nb Ea). lia. }
        (* an object whose end is among the items *)
        assert (Bw : bs (blook wc b) <= S (fpos w)).
        { assert (Bb : bs (blook ws b) = bs (blook wc b)).
          { apply (proj2 (proj2 Fc) b); [pose proof (ext_nb Ea); pose proof (ext_nb Eb); pose proof (ext_nb Ec); lia|left; reflexivity]. }
          lia. }
        assert (Bw0 : bs (blook w b) <= S (fpos w)).
        { rewrite (ext_B Ec), (ext_B Eb), (ext_B Ea) in Bw by (pose proof (ext_nb Ea); pose proof (ext_nb Eb); lia). exact Bw. }
        assert (Pend : forall v, In v sc -> pend F b (s :: r) v ->
                  cov ws (HObj (ffid F) v) (S (fpos w)) (fpos wb) /\ (kills_o v s = true -> In (Ends (ffid F) v (S (fpos w))) (falt ws))).
        { intros v Iv (Ex & so & Fo). destruct (@early_obj d v b so (s :: r) D F w Ex Fo (Cfr v Iv) Hb) as (c & x9 & I & Ci & Cl & Cc & Ie & Xl & Xk).
          rewrite Wq in I, Ie. cbn [hd] in Xk.
          assert (Ub : fpos wb <= x9).
          { destruct (kills_o v s) eqn:Ks; [|specialize (Xk s r eq_refl); lia]. destruct s; try discriminate Ks. rewrite Pb, Pc. destruct d; cbn [npos]; lia. }
          split.
          - eapply cov_by with (c := c) (x := x9); [exact (app_In c (proj1 Fu) I)|exact Ci|lia|unfold cov_end; rewrite Cc; reflexivity|exact Ub].
          - intro Ks. rewrite Ks in Xk. rewrite <- Xk. exact (proj2 (proj1 (proj2 Fu)) _ Ie). }
        assert (PendN : forall v so, alook_ (fobj F1) v = Some (b,so) -> ~ In v (dnl r) -> existsb (kills_o v) r = true -> ffid F1 = ffid F ->
                  cov ws (HObj (ffid F) v) (S (fpos w)) (S (fpos wc))).
        { intros v so Fo Nr0 Ex Fi1. destruct (@early_obj d v b so r D F1 wc Ex Fo Nr0) as (c & x9 & I & Ci & Cl & Cc & Ie & Xl & _).
          { pose proof (ext_nb Ea); pose proof (ext_nb Eb); pose proof (ext_nb Ec); lia. }
          rewrite Fi1 in Ci. eapply cov_by with (c := c) (x := x9); [exact (app_In c (proj1 Fu) I)|exact Ci|lia|unfold cov_end; rewrite Cc; reflexivity|exact Xl]. }
        (* what the statement is given *)
        assert (Sp : SPre F (ffid F) sc s e L (fpos w) (fpos wb)).
        { assert (Early : forall v, In v D -> ments v (s :: r) = true ->
                    (forall s0, last_mention (s :: r) v = Some s0 -> ~ In v (st_defs s0) /\ s5_empties Q F s0 v = true) ->
                    cov ws (HVar (ffid F) v) (S (fpos w)) (S (fpos w)) /\
                    (ments v r = true \/ compound s = true -> cov ws (HVar (ffid F) v) (S (fpos w)) (fpos wb))).
          { intros v ID Mv Lv.
            destruct (@early_cover d v b (s :: r) s D F w) as (c & y & I & Ci & Cl & Cc & Y1 & Y2); try assumption; try discriminate; try reflexivity.
            rewrite Wq in I. cbn [tl] in Y2. fold wa in Y2. fold wb in Y2.
            assert (I' : In c (fC ws)) by exact (app_In c (proj1 Fu) I).
            assert (Cl' : clo c <= S (fpos w)).
            { rewrite Cl. assert (Bb : bs (blook ws b) = bs (blook wc b)).
              { apply (proj2 (proj2 Fc) b); [pose proof (ext_nb Ea); pose proof (ext_nb Eb); pose proof (ext_nb Ec); lia|left; reflexivity]. }
              rewrite (ext_B Ec), (ext_B Eb), (ext_B Ea) in Bb by (pose proof (ext_nb Ea); pose proof (ext_nb Eb); lia). lia. }
            assert (Ce : fst (cov_end ws c) = Some y) by (unfold cov_end; rewrite Cc; reflexivity).
            split.
            - eapply cov_by; eauto.
            - intro G. eapply cov_by; eauto. }
          constructor.
          - intros v Iv Hv. destruct (Vk v Iv) as [[Va _]|(ID & Vh & Vl)].
            + eapply cov_sub; [exact (Va Hv)|lia|lia].
            + exact (proj1 (Early v ID (Vh Hv) (Vl (Vh Hv)))).
          - intros v Iv Hv Tr. destruct (Vk v Iv) as [[Va _]|(ID & Vh & Vl)].
            + eapply cov_sub; [exact (Va Hv)|lia|lia].
            + destruct (covd_dec ws (HVar (ffid F) v) (S (fpos w)) (fpos wb)) as [Yh|Nh]; [exact Yh|].
              apply (proj2 (Early v ID (Vh Hv) (Vl (Vh Hv)))).
              destruct (ments v r) eqn:Mr; [left; reflexivity|]. destruct (compound s) eqn:C; [right; reflexivity|]. exfalso.
              assert (Ms : mentions s v = true).
              { pose proof (Vh Hv) as M. unfold ments in M. cbn [existsb] in M. unfold ments in Mr. rewrite Mr, orb_false_r in M. exact M. }
              destruct (Vl (Vh Hv) s) as [_ Em]; [rewrite last_cons, Mr, Ms; reflexivity|].
              destruct (stops s) eqn:St.
              * exfalso. destruct s; try discriminate St; [|discriminate Ms].
                apply Nh. eapply cov_sub; [exact (proj1 (Early v ID (Vh Hv) (Vl (Vh Hv))))|lia|].
                rewrite Pb, Pc. destruct d; cbn [npos]; lia.
              * assert (Tq : s5_empties Q F s v = transfers Q F s v) by (unfold s5_empties; destruct s; try discriminate C; try discriminate St; apply negb_involutive).
                congruence.
          - intros v Iv Dv. destruct (Vk v Iv) as [[_ Vb]|(ID & Vh & Vl)].
            + eapply cov_sub; [apply Vb; unfold defsl; cbn [flat_map]; apply in_or_app; left; exact Dv|lia|lia].
            + assert (M : ments v (s :: r) = true).
              { unfold ments. cbn [existsb]. rewrite (defs_mention _ _ Dv). reflexivity. }
              apply (proj2 (Early v ID M (Vl M))). left. destruct (ments v r) eqn:Mr; [reflexivity|]. exfalso.
              destruct (Vl M s) as [N _]; [rewrite last_cons, Mr, (defs_mention _ _ Dv); reflexivity|]. exact (N Dv).
          - intros v o Hv. assert (Iv : In v sc) by (apply Csc; unfold in_force; rewrite Hv; apply orb_true_r).
            destruct (Ok v o Hv) as [C|[C|C]]; [left; eapply cov_sub; [exact C|lia|lia]|right; exact C|left; exact (proj1 (Pend v Iv C))]. }
        assert (Kfs : kframes ws L (S (fpos w)) (fpos wb) K) by (eapply kframes_sub; [exact Kf|apply incl_refl|lia|lia]).
        pose proof (IH s r (ffid F) (fnf w) d K e g sg L F wa b Os O sc Fd Nd eq_refl) as St.
        assert (Fna' : fnf wa = (if compound s then fnf w else fnf w)) by (destruct (compound s); exact Fna).
        specialize (St Fna' Cxs Bs0 Ns Oba Nb). cbv zeta in St. rewrite Pa in St. fold wb in St.
        assert (Hwa : 1 <= fpos wa) by (rewrite (ext_pos Ea); lia).
        assert (Beb : fpos wb <= be (blook ws b)) by lia.
        assert (New : forall v t, s = SObj v t -> alook_ (fobj F1) v = Some (b, fpos wa) /\ ffid F1 = ffid F /\ ~ In v (dnl r)).
        { intros v t ->. unfold F1, WF. cbn [compound s_leaf fst fr_obj fobj]. unfold alook_. cbn [find fst]. rewrite Nat.eqb_refl.
          split; [reflexivity|]. split; [reflexivity|]. apply (Dj v). left. reflexivity. }
        specialize (St Hwa Fb Bs Beb Sp Kfs Gl). destruct St as [G1 R1].
        { intros v t Es Ex. destruct (New v t Es) as (N1 & N2 & N3). eapply cov_sub; [exact (PendN v _ N1 N3 Ex N2)|lia|lia]. }
        subst x. cbn [ugo].
        destruct (uexec Q f (fpos w) (ffid F) (fnf w) d K s e g sg L) as [[[ro sg1] g1] L1] eqn:Ux. cbn [fst snd] in G1, R1.
        destruct ro as [e1|]; [|split; [exact G1|intros e1 E; discriminate E]].
        destruct (R1 e1 eq_refl) as (P1 & (Nw1 & Nw2 & Nw3) & Em1 & Ob1). clear R1.
        destruct (@run_typed f (fpos w) (ffid F) (fnf w) d K s e g sg L _ _ O e1 Bs0 Ct Ch) as (O1 & Ty1 & Th1).
        { rewrite Ux. reflexivity. }
        rewrite Ux in Th1. cbn [fst snd] in Th1.
        destruct P1 as (Q1 & (ds & Q2 & Q3 & Q4) & Q5 & Q6).
        destruct (retstop s e1) eqn:Rs.
        { cbn [fst snd]. split; [exact G1|]. intros e2 E. injection E as <-. split.
          - split; [exact Q1|]. split.
            + exists ds. split; [exact Q2|]. split; [|exact Q4].
              eapply Forall_impl; [|exact Q3]. intros dd (I & J). split; [apply in_or_app; left; exact I|exact J].
            + split; [|exact Q6]. intros v Iv Hv. destruct (Q5 v Iv Hv) as [A|A]; [left; exact A|right; apply in_or_app; left; exact A].
          - intros v Iv Ndf Hv k Wy. rewrite lvl_cons.
            assert (N1 : ~ In v (st_defs s)) by (intro I; apply Ndf; unfold defsl; cbn [flat_map]; apply in_or_app; left; exact I).
            pose proof (Em1 v Iv N1 Hv k Wy) as Lk. unfold retstop in Rs. unfold way_of in Wy.
            destruct k as [m|]; [rewrite Lk; reflexivity|]. destruct (ewhy e1) as [[|]|]; [discriminate Wy|discriminate Wy|discriminate Rs]. }
        assert (Go1 : ewhy e1 = None) by exact (going _ _ Rs).
        assert (Wy1 : way_of e1 = Some None) by (unfold way_of; rewrite Go1; reflexivity).
        assert (Pn : fpos w + npos Q d s = fpos wc) by lia.
        assert (Fnc : fnf w + nframes Q d s = fnf wc).
        { rewrite (ext_nf Ec), (ext_nf Eb). lia. }
        rewrite Pn, Fnc.
        set (So1 := So ++ objn s).
        assert (Sq : D ++ So1 = sc ++ objn s) by (unfold So1, sc; rewrite app_assoc; reflexivity).
        assert (T2 : sameT F F1) by exact T1.
        assert (Ng : forall v, In v (objn s) -> In v (dnums s)).
        { intros v I. destruct s; try (destruct I; fail). destruct I as [<-|[]]. left. reflexivity. }
        specialize (IHr (ffid F) (fnf wc) d K e1 g1 sg1 L1 F1 wc b Os O1 D So1 Fd (proj1 T2) eq_refl).
        cbv zeta in IHr. rewrite Sq in IHr.
        assert (Cx1 : Ctx F1 O1 e1 sg1 (sc ++ objn s) (dnl r)).
        { constructor; [|exact Th1|exact Q1| | |exact Ur|exact Go1].
          - rewrite (proj1 (proj2 T2)), (proj2 (proj2 T2)). exact Ty1.
          - intros v Hv. apply in_or_app. exact (Nw1 v Hv).
          - intros v I J. apply in_app_or in I as [I|I].
            + apply (Cfr v I). apply in_or_app. right. exact J.
              + exact (Dj v (Ng v I) J). }
        assert (Br' : Forall (body_ok Q (fty F1) (fret F1)) r) by (rewrite (proj1 (proj2 T2)), (proj2 (proj2 T2)); exact Br).
        assert (Obc : Forall (fun i => i < fnblk wc) (b :: Os)).
        { eapply Forall_impl; [|exact Oba]. intros i Hi. cbn in Hi. pose proof (ext_nb Eb). pose proof (ext_nb Ec). lia. }
        assert (Bsc : bs (blook ws b) <= S (fpos wc)) by lia.
        assert (Vk1 : forall v, In v (sc ++ objn s) -> VOk F1 (ffid F) D r e1 (fpos wc) H v).
        { intros v Iv. apply in_app_or in Iv as [Iv|Iv].
          2:{ assert (N : ~ In v sc). { intro I. apply (Cfr v I). apply in_or_app. left. apply Ng, Iv. }
              left. split.
              - intro Hv. exfalso. exact (N (Nw2 v Hv)).
              - intro I. exfalso. destruct s; try (destruct Iv; fail). destruct Iv as [<-|[]].
                destruct (Bs0 _ (st_self _)) as [_ (_ & _ & Vn)].
                apply in_flat_map in I as (y & Iy & Dy). rewrite Forall_forall in Br. exact (@def_typed (fty F) (fret F) y v0 (Br y Iy) Dy Vn). }
          assert (Hb1 : forall u, holds e1 u -> In u sc -> holds e u \/ In u (st_defs s)) by (intros u Hu Iu; exact (Q5 u Iu Hu)).
          destruct (Vk v Iv) as [[Va Vb]|(ID & Vh & Vl)].
          - left. split.
            + intro Hv. destruct (Hb1 v Hv Iv) as [A|A]; (eapply cov_sub; [|instantiate (1 := S (fpos w)); lia|instantiate (1 := H); lia]).
              * exact (Va A).
              * apply Vb. unfold defsl. cbn [flat_map]. apply in_or_app. left. exact A.
            + intro I. eapply cov_sub; [apply Vb; unfold defsl; cbn [flat_map]; apply in_or_app; right; exact I|lia|lia].
          - right. split; [exact ID|]. split.
            + intro Hv. destruct (ments v r) eqn:Mr; [reflexivity|]. exfalso.
              assert (Ms : mentions s v = true).
              { destruct (Hb1 v Hv Iv) as [A|A]; [|apply defs_mention, A].
                pose proof (Vh A) as M. unfold ments in M. cbn [existsb] in M. unfold ments in Mr. rewrite Mr, orb_false_r in M. exact M. }
              assert (M : ments v (s :: r) = true) by (unfold ments; cbn [existsb]; rewrite Ms; reflexivity).
              destruct (Vl M s) as [N Em]; [rewrite last_cons, Mr, Ms; reflexivity|].
              pose proof (lv_empties _ _ _ _ (Em1 v Iv N Hv None Wy1)). congruence.
            + intros Mv s0 Hs. assert (M : ments v (s :: r) = true).
              { unfold ments in *. cbn [existsb]. rewrite Mv, orb_true_r. reflexivity. }
              destruct (Vl M s0) as [N Em]; [rewrite last_cons, Mv; exact Hs|]. split; [exact N|]. rewrite (empties_same Q v T2). exact Em. }
        assert (Gr : incl L L1) by (pose proof (@uexec_grows f (fpos w) (ffid F) (fnf w) d K s e g sg L) as X; rewrite Ux in X; exact X).
        assert (Ok1 : obj_okl L1 F1 b r (ffid F) e1 (S (fpos wc)) H).
        { intros v o Hv. destruct (Ob1 v o Hv) as [[Iv A]|(t & Es & [C|Ex])].
          - destruct (Ok v o A) as [C|[C|C]]; [left; eapply cov_sub; [exact C|lia|lia]|right; left; apply (gone_le C Gr); lia|].
            destruct (kills_o v s) eqn:Ks; [right; left|right; right].
            { pose proof (proj2 (Pend v Iv C) Ks) as Ie. destruct s; try discriminate Ks. cbn [kills_o] in Ks. apply Nat.eqb_eq in Ks. subst v0.
              destruct (@kill_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ux) as (z & Iz & Pz & Lz & Ez). exists (S (fpos w)), z, e.
              split; [exact Ie|]. split; [lia|]. split; [exact Iz|]. split; [exact Pz|]. split; [exact Lz|]. split; [exists K; exact Ez|]. split; [exact Cgo|exact A]. }
            destruct C as (Ex & so & Fo). cbn [existsb] in Ex. rewrite Ks in Ex. split; [exact Ex|]. exists so.
            assert (Nv : ~ In v (dnums s)) by (intro J; apply (Cfr v Iv); apply in_or_app; left; exact J).
            assert (X : Fex (dnums s) F F1).
            { unfold F1, WF. destruct (compound s) eqn:C; [exact (proj2 (@fex_all _ Q d s) C b F wa)|exact (proj1 (@fex_all _ Q d s) C Nd r b F wa)]. }
            destruct X as (_ & _ & _ & _ & _ & X6). rewrite (proj2 (X6 v Nv)). exact Fo.
          - left. eapply cov_sub; [exact C|lia|lia].
          - right. right. destruct (New v t Es) as (N1 & _). split; [exact Ex|eauto]. }
        assert (Kf1 : kframes ws L1 (S (fpos wc)) H K) by (eapply kframes_sub; [exact Kf|exact Gr|lia|lia]).
        specialize (IHr Cx1 Br' Nr Obc Nb ltac:(lia) Fu Bsc Be Vk1 Ok1 Kf1 G1).
        destruct IHr as [G2 R2]. split; [exact G2|]. intros e2 E. destruct (R2 e2 E) as [P2 B7]. split.
        * split; [exact (proj1 P2)|]. destruct P2 as (_ & (ds2 & R2a & R2b & R2c) & R2d & R2e). split.
          { exists (ds ++ ds2). split; [rewrite R2a, Q2, app_assoc; reflexivity|]. split.
            - apply Forall_app. split; [eapply Forall_impl; [|exact Q3]|eapply Forall_impl; [|exact R2b]];
                intros dd (I & J); (split; [apply in_or_app; auto|exact J]).
            - intros v Hv. unfold names_. rewrite map_app. destruct (R2c v Hv) as [I|I].
              + apply in_app_or in I as [I|I]; [left; exact I|].
                pose proof (Nw3 v I) as J. rewrite Q2 in J. unfold names_ in J. rewrite map_app in J. apply in_app_or in J as [J|J].
                * left. apply Csc. unfold in_force, in_decl. apply orb_true_iff. left. apply orb_true_iff. left.
                  apply existsb_exists. apply in_map_iff in J as (dd & <- & J). exists dd. split; [exact J|apply Nat.eqb_refl].
                * right. apply in_or_app. left. exact J.
              + right. apply in_or_app. right. exact I. }
          split.
          { intros v Iv Hv. assert (Iv' : In v (sc ++ objn s)) by (apply in_or_app; left; exact Iv).
            unfold defsl. cbn [flat_map]. destruct (R2d v Iv' Hv) as [A|A]; [|right; apply in_or_app; right; exact A].
            destruct (Q5 v Iv A) as [A'|A']; [left; exact A'|right; apply in_or_app; left; exact A']. }
          { intros v Iv. rewrite R2e by (apply in_or_app; left; exact Iv). apply Q6, Iv. }
        * intros v Iv Ndf Hv k Wy.
          assert (Iv' : In v (sc ++ objn s)) by (apply in_or_app; left; exact Iv).
          assert (N1 : ~ In v (st_defs s)) by (intro I; apply Ndf; unfold defsl; cbn [flat_map]; apply in_or_app; left; exact I).
          assert (N2 : ~ In v (defsl r)) by (intro I; apply Ndf; unfold defsl; cbn [flat_map]; apply in_or_app; right; exact I).
          pose proof (B7 v Iv' N2 Hv k Wy) as Lr. rewrite (lvl_same Q v r k T2) in Lr.
          destruct P2 as (_ & _ & H2 & _). destruct (H2 v Iv' Hv) as [A|A]; [|contradiction].
          rewrite lvl_cons, Lr, (Em1 v Iv N1 A None Wy1). apply orb_true_r.
  Qed.
  (* ---------- leaving a block ---------- *)
  Definition ub (e:env) (ds:list dent) : env := fold_left (fun e d => unbind e d) ds e.
  Lemma kill_decl_env : forall e1 n sg e2 sg', kill_decl e1 n sg = (Some e2, sg') ->
    ev e2 = ev (ub e1 (rev (skipn n (decl e1)))) /\ eo e2 = eo (ub e1 (rev (skipn n (decl e1)))) /\
    ewhy e2 = ewhy e1 /\ decl e2 = firstn n (decl e1).
  Proof. intros e1 n sg e2 sg' H. unfold kill_decl, mbind in H.
    set (f := fun (d:dent) (e:env) => match alk (eo e1) (dn d) with _ => e end).
    match type of H with context [mfold ?g ?l e1 sg] =>
      assert (M : forall l0 a s0 b s1, mfold g l0 a s0 = (Some b, s1) -> b = ub a l0) end.
    { induction l0 as [|d r IH]; intros a s0 b s1 X; cbn [mfold] in X.
      - unfold mret in X. injection X as <- _. reflexivity.
      - unfold mbind in X. match type of X with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[a1|] s2] eqn:Y; [|discriminate] end.
        assert (a1 = unbind a d).
        { destruct (alk (eo a) (dn d)); [unfold mbind in Y; destruct (kill n0 s0) as [[?|] ?]; [|discriminate]|]; unfold mret in Y; injection Y as <- _; reflexivity. }
        subst a1. exact (IH _ _ _ _ X). }
    match type of H with context [mfold ?g ?l e1 sg] => destruct (mfold g l e1 sg) as [[a|] s2] eqn:F; [|discriminate] end.
    apply M in F. subst a. unfold mret in H. injection H as <- _. cbn [ev eo eret ewhy decl].
    assert (K : forall l a, ewhy (ub a l) = ewhy a /\ decl (ub a l) = decl a).
    { unfold ub. induction l as [|d r IH]; intro a; [split; reflexivity|]. cbn [fold_left]. destruct (IH (unbind a d)) as [A B]. split; [rewrite A|rewrite B]; reflexivity. }
    destruct (K (rev (skipn n (decl e1))) e1) as [A B]. rewrite A, B. auto. Qed.
  Lemma ub_spec : forall ds a, nd a -> Forall (fun d => dsv d = None /\ dso d = None) ds ->
    nd (ub a ds) /\ (forall v, alk (ev (ub a ds)) v = if smem_ v (names_ ds) then None else alk (ev a) v)
    /\ (forall v, alk (eo (ub a ds)) v = if smem_ v (names_ ds) then None else alk (eo a) v).
  Proof. unfold ub. induction ds as [|d r IH]; intros a N H; [split; [exact N|split; reflexivity]|].
    inversion H as [|? ? [Hv Ho] Hr]; subst. cbn [fold_left]. destruct N as [Na Nb].
    assert (N1 : nd (unbind a d)). { split; cbn [unbind ev eo]; apply restore_nd; assumption. }
    destruct (IH (unbind a d) N1 Hr) as (A & B & C). split; [exact A|].
    split; intro v; [rewrite B|rewrite C]; cbn [unbind ev eo]; rewrite alook_restore by assumption;
      change (smem_ v (names_ (d :: r))) with (Nat.eqb v (dn d) || smem_ v (names_ r)); rewrite (Nat.eqb_sym v (dn d));
      destruct (Nat.eqb (dn d) v); cbn [orb]; destruct (smem_ v (names_ r)); rewrite ?Hv, ?Ho; reflexivity. Qed.

  (** [q]: the position after the block; the exit is an entry of the log *)
  Definition blockend (q fr:nat) (K:list (nat*env)) (e:env) (n0:nat) (x:res_) : res_ :=
    match x with
    | ((Some e1, sg1), g1, L1) => let r := kill_decl e1 n0 sg1 in
        let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
        (r, g2, match r with (Some e2, _) => note g2 q None ((fr,e2)::K) L1 | _ => L1 end)
    | bad => bad end.
  Definition SUB (d:nat) (lp:bool) (l:list stmt) (b:nat) (F:Rule.frame) (w:facts) : Rule.frame * facts :=
    let i := fnblk w in
    let '(F2,w2) := WL d l i [] F (open_blk (Some b) lp (S (fpos w)) w) in (F2, close_blk i w2).
  Lemma sub_ext : forall d lp l b F w, WalkCounters.ext (nposl Q d l + 1) (nframesl Q d l) w (snd (SUB d lp l b F w)) /\ sameT F (fst (SUB d lp l b F w)).
  Proof. intros. unfold SUB. cbv zeta.
    pose proof (wl_ext d l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as [_ E].
    pose proof (wl_sameT d l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as T.
    destruct (WL d l (fnblk w) [] F _) as [F2 w2]. cbn [fst snd] in *. split; [|exact T].
    eapply e_block. exact E. Qed.

  Lemma kill_post : forall e e1 sg e2 sg' ds sc N,
    nd e1 -> decl e1 = decl e ++ ds -> Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds ->
    (forall v, in_force e1 v = true -> In v sc \/ In v (names_ ds)) -> (forall v, In v sc -> ~ In v N) ->
    (forall v, in_decl e v = true -> In v sc) -> kill_decl e1 (length (decl e)) sg = (Some e2, sg') ->
    (forall v, in_force e2 v = true -> In v sc) /\ decl e2 = decl e /\ nd e2 /\ ewhy e2 = ewhy e1 /\
    (forall v, In v sc -> alk (eo e2) v = alk (eo e1) v) /\ (forall v, holds e2 v -> holds e1 v /\ In v sc).
  Proof.
    intros e e1 sg e2 sg' ds sc N N1 D1 D2 D3 Fr Dc Kd.
    destruct (@kill_decl_env _ _ _ _ _ Kd) as (Ke1 & Ke2 & Ke3 & Ke4).
    assert (Sk : skipn (length (decl e)) (decl e1) = ds).
    { rewrite D1, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    assert (Fs : firstn (length (decl e)) (decl e1) = decl e).
    { rewrite D1, firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. }
    rewrite Sk in Ke1, Ke2. rewrite Fs in Ke4.
    assert (Hr : Forall (fun d => dsv d = None /\ dso d = None) (rev ds)).
    { apply Forall_rev. eapply Forall_impl; [|exact D2]. intros dd (_ & A). exact A. }
    destruct (@ub_spec (rev ds) e1 N1 Hr) as (Un & Uv & Uo).
    assert (Sm : forall v, smem_ v (names_ (rev ds)) = true <-> In v (names_ ds)).
    { intro v. rewrite smem_true. unfold names_. rewrite map_rev. symmetry. apply in_rev. }
    assert (Fr' : forall v, In v sc -> smem_ v (names_ (rev ds)) = false).
    { intros v Iv. destruct (smem_ v (names_ (rev ds))) eqn:S0; [|reflexivity]. exfalso. apply Sm in S0.
      apply in_map_iff in S0 as (dd & <- & I). rewrite Forall_forall in D2. destruct (D2 dd I) as (J & _). exact (Fr (dn dd) Iv J). }
    assert (Ev : forall v, alk (ev e2) v = if smem_ v (names_ (rev ds)) then None else alk (ev e1) v) by (intro v; rewrite Ke1; apply Uv).
    assert (Eo : forall v, alk (eo e2) v = if smem_ v (names_ (rev ds)) then None else alk (eo e1) v) by (intro v; rewrite Ke2; apply Uo).
    assert (Force : forall v, in_force e2 v = true -> In v sc).
    { intros v Hv. unfold in_force in Hv. unfold in_decl in Hv. rewrite Ke4 in Hv. apply orb_true_iff in Hv. destruct Hv as [Hv|Hv];
        [apply orb_true_iff in Hv; destruct Hv as [Hv|Hv]|].
      - apply Dc. unfold in_decl. exact Hv.
      - rewrite Ev in Hv. destruct (smem_ v (names_ (rev ds))) eqn:S0; [discriminate|].
        destruct (D3 v) as [I|I]; [|exact I|apply Sm in I; congruence].
        unfold in_force. destruct (alk (ev e1) v); [rewrite orb_true_r; reflexivity|discriminate].
      - rewrite Eo in Hv. destruct (smem_ v (names_ (rev ds))) eqn:S0; [discriminate|].
        destruct (D3 v) as [I|I]; [|exact I|apply Sm in I; congruence].
        unfold in_force. destruct (alk (eo e1) v); [apply orb_true_r|discriminate]. }
    split; [exact Force|]. split; [exact Ke4|]. split.
    { split; [rewrite Ke1; exact (proj1 Un)|rewrite Ke2; exact (proj2 Un)]. }
    split; [exact Ke3|]. split.
    - intros v Iv. rewrite Eo, (Fr' v Iv). reflexivity.
    - intros v (k & lc & lam & fm & Hv). split.
      + rewrite Ev in Hv. destruct (smem_ v _); [discriminate|]. exists k, lc, lam, fm. exact Hv.
      + apply Force. unfold in_force. rewrite Hv, orb_true_r. reflexivity. Qed.

  Lemma block_ok : forall f, ListOk f ->
    forall l fr base d K e g sg L F w b lp Os O sc,
      f <= d -> ffid F = fr -> fnf w = base ->
      Ctx F O e sg sc (dnl l) -> Forall (body_ok Q (fty F) (fret F)) l -> nolet_l l ->
      Forall (fun i => i < fnblk w) Os -> NoDup Os ->
      let p := fpos w in
      let w' := snd (SUB d lp l b F w) in
      1 <= p -> Fut Os w' ws ->
      (forall v, In v sc -> holds e v -> cov ws (HVar fr v) (S p) (fpos w')) ->
      (forall v, In v sc -> In v (defsl l) -> cov ws (HVar fr v) (S p) (fpos w')) ->
      obj_ok L fr e (S p) (fpos w') -> kframes ws L (S p) (fpos w') K -> goodL ws L ->
      let x := blockend (fpos w') fr K e (length (decl e)) (ugo f fr d K l p base e g sg L) in
      goodL ws (snd x) /\
      forall e2, fst (fst (fst x)) = Some e2 ->
        Post sc (defsl l) (dnl l) e e2 /\ decl e2 = decl e /\ (forall v, in_force e2 v = true -> In v sc) /\
        (forall v, In v sc -> ~ In v (defsl l) -> holds e2 v -> forall k, way_of e2 = Some k -> lvl Q F v l k = true).
  Proof.
    intros f LO l fr base d K e g sg L F w b lp Os O sc Fd Fi Fn Cx Bo Nl Ob Nb p w' Hp Fu Vh Vd Ok Kf Gl x.
    set (i := fnblk w) in *. set (w1 := open_blk (Some b) lp (S (fpos w)) w).
    pose proof (wl_ext d l i [] F w1) as [_ E2].
    unfold w', SUB in *. cbv zeta in *. fold i in Fu, Vh, Vd, Ok, Kf. fold w1 in Fu, Vh, Vd, Ok, Kf.
    destruct (WL d l i [] F w1) as [F2 w2] eqn:Wq. cbn [snd] in *.
    assert (W2 : snd (WL d l i [] F w1) = w2) by (rewrite Wq; reflexivity).
    pose (w3 := w2).
    assert (E3 : WalkCounters.ext 0 0 w2 w3) by apply WalkCounters.ext_refl.
    assert (H3 : fpos w3 = fpos w2) by (rewrite (ext_pos E3); lia).
    assert (Hi1 : i < fnblk w1) by (cbn; lia).
    assert (Hi3 : i < fnblk w3) by (pose proof (ext_nb E2); pose proof (ext_nb E3); lia).
    assert (Ni : ~ In i Os).
    { intro I. rewrite Forall_forall in Ob. specialize (Ob i I). unfold i in Ob. lia. }
    destruct (@Fut_close Os i w3 ws Hi3 Ni Fu) as (Fu3 & Be3 & Bs3).
    assert (Fu2 : Fut (i :: Os) w2 ws) by exact (Fut_ext E3 Fu3).
    assert (Hw : fpos (close_blk i w3) = S (fpos w2)) by (cbn; lia).
    assert (Hw2 : fpos (close_blk i w2) = S (fpos w2)) by exact Hw.
    assert (Bsi : bs (blook ws i) = S p).
    { rewrite Bs3, (ext_B E3) by (pose proof (ext_nb E2); pose proof (ext_nb E3); lia). rewrite (ext_B E2 Hi1).
      unfold w1, i, blook, alook_. cbn [open_blk fblk find fst snd]. rewrite Nat.eqb_refl. reflexivity. }
    assert (Fn1 : fnf w1 = base) by exact Fn.
    assert (Ob1 : Forall (fun j => j < fnblk w1) (i :: Os)).
    { constructor; [exact Hi1|]. eapply Forall_impl; [|exact Ob]. intros j Hj. cbn in *. lia. }
    assert (Nb1 : NoDup (i :: Os)) by (constructor; assumption).
    specialize (LO l fr base d K e g sg L F w1 i Os O [] sc Fd Fi Fn1 Cx Bo Nl Ob1 Nb1).
    cbv zeta in LO. rewrite W2 in LO.
    assert (P1 : fpos w1 = p) by reflexivity. rewrite P1 in LO.
    assert (Vk : forall v, In v sc -> VOk F fr [] l e p (fpos w2) v).
    { intros v Iv. left. split.
      - intro Hv. eapply cov_sub; [exact (Vh v Iv Hv)|lia|lia].
      - intro Dv. eapply cov_sub; [exact (Vd v Iv Dv)|lia|lia]. }
    assert (Ok1 : obj_okl L F i l fr e (S p) (fpos w2)).
    { intros v o Hv. destruct (Ok v o Hv) as [C|C]; [left; eapply cov_sub; [exact C|lia|lia]|right; left; exact C]. }
    assert (Kf1 : kframes ws L (S p) (fpos w2) K) by (eapply kframes_sub; [exact Kf|apply incl_refl|lia|lia]).
    specialize (LO Hp Fu2 ltac:(lia) ltac:(lia) Vk Ok1 Kf1 Gl). destruct LO as [G Rr].
    unfold x, blockend. destruct (ugo f fr d K l p base e g sg L) as [[[[e1|] sg1] g1] L1] eqn:U; cbn [fst snd] in *;
      [|split; [exact G|intros e2 E; discriminate E]].
    destruct (Rr e1 eq_refl) as [(N1 & (ds & D1 & D2 & D3) & H1 & O1) Em].
    destruct (kill_decl e1 (length (decl e)) sg1) as [o sg2] eqn:Kd. cbn [fst snd].
    destruct o as [e2|]; [|split; [exact G|intros e2 E; discriminate E]].
    assert (Dc : forall v, in_decl e v = true -> In v sc).
    { intros v Hv. apply (c_sc Cx). unfold in_force. rewrite Hv. reflexivity. }
    destruct (@kill_post e e1 sg1 e2 sg2 ds sc (dnl l) N1 D1 D2 D3 (c_fresh Cx) Dc Kd) as (Force & Ke4 & Un & Ke3 & Eo & Hh).
    split.
    assert (Pq : S p <= fpos (close_blk i w3)). { rewrite Hw. pose proof (ext_pos E2) as X. change (fpos w1) with p in X. lia. }
    fold i. fold w1. rewrite ?Wq. cbn [snd]. fold w3.
    assert (Gr : incl L L1) by (pose proof (@incl_go f (uexec_grows f) fr d K l p base e g sg L) as X; change (incl L (snd (ugo f fr d K l p base e g sg L))) in X; rewrite U in X; exact X).
    { apply good_note; [|exact G]. constructor; [|refine (@kframes_sub _ _ _ _ _ _ _ _ Kf Gr (le_n _) (le_n _) _ (conj Pq (le_n _)))]. split; cbn [fst snd].
      - intros v o Hv. assert (Iv : In v sc). { apply Force. unfold in_force. rewrite Hv. apply orb_true_r. }
        rewrite (Eo v Iv), (O1 v Iv) in Hv. eapply obj_here; [exact Ok|exact Gr|exact (conj Pq (le_n _))|exact Hv].
      - intros v Hv. destruct (Hh v Hv) as [Hv1 Iv]. destruct (H1 v Iv Hv1) as [A|A].
        + apply (Vh v Iv A). lia.
        + apply (Vd v Iv A). lia. }
    intros e2' E. injection E as <-. split.
    { split; [exact Un|]. split.
      - exists []. rewrite app_nil_r. split; [exact Ke4|]. split; [constructor|]. intros v Hv. left. exact (Force v Hv).
      - split.
        + intros v Iv Hv. exact (H1 v Iv (proj1 (Hh v Hv))).
        + intros v Iv. rewrite (Eo v Iv). exact (O1 v Iv). }
    split; [exact Ke4|]. split; [exact Force|].
    intros v Iv Nd Hv k Wy. unfold way_of in Wy. rewrite Ke3 in Wy. exact (Em v Iv Nd (proj1 (Hh v Hv)) k Wy).
  Qed.

  (* ---------- the statements that are no calls and no declarations ---------- *)
  Lemma xfer_dead : forall O I rt e w d s xe s', TyE O I rt e -> rdt e w (tkind d) s = (Some xe, s') ->
    moves_ty (tlookup (vars I) w) d = true -> ~ holds (snd xe) w /\ Mod e (snd xe) [].
  Proof. intros O I rt e w d s xe s' E H X. destruct (@rdt_typed _ O I rt e w _ _ _ _ E H) as (x0 & Hw & Nd & K & _).
    destruct (@rdt_mod _ _ _ _ _ _ H) as (x1 & Hw1 & _ & _ & M & D). split; [|exact M]. apply D.
    rewrite Hw in Hw1. injection Hw1 as <-. destruct x0 as [|k l lam f]; [congruence|]. destruct K as (sn & T & _).
    rewrite T in X. destruct d as [[| |kd0 sd]|]; [destruct k; discriminate X..| |destruct k; discriminate X].
    destruct k; try discriminate X; destruct kd0; try discriminate X; reflexivity. Qed.
  Lemma recvs_mod : forall xs rs e s e' s', recvs e xs rs s = (Some e', s') -> Mod e e' xs.
  Proof. induction xs as [|x r IH]; intros rs e s e' s' H.
    - cbn [recvs] in H. unfold mret in H. injection H as <- _. apply mod_refl.
    - destruct rs as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as <- _; apply mod_refl|].
      unfold mbind in H. destruct (define e x y s) as [[e2|] s2] eqn:Df; [|discriminate H].
      destruct (@define_mod _ _ _ _ _ _ Df) as [M _]. exact (@mod_trans _ _ _ [x] r M (IH _ _ _ _ _ H)). Qed.
  Lemma enum_nth : forall (l:list nat) k i w, In (i,w) (combine (seq k (length l)) l) -> k <= i /\ nth_error l (i-k) = Some w.
  Proof. induction l as [|a r IH]; intros k i w H; [destruct H|]. cbn [length seq combine] in H. destruct H as [H|H].
    - injection H as <- <-. rewrite Nat.sub_diag. split; [lia|reflexivity].
    - destruct (IH (S k) i w H) as [L N]. split; [lia|]. replace (i - k) with (S (i - S k)) by lia. exact N. Qed.
  (** the leaves of a [return]: nothing is defined, and what goes into an exclusive leaf is left dead *)
  Lemma rets_dead : forall O I rt vs i e s ys s', TyE O I rt e -> rdrets e i vs s = (Some ys, s') ->
    Mod e (snd ys) [] /\ (forall j u, nth_error vs j = Some u -> moves_ty (tlookup (vars I) u) (ret_ty rt (i+j)) = true -> ~ holds (snd ys) u).
  Proof. intros O I rt. induction vs as [|w r IH]; intros i e s ys s' Ty H; cbn [rdrets] in H.
    - unfold mret in H. injection H as <- _. cbn [snd]. split; [apply mod_refl|]. intros [|j] u N; discriminate N.
    - unfold mbind at 1 in H. destruct (rdt e w (tkind (ret_ty (ert e) i)) s) as [[xe|] s1] eqn:R; [|discriminate H].
      unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
      destruct (@rdt_typed _ O I rt e w _ _ _ _ Ty R) as (x0 & _ & _ & _ & _ & E1 & _). destruct (@rdt_mod _ _ _ _ _ _ R) as (x1 & _ & _ & _ & M & _).
      destruct (IH (S i) _ _ _ _ E1 R2) as [M2 D2]. split; [exact (mod_trans M M2)|]. intros [|j] u N Xr; cbn [nth_error] in N.
      + injection N as <-. rewrite Nat.add_0_r in Xr. rewrite (te_ert Ty) in R.
        destruct (@xfer_dead O _ _ e w _ _ _ _ Ty R Xr) as [D _]. intro Hv. destruct (m_holds M2 Hv) as [K|[]]. exact (D K).
      + rewrite Nat.add_succ_r in Xr. exact (D2 j u N Xr). Qed.

  Ltac inv H :=
    repeat (match type of H with
            | mbind ?m ?k ?s = _ => unfold mbind at 1 in H; let E := fresh "Em" in destruct (m s) as [[?x|] ?s'] eqn:E; [|discriminate H]
            | (if ?c then _ else _) ?s = _ => let E := fresh "Ec" in destruct c eqn:E
            | deadderef ?s = _ => discriminate H
            | mabort ?s = _ => discriminate H
            | (match ?x with _ => _ end) ?s = _ => let E := fresh "Ex" in destruct x eqn:E
            end).

  Definition plain (s:stmt) : Prop := match s with SDecl _ _ | SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end.
  Lemma leaf_env : forall f s e sg e1 sg1 O F, plain s -> wf_stmt Q (fty F) (fret F) s = true -> TyE O (fty F) (fret F) e ->
    exec_s Q (S f) s e sg = (Some e1, sg1) ->
    (match s with SObj v t => exists i t', e1 = decl_obj e v i t' | _ => Mod e e1 (st_defs s) end) /\
    (forall v, transfers Q F s v = true -> ~ In v (st_defs s) -> ~ holds e1 v).
  Proof.
    intros f s e sg e1 sg1 O F Pl Wf0 Ty H.
    assert (Df : forall e0 v x s0 e' s', define e0 v x s0 = (Some e', s') -> Mod e e0 [] -> Mod e e' [v]).
    { intros e0 v x s0 e' s' D M. destruct (@define_mod _ _ _ _ _ _ D) as [M' _]. exact (mod_trans M M'). }
    assert (R0 : Mod e e []) by apply mod_refl.
    assert (W0 : forall X, Mod e e X) by (intro; apply mod_refl).
    destruct s; try (exfalso; exact Pl); try discriminate Wf0; cbn [exec_s] in H.
    - (* SObj *) inv H. unfold mret in H. injection H as <- <-. split; [eauto|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - (* SSetk *) inv H. unfold mret in H. injection H as <- <-. split; [apply W0|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - inv H. unfold mret in H. injection H as <- <-. split; [apply W0|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - (* SRef *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SCopy *)
      unfold mbind at 1 in H. destruct (rdt e w (vtk e v) sg) as [[xe|] s1] eqn:R; [|discriminate].
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x0 & _ & _ & _ & M & _). split; [exact (Df _ _ _ _ _ _ H M)|].
      intros u Tr Nd. cbn [transfers] in Tr. apply andb_prop in Tr as [Xu Tr]. apply andb_prop in Tr as [Tr Ex]. apply andb_prop in Tr as [Eq Ne].
      apply Nat.eqb_eq in Eq. subst u.
      assert (Tk : vtk e v = tkind (tlookup (vars (fty F)) v)) by (unfold vtk; rewrite (te_vars Ty); reflexivity).
      rewrite Tk in R. destruct (@xfer_dead O _ _ e w _ _ _ _ Ty R Ex) as [D _].
      intro Hv. apply D. destruct (@define_mod _ _ _ _ _ _ H) as [_ Same].
      destruct Hv as (k & l & lam & fm & Hv). rewrite Same in Hv; [exists k, l, lam, fm; exact Hv|].
      intro Q0. apply Nd. left. symmetry. exact Q0.
    - (* SLoad *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SStore *)
      unfold mbind at 1 in H. destruct (rdt e w (ptk e p) sg) as [[xe|] s1] eqn:R; [|discriminate].
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x0 & _ & _ & _ & M & _). inv H. unfold mret in H. injection H as <- <-.
      split; [exact (mod_weak (st_defs (SStore p w)) M (fun v (I:In v []) => match I with end))|].
      intros u Tr Nd. cbn [transfers] in Tr. apply andb_prop in Tr as [Xu Tr]. apply andb_prop in Tr as [Eq Ex]. apply Nat.eqb_eq in Eq. subst u.
      assert (Tk : ptk e p = tkind (place_ty (fty F) p)) by (unfold ptk; rewrite (ety_place Ty); reflexivity).
      rewrite Tk in R. exact (proj1 (@xfer_dead O _ _ e w _ _ _ _ Ty R Ex)).
    - (* SGst *)
      unfold mbind at 1 in H. destruct (rdt e w (tkind (Some global_ty)) sg) as [[xe|] s1] eqn:R; [|discriminate].
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x0 & _ & _ & _ & M & _). inv H. unfold mret in H. injection H as <- <-.
      split; [exact (mod_weak (st_defs (SGst w)) M (fun v (I:In v []) => match I with end))|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - (* SGld *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SLit *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SUnm *)
      unfold mbind at 1 in H. destruct (rd e w false sg) as [[xe|] s1] eqn:R; [|discriminate].
      pose proof (@rd_mod _ _ _ _ _ _ R) as M. inv H. split; [exact (Df _ _ _ _ _ _ H M)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - (* SRaw *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SMng *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SAcc *) destruct m; inv H; unfold mret in H; injection H as <- <-; (split; [apply W0|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SRet *)
      unfold mbind at 1 in H. destruct (rdrets e 0 vs sg) as [[ye|] s1] eqn:R; [|discriminate].
      destruct (@rets_dead O _ _ vs 0 e _ _ _ Ty R) as [M D]. unfold mret in H. injection H as <- <-.
      split.
      + apply (@mod_weak _ _ [] _); [|intros u []]. destruct M as [A B C E0 F0]. constructor; assumption.
      + intros u Tr Nd. cbn [transfers] in Tr. apply andb_prop in Tr as [Xu Tr]. apply existsb_exists in Tr as ([i0 w0] & In_ & C). apply andb_prop in C as [Eq Ex].
        cbn [fst snd] in Eq, Ex. apply Nat.eqb_eq in Eq. subst w0. destruct (enum_nth _ _ _ _ In_) as [_ N]. rewrite Nat.sub_0_r in N.
        exact (D i0 u N Ex).
    - (* SRSet *) inv H. unfold mret in H. injection H as <- <-. split; [apply W0|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - (* SRPut *)
      unfold mbind at 1 in H. match type of H with context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[lc|] s0] eqn:L0; [|discriminate] end.
      unfold mbind at 1 in H. match type of H with context [rdt ?a ?b ?c s0] => destruct (rdt a b c s0) as [[xe|] s1] eqn:R; [|discriminate] end.
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x0 & _ & _ & _ & M & _). inv H. unfold mret in H. injection H as <- <-.
      split; [eapply mod_weak; [exact M|intros ? []]|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
    - (* SRTake *) inv H; (split; [exact (Df _ _ _ _ _ _ H R0)|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X]).
    - (* SKill *)
      destruct (alk (ev e) v) as [x0|] eqn:Ev; unfold mret in H; injection H as <- <-.
      + split; [exact (mod_weak (st_defs (SKill v)) (proj1 (@mod_dead e v x0 Ev)) (fun v0 (I:In v0 []) => match I with end))|].
        intros u Tr _ Hv. cbn [transfers] in Tr. apply Nat.eqb_eq in Tr. subst u. exact (proj2 (@mod_dead e v x0 Ev) Hv).
      + split; [apply W0|]. intros u Tr _ Hv. cbn [transfers] in Tr. apply Nat.eqb_eq in Tr. subst u.
        destruct Hv as (k & l & lam & fm & Hv). rewrite Ev in Hv. discriminate Hv.
    - (* SExit *) destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- <-. split; [constructor; auto|intros ? X _; cbn [transfers] in X; rewrite ?andb_false_r in X; discriminate X].
  Qed.

  (* ---------- the arguments of a call ---------- *)
  Lemma args_env : forall O I rt args ps e sg r s', length args = length ps ->
    forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args ps) = true ->
    TyE O I rt e -> TyH O sg -> rdargs args ps e sg = (Some r, s') ->
    Mod e (snd r) [] /\ (forall v, excl_ty (tlookup (vars I) v) = true ->
      existsb2 (fun a (p:nat*ty) => Nat.eqb a v && moves_ty (tlookup (vars I) v) (Some (snd p))) args ps = true -> ~ holds (snd r) v).
  Proof. intros O I rt. induction args as [|a args IH]; intros ps e sg r s' Ln Fa Ty Hp H.
    - cbn [rdargs] in H. unfold mret in H. injection H as <- <-. split; [apply mod_refl|intros v _ X; discriminate X].
    - destruct ps as [|p ps]; [discriminate Ln|]. cbn [rdargs hd_error option_map tl] in H.
      cbn [combine forallb fst snd] in Fa. apply andb_prop in Fa as [Fa1 Fa2]. injection Ln as Ln.
      unfold mbind at 1 in H. destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] s1] eqn:R; [|discriminate].
      unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[yr|] s2] eqn:Y; [|discriminate] end.
      unfold mret in H. injection H as <- <-. cbn [snd].
      destruct (@rdt_typed _ O _ _ e a _ _ _ _ Ty R) as (x0 & _ & _ & _ & _ & Ty1 & Hs).
      destruct (@rdt_mod _ _ _ _ _ _ R) as (x1 & _ & _ & _ & M & _).
      destruct (IH ps (snd xe) s1 yr s2 Ln Fa2 Ty1 (TyH_hsame Hs Hp) Y) as [M2 D2].
      split; [exact (mod_trans M M2)|]. intros v Xv Ex. cbn [existsb2] in Ex. apply orb_true_iff in Ex as [Ex|Ex]; [|exact (D2 v Xv Ex)].
      apply andb_prop in Ex as [Eq Xp]. apply Nat.eqb_eq in Eq. subst a.
      destruct (@xfer_dead O _ _ e v _ _ _ _ Ty R Xp) as [D _].
      intro Hv. destruct (m_holds M2 Hv) as [Hv'|[]]. exact (D Hv'). Qed.

  (** only an exclusive reference is taken by a parameter of an exclusive type *)
  Lemma arg_excl : forall I v args ps, forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args ps) = true ->
    existsb2 (fun a (p:nat*ty) => Nat.eqb a v && moves_ty (tlookup (vars I) v) (Some (snd p))) args ps = true -> excl_ty (tlookup (vars I) v) = true.
  Proof. intros I v. induction args as [|a args IH]; intros [|p ps] Fa Ex; try discriminate Ex.
    cbn [combine forallb fst snd existsb2] in *. apply andb_prop in Fa as [Fa1 Fa2]. apply orb_true_iff in Ex as [Ex|Ex]; [|exact (IH ps Fa2 Ex)].
    apply andb_prop in Ex as [Eq Xp]. apply Nat.eqb_eq in Eq. subst a.
    unfold moves_ty in Xp. apply andb_prop in Xp as [Xp _]. apply andb_prop in Xp as [Xp _]. exact Xp. Qed.

  (** the parameters of a callee get their lifetime in the block of its body, unless they are emptied early *)
  Lemma params_cover : forall g b F w v, In v (map fst (params g)) -> s5_early Q F (body g) v = false ->
    exists c, In c (fC (snd (declare_params Q g b F w))) /\ chid c = vhid F v /\ clo c = bs (blook w b) /\ chi_blk c = inl b.
  Proof. intros g b F w v Iv Ee. unfold declare_params.
    set (f := fun (Fw:Rule.frame*facts) (p:nat*ty) => let '(F0,w0) := Fw in
                  let '(F1,w1) := s5_declare F0 w0 b (bs (blook w0 b) - 1) (fst p) (s5_early Q F0 (body g) (fst p)) in (fr_def F1 (fst p), w1)).
    change (exists c, In c (fC (snd (fold_left f (params g) (F,w)))) /\ chid c = vhid F v /\ clo c = bs (blook w b) /\ chi_blk c = inl b).
    assert (Es : forall F0, sameT F F0 -> s5_early Q F0 (body g) v = false).
    { intros F0 T. unfold s5_early in *.
      destruct (last_mention (body g) v) as [s|]; [|reflexivity]. rewrite (@empties_same Q F F0 v T). exact Ee. }
    assert (K : forall x p, sameT (fst x) (fst (f x p)) /\ fblk (snd (f x p)) = fblk (snd x) /\ app_of (fC (snd x)) (fC (snd (f x p)))).
    { intros [F0 w0] p. unfold f, s5_declare. cbn [fst snd]. destruct (s5_early Q F0 (body g) (fst p)); (split; [repeat split|split; [reflexivity|]]);
        [apply app_refl|apply app_one]. }
    assert (M : forall l x c, In c (fC (snd x)) -> In c (fC (snd (fold_left f l x)))).
    { induction l as [|p r IH]; intros x c Hc; [exact Hc|]. cbn [fold_left]. apply IH. exact (app_In c (proj2 (proj2 (K x p))) Hc). }
    assert (G : forall l x, In v (map fst l) -> sameT F (fst x) -> fblk (snd x) = fblk w ->
      exists c, In c (fC (snd (fold_left f l x))) /\ chid c = vhid F v /\ clo c = bs (blook w b) /\ chi_blk c = inl b).
    { induction l as [|p r IH]; intros x Hv T B; [destruct Hv|]. cbn [fold_left]. destruct (K x p) as (T1 & B1 & _).
      destruct Hv as [Hv|Hv].
      - destruct x as [F0 w0]. cbn [fst snd] in *.
        exists (mkC (vhid F0 v) (bs (blook w0 b)) (inl b) (Some (bs (blook w0 b) - 1))).
        split.
        + apply M. unfold f, s5_declare. rewrite Hv, (Es F0 T). cbn [snd with_C fC]. apply in_or_app. right. left. reflexivity.
        + split; [cbn [chid]; unfold vhid; rewrite (proj1 T); reflexivity|]. split; [unfold blook; rewrite B; reflexivity|reflexivity].
      - apply IH; [exact Hv|exact (sameT_trans T T1)|congruence]. }
    apply G; [exact Iv|apply sameT_refl|reflexivity]. Qed.
  Lemma bind_keys : forall (l:list ((nat*ty)*val)) acc, NoDup (map fst acc) ->
    NoDup (map fst (bind_params l acc)) /\ (forall v, alk (bind_params l acc) v <> None -> alk acc v <> None \/ In v (map (fun x => fst (fst x)) l)).
  Proof. unfold bind_params. induction l as [|[[p t] x] r IH]; intros acc N; [split; [exact N|auto]|]. cbn [fold_left fst snd].
    destruct (IH (aset acc p x) (@aset_nd _ acc p x N)) as [A B]. split; [exact A|]. intros v H. destruct (B v H) as [H1|H1].
    - rewrite alook_aset in H1. destruct (Nat.eqb_spec p v) as [->|]; [right; left; reflexivity|left; exact H1].
    - right. right. exact H1. Qed.
  Lemma combine_keys : forall (ps:list (nat*ty)) (vs:list val) v, In v (map (fun x => fst (fst x)) (combine ps vs)) -> In v (map fst ps).
  Proof. intros ps vs v H. apply in_map_iff in H as ([p x] & <- & I). apply in_combine_l in I. apply in_map. exact I. Qed.

  (* ====================================================================================================================================
     the statement
     ==================================================================================================================================== *)
  Lemma choose_hsame : forall n s c s0, choose n s = (c, s0) -> hsame s s0.
  Proof. intros n s c s0 H. unfold choose in H. destruct (Sem.ch s); injection H as _ <-; repeat split. Qed.

  Lemma Post_force : forall sc X N e e1, nd e1 -> decl e1 = decl e -> (forall v, in_force e1 v = true -> In v sc) ->
    (forall v, In v sc -> holds e1 v -> holds e v \/ In v X) -> (forall v, In v sc -> alk (eo e1) v = alk (eo e) v) -> Post sc X N e e1.
  Proof. intros sc X N e e1 A B C D E. split; [exact A|]. split.
    - exists []. rewrite app_nil_r. split; [exact B|]. split; [constructor|]. intros v Hv. left. exact (C v Hv).
    - split; assumption. Qed.
  Lemma holds_force : forall e v, holds e v -> in_force e v = true.
  Proof. intros e v (k & l & lam & f & H). unfold in_force. rewrite H, orb_true_r. reflexivity. Qed.
  Lemma obj_force : forall e v o, alk (eo e) v = Some o -> in_force e v = true.
  Proof. intros e v o H. unfold in_force. rewrite H. apply orb_true_r. Qed.
  (** the post of a statement that stays in the names in scope *)
  Definition SPost (F:Rule.frame) (sc:list nat) (rest:list stmt) (s:stmt) (b:nat) (fr p:nat) (e:env) (e1:env) : Prop :=
    Post sc (st_defs s) (dnums s) e e1 /\ new_post sc s e1 /\ empties_post F sc s e1 /\
    (forall v o, alk (eo e1) v = Some o -> (In v sc /\ alk (eo e) v = Some o) \/
                                    (exists t, s = SObj v t /\ (cov ws (HObj fr v) (S p) (be (blook ws b)) \/ existsb (kills_o v) rest = true))).
  Lemma spost_kept : forall F sc rest s b fr p e e1, objn s = [] -> nd e1 -> decl e1 = decl e -> (forall v, in_force e1 v = true -> In v sc) ->
    (forall v, In v sc -> holds e1 v -> holds e v \/ In v (st_defs s)) -> (forall v, In v sc -> alk (eo e1) v = alk (eo e) v) ->
    empties_post F sc s e1 -> SPost F sc rest s b fr p e e1.
  Proof. intros F sc rest s b fr p e e1 On A B C D E G. split; [apply Post_force; assumption|]. split.
    - split; [intros v Hv; left; exact (C v Hv)|]. split; [intros v Hv; exact (C v (holds_force Hv))|]. rewrite On. intros v [].
    - split; [exact G|]. intros v o Hv. left. assert (I : In v sc) by exact (C v (obj_force _ _ Hv)). split; [exact I|]. rewrite <- (E v I). exact Hv. Qed.

  Lemma uexec_blk : forall f p fr base d K l e g sg L,
    uexec Q (S f) p fr base d K (SBlk l) e g sg L = blockend (p + pl_ Q d l + 1) fr K e (length (decl e)) (ugo f fr d K l p base e g sg L).
  Proof. intros. cbn [uexec]. unfold blockend, ugo.
    match goal with |- context [?go l p base e g sg L] => destruct (go l p base e g sg L) as [[[[e1|] sg1] g1] L1] end; reflexivity. Qed.

  (** a block of a compound statement, run and walked: what the statement is given covers it, and it leaves what the statement may leave *)
  Lemma block_stmt : forall f, ListOk f ->
    forall rest s l0 lp fr d K e g sg0 L F w b Os O sc H F0 w0 p1 base1,
      f <= d -> ffid F = fr -> Ctx F O e sg0 sc (dnums s) -> st_defs s = st_defs s -> compound s = true -> objn s = [] ->
      SPre F fr sc s e L (fpos w) H -> kframes ws L (S (fpos w)) H K -> goodL ws L ->
      Forall (fun i => i < fnblk w) (b :: Os) -> NoDup (b :: Os) -> 1 <= fpos w ->
      sameT F F0 -> fpos w0 = p1 -> fnf w0 = base1 -> fpos w <= p1 -> fnblk w <= fnblk w0 ->
      Forall (body_ok Q (fty F) (fret F)) l0 -> nolet_l l0 -> NoDup (dnl l0) ->
      (forall v, In v sc -> ~ In v (dnl l0)) -> (forall v, In v (dnl l0) -> In v (dnums s)) ->
      (forall v, In v (defsl l0) -> In v (st_defs s)) ->
      Fut (b :: Os) (snd (SUB d lp l0 b F0 w0)) ws -> fpos (snd (SUB d lp l0 b F0 w0)) <= H ->
      (forall v k, lvl Q F v l0 k = true -> lv Q F v s k = true) ->
      let y := blockend (p1 + pl_ Q d l0 + 1) fr K e (length (decl e)) (ugo f fr d K l0 p1 base1 e g sg0 L) in
      goodL ws (snd y) /\ forall e1, fst (fst (fst y)) = Some e1 -> SPost F sc rest s b fr (fpos w) e e1.
  Proof.
    intros f LOf rest s l0 lp fr d K e g sg0 L F w b Os O sc H F0 w0 p1 base1 Fd Fi Cx _ Cs On Sp Kf Gl Ob Nb Hw
           T0 P0 N0 Ple Nble Bl Nl0 Nu Fr0 Dsub Dfs Fu0 He Em y.
    destruct Cx as [Ct Ch Cnd Csc Cfr Cu Cgo].
    assert (Tr : forall v, transfers Q F s v = false) by (intro v; destruct s; try discriminate Cs; cbn [transfers]; apply andb_false_r).
    destruct (sub_ext d lp l0 b F0 w0) as [E0 _].
    assert (He0 : fpos (snd (SUB d lp l0 b F0 w0)) = p1 + nposl Q d l0 + 1) by (rewrite (ext_pos E0); lia).
    assert (Cx0 : Ctx F0 O e sg0 sc (dnl l0)).
    { constructor; auto. rewrite (proj1 (proj2 T0)), (proj2 (proj2 T0)). exact Ct. }
    assert (Bl0 : Forall (body_ok Q (fty F0) (fret F0)) l0) by (rewrite (proj1 (proj2 T0)), (proj2 (proj2 T0)); exact Bl).
    assert (Ob0 : Forall (fun i => i < fnblk w0) (b :: Os)).
    { eapply Forall_impl; [|exact Ob]. intros i Hi. cbn in Hi. lia. }
    assert (Fi0 : ffid F0 = fr) by (rewrite (proj1 T0); exact Fi).
    pose proof (@block_ok f LOf l0 fr base1 d K e g sg0 L F0 w0 b lp (b :: Os) O sc Fd Fi0 N0 Cx0 Bl0 Nl0 Ob0 Nb) as B.
    cbv zeta in B. rewrite P0 in B.
    specialize (B ltac:(lia) Fu0).
    assert (V1 : forall v, In v sc -> holds e v -> cov ws (HVar fr v) (S p1) (fpos (snd (SUB d lp l0 b F0 w0)))).
    { intros v Iv Hv. eapply cov_sub; [exact (@s_keep _ _ _ _ _ _ _ _ Sp v Iv Hv (Tr v))|lia|lia]. }
    assert (V2 : forall v, In v sc -> In v (defsl l0) -> cov ws (HVar fr v) (S p1) (fpos (snd (SUB d lp l0 b F0 w0)))).
    { intros v Iv Dv. eapply cov_sub; [exact (@s_defs _ _ _ _ _ _ _ _ Sp v Iv (Dfs v Dv))|lia|lia]. }
    assert (V3 : obj_ok L fr e (S p1) (fpos (snd (SUB d lp l0 b F0 w0)))).
    { eapply obj_sub; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|apply incl_refl|lia|lia]. }
    assert (V4 : kframes ws L (S p1) (fpos (snd (SUB d lp l0 b F0 w0))) K) by (eapply kframes_sub; [exact Kf|apply incl_refl|lia|lia]).
    specialize (B V1 V2 V3 V4 Gl). rewrite He0 in B. change (nposl Q d l0) with (pl_ Q d l0) in B.
    destruct B as [G R]. split; [exact G|]. intros e1 E.
    destruct (R e1 E) as (Po1 & Dc & Fc & Ee). destruct Po1 as (N1 & _ & H1' & O1).
    apply spost_kept; [exact On|exact N1|exact Dc|exact Fc| |exact O1|].
    - intros v Iv Hv. destruct (H1' v Iv Hv) as [A|A]; [left; exact A|right; apply Dfs, A].
    - intros v Iv Ndf Hv k Wy. apply Em. rewrite <- (lvl_same Q v l0 k T0). exact (Ee v Iv (fun I => Ndf (Dfs v I)) Hv k Wy).
  Qed.

  Theorem stmt_ok : forall fu, StmtOk fu.
  Proof.
    induction fu as [fu IH] using lt_wf_ind.
    intros s rest fr base d K e g sg L F w b Os O sc Fd Nd Fi Fn Cx Bs Ns Ob Nb p w' Hw Fu Bsb Beb Sp Kf Gl Pk x.
    assert (Fn' : fnf w = base) by (destruct (compound s); exact Fn). clear Fn. rename Fn' into Fn.
    change (goodL ws (snd x) /\ forall e1, fst (fst (fst x)) = Some e1 -> SPost F sc rest s b fr p e e1).
    destruct fu as [|f].
    { subst x. cbn [uexec snd fst]. split; [exact Gl|intros e1 E; discriminate E]. }
    destruct Cx as [Ct Ch Cnd Csc Cfr Cu Cgo].
    assert (IHf : StmtOk f) by (apply IH; lia).
    assert (LOf : ListOk f) by (apply list_ok, IHf).
    assert (Hb : b < fnblk w) by (inversion Ob; assumption).
    destruct (match s with SCall _ _ _ => true | _ => false end) eqn:Sc.
    { (* a call *)
      destruct s; try discriminate Sc. rename dsts into ds. rename f0 into gn.
      cbn [compound] in *. unfold w', WF, p in *. cbn [compound s_leaf] in *. clear Sc Nd.
      set (p0 := pred (fpos w)) in *.
      assert (Pw : fpos w = S p0) by (unfold p0; lia).
      subst x. cbn [uexec]. destruct (find_fn Q gn) as [callee|] eqn:Fg; [|split; [exact Gl|intros e1 E; discriminate E]].
      cbv zeta.
      destruct (Bs _ (st_self _)) as [Wf0 _]. cbn [wf_stmt] in Wf0. rewrite Fg in Wf0.
      apply andb_prop in Wf0 as [NdR Wf0]. apply andb_prop in Wf0 as [Wf0 _]. apply andb_prop in Wf0 as [Wf0 _]. apply andb_prop in Wf0 as [Ln As]. apply Nat.eqb_eq in Ln.
      set (L1 := note g (S p0) None ((fr, e) :: K) L).
      assert (Hp0 : S p0 <= fpos (snd (call_u Q no_dtor d F w ds gn args b))).
      { pose proof (call_u_ok Q no_dtor d F w ds gn args b) as [_ E0]. rewrite (ext_pos E0). lia. }
      assert (Kn : forall q, S p0 <= q <= fpos (snd (call_u Q no_dtor d F w ds gn args b)) -> Forall (frame_ok_ ws L q) K) by exact Kf.
      assert (Fre : frame_ok_ ws L (S p0) (fr, e)).
      { split; cbn [fst snd].
        - intros v o Hv. eapply obj_here; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|apply incl_refl|lia|exact Hv].
        - intros v Hv. apply (@s_now _ _ _ _ _ _ _ _ Sp v); [exact (Csc v (holds_force Hv))|exact Hv|lia]. }
      assert (G1 : goodL ws L1).
      { apply good_note; [constructor; [exact Fre|apply Kn; lia]|exact Gl]. }
      destruct (targs args (params callee) e g sg []) as [gg pm].
      match goal with |- context [match ?m sg with (_, _) => _ end] => destruct (m sg) as [[ae|] sg1] eqn:Ra end;
        [|split; [exact G1|intros e1 E; discriminate E]].
      change (rdargs args (params callee) e sg = (Some ae, sg1)) in Ra.
      destruct (@rdargs_typed _ O _ _ args (params callee) e sg ae sg1 Ln As Ct Ch Ra) as (Ty1 & Hs1 & Pv).
      destruct (@args_env O _ _ args (params callee) e sg ae sg1 Ln As Ct Ch Ra) as (M1 & D1).
      set (e1 := snd ae) in *.
      destruct (gfreshn (length (ret_tys (ret callee))) gg) as [rs g2].
      (* the walk of the call *)
      destruct d as [|d']; [lia|].
      set (W := snd (call_u Q no_dtor (S d') F w ds gn args b)) in *.
      assert (Shape : exists wa G wb G' wc R,
        let i := fnblk wa in
        let h := callee in
        WalkCounters.ext 0 0 w wa /\
        sameT (new_fr Q h (S (fnf w)) (Some R) (gn :: fstack F) (i, pred (S p0))) G /\ ffid G = S (fnf w) /\
        declare_params Q h i (new_fr Q h (S (fnf w)) (Some R) (gn :: fstack F) (i, pred (S p0)))
          (open_blk (Some b) false (S p0) (new_frame wa)) = (G, wb) /\
        fpos wb = S p0 /\ fnf wb = S (fnf w) /\ bs (blook wb i) = S p0 /\ i < fnblk wb /\ fnblk w <= i /\
        (exists wb', WalkCounters.ext 0 0 wb wb' /\ WL d' (body h) i (map fst (params h)) G wb' = (G', wc)) /\
        WalkCounters.ext 1 0 (with_alt (Catch i (ffid G') None (S (fpos wc))) (close_blk i wc)) W).
      { unfold W. cbn [call_s]. rewrite Fg. cbv zeta. change (st_never gn (fstack F)) with false. cbv iota.
        set (R := HRes (ffid F) (fcall F)).
        match goal with |- context [new_frame ?u] => set (wa := u) end.
        assert (Ea : WalkCounters.ext 0 0 w wa).
        { unfold wa. eapply ext0; [|apply e_args]. match goal with |- WalkCounters.ext 0 0 w (if ?c then _ else _) => destruct c; [apply WalkCounters.ext_refl|apply e_bad] end. }
        assert (Pa : fpos wa = S p0) by (rewrite (ext_pos Ea); lia).
        assert (Na : fnf wa = fnf w) by (rewrite (ext_nf Ea); lia).
        change (fnblk (new_frame wa)) with (fnblk wa). change (fpos (new_frame wa)) with (fpos wa).
        change (fnf (open_blk (Some b) false (fpos wa) (new_frame wa))) with (S (fnf wa)).
        change (fpos (open_blk (Some b) false (fpos wa) (new_frame wa))) with (fpos wa).
        rewrite Pa, Na. set (i := fnblk wa).
        set (G0 := new_fr Q callee (S (fnf w)) (Some R) (gn :: fstack F) (i, pred (S p0))).
        set (w3 := open_blk (Some b) false (S p0) (new_frame wa)).
        pose proof (e_params Q callee i G0 w3) as [Sm E4].
        pose proof (@sameT_params Q callee i G0 w3) as T0.
        destruct (declare_params Q callee i G0 w3) as [G w4] eqn:Dp. cbn [fst snd] in *.
        match goal with |- context [walk_body Q no_dtor ?c (body callee) i ?ds G ?u] => set (w5 := u) end.
        assert (E5 : WalkCounters.ext 0 0 w4 w5).
        { unfold w5. apply e_fold. intros u0 q0. match goal with |- context [alook_ ?a ?k] => destruct (alook_ a k) end; [apply e_E|apply WalkCounters.ext_refl]. }
        change (walk_body Q no_dtor (call_u Q no_dtor d') (body callee) i (map fst (params callee)) G w5)
          with (WL d' (body callee) i (map fst (params callee)) G w5).
        destruct (WL d' (body callee) i (map fst (params callee)) G w5) as [G' wc] eqn:Wq.
        exists wa, G, w4, G', wc, R. cbv zeta. fold i. fold G0. fold w3.
        assert (N3 : fnblk w3 = S i) by reflexivity.
        split; [exact Ea|]. split; [exact T0|]. split; [rewrite (proj1 T0); reflexivity|]. split; [exact Dp|].
        split; [rewrite (ext_pos E4); unfold w3; cbn [open_blk new_frame fpos]; lia|].
        split; [rewrite (ext_nf E4); unfold w3; cbn [open_blk new_frame fnf]; lia|].
        split.
        { rewrite (ext_B E4) by lia. unfold w3, i, blook, alook_. cbn [open_blk new_frame fblk fnblk find fst snd]. rewrite Nat.eqb_refl. reflexivity. }
        split; [pose proof (ext_nb E4); lia|].
        split; [unfold i; pose proof (ext_nb Ea); lia|].
        split; [exists w5; split; [exact E5|exact Wq]|].
        match goal with |- context [fold_left (recv_one ?R0) ?l (fr_call F, ?u)] => pose proof (recvs_ext R0 l (fr_call F, u)) as D0 end.
        cbn [snd] in D0. eapply WalkCounters.ext_trans; [apply e_tick|eapply ext0; [apply e_C|exact D0]|reflexivity|reflexivity]. }
      destruct Shape as (wa & G & wb & G' & wc & R & Sh). cbv zeta in Sh.
      set (i := fnblk wa) in *.
      destruct Sh as (Ea & TG & Gid & Dp & Pb & Nfb & Bsb' & Ib & Iw & (wb' & E5 & Wq) & E7).
      pose proof (wl_ext d' (body callee) i (map fst (params callee)) G wb') as [_ E6]. rewrite Wq in E6. cbn [snd] in E6.
      assert (Pb' : fpos wb' = S p0) by (rewrite (ext_pos E5); lia).
      pose (w3' := with_alt (Catch i (ffid G') None (S (fpos wc))) wc).
      assert (E3 : WalkCounters.ext 0 0 wc w3') by apply WalkCounters.e_alt.
      assert (Pc : fpos wc = S p0 + nposl Q d' (body callee)) by (rewrite (ext_pos E6); lia).
      assert (HW : fpos W = S (S (fpos wc))).
      { rewrite (ext_pos E7). cbn [with_alt close_blk fpos]. lia. }
      assert (Fu7 : Fut (b :: Os) (close_blk i w3') ws) by exact (Fut_ext E7 Fu).
      assert (Ni : ~ In i (b :: Os)).
      { intro I. rewrite Forall_forall in Ob. specialize (Ob i I). lia. }
      assert (Ic : i < fnblk w3') by (pose proof (ext_nb E5); pose proof (ext_nb E6); pose proof (ext_nb E3); lia).
      destruct (@Fut_close (b :: Os) i w3' ws Ic Ni Fu7) as (Fu3 & Be3 & Bs3).
      assert (Fuc : Fut (i :: b :: Os) wc ws) by exact (Fut_ext E3 Fu3).
      assert (Bei : be (blook ws i) = fpos wc) by (rewrite Be3, (ext_pos E3); lia).
      assert (Bsi : bs (blook ws i) = S p0).
      { rewrite Bs3, (ext_B E3), (ext_B E6), (ext_B E5); try assumption; pose proof (ext_nb E5); pose proof (ext_nb E6); lia. }
      set (nv0 := bind_params (combine (params callee) (fst ae)) []).
      set (ne0 := mkEnv nv0 [] [] None (frame_ti Q callee) (ret callee)).
      pose proof (Qst gn Fg) as Sta.
      pose proof (Po gn Fg) as Fo.
      assert (Ty0 : TyE O (infer Q callee) (ret callee) ne0) by exact (@callee_typed _ Q gn callee O (fst ae) Fo Fg Pv).
      assert (TG1 : fty G = infer Q callee) by exact (proj1 (proj2 TG)).
      assert (TG2 : fret G = ret callee) by exact (proj2 (proj2 TG)).
      assert (Ky : NoDup (map fst nv0) /\ forall v, alk nv0 v <> None -> In v (map fst (params callee))).
      { destruct (@bind_keys (combine (params callee) (fst ae)) [] (NoDup_nil _)) as [A B]. split; [exact A|].
        intros v Hv. destruct (B v Hv) as [C|C]; [cbn in C; congruence|exact (combine_keys _ _ _ C)]. }
      assert (Force0 : forall v, in_force ne0 v = true -> In v (map fst (params callee))).
      { intros v Hv. apply (proj2 Ky). unfold ne0, in_force, in_decl in Hv. cbn in Hv.
        fold nv0 in Hv. destruct (alk nv0 v); [discriminate|]. cbn in Hv. discriminate. }
      set (ps := map fst (params callee)) in *.
      assert (Cx0 : Ctx G O ne0 sg1 (ps ++ []) (dnl (body callee))).
      { rewrite app_nil_r. constructor.
        - rewrite TG1, TG2. exact Ty0.
        - exact (TyH_hsame Hs1 Ch).
        - split; [exact (proj1 Ky)|constructor].
        - exact Force0.
        - intros v Iv. exact (st_disj Sta v Iv).
        - exact (st_nd Sta).
        - reflexivity. }
      assert (Bo0 : Forall (body_ok Q (fty G) (fret G)) (body callee)).
      { rewrite TG1, TG2. apply Forall_forall. intros s0 I0. exact (fo_body Fo _ I0). }
      assert (Ob0 : Forall (fun j => j < fnblk wb') (i :: b :: Os)).
      { constructor; [pose proof (ext_nb E5); lia|]. eapply Forall_impl; [|exact Ob]. intros j Hj. cbn in Hj. pose proof (ext_nb E5). lia. }
      assert (Nb0 : NoDup (i :: b :: Os)) by (constructor; assumption).
      (* the lifetime of a parameter *)
      assert (Par : forall v, In v ps ->
        (s5_early Q G (body callee) v = false -> cov ws (HVar (S (fnf w)) v) (S p0) (fpos wc)) /\
        (s5_early Q G (body callee) v = true -> ments v (body callee) = true /\
           (forall s0, last_mention (body callee) v = Some s0 -> ~ In v (st_defs s0) /\ s5_empties Q G s0 v = true) /\
           cov ws (HVar (S (fnf w)) v) (S p0) (S p0))).
      { intros v Iv. split.
        - intro Ee. set (G0 := new_fr Q callee (S (fnf w)) (Some R) (gn :: fstack F) (i, pred (S p0))) in *.
          assert (Ee0 : s5_early Q G0 (body callee) v = false).
          { unfold s5_early in *.
            destruct (last_mention (body callee) v); [|reflexivity]. rewrite (@empties_same Q G0 G v TG) in Ee. exact Ee. }
          destruct (@params_cover callee i G0 (open_blk (Some b) false (S p0) (new_frame wa)) v Iv Ee0) as (c & I0 & Ci & Cl & Cc).
          rewrite Dp in I0. cbn [snd] in I0.
          assert (Cl' : clo c = S p0).
          { rewrite Cl. unfold i, blook, alook_. cbn [open_blk new_frame fblk fnblk find fst snd]. rewrite Nat.eqb_refl. reflexivity. }
          eapply cov_by with (c := c).
          + apply (app_In c (proj1 Fuc)). exact (app_In c (app_trans (ext_C E5) (ext_C E6)) I0).
          + rewrite Ci. reflexivity.
          + lia.
          + unfold cov_end. rewrite Cc. cbn [fst]. rewrite Bei. reflexivity.
          + lia.
        - intro Ee. unfold s5_early in Ee. rename Ee into Lm.
          destruct (last_mention (body callee) v) as [s1|] eqn:La; [|discriminate]. apply andb_prop in Lm as [Nd1 Em1]. apply negb_true_iff in Nd1.
          assert (LM : forall s0, last_mention (body callee) v = Some s0 -> ~ In v (st_defs s0) /\ s5_empties Q G s0 v = true).
          { intros s0 Hs. rewrite La in Hs. injection Hs as <-. split; [intro I1; apply smem_true in I1; congruence|exact Em1]. }
          assert (Mn : ments v (body callee) = true).
          { clear -La. revert s1 La. induction (body callee) as [|a r IHr]; intros s1 La; [discriminate La|]. rewrite last_cons in La.
            unfold ments in *. cbn [existsb]. destruct (existsb (fun s => mentions s v) r); [apply orb_true_r|]. rewrite orb_false_r.
            destruct (mentions a v); [reflexivity|discriminate]. }
          split; [exact Mn|]. split; [intros s0 Hs; apply LM; rewrite La; exact Hs|].
          assert (Ne : body callee <> []) by (intro Q0; rewrite Q0 in La; discriminate La).
          destruct (@early_cover d' v i (body callee) (hd (SKill 0) (body callee)) ps G wb' Ne eq_refl Iv) as (c & y & I0 & Ci & Cl & Cc & Y1 & _).
          + pose proof (ext_nb E5). lia.
          + exact Mn.
          + intros s0 Hs. apply LM. exact Hs.
          + rewrite Wq in I0. cbn [snd] in I0. eapply cov_by with (c := c) (x := y).
            * exact (app_In c (proj1 Fuc) I0).
            * rewrite Ci. unfold vhid. rewrite Gid. reflexivity.
            * rewrite Cl, (ext_B E5), Bsb'; lia.
            * unfold cov_end. rewrite Cc. reflexivity.
            * lia. }
      assert (Vk0 : forall v, In v (ps ++ []) -> VOk G (S (fnf w)) ps (body callee) ne0 (fpos wb') (fpos wc) v).
      { intros v Iv. rewrite app_nil_r in Iv. destruct (Par v Iv) as [Pf Pt]. rewrite Pb'. destruct (s5_early Q G (body callee) v) eqn:Ee.
        - destruct (Pt eq_refl) as (Mn & LM & _). right. split; [exact Iv|]. split; [intros _; exact Mn|intros _; exact LM].
        - left. split; intros _; (eapply cov_sub; [exact (Pf eq_refl)|lia|lia]). }
      assert (Ok0 : forall L', obj_okl L' G i (body callee) (S (fnf w)) ne0 (S (fpos wb')) (fpos wc)) by (intros L' v o Hv; discriminate Hv).
      assert (Knl : forall L' q, incl L L' -> S p0 <= q <= fpos W -> Forall (frame_ok_ ws L' q) K).
      { intros L' q I Hq. exact (@kframes_sub ws L L' K _ _ _ _ Kf I (le_n _) (le_n _) q Hq). }
      assert (Fre1 : forall L' q, incl L L' -> S p0 <= q <= fpos W -> frame_ok_ ws L' q (fr, e1)).
      { intros L' q Il Hq. split; cbn [fst snd].
        - intros v o Hv. rewrite (m_eo M1) in Hv. eapply obj_here; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|exact Il|lia|exact Hv].
        - intros v Hv. assert (Iv : In v sc) by exact (Csc v (m_force M1 _ (holds_force Hv))).
          assert (Hv0 : holds e v) by (destruct (m_holds M1 Hv) as [A|[]]; exact A).
          destruct (transfers Q F (SCall ds gn args) v) eqn:Tr.
          + exfalso. cbn [transfers] in Tr. apply andb_prop in Tr as [_ Tr]. rewrite Fg in Tr. exact (D1 v (arg_excl _ _ _ _ As Tr) Tr Hv).
          + apply (@s_keep _ _ _ _ _ _ _ _ Sp v Iv Hv0 Tr). lia. }
      set (gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((e1, frame_of g) :: stk (bks g))).
      set (L2 := note gin (S p0) None ((S (fnf w), ne0) :: (fr, e1) :: K) L1).
      assert (I1 : incl L L1) by apply incl_note. assert (I2 : incl L L2) by (exact (incl_tran I1 (incl_note _ _ _ _ _))).
      assert (Kf0 : kframes ws L2 (S (fpos wb')) (fpos wc) ((fr, e1) :: K)).
      { intros q Hq. constructor; [apply Fre1; [exact I2|lia]|apply Knl; [exact I2|lia]]. }
      assert (G2 : goodL ws L2).
      { apply good_note; [|exact G1]. constructor; [|constructor; [apply Fre1; [exact I1|lia]|apply Knl; [exact I1|lia]]].
        split; cbn [fst snd].
        - intros v o Hv. discriminate Hv.
        - intros v Hv. assert (Iv : In v ps) by exact (Force0 v (holds_force Hv)).
          destruct (Par v Iv) as [Pf Pt]. destruct (s5_early Q G (body callee) v) eqn:Ee.
          + destruct (Pt eq_refl) as (_ & _ & C). apply C. lia.
          + apply (Pf eq_refl). lia. }
      assert (Fd' : f <= d') by lia.
      pose proof (@LOf (body callee) (S (fnf w)) (S (fnf w)) d' ((fr, e1) :: K) ne0 gin sg1 L2 G wb' i (b :: Os) O ps [] Fd' Gid) as LL.
      assert (Fnb' : fnf wb' = S (fnf w)) by (rewrite (ext_nf E5); lia).
      specialize (LL Fnb' Cx0 Bo0 (st_nolet Sta) Ob0 Nb0). cbv zeta in LL. rewrite Wq in LL. cbn [snd] in LL.
      specialize (LL ltac:(lia) Fuc ltac:(lia) ltac:(lia) Vk0 (Ok0 _) Kf0 G2). rewrite Pb' in LL.
      replace (S base) with (S (fnf w)) by lia.
      match goal with |- context [match ?go (body callee) (S p0) ?bb ne0 ?gg sg1 ?LL0 with (_, _) => _ end] =>
        change (go (body callee) (S p0) bb ne0 gg sg1 LL0)
          with (ugo f (S (fnf w)) d' ((fr, e1) :: K) (body callee) (S p0) (S (fnf w)) ne0 gin sg1 L2) end.
      change (pred (S d')) with d'.
      pose proof (@incl_go f (uexec_grows f) (S (fnf w)) d' ((fr, e1) :: K) (body callee) (S p0) (S (fnf w)) ne0 gin sg1 L2) as I3.
      change (incl L2 (snd (ugo f (S (fnf w)) d' ((fr, e1) :: K) (body callee) (S p0) (S (fnf w)) ne0 gin sg1 L2))) in I3.
      destruct (ugo f (S (fnf w)) d' ((fr, e1) :: K) (body callee) (S p0) (S (fnf w)) ne0 gin sg1 L2) as [[[[ne|] sg2] g3] L3] eqn:U;
        cbn [fst snd] in LL, I3; destruct LL as [G3 _]; [|split; [exact G3|intros e3 E; discriminate E]].
      (* back in the caller *)
      match goal with |- context [match ?m sg2 with (_, _) => _ end] => set (ret_ := m) end.
      destruct (ret_ sg2) as [[e3|] sg3] eqn:Rt; [|split; [exact G3|intros e4 E; discriminate E]].
      assert (M3 : Mod e1 e3 (st_defs (SCall ds gn args))).
      { unfold ret_, mbind in Rt. match type of Rt with context [mfold ?ff ?l tt ?ss] => destruct (mfold ff l tt ss) as [[?|] s4]; [|discriminate] end.
        destruct ds as [|v0 vr]; [unfold mret in Rt; injection Rt as <- _; apply mod_refl|].
        destruct (eret ne) as [r0|]; [|unfold mabort in Rt; discriminate]. eapply recvs_mod. exact Rt. }
      assert (M13 : Mod e e3 (st_defs (SCall ds gn args))) by exact (mod_trans M1 M3).
      assert (Hd : forall v, In v sc -> transfers Q F (SCall ds gn args) v = true -> ~ In v (st_defs (SCall ds gn args)) -> ~ holds e3 v).
      { intros v Iv Tr Ndf Hv. destruct (m_holds M3 Hv) as [A|A]; [|contradiction].
        cbn [transfers] in Tr. apply andb_prop in Tr as [_ Tr]. rewrite Fg in Tr. exact (D1 v (arg_excl _ _ _ _ As Tr) Tr A). }
      assert (Pr : p0 + pl_ Q d' (body callee) + 3 = fpos W).
      { change (pl_ Q d' (body callee)) with (nposl Q d' (body callee)). lia. }
      cbn [fst snd]. split.
      { apply good_note; [|exact G3]. constructor; [|apply Knl; [exact (incl_tran I2 I3)|lia]].
        split; cbn [fst snd].
        - intros v o Hv. rewrite (m_eo M13) in Hv. eapply obj_here; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|exact (incl_tran I2 I3)|lia|exact Hv].
        - intros v Hv. assert (Iv : In v sc) by exact (Csc v (m_force M13 _ (holds_force Hv))).
          destruct (m_holds M3 Hv) as [A|A]; [|apply (@s_defs _ _ _ _ _ _ _ _ Sp v Iv A); lia].
          assert (Hv0 : holds e v) by (destruct (m_holds M1 A) as [B|[]]; exact B).
          destruct (transfers Q F (SCall ds gn args) v) eqn:Tr; [|apply (@s_keep _ _ _ _ _ _ _ _ Sp v Iv Hv0 Tr); lia].
          exfalso. cbn [transfers] in Tr. apply andb_prop in Tr as [_ Tr]. rewrite Fg in Tr. exact (D1 v (arg_excl _ _ _ _ As Tr) Tr A). }
      intros e4 E. injection E as <-. apply spost_kept.
      - reflexivity.
      - exact (m_nd M13 Cnd).
      - exact (m_decl M13).
      - intros v Hv. exact (Csc v (m_force M13 _ Hv)).
      - intros v Iv Hv. exact (m_holds M13 Hv).
      - intros v Iv. rewrite (m_eo M13). reflexivity.
      - intros v Iv Ndf Hv k Wy.
        assert (Gw : ewhy e3 = None).
        { rewrite (back_why ne ds e1 sg2 Rt). unfold e1. rewrite (rdargs_why _ _ _ _ Ra). exact Cgo. }
        unfold way_of in Wy. rewrite Gw in Wy. injection Wy as <-. unfold lv. cbn [leaves_by].
        destruct (transfers Q F (SCall ds gn args) v) eqn:Tr; [|reflexivity]. exfalso. exact (Hd v Iv Tr Ndf Hv). }
    destruct (compound s) eqn:Cs.
    2:{ (* a statement of one step *)
      assert (Pl : plain s) by (destruct s; try discriminate Cs; try discriminate Sc; try exact Logic.I; exfalso; eapply Nd; reflexivity).
      unfold p in *.
      set (p0 := pred (fpos w)) in *.
      assert (Pw : fpos w = S p0) by (unfold p0; lia).
      unfold w', WF in *. rewrite Cs in *.
      pose proof (@lf_ext d s rest b F w Cs Nd) as [_ Ew].
      assert (Np : npos Q d s = 1). { destruct s; try discriminate Cs; try discriminate Sc; try (destruct d; reflexivity). exfalso. eapply Nd. reflexivity. }
      assert (HW : fpos (snd (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w)) = S p0) by (rewrite (ext_pos Ew), Np; lia).
      assert (Uq : x = let L1 := note g (S p0) None ((fr, e) :: K) L in
                       match exec_s Q (S f) s e sg with
                       | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 (S p0) None ((fr, e1) :: K) L1)
                       | (None, sg1) => ((None, sg1), tstuck s e g sg, L1) end).
      { unfold x. destruct s; try discriminate Cs; try discriminate Sc; try reflexivity. exfalso. eapply Nd. reflexivity. }
      rewrite Uq. cbv zeta. clear Uq x.
      assert (Fre : frame_ok_ ws L (S p0) (fr, e)).
      { split; cbn [fst snd].
        - intros v o Hv. eapply obj_here; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|apply incl_refl|lia|exact Hv].
        - intros v Hv. apply (@s_now _ _ _ _ _ _ _ _ Sp v); [exact (Csc v (holds_force Hv))|exact Hv|lia]. }
      assert (Kn : Forall (frame_ok_ ws L (S p0)) K) by (apply Kf; lia).
      assert (G1 : goodL ws (note g (S p0) None ((fr, e) :: K) L)).
      { apply good_note; [constructor; assumption|exact Gl]. }
      destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:Ex; cbn [fst snd]; [|split; [exact G1|intros e2 E; discriminate E]].
      destruct (Bs _ (st_self s)) as [Wf0 Dk].
      destruct (@leaf_env f s e sg e1 sg1 O F Pl Wf0 Ct Ex) as [Sh Tr].
      set (L1 := note g (S p0) None ((fr, e) :: K) L) in *.
      assert (Sp1 : SPost F sc rest s b fr p0 e e1 /\ frame_ok_ ws L1 (S p0) (fr, e1)).
      { destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
        - assert (Exo : exists v0 t0, s = SObj v0 t0) by (destruct s; try discriminate So; eauto). destruct Exo as (v0 & t0 & ->).
          destruct Sh as (i & t' & ->).
          assert (Nv : ~ In v0 sc). { intro I. apply (Cfr v0 I). left. reflexivity. }
          assert (Ev0 : alk (ev e) v0 = None).
          { destruct (alk (ev e) v0) eqn:Q0; [|reflexivity]. exfalso. apply Nv, Csc. unfold in_force. rewrite Q0, orb_true_r. reflexivity. }
          assert (Eo0 : alk (eo e) v0 = None).
          { destruct (alk (eo e) v0) eqn:Q0; [|reflexivity]. exfalso. apply Nv, Csc. exact (obj_force _ _ Q0). }
          set (e2 := decl_obj e v0 i t').
          assert (Av : forall u, alk (ev e2) u = if Nat.eqb v0 u then None else alk (ev e) u) by (intro u; apply alook_adel, (proj1 Cnd)).
          assert (Ao : forall u, alk (eo e2) u = if Nat.eqb v0 u then Some i else alk (eo e) u) by (intro u; apply alook_aset).
          assert (Dc : decl e2 = decl e ++ [hidden_of e v0]) by reflexivity.
          assert (Fo2 : forall u, in_force e2 u = true -> In u sc \/ u = v0).
          { intros u Hu. destruct (Nat.eq_dec u v0) as [->|N]; [right; reflexivity|]. left. apply Csc.
            unfold in_force, in_decl in *. rewrite Dc, existsb_app in Hu. cbn [existsb hidden_of dn] in Hu.
            destruct (Nat.eqb_spec v0 u); [congruence|]. rewrite !orb_false_r, Av, Ao in Hu. destruct (Nat.eqb_spec v0 u); [congruence|]. exact Hu. }
          assert (Ho2 : forall u, holds e2 u -> u <> v0 /\ holds e u).
          { intros u (k & l & lam & fm & Hu). rewrite Av in Hu. destruct (Nat.eqb_spec v0 u); [discriminate|]. split; [congruence|exists k, l, lam, fm; exact Hu]. }
          assert (Cv : cov ws (HObj fr v0) (S p0) (be (blook ws b)) \/ existsb (kills_o v0) rest = true).
          { destruct (existsb (kills_o v0) rest) eqn:Kr; [right; reflexivity|left].
            assert (Eqb : fnblk (note_obj F w v0 b rest) = fnblk w /\ fblk (note_obj F w v0 b rest) = fblk w).
            { apply (note_obj_inv (fun x => fnblk x = fnblk w /\ fblk x = fblk w)); auto. }
            eapply cov_by with (c := mkC (HObj (ffid F) v0) (bs (blook w b)) (inl b) (Some (fpos w))).
            - apply (app_In _ (proj1 Fu)). cbn [s_leaf snd]. unfold note_obj. cbv zeta. rewrite Kr. destruct (gets_out rest); exact (in_or_app (fC w) [_] _ (or_intror (or_introl eq_refl))).
            - cbn [chid]. rewrite Fi. reflexivity.
            - cbn [clo]. assert (Bb : bs (blook ws b) = bs (blook (note_obj F w v0 b rest) b)).
              { apply (proj2 (proj2 Fu) b); [cbn [s_leaf snd]; rewrite (proj1 Eqb); exact Hb|left; reflexivity]. }
              unfold blook at 2 in Bb. rewrite (proj2 Eqb) in Bb. fold (blook w b) in Bb. lia.
            - reflexivity.
            - lia. }
          assert (Cv1 : covered ws (HObj fr v0) (S p0) = true).
          { destruct Cv as [Cv|Kr]; [apply Cv; lia|]. apply (Pk v0 t0 eq_refl Kr). lia. }
          split.
          + split.
            * split.
              { split; cbn [e2 decl_obj ev eo]; [apply adel_nd, (proj1 Cnd)|apply aset_nd, (proj2 Cnd)]. }
              split.
              { exists [hidden_of e v0]. split; [exact Dc|]. split.
                - constructor; [|constructor]. cbn [hidden_of dn dsv dso]. split; [left; reflexivity|split; assumption].
                - intros u Hu. destruct (Fo2 u Hu) as [I| ->]; [left; exact I|right; left; reflexivity]. }
              split.
              { intros u _ Hu. left. exact (proj2 (Ho2 u Hu)). }
              { intros u Iu. rewrite Ao. destruct (Nat.eqb_spec v0 u); [subst; contradiction|reflexivity]. }
            * split.
              { split.
                - intros u Hu. destruct (Fo2 u Hu) as [I| ->]; [left; exact I|right; left; reflexivity].
                - split.
                  + intros u Hu. apply Csc, holds_force. exact (proj2 (Ho2 u Hu)).
                  + intros u [<-|[]]. rewrite Dc. unfold names_. rewrite map_app. apply in_or_app. right. left. reflexivity. }
              split.
              { intros u _ _ Hu k Wy. unfold way_of in Wy. change (ewhy e2) with (ewhy e) in Wy. rewrite Cgo in Wy. injection Wy as <-.
                unfold lv. cbn [leaves_by transfers]. rewrite andb_false_r. reflexivity. }
              { intros u o Hu. rewrite Ao in Hu. destruct (Nat.eqb_spec v0 u) as [<-|N].
                - right. exists t0. split; [reflexivity|exact Cv].
                - left. split; [exact (Csc u (obj_force _ _ Hu))|exact Hu]. }
          + split; cbn [fst snd].
            * intros u o Hu. rewrite Ao in Hu. destruct (Nat.eqb_spec v0 u) as [<-|N].
              { left. exact Cv1. }
              { eapply obj_here; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|apply incl_note|lia|exact Hu]. }
            * intros u Hu. apply (proj2 Fre). cbn [snd]. exact (proj2 (Ho2 u Hu)).
        - assert (M : Mod e e1 (st_defs s)) by (destruct s; try discriminate So; exact Sh). clear Sh.
          assert (On : objn s = []) by (destruct s; try discriminate So; reflexivity).
          split.
          + apply spost_kept.
            * exact On.
            * exact (m_nd M Cnd).
            * exact (m_decl M).
            * intros v Hv. exact (Csc v (m_force M _ Hv)).
            * intros v _ Hv. exact (m_holds M Hv).
            * intros v _. rewrite (m_eo M). reflexivity.
            * intros v Iv Ndf Hv k Wy. destruct (stops s) eqn:St.
              { destruct s; try discriminate St; cbn [exec_s] in Ex.
                - unfold mbind in Ex. destruct (rdrets e 0 vs sg) as [[ye|] s1]; [|discriminate Ex]. unfold mret in Ex. injection Ex as <- _. discriminate Wy.
                - destruct (Nat.eqb _ never_lab); [discriminate Ex|]. unfold mret in Ex. injection Ex as <- _. injection Wy as <-. apply Nat.eqb_refl. }
              pose proof (@step_why _ Q f s e sg e1 sg1 Cs St Ex) as Yw. unfold way_of in Wy. rewrite Yw, Cgo in Wy. injection Wy as <-.
              assert (Tq : lv Q F v s None = negb (transfers Q F s v)) by (destruct s; try discriminate Cs; try discriminate St; reflexivity).
              rewrite Tq. destruct (transfers Q F s v) eqn:Xv; [|reflexivity]. exfalso. exact (Tr v Xv Ndf Hv).
          + split; cbn [fst snd].
            * intros v o Hv. rewrite (m_eo M) in Hv. eapply obj_here; [exact (@s_obj _ _ _ _ _ _ _ _ Sp)|apply incl_note|lia|exact Hv].
            * intros v Hv. assert (Iv : In v sc) by exact (Csc v (m_force M _ (holds_force Hv))).
              destruct (m_holds M Hv) as [A|A].
              { apply (@s_now _ _ _ _ _ _ _ _ Sp v Iv A). lia. }
              { apply (@s_defs _ _ _ _ _ _ _ _ Sp v Iv A). lia. } }
      destruct Sp1 as [Po1 Fr1]. split.
      - apply good_note; [constructor; [assumption|refine (@kframes_sub ws L _ K _ _ (S p0) (S p0) Kf (incl_note _ _ _ _ _) _ _ (S p0) _); lia]|exact G1].
      - intros e2 E. injection E as <-. exact Po1. }
    (* the compound statements *)
    unfold p in *.
    assert (Ks : (exists a a2, s = SIf a a2) \/ (exists l, s = SLoop l) \/ (exists l, s = SBlk l) \/ (exists n l, s = SLab n l)) by (destruct s; try discriminate Cs; eauto 7).
    destruct Ks as [(a & a2 & ->)|[(l & ->)|[(l & ->)|(n & l & ->)]]]; unfold w', WF in *; cbn [compound] in *.
    - (* SIf *)
      assert (Eif : WS d (SIf a a2) b F w =
                (fst (SUB d false a2 b (fst (SUB d false a b F w)) (snd (SUB d false a b F w))),
                 with_alt (Also (fpos w) (fpos (snd (SUB d false a b F w)))) (with_alt (Goto (pred (fpos (snd (SUB d false a b F w)))) (fpos (snd (SUB d false a2 b (fst (SUB d false a b F w)) (snd (SUB d false a b F w)))))) (snd (SUB d false a2 b (fst (SUB d false a b F w)) (snd (SUB d false a b F w))))))).
      { change (WS d (SIf a a2) b F w) with (let '(F1, w1) := SUB d false a b F w in
            let '(F2, w2) := SUB d false a2 b F1 w1 in (F2, with_alt (Also (fpos w) (fpos w1)) (with_alt (Goto (pred (fpos w1)) (fpos w2)) w2))).
        destruct (SUB d false a b F w) as [G1 v1]. cbn [fst snd]. destruct (SUB d false a2 b G1 v1). reflexivity. }
      rewrite Eif in *. clear Eif.
      destruct (sub_ext d false a b F w) as [Ea Ta]. destruct (SUB d false a b F w) as [F1 w1] eqn:Sa. cbn [fst snd] in *.
      destruct (sub_ext d false a2 b F1 w1) as [Eb Tb]. apply Fut_alt, Fut_alt in Fu.
      destruct (body_ok_if Bs) as [Boa Bob]. apply nolet_if in Ns as [Na Nb2].
      rewrite dnums_if in Cfr, Cu. destruct (nodup_split _ _ _ Cu) as (Ua & Ub & _).
      set (H := fpos (snd (SUB d false a2 b F1 w1))) in *.
      assert (H1 : fpos w1 = fpos w + nposl Q d a + 1) by (rewrite (ext_pos Ea); lia).
      assert (H2 : H = fpos w1 + nposl Q d a2 + 1) by (unfold H; rewrite (ext_pos Eb); lia).
      assert (Fu1 : Fut (b :: Os) w1 ws) by exact (Fut_ext Eb Fu).
      subst x. cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch0; [|split; [exact Gl|intros e1 E; discriminate E]].
      pose proof (@choose_hsame _ _ _ _ Ch0) as Hs0. pose proof (TyH_hsame Hs0 Ch) as Ch'.
      assert (Sa' : forall v, In v sc -> ~ In v (dnl a)) by (intros v Iv I; apply (Cfr v Iv); apply in_or_app; left; exact I).
      assert (Sb' : forall v, In v sc -> ~ In v (dnl a2)) by (intros v Iv I; apply (Cfr v Iv); apply in_or_app; right; exact I).
      assert (Cx0 : Ctx F O e sg0 sc (dnums (SIf a a2))).
      { rewrite dnums_if. constructor; auto. }
      assert (Kf0 : kframes ws L (S (fpos w)) H K) by exact Kf.
      destruct (Nat.eqb c 0).
      + pose proof (@block_stmt f LOf rest (SIf a a2) a false fr d K e g sg0 L F w b Os O sc H F w (fpos w) base
                      ltac:(lia) Fi Cx0 eq_refl eq_refl eq_refl Sp Kf0 Gl Ob Nb Hw (sameT_refl F) eq_refl Fn (le_n _) (le_n _) Boa Na Ua Sa'
                      ltac:(intros v I; rewrite dnums_if; apply in_or_app; left; exact I)
                      ltac:(intros v I; rewrite defs_if; apply in_or_app; left; exact I)) as Br.
        rewrite Sa in Br. cbn [snd] in Br.
        specialize (Br Fu1 ltac:(lia) ltac:(intros v k Ev; change (lvl Q F v a k || lvl Q F v a2 k = true); rewrite Ev; reflexivity)).
        cbv zeta in Br.
        change ((fix go (l : list stmt) (p1 base0 : nat) (e1 : env) (g1 : ghost) (sg1 : Sem.st) (L0 : ulog) {struct l} : res_ :=
                  match l with
                  | [] => (Some e1, sg1, g1, L0)
                  | s :: r => let (p2, L2) := uexec Q f p1 fr base0 d K s e1 g1 sg1 L0 in let (p3, g2) := p2 in let (o, sg2) := p3 in
                              match o with
                              | Some e2 => if retstop s e2 then (Some e2, sg2, g2, L2)
                                           else go r (p1 + TokenGhost.npos Q d s) (base0 + TokenGhost.nframes Q d s) e2 g2 sg2 L2
                              | None => (None, sg2, g2, L2) end
                  end) a (fpos w) base e g sg0 L) with (ugo f fr d K a (fpos w) base e g sg0 L).
        unfold blockend in Br. destruct (ugo f fr d K a (fpos w) base e g sg0 L) as [[[[e1|] sg1] g1] L1]; exact Br.
      + assert (N1' : fnf w1 = base + nframesl Q d a) by (rewrite (ext_nf Ea); lia).
        pose proof (@block_stmt f LOf rest (SIf a a2) a2 false fr d K e g sg0 L F w b Os O sc H F1 w1 (fpos w1) (fnf w1)
                      ltac:(lia) Fi Cx0 eq_refl eq_refl eq_refl Sp Kf0 Gl Ob Nb Hw Ta eq_refl eq_refl ltac:(lia) (ext_nb Ea) Bob Nb2 Ub Sb'
                      ltac:(intros v I; rewrite dnums_if; apply in_or_app; right; exact I)
                      ltac:(intros v I; rewrite defs_if; apply in_or_app; right; exact I)) as Br.
        specialize (Br Fu ltac:(unfold H; lia) ltac:(intros v k Ev; change (lvl Q F v a k || lvl Q F v a2 k = true); rewrite Ev; apply orb_true_r)).
        cbv zeta in Br.
        assert (Pq : fpos w + pl_ Q d a + 1 = fpos w1) by (change (pl_ Q d a) with (nposl Q d a); lia).
        assert (Bq : base + fl_ Q d a = fnf w1) by (change (fl_ Q d a) with (nframesl Q d a); lia).
        rewrite Pq, Bq.
        change ((fix go (l : list stmt) (p1 base0 : nat) (e1 : env) (g1 : ghost) (sg1 : Sem.st) (L0 : ulog) {struct l} : res_ :=
                  match l with
                  | [] => (Some e1, sg1, g1, L0)
                  | s :: r => let (p2, L2) := uexec Q f p1 fr base0 d K s e1 g1 sg1 L0 in let (p3, g2) := p2 in let (o, sg2) := p3 in
                              match o with
                              | Some e2 => if retstop s e2 then (Some e2, sg2, g2, L2)
                                           else go r (p1 + TokenGhost.npos Q d s) (base0 + TokenGhost.nframes Q d s) e2 g2 sg2 L2
                              | None => (None, sg2, g2, L2) end
                  end) a2 (fpos w1) (fnf w1) e g sg0 L) with (ugo f fr d K a2 (fpos w1) (fnf w1) e g sg0 L).
        unfold blockend in Br. destruct (ugo f fr d K a2 (fpos w1) (fnf w1) e g sg0 L) as [[[[e1|] sg1] g1] L1]; exact Br.
    - (* SLoop *)
      destruct (body_ok_loop Bs) as [Bl Bb]. apply nolet_loop in Ns as Nl0.
      assert (Elp : WS d (SLoop l) b F w = (fst (SUB d true l b F w), with_alt (Also (fpos w) (fpos (snd (SUB d true l b F w)))) (snd (SUB d true l b F w)))).
      { change (WS d (SLoop l) b F w) with (let '(F1, w1) := SUB d true l b F w in (F1, with_alt (Also (fpos w) (fpos w1)) w1)).
        destruct (SUB d true l b F w). reflexivity. }
      rewrite Elp in *. cbn [fst snd] in *.
      repeat match goal with
        | X : context [fpos (with_alt ?r ?u)] |- _ => change (fpos (with_alt r u)) with (fpos u) in X
        | |- context [fpos (with_alt ?r ?u)] => change (fpos (with_alt r u)) with (fpos u) end.
      set (H := fpos (snd (SUB d true l b F w))) in *. pose proof (Fut_alt Fu) as FuS.
      destruct (sub_ext d true l b F w) as [El _].
      assert (HE : H = fpos w + nposl Q d l + 1) by (unfold H; rewrite (ext_pos El); lia).
      assert (Cu' : NoDup (dnl l)) by (rewrite <- dnums_loop; exact Cu).
      assert (Fr' : forall v, In v sc -> ~ In v (dnl l)) by (intros v Iv; rewrite <- dnums_loop; exact (Cfr v Iv)).
      subst x. cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch0; [|split; [exact Gl|intros e1 E; discriminate E]].
      pose proof (@choose_hsame _ _ _ _ Ch0) as Hs0. pose proof (TyH_hsame Hs0 Ch) as Ch'.
      destruct (Nat.eqb c 1).
      2:{ split; [exact Gl|]. intros e1 E. cbn [fst] in E. injection E as <-. apply spost_kept; auto.
          intros v _ _ _ k Wy. unfold way_of in Wy. rewrite Cgo in Wy. injection Wy as <-. reflexivity. }
      assert (Run : forall y, y = uexec Q f (fpos w) fr base d K (SBlk l) e g sg0 L ->
                goodL ws (snd y) /\ forall e1, fst (fst (fst y)) = Some e1 -> SPost F sc rest (SLoop l) b fr (fpos w) e e1).
      { intros y ->. destruct f as [|f'].
        - cbn [uexec snd fst]. split; [exact Gl|intros e1 E; discriminate E].
        - assert (IHf' : StmtOk f') by (apply IH; lia).
          assert (Cx0 : Ctx F O e sg0 sc (dnums (SLoop l))) by (constructor; auto).
          pose proof (@block_stmt f' (list_ok IHf') rest (SLoop l) l true fr d K e g sg0 L F w b Os O sc H F w (fpos w) base
                        ltac:(lia) Fi Cx0 eq_refl eq_refl eq_refl Sp Kf Gl Ob Nb Hw (sameT_refl F) eq_refl Fn (le_n _) (le_n _) Bl Nl0 Cu' Fr'
                        ltac:(intros v I; rewrite dnums_loop; exact I)
                        ltac:(intros v I; rewrite defs_loop; exact I) FuS (le_n _)
                        ltac:(intros v k Ev; destruct k; [exact Ev|reflexivity])) as Br.
          rewrite uexec_blk. exact Br. }
      specialize (Run _ eq_refl). pose proof (@uexec_grows f (fpos w) fr base d K (SBlk l) e g sg0 L) as GrL.
      destruct (uexec Q f (fpos w) fr base d K (SBlk l) e g sg0 L) as [[[ro sg1] g1] L1] eqn:U. cbn [fst snd] in Run, GrL.
      destruct Run as [G1 R1]. destruct ro as [e1|]; [|split; [exact G1|intros e2 E; discriminate E]].
      pose proof (R1 e1 eq_refl) as P1.
      destruct (retstop (SBlk l) e1) eqn:Rs1; [split; [exact G1|intros e2 E; cbn [fst] in E; injection E as <-; exact P1]|].
      pose proof (going _ _ Rs1) as Go1.
      destruct P1 as (Po1 & (Nw1 & Nw2 & _) & _ & Ob1).
      pose proof Po1 as (N1 & _ & H1 & O1).
      assert (Cx1 : forall v, in_force e1 v = true -> In v sc).
      { intros v Hv. destruct (Nw1 v Hv) as [I|[]]. exact I. }
      destruct (@run_typed f (fpos w) fr base d K (SBlk l) e g sg0 L _ _ O e1 Bb Ct Ch') as (O1' & Ty1 & Th1).
      { rewrite U. reflexivity. }
      rewrite U in Th1. cbn [fst snd] in Th1.
      assert (V1 : forall v, holds e1 v -> cov ws (HVar fr v) (S (fpos w)) H).
      { intros v Hv. assert (Iv : In v sc) by exact (Cx1 v (holds_force Hv)). destruct (H1 v Iv Hv) as [A|A].
        - exact (@s_keep _ _ _ _ _ _ _ _ Sp v Iv A (ltac:(cbn [transfers]; apply andb_false_r))).
        - exact (@s_defs _ _ _ _ _ _ _ _ Sp v Iv A). }
      assert (V2 : obj_ok L1 fr e1 (S (fpos w)) H).
      { intros v o Hv. assert (Iv : In v sc) by exact (Cx1 v (obj_force _ _ Hv)). rewrite (O1 v Iv) in Hv.
        destruct (@s_obj _ _ _ _ _ _ _ _ Sp v _ Hv) as [C|C]; [left; exact C|right; exact (gone_le C GrL (le_n _))]. }
      assert (HS : S (fpos w) <= H) by lia.
      set (L2 := note g1 (S (fpos w)) (Some (S (fpos w), fpos w + pl_ Q d l)) ((fr, e1) :: K) L1).
      assert (G2 : goodL ws L2).
      { apply good_note; [|exact G1]. constructor; [|refine (@kframes_sub ws L _ K _ _ (S (fpos w)) (S (fpos w)) Kf GrL _ _ (S (fpos w)) _); lia]. split; cbn [fst snd].
        - intros v o Hv. eapply obj_here; [exact V2|apply incl_refl|lia|exact Hv].
        - intros v Hv. apply (V1 v Hv). lia. }
      assert (Sp1 : SPre F fr sc (SLoop l) e1 L2 (fpos w) H).
      { constructor.
        - intros v _ Hv. eapply cov_sub; [exact (V1 v Hv)|lia|lia].
        - intros v _ Hv _. exact (V1 v Hv).
        - intros v Iv Dv. exact (@s_defs _ _ _ _ _ _ _ _ Sp v Iv Dv).
        - eapply obj_sub; [exact V2|apply incl_note|lia|lia]. }
      assert (Cx2 : Ctx F O1' e1 sg1 sc (dnums (SLoop l))) by (constructor; auto).
      pose proof (IHf (SLoop l) rest fr base d K e1 g1 sg1 L2 F w b Os O1' sc ltac:(lia) Nd Fi Fn Cx2 Bs) as St.
      assert (Ns' : nolet (SLoop l)) by (apply nolet_loop; exact Nl0).
      specialize (St Ns' Ob Nb). cbv zeta in St. unfold WF in St. cbn [compound] in St.
      rewrite Elp in St. cbn [fst snd] in St. match type of St with context [fpos (with_alt ?r ?u)] => change (fpos (with_alt r u)) with (fpos u) in St end. fold H in St.
      specialize (St Hw Fu Bsb Beb Sp1 (@kframes_sub ws L _ K _ _ _ _ Kf (incl_tran GrL (incl_note _ _ _ _ _)) (le_n _) (le_n _)) G2 ltac:(intros; discriminate)). destruct St as [G3 R3]. split; [exact G3|]. intros e2 E.
      destruct (R3 e2 E) as (Po2 & Nw & Em2 & Ob2). split.
      { exact (Post_seq Po1 Po2). }
      split; [exact Nw|]. split; [exact Em2|].
      intros v o Hv. destruct (Ob2 v o Hv) as [[Iv A]|X]; [left|right; exact X]. split; [exact Iv|]. rewrite <- (O1 v Iv). exact A.
    - (* SBlk *)
      pose proof (body_ok_blk Bs) as Bl. apply nolet_blk in Ns as Nl0.
      set (H := fpos (snd (WS d (SBlk l) b F w))) in *.
      change (WS d (SBlk l) b F w) with (SUB d false l b F w) in *.
      assert (Cu' : NoDup (dnl l)) by (rewrite <- dnums_blk; exact Cu).
      assert (Fr' : forall v, In v sc -> ~ In v (dnl l)) by (intros v Iv; rewrite <- dnums_blk; exact (Cfr v Iv)).
      assert (Cx0 : Ctx F O e sg sc (dnums (SBlk l))) by (constructor; auto).
      pose proof (@block_stmt f LOf rest (SBlk l) l false fr d K e g sg L F w b Os O sc H F w (fpos w) base
                    ltac:(lia) Fi Cx0 eq_refl eq_refl eq_refl Sp Kf Gl Ob Nb Hw (sameT_refl F) eq_refl Fn (le_n _) (le_n _) Bl Nl0 Cu' Fr'
                    ltac:(intros v I; rewrite dnums_blk; exact I)
                    ltac:(intros v I; rewrite defs_blk; exact I) Fu (le_n _)
                    ltac:(intros v k Ev; exact Ev)) as Br.
      subst x. rewrite uexec_blk. exact Br.
    - (* SLab: the block, and the exits of its label go no further *)
      assert (Al : exists al, WS d (SLab n l) b F w = (fst (WS d (SBlk l) b F w), with_alt al (snd (WS d (SBlk l) b F w)))).
      { change (WS d (SLab n l) b F w) with
          (let '(F1,w1) := WS d (SBlk l) b F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some n) (fpos w1)) w1)).
        destruct (WS d (SBlk l) b F w) as [F1 w1]. eexists. reflexivity. }
      destruct Al as (al & Al). rewrite Al in *. clear Al. cbn [fst snd] in *.
      assert (Sp0 : SPre F fr sc (SBlk l) e L (fpos w) (fpos (snd (WS d (SBlk l) b F w)))) by (destruct Sp; constructor; assumption).
      assert (Cx0 : Ctx F O e sg sc (dnums (SBlk l))) by (constructor; auto).
      pose proof (IHf (SBlk l) rest fr base d K e g sg L F w b Os O sc ltac:(lia) ltac:(intros; discriminate) Fi Fn Cx0 (body_ok_lab Bs) Ns Ob Nb) as St.
      cbv zeta in St. unfold WF in St. cbn [compound] in St. specialize (St Hw (Fut_alt Fu) Bsb Beb Sp0 Kf Gl ltac:(intros; discriminate)).
      subst x. cbn [uexec]. destruct (uexec Q f (fpos w) fr base d K (SBlk l) e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *;
        destruct St as [G1 R1]; (split; [exact G1|]); intros e2 E; [|discriminate E]. injection E as <-.
      destruct (R1 e1 eq_refl) as (Po1 & Nw1 & Em1 & Ob1). split; [exact Po1|]. split; [exact Nw1|]. split.
      + intros v Iv Ndf Hv k Wy. rewrite at_label_way in Wy. specialize (Em1 v Iv Ndf Hv). unfold lv in *. rewrite by_lab.
        destruct (way_of e1) as [[m|]|]; [|injection Wy as <-; rewrite <- by_blk, (Em1 None eq_refl); reflexivity|discriminate Wy].
        specialize (Em1 (Some m) eq_refl). rewrite by_blk in Em1. destruct (Nat.eqb m n) eqn:Mn; injection Wy as <-.
        * apply Nat.eqb_eq in Mn. subst m. rewrite Em1. apply orb_true_r.
        * rewrite Mn, Em1. reflexivity.
      + intros v o Hv. destruct (Ob1 v o Hv) as [X|(t & X & _)]; [left; exact X|discriminate X].
  Qed.
End W.

(* ====================================================================================================================================
   the run of a programme against the facts of its unfolded root
   ==================================================================================================================================== *)
Theorem run_covered : forall P entry m fuel chs,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  goodL (facts_u (res_prog P) no_dtor fuel m) (snd (urun (res_prog P) entry fuel chs)).
Proof.
  intros P entry m fuel chs W Fm. change (res_prog P) with (map resolve_fn P) in *. set (Q := map resolve_fn P) in *.
  unfold urun. rewrite Fm. destruct fuel as [|f]; [constructor|].
  pose proof (@wf_prog_ok _ P entry W) as Po. fold Q in Po.
  assert (Qst : forall n h, find_fn Q n = Some h -> Stat h) by (intros n h; apply (@find_resolved P)).
  destruct (@root_typed _ P entry m W Fm) as (Ty & Bo & Pm). fold Q in Ty, Bo.
  set (ws := facts_u Q no_dtor (S f) m).
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (F0 := new_fr Q m 0 (Some HRet) [fname m] (0,0)).
  destruct (WL Q (S f) (body m) 0 [] F0 w0) as [F2 w2] eqn:Wq.
  assert (W2 : snd (WL Q (S f) (body m) 0 [] F0 w0) = w2) by (rewrite Wq; reflexivity).
  pose (w3 := w2).
  assert (Ws : ws = close_blk 0 w3).
  { unfold ws, facts_u. cbv zeta. fold w0. fold F0. unfold declare_params at 1. rewrite Pm. cbn [fold_left filter map].
    change (walk_body Q no_dtor (call_u Q no_dtor (S f)) (body m) 0 [] F0 w0) with (WL Q (S f) (body m) 0 [] F0 w0). rewrite Wq. reflexivity. }
  pose proof (@wl_ext Q (S f) (body m) 0 [] F0 w0) as [_ E2]. rewrite W2 in E2.
  assert (E3 : WalkCounters.ext 0 0 w2 w3) by apply WalkCounters.ext_refl.
  assert (H3 : fpos w3 = fpos w2) by (rewrite (ext_pos E3); lia).
  assert (B0 : 0 < fnblk w0) by (cbn; lia).
  assert (B3 : 0 < fnblk w3) by (pose proof (ext_nb E2); pose proof (ext_nb E3); lia).
  assert (R : Fut [] (close_blk 0 w3) ws).
  { rewrite Ws. split; [apply app_refl|]. split; [split; [lia|apply incl_refl]|]. intros i _. split; [intros []|reflexivity]. }
  destruct (@Fut_close [] 0 w3 ws B3 (fun x => x) R) as (Fu3 & Be3 & Bs3).
  assert (Fu2 : Fut [0] w2 ws) by exact (Fut_ext E3 Fu3).
  assert (Bs0 : bs (blook ws 0) = 1).
  { rewrite Bs3, (ext_B E3) by (pose proof (ext_nb E2); pose proof (ext_nb E3); lia). rewrite (ext_B E2 B0). reflexivity. }
  assert (LO : ListOk Q ws f) by (apply (@list_ok Q Po), (@stmt_ok Q Po Qst)).
  assert (En : env_for Q m = mkEnv [] [] [] None (frame_ti Q m) (ret m)) by (unfold env_for; rewrite Pm; reflexivity).
  assert (Cx : Ctx F0 (init_oty_n (snum_prog Q)) (env_for Q m) (init_stn (snum_prog Q) chs) [] (dnl (body m))).
  { constructor.
    - exact Ty.
    - apply TyH_init.
    - rewrite En. split; constructor.
    - intros v Hv. rewrite En in Hv. discriminate Hv.
    - intros v [].
    - exact (st_nd (Qst _ _ Fm)).
    - rewrite En. reflexivity. }
  specialize (LO (body m) 0 0 (S f) [] (env_for Q m) (groot m) (init_stn (snum_prog Q) chs) [] F0 w0 0 [] (init_oty_n (snum_prog Q)) [] []
                 ltac:(lia) eq_refl eq_refl Cx (body_ok_blk Bo) (st_nolet (Qst _ _ Fm))).
  cbv zeta in LO. rewrite W2 in LO.
  specialize (LO ltac:(constructor; [exact B0|constructor]) ltac:(constructor; [intros []|constructor]) ltac:(cbn; lia) Fu2
                 ltac:(rewrite Bs0; cbn; lia) ltac:(lia)).
  change (fpos w0) with 1 in LO.
  assert (Ok : obj_okl ws [] F0 0 (body m) 0 (env_for Q m) 2 (fpos w2)). { intros v o Hv. rewrite En in Hv. discriminate Hv. }
  assert (Kf : kframes ws [] 2 (fpos w2) []) by (intros q _; constructor).
  specialize (LO ltac:(intros v []) Ok Kf ltac:(constructor)). destruct LO as [G Rr].
  rewrite (@uexec_blk Q). unfold blockend.
  destruct (ugo Q f 0 (S f) [] (body m) 1 0 (env_for Q m) (groot m) (init_stn (snum_prog Q) chs) []) as [[[[e1|] sg1] g1] L1] eqn:U; cbn [fst snd] in *;
    [|exact G].
  destruct (Rr e1 eq_refl) as [(N1 & (ds & D1 & D2 & D3) & _ & _) _].
  destruct (kill_decl e1 (length (decl (env_for Q m))) sg1) as [[e2|] sg2] eqn:Kd; cbn [fst snd]; [|exact G].
  assert (Dc : forall v, in_decl (env_for Q m) v = true -> In v []). { intros v Hv. rewrite En in Hv. discriminate Hv. }
  destruct (@kill_post (env_for Q m) e1 sg1 e2 sg2 ds [] (dnl (body m)) N1 D1 D2 D3 (fun v (I:In v []) => match I with end) Dc Kd)
    as (Force & _ & _ & _ & _ & _).
  apply good_note; [|exact G]. constructor; [|constructor]. split; cbn [fst snd].
  - intros v o Hv. exfalso. apply (Force v). unfold in_force. rewrite Hv. apply orb_true_r.
  - intros v Hv. exfalso. apply (Force v). exact (holds_force Hv).
Qed.
End WithTable.

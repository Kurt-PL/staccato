(** LockstepBase.v -- the lockstep: every boundary of a run satisfies [Rel].  Here: the books are the states of the trace; how the table and the holders
    go through events; the movement ([move_sim]: copy, transfer, decay), which is the core of [SCopy], [SStore], [SGst], [SRet], arguments and
    results. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Trace TraceProof TraceSem SimInv CoreInv PlaceLemma FrameWalk RunKinds RunWalk GhostTraceRel.
From Staccato Require OriginGhost.
Set Implicit Arguments.
From Staccato Require OriginInv.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ====================== the statement ====================== *)
(** the holders that a statement does not touch (the variables and the result of the suspended frames): their cells keep their tokens *)
Definition Kept (tr:trace) (gh:OriginGhost.ghost) (K:list (Trace.place * nat)) : Prop := forall q k, In (q,k) K -> holds tr gh q (Some k).
(** such a place is a binding cell or result slot older than now and not of the running frame *)
Definition Away (g:TraceSem.ghost) (K:list (Trace.place * nat)) : Prop :=
  forall q k, In (q,k) K -> exists c, q = (vobj c, []) /\ c < nv g /\ ~ In c (objs g) /\ c < rslot g.
(** the result slot of the running frame: one object for each leaf, allocated and no binding's *)
Definition Slots (g:TraceSem.ghost) (e:env) : Prop :=
  rslot g + RunWalk.nres e <= nv g /\ (forall c, rslot g <= c < rslot g + RunWalk.nres e -> ~ In c (objs g))
  /\ (forall ys, eret e = Some ys -> length ys <= RunWalk.nres e).
Lemma slots_lt : forall g e, Slots g e -> rslot g < nv g.
Proof. intros g e [L _]. unfold RunWalk.nres in L. lia. Qed.
Lemma slot_free : forall g e, Slots g e -> forall ys c, eret e = Some ys -> rslot g <= c < rslot g + length ys -> ~ In c (map snd (vm g)).
Proof. intros g e (_ & H & Ln) ys c E Rg I. specialize (Ln _ E). apply (H c); [lia|]. unfold objs. apply in_or_app. left. exact I. Qed.
Definition grel (tr:trace) (g:TraceSem.ghost) (gh:OriginGhost.ghost) (e:env) (sg:Sem.st) : Prop := Rel tr (vm g) (rslot g) gh e sg.

(** The statement is proved in [Lockstep.B1] (induction hypothesis: [LockstepRun.LS]).  It is about resolved programmes: for a programme in
    which a declaration hides a name the ghost does not give the hidden name its token back, and the relation fails at the end of the scope. *)

(* ====================== the books are the states of the trace ====================== *)
Lemma tst_book : forall b e, tst (book b e) = exec1 (tn b) e (tst b).
Proof. intros b []; reflexivity. Qed.
Lemma tst_books : forall tr, tst (books_of tr) = Trace.st tr (length tr).
Proof. induction tr as [|e tr IH] using rev_ind; [reflexivity|].
  rewrite books_snoc, tst_book, tn_books, IH, state_snoc. reflexivity. Qed.
(** every making has an origin in the books *)
Lemma torig_tok : forall tr t, tok tr t = true -> alook (torig (books_of tr)) t <> None.
Proof. induction tr as [|e tr IH] using rev_ind; intros t T; [destruct t; discriminate T|].
  pose proof (tok_lt _ _ T) as L. rewrite length_app in L. cbn in L.
  destruct (Nat.eq_dec t (length tr)) as [->|N].
  - unfold tok in T. rewrite nth_new in T. rewrite books_snoc.
    destruct e; try discriminate T; cbn [book torig alook]; rewrite tn_books, Nat.eqb_refl; discriminate.
  - rewrite torig_snoc by lia. apply IH. rewrite tok_app in T by lia. exact T. Qed.

(* ====================== the table and the holders through events ====================== *)
Lemma mks_app : forall l tr, exists more, mks (tr ++ l) = mks tr ++ more.
Proof. induction l as [|e l IH] using rev_ind; intro tr; [exists []; rewrite !app_nil_r; reflexivity|].
  destruct (IH tr) as (m & E). rewrite app_assoc, mks_snoc, E, <- app_assoc. eexists. reflexivity. Qed.
(** the old tokens of the table stay what they were *)
Definition Grows (tr:trace) (gh:OriginGhost.ghost) (tr':trace) (gh':OriginGhost.ghost) : Prop :=
  OriginGhost.gn gh <= OriginGhost.gn gh' /\ forall k, 1 <= k <= OriginGhost.gn gh -> mk tr' k = mk tr k.
Lemma grows_of : forall tr l gh gh', Tab tr gh -> OriginGhost.gn gh <= OriginGhost.gn gh' -> Grows tr gh (tr ++ l) gh'.
Proof. intros tr l gh gh' Tb L. split; [exact L|]. intros k Rk. destruct (mks_app l tr) as (m & E).
  unfold mk. rewrite E. apply app_nth1. rewrite (tb_n Tb). lia. Qed.
Lemma holds_grows : forall tr gh tr' gh' q t, Grows tr gh tr' gh' -> look (tmem tr') q = look (tmem tr) q ->
  holds tr gh q t -> holds tr' gh' q t.
Proof. intros tr gh tr' gh' q t [L M] E (k & -> & Rk & Lk). exists k. split; [reflexivity|]. split; [lia|]. rewrite E, M by exact Rk. exact Lk. Qed.
Lemma kept_grows : forall tr gh tr' gh' K, Grows tr gh tr' gh' -> (forall q k, In (q,k) K -> look (tmem tr') q = look (tmem tr) q) ->
  Kept tr gh K -> Kept tr' gh' K.
Proof. intros tr gh tr' gh' K G E H q k I. exact (holds_grows G (E _ _ I) (H _ _ I)). Qed.

(** two events that make nothing *)
Lemma tab_quiet2 : forall tr e1 e2 gh, not_making e1 = true -> not_making e2 = true -> Tab tr gh -> Tab (tr ++ [e1; e2]) gh.
Proof. intros. change [e1;e2] with ([e1] ++ [e2]). rewrite app_assoc.
  apply tab_quiet with gh; [assumption|split; reflexivity|]. apply tab_quiet with gh; [assumption|split; reflexivity|assumption]. Qed.

(** a locus of names only is read through nothing *)
Lemma eval_names : forall s sp p ds, names sp = true -> exists q, eval s sp p ds = Some (q, ds).
Proof. intros s. induction sp as [|[f|] r IH]; intros p ds N; cbn [eval]; [eauto| |discriminate N]. apply IH. exact N. Qed.

Lemma image_app : forall tr l gh w, Tab tr gh -> (forall j, w = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn gh) ->
  image (tr ++ l) w = image tr w.
Proof. intros tr l gh [o|j] Tb R; [reflexivity|]. specialize (R j eq_refl). unfold image.
  assert (Lj : 1 <= j <= length (mks tr)) by (rewrite (tb_n Tb); exact R).
  destruct (mks_app l tr) as (m & E). assert (M : mk (tr ++ l) j = mk tr j) by (unfold mk; rewrite E; apply app_nth1; lia).
  rewrite M. apply torig_app. apply mk_in, Lj. Qed.

(* ---------- the origins through events ---------- *)
Lemma wide_app : forall tr l t, t < length tr -> wide (tr ++ l) t = wide tr t.
Proof. intros. apply SimInv.wide_old. assumption. Qed.
Lemma osound_app : forall L tr l g g' w, Tab tr g -> OriginGhost.gn g <= OriginGhost.gn g' -> osound L tr g w -> osound L (tr ++ l) g' w.
Proof. intros L tr l g g' [o|j] Tb Le H; [exact H|]. destruct H as [R I]. split; [lia|].
  rewrite (@image_app tr l g (OriginGhost.OW j) Tb) by (intros k Q; injection Q as <-; exact R). rewrite I.
  destruct (grows_of l g' Tb Le) as [_ M]. rewrite M by exact R. reflexivity. Qed.
Lemma inL_app : forall L tr l t, t < length tr -> (inL L (tr ++ l) t <-> inL L tr t).
Proof. intros. unfold inL. rewrite SimInv.des_old by assumption. reflexivity. Qed.
(** the clauses of an old token stay *)
Lemma lit_app : forall L tr l g w t, Tab tr g -> t < length tr -> (forall j, w = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn g) ->
  lit_ok L tr w t -> lit_ok L (tr ++ l) w t.
Proof. intros L tr l g w t Tb Lt R (A & B & C). split; [|split].
  - rewrite (@image_app tr l g _ Tb R). exact A.
  - apply inL_app; assumption.
  - rewrite wide_app; assumption. Qed.
Lemma otok_old : forall L tr l g g' k T, Tab tr g -> OriginGhost.gn g <= OriginGhost.gn g' -> 1 <= k <= OriginGhost.gn g ->
  alook (OriginGhost.gt g) k = Some T ->
  osound L tr g (OriginGhost.torig T) \/ lit_ok L tr (OriginGhost.torig T) (mk tr k) ->
  osound L (tr ++ l) g' (OriginGhost.torig T) \/ lit_ok L (tr ++ l) (OriginGhost.torig T) (mk (tr ++ l) k).
Proof. intros L tr l g g' k T Tb Le Rk Lk O. destruct (@mk_in tr k) as [Lm _]; [rewrite (tb_n Tb); exact Rk|].
  destruct (grows_of l g' Tb Le) as [_ M]. rewrite (M k Rk).
  destruct O as [O|O]; [left; exact (@osound_app L tr l g g' _ Tb Le O)|right].
  apply (@lit_app L tr l g); auto. destruct (tb_tok Tb Rk) as (T' & Lt & En). assert (T' = T) by congruence. subst T'. exact (e_w En). Qed.
Lemma otok_app : forall L tr l g g', Tab tr g -> OriginGhost.gn g' = OriginGhost.gn g -> OriginGhost.gt g' = OriginGhost.gt g -> Otok L tr g -> Otok L (tr ++ l) g'.
Proof. intros L tr l g g' Tb N T O k X Rk Lk. rewrite N in Rk. rewrite T in Lk.
  apply (@otok_old L tr l g g' k X Tb ltac:(lia) Rk Lk). exact (O k X Rk Lk). Qed.
(** one token more *)
Lemma otok_new : forall L tr e g g' i sig via_ x c w,
  Tab tr g -> OriginGhost.new_tok sig via_ x c w g = (g', i) -> Otok L tr g ->
  (osound L (tr ++ [e]) g' (w i) \/ lit_ok L (tr ++ [e]) (w i) (mk (tr ++ [e]) i)) ->
  Otok L (tr ++ [e]) g'.
Proof. intros L tr e g g' i sig via_ x c w Tb Nt O Wn k X Rk Lk.
  assert (Q : OriginGhost.gn g' = i /\ i = S (OriginGhost.gn g) /\ OriginGhost.gt g' = aset (OriginGhost.gt g) i (OriginGhost.mkTok sig (i :: flat_map (OriginGhost.anc_of g) via_) x c (w i))).
  { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. }
  destruct Q as (Gn & Ei & Gt). rewrite Gt, alook_aset_ in Lk. destruct (Nat.eqb_spec i k) as [<-|N].
  - injection Lk as <-. exact Wn.
  - assert (Rk' : 1 <= k <= OriginGhost.gn g) by lia.
    apply (@otok_old L tr [e] g g' k X Tb ltac:(lia) Rk' Lk). exact (O k X Rk' Lk). Qed.
(** the whole: the tokens' part given, the cells keep their origins or get sound ones *)
Theorem origs_keep : forall tr l g g' e e' s s',
  Tab tr g -> OriginGhost.gn g <= OriginGhost.gn g' -> Origs tr g e s -> Otok (litid s) (tr ++ l) g' ->
  (forall o ob q x y, alook (objt s') o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some y ->
     (OriginGhost.corig g' o q = OriginGhost.corig g o q /\ exists ob0, alook (objt s) o = Some ob0 /\ alive ob0 = true /\ plook (cells ob0) q = Some x)
     \/ osound (litid s) (tr ++ l) g' (OriginGhost.corig g' o q)) ->
  litid s' = litid s -> nid s <= nid s' -> (forall v oid, In (v,oid) (eo e') -> In (v,oid) (eo e)) ->
  Origs (tr ++ l) g' e' s'.
Proof. intros tr l g g' e e' s s' Tb Le [Ot Oc Ol Oe] Ot' Cells Li Ni Eo. constructor; rewrite ?Li.
  - exact Ot'.
  - intros o ob q x y Ho Al Hq M. destruct (Cells _ _ _ _ _ Ho Al Hq M) as [(C & ob0 & Ho0 & Al0 & Hq0)|S]; [|exact S].
    pose proof (Oc _ _ _ _ _ Ho0 Al0 Hq0 M) as So. rewrite C. exact (@osound_app _ tr l g g' _ Tb Le So).
  - lia.
  - intros v oid H. exact (Oe v oid (Eo _ _ H)). Qed.

(** ... the cells and their origins as they were *)
Lemma origs_same : forall tr l g g' e e' s s',
  Tab tr g -> OriginGhost.gn g <= OriginGhost.gn g' -> Origs tr g e s -> Otok (litid s) (tr ++ l) g' ->
  (forall o q, OriginGhost.corig g' o q = OriginGhost.corig g o q) ->
  objt s' = objt s -> litid s' = litid s -> nid s <= nid s' -> eo e' = eo e -> Origs (tr ++ l) g' e' s'.
Proof. intros tr l g g' e e' s s' Tb Le Og Ot Co Ob Li Ni Eo. apply (@origs_keep tr l g g' e e' s s' Tb Le Og Ot); auto.
  - intros o ob q x y Ho Al Hq _. left. split; [apply Co|]. rewrite Ob in Ho. eauto.
  - intros v oid H. rewrite Eo in H. exact H. Qed.

(* ====================== the movement ====================== *)
(** what the movement does to the memory: the destination gets [u], a transfer empties the source *)
Definition moved (tr tr':trace) (tr_:bool) (pa pb:Trace.place) (u:option nat) : Prop :=
  forall q, look (tmem tr') q = if pleqb pb q then u else if tr_ && pleqb pa q then None else look (tmem tr) q.
(** the marks: the destination is stored by the origin of the way to it *)
Definition marked (tr tr':trace) (b:locus) (pb:Trace.place) : Prop :=
  forall q, mlook (marks (books_of tr')) q = if pleqb pb q then Some (path_orig (books_of tr) b) else mlook (marks (books_of tr)) q.
(** the ghost changes in its tokens only *)
Definition tokonly (g g':OriginGhost.ghost) : Prop :=
  OriginGhost.gv g' = OriginGhost.gv g /\ OriginGhost.gc g' = OriginGhost.gc g /\ OriginGhost.gco g' = OriginGhost.gco g /\ OriginGhost.gr g' = OriginGhost.gr g /\
  OriginGhost.ga g' = OriginGhost.ga g /\ OriginGhost.gl g' = OriginGhost.gl g.

Lemma dec_kinds : forall sk tk, sk <> KR -> kind_to sk tk <> KR ->
  (OriginGhost.is_dec (Some sk) tk = false /\ kind_to sk tk = sk) \/
  (OriginGhost.is_dec (Some sk) tk = true /\ (kind_to sk tk = KM \/ kind_to sk tk = KS \/ kind_to sk tk = KN) /\ kind_to sk tk <> sk /\ kd_decays sk (kind_to sk tk) = true).
Proof. intros sk [[]|] N N'; destruct sk; cbn in *; try (exfalso; congruence); auto 6;
  right; repeat split; auto; discriminate. Qed.

Lemma move_ev_eq : forall a b sk tk, move_ev a b sk tk =
  match sk, kind_to sk tk with
  | KR, _ => [ERead a; EWrite b]
  | _, KR => [ERead a; EWrite b]
  | KX, KX => [EMove a b]
  | KM, KM => [ECopy a b]
  | KS, KS => [ECopy a b]
  | KN, KN => [EMove a b]
  | _, to => [EMake b (fst a, snd a ++ [Dr]) (tribe_of to)]
  end.
Proof. intros a b [] [[]|]; reflexivity. Qed.
Lemma mlook_cons : forall p o m q, mlook ((p,o)::m) q = if pleqb p q then Some o else mlook m q.
Proof. reflexivity. Qed.

Theorem move_sim : forall tr gh a b pa pb sk tk k sig c gh' t',
  Tab tr gh -> runs_at tr a pa -> runs_at tr b pb -> names (snd a) = true /\ on_own a = false -> sk <> KR -> kind_to sk tk <> KR ->
  holds tr gh pa (Some k) -> (kx sk = true -> forall u, look (tmem tr) pa = Some u -> wide tr u = true) ->
  OriginGhost.pass gh (Some k) (Some sk) tk sig c = (gh', t') ->
  let tr' := tr ++ move_ev a b sk tk in
  Tab tr' gh' /\ Grows tr gh tr' gh' /\ holds tr' gh' pb t' /\ tokonly gh gh' /\
  moved tr tr' (is_transfer sk tk) pa pb (option_map (mk tr') t') /\ marked tr tr' b pb /\
  (forall L, Otok L tr gh -> Otok L tr' gh').
Proof.
  intros tr gh a b pa pb sk tk k sig c gh' t' Tb Ra Rb [Na Oa] Ns Nk (k0 & Ek & Rk & Lk) Sx Ps tr'. injection Ek as <-.
  pose proof (runs_here _ _ _ Ra) as Ha. pose proof (runs_here _ _ _ Rb) as Hb. unfold here in Ha, Hb.
  unfold tmem in Lk.
  unfold OriginGhost.pass in Ps. destruct (@dec_kinds sk tk Ns Nk) as [[D Kt]|(D & Kt & Nq & Dy)]; rewrite D in Ps.
  - (* the same token: copy or transfer *)
    injection Ps as <- <-.
    assert (Ev : move_ev a b sk tk = [if kx sk then EMove a b else ECopy a b]).
    { rewrite move_ev_eq. destruct sk; rewrite ?Kt; try reflexivity; congruence. }
    assert (Tr : is_transfer sk tk = kx sk).
    { unfold is_transfer. destruct sk; rewrite ?Kt; reflexivity. }
    set (ev := if kx sk then EMove a b else ECopy a b) in *.
    assert (Et : tr' = tr ++ [ev]) by (unfold tr'; rewrite Ev; reflexivity).
    assert (Nm : not_making ev = true) by (unfold ev; destruct (kx sk); reflexivity).
    assert (Tb' : Tab tr' gh) by (rewrite Et; apply tab_quiet with gh; [exact Nm|split; reflexivity|exact Tb]).
    assert (G : Grows tr gh tr' gh) by (unfold tr'; apply grows_of; [exact Tb|lia]).
    assert (M : moved tr tr' (kx sk) pa pb (Some (mk tr k))).
    { intros q. unfold tmem. rewrite Et, state_snoc. unfold ev. destruct (kx sk); cbn [exec1 sm andb].
      - rewrite look_put, Ha, Hb, Lk, look_del. reflexivity.
      - rewrite look_put, Ha, Hb, Lk. reflexivity. }
    assert (Mk : marked tr tr' b pb).
    { intros q. rewrite Et, books_snoc.
      assert (X : marks (book (books_of tr) ev) = (plc (tst (books_of tr)) b, path_orig (books_of tr) b) :: marks (books_of tr))
        by (unfold ev; destruct (kx sk); reflexivity).
      rewrite X, mlook_cons, tst_books, Hb. reflexivity. }
    assert (Mm : mk tr' k = mk tr k) by (apply (proj2 G); exact Rk).
    split; [exact Tb'|]. split; [exact G|]. split.
    { exists k. split; [reflexivity|]. split; [exact Rk|]. rewrite M, pleqb_refl, Mm. reflexivity. }
    split; [repeat split|]. split; [|split; [exact Mk|]]. { rewrite Tr. cbn [option_map]. rewrite Mm. exact M. }
    intros L O. rewrite Et. apply (@otok_app L tr [ev] gh gh Tb eq_refl eq_refl O).
  - (* a decay: a new token made through the old one *)
    set (to := kind_to sk tk) in *.
    set (src := (fst a, snd a ++ [Dr])).
    set (ev := EMake b src (tribe_of to)).
    assert (Ev : move_ev a b sk tk = [ev]).
    { rewrite move_ev_eq. unfold ev. destruct sk; fold to; destruct to; try discriminate Dy; try reflexivity; congruence. }
    assert (Et : tr' = tr ++ [ev]) by (unfold tr'; rewrite Ev; reflexivity).
    assert (Tr : is_transfer sk tk = false).
    { clear -D. destruct sk, tk as [[]|]; try discriminate D; reflexivity. }
    destruct (OriginGhost.new_tok sig (OriginGhost.gtok gh (Some k)) (OriginGhost.xto tk) c (fun _ => OriginGhost.torig_of gh (Some k)) gh) as [gh1 i] eqn:Nt.
    injection Ps as <- <-.
    destruct (tb_tok Tb Rk) as (T & Lt & En).
    assert (To : OriginGhost.torig_of gh (Some k) = OriginGhost.torig T) by (unfold OriginGhost.torig_of; rewrite Lt; reflexivity).
    destruct (@eval_names (Trace.st tr (length tr)) (snd a) (fst a, []) [] Na) as (qa & Ea).
    assert (Qa : qa = pa). { rewrite <- Ha. unfold plc, evl. rewrite Ea. reflexivity. }
    subst qa.
    assert (Src : evl (Trace.st tr (length tr)) src = Some (des tr (mk tr k), [mk tr k])).
    { unfold evl, src. cbn [fst snd]. rewrite eval_app, Ea. cbn [eval]. rewrite Lk.
      rewrite dsm_des by exact (proj1 (mem_tok _ _ _ _ Lk)). reflexivity. }
    assert (Via : made (tr ++ [ev]) (length tr) = [mk tr k]).
    { unfold made, via, lc. rewrite nth_new. unfold ev. unfold src. rewrite before_deref, before_off by (rewrite <- Oa; destruct a; reflexivity). fold src. unfold derefs_l. rewrite st_app by lia. rewrite Src. reflexivity. }
    assert (Ow : image (tr ++ [ev]) (OriginGhost.torig_of gh (Some k)) = alook (torig (books_of (tr ++ [ev]))) (length tr)).
    { assert (Old : alook (torig (books_of tr)) (mk tr k) <> None) by (apply torig_tok; exact (proj2 (mem_tok _ _ _ _ Lk))).
      assert (New : alook (torig (books_of (tr ++ [ev]))) (length tr) = Some (path_orig (books_of tr) src)).
      { rewrite books_snoc. unfold ev. cbn [book torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
      assert (Po : Some (path_orig (books_of tr) src) = alook (torig (books_of tr)) (mk tr k)).
      { unfold path_orig. rewrite tst_books, Src. destruct (alook (torig (books_of tr)) (mk tr k)); [reflexivity|congruence]. }
      rewrite New, Po, To, <- (e_orig En). unfold image. destruct (OriginGhost.torig T) as [o|j] eqn:W; [reflexivity|].
      assert (Rj : 1 <= j <= OriginGhost.gn gh) by exact (e_w En W).
      rewrite mk_app by (rewrite (tb_n Tb); exact Rj). rewrite torig_snoc; [reflexivity|]. apply mk_in. rewrite (tb_n Tb). exact Rj. }
    assert (Xx : OriginGhost.xto tk = excl (tr ++ [ev]) (length tr)).
    { unfold excl. rewrite nth_new. unfold ev, to. clear -D. destruct sk, tk as [[]|]; try discriminate D; reflexivity. }
    destruct (tab_make ev Tb Nt) as (Tb' & Ei & Mi).
    + reflexivity.
    + exact Xx.
    + intros j [<-|[]]. exact Rk.
    + intros u I. rewrite Via in I. destruct I as [<-|[]]. exists k. split; [left; reflexivity|reflexivity].
    + exact Ow.
    + intros j W. assert (R : 1 <= j <= OriginGhost.gn gh). { apply (e_w En). rewrite <- To. exact W. } assert (i = S (OriginGhost.gn gh)) by (unfold OriginGhost.new_tok in Nt; congruence). lia.
    + rewrite <- Et in Tb', Mi.
      assert (Gn : OriginGhost.gn gh1 = i /\ tokonly gh gh1).
      { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. }
      destruct Gn as [Gn To'].
      assert (G : Grows tr gh tr' gh1) by (unfold tr'; apply grows_of; [exact Tb|lia]).
      assert (M : moved tr tr' false pa pb (Some (mk tr' i))).
      { intros q. unfold tmem. rewrite Mi, Et, state_snoc. unfold ev. cbn [exec1 sm andb]. rewrite look_put, Hb. reflexivity. }
      assert (Mk : marked tr tr' b pb).
      { intros q. rewrite Et, books_snoc. unfold ev. cbn [book marks]. rewrite mlook_cons, tst_books, Hb. reflexivity. }
      split; [exact Tb'|]. split; [exact G|]. split.
      { exists i. split; [reflexivity|]. split; [lia|]. rewrite M, pleqb_refl. reflexivity. }
      split; [exact To'|]. split; [rewrite Tr; exact M|]. split; [exact Mk|].
      intros L O. rewrite Et. pose proof (O k T Rk Lt) as Ok_.
      assert (Dn : des (tr ++ [ev]) (length tr) = des tr (mk tr k)).
      { rewrite des_new. unfold ev. cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. unfold plc. rewrite Src. reflexivity. }
      apply (otok_new ev Tb Nt O).
      destruct Ok_ as [So|(Im & Il & Sk)].
      * left. rewrite <- To in So. apply (@osound_app L tr [ev] gh gh1 _ Tb ltac:(destruct G; assumption) So).
      * right. rewrite <- Et, Mi, Et. split; [|split].
        -- rewrite To, (@image_app tr [ev] gh _ Tb (e_w En)). exact Im.
        -- unfold inL. rewrite Dn. exact Il.
        -- (* a `&mut` that is left after a decay comes from a `$` or a `&mut`, which permit stores *)
           destruct (wide (tr ++ [ev]) (length tr)) eqn:St; [|reflexivity]. exfalso.
           assert (Tm : tw (tribe_of to) = true). { unfold wide, excl, stor in St. rewrite nth_new in St. unfold ev in St. exact St. }
           assert (H : kx sk = true) by (clear -Tm Dy Nq; destruct sk, to; try discriminate Dy; try discriminate Tm; reflexivity).
           rewrite (Sx H _ Lk) in Sk. discriminate Sk.
Qed.

(* ====================== a statement that touches variables of the running frame only ====================== *)
Lemma vobj_odd : forall c, Nat.even (vobj c) = false.
Proof. intro c. unfold vobj. rewrite Nat.add_comm, Nat.even_add_mul_2. reflexivity. Qed.
Lemma vplace_inj : forall a b, (vobj a, @nil nat) = (vobj b, []) -> a = b.
Proof. intros a b H. injection H as H. unfold vobj in H. lia. Qed.

(** the variables [ws] (of the running frame) may change, in the environment, in the ghost and at their cells; nothing else does *)
Theorem rel_locals : forall ws tr l vm rs gh gh' e e' s s',
  Rel tr vm rs gh e s -> Tab (tr ++ l) gh' -> Grows tr gh (tr ++ l) gh' ->
  (forall q, (forall u c, In u ws -> alook vm u = Some c -> q <> (vobj c, [])) -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  (forall q, Nat.even (fst q) = true -> mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q) ->
  OriginGhost.gc gh' = OriginGhost.gc gh -> OriginGhost.gco gh' = OriginGhost.gco gh -> OriginGhost.gr gh' = OriginGhost.gr gh ->
  objt s' = objt s -> eret e' = eret e -> Origs (tr ++ l) gh' e' s' ->
  NoDup (map snd vm) -> NoDup (map fst vm) -> (forall ys c, eret e = Some ys -> rs <= c < rs + length ys -> ~ In c (map snd vm)) ->
  (forall u, ~ In u ws -> alook (ev e') u = alook (ev e) u /\ alook (OriginGhost.gv gh') u = alook (OriginGhost.gv gh) u) ->
  (forall u x y, In u ws -> alook (ev e') u = Some x -> OriginGhost.managedv x = Some y ->
     exists c, alook vm u = Some c /\ holds (tr ++ l) gh' (vobj c, []) (alook (OriginGhost.gv gh') u)) ->
  Rel (tr ++ l) vm rs gh' e' s'.
Proof.
  intros ws tr l vm rs gh gh' e e' s s' [Tb Rv Rc _ Rr] Tb' G Mem Mk Gc Gco Gr Ob Er Og Ns Nf Rs Same New. constructor.
  - exact Tb'.
  - intros u x y Hu M. destruct (in_dec Nat.eq_dec u ws) as [I|I]; [exact (New u x y I Hu M)|].
    destruct (Same u I) as [Ev Gv]. rewrite Ev in Hu. destruct (Rv _ _ _ Hu M) as (c & Vc & H).
    exists c. split; [exact Vc|]. rewrite Gv. apply (holds_grows G); [|exact H]. apply Mem.
    intros u' c' I' Vc' Q. apply vplace_inj in Q. subst c'. assert (u = u') by exact (snd_inj vm u u' c Nf Ns Vc Vc'). subst u'. contradiction.
  - intros o ob q x y Ho Al Hq M. rewrite Ob in Ho. destruct (Rc _ _ _ _ _ Ho Al Hq M) as (H & Im & Rg).
    assert (C : OriginGhost.corig gh' o q = OriginGhost.corig gh o q) by (unfold OriginGhost.corig; rewrite Gco; reflexivity).
    assert (Ct : OriginGhost.ctok gh' o q = OriginGhost.ctok gh o q) by (unfold OriginGhost.ctok, OriginGhost.cells_of; rewrite Gc; reflexivity).
    rewrite C, Ct. split; [|split].
    + apply (holds_grows G); [|exact H]. apply Mem. intros u c _ _ Q. injection Q as Q _. unfold oobj, vobj in Q. lia.
    + rewrite (@image_app tr l gh _ Tb Rg), Mk; [exact Im|]. cbn [fst]. unfold oobj. rewrite Nat.even_mul. reflexivity.
    + intros j Q. specialize (Rg j Q). destruct G. lia.
  - exact Og.
  - intros xs i x y Hx N M. rewrite Er in Hx. rewrite Gr. apply (holds_grows G); [|exact (Rr _ _ _ _ Hx N M)]. apply Mem.
    intros u c _ Vc Q. apply vplace_inj in Q. assert (L : i < length xs) by (apply nth_error_Some; congruence).
    apply (Rs xs c Hx); [lia|]. apply alook_some_in in Vc. apply in_map_iff. exists (u,c). auto. Qed.

(** ... and what the suspended frames hold stays *)
Lemma kept_locals : forall tr l g gh gh' K ws,
  Grows tr gh (tr ++ l) gh' ->
  (forall q, (forall u c, In u ws -> alook (vm g) u = Some c -> q <> (vobj c, [])) -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  Away g K -> Kept tr gh K -> Kept (tr ++ l) gh' K.
Proof. intros tr l g gh gh' K ws G Mem Aw Kp q k I. apply (holds_grows G); [|exact (Kp _ _ I)]. apply Mem.
  intros u c _ Vc Q. destruct (Aw _ _ I) as (c' & -> & _ & No & _). apply vplace_inj in Q. subst c'. apply No.
  unfold objs. apply in_or_app. left. apply alook_some_in in Vc. apply in_map_iff. exists (u,c). auto. Qed.

(* ====================== the atoms ====================== *)
Lemma w_objs_vm : forall g tr e sg O, Wk g tr e sg O -> NoDup (map snd (vm g)).
Proof. intros g tr e sg O W. exact (proj1 (nodup_app_l _ _ (w_objs _ _ _ _ _ _ W))). Qed.
(** what a `$` variable holds is exclusive (the trace's memory against the run's values: [Rep]) *)
Lemma var_stor : forall g tr e sg O w k l lam f cw, Wk g tr e sg O -> kx k = true -> alook (ev e) w = Some (VRef k l lam f) -> alook (vm g) w = Some cw ->
  forall u, look (tmem tr) (vobj cw, []) = Some u -> wide tr u = true.
Proof. intros g tr e sg O w k l lam f cw W Kx X V u L.
  assert (I : In (vp (vm g) w, VRef k l lam f) (h_frame e (vm g) ++ h_hidden (decl e) (vstack g) ++ h_cells sg ++ O))
    by (apply held_var; exact X).
  destruct (val_at _ _ _ _ _ _ (w_rep _ _ _ _ _ _ W _ I) ltac:(intros ->; discriminate Kx)) as (t & Lt & _ & Tr_ & _).
  assert (Q : vp (vm g) w = (vobj cw, [])) by (unfold vp, vplace, vc_; rewrite V; reflexivity).
  rewrite Q in Lt. unfold mem_of in Lt. unfold tmem in L. assert (t = u) by congruence. subst t.
  apply excl_wide. unfold tribe_ok in Tr_. destruct k; try discriminate Kx; apply andb_prop in Tr_ as [A _]; exact A. Qed.

(** an atom that keeps the frame: from [Rel] and [Kept] before, the same after, with the events [l] and the ghost [gstep] *)
Definition AtomSim (x:stmt) : Prop := forall P f fr R e s e' s' g gh tr O K,
  Wk g tr e s O -> Slots g e -> grel tr g gh e s -> Kept tr gh K -> Away g K ->
  (forall ts v, targets x = Some ts -> In v ts -> In v (map fst (vm g))) ->
  exec_s P (S f) x e s = (Some e', s') ->
  exists l, rev (evs (gtemps (nv g) (atom x e g s e' s'))) = tr ++ l /\
    Rel (tr ++ l) (vm g) (rslot g) (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.

Lemma gtemps_none : forall g l, evs (gtemps (nv g) (emit g l)) = evs (emit g l).
Proof. intros. unfold gtemps. change (nv (emit g l)) with (nv g). rewrite Nat.sub_diag. reflexivity. Qed.
Lemma ev_emit : forall g tr e s O l, Wk g tr e s O -> rev (evs (gtemps (nv g) (emit g l))) = tr ++ l.
Proof. intros g tr e s O l W. rewrite gtemps_none. exact (proj1 (books_emit g l tr (w_books _ _ _ _ _ _ W))). Qed.

(** one [EWrite] at a binding cell *)
Lemma write1 : forall tr gh c, Tab tr gh ->
  Tab (tr ++ [EWrite (vloc_ c)]) gh /\ Grows tr gh (tr ++ [EWrite (vloc_ c)]) gh /\
  (forall q, look (tmem (tr ++ [EWrite (vloc_ c)])) q = if pleqb (vobj c, []) q then None else look (tmem tr) q) /\
  (forall q, mlook (marks (books_of (tr ++ [EWrite (vloc_ c)]))) q = mlook (marks (books_of tr)) q).
Proof. intros tr gh c Tb. split; [apply tab_quiet with gh; [reflexivity|split; reflexivity|exact Tb]|].
  split; [apply grows_of; [exact Tb|lia]|]. split.
  - intro q. unfold tmem. rewrite state_snoc. cbn [exec1 sm]. rewrite look_del. reflexivity.
  - intro q. rewrite books_snoc. reflexivity. Qed.
Lemma pleqb_no : forall p q : Trace.place, q <> p -> pleqb p q = false.
Proof. intros p q N. apply pleqb_neq. congruence. Qed.

Theorem sim_SKill : forall v, AtomSim (SKill v).
Proof.
  intros v P f fr R e s e' s' g gh tr O K W Rn Rl Kp Aw Sub H. unfold grel in Rl.
  cbn [exec_s] in H. cbn [atom OriginGhost.gstep].
  destruct (alook (ev e) v) as [x|] eqn:Xv.
  2: { unfold mret in H. injection H as <- <-. exists []. rewrite app_nil_r. split.
       - unfold gtemps. rewrite Nat.sub_diag. exact (proj1 (w_books _ _ _ _ _ _ W)).
       - split.
         + assert (Q : Rel (tr ++ []) (vm g) (rslot g) (OriginGhost.setv v None gh) e s).
           { apply (@rel_locals [v] tr [] (vm g) (rslot g) gh (OriginGhost.setv v None gh) e e s s Rl); try reflexivity;
               try reflexivity.
             - rewrite app_nil_r. destruct (rl_tab Rl) as [A B]. constructor; [exact A|].
               intros k Rk. destruct (B k Rk) as (T & L & En). exists T. split; [exact L|]. destruct En. constructor; assumption.
             - rewrite app_nil_r. split; [apply le_n|reflexivity].
             - intros q _. rewrite app_nil_r. reflexivity.
             - intros q _. rewrite app_nil_r. reflexivity.
             - rewrite app_nil_r. destruct (rl_org Rl) as [Ot Oc Ol Oe]. constructor; assumption.
             - exact (w_objs_vm W).
             - exact (w_vm _ _ _ _ _ _ W).
             - exact (slot_free Rn).
             - intros u Nu. split; [reflexivity|]. rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u); [subst; exfalso; apply Nu; left; reflexivity|reflexivity].
             - intros u x y [<-|[]] Hu. rewrite Xv in Hu. discriminate Hu. }
           rewrite app_nil_r in Q. exact Q.
         + exact Kp. }
  destruct x as [|kx lx lamx fx].
  { (* uninitialized already: no event *)
    unfold mret in H. injection H as <- <-.
    exists []. split.
    { rewrite app_nil_r. unfold gtemps. rewrite Nat.sub_diag. exact (proj1 (w_books _ _ _ _ _ _ W)). }
    split.
    - apply (@rel_locals [v] tr [] (vm g) (rslot g) gh (OriginGhost.setv v None gh) e (env_set e v VDead) s s Rl); try reflexivity.
      + rewrite app_nil_r. destruct (rl_tab Rl) as [A B]. constructor; [exact A|]. intros k Rk. destruct (B k Rk) as (T & L & En). exists T. split; [exact L|]. destruct En. constructor; assumption.
      + rewrite app_nil_r. rewrite <- (app_nil_r tr) at 2. apply grows_of; [exact (rl_tab Rl)|apply le_n].
      + intros q _. rewrite app_nil_r. reflexivity.
      + intros. rewrite app_nil_r. reflexivity.
      + apply (@origs_same tr [] gh (OriginGhost.setv v None gh) e (env_set e v VDead) s s (rl_tab Rl) (le_n _) (rl_org Rl)); try reflexivity; try apply le_n.
        exact (@otok_app _ tr [] gh gh (rl_tab Rl) eq_refl eq_refl (og_tok (rl_org Rl))).
      + exact (w_objs_vm W).
      + exact (w_vm _ _ _ _ _ _ W).
      + exact (slot_free Rn).
      + intros u Nu. assert (Nv : v <> u) by (intros ->; apply Nu; left; reflexivity). split.
        * cbn [env_set ev]. rewrite alook_aset_. destruct (Nat.eqb_spec v u); [contradiction|reflexivity].
        * rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u); [contradiction|reflexivity].
      + intros u x0 y [<-|[]] Hu M. cbn [env_set ev] in Hu. rewrite alook_aset_, Nat.eqb_refl in Hu. injection Hu as <-. discriminate M.
    - apply (@kept_locals tr [] g gh (OriginGhost.setv v None gh) K [v]); [|intros q _; rewrite app_nil_r; reflexivity|exact Aw|exact Kp].
      rewrite app_nil_r. rewrite <- (app_nil_r tr) at 2. apply grows_of; [exact (rl_tab Rl)|apply le_n]. }
  assert (Iv : In v (map fst (vm g))). { apply (w_keys _ _ _ _ _ _ W). exact (key_alook _ _ _ Xv). }
  destruct (vc_in (vm g) v Iv) as [_ Vc]. set (c := vc_ (vm g) v) in *.
  change (vc g v) with c.
  unfold mret in H. injection H as <- <-.
  exists [EWrite (vloc_ c)]. destruct (write1 c (rl_tab Rl)) as (Tb' & G & Mem & Mk).
  assert (Mem' : forall q, (forall u c0, In u [v] -> alook (vm g) u = Some c0 -> q <> (vobj c0, [])) ->
                 look (tmem (tr ++ [EWrite (vloc_ c)])) q = look (tmem tr) q).
  { intros q N. rewrite Mem, pleqb_no; [reflexivity|]. apply (N v c); [left; reflexivity|exact Vc]. }
  split; [exact (ev_emit _ W)|]. split.
  - apply (@rel_locals [v] tr [EWrite (vloc_ c)] (vm g) (rslot g) gh (OriginGhost.setv v None gh) e (env_set e v VDead) s s Rl); try reflexivity.
    + destruct Tb' as [A B]. constructor; [exact A|]. intros k Rk. destruct (B k Rk) as (T & L & En). exists T. split; [exact L|]. destruct En. constructor; assumption.
    + exact G.
    + exact Mem'.
    + intros; apply Mk.
    + apply (@origs_same tr [EWrite (vloc_ c)] gh (OriginGhost.setv v None gh) e (env_set e v VDead) s s (rl_tab Rl) (le_n _) (rl_org Rl)); try reflexivity; try apply le_n.
      exact (@otok_app _ tr [EWrite (vloc_ c)] gh gh (rl_tab Rl) eq_refl eq_refl (og_tok (rl_org Rl))).
    + exact (w_objs_vm W).
    + exact (w_vm _ _ _ _ _ _ W).
    + exact (slot_free Rn).
    + intros u Nu. assert (Nv : v <> u) by (intros ->; apply Nu; left; reflexivity). split.
      * cbn [env_set ev]. rewrite alook_aset_. destruct (Nat.eqb_spec v u); [contradiction|reflexivity].
      * rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u); [contradiction|reflexivity].
    + intros u x0 y [<-|[]] Hu M. cbn [env_set ev] in Hu. rewrite alook_aset_, Nat.eqb_refl in Hu. injection Hu as <-. discriminate M.
  - apply (@kept_locals tr [EWrite (vloc_ c)] g gh (OriginGhost.setv v None gh) K [v]); auto. Qed.

Lemma conv_conv : forall tk x, conv tk (conv tk x) = conv tk x.
Proof. intros [[]|] [|[] l lam f]; reflexivity. Qed.
Lemma conv_managed_iff : forall tk sk l lam f y, OriginGhost.managedv (conv tk (VRef sk l lam f)) = Some y -> sk <> KR /\ kind_to sk tk <> KR.
Proof. intros [[]|] [] l lam f y H; cbn in *; try discriminate H; split; discriminate. Qed.
Lemma isX_transfer : forall tk sk l lam f, xfer tk (VRef sk l lam f) = is_transfer sk tk.
Proof. intros [[]|] [] l lam f; reflexivity. Qed.

(** a movement of a value that is, or becomes, unmanaged: a read and a write of no reference *)
Lemma raw_sim : forall tr gh a cv, Tab tr gh ->
  let tr' := tr ++ [ERead a; EWrite (vloc_ cv)] in
  Tab tr' gh /\ Grows tr gh tr' gh /\
  (forall q, look (tmem tr') q = if pleqb (vobj cv, []) q then None else look (tmem tr) q) /\
  (forall q, mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q).
Proof. intros tr gh a cv Tb tr'. assert (E : tr' = (tr ++ [ERead a]) ++ [EWrite (vloc_ cv)]) by (unfold tr'; rewrite <- app_assoc; reflexivity).
  split; [apply tab_quiet2; [reflexivity|reflexivity|exact Tb]|]. split; [apply grows_of; [exact Tb|lia]|]. split.
  - intro q. unfold tmem. rewrite E, state_snoc. cbn [exec1 sm]. rewrite look_del.
    change (sm (Trace.st (tr ++ [ERead a]) (length (tr ++ [ERead a])))) with (mem_of (tr ++ [ERead a])).
    rewrite mem_snoc. reflexivity.
  - intro q. rewrite E, !books_snoc. reflexivity. Qed.

(** what a movement between two variables of the running frame does, whatever the kinds *)
Lemma var_move_sim : forall tr gh cw cv sk tk l lam f sig c gh' t' (tw:option nat),
  Tab tr gh -> (sk <> KR -> holds tr gh (vobj cw, []) tw) ->
  (kx sk = true -> forall u, look (tmem tr) (vobj cw, []) = Some u -> wide tr u = true) ->
  OriginGhost.pass gh tw (Some sk) tk sig c = (gh', t') ->
  let tr' := tr ++ move_ev (vloc_ cw) (vloc_ cv) sk tk in
  Tab tr' gh' /\ Grows tr gh tr' gh' /\ tokonly gh gh' /\
  (forall q, q <> (vobj cv, []) -> (is_transfer sk tk = true -> q <> (vobj cw, [])) -> look (tmem tr') q = look (tmem tr) q) /\
  (forall q, Nat.even (fst q) = true -> mlook (marks (books_of tr')) q = mlook (marks (books_of tr)) q) /\
  (forall y, OriginGhost.managedv (conv tk (VRef sk l lam f)) = Some y -> holds tr' gh' (vobj cv, []) t') /\
  (forall L, Otok L tr gh -> Otok L tr' gh').
Proof.
  intros tr gh cw cv sk tk l lam f sig c gh' t' tw Tb Hw Sx Ps tr'.
  assert (Odd : forall q : Trace.place, Nat.even (fst q) = true -> pleqb (vobj cv, []) q = false).
  { intros q Ev. apply pleqb_no. intros ->. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate Ev. }
  assert (D : (sk <> KR /\ kind_to sk tk <> KR) \/ (sk = KR \/ kind_to sk tk = KR)).
  { destruct sk; [| | |right; left; reflexivity|]; destruct (kind_to _ tk) eqn:K; (left; split; discriminate) || (right; right; reflexivity). }
  destruct D as [[Ns Nk]|Raw].
  - destruct (Hw Ns) as (k & -> & Rk & Lk).
    destruct (@move_sim tr gh (vloc_ cw) (vloc_ cv) (vobj cw, []) (vobj cv, []) sk tk k sig c gh' t' Tb
                (runs_var tr cw) (runs_var tr cv) (conj eq_refl (on_own_nil _)) Ns Nk (ex_intro _ k (conj eq_refl (conj Rk Lk))) Sx Ps)
      as (Tb' & G & H & To & M & Mk & Ot).
    fold tr' in Tb', G, H, M, Mk, Ot. split; [exact Tb'|]. split; [exact G|]. split; [exact To|]. split; [|split; [|split]].
    4:{ exact Ot. }
    + intros q N1 N2. rewrite M, (pleqb_no N1). destruct (is_transfer sk tk) eqn:T; [|reflexivity].
      rewrite (pleqb_no (N2 eq_refl)). reflexivity.
    + intros q Ev. rewrite Mk, (Odd q Ev). reflexivity.
    + intros y _. exact H.
  - assert (Ev : move_ev (vloc_ cw) (vloc_ cv) sk tk = [ERead (vloc_ cw); EWrite (vloc_ cv)]).
    { rewrite move_ev_eq. destruct Raw as [->|Kr]; [reflexivity|]. destruct sk; try reflexivity; rewrite Kr; reflexivity. }
    assert (Nd : OriginGhost.is_dec (Some sk) tk = false).
    { destruct Raw as [->|Kr]; [destruct tk as [[]|]; reflexivity|].
      destruct sk, tk as [[]|]; cbn in Kr |- *; try reflexivity; discriminate Kr. }
    unfold OriginGhost.pass in Ps. rewrite Nd in Ps. injection Ps as <- <-.
    destruct (raw_sim (vloc_ cw) cv Tb) as (Tb' & G & M & Mk). unfold tr'. rewrite Ev.
    split; [exact Tb'|]. split; [exact G|]. split; [repeat split|]. split; [|split; [|split]].
    + intros q N1 _. rewrite M, (pleqb_no N1). reflexivity.
    + intros q _. apply Mk.
    + intros y H. apply conv_managed_iff in H as [A B]. destruct Raw as [R|R]; contradiction.
    + intros L O. apply (@otok_app L tr _ gh gh Tb eq_refl eq_refl O). Qed.

Theorem sim_SCopy : forall v w, AtomSim (SCopy v w).
Proof.
  intros v w P f fr R e s e' s' g gh tr O K W Rn Rl Kp Aw Sub H. unfold grel in Rl.
  pose proof (Sub [v; w] v eq_refl (or_introl eq_refl)) as Iv.
  pose proof (Sub [v; w] w eq_refl (or_intror (or_introl eq_refl))) as Iw.
  destruct (vc_in (vm g) v Iv) as [_ Vc]. destruct (vc_in (vm g) w Iw) as [_ Wc_].
  set (cv := vc_ (vm g) v) in *. set (cw := vc_ (vm g) w) in *.
  cbn [exec_s] in H. unfold mbind in H. destruct (rdt e w (vtk e v) s) as [[[x1 e1]|] s1] eqn:Rd; [|discriminate H]. cbn [fst snd] in H.
  unfold rdt in Rd. destruct (alook (ev e) w) as [x|] eqn:Xw; [|discriminate Rd].
  destruct x as [|sk l lam f0]; [discriminate Rd|]. unfold mbind, tick, add_use, mmod, mret in Rd. injection Rd as <- <- Es1.
  unfold define in H. destruct (in_force _ v) eqn:Fv; [|discriminate H]. unfold mret in H. injection H as He Es.
  set (tk := vtk e v) in *.
  assert (Tk1 : forall (b:bool) x0, vtk (if b then mkEnv7 (aset (ev e) w x0) (eo e) (decl e) (ewhy e) (eti e) (ert e) else e) v = tk)
    by (intros []; reflexivity).
  rewrite Tk1, conv_conv in He. clear Tk1.
  assert (Ob : objt s' = objt s) by (rewrite <- Es, <- Es1; reflexivity).
  cbn [atom OriginGhost.gstep].
  assert (Mv : mv_var e g w (vloc_ (vc g v)) (vtk e v) = move_ev (vloc_ cw) (vloc_ cv) sk tk).
  { unfold mv_var, vkd. rewrite Xw. reflexivity. }
  rewrite Mv. change (OriginGhost.vk e w) with (match alook (ev e) w with Some x => vkind x | None => None end). rewrite Xw. cbn [vkind]. fold tk.
  set (sig := Rule.V (HVar fr v) 0).
  destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) w) (Some sk) tk sig (clk s)) as [gh1 t] eqn:Ps.
  assert (Hw : sk <> KR -> holds tr gh (vobj cw, []) (alook (OriginGhost.gv gh) w)).
  { intro Ns. assert (M : OriginGhost.managedv (VRef sk l lam f0) = Some l) by (destruct sk; try reflexivity; congruence).
    destruct (rl_var Rl _ Xw M) as (c & Vc0 & Hd). assert (c = cw) by congruence. subst c. exact Hd. }
  assert (Sx : kx sk = true -> forall u, look (tmem tr) (vobj cw, []) = Some u -> wide tr u = true).
  { intro Kx. exact (@var_stor _ _ _ _ _ _ _ _ _ _ _ W Kx Xw Wc_). }
  destruct (@var_move_sim tr gh cw cv sk tk l lam f0 sig (clk s) gh1 t _ (rl_tab Rl) Hw Sx Ps) as (Tb' & G & To & Mem & Mk & New & Ot).
  assert (Li : litid s' = litid s /\ nid s' = nid s) by (rewrite <- Es, <- Es1; split; reflexivity). destruct Li as [Li Ni].
  destruct To as (Tgv & Tgc & Tgco & Tgr & _ & _).
  set (l0 := move_ev (vloc_ cw) (vloc_ cv) sk tk) in *.
  exists l0. split; [exact (ev_emit _ W)|].
  assert (Mem' : forall q, (forall u c0, In u [v; w] -> alook (vm g) u = Some c0 -> q <> (vobj c0, [])) ->
                 look (tmem (tr ++ l0)) q = look (tmem tr) q).
  { intros q N. apply Mem; [apply (N v cv); [left; reflexivity|exact Vc]|intros _; apply (N w cw); [right; left; reflexivity|exact Wc_]]. }
  assert (G' : Grows tr gh (tr ++ l0) (OriginGhost.setv v t gh1)) by exact G.
  split.
  2:{ apply (@kept_locals tr l0 g gh (OriginGhost.setv v t gh1) K [v; w]); auto. }
  apply (@rel_locals [v; w] tr l0 (vm g) (rslot g) gh (OriginGhost.setv v t gh1) e e' s s' Rl); auto.
  - destruct Tb' as [A B]. constructor; [exact A|]. intros k Rk. destruct (B k Rk) as (T & L & En). exists T. split; [exact L|]. destruct En. constructor; assumption.
  - rewrite <- He. match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - apply (@origs_same tr l0 gh (OriginGhost.setv v t gh1) e e' s s' (rl_tab Rl) (proj1 G) (rl_org Rl)); auto; try lia.
    + exact (Ot _ (og_tok (rl_org Rl))).
    + intros o q. unfold OriginGhost.corig. cbn [OriginGhost.setv OriginGhost.gco]. rewrite Tgco. reflexivity.
    + rewrite <- He. match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  - exact (w_objs_vm W).
  - exact (w_vm _ _ _ _ _ _ W).
  - exact (slot_free Rn).
  - intros u Nu. assert (Nv : v <> u) by (intros ->; apply Nu; left; reflexivity).
    assert (Nw : w <> u) by (intros ->; apply Nu; right; left; reflexivity). split.
    + rewrite <- He. cbn [env_set ev]. rewrite alook_aset_. destruct (Nat.eqb_spec v u); [contradiction|].
      match goal with |- context [if ?c then _ else _] => destruct c end; [|reflexivity]. cbn [ev]. rewrite alook_aset_. destruct (Nat.eqb_spec w u); [contradiction|reflexivity].
    + rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v u); [contradiction|]. cbn [OriginGhost.setv OriginGhost.gv]. rewrite <- Tgv. reflexivity.
  - intros u x y Iu Hu M. rewrite <- He in Hu. cbn [env_set ev] in Hu. rewrite alook_aset_ in Hu.
    destruct (Nat.eqb_spec v u) as [<-|Nv].
    + injection Hu as <-. exists cv. split; [exact Vc|]. destruct (New _ M) as (k & -> & Rk & Lk).
      exists k. rewrite OriginInv.alook_setv, Nat.eqb_refl. split; [reflexivity|]. split; [exact Rk|exact Lk].
    + destruct Iu as [Iu|[<-|[]]]; [contradiction|].
      match type of Hu with context [if ?c then _ else _] => change c with (is_transfer sk tk) in Hu end. destruct (is_transfer sk tk) eqn:T.
      * cbn [ev] in Hu. rewrite alook_aset_, Nat.eqb_refl in Hu. injection Hu as <-. discriminate M.
      * rewrite Xw in Hu. injection Hu as <-. exists cw. split; [exact Wc_|].
        assert (Ns : sk <> KR) by (intros ->; discriminate M).
        assert (Qw : alook (OriginGhost.gv (OriginGhost.setv v t gh1)) w = alook (OriginGhost.gv gh) w).
        { rewrite OriginInv.alook_setv. destruct (Nat.eqb_spec v w); [contradiction|]. rewrite Tgv. reflexivity. }
        rewrite Qw.
        apply (holds_grows G'); [|exact (Hw Ns)]. apply Mem; [|discriminate].
        intros Q. apply vplace_inj in Q. assert (cw = cv) by exact Q.
        apply Nv. apply (snd_inj (vm g) v w cv (w_vm _ _ _ _ _ _ W) (w_objs_vm W) Vc). congruence. Qed.
End WithTable.

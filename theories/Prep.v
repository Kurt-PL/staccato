(** Prep.v -- the programme as it is prepared for the walk of the rule, and safety through the preparation.  What cannot be reached is dropped
    from the bodies ([er]); a variable that is left uninitialized is let go by an [SKill] after its last mention in its list ([kills], by the
    analysis of [Kill]; a declaration leaves its binding uninitialized); and a list that falls through gets an empty block at its end ([pad]), so
    that the end of a scope comes after its last item.  The programme so prepared has the same traces ([tr_of_prep]), so it is enough that it be
    sound ([prep_safe]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem TraceExec Honest Prefix Ways Stops WayRun Resolve RunKinds LifetimeCover Statements Whole Kill.
From Staccato Require WalkCounters LifetimeCoverRun.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- the preparation ---------- *)
Definition tinfo_dec (a b:tinfo) : {a = b} + {a <> b}.
Proof. repeat decide equality. Defined.
(** a statement may finish at its end *)
Definition fall_s (s:stmt) : bool := leaves_by no_leaf s None.
(** what stands where nothing is reached: the declarations stay (the bindings keep their numbers), and a statement that gives a binding its
    type; the others become an empty block *)
Fixpoint er (P:prog) (s:stmt) (ti:tinfo) {struct s} : stmt :=
  let erl := fix erl (l:list stmt) (ti:tinfo) {struct l} : list stmt :=
    match l with [] => [] | x::r => er P x ti :: erl r (infer_s P x ti) end in
  match s with
  | SObj _ _ | SDecl _ _ => s
  | SIf a b => SIf (erl a ti) (erl b (infer_b P a ti))
  | SLoop b => SLoop (erl b ti)
  | SBlk b => SBlk (erl b ti)
  | SLab l b => SLab l (erl b ti)
  | _ => if tinfo_dec (infer_leaf P s ti) ti then SBlk [] else s end.
Fixpoint erl (P:prog) (l:list stmt) (ti:tinfo) : list stmt :=
  match l with [] => [] | x::r => er P x ti :: erl P r (infer_s P x ti) end.
Definition pad (l:list stmt) : list stmt := match l with [] => [] | _ => if forallb fall_s l then [SBlk []] else [] end.
(** the variables that are uninitialized where the item [x] falls through, [D] being those that are so before it ([Kill.dout]) *)
Definition declares (x:stmt) (v:nat) : bool := match x with SDecl w _ => Nat.eqb w v | _ => false end.
Definition dying (P:prog) (I:tinfo) (rt:option ty) (D:list nat) (x:stmt) : list nat :=
  filter (fun v => declares x v || negb (smem_ v (dnums x)) && match fst (dout P I rt v x (smem_ v D)) with Some true => true | _ => false end)
         (nodup Nat.eq_dec (map fst (vars I))).
(** ... and of those the ones that are let go behind [x], [r] being what follows it: [x] is the last item of the list that mentions them *)
Definition kills (P:prog) (I:tinfo) (rt:option ty) (D:list nat) (x:stmt) (r:list stmt) : list stmt :=
  map SKill (filter (fun v => mentions x v && negb (existsb (fun s => mentions s v) r)) (dying P I rt D x)).
Fixpoint prep_s (P:prog) (I:tinfo) (rt:option ty) (s:stmt) (ti:tinfo) {struct s} : stmt :=
  let cut := fix cut (D:list nat) (l:list stmt) (ti:tinfo) {struct l} : list stmt :=
    match l with [] => [] | x::r => prep_s P I rt x ti :: (if fall_s x then kills P I rt D x r ++ cut (dying P I rt D x) r (infer_s P x ti) else erl P r (infer_s P x ti)) end in
  match s with
  | SIf a b => SIf (cut [] a ti ++ pad a) (cut [] b (infer_b P a ti) ++ pad b)
  | SLoop b => SLoop (cut [] b ti ++ pad b)
  | SBlk b => SBlk (cut [] b ti ++ pad b)
  | SLab l b => SLab l (cut [] b ti ++ pad b)
  | _ => s end.
Fixpoint cut (P:prog) (I:tinfo) (rt:option ty) (D:list nat) (l:list stmt) (ti:tinfo) : list stmt :=
  match l with [] => [] | x::r => prep_s P I rt x ti :: (if fall_s x then kills P I rt D x r ++ cut P I rt (dying P I rt D x) r (infer_s P x ti) else erl P r (infer_s P x ti)) end.
Definition prep_l (P:prog) (I:tinfo) (rt:option ty) (l:list stmt) (ti:tinfo) := cut P I rt [] l ti ++ pad l.
Definition prep_fn (P:prog) (g:fn) : fn :=
  mkFn' (fname g) (params g) (ret g) (routes g) (prep_l P (infer P g) (ret g) (body g) (mkTI (params g) [] [])) (eroot g).

(** the names of functions that are declared or invoked *)
Fixpoint calls_max (s:stmt) : nat :=
  let go := fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (calls_max x) (go r) end in
  match s with SIf a b => Nat.max (go a) (go b) | SLoop b | SBlk b | SLab _ b => go b | SCall _ f _ => f | _ => 0 end.
Definition names_max (Q:prog) : nat := fold_right (fun g r => Nat.max (Nat.max (fname g) (fold_right (fun s r' => Nat.max (calls_max s) r') 0 (body g))) r) 0 Q.
(** a function that nothing invokes, which keeps the number of the static objects: its access stands behind an exit *)
Definition keeper (Q:prog) : fn :=
  mkFn' (S (names_max Q)) [] None None
        (SExit 0 :: match snum_prog Q with 0 => [] | S k => [SRead (PObj (stn k) [])] end) false.
Definition prep_res (Q:prog) : prog := map (prep_fn Q) Q ++ [keeper Q].
Definition prep (P:prog) : prog := prep_res (res_prog P).

(* ---------- the equations ---------- *)
Lemma fix_erl : forall P l ti, (fix erl (l:list stmt) (ti:tinfo) {struct l} : list stmt :=
    match l with [] => [] | x::r => er P x ti :: erl r (infer_s P x ti) end) l ti = erl P l ti.
Proof. induction l as [|x r IH]; intro ti; [reflexivity|]. cbn [erl]. rewrite IH. reflexivity. Qed.
Lemma fix_cut : forall P I rt l D ti, (fix cut (D:list nat) (l:list stmt) (ti:tinfo) {struct l} : list stmt :=
    match l with [] => [] | x::r => prep_s P I rt x ti :: (if fall_s x then kills P I rt D x r ++ cut (dying P I rt D x) r (infer_s P x ti) else erl P r (infer_s P x ti)) end) D l ti = cut P I rt D l ti.
Proof. induction l as [|x r IH]; intros D ti; [reflexivity|]. cbn [cut]. rewrite IH. reflexivity. Qed.
Lemma prep_if : forall P I rt a b ti, prep_s P I rt (SIf a b) ti = SIf (prep_l P I rt a ti) (prep_l P I rt b (infer_b P a ti)).
Proof. intros. unfold prep_l. rewrite <- !fix_cut. reflexivity. Qed.
Lemma prep_loop : forall P I rt b ti, prep_s P I rt (SLoop b) ti = SLoop (prep_l P I rt b ti).
Proof. intros. unfold prep_l. rewrite <- !fix_cut. reflexivity. Qed.
Lemma prep_blk : forall P I rt b ti, prep_s P I rt (SBlk b) ti = SBlk (prep_l P I rt b ti).
Proof. intros. unfold prep_l. rewrite <- !fix_cut. reflexivity. Qed.
Lemma prep_lab : forall P I rt n b ti, prep_s P I rt (SLab n b) ti = SLab n (prep_l P I rt b ti).
Proof. intros. unfold prep_l. rewrite <- !fix_cut. reflexivity. Qed.

(* ---------- the ghost without its snapshots ---------- *)
Definition unsn (b:books) : books := mkB (tst b) (tn b) (torig b) (marks b) (lm b) (wm b) (stk b) [].
Definition strip (g:ghost) : ghost := mkG (evs g) (vm g) (vstack g) (nv g) (rslot g) (unsn (bks g)).
Lemma unsn_book : forall b ev, unsn (book b ev) = book (unsn b) ev.
Proof. intros b ev. destruct b. destruct ev; try reflexivity; unfold book, unsn; cbn; repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. Qed.
Lemma unsn_books : forall l b, unsn (fold_left book l b) = fold_left book l (unsn b).
Proof. induction l as [|x r IH]; intro b; [reflexivity|]. cbn [fold_left]. rewrite IH, unsn_book. reflexivity. Qed.
Lemma s_emit : forall g l, emit (strip g) l = strip (emit g l).
Proof. intros. unfold emit, strip. cbn [evs vm vstack nv rslot bks]. rewrite unsn_books. reflexivity. Qed.
Lemma s_gset : forall g m st, gset (strip g) m st = strip (gset g m st). Proof. reflexivity. Qed.
Lemma s_add_w : forall g, add_w (strip g) = strip (add_w g). Proof. reflexivity. Qed.
Lemma s_add_lease : forall g i t, add_lease (strip g) i t = strip (add_lease g i t). Proof. reflexivity. Qed.
Lemma s_set_stk : forall g k, set_stk (strip g) k = strip (set_stk g k). Proof. reflexivity. Qed.
Lemma s_vc : forall g v, vc (strip g) v = vc g v. Proof. reflexivity. Qed.
Lemma s_snapshot : forall e sg g, strip (snapshot e sg g) = strip g. Proof. reflexivity. Qed.
Lemma s_tn : forall g, tn (bks (strip g)) = tn (bks g). Proof. reflexivity. Qed.
Lemma s_adopt : forall g q x p via, adopt (strip g) q x p via = strip (adopt g q x p via).
Proof. intros. unfold adopt. apply s_emit. Qed.
Lemma s_tload : forall g lc, tload (strip g) lc = (strip (fst (tload g lc)), snd (tload g lc)).
Proof. intros g lc. unfold tload. cbv zeta. change (tst (bks (strip g))) with (tst (bks g)). change (marks (bks (strip g))) with (marks (bks g)).
  change (path_orig (bks (strip g)) lc) with (path_orig (bks g) lc). change (evs (strip g)) with (evs g).
  destruct (evl (tst (bks g)) lc) as [[q z]|]; [|reflexivity]. destruct (look (sm (tst (bks g))) q) as [y|]; [|reflexivity].
  match goal with |- context [if ?c then (strip g, lc) else _] => destruct c end; [reflexivity|].
  match goal with |- context [if ?c && ?d then _ else _] => destruct (c && d) end.
  - cbn [fst snd]. rewrite s_adopt. reflexivity.
  - change (gfresh (strip g)) with (fst (gfresh g), strip (snd (gfresh g))). destruct (gfresh g) as [c g1]. cbn [fst snd].
    rewrite s_emit, s_adopt. reflexivity. Qed.
Lemma s_tres : forall pl e g sg, tres e (strip g) pl sg =
  (strip (fst (fst (fst (tres e g pl sg)))), snd (fst (fst (tres e g pl sg))), snd (fst (tres e g pl sg)), snd (tres e g pl sg)).
Proof. induction pl as [o p|v p|c IH p]; intros e g sg; [reflexivity|reflexivity|]. cbn [tres]. rewrite IH.
  destruct (tres e g c sg) as [[[g1 lc] r] s1]. cbn [fst snd]. destruct r as [[l orig]|]; [|reflexivity].
  destruct (cellv s1 l) as [[|k [o p0] lam fm]|]; try reflexivity. destruct k; try reflexivity; rewrite s_tload; destruct (tload g1 lc); reflexivity. Qed.
Lemma s_tplace : forall pl e g sg, tplace e (strip g) pl sg =
  (strip (fst (fst (fst (tplace e g pl sg)))), snd (fst (fst (tplace e g pl sg))), snd (fst (tplace e g pl sg)), snd (tplace e g pl sg)).
Proof. intros. unfold tplace. apply s_tres. Qed.
Lemma s_mv_var : forall e g w d tk, mv_var e (strip g) w d tk = mv_var e g w d tk. Proof. reflexivity. Qed.
Lemma s_def_new : forall g v k tk mk, def_new (strip g) v k tk mk = strip (def_new g v k tk mk).
Proof. intros. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try (rewrite s_vc; apply s_emit).
  change (gfresh (strip g)) with (fst (gfresh g), strip (snd (gfresh g))). destruct (gfresh g) as [c g1]. cbn [fst snd]. rewrite s_vc. apply s_emit. Qed.
Lemma s_load_ev : forall g lc v k tk, load_ev (strip g) lc v k tk = strip (load_ev g lc v k tk).
Proof. intros. unfold load_ev.
  assert (A : forall l, emit (strip g) l = strip (emit g l)) by (intro; apply s_emit).
  destruct k, tk as [[]|]; try (rewrite s_vc; apply A).
  change (gfresh (strip g)) with (fst (gfresh g), strip (snd (gfresh g))). destruct (gfresh g) as [c g1]. cbn [fst snd]. rewrite s_vc. apply s_emit. Qed.
Lemma s_ret_evs : forall vs e g i sg, ret_evs e (strip g) i vs sg = strip (ret_evs e g i vs sg).
Proof. induction vs as [|v r IH]; intros e g i sg; [reflexivity|]. cbn [ret_evs]. cbv zeta. change (rslot (strip g)) with (rslot g).
  rewrite s_mv_var, s_emit. destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] s1]; [apply IH|reflexivity]. Qed.
Lemma s_recv_evs : forall xs vals back e1 rs i, recv_evs (strip back) e1 rs i xs vals = strip (recv_evs back e1 rs i xs vals).
Proof. induction xs as [|x r IH]; intros [|v vals] back e1 rs i; try reflexivity. cbn [recv_evs]. destruct v; [apply IH|]. rewrite s_vc, s_emit. apply IH. Qed.
Lemma s_gfresh : forall g, gfresh (strip g) = (fst (gfresh g), strip (snd (gfresh g))). Proof. reflexivity. Qed.
Lemma s_atom : forall s e g sg e' sg', atom s e (strip g) sg e' sg' = strip (atom s e g sg e' sg').
Proof.
  intros s e g sg e' sg'. destruct s; cbn [atom]; cbv zeta;
  repeat first [ reflexivity
    | match goal with |- context [tplace ?e0 (strip ?g0) ?p0 ?s0] => rewrite (s_tplace p0 e0 g0 s0); destruct (tplace e0 g0 p0 s0) as [[[? ?] ?] ?]; cbn [fst snd] end
    | match goal with |- context [tload (strip ?g0) ?lc] => rewrite (s_tload g0 lc); destruct (tload g0 lc) as [? ?]; cbn [fst snd] end
    | progress rewrite ?s_vc, ?s_mv_var, ?s_tn, ?s_add_lease, ?s_emit, ?s_add_w, ?s_def_new, ?s_load_ev, ?s_ret_evs, ?s_gfresh
    | progress cbn [fst snd]
    | match goal with |- context [match ?x with _ => _ end] =>
        lazymatch x with context [strip] => fail | context [tplace] => fail | context [tload] => fail | _ => destruct x end end ].
Qed.
Lemma s_stuck : forall s e g sg, stuck_loci s e (strip g) sg = (strip (fst (stuck_loci s e g sg)), snd (stuck_loci s e g sg)).
Proof. intros. destruct s; cbn [stuck_loci]; try reflexivity; rewrite s_tplace; destruct (tplace e g p sg) as [[[g1 lc] r] s1]; reflexivity. Qed.
Lemma s_tstuck : forall s e g sg, tstuck s e (strip g) sg = strip (tstuck s e g sg).
Proof. intros. unfold tstuck. rewrite s_stuck. destruct (stuck_loci s e g sg) as [g1 l]. cbn [fst snd]. change (tstate (strip g1)) with (tstate g1). apply s_emit. Qed.
Lemma s_targs : forall l ps e g sg acc, targs l ps e (strip g) sg acc = (strip (fst (targs l ps e g sg acc)), snd (targs l ps e g sg acc)).
Proof. induction l as [|a r IH]; intros [|p q] e g sg acc; try reflexivity. cbn [targs]. cbv zeta.
  change (gfresh (strip g)) with (fst (gfresh g), strip (snd (gfresh g))). destruct (gfresh g) as [c g1]. cbn [fst snd].
  rewrite s_mv_var, s_emit. destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] s1]; [apply IH|reflexivity]. Qed.
Lemma s_gunbind : forall g v, gunbind (strip g) v = strip (gunbind g v).
Proof. intros. unfold gunbind. change (vstack (strip g)) with (vstack g). destruct (rev (vstack g)); reflexivity. Qed.
Lemma s_gkill : forall e n g, gkill e n (strip g) = strip (gkill e n g).
Proof. intros e n g. unfold gkill. generalize (rev (skipn n (decl e))). intro l. revert e g.
  induction l as [|d r IH]; intros e g; [reflexivity|]. cbn [fold_left].
  assert (A : forall i, emit (strip g) [EEnd i] = strip (emit g [EEnd i])) by (intro; apply s_emit).
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  replace (match alook (eo e) (dn d) with Some oid => emit (strip g) [EEnd (oobj oid)] | None => strip g end) with (strip g2)
    by (unfold g2; destruct (alook (eo e) (dn d)); [symmetry; apply A|reflexivity]).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  replace (match alook (vm (strip g2)) (dn d) with Some c => emit (strip g2) [EEnd (vobj c)] | None => strip g2 end) with (strip g3)
    by (unfold g3; change (vm (strip g2)) with (vm g2); destruct (alook (vm g2) (dn d)); [symmetry; apply s_emit|reflexivity]).
  rewrite s_gunbind. apply IH. Qed.
Lemma s_gtemps : forall n g, gtemps n (strip g) = strip (gtemps n g).
Proof. intros. unfold gtemps. apply s_emit. Qed.
(* ---------- the runs ---------- *)
Lemma s_bks : forall g g', strip g = strip g' -> unsn (bks g) = unsn (bks g').
Proof. intros g g' H. exact (f_equal bks H). Qed.
Lemma strip_set : forall ev m vs n rs b b' k, unsn b = unsn b' -> strip (set_stk (mkG ev m vs n rs b) k) = strip (set_stk (mkG ev m vs n rs b') k).
Proof. intros ev m vs n rs b b' k H. destruct b, b'. unfold unsn in H. cbn in H. injection H as -> -> -> -> -> -> ->. reflexivity. Qed.
Definition run_t := ((option env * Sem.st) * ghost)%type.
Definition sim (x y:run_t) : Prop := fst x = fst y /\ strip (snd x) = strip (snd y).
(** the statements of a list, one after the other ([texec]'s own loop) *)
Definition texl (P:prog) (f:nat) := fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : run_t :=
  match l with
  | [] => ((Some e, sg), g)
  | s :: r => match texec P f s e g sg with
              | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
              | bad => bad end
  end.

Lemma fall_stops : forall Q f s e g sg e1 sg1 g1, texec Q f s e g sg = ((Some e1, sg1), g1) -> ewhy e = None -> fall_s s = false -> ewhy e1 <> None.
Proof. intros Q f s e g sg e1 sg1 g1 H N F X.
  assert (E : exec_s Q f s e sg = (Some e1, sg1)) by (rewrite <- (texec_exec Q f s e g sg), H; reflexivity).
  assert (W : way_of e1 = Some None) by (unfold way_of; rewrite X; reflexivity).
  pose proof (way_run Q f _ _ _ E N W) as L. unfold fall_s in F. congruence. Qed.

Lemma kill_none : forall e sg, kill_decl e (length (decl e)) sg = (Some e, sg).
Proof. intros e sg. unfold kill_decl. rewrite skipn_all. cbn [rev mfold]. unfold mbind, mret. rewrite firstn_all. destruct e. reflexivity. Qed.
Lemma run_empty : forall P f e g sg, texec P (S f) (SBlk []) e g sg = ((Some e, sg), snapshot e sg g).
Proof. intros. cbn [texec]. rewrite kill_none. unfold gkill. rewrite skipn_all. reflexivity. Qed.
(** an empty block at the end of a list changes nothing but the snapshots *)
Lemma texl_end : forall P f l e g sg, l <> [] -> ewhy e = None -> sim (texl P f (l ++ [SBlk []]) e g sg) (texl P f l e g sg).
Proof. intros P f. induction l as [|x r IH]; intros e g sg Ne N; [congruence|]. cbn [app texl].
  destruct (texec P f x e g sg) as [[[e1|] sg1] g1] eqn:X; [|split; reflexivity].
  destruct (retstop x e1) eqn:R; [split; reflexivity|]. pose proof (going _ _ R) as N1.
  destruct r as [|y r'].
  - cbn [app texl]. destruct f as [|f']; [discriminate X|]. rewrite run_empty.
    unfold retstop. rewrite N1. split; reflexivity.
  - apply IH; [discriminate|exact N1]. Qed.

(** killing what is uninitialized changes nothing but the snapshots *)
Lemma kill_run : forall P f v e g sg, ~ holds e v ->
  exists g2, texec P (S f) (SKill v) e g sg = ((Some e, sg), g2) /\ strip g2 = strip g.
Proof. intros P f v e g sg N.
  assert (D : alook (ev e) v = None \/ alook (ev e) v = Some VDead).
  { destruct (alook (ev e) v) as [[|k l lam fm]|] eqn:E; auto. exfalso. apply N. exists k, l, lam, fm. exact E. }
  assert (X : exec_s P (S f) (SKill v) e sg = (Some e, sg)).
  { cbn [exec_s]. destruct D as [D|D]; rewrite D; [reflexivity|]. unfold mret. f_equal. f_equal.
    assert (A : forall l:list (nat*val), alook l v = Some VDead -> aset l v VDead = l).
    { induction l as [|[a y] r IH]; intro Z; [discriminate Z|]. cbn in Z |- *. destruct (Nat.eqb_spec a v) as [->|]; [injection Z as ->; reflexivity|rewrite IH; auto]. }
    unfold env_set. destruct e. cbn in D |- *. rewrite (A _ D). reflexivity. }
  assert (At : atom (SKill v) e g sg e sg = g) by (cbn [atom]; destruct D as [D|D]; rewrite D; reflexivity).
  assert (Gt : gtemps (nv g) g = g) by (unfold gtemps; rewrite Nat.sub_diag; destruct g; reflexivity).
  exists (snapshot e sg g). split; [|reflexivity].
  change (texec P (S f) (SKill v) e g sg) with
    (match exec_s P (S f) (SKill v) e sg with
     | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom (SKill v) e g sg e1 sg1)))
     | (None, sg1) => ((None, sg1), tstuck (SKill v) e g sg) end).
  rewrite X, At, Gt. reflexivity. Qed.
Lemma texl_kills : forall P f ks rest e g sg, ewhy e = None -> Forall (fun v => ~ holds e v) ks ->
  exists g2, strip g2 = strip g /\ texl P (S f) (map SKill ks ++ rest) e g sg = texl P (S f) rest e g2 sg.
Proof. intros P f ks rest e. induction ks as [|v r IH]; intros g sg N F; [exists g; split; reflexivity|].
  inversion F as [|? ? Hv Hr]; subst. destruct (@kill_run P f v e g sg Hv) as (g1 & X & S1).
  destruct (IH g1 sg N Hr) as (g2 & S2 & E). exists g2. split; [congruence|]. cbn [map app texl]. rewrite X.
  unfold retstop. rewrite N. exact E. Qed.

(** the programme [Q'] has the functions of [Q] prepared, for every name that [Q] invokes *)
Section Sim.
  Variables Q Q' : prog.
  Variable M : nat.
  Hypothesis Fd : forall g, g <= M -> find_fn Q' g = option_map (prep_fn Q) (find_fn Q g).
  Hypothesis Cm : forall g h, find_fn Q g = Some h -> Forall (fun s => calls_max s <= M) (body h).
  Hypothesis Ti : forall g h, find_fn Q g = Some h -> frame_ti Q' (prep_fn Q h) = frame_ti Q h.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.

  Definition SS (f:nat) : Prop := forall I rt O s ti e g g' sg, nd e -> ewhy e = None -> strip g' = strip g -> calls_max s <= M ->
    body_ok Q I rt s -> TyE O I rt e -> TyH O sg ->
    sim (texec Q' f (prep_s Q I rt s ti) e g' sg) (texec Q f s e g sg).

  Lemma list_sim : forall f, SS f -> forall I rt l D O ti e g g' sg, nd e -> ewhy e = None -> strip g' = strip g -> Forall (fun s => calls_max s <= M) l ->
    Forall (body_ok Q I rt) l -> TyE O I rt e -> TyH O sg -> Forall (fun v => ~ holds e v) D ->
    sim (texl Q' f (cut Q I rt D l ti) e g' sg) (texl Q f l e g sg).
  Proof. intros f IH I rt. induction l as [|x r IHr]; intros D O ti e g g' sg Nk N Eg C B Ty Th Hd; [split; [reflexivity|exact Eg]|].
    inversion C as [|? ? Cx Cr]; subst. inversion B as [|? ? Bx Br]; subst. cbn [cut texl].
    destruct (IH I rt O x ti e g g' sg Nk N Eg Cx Bx Ty Th) as [A Bb].
    destruct (texec Q' f (prep_s Q I rt x ti) e g' sg) as [[o' sg'] g1'], (texec Q f x e g sg) as [[o sg1] g1] eqn:X. cbn [fst snd] in A, Bb.
    injection A as -> ->. destruct o as [e1|]; [|split; [reflexivity|exact Bb]].
    change (retstop (prep_s Q I rt x ti) e1) with (retstop x e1).
    destruct (retstop x e1) eqn:R; [split; [reflexivity|exact Bb]|]. pose proof (going _ _ R) as N1.
    destruct (fall_s x) eqn:F; [|exfalso; exact (@fall_stops Q f x e g sg e1 sg1 g1 X N F N1)].
    assert (Xe : exec_s Q f x e sg = (Some e1, sg1)) by (rewrite <- (texec_exec Q f x e g sg), X; reflexivity).
    destruct (@typed _ Q Po I rt f x e sg e1 sg1 O Bx Ty Th Xe) as (O' & Ty' & Th').
    destruct f as [|f0]; [discriminate Xe|].
    assert (Nk1 : nd e1) by exact (proj1 (proj2 (@ke_all _ Q Po I rt (S f0) x e sg e1 sg1 O Bx Ty Th Xe)) Nk).
    assert (De : Forall (fun v => ~ holds e1 v) (dying Q I rt D x)).
    { apply Forall_forall. intros v J. apply filter_In in J as [_ J]. apply orb_true_iff in J as [J|J].
      { destruct x; try discriminate J. cbn [declares] in J. apply Nat.eqb_eq in J. subst v0. exact (@dead_decl _ Q (S f0) v t e sg e1 sg1 Nk Xe). }
      apply andb_prop in J as [Nd Z]. apply negb_true_iff, smem_false in Nd.
      assert (Z' : fst (dout Q I rt v x (smem_ v D)) = Some true) by (destruct (fst (dout Q I rt v x (smem_ v D))) as [[|]|]; try discriminate Z; reflexivity).
      refine (@dead_state _ Q Po I rt (S f0) x e sg e1 sg1 O v (smem_ v D) Bx Ty Th Xe N N1 Nd _ Z').
      intro Y. unfold smem_ in Y. apply existsb_exists in Y as (u & Iu & Eu). apply Nat.eqb_eq in Eu. subst u. exact (proj1 (Forall_forall _ _) Hd v Iu). }
    assert (Dk : Forall (fun v => ~ holds e1 v) (filter (fun v => mentions x v && negb (existsb (fun s => mentions s v) r)) (dying Q I rt D x))).
    { apply Forall_forall. intros v J. apply filter_In in J as [J _]. exact (proj1 (Forall_forall _ _) De v J). }
    unfold kills. destruct (@texl_kills Q' f0 _ (cut Q I rt (dying Q I rt D x) r (infer_s Q x ti)) e1 g1' sg1 N1 Dk) as (g2 & S2 & ->).
    apply (IHr (dying Q I rt D x) O'); try assumption. congruence. Qed.

  Lemma prep_list_sim : forall f, SS f -> forall I rt l O ti e g g' sg, nd e -> ewhy e = None -> strip g' = strip g -> Forall (fun s => calls_max s <= M) l ->
    Forall (body_ok Q I rt) l -> TyE O I rt e -> TyH O sg ->
    sim (texl Q' f (prep_l Q I rt l ti) e g' sg) (texl Q f l e g sg).
  Proof. intros f IH I rt l O ti e g g' sg Nk N Eg C B Ty Th. unfold prep_l, pad. destruct l as [|x r] eqn:E; [split; [reflexivity|exact Eg]|]. rewrite <- E in *.
    assert (Ne : cut Q I rt [] l ti <> []) by (rewrite E; discriminate).
    pose proof (@list_sim f IH I rt l [] O ti e g g' sg Nk N Eg C B Ty Th (Forall_nil _)) as H. destruct (forallb fall_s l); [|rewrite app_nil_r; exact H].
    destruct (@texl_end Q' f (cut Q I rt [] l ti) e g' sg Ne N) as [A Bb]. destruct H as [A' B']. split; congruence. Qed.

  Lemma blk_run : forall (P:prog) f b e g sg, texec P (S f) (SBlk b) e g sg =
    match texl P f b e g sg with
    | ((Some e1, sg1), g1) => let r := kill_decl e1 (length (decl e)) sg1 in
        (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end)
    | bad => bad end.
  Proof. reflexivity. Qed.
  Lemma if_run : forall (P:prog) f a b e g sg, texec P (S f) (SIf a b) e g sg =
    match choose 2 sg with
    | (Some c, sg0) =>
        match (if Nat.eqb c 0 then texl P f a e g sg0 else texl P f b e g sg0) with
        | ((Some e1, sg1), g1) => let r := kill_decl e1 (length (decl e)) sg1 in
            (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end)
        | bad => bad end
    | (None, sg0) => ((None, sg0), g) end.
  Proof. reflexivity. Qed.

  (** the end of a scope *)
  Lemma end_sim : forall n (x y:run_t), sim x y ->
    sim (match x with ((Some e1, sg1), g1) => let r := kill_decl e1 n sg1 in (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n g1) | _ => gkill e1 n g1 end) | ((None, sg1), g1) => ((None, sg1), g1) end)
        (match y with ((Some e1, sg1), g1) => let r := kill_decl e1 n sg1 in (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n g1) | _ => gkill e1 n g1 end) | ((None, sg1), g1) => ((None, sg1), g1) end).
  Proof. intros n [[o sg] g] [[o' sg'] g'] [A B]. cbn [fst snd] in A, B. injection A as <- <-. destruct o as [e1|]; [|split; [reflexivity|exact B]].
    cbv zeta. assert (G : strip (gkill e1 n g) = strip (gkill e1 n g')) by (rewrite <- !s_gkill; f_equal; exact B).
    destruct (kill_decl e1 n sg) as [[e2|] sg2]; (split; [reflexivity|exact G]). Qed.

  Lemma strip_fields : forall g g', strip g' = strip g ->
    vm g' = vm g /\ vstack g' = vstack g /\ nv g' = nv g /\ rslot g' = rslot g /\ stk (bks g') = stk (bks g) /\ evs g' = evs g.
  Proof. intros g g' E. unfold strip, unsn in E. injection E. intros. repeat split; assumption. Qed.

  Lemma all_sim : forall f, SS f.
  Proof. induction f as [f IH] using lt_wf_ind. intros I rt O s ti e g g' sg Nk N Eg C Bo Ty Th.
    destruct f as [|f0]; [split; [reflexivity|exact Eg]|].
    assert (IHf : SS f0) by (apply IH; lia).
    assert (Cl : forall l, (fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (calls_max x) (go r) end) l <= M ->
                 Forall (fun s => calls_max s <= M) l).
    { induction l as [|x r IHl]; intro H; constructor; [lia|apply IHl; lia]. }
    assert (Leaf : match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ => False | _ => True end ->
                   sim (texec Q' (S f0) s e g' sg) (texec Q (S f0) s e g sg)).
    { intro L.
      assert (T : forall P gh, texec P (S f0) s e gh sg =
                    match exec_s P (S f0) s e sg with
                    | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv gh) (atom s e gh sg e1 sg1)))
                    | (None, sg1) => ((None, sg1), tstuck s e gh sg) end) by (intros; destruct s; try destruct L; reflexivity).
      assert (X : exec_s Q' (S f0) s e sg = exec_s Q (S f0) s e sg) by (destruct s; try destruct L; reflexivity).
      rewrite !T, X. destruct (exec_s Q (S f0) s e sg) as [[e1|] sg1]; (split; [reflexivity|]); cbn [snd].
      - rewrite !s_snapshot. destruct (strip_fields Eg) as (_ & _ & En & _). rewrite En, <- !s_gtemps, <- !s_atom, Eg. reflexivity.
      - rewrite <- !s_tstuck, Eg. reflexivity. }
    destruct s; try (apply Leaf; exact Logic.I).
    - (* SIf *) rewrite prep_if, !if_run. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|split; [reflexivity|exact Eg]].
      assert (Th0 : TyH O sg0). { refine (TyH_hsame _ Th). unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
      destruct (body_ok_if Bo) as (Ba & Bb).
      cbn [calls_max] in C. assert (Ca : Forall (fun s => calls_max s <= M) a) by (apply Cl; lia).
      assert (Cb : Forall (fun s => calls_max s <= M) b) by (apply Cl; lia).
      assert (H : sim (if Nat.eqb c 0 then texl Q' f0 (prep_l Q I rt a ti) e g' sg0 else texl Q' f0 (prep_l Q I rt b (infer_b Q a ti)) e g' sg0)
                      (if Nat.eqb c 0 then texl Q f0 a e g sg0 else texl Q f0 b e g sg0)).
      { destruct (Nat.eqb c 0); apply (@prep_list_sim f0 IHf I rt) with (O := O); assumption. }
      exact (end_sim (length (decl e)) H).
    - (* SLoop *) rewrite prep_loop. cbn [texec]. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|split; [reflexivity|exact Eg]].
      assert (Th0 : TyH O sg0). { refine (TyH_hsame _ Th). unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
      destruct (body_ok_loop Bo) as (Bl & Bk).
      destruct (Nat.eqb c 1); [|split; [reflexivity|exact Eg]].
      assert (Cb : calls_max (SBlk b) <= M) by exact C.
      destruct (IHf I rt O (SBlk b) ti e g g' sg0 Nk N Eg Cb Bk Ty Th0) as [A B]. rewrite prep_blk in A, B.
      destruct (texec Q' f0 (SBlk (prep_l Q I rt b ti)) e g' sg0) as [[o' sg'] g1'], (texec Q f0 (SBlk b) e g sg0) as [[o sg1] g1] eqn:X. cbn [fst snd] in A, B.
      injection A as -> ->. destruct o as [e1|]; [|split; [reflexivity|exact B]].
      change (retstop (SBlk (prep_l Q I rt b ti)) e1) with (retstop (SBlk b) e1).
      destruct (retstop (SBlk b) e1) eqn:R; [split; [reflexivity|exact B]|].
      assert (Xe : exec_s Q f0 (SBlk b) e sg0 = (Some e1, sg1)) by (rewrite <- (texec_exec Q f0 (SBlk b) e g sg0), X; reflexivity).
      destruct (@typed _ Q Po I rt f0 (SBlk b) e sg0 e1 sg1 O Bk Ty Th0 Xe) as (O' & Ty' & Th').
      assert (Nk1 : nd e1) by exact (proj1 (proj2 (@ke_all _ Q Po I rt f0 (SBlk b) e sg0 e1 sg1 O Bk Ty Th0 Xe)) Nk).
      pose proof (IHf I rt O' (SLoop b) ti e1 g1 g1' sg1 Nk1 (going _ _ R) B C Bo Ty' Th') as H. rewrite prep_loop in H. exact H.
    - (* SBlk *) rewrite prep_blk, !blk_run.
      assert (H : sim (texl Q' f0 (prep_l Q I rt b ti) e g' sg) (texl Q f0 b e g sg))
        by (apply (@prep_list_sim f0 IHf I rt) with (O := O); [exact Nk|exact N|exact Eg|apply Cl; exact C|exact (body_ok_blk Bo)|exact Ty|exact Th]).
      exact (end_sim (length (decl e)) H).
    - (* SCall *) cbn [prep_s texec]. cbv zeta. cbn [calls_max] in C. rewrite (Fd C).
      destruct (find_fn Q f) as [h|] eqn:Fg; [|split; [reflexivity|exact Eg]]. cbn [option_map].
      change (params (prep_fn Q h)) with (params h). change (ret (prep_fn Q h)) with (ret h). rewrite (Ti _ Fg).
      change (body (prep_fn Q h)) with (prep_l Q (infer Q h) (ret h) (body h) (mkTI (params h) [] [])).
      destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. rewrite Fg in Wx.
      apply andb_prop in Wx as [_ Wx]. apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
      assert (Tg : targs args (params h) e g' sg [] = (fst (targs args (params h) e g' sg []), snd (targs args (params h) e g sg []))).
      { assert (Z : snd (targs args (params h) e g' sg []) = snd (targs args (params h) e g sg [])).
        { pose proof (s_targs args (params h) e g' sg []) as A. pose proof (s_targs args (params h) e g sg []) as B. rewrite Eg in A. rewrite A in B. first [exact (f_equal fst B)|exact (f_equal snd B)]. }
        rewrite <- Z. destruct (targs args (params h) e g' sg []); reflexivity. }
      assert (Ts : strip (fst (targs args (params h) e g' sg [])) = strip (fst (targs args (params h) e g sg []))).
      { pose proof (s_targs args (params h) e g' sg []) as A. pose proof (s_targs args (params h) e g sg []) as B. rewrite Eg in A. rewrite A in B. first [exact (f_equal fst B)|exact (f_equal snd B)]. }
      rewrite Tg. destruct (targs args (params h) e g sg []) as [g1 pm]. cbn [fst snd] in *. set (g1' := fst (targs args (params h) e g' sg [])) in *.
      match goal with |- context [match ?m args (params h) e sg with _ => _ end] => change (m args (params h) e sg) with (rdargs args (params h) e sg) end.
      destruct (rdargs args (params h) e sg) as [[ae|] sg1] eqn:Ra.
      2:{ split; [reflexivity|]. cbn [snd]. rewrite <- !s_tstuck, Eg. reflexivity. }
      destruct (strip_fields Ts) as (V1 & S1 & N1 & R1 & K1 & E1). destruct (strip_fields Eg) as (V0 & S0 & N0 & R0 & K0 & E0).
      cbn [gfreshn]. unfold gfreshn. cbn [fst snd]. rewrite N1.
      set (nb := Nat.max 1 (length (ret_tys (ret h))) + nv g1).
      set (ge' := set_stk (mkG (evs g1') pm [] nb (nv g1) (bks g1')) ((snd ae, frame_of g') :: stk (bks g'))).
      set (ge := set_stk (mkG (evs g1) pm [] nb (nv g1) (bks g1)) ((snd ae, frame_of g) :: stk (bks g))).
      assert (Fr : frame_of g' = frame_of g) by (unfold frame_of; rewrite V0, S0, R0; reflexivity).
      assert (Ub : unsn (bks g1') = unsn (bks g1)) by exact (s_bks Ts).
      assert (Ge : strip ge' = strip ge).
      { unfold ge', ge. rewrite E1, Fr, K0. apply strip_set, Ub. }
      destruct (rdargs_typed Ln Wa Ty Th Ra) as (_ & Hs1 & Pv).
      assert (Fb : Forall (body_ok Q (infer Q h) (ret h)) (body h)) by (apply Forall_forall; exact (fo_body (Po _ Fg))).
      pose proof (@prep_list_sim f0 IHf (infer Q h) (ret h) (body h) O (mkTI (params h) [] []) (mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti Q h) (ret h)) ge ge' sg1 (conj (proj1 (@LifetimeCoverRun.bind_spec (combine (params h) (fst ae)) [] (NoDup_nil _))) (NoDup_nil _)) eq_refl Ge (Cm _ Fg) Fb (callee_typed (Po _ Fg) Fg Pv) (TyH_hsame Hs1 Th)) as [A B].
      match goal with |- sim (match ?x' with _ => _ end) (match ?y with _ => _ end) =>
        change x' with (texl Q' f0 (prep_l Q (infer Q h) (ret h) (body h) (mkTI (params h) [] [])) (mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti Q h) (ret h)) ge' sg1);
        change y with (texl Q f0 (body h) (mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti Q h) (ret h)) ge sg1) end.
      destruct (texl Q' f0 _ _ ge' sg1) as [[o' sg2'] g3'], (texl Q f0 _ _ ge sg1) as [[o sg2] g3]. cbn [fst snd] in A, B. injection A as -> ->.
      destruct (strip_fields B) as (V3 & S3 & N3 & R3 & K3 & E3).
      assert (U3 : unsn (bks g3') = unsn (bks g3)) by exact (s_bks B).
      destruct o as [ne|].
      2:{ split; [reflexivity|]. cbn [snd]. unfold strip. cbn [evs vm vstack nv rslot bks]. rewrite E3, V0, S0, N3, R0, U3. reflexivity. }
      assert (G4 : strip (emit g3' (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3'))) =
                   strip (emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)))).
      { replace (frame_cells g3') with (frame_cells g3) by (unfold frame_cells; rewrite V3, S3; reflexivity). rewrite <- !s_emit, B. reflexivity. }
      set (g4' := emit g3' _) in *. set (g4 := emit g3 _) in *.
      set (bk' := set_stk (mkG (evs g4') (vm g') (vstack g') (nv g4') (rslot g') (bks g4')) (stk (bks g'))).
      set (bk := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))).
      assert (Bk : strip bk' = strip bk).
      { destruct (strip_fields G4) as (_ & _ & N4 & _ & _ & E4). unfold bk', bk. rewrite E4, V0, S0, N4, R0, K0. apply strip_set, (s_bks G4). }
      match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] end; [|split; [reflexivity|exact Bk]].
      split; [reflexivity|]. cbn [snd]. rewrite !s_snapshot, <- !s_emit. f_equal.
      destruct (eret ne); [rewrite <- !s_recv_evs, Bk; reflexivity|exact Bk].
    - (* SLab *) rewrite prep_lab. cbn [texec].
      destruct (IHf I rt O (SBlk b) ti e g g' sg Nk N Eg C (body_ok_lab Bo) Ty Th) as [A B]. rewrite prep_blk in A, B.
      destruct (texec Q' f0 (SBlk (prep_l Q I rt b ti)) e g' sg) as [[o' sg'] g1'], (texec Q f0 (SBlk b) e g sg) as [[o sg1] g1]. cbn [fst snd] in A, B.
      injection A as -> ->. destruct o as [e1|]; (split; [reflexivity|exact B]). Qed.
End Sim.

(* ---------- what the preparation keeps of the text ---------- *)
Lemma infer_app : forall P a b ti, infer_b P (a ++ b) ti = infer_b P b (infer_b P a ti).
Proof. induction a as [|x r IH]; intros b ti; [reflexivity|]. cbn [app infer_b]. apply IH. Qed.
Lemma infer_go : forall P l ti, (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) l ti = infer_b P l ti.
Proof. induction l as [|x r IH]; intro ti; [reflexivity|]. cbn [infer_b]. apply IH. Qed.
Lemma infer_if : forall P a b ti, infer_s P (SIf a b) ti = infer_b P b (infer_b P a ti).
Proof. intros. rewrite <- !infer_go. reflexivity. Qed.
Lemma infer_loop : forall P b ti, infer_s P (SLoop b) ti = infer_b P b ti. Proof. intros. rewrite <- infer_go. reflexivity. Qed.
Lemma infer_blk : forall P b ti, infer_s P (SBlk b) ti = infer_b P b ti. Proof. intros. rewrite <- infer_go. reflexivity. Qed.
Lemma infer_lab : forall P n b ti, infer_s P (SLab n b) ti = infer_b P b ti. Proof. intros. rewrite <- infer_go. reflexivity. Qed.

Lemma erl_if : forall P a b ti, er P (SIf a b) ti = SIf (erl P a ti) (erl P b (infer_b P a ti)).
Proof. intros. rewrite <- !fix_erl. reflexivity. Qed.
Lemma erl_loop : forall P b ti, er P (SLoop b) ti = SLoop (erl P b ti). Proof. intros. rewrite <- fix_erl. reflexivity. Qed.
Lemma erl_blk : forall P b ti, er P (SBlk b) ti = SBlk (erl P b ti). Proof. intros. rewrite <- fix_erl. reflexivity. Qed.
Lemma erl_lab : forall P n b ti, er P (SLab n b) ti = SLab n (erl P b ti). Proof. intros. rewrite <- fix_erl. reflexivity. Qed.

Definition cmx (l:list stmt) : nat := fold_right (fun x r => Nat.max (calls_max x) r) 0 l.
Lemma cmx_go : forall l, (fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (calls_max x) (go r) end) l = cmx l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [cmx fold_right]. fold (cmx r). rewrite IH. reflexivity. Qed.
Lemma cmx_Forall : forall M l, cmx l <= M -> Forall (fun s => calls_max s <= M) l.
Proof. induction l as [|x r IH]; intro H; constructor; unfold cmx in *; cbn [fold_right] in H; [lia|apply IH; lia]. Qed.
Definition smx (l:list stmt) : nat := fold_right (fun x r => Nat.max (snum_stmt x) r) 0 l.
Lemma smx_go : forall l, (fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (snum_stmt x) (go r) end) l = smx l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [smx fold_right]. fold (smx r). rewrite IH. reflexivity. Qed.
Lemma smx_app : forall a b, smx (a ++ b) = Nat.max (smx a) (smx b).
Proof. induction a as [|x r IH]; intro b; [reflexivity|]. cbn [app smx fold_right]. fold (smx (r ++ b)) (smx r). rewrite IH. lia. Qed.

(** a preparation [p] of a statement [s] that keeps its declarations, its types, and mentions no further static object *)
Definition Keeps (P Q:prog) (M:nat) (s p:stmt) (ti:tinfo) : Prop :=
  dnums p = dnums s /\ (nolet s -> nolet p) /\ (calls_max s <= M -> infer_s P p ti = infer_s Q s ti) /\ snum_stmt p <= snum_stmt s.
Definition KeepsL (P Q:prog) (M:nat) (l p:list stmt) (ti:tinfo) : Prop :=
  dnl p = dnl l /\ (nolet_l l -> nolet_l p) /\ (cmx l <= M -> infer_b P p ti = infer_b Q l ti) /\ smx p <= smx l.
Lemma keeps_cons : forall P Q M x r x' r' ti, Keeps P Q M x x' ti -> KeepsL P Q M r r' (infer_s Q x ti) -> KeepsL P Q M (x::r) (x'::r') ti.
Proof. intros P Q M x r x' r' ti (A & B & C & D) (A' & B' & C' & D'). split; [cbn [dnl flat_map]; fold (dnl r') (dnl r); congruence|]. split.
  { intro H. inversion H; subst. constructor; [apply B; assumption|apply B'; assumption]. }
  split. { intro H. unfold cmx in H. cbn [fold_right] in H. fold (cmx r) in H. cbn [infer_b]. rewrite C by lia. apply C'. lia. }
  unfold smx. cbn [fold_right]. fold (smx r') (smx r). lia. Qed.
Lemma keeps_nil : forall P Q M ti, KeepsL P Q M [] [] ti.
Proof. intros. repeat split; auto. Qed.
Lemma keeps_pad : forall P Q M l p x ti, KeepsL P Q M l p ti -> x = pad l -> KeepsL P Q M l (p ++ x) ti.
Proof. intros P Q M l p x ti (A & B & C & D) ->. assert (E : pad l = [] \/ pad l = [SBlk []]).
  { unfold pad. destruct l; [left; reflexivity|]. destruct (forallb _ _); auto. }
  destruct E as [-> | ->]; [rewrite app_nil_r; repeat split; assumption|]. split; [unfold dnl in *; rewrite flat_map_app, A; cbn; apply app_nil_r|].
  split; [intro H; apply Forall_app; split; [apply B, H|constructor; [apply nolet_blk; constructor|constructor]]|].
  split; [intro H; rewrite infer_app; cbn [infer_b]; rewrite infer_blk; cbn [infer_b]; apply C, H|].
  rewrite smx_app. cbn. lia. Qed.

Lemma empty_keeps : forall P Q M s ti, dnums s = [] -> infer_s Q s ti = ti -> Keeps P Q M s (SBlk []) ti.
Proof. intros P Q M s ti A B. split; [rewrite A; reflexivity|]. split; [intros _; apply nolet_blk; constructor|].
  split; [intros _; rewrite B, infer_blk; reflexivity|]. cbn. lia. Qed.

Lemma keeps_kills : forall P Q M ks l p ti, KeepsL P Q M l p ti -> KeepsL P Q M l (map SKill ks ++ p) ti.
Proof. intros P Q M ks l p ti (A & B & C & D).
  assert (E : dnl (map SKill ks ++ p) = dnl p /\ (forall t, infer_b P (map SKill ks ++ p) t = infer_b P p t) /\ smx (map SKill ks ++ p) = smx p /\ (nolet_l p -> nolet_l (map SKill ks ++ p))).
  { induction ks as [|v r IH]; [repeat split; auto|]. destruct IH as (E1 & E2 & E3 & E4). cbn [map app]. split; [exact E1|]. split; [intro t; cbn [infer_b infer_s infer_leaf]; apply E2|].
    split; [exact E3|]. intro H. constructor; [exact Logic.I|exact (E4 H)]. }
  destruct E as (E1 & E2 & E3 & E4). split; [congruence|]. split; [intro H; apply E4, B, H|]. split; [intro H; rewrite E2; apply C, H|lia]. Qed.

Lemma keeps_all : forall Q' Q M I rtt,
  (forall g, g <= M -> option_map ret (find_fn Q' g) = option_map ret (find_fn Q g)) ->
  forall s ti, Keeps Q' Q M s (er Q s ti) ti /\ Keeps Q' Q M s (prep_s Q I rtt s ti) ti.
Proof.
  intros Q' Q M I rtt Rt.
  assert (Leaf : forall s ti, calls_max s <= M -> match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end -> infer_s Q' s ti = infer_s Q s ti).
  { intros s ti C L. destruct s; try destruct L; try reflexivity. cbn [infer_s infer_leaf]. destruct dsts as [|v rest]; [reflexivity|].
    cbn [calls_max] in C. specialize (Rt _ C). destruct (find_fn Q' f) as [g'|], (find_fn Q f) as [g|]; try discriminate Rt; [|reflexivity].
    cbn [option_map] in Rt. injection Rt as ->. reflexivity. }
  assert (L : forall l, Forall (fun s => forall ti, Keeps Q' Q M s (er Q s ti) ti /\ Keeps Q' Q M s (prep_s Q I rtt s ti) ti) l ->
              forall ti, KeepsL Q' Q M l (erl Q l ti) ti /\ forall D, KeepsL Q' Q M l (cut Q I rtt D l ti) ti).
  { intros l F. induction F as [|x r Hx _ IH]; intro ti; [split; [|intro D]; apply keeps_nil|]. destruct (Hx ti) as [He Hp].
    destruct (IH (infer_s Q x ti)) as [Re Rp]. split; [|intro D]; cbn [erl cut].
    - apply keeps_cons; assumption.
    - apply keeps_cons; [exact Hp|]. destruct (fall_s x); [apply keeps_kills; apply Rp|assumption]. }
  assert (One : forall s ti p, dnums p = dnums s -> (nolet s -> nolet p) -> (calls_max s <= M -> infer_s Q' p ti = infer_s Q s ti) -> snum_stmt p <= snum_stmt s -> Keeps Q' Q M s p ti)
    by (intros; repeat split; assumption).
  assert (Blk : forall b p ti, KeepsL Q' Q M b p ti -> Keeps Q' Q M (SBlk b) (SBlk p) ti /\ Keeps Q' Q M (SLoop b) (SLoop p) ti /\ forall n, Keeps Q' Q M (SLab n b) (SLab n p) ti).
  { intros b p ti (A & B & C & D). assert (S9 : forall a, (fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (snum_stmt x) (go r) end) a = smx a) by (intro; apply smx_go).
    split; [|split; [|intro n]]; apply One.
    1,5,9: rewrite ?dnums_blk, ?dnums_loop; try exact A; change (dnums (SLab n p)) with (dnums (SBlk p)); change (dnums (SLab n b)) with (dnums (SBlk b)); rewrite !dnums_blk; exact A.
    1,4,7: intro H; try (apply nolet_blk; apply B; apply nolet_blk; exact H); try (apply nolet_loop; apply B; apply nolet_loop; exact H).
    all: try (intro H; rewrite ?infer_blk, ?infer_loop, ?infer_lab; apply C; cbn [calls_max] in H; rewrite cmx_go in H; exact H).
    all: assert (E : forall x, snum_stmt (SBlk x) = smx x /\ snum_stmt (SLoop x) = smx x /\ forall m, snum_stmt (SLab m x) = smx x) by (intro x; split; [exact (smx_go x)|split; [exact (smx_go x)|intro; exact (smx_go x)]]).
    all: destruct (E b) as (E1 & E2 & E3); destruct (E p) as (F1 & F2 & F3); rewrite ?E1, ?E2, ?E3, ?F1, ?F2, ?F3; exact D. }
  apply (@WalkCounters.stmt_ind2 (fun s => forall ti, Keeps Q' Q M s (er Q s ti) ti /\ Keeps Q' Q M s (prep_s Q I rtt s ti) ti)).
  - intros s C ti.
    assert (Lf : match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end) by (destruct s; try discriminate C; exact Logic.I).
    assert (Self : Keeps Q' Q M s s ti) by (apply One; auto).
    split.
    2:{ replace (prep_s Q I rtt s ti) with s by (destruct s; try discriminate C; reflexivity). exact Self. }
    destruct s; try discriminate C; cbn [er]; try exact Self; destruct (tinfo_dec _ ti) as [E|_]; try exact Self; apply empty_keeps; try reflexivity; exact E.
  - intros a b Ha Hb ti. assert (S9 : forall a, (fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (snum_stmt x) (go r) end) a = smx a) by (intro; apply smx_go).
    assert (K : forall a' b', KeepsL Q' Q M a a' ti -> KeepsL Q' Q M b b' (infer_b Q a ti) -> Keeps Q' Q M (SIf a b) (SIf a' b') ti).
    { intros a' b' (A & B & C & D) (A' & B' & C' & D'). apply One.
      - rewrite !dnums_if. congruence.
      - intro H. apply nolet_if in H as [H1 H2]. apply nolet_if. split; [apply B, H1|apply B', H2].
      - intro H. cbn [calls_max] in H. rewrite !cmx_go in H. apply Nat.max_lub_iff in H as [H1 H2]. rewrite !infer_if. rewrite (C H1). exact (C' H2).
      - assert (E : forall x y, snum_stmt (SIf x y) = Nat.max (smx x) (smx y)) by (intros x y; exact (f_equal2 Nat.max (smx_go x) (smx_go y))).
        rewrite !E. lia. }
    split.
    + rewrite erl_if. apply K; apply L; assumption.
    + rewrite prep_if. apply K; unfold prep_l; (apply keeps_pad; [apply L; assumption|reflexivity]).
  - intros b Hb ti. split.
    + rewrite erl_loop. apply Blk, L, Hb.
    + rewrite prep_loop. apply Blk. unfold prep_l. apply keeps_pad; [apply L, Hb|reflexivity].
  - intros b Hb ti. split.
    + rewrite erl_blk. apply Blk, L, Hb.
    + rewrite prep_blk. apply Blk. unfold prep_l. apply keeps_pad; [apply L, Hb|reflexivity].
  - intros n b Hb ti. destruct (Hb ti) as [He Hp].
    assert (Fb : forall p, Keeps Q' Q M (SBlk b) (SBlk p) ti -> Keeps Q' Q M (SLab n b) (SLab n p) ti).
    { intros p (A & B & C & D). apply One.
      - exact A.
      - exact B.
      - intro H. specialize (C H). rewrite infer_blk, infer_blk in C. rewrite !infer_lab. exact C.
      - exact D. }
    split.
    + rewrite erl_lab. apply Fb. rewrite <- erl_blk. exact He.
    + rewrite prep_lab. apply Fb. rewrite <- prep_blk. exact Hp. Qed.

Lemma keeps_body : forall Q' Q M I rtt, (forall g, g <= M -> option_map ret (find_fn Q' g) = option_map ret (find_fn Q g)) ->
  forall l ti, KeepsL Q' Q M l (prep_l Q I rtt l ti) ti.
Proof. intros Q' Q M I rtt Rt l ti. unfold prep_l. apply keeps_pad; [|reflexivity]. generalize (@nil nat). intro D. revert D ti. induction l as [|x r IH]; intros D ti; [apply keeps_nil|].
  cbn [cut]. apply keeps_cons; [apply (@keeps_all Q' Q M I rtt Rt)|]. destruct (fall_s x); [apply keeps_kills, IH|].
  clear IH. generalize (infer_s Q x ti). induction r as [|y r' IH]; intro t; [apply keeps_nil|]. cbn [erl]. apply keeps_cons; [apply (@keeps_all Q' Q M I rtt Rt)|apply IH]. Qed.

(** a resolved function stays resolved *)
Lemma prep_resolved : forall Q h0, resolve_fn (prep_fn Q (resolve_fn h0)) = prep_fn Q (resolve_fn h0).
Proof.
  intros Q h0. set (h := resolve_fn h0).
  assert (K : KeepsL Q Q (cmx (body h)) (body h) (prep_l Q (infer Q h) (ret h) (body h) (mkTI (params h) [] [])) (mkTI (params h) [] []))
    by (apply keeps_body; reflexivity).
  destruct K as (Dn & Nl & _ & _).
  destruct (resolve_facts h0) as (out & c' & E & Eo & P0 & R0 & N0 & T0 & R1 & N1 & L1).
  assert (Bh : body h = out) by exact Eo. assert (Ph : params h = rparams h0) by reflexivity.
  set (g := prep_fn Q h). set (m2 := bstride g).
  destruct (params_clean m2 (rparams h0) [] []) as (v2 & c2 & E2 & I2 & P2 & K2);
    [intros n x H; discriminate|apply cpos_nil|exact N0| |].
  { intros b Hb. destruct (R0 b Hb) as (v & k & _ & _ & _ & D). unfold cnt_of. cbn [aget]. rewrite D. reflexivity. }
  assert (EP : b_params m2 (params g) [] [] = (rparams h0, v2, c2)) by exact E2.
  assert (Erp : rparams g = params g) by (unfold rparams at 1; fold m2; rewrite EP; reflexivity).
  assert (Eb : resolve_body g = body g).
  { unfold resolve_body. unfold pvis, pcnt. fold m2. rewrite EP. cbn [fst snd].
    destruct (block_kept_of (body g) (proj2 (Forall_forall _ _) (fun s _ => stmt_kept s)) m2 v2 c2 I2 P2) as (c3 & E3 & _).
    - change (body g) with (prep_l Q (infer Q h) (ret h) (body h) (mkTI (params h) [] [])). rewrite Dn, Bh. exact N1.
    - change (body g) with (prep_l Q (infer Q h) (ret h) (body h) (mkTI (params h) [] [])). rewrite Dn, Bh. intros b Hb.
      destruct (R1 b Hb) as (v & k & Hv & Ev & Hk & D). apply K2; [|unfold cnt_of; cbn [aget]; rewrite D; reflexivity].
      intro F. destruct (R0 b F) as (w & j & Hw & Ew & Hj & _). destruct (bnum_inj (bstride h0) v k w j Hv Hw) as [-> ->]; [congruence|lia].
    - apply Nl. rewrite Bh. exact L1.
    - rewrite E3. reflexivity. }
  assert (Er : rroutes g = routes g).
  { unfold rroutes. assert (Ev : pvis g = v2) by (unfold pvis; fold m2; rewrite EP; reflexivity). rewrite Ev.
    destruct (routes g) as [r|]; [|reflexivity]. cbn [option_map]. f_equal.
    assert (Z : forall s, r_slot v2 s = s) by (intros [p l|l|]; cbn [r_slot]; rewrite ?idm_buse by exact I2; reflexivity).
    rewrite <- (map_id r) at 2. apply map_ext. intros [a b]. cbn [fst snd]. rewrite !Z. reflexivity. }
  unfold resolve_fn. rewrite Erp, Er, Eb. reflexivity. Qed.

(* ---------- the programme ---------- *)
Lemma keeper_resolved : forall Q, resolve_fn (keeper Q) = keeper Q.
Proof. intro Q. unfold keeper. destruct (snum_prog Q); reflexivity. Qed.
Lemma prep_res_resolved : forall P, map resolve_fn (prep P) = prep P.
Proof. intro P. unfold prep, prep_res, res_prog. rewrite map_app. cbn [map]. rewrite keeper_resolved. f_equal. rewrite !map_map. apply map_ext.
  intro h. apply prep_resolved. Qed.

Lemma find_prep : forall Q g, g <= names_max Q -> find_fn (prep_res Q) g = option_map (prep_fn Q) (find_fn Q g).
Proof. intros Q g L. unfold prep_res, find_fn.
  assert (A : forall l, find (fun x => Nat.eqb (fname x) g) (map (prep_fn Q) l ++ [keeper Q]) = option_map (prep_fn Q) (find (fun x => Nat.eqb (fname x) g) l)).
  { induction l as [|x r IH].
    - cbn [map app find keeper fname]. destruct (Nat.eqb_spec (S (names_max Q)) g); [lia|reflexivity].
    - cbn [map app find]. change (fname (prep_fn Q x)) with (fname x). destruct (Nat.eqb (fname x) g); [reflexivity|exact IH]. }
  apply A. Qed.
Lemma names_in : forall Q g h, find_fn Q g = Some h -> g <= names_max Q /\ cmx (body h) <= names_max Q.
Proof. intros Q g h H. unfold find_fn in H. apply find_some in H as [I E]. apply Nat.eqb_eq in E. subst g.
  unfold names_max. induction Q as [|x r IH]; [destruct I|]. cbn [fold_right]. destruct I as [->|I].
  - fold (cmx (body h)). lia.
  - specialize (IH I). lia. Qed.

Lemma prep_snum : forall P, snum_prog (prep P) = snum_prog (res_prog P).
Proof.
  intro P. set (Q := res_prog P).
  assert (Res : forall h, In h Q -> resolve_body h = body h /\ resolve_body (prep_fn Q h) = body (prep_fn Q h)).
  { intros h I. apply in_map_iff in I as (h0 & <- & _). split.
    - exact (proj1 (resolve_body_idem h0)).
    - exact (f_equal body (prep_resolved Q h0)). }
  assert (Sn : forall l:list fn, (forall h, In h l -> In h Q) ->
             fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 (map (prep_fn Q) l) <= fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 l).
  { induction l as [|x r IH]; intro H; [cbn; lia|]. cbn [map fold_right]. destruct (Res x (H x (or_introl eq_refl))) as [-> ->].
    assert (Kx : smx (body (prep_fn Q x)) <= smx (body x)).
    { change (body (prep_fn Q x)) with (prep_l Q (infer Q x) (ret x) (body x) (mkTI (params x) [] [])). apply (@keeps_body Q Q (cmx (body x))). reflexivity. }
    specialize (IH (fun h I => H h (or_intror I))). lia. }
  change (snum_prog (prep P)) with (fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 (map (prep_fn Q) Q ++ [keeper Q])).
  change (snum_prog Q) with (fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 Q) at 1.
  assert (Ap : forall a b, fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 (a ++ b) =
               Nat.max (fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 a) (fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 b)).
  { induction a as [|x r IH]; intro b; [reflexivity|]. cbn [app fold_right]. rewrite IH. lia. }
  rewrite Ap. cbn [fold_right]. rewrite Nat.max_0_r.
  assert (Kp : smx (resolve_body (keeper Q)) = snum_prog Q).
  { change (resolve_body (keeper Q)) with (body (resolve_fn (keeper Q))). rewrite keeper_resolved. unfold keeper. cbn [body].
    destruct (snum_prog Q) as [|k]; [reflexivity|]. unfold smx. cbn [fold_right snum_stmt snum_pl]. 
    assert (I : isstatn (stn k) = true).
    { unfold isstatn, stn. apply Nat.eqb_eq. rewrite Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add. reflexivity. }
    rewrite I. assert (K : statk (stn k) = k).
    { unfold statk, stn. rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add by lia. reflexivity. }
    rewrite K. lia. }
  rewrite Kp. specialize (Sn Q (fun h I => I)).
  change (snum_prog Q) with (fold_right (fun g r => Nat.max (smx (resolve_body g)) r) 0 Q). lia. Qed.

Lemma prep_frame : forall P g h, find_fn (res_prog P) g = Some h -> frame_ti (prep P) (prep_fn (res_prog P) h) = frame_ti (res_prog P) h.
Proof.
  intros P g h F. set (Q := res_prog P) in *.
  assert (I : In h Q) by (unfold find_fn in F; apply find_some in F; tauto).
  apply in_map_iff in I as (h0 & <- & _). set (h := resolve_fn h0).
  pose proof (prep_resolved Q h0) as R. fold h in R.
  assert (Rh : resolve_fn h = h) by apply resolve_fn_idem.
  assert (Ph : rparams h = params h) by exact (f_equal params Rh).
  assert (Pp : rparams (prep_fn Q h) = params (prep_fn Q h)) by exact (f_equal params R).
  unfold frame_ti. rewrite R, Rh, Pp, Ph. change (params (prep_fn Q h)) with (params h).
  assert (In : infer (prep P) (prep_fn Q h) = infer Q h).
  { unfold infer. change (resolve_body (prep_fn Q h)) with (body (resolve_fn (prep_fn Q h))). rewrite R.
    change (resolve_body h) with (body (resolve_fn h)). rewrite Rh. change (params (prep_fn Q h)) with (params h).
    change (body (prep_fn Q h)) with (prep_l Q (infer Q h) (ret h) (body h) (mkTI (params h) [] [])).
    apply (@keeps_body (prep P) Q (names_max Q)); [|exact (proj2 (names_in _ _ F))].
    intros f L. change (prep P) with (prep_res Q). rewrite (find_prep _ L). destruct (find_fn Q f); reflexivity. }
  rewrite In. reflexivity. Qed.

(** THE TRACES.  The prepared programme has the traces of the programme: the same fuel, the same choices.  [wf P] is what the typing of the run
    rests on *)
Theorem tr_of_prep : forall P entry fuel chs, wf P entry = true -> tr_of (prep P) entry fuel chs = tr_of P entry fuel chs.
Proof.
  intros P entry fuel chs W. unfold tr_of, trace_of. rewrite prep_res_resolved. change (map resolve_fn P) with (res_prog P).
  set (Q := res_prog P). f_equal.
  assert (E : strip (snd (trun (prep P) entry fuel chs)) = strip (snd (trun Q entry fuel chs)) \/ evs (snd (trun (prep P) entry fuel chs)) = evs (snd (trun Q entry fuel chs))).
  2:{ destruct E as [E|E]; [exact (f_equal evs E)|exact E]. }
  unfold trun. rewrite prep_snum. fold Q. change (prep P) with (prep_res Q).
  destruct (le_lt_dec entry (names_max Q)) as [Le|Gt].
  - rewrite (find_prep _ Le). destruct (find_fn Q entry) as [m|] eqn:F; [|left; reflexivity]. cbn [option_map]. left.
    assert (Env : env_for (prep_res Q) (prep_fn Q m) = env_for Q m).
    { unfold env_for. change (params (prep_fn Q m)) with (params m). change (ret (prep_fn Q m)) with (ret m).
      pose proof (prep_frame P entry F) as T. fold Q in T. change (prep P) with (prep_res Q) in T. rewrite T. reflexivity. }
    rewrite Env. change (groot (prep_fn Q m)) with (groot m).
    change (SBlk (body (prep_fn Q m))) with (SBlk (prep_l Q (infer Q m) (ret m) (body m) (mkTI (params m) [] []))). rewrite <- prep_blk.
    destruct (@root_typed _ P entry m W F) as (Ty & Bo & Pm).
    assert (Nk0 : nd (env_for Q m)) by (unfold nd; change (ev (env_for Q m)) with (map (fun p : nat * ty => (fst p, VDead)) (params m)); change (eo (env_for Q m)) with (@nil (nat * nat)); rewrite Pm; split; constructor).
    assert (Po : prog_ok Q) by exact (@wf_prog_ok _ P entry W).
    assert (Qst : forall n h, find_fn Q n = Some h -> Stat h) by (intros n h H9; exact (find_resolved P n H9)).
    refine (proj2 (@all_sim Q (prep_res Q) (names_max Q) (@find_prep Q) _ _ Po fuel (infer Q m) (ret m) _ (SBlk (body m)) _ (env_for Q m) (groot m) (groot m) _ Nk0 eq_refl eq_refl _ Bo Ty (TyH_init _ _))).
    + intros g h H. apply cmx_Forall. exact (proj2 (names_in _ _ H)).
    + intros g h H. pose proof (prep_frame P g H) as T. exact T.
    + cbn [calls_max]. rewrite cmx_go. exact (proj2 (names_in _ _ F)).
  - right. assert (N : find_fn Q entry = None).
    { destruct (find_fn Q entry) eqn:F; [|reflexivity]. destruct (names_in _ _ F). lia. }
    rewrite N. unfold prep_res, find_fn.
    assert (A : forall l, (forall x, In x l -> In x Q) -> find (fun x => Nat.eqb (fname x) entry) (map (prep_fn Q) l ++ [keeper Q]) =
                if Nat.eqb (S (names_max Q)) entry then Some (keeper Q) else None).
    { induction l as [|x r IH]; intro H; [reflexivity|]. cbn [map app find]. change (fname (prep_fn Q x)) with (fname x).
      destruct (Nat.eqb_spec (fname x) entry) as [Ex|_]; [|apply IH; intros; apply H; right; assumption].
      exfalso. assert (Z : find_fn Q entry <> None).
      { unfold find_fn. intro Y. apply (find_none _ _ Y x) in H; [|left; reflexivity]. rewrite Ex, Nat.eqb_refl in H. discriminate H. }
      exact (Z N). }
    rewrite (A Q (fun x I => I)). destruct (Nat.eqb (S (names_max Q)) entry); [|reflexivity].
    destruct fuel as [|[|f]]; try reflexivity; cbn [snd]; unfold keeper; cbn [body]; destruct (snum_prog Q); reflexivity. Qed.

(** SAFETY.  It is enough that the prepared programme be well formed and sound *)
Theorem prep_safe : forall P entry fuel chs n, wf P entry = true -> wf (prep P) entry = true -> sound_programme (prep P) entry ->
  honest_tr (firstn n (tr_of P entry fuel chs)) -> safe_tr (firstn n (tr_of P entry fuel chs)).
Proof. intros P entry fuel chs n W0 W S. rewrite <- (tr_of_prep P entry fuel chs W0). exact (@whole_safe _ (prep P) entry fuel chs n W S). Qed.
(** ... and it is accepted with its invocations unfolded, and each invocation keeps the contract of its signature *)
Theorem prep_calls : forall P entry, wf (prep P) entry = true -> sound_programme (prep P) entry ->
  check_inline (prep P) no_dtor entry = None /\ contract_all_b (prep P) no_dtor entry = true.
Proof. intros P entry W S. exact (@whole_calls _ (prep P) entry W S). Qed.
End WithTable.

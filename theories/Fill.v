(** Fill.v -- calls without arguments, result and routes may be written before any statement of an accepted body: it stays accepted ([fill_ok]).  Such a
    call is what external or airside code does at that point.  With it a managed reference is loaded from a cell that was last filled with bytes or with
    a [%]: the call makes, from [%], a reference that the run vouches for and leaves it in the cell, and the load yields a reference of its own
    ([FillExamples]).  The body has one such call at its beginning: that immortal storage is one thing at every depth (M.4.1.8) is written so. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Ways Check Wf ModuleInline Resolve FactMaps CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk InstanceAccept CallContract Trace TraceSem Honest OwnNames InstanceWrite InstanceWritten KurtTypes.
From Staccato Require WalkCounters.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ====================== what a body records only grows ====================== *)
Definition mo (w w':facts) : Prop := incl (fE_ w) (fE_ w') /\ incl (fC w) (fC w').
Lemma mo_refl : forall w, mo w w. Proof. split; apply incl_refl. Qed.
Lemma mo_trans : forall a b c, mo a b -> mo b c -> mo a c. Proof. intros a b c [A B] [C D]. split; eapply incl_tran; eassumption. Qed.
Lemma mo_same : forall w w', fE_ w' = fE_ w -> fC w' = fC w -> mo w w'. Proof. intros w w' A B. split; rewrite ?A, ?B; apply incl_refl. Qed.
Lemma mo_E : forall e w, mo w (with_E e w). Proof. intros. split; [apply incl_appl, incl_refl|apply incl_refl]. Qed.
Lemma mo_C : forall c w, mo w (with_C c w). Proof. intros. split; [apply incl_refl|apply incl_appl, incl_refl]. Qed.
Lemma mo_acc : forall w b p m, mo w (acc w b p m). Proof. intros. apply mo_same; reflexivity. Qed.
Lemma mo_define : forall F w v, mo w (snd (s1_define F w v)). Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); [apply mo_acc|apply mo_refl]. Qed.
Lemma mo_move : forall F w v d, mo w (s9_moveread F w v d). Proof. intros. apply mo_acc. Qed.
Lemma mo_put : forall F w u d c b, mo w (s3_put F w u d c b).
Proof. intros. unfold s3_put. eapply mo_trans; [apply mo_E|]. unfold s1_decay. destruct (vtype F u) as [[| |[] s]|]; try apply mo_refl; destruct d as [[| |[] s']|]; try apply mo_refl; apply mo_same; reflexivity. Qed.
Lemma mo_ret : forall F b l w, mo w (fold_left (ret_one F b) l w).
Proof. intros F b l. induction l as [|iv l IH]; intro w; [apply mo_refl|]. cbn [fold_left]. eapply mo_trans; [|apply IH]. unfold ret_one. eapply mo_trans; [apply mo_move|]. destruct (fR F); [apply mo_put|apply mo_refl]. Qed.
Lemma mo_recv : forall R l F w, mo w (snd (fold_left (recv_one R) l (F,w))).
Proof. intros R l. induction l as [|x l IH]; intros F w; [apply mo_refl|]. cbn [fold_left]. unfold recv_one at 2. pose proof (mo_define F w x) as D. destruct (s1_define F w x) as [F1 w1]. cbn [snd] in D. eapply mo_trans; [exact D|]. eapply mo_trans; [apply mo_E|]. apply IH. Qed.
Lemma mo_call : forall P dt n F w d f a b, mo w (snd (call_f P dt false n F w d f a b)).
Proof. intros P dt n F w d f a b. unfold call_f. rewrite call_sig0. cbn [call_s]. destruct (find_fn P f) as [h|]; [|apply mo_same; reflexivity]. cbv zeta.
  eapply mo_trans; [|apply mo_recv]. eapply mo_trans; [|apply mo_C]. eapply mo_trans; [|apply mo_same; reflexivity]. eapply mo_trans; [|apply mo_E].
  match goal with |- mo _ (fold_left ?g _ _) => assert (A : forall l0 w0, mo w0 (fold_left g l0 w0)) end.
  { intro l. induction l as [|[[p pt] x] l IH]; intro w0; [apply mo_refl|]. cbn [fold_left]. eapply mo_trans; [|apply IH]. eapply mo_trans; [apply mo_move|]. eapply mo_trans; [apply mo_C|]. apply mo_put. }
  eapply mo_trans; [|apply A]. destruct (nodup_b _); [apply mo_refl|apply mo_same; reflexivity]. Qed.
Lemma mo_leaf : forall P dt n s r b F w, mo w (snd (s_leaf dt (call_f P dt false n) s r b F w)).
Proof. intros P dt n s r b F w.
  destruct s; cbn [s_leaf]; try apply mo_refl; try (apply mo_same; reflexivity); try apply mo_define.
  - cbn [snd]. apply (note_obj_inv (mo w)); [intros c w0 H; exact (mo_trans _ _ _ H (mo_C c w0))|auto|auto|apply mo_refl].
  - assert (Th : forall q w0, mo w0 (fold_left (fun w q => acc w (rbase (s4_resolve F w0 p)) q MR) q w0)) by (intros q w0; generalize (rbase (s4_resolve F w0 p)); revert w0; induction q as [|x q IH]; intros w0 bb; [apply mo_refl|]; cbn [fold_left]; eapply mo_trans; [apply mo_acc|apply IH]).
    assert (K : forall k0, mo w (snd (let r0 := s4_resolve F w p in let ex := kx k0 in let w1 := if ex && base_eqb (rbase r0) BStat then with_bad w else w in let own := nacc w1 in
        let w2 := acc w1 (rbase r0) (rpath r0) (md_of k0) in let '(F1, w3) := s1_define F w2 v in let w4 := with_E (s3_through (rthru r0) (Rule.V (vhid F1 v) 0)) w3 in
        let w5 := with_E (s3_copy (Rule.behind p (rcont r0)) [Rule.V (vhid F1 v) 1; Rule.V (vhid F1 v) 2; Rule.V (vhid F1 v) 2]) w4 in let w5 := with_E (Rule.at_static p (Rule.vnodes F1 v)) w5 in (F1, s4_hold w5 (rbase r0) (rpath r0) k0 (Rule.V (vhid F1 v) 0) b (rborn r0) own)))).
    { intro k0. cbv zeta. match goal with |- context [s1_define F ?w0 v] => pose proof (mo_define F w0 v) as D; assert (D0 : mo w w0) by (destruct (kx k0 && _); apply mo_same; reflexivity); destruct (s1_define F w0 v) as [F1 w3] end.
      cbn [snd] in *. eapply mo_trans; [exact D0|]. eapply mo_trans; [exact D|]. eapply mo_trans; [apply mo_E|]. eapply mo_trans; [apply mo_E|]. eapply mo_trans; [apply mo_E|]. apply mo_same; reflexivity. }
    destruct k; [exact (K KX)|exact (K KM)|exact (K KS)| |exact (K KN)]. apply (mo_trans _ (s7_read_through F w p)); [apply Th|apply mo_define].
  - cbv zeta. pose proof (mo_define F (s9_moveread F w w0 (vtype F v)) v) as D. destruct (s1_define F _ v) as [F1 w1]. cbn [snd] in *. eapply mo_trans; [apply mo_move|]. eapply mo_trans; [exact D|apply mo_put].
  - cbv zeta. match goal with |- context [s1_define F ?w0 v] => pose proof (mo_define F w0 v) as D; assert (D0 : mo w w0) by (destruct (excl_ty _ && _); apply mo_same; reflexivity); destruct (s1_define F w0 v) as [F1 w3] end.
    cbn [snd] in *. eapply mo_trans; [exact D0|]. eapply mo_trans; [exact D|]. eapply mo_trans; [apply mo_E|]. destruct (decays_ty _ _); [|apply mo_refl]. eapply mo_trans; [apply mo_E|apply mo_same; reflexivity].
  - eapply mo_trans; [apply mo_move|]. eapply mo_trans; [apply mo_acc|apply mo_put].
  - eapply mo_trans; [apply mo_move|]. eapply mo_trans; [apply mo_acc|apply mo_put].
  - pose proof (mo_define F (acc w BStat [] MR) v) as D. destruct (s1_define F _ v) as [F1 w1]. cbn [snd] in *. eapply mo_trans; [apply mo_acc|]. eapply mo_trans; [exact D|apply mo_E].
  - eapply mo_trans; [apply mo_acc|apply mo_define].
  - destruct m; try (apply mo_same; reflexivity). destruct (base_eqb _ _); apply mo_same; reflexivity.
  - apply mo_ret.
  - apply mo_call.
  - cbn [snd]. apply (end_obj_inv (mo w)); [intros c w0 H; exact (mo_trans _ _ _ H (mo_C c w0))|auto|auto|auto|apply mo_refl]. Qed.
Lemma mo_ended : forall P F w b s r D, mo w (s5_ended P F w b s r D).
Proof. intros P F w b s r D. unfold s5_ended. revert w. induction D as [|v D IH]; intro w; [apply mo_refl|]. cbn [fold_left]. eapply mo_trans; [|apply IH]. destruct (ends_here _ _ _ _ _); [apply mo_C|apply mo_refl]. Qed.
Lemma mo_walk : forall P dt n l b D F w, mo w (snd (walk_list P dt (call_f P dt false n) (walk_s P dt (call_f P dt false n)) l b D F w)).
Proof. intros P dt n. set (c := call_f P dt false n).
  assert (L : forall l, Forall (fun s => forall b F w, mo w (snd (walk_s P dt c s b F w))) l -> forall b D F w, mo w (snd (walk_list P dt c (walk_s P dt c) l b D F w))).
  { intros l H. induction H as [|s r Hs _ IH]; intros b D F w; [apply mo_refl|].
    assert (Lf : compound s = false -> (forall v t, s <> SDecl v t) -> mo w (snd (walk_list P dt c (walk_s P dt c) (s :: r) b D F w))).
    { intros Cs Nd. assert (E : walk_list P dt c (walk_s P dt c) (s :: r) b D F w = let w0 := s5_ended P F (tickw w) b s r D in let '(F1,w1) := s_leaf dt c s r b F w0 in walk_list P dt c (walk_s P dt c) r b D F1 w1).
      { destruct s; try discriminate Cs; try reflexivity. exfalso. exact (Nd _ _ eq_refl). }
      rewrite E. cbv zeta. pose proof (mo_leaf P dt n s r b F (s5_ended P F (tickw w) b s r D)) as M. fold c in M. destruct (s_leaf dt c s r b F _) as [F1 w1]. cbn [snd] in M.
      eapply mo_trans; [apply (mo_same w (tickw w)); reflexivity|]. eapply mo_trans; [apply mo_ended|]. eapply mo_trans; [exact M|apply IH]. }
    assert (Cp : compound s = true -> mo w (snd (walk_list P dt c (walk_s P dt c) (s :: r) b D F w))).
    { intro Cs. assert (E : walk_list P dt c (walk_s P dt c) (s :: r) b D F w = let '(F1,w1) := walk_s P dt c s b F w in walk_list P dt c (walk_s P dt c) r b D F1 (s5_ended P F1 w1 b s r D)) by (destruct s; try discriminate Cs; reflexivity).
      rewrite E. pose proof (Hs b F w) as M. destruct (walk_s P dt c s b F w) as [F1 w1]. cbn [snd] in M. eapply mo_trans; [exact M|]. eapply mo_trans; [apply mo_ended|apply IH]. }
    destruct (compound s) eqn:Cs; [apply Cp; reflexivity|]. destruct s; try (apply Lf; [reflexivity|discriminate]). cbn [walk_list]. unfold s5_declare. eapply mo_trans; [|apply IH]. destruct (s5_early P F r v); [apply mo_refl|apply mo_C]. }
  assert (A : forall s b F w, mo w (snd (walk_s P dt c s b F w))).
  2:{ intros l b D F w. apply L, Forall_forall. intros s _. apply A. }
  apply (stmt_ind_l (fun s => forall b F w, mo w (snd (walk_s P dt c s b F w)))). intro s.
  assert (Sub : forall l lp b F w, Forall (fun s => forall b F w, mo w (snd (walk_s P dt c s b F w))) l ->
     mo w (snd (let i := fnblk w in let w0 := open_blk (Some b) lp (S (fpos w)) w in let '(F0,w1) := walk_list P dt c (walk_s P dt c) l i [] F w0 in (F0, close_blk i w1)))).
  { intros l lp b F w H. cbv zeta. pose proof (L l H (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as M. destruct (walk_list P dt c _ l _ _ _ _) as [F0 w1]. cbn [snd] in *. eapply mo_trans; [|eapply mo_trans; [exact M|]]; apply mo_same; reflexivity. }
  destruct s; try (intros b0 F w1; apply mo_same; reflexivity).
  - intros Ha Hb b0 F w. cbn [walk_s]. pose proof (Sub a false b0 F w Ha) as M1. cbv zeta in M1. destruct (walk_list P dt c (walk_s P dt c) a _ _ _ _) as [F1 w1]. cbn [snd] in M1.
    pose proof (Sub b false b0 F1 (close_blk (fnblk w) w1) Hb) as M2. cbv zeta in M2.
    destruct (walk_list P dt c (walk_s P dt c) b _ _ _ _) as [F2 w2]. cbn [snd] in *. eapply mo_trans; [exact (mo_trans _ _ _ M1 M2)|apply mo_same; reflexivity].
  - intros Ha b0 F w. cbn [walk_s]. pose proof (Sub b true b0 F w Ha) as M1. cbv zeta in M1 |- *. destruct (walk_list P dt c (walk_s P dt c) b _ _ _ _) as [F1 w1]. cbn [snd] in *.
    eapply mo_trans; [exact M1|apply mo_same; reflexivity].
  - intros Ha b0 F w. exact (Sub b false b0 F w Ha).
  - intros Ha b0 F w. cbn [walk_s]. pose proof (Sub b false b0 F w Ha) as M1. cbv zeta in M1 |- *. destruct (walk_list P dt c (walk_s P dt c) b _ _ _ _) as [F1 w1]. cbn [snd] in M1.
    cbn [snd]. eapply mo_trans; [exact M1|apply mo_same; reflexivity]. Qed.

(* ====================== the body with the calls written in ====================== *)
Definition before (s:stmt) : bool := match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SDecl _ _ | SObj _ _ => false | _ => true end.
Definition idle_call (f:nat) : stmt := SCall [] f [].
Section Fill.
(** the subroutines that are called before a statement, in order *)
Variable w : stmt -> list nat.
Definition wk (s:stmt) : list nat := if before s then w s else [].
Fixpoint fs (s:stmt) : stmt :=
  let go := fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => map idle_call (wk x) ++ fs x :: go r end in
  match s with SIf a b => SIf (go a) (go b) | SLoop b => SLoop (go b) | SBlk b => SBlk (go b) | SLab l b => SLab l (go b) | _ => s end.
Definition fl (l:list stmt) : list stmt := flat_map (fun x => map idle_call (wk x) ++ [fs x]) l.
Lemma fl_go : forall l, (fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => map idle_call (wk x) ++ fs x :: go r end) l = fl l.
Proof. induction l as [|x r IH]; [reflexivity|]. rewrite IH. unfold fl. cbn [flat_map]. rewrite <- app_assoc. reflexivity. Qed.
Lemma fs_if : forall a b, fs (SIf a b) = SIf (fl a) (fl b). Proof. intros. cbn [fs]. rewrite !fl_go. reflexivity. Qed.
Lemma fs_loop : forall b, fs (SLoop b) = SLoop (fl b). Proof. intros. cbn [fs]. rewrite !fl_go. reflexivity. Qed.
Lemma fs_blk : forall b, fs (SBlk b) = SBlk (fl b). Proof. intros. cbn [fs]. rewrite !fl_go. reflexivity. Qed.
Lemma fs_lab : forall l b, fs (SLab l b) = SLab l (fl b). Proof. intros. cbn [fs]. rewrite !fl_go. reflexivity. Qed.
Lemma fs_simp : forall s, simp s -> fs s = s. Proof. intros s H. destruct s; try destruct H; reflexivity. Qed.
Lemma fl_cons : forall x r, fl (x :: r) = map idle_call (wk x) ++ fs x :: fl r.
Proof. intros. unfold fl. cbn [flat_map]. rewrite <- app_assoc. reflexivity. Qed.
(** the calls of the new body in order: is it one of those written in *)
Fixpoint fg (s:stmt) : list bool :=
  let go := fix go (l:list stmt) : list bool := match l with [] => [] | x::r => map (fun _ => true) (wk x) ++ fg x ++ go r end in
  match s with SCall _ _ _ => [false] | SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b | _ => [] end.
Definition fgl (l:list stmt) : list bool := flat_map (fun x => map (fun _ => true) (wk x) ++ fg x) l.
Lemma fg_go : forall l, (fix go (l:list stmt) : list bool := match l with [] => [] | x::r => map (fun _ => true) (wk x) ++ fg x ++ go r end) l = fgl l.
Proof. induction l as [|x r IH]; [reflexivity|]. rewrite IH. unfold fgl. cbn [flat_map]. rewrite <- app_assoc. reflexivity. Qed.

(* ---------- the two programmes ---------- *)
Variables (P P':prog) (g:fn).
Abbreviation ti := (infer P g).
(** the calls of the body: each has its subroutine, with as many arguments as parameters; its receivers are different variables *)
Definition call_ok (s:stmt) : bool := match s with SCall d f a => nodup_b d && match find_fn P f with Some h => Nat.eqb (length a) (length (params h)) | None => false end | _ => true end.
Fixpoint calls_ok (s:stmt) : bool := match s with SIf a b => forallb calls_ok a && forallb calls_ok b | SLoop b | SBlk b | SLab _ b => forallb calls_ok b | _ => call_ok s end.
Hypothesis Cl : forallb calls_ok (body g) = true.
Hypothesis Same : forall f h, find_fn P f = Some h -> exists h', find_fn P' f = Some h' /\ params h' = params h /\ ret h' = ret h /\ routes h' = routes h.
Hypothesis Idle : forall s f, In f (w s) -> exists h, find_fn P' f = Some h /\ params h = [] /\ s12_routes h = [].
Definition g1 : fn := mkFn' (fname g) (params g) (ret g) (routes g) (fl (body g)) (eroot g).

Lemma simp_or : forall s, simp s \/ comp s \/ (exists v t, s = SDecl v t).
Proof. intro s. destruct s; try (left; exact I); try (right; left; exact I). right. right. eauto. Qed.
Lemma same_routes : forall h h', params h' = params h -> ret h' = ret h -> routes h' = routes h -> s12_routes h' = s12_routes h.
Proof. intros h h' A B C. unfold s12_routes. rewrite A, B, C. reflexivity. Qed.
(* ---------- names and types ---------- *)
Lemma dn_fs : forall s, dnums (fs s) = dnums s.
Proof. assert (L : forall l, Forall (fun s => dnums (fs s) = dnums s) l -> flat_map dnums (fl l) = flat_map dnums l).
  { intros l H. induction H as [|s r Hs _ IH]; [reflexivity|]. rewrite fl_cons, flat_map_app. cbn [flat_map]. rewrite Hs, IH. replace (flat_map dnums (map idle_call (wk s))) with (@nil nat); [reflexivity|]. induction (wk s) as [|f l' IHl]; [reflexivity|exact IHl]. }
  apply (stmt_ind_l (fun s => dnums (fs s) = dnums s)). intro s. destruct s; try reflexivity.
  - intros Ha Hb. rewrite fs_if. change (flat_map dnums (fl a) ++ flat_map dnums (fl b) = flat_map dnums a ++ flat_map dnums b). rewrite (L a Ha), (L b Hb). reflexivity.
  - intros Ha. rewrite fs_loop. exact (L b Ha).
  - intros Ha. rewrite fs_blk. exact (L b Ha).
  - intros Ha. rewrite fs_lab. exact (L b Ha). Qed.
Lemma dn_fl : forall l, flat_map dnums (fl l) = flat_map dnums l.
Proof. induction l as [|s r IH]; [reflexivity|]. rewrite fl_cons, flat_map_app. cbn [flat_map]. rewrite dn_fs, IH. replace (flat_map dnums (map idle_call (wk s))) with (@nil nat); [reflexivity|]. induction (wk s) as [|f l' IHl]; [reflexivity|exact IHl]. Qed.
Lemma infer_app : forall Q a b ti0, infer_b Q (a ++ b) ti0 = infer_b Q b (infer_b Q a ti0).
Proof. intros Q a. induction a as [|x a IH]; intros b ti0; [reflexivity|]. cbn [app infer_b]. apply IH. Qed.
Lemma infer_idle : forall Q l ti0, infer_b Q (map idle_call l) ti0 = ti0.
Proof. intros Q l. induction l as [|f l IH]; intro ti0; [reflexivity|]. cbn [map infer_b]. apply IH. Qed.
Lemma infer_leaf_same : forall s ti0, call_ok s = true -> infer_leaf P' s ti0 = infer_leaf P s ti0.
Proof. intros s ti0 C. destruct s; try reflexivity. cbn [infer_leaf]. destruct dsts as [|v r]; [reflexivity|]. cbn [call_ok] in C. apply andb_prop in C as [_ C]. destruct (find_fn P f) as [h|] eqn:E; [|discriminate C].
  destruct (Same f h E) as (h' & -> & _ & R & _). rewrite R. reflexivity. Qed.
Lemma infer_fs : forall s, calls_ok s = true -> forall ti0, infer_s P' (fs s) ti0 = infer_s P s ti0.
Proof. assert (L : forall l, Forall (fun s => calls_ok s = true -> forall ti0, infer_s P' (fs s) ti0 = infer_s P s ti0) l -> forallb calls_ok l = true -> forall ti0, infer_b P' (fl l) ti0 = infer_b P l ti0).
  { intros l H. induction H as [|s r Hs _ IH]; intros C ti0; [reflexivity|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2]. rewrite fl_cons, infer_app, infer_idle. cbn [infer_b]. rewrite (Hs C1), (IH C2). reflexivity. }
  apply (stmt_ind_l (fun s => calls_ok s = true -> forall ti0, infer_s P' (fs s) ti0 = infer_s P s ti0)). intro s. destruct s; try (intros C ti0; exact (infer_leaf_same _ ti0 C)).
  - intros Ha Hb C ti0. cbn [calls_ok] in C. apply andb_prop in C as [C1 C2]. rewrite fs_if, !infer_if, (L a Ha C1), (L b Hb C2). reflexivity.
  - intros Ha C ti0. cbn [calls_ok] in C. rewrite fs_loop. change (infer_s P' (SBlk (fl b)) ti0 = infer_s P (SBlk b) ti0). rewrite !infer_blk. exact (L b Ha C ti0).
  - intros Ha C ti0. cbn [calls_ok] in C. rewrite fs_blk, !infer_blk. exact (L b Ha C ti0).
  - intros Ha C ti0. cbn [calls_ok] in C. rewrite fs_lab. change (infer_s P' (SBlk (fl b)) ti0 = infer_s P (SBlk b) ti0). rewrite !infer_blk. exact (L b Ha C ti0). Qed.
Lemma infer_fl : forall l, forallb calls_ok l = true -> forall ti0, infer_b P' (fl l) ti0 = infer_b P l ti0.
Proof. induction l as [|s r IH]; intros C ti0; [reflexivity|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2]. rewrite fl_cons, infer_app, infer_idle. cbn [infer_b]. rewrite (infer_fs s C1), (IH C2). reflexivity. Qed.
Hypothesis Own : own_b g = true.
Lemma own_facts : resolve_fn g1 = g1 /\ resolve_body g1 = body g1 /\ resolve_body g = body g.
Proof. unfold own_b in Own. cbv zeta in Own. apply andb_prop in Own as [A B]. apply nodup_iff in A. rewrite forallb_forall in B.
  assert (D : map fst (params g1) ++ flat_map dnums (body g1) = map fst (params g) ++ flat_map dnums (body g)) by (cbn [g1 params body]; rewrite dn_fl; reflexivity).
  destruct (own_resolved g1) as [R1 R2]; [rewrite D; exact A|rewrite D; intros v I; apply negb_true_iff, (B v I)|]. split; [exact R1|]. split; [exact R2|].
  apply own_resolved; [exact A|]. intros v I. apply negb_true_iff, (B v I). Qed.
Lemma infer_g1 : infer P' g1 = ti.
Proof. destruct own_facts as (_ & R1 & R2). unfold infer. rewrite R1, R2. exact (infer_fl _ Cl _). Qed.

(* ---------- the relation ---------- *)
Abbreviation vs1 := (fun v:nat => [v]).
Abbreviation am1 := (fun (_ p:nat) => p).
Definition ins1 (k:nat) : bool := match k with 0 => false | S j => nth j (fgl (body g)) false end.
Fixpoint tm1 (k:nat) : nat := match k with 0 => 0 | S j => if ins1 j then tm1 j else S (tm1 j) end.
Abbreviation NV := (fun _:nat => False).
Lemma emp_trans : forall F F' s v, call_ok s = true -> InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' -> transfers P' F' s v = transfers P F s v.
Proof. intros F F' s v C [A B] [A' B']. unfold transfers, isx, vtype. rewrite A, B, A', B'. destruct s; try reflexivity. cbn [call_ok] in C. apply andb_prop in C as [_ C]. destruct (find_fn P f) as [h|] eqn:E; [|discriminate C].
  destruct (Same f h E) as (h' & -> & Q & _). rewrite Q. reflexivity. Qed.
Lemma idle_ways : forall t ws k, (forall f, t (idle_call f) = false) -> list_by t (map idle_call ws) k = match k with None => true | Some _ => false end.
Proof. intros t ws k H. induction ws as [|f ws IH]; [reflexivity|]. cbn [map]. change (list_by t ((idle_call f) :: map idle_call ws) k = match k with None => true | Some _ => false end).
  change ((match k with Some _ => leaves_by t (idle_call f) k | None => false end) || (leaves_by t (idle_call f) None && list_by t (map idle_call ws) k) = match k with None => true | Some _ => false end).
  rewrite IH. cbn [leaves_by idle_call]. change (SCall [] f []) with (idle_call f). rewrite H. destruct k; reflexivity. Qed.
Lemma ways_fs : forall s, calls_ok s = true -> forall F F' v, InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' ->
  forall k, leaves_by (fun m => transfers P' F' m v) (fs s) k = leaves_by (fun m => transfers P F m v) s k.
Proof. assert (L : forall l, Forall (fun s => calls_ok s = true -> forall F F' v, InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' -> forall k, leaves_by (fun m => transfers P' F' m v) (fs s) k = leaves_by (fun m => transfers P F m v) s k) l -> forallb calls_ok l = true ->
     forall F F' v, InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' -> forall k, list_by (fun m => transfers P' F' m v) (fl l) k = list_by (fun m => transfers P F m v) l k).
  { intros l H. induction H as [|s r Hs _ IH]; intros C F F' v T T' k; [reflexivity|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2].
    assert (Id : forall f, transfers P' F' (idle_call f) v = false) by (intro f; unfold transfers, idle_call; destruct (find_fn P' f); apply andb_false_r).
    rewrite fl_cons, by_app, !idle_ways by exact Id. replace (match k with Some _ => match k with Some _ => false | None => true end | None => false end) with false by (destruct k; reflexivity). cbn [orb andb].
    change (fs s :: fl r) with ([fs s] ++ fl r). change (s :: r) with ([s] ++ r). rewrite !by_app, !by_one, !(Hs C1 F F' v T T'), (IH C2 F F' v T T' k). reflexivity. }
  apply (stmt_ind_l (fun s => calls_ok s = true -> forall F F' v, InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' -> forall k, leaves_by (fun m => transfers P' F' m v) (fs s) k = leaves_by (fun m => transfers P F m v) s k)). intro s.
  assert (Lf : compound s = false -> fs s = s -> calls_ok s = true -> forall F F' v, InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' -> forall k, leaves_by (fun m => transfers P' F' m v) (fs s) k = leaves_by (fun m => transfers P F m v) s k).
  { intros Cs E C F F' v T T' k. rewrite E. apply leaves_ext. intros x I _. assert (x = s) as -> by (destruct s; try discriminate Cs; destruct I as [I|[]]; symmetry; exact I).
    apply emp_trans; try assumption. destruct s; try discriminate Cs; exact C. }
  destruct s; try (apply Lf; reflexivity); clear Lf.
  - intros Ha Hb C F F' v T T' k. cbn [calls_ok] in C. apply andb_prop in C as [C1 C2]. rewrite fs_if, !by_if, (L a Ha C1 F F' v T T'), (L b Hb C2 F F' v T T'). reflexivity.
  - intros Ha C F F' v T T' k. cbn [calls_ok] in C. rewrite fs_loop, !by_loop, (L b Ha C F F' v T T'). reflexivity.
  - intros Ha C F F' v T T' k. cbn [calls_ok] in C. rewrite fs_blk, !by_blk. exact (L b Ha C F F' v T T' k).
  - intros Ha C F F' v T T' k. cbn [calls_ok] in C. rewrite fs_lab, !by_lab, !(L b Ha C F F' v T T'). reflexivity. Qed.
Lemma emp_fs : forall s, calls_ok s = true -> forall F F' v, InstanceWalk.typed ti (ret g) F -> typed' ti (ret g) F' -> s5_empties P' F' (fs s) v = s5_empties P F s v.
Proof. intros s C F F' v T T'. unfold s5_empties. rewrite (ways_fs s C F F' v T T'). reflexivity. Qed.
Lemma names_fs : forall s v, (In v (st_defs (fs s)) <-> In v (st_defs s)) /\ (In v (st_uses (fs s)) <-> In v (st_uses s)).
Proof. assert (L : forall l, Forall (fun s => forall v, (In v (st_defs (fs s)) <-> In v (st_defs s)) /\ (In v (st_uses (fs s)) <-> In v (st_uses s))) l ->
     forall v, (In v (flat_map st_defs (fl l)) <-> In v (flat_map st_defs l)) /\ (In v (flat_map st_uses (fl l)) <-> In v (flat_map st_uses l))).
  { intros l H v. induction H as [|s r Hs _ IH]; [split; reflexivity|]. rewrite fl_cons, !flat_map_app. cbn [flat_map]. rewrite !in_app_iff. destruct (Hs v) as [A B]. destruct IH as [C D]. rewrite A, B, C, D.
    assert (N : ~ In v (flat_map st_defs (map idle_call (wk s))) /\ ~ In v (flat_map st_uses (map idle_call (wk s)))) by (induction (wk s) as [|f l' IHl]; [split; intros []|exact IHl]). tauto. }
  apply (stmt_ind_l (fun s => forall v, (In v (st_defs (fs s)) <-> In v (st_defs s)) /\ (In v (st_uses (fs s)) <-> In v (st_uses s)))). intro s. destruct s; try (intro v0; split; reflexivity).
  - intros Ha Hb v. rewrite fs_if. change (st_defs (SIf (fl a) (fl b))) with (flat_map st_defs (fl a) ++ flat_map st_defs (fl b)). change (st_uses (SIf (fl a) (fl b))) with (flat_map st_uses (fl a) ++ flat_map st_uses (fl b)).
    change (st_defs (SIf a b)) with (flat_map st_defs a ++ flat_map st_defs b). change (st_uses (SIf a b)) with (flat_map st_uses a ++ flat_map st_uses b). rewrite !in_app_iff.
    destruct (L a Ha v) as [A1 A2], (L b Hb v) as [B1 B2]. tauto.
  - intros Ha v. rewrite fs_loop. exact (L b Ha v).
  - intros Ha v. rewrite fs_blk. exact (L b Ha v).
  - intros Ha v. rewrite fs_lab. exact (L b Ha v). Qed.
Lemma mention_fs : forall s v, mentions (fs s) v = mentions s v /\ smem_ v (st_defs (fs s)) = smem_ v (st_defs s).
Proof. intros s v. destruct (names_fs s v) as [A B]. assert (E : forall a b:list nat, (In v a <-> In v b) -> smem_ v a = smem_ v b).
  { intros a b H. destruct (smem_ v a) eqn:X, (smem_ v b) eqn:Y; try reflexivity; [apply smem_iff in X; apply H, smem_iff in X|apply smem_iff in Y; apply H, smem_iff in Y]; congruence. }
  unfold mentions. rewrite (E _ _ A), (E _ _ B). split; reflexivity. Qed.
(** every name may be an object's, and any of them a variable's beside: both bodies have the same names *)
Definition OB : nat -> Prop := fun _ => True.
Definition PO : nat -> Prop := fun _ => False.
Lemma gpr_fs : forall s r, calls_ok s = true -> Gpr vs1 NV PO P P' ti ti (ret g) (ret g) r s [fs s].
Proof. intros s r C F F' v x T T' [<-|[]] _. destruct (mention_fs s v) as [M D]. pose proof (emp_fs s C F F' v T T') as E. right. split; [left; cbn [existsb]; rewrite M, orb_false_r; reflexivity|]. split.
  - intros m [<-|[]] _ Em Dm. rewrite E in Em. rewrite D in Dm. auto.
  - intros _ Es Ds m [<-|[]] _. rewrite E, D. auto. Qed.
Lemma pair_id : forall a b, pair_ok a b a b. Proof. intros. split; [auto|]. split; [reflexivity|auto]. Qed.
Lemma rpl_id : forall p, rpl vs1 p = p. Proof. induction p as [o q|v q|c IH q]; cbn; [reflexivity|reflexivity|rewrite IH; reflexivity]. Qed.
Lemma singp_id : forall p, singp vs1 p. Proof. induction p as [o q|v q|c IH q]; cbn; [exact I|reflexivity|exact IH]. Qed.
Lemma flat_id : forall l:list nat, flat_map vs1 l = l. Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma ret_id : forall us i, retrel vs1 ti ti (ret g) (ret g) i i us.
Proof. induction us as [|v us IH]; intro i; cbn [retrel]; [exact I|]. split; [|split; [left; apply le_n|]].
  - intros [|k] x E; [injection E as <-; rewrite Nat.add_0_r; apply pair_id|destruct k; discriminate E].
  - cbn [length]. rewrite Nat.add_1_r. apply IH. Qed.
Lemma arg_id : forall n ps as_, length as_ = length ps -> argrel vs1 am1 ti ti n ps as_ ps.
Proof. intros n ps. induction ps as [|[p t] ps IH]; intros [|a as_] L; try discriminate L; [constructor|]. change ((p,t) :: ps) with ([(p,t)] ++ ps) at 2. apply arg_cons; [reflexivity|left; apply le_n| |apply IH; injection L as L; exact L].
  intros q x [E|[]]. injection E as <- <-. split; [reflexivity|apply pair_id]. Qed.
Lemma ksl_id : forall s, ksl (fun p => p) s = s. Proof. intros [| |]; reflexivity. Qed.
Lemma leaf_id : forall n k s, simp s -> calls_ok s = true -> ((exists d f a, s = SCall d f a) -> ins1 k = false) -> xst vs1 am1 ins1 NV OB PO P P' ti ti (ret g) (ret g) n k s [s].
Proof. intros n k s Sm C Hi. destruct s as [v t|p|p|v kd p|v u|v p|p u|u|v|v|v u|v c|v kd r|m p|a b|a|a|us|d f a|r q|r q u|v kd r q|u|v t|xl xb|xe]; try destruct Sm.
  - apply X_obj. exact I.
  - rewrite <- (rpl_id p) at 2. apply X_set, singp_id.
  - rewrite <- (rpl_id p) at 2. apply X_read, singp_id.
  - pose proof (rpl_id p) as Q. rewrite <- Q at 2. change v with (rn vs1 v) at 2. apply X_ref; [reflexivity|apply singp_id].
  - change [SCopy v u] with (map (fun ab => SCopy (fst ab) (snd ab)) (combine (vs1 v) (vs1 u))). apply X_copy; [reflexivity|left; apply le_n|]. intros a b [E|[]]. injection E as <- <-. apply pair_id.
  - assert (Q : [SLoad v p] = [] ++ map (fun xs => SLoad (fst xs) (ext (rpl vs1 p) (snd xs))) (combine (vs1 v) [[]])) by (cbn; rewrite ext_nil, rpl_id; reflexivity). rewrite Q.
    apply X_load; [reflexivity|apply singp_id|right; split; [apply le_n|intros s [<-|[]]; reflexivity]|left; reflexivity|]. intros x s [E|[]]. injection E as <- <-. rewrite ext_nil, rpl_id. split; [apply pair_id|auto].
  - assert (Q : [SStore p u] = map (fun xs => SStore (ext (rpl vs1 p) (snd xs)) (fst xs)) (combine (vs1 u) [[]]) ++ []) by (cbn; rewrite ext_nil, rpl_id; reflexivity). rewrite Q.
    apply X_store; [reflexivity|apply singp_id|right; split; [apply le_n|reflexivity]|left; reflexivity|]. intros x s [E|[]]. injection E as <- <-. rewrite ext_nil, rpl_id. apply pair_id.
  - change [SGst u] with [SGst (rn vs1 u)]. apply X_gst; [reflexivity|apply pair_id].
  - change [SGld v] with [SGld (rn vs1 v)]. apply X_gld. reflexivity.
  - change [SLit v] with [SLit (rn vs1 v)]. apply X_lit. reflexivity.
  - change [SUnm v u] with [SUnm (rn vs1 v) (rn vs1 u)]. apply X_unm; reflexivity.
  - change [SRaw v c] with [SRaw (rn vs1 v) c]. apply X_raw. reflexivity.
  - change [SMng v kd r] with [SMng (rn vs1 v) kd (rn vs1 r)]. apply X_mng; reflexivity.
  - rewrite <- (rpl_id p) at 2. apply X_acc, singp_id.
  - rewrite <- (flat_id us) at 2. apply X_ret, ret_id.
  - cbn [calls_ok call_ok] in C. apply andb_prop in C as [Nd C]. destruct (find_fn P f) as [h|] eqn:E; [|discriminate C]. apply Nat.eqb_eq in C. destruct (Same f h E) as (h' & E' & Q1 & Q2 & Q3).
    pose proof (same_routes h h' Q1 Q2 Q3) as Rs. assert (Q : [SCall d f a] = [SCall (flat_map vs1 d) f (flat_map vs1 a)]) by (rewrite !flat_id; reflexivity). rewrite Q.
    eapply X_call; [apply Hi; eauto|exact E|exact E'| | | | | | | |].
    + rewrite Q1. apply arg_id, C.
    + exact C.
    + rewrite flat_id. apply nodup_iff, Nd.
    + intros v x _ [<-|[]]. auto.
    + intros a0 b0 J. rewrite !ksl_id, <- Rs. exact J.
    + rewrite Rs. reflexivity.
    + intros F F' [A _] [A' _] Z. rewrite Q1, flat_id in Z. unfold isx, vtype in *. rewrite A. rewrite A' in Z. exact Z.
    + auto.
  - change [SRSet r q] with [SRSet (rn vs1 r) q]. apply X_rset. reflexivity.
  - change [SRPut r q u] with (map (fun xq => SRPut (rn vs1 r) (snd xq) (fst xq)) (combine (vs1 u) [q])). apply X_rput; [reflexivity|reflexivity|]. intros x [<-|[]]. auto.
  - change [SRTake v kd r q] with (map (fun xq => SRTake (fst xq) (fst (snd xq)) (rn vs1 r) (snd (snd xq))) (combine (vs1 v) [(kd,q)])). apply X_rtake; reflexivity.
  - apply X_kill_o.
  - apply X_exit. Qed.

Lemma ncl_app : forall a b, ncl (a ++ b) = ncl a + ncl b. Proof. intros a b. induction a as [|x a IH]; [reflexivity|]. cbn [app ncl]. rewrite IH. lia. Qed.
Lemma ncl_idle : forall l, ncl (map idle_call l) = length l. Proof. induction l as [|f l IH]; [reflexivity|]. cbn [map ncl length]. rewrite IH. reflexivity. Qed.
Lemma ncs_fs : forall s, ncs (fs s) = length (fg s).
Proof. assert (L : forall l, Forall (fun s => ncs (fs s) = length (fg s)) l -> ncl (fl l) = length (fgl l)).
  { intros l H. induction H as [|s r Hs _ IH]; [reflexivity|]. rewrite fl_cons, ncl_app, ncl_idle. cbn [ncl]. rewrite Hs, IH. unfold fgl. cbn [flat_map]. rewrite !length_app, length_map. lia. }
  apply (stmt_ind_l (fun s => ncs (fs s) = length (fg s))). intro s. destruct s; try reflexivity.
  - intros Ha Hb. rewrite fs_if, ncs_if, (L a Ha), (L b Hb). cbn [fg]. rewrite !fg_go, length_app. reflexivity.
  - intros Ha. rewrite fs_loop, ncs_loop, (L b Ha). cbn [fg]. rewrite fg_go. reflexivity.
  - intros Ha. rewrite fs_blk, ncs_blk, (L b Ha). cbn [fg]. rewrite fg_go. reflexivity. 
  - intros Ha. rewrite fs_lab. change (ncs (SLab l (fl b))) with (ncs (SBlk (fl b))). rewrite ncs_blk, (L b Ha). cbn [fg]. rewrite fg_go. reflexivity. Qed.
Lemma ncl_fl : forall l, ncl (fl l) = length (fgl l).
Proof. induction l as [|s r IH]; [reflexivity|]. rewrite fl_cons, ncl_app, ncl_idle. cbn [ncl]. rewrite ncs_fs, IH. unfold fgl. cbn [flat_map]. rewrite !length_app, length_map. lia. Qed.
Abbreviation XF := (xl vs1 am1 ins1 NV OB PO P P' ti ti (ret g) (ret g)).
Definition from (k:nat) (l:list bool) : Prop := exists a b, fgl (body g) = a ++ l ++ b /\ k = S (length a).
Lemma from_app : forall k l r, from k (l ++ r) -> from k l /\ from (k + length l) r.
Proof. intros k l r (a & b & E & ->). split; [exists a, (r ++ b); rewrite E, <- !app_assoc; auto|]. exists (a ++ l), b. rewrite E, <- !app_assoc, length_app. split; [reflexivity|lia]. Qed.
Lemma from_hd : forall k x l, from k (x :: l) -> ins1 k = x.
Proof. intros k x l (a & b & E & ->). cbn [ins1]. rewrite E, app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.
Definition Xs (s:stmt) : Prop := calls_ok s = true -> forall n k, from k (fg s) -> xst vs1 am1 ins1 NV OB PO P P' ti ti (ret g) (ret g) n k s [fs s].
Lemma xl_fl : forall l, Forall Xs l -> forallb calls_ok l = true -> forall n k, from k (fgl l) -> XF n k l (fl l).
Proof. intros l H. induction H as [|s r Hs _ IH]; intros C n k A; [apply xl_nil|]. cbn [forallb] in C. apply andb_prop in C as [C1 C2]. rewrite fl_cons. unfold fgl in A. cbn [flat_map] in A. rewrite <- app_assoc in A.
  assert (W : forall f, In f (wk s) -> before s = true /\ In f (w s)) by (intros f I; unfold wk in I; destruct (before s); [auto|destruct I]).
  revert W k A. induction (wk s) as [|f ws IHw]; intros W k A.
  - cbn [map app] in *. apply from_app in A as [A1 A2]. change (fs s :: fl r) with ([fs s] ++ fl r). apply xl_cons; [exact (Hs C1 n k A1)|exact (gpr_fs s r C1)|]. apply IH; [exact C2|]. cbn [ncl]. rewrite Nat.add_0_r, ncs_fs. exact A2.
  - cbn [map app] in *. destruct (W f (or_introl eq_refl)) as [B Iw]. destruct (Idle s f Iw) as (h & Eh & Ph & Rh).
    eapply xl_fill; [destruct s; try discriminate B; exact I|destruct s; try discriminate B; exact I|exact (from_hd _ _ _ A)|exact Eh|exact Ph|exact Rh|].
    apply IHw; [intros f0 I0; apply W; right; exact I0|]. change (true :: map (fun _ => true) ws ++ fg s ++ flat_map (fun x => map (fun _ => true) (wk x) ++ fg x) r) with ([true] ++ (map (fun _ => true) ws ++ fg s ++ flat_map (fun x => map (fun _ => true) (wk x) ++ fg x) r)) in A.
      apply from_app in A as [_ A]. cbn [length] in A. rewrite Nat.add_1_r in A. exact A. Qed.
Lemma xs_all : forall s, Xs s.
Proof. apply (stmt_ind_l Xs). intro s.
  assert (Lf : simp s -> Xs s). { intros Sm C n k A. rewrite (fs_simp s Sm). apply leaf_id; [exact Sm|exact C|]. intros (d & f & a & ->). exact (from_hd _ _ _ A). }
  destruct s; try (apply Lf; exact I); clear Lf.
  - intros Ha Hb C n k A. cbn [calls_ok] in C. apply andb_prop in C as [C1 C2]. rewrite fs_if. cbn [fg] in A. rewrite !fg_go in A. apply from_app in A as [A1 A2]. apply X_if; [exact (xl_fl a Ha C1 n k A1)|]. rewrite ncl_fl. exact (xl_fl b Hb C2 _ _ A2).
  - intros Ha C n k A. cbn [calls_ok] in C. rewrite fs_loop. cbn [fg] in A. rewrite fg_go in A. apply X_loop. exact (xl_fl b Ha C n k A).
  - intros Ha C n k A. cbn [calls_ok] in C. rewrite fs_blk. cbn [fg] in A. rewrite fg_go in A. apply X_blk. exact (xl_fl b Ha C n k A).
  - intros C n k A. change [fs (SDecl v t)] with (map (fun x => SDecl x ((fun _ => t) x)) (vs1 v)). apply X_decl. intros [].
  - intros Ha C n k A. cbn [calls_ok] in C. rewrite fs_lab. cbn [fg] in A. rewrite fg_go in A. apply X_lab. exact (xl_fl b Ha C n k A). Qed.

(* ====================== the body stays accepted ====================== *)
(** the body begins with a call that gives immortal storage its one depth *)
Lemma rel_g1 : instance_rel vs1 (fun v => v) am1 ins1 NV P P' g g1.
Proof. exists OB, PO. constructor.
  - exists (fun u => match find (fun p => Nat.eqb (fst p) u) (params g) with Some p => snd p | None => TInt end). cbn [g1 params].
    unfold own_b in Own. cbv zeta in Own. apply andb_prop in Own as [A _]. apply nodup_iff in A. apply nodup_split in A as [A _]. clear - A. 
    induction (params g) as [|[p t] ps IH]; [reflexivity|]. cbn [map fst] in A. apply NoDup_cons_iff in A as [A1 A2]. cbn [flat_map map app find fst]. rewrite Nat.eqb_refl. cbn [snd]. f_equal. rewrite (IH A2) at 1.
    apply flat_map_ext_in. intros [q u] I. cbn [map fst]. destruct (Nat.eqb_spec p q) as [->|_]; [exfalso; apply A1; exact (in_map fst _ _ I)|reflexivity].
  - intros p _ [].
  - rewrite infer_g1. cbn [g1 body ret]. apply xl_fl; [apply Forall_forall; intros s _; apply xs_all|exact Cl|]. exists [], []. rewrite app_nil_r. split; reflexivity.
  - intros a b a' b' J Ea Eb _ _. rewrite ksl_id in Ea, Eb. subst. exact J.
  - reflexivity.
  - intros v u []. Qed.
Definition lead_call : Prop := exists f0 h0 r, body g = SCall [] f0 [] :: r /\ find_fn P f0 = Some h0 /\ params h0 = [].
Lemma lead_facts : lead_call -> forall dt, (forall a b, In (a,b) (s10_routes [] [] HStat) -> depends (fE_ (fst (fst (facts_of P dt false g)))) a b) /\ In (mkC HStat 0 (inr None) None) (fC (fst (fst (facts_of P dt false g)))).
Proof. intros Lead dt. destruct Lead as (f0 & h0 & r & Eb & Ef & Ep). unfold facts_of. cbv zeta.
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  assert (S0 : In (mkC HStat 0 (inr None) None) (fC w0)) by (cbn; auto).
  assert (Pm : forall l F u, mo u (snd (fold_left (fun (Fw:Rule.frame*facts) (p:nat*ty) => let '(X1,w1) := Fw in let '(X1,w1) := s5_declare X1 w1 0 (bs (blook w1 0) - 1) (fst p) (s5_early P X1 (body g) (fst p)) in (fr_def X1 (fst p), w1)) l (F, u)))).
  { induction l as [|p l IH]; intros F u; [apply mo_refl|]. cbn [fold_left]. unfold s5_declare at 2. eapply mo_trans; [|apply IH]. destruct (s5_early P F (body g) (fst p)); [apply mo_refl|apply mo_C]. }
  unfold declare_params. pose proof (Pm (params g) (new_fr P g 0 (Some HRet) [fname g] (0,0)) w0) as M1. destruct (fold_left _ (params g) (_, w0)) as [F1 w1]. cbn [snd] in M1.
  match goal with |- context [fold_left ?h ?l w1] => assert (M2 : mo w1 (fold_left h l w1)) end.
  { match goal with |- mo w1 (fold_left ?h ?l w1) => generalize l; intro l0; generalize w1 end. induction l0 as [|pa l0 IH]; intro u; [apply mo_refl|]. cbn [fold_left]. eapply mo_trans; [|apply IH]. eapply mo_trans; [apply mo_C|apply mo_E]. }
  match goal with |- context [fold_left ?h ?l w1] => set (w2 := fold_left h l w1) in * end.
  unfold walk_body. rewrite Eb.
  match goal with |- context [walk_list P dt ?c ?ws (SCall [] f0 [] :: r) 0 ?D F1 w2] => assert (Ew : walk_list P dt c ws (SCall [] f0 [] :: r) 0 D F1 w2 =
     let u := s5_ended P F1 (tickw w2) 0 (SCall [] f0 []) r D in let '(F2,u2) := s_leaf dt c (SCall [] f0 []) r 0 F1 u in walk_list P dt c ws r 0 D F2 u2) by reflexivity; rewrite Ew; clear Ew; set (D0 := D) in * end.
  cbv zeta. pose proof (mo_ended P F1 (tickw w2) 0 (SCall [] f0 []) r D0) as M3. set (u := s5_ended P F1 (tickw w2) 0 (SCall [] f0 []) r D0) in *.
  pose proof (mo_leaf P dt (length P) (SCall [] f0 []) r 0 F1 u) as M4.
  assert (E4 : forall a b, In (a,b) (nearer HStat ++ flat_map (fun x => flat_map (fun y => mk_edge x y) STAT) STAT) -> In (a,b) (fE_ (snd (s_leaf dt (call_f P dt false (length P)) (SCall [] f0 []) r 0 F1 u)))).
  { intros a b J. cbn [s_leaf]. unfold call_f. rewrite call_sig0. cbn [call_s]. rewrite Ef, Ep. cbv zeta. cbn [combine filter map fold_left snd fE_ with_C tickw with_E nodup_b]. apply in_app_iff. right.
    unfold s10_routes. change (flat_map (fun p : nat * hid => aux_edges (snd p)) []) with (@nil edge). cbn [app]. do 7 (apply in_app_iff; right). rewrite app_assoc. apply in_app_iff. left. exact J. }
  destruct (s_leaf dt (call_f P dt false (length P)) (SCall [] f0 []) r 0 F1 u) as [F2 u2]. cbn [snd] in *.
  pose proof (mo_walk P dt (length P) r 0 D0 F2 u2) as M5. destruct (walk_list P dt _ _ r 0 D0 F2 u2) as [F3 u3]. cbn [snd fst] in *.
  assert (Mz : mo w0 u3) by (eapply mo_trans; [exact M1|]; eapply mo_trans; [exact M2|]; eapply mo_trans; [apply (mo_same w2 (tickw w2)); reflexivity|]; eapply mo_trans; [exact M3|]; eapply mo_trans; [exact M4|exact M5]).
  split; [|exact (proj2 Mz _ S0)]. intros a b J.
  assert (K : In (a,b) (nearer HStat ++ flat_map (fun x => flat_map (fun y => mk_edge x y) STAT) STAT)).
  { vm_compute in J |- *. repeat (destruct J as [J|J]; [rewrite <- J; tauto|]). destruct J. }
  apply rt_step. exact (proj1 M5 _ (E4 a b K)). Qed.
Theorem fill_ok : lead_call \/ (forall k, ins1 k = false) -> forall dt root, frame_ok P dt false root g -> frame_ok P' dt false root g1.
Proof. intros Lead dt root F.
  assert (A : forall v x, In x (vs1 v) -> (fun v:nat => v) x = v) by (intros v x [<-|[]]; reflexivity).
  assert (B : forall v, NoDup (vs1 v)) by (intro v; repeat constructor; intros []).
  assert (C : forall v, vs1 v <> []) by discriminate.
  assert (Z : exists Xe, (forall t, ins1 t = true -> incl (s10_routes [] [] HStat) Xe) /\ (forall a b, In (a,b) Xe -> depends (fE_ (fst (fst (facts_of P dt false g)))) a b) /\
     (forall t, ins1 t = true -> In (mkC HStat 0 (inr None) None) (fC (fst (fst (facts_of P dt false g)))))).
  { destruct Lead as [Ld|N].
    - destruct (lead_facts Ld dt) as [Ls Lc]. exists (s10_routes [] [] HStat). split; [intros; apply incl_refl|]. split; [exact Ls|intros _ _; exact Lc].
    - exists []. split; [intros t E; rewrite N in E; discriminate E|]. split; [intros a b []|intros t E; rewrite N in E; discriminate E]. }
  destruct Z as (Xe & Z1 & Z2 & Z3). destruct root.
  - eapply (instance_rel_root A B C) with (am := am1) (ins := ins1) (tm := tm1) (Xe := Xe); try exact rel_g1; try exact F; try reflexivity; assumption.
  - eapply (instance_rel_ok A B C) with (am := am1) (ins := ins1) (tm := tm1) (Xe := Xe); try exact rel_g1; try exact F; try reflexivity; assumption. Qed.
End Fill.

(* ====================== a programme ====================== *)
Definition filled (w:nat -> stmt -> list nat) (P:prog) : prog := map (fun g => mkFn' (fname g) (params g) (ret g) (routes g) (fl (w (fname g)) (body g)) (eroot g)) P.
(** what is asked: of each body, that its names are its own, its calls have their subroutines, and it begins with a call where one is written into it; of each
    subroutine written in, that it has no parameters and no routes.  All is decided by computation but acceptance *)
Definition fillable (w:nat -> stmt -> list nat) (P:prog) (g:fn) : Prop :=
  own_b g = true /\ forallb (calls_ok P) (body g) = true /\ (lead_call P g \/ forall s, w (fname g) s = []) /\
  forall s f, In f (w (fname g) s) -> exists h, find_fn P f = Some h /\ params h = [] /\ s12_routes h = [].
Lemma find_filled : forall w P f, find_fn (filled w P) f = option_map (fun g => mkFn' (fname g) (params g) (ret g) (routes g) (fl (w (fname g)) (body g)) (eroot g)) (find_fn P f).
Proof. intros w P f. unfold filled, find_fn. induction P as [|g P IH]; [reflexivity|]. cbn [map find fname]. destruct (Nat.eqb (fname g) f); [reflexivity|exact IH]. Qed.
Theorem filled_accepted : forall w P entry, (forall g, In g P -> fillable w P g /\ frame_ok P no_dtor false (Nat.eqb (fname g) entry) g) ->
  forallb (fun n => match find_fn P n with Some _ => true | None => false end) (reachable (filled w P) entry) = true -> check_module (filled w P) no_dtor entry = None.
Proof. intros w P entry H R.
  assert (Rs : res_prog (filled w P) = filled w P).
  { unfold res_prog, filled. rewrite map_map. apply map_ext_in. intros g I. destruct (H g I) as [(Ow & _) _]. exact (proj1 (own_facts (w (fname g)) g Ow)). }
  apply check_module_spec. unfold accepted. rewrite Rs. intros n I. rewrite forallb_forall in R. specialize (R n I). rewrite find_filled. destruct (find_fn P n) as [g|] eqn:E; [|discriminate R]. cbn [option_map].
  pose proof E as E'. unfold find_fn in E'. apply find_some in E' as [Ig En]. apply Nat.eqb_eq in En. subst n. destruct (H g Ig) as [(Ow & Co & Ld & Id) F].
  apply (fill_ok (w (fname g)) P (filled w P) g Co) with (dt := no_dtor); [| |exact Ow| |exact F].
  - intros f h Eh. rewrite find_filled, Eh. eexists. split; [reflexivity|]. auto.
  - intros s f J. destruct (Id s f J) as (h & Eh & Ph & Rh). rewrite find_filled, Eh. eexists. split; [reflexivity|]. split; [exact Ph|]. exact Rh.
  - destruct Ld as [Ld|N]; [left; exact Ld|right].
    assert (Nf : forall b, In b (fgl (w (fname g)) (body g)) -> b = false).
    { assert (L : forall l, Forall (fun s => forall b, In b (fg (w (fname g)) s) -> b = false) l -> forall b, In b (fgl (w (fname g)) l) -> b = false).
      { intros l Hl. induction Hl as [|s r Hs _ IH]; intros b J; [destruct J|]. unfold fgl in J. cbn [flat_map] in J. apply in_app_iff in J as [J|J]; [|exact (IH b J)]. apply in_app_iff in J as [J|J]; [|exact (Hs b J)].
        unfold wk in J. rewrite N in J. destruct (before s); destruct J. }
      intros bb J. apply (L (body g)); [|exact J]. apply Forall_forall. intros s _. clear J bb. revert s. apply (stmt_ind_l (fun s => forall b, In b (fg (w (fname g)) s) -> b = false)). intro s. destruct s; try (intros bx []; fail).
      - intros Ha Hb bx K. cbn [fg] in K. rewrite !fg_go in K. apply in_app_iff in K as [K|K]; [exact (L a Ha bx K)|exact (L b Hb bx K)].
      - intros Ha bx K. cbn [fg] in K. rewrite fg_go in K. exact (L b Ha bx K).
      - intros Ha bx K. cbn [fg] in K. rewrite fg_go in K. exact (L b Ha bx K).
      - intros bx [<-|[]]. reflexivity.
      - intros Ha bx K. cbn [fg] in K. rewrite fg_go in K. exact (L b Ha bx K). }
    intros [|k]; [reflexivity|]. cbn [ins1]. destruct (nth_in_or_default k (fgl (w (fname g)) (body g)) false) as [J|J]; [exact (Nf _ J)|exact J]. Qed.
End WithTable.

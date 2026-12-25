(** Kill.v -- the forward analysis of "[v] is uninitialized" over a statement, with its exits ([dout]), proved right for the run ([sound]); [dz]: the
    statement can fall through only with [v] uninitialized ([dead_after]).  Every path through the statements counts; no condition is looked at. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Resolve RunKinds Stops LifetimeCover.
From Staccato Require Import Trace TraceSem LoggedRun.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
Variable Q : prog.
Hypothesis Po : prog_ok Q.
Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.

Unset Implicit Arguments.
Section Frame.
Variable I : tinfo.
Variable rt : option ty.
Definition FK : Rule.frame := mkFr 0 I rt [] [] [] None [] 0 (0,0).
(** the states of the ways that reach one point, [None]: no way reaches it; [true]: uninitialized on all of them *)
Definition oand (a b:option bool) : option bool := match a, b with None, x => x | x, None => x | Some p, Some q => Some (p && q) end.
Definition opt (a:option bool) : bool := match a with Some b => b | None => true end.
Definition caughts (m:nat) (ex:list (nat*bool)) (f:option bool) : option bool :=
  fold_right (fun x acc => if Nat.eqb (fst x) m then oand (Some (snd x)) acc else acc) f ex.
(** [dout v s d]: entered with the state [d], the state where [s] falls through, and the states at its exits, by label (a [return] leaves the
    subroutine and is left out).  At the head of a loop: the state at entry, and at the end of the body; two rounds settle a boolean *)
Fixpoint dout (v:nat) (s:stmt) (d:bool) {struct s} : option bool * list (nat*bool) :=
  let dl := fix dl (l:list stmt) (d:bool) {struct l} : option bool * list (nat*bool) :=
    match l with
    | [] => (Some d, [])
    | x::r => let p := dout v x d in
        match fst p with None => (None, snd p) | Some d' => let q := dl r d' in (fst q, snd p ++ snd q) end end in
  match s with
  | SBlk l => dl l d
  | SIf a b => let p := dl a d in let q := dl b d in (oand (fst p) (fst q), snd p ++ snd q)
  | SLab m l => let p := dl l d in (caughts m (snd p) (fst p), filter (fun x => negb (Nat.eqb (fst x) m)) (snd p))
  | SLoop l => let h1 := d && opt (fst (dl l d)) in let h := h1 && opt (fst (dl l h1)) in (Some h, snd (dl l h))
  | SExit m => (None, [(m,d)])
  | SRet _ => (None, [])
  | _ => (Some (if smem_ v (st_defs s) || smem_ v (dnums s) then false else transfers Q FK s v || d), []) end.
Fixpoint dlist (v:nat) (l:list stmt) (d:bool) : option bool * list (nat*bool) :=
  match l with
  | [] => (Some d, [])
  | x::r => let p := dout v x d in
      match fst p with None => (None, snd p) | Some d' => let q := dlist v r d' in (fst q, snd p ++ snd q) end end.
Lemma fix_dl : forall v l d, (fix dl (l:list stmt) (d:bool) {struct l} : option bool * list (nat*bool) :=
    match l with
    | [] => (Some d, [])
    | x::r => let p := dout v x d in
        match fst p with None => (None, snd p) | Some d' => let q := dl r d' in (fst q, snd p ++ snd q) end end) l d = dlist v l d.
Proof. induction l as [|x r IH]; intro d; [reflexivity|]. cbn [dlist]. cbv zeta. destruct (fst (dout v x d)) as [d'|]; [|reflexivity]. rewrite IH. reflexivity. Qed.
Lemma dout_blk : forall v l d, dout v (SBlk l) d = dlist v l d.
Proof. intros. rewrite <- fix_dl. reflexivity. Qed.
Lemma dout_if : forall v a b d, dout v (SIf a b) d = (oand (fst (dlist v a d)) (fst (dlist v b d)), snd (dlist v a d) ++ snd (dlist v b d)).
Proof. intros. rewrite <- !fix_dl. reflexivity. Qed.
Lemma dout_lab : forall v m l d, dout v (SLab m l) d =
  (caughts m (snd (dlist v l d)) (fst (dlist v l d)), filter (fun x => negb (Nat.eqb (fst x) m)) (snd (dlist v l d))).
Proof. intros. rewrite <- !fix_dl. reflexivity. Qed.
Definition head (v:nat) (l:list stmt) (d:bool) : bool := let h1 := d && opt (fst (dlist v l d)) in h1 && opt (fst (dlist v l h1)).
Lemma dout_loop : forall v l d, dout v (SLoop l) d = (Some (head v l d), snd (dlist v l (head v l d))).
Proof. intros. unfold head. rewrite <- !fix_dl. reflexivity. Qed.
Lemma head_keeps : forall v l d, head v l d = true -> d = true /\ opt (fst (dlist v l (head v l d))) = true /\ head v l (head v l d) = head v l d.
Proof. intros v l d. unfold head. destruct d; cbn [andb]; [|discriminate]. destruct (opt (fst (dlist v l true))) eqn:A; cbn [andb]; [|discriminate].
  rewrite A. cbn [andb]. intros _. rewrite A. cbn [andb]. rewrite A. auto. Qed.
Lemma head_fix : forall v l d, head v l (head v l d) = head v l d.
Proof. intros v l d. destruct (head v l d) eqn:H.
  - destruct (head_keeps v l d H) as (_ & _ & E). rewrite H in E. exact E.
  - reflexivity. Qed.
Definition dz (v:nat) (s:stmt) : bool := match fst (dout v s false) with Some true => true | _ => false end.
Lemma caught_in : forall m ex f k, In (m,k) ex \/ f = Some k -> exists j, caughts m ex f = Some j /\ (j = true -> k = true).
Proof. intros m ex f k. unfold caughts. induction ex as [|[a b] r IH]; intros [H|H].
  - destruct H.
  - exists k. split; [exact H|auto].
  - cbn [fold_right fst snd]. destruct H as [H|H].
    + injection H as -> ->. rewrite Nat.eqb_refl. destruct (fold_right _ f r) as [p|]; cbn [oand].
      * exists (k && p). split; [reflexivity|]. intro E. apply andb_prop in E. tauto.
      * exists k. auto.
    + destruct (IH (or_introl H)) as (j & E & I0). destruct (Nat.eqb a m); [|exists j; auto]. rewrite E. cbn [oand]. exists (b && j). split; [reflexivity|].
      intro X. apply andb_prop in X. apply I0. tauto.
  - cbn [fold_right fst snd]. destruct (IH (or_intror H)) as (j & E & I0). destruct (Nat.eqb a m); [|exists j; auto]. rewrite E. cbn [oand].
    exists (b && j). split; [reflexivity|]. intro X. apply andb_prop in X. apply I0. tauto. Qed.

Lemma smem_false : forall v l, smem_ v l = false <-> ~ In v l.
Proof. intros v l. unfold smem_. rewrite <- not_true_iff_false, existsb_exists. split.
  - intros N In_. apply N. exists v. split; [exact In_|apply Nat.eqb_refl].
  - intros N (x & J & E). apply Nat.eqb_eq in E. subst. exact (N J). Qed.

(** the run typed *)
Lemma typed : forall f s e sg e1 sg1 O, body_ok Q I rt s -> TyE O I rt e -> TyH O sg -> exec_s Q f s e sg = (Some e1, sg1) ->
  exists O', TyE O' I rt e1 /\ TyH O' sg1.
Proof. intros f s e sg e1 sg1 O B Ty Th X.
  pose proof (@uexec_exec _ Q f 0 0 0 0 [] s e g0 sg []) as E. rewrite X in E.
  destruct (uexec Q f 0 0 0 0 [] s e g0 sg []) as [[[o sg'] g'] L'] eqn:U. cbn [fst] in E. injection E as -> ->.
  pose proof (@run_typed _ Q Po f 0 0 0 0 [] s e g0 sg [] I rt O e1 B Ty Th) as R. rewrite U in R. cbn [fst snd] in R. exact (R eq_refl). Qed.

Definition exl (f:nat) := fix go (l:list stmt) (e:env) {struct l} : M env :=
  match l with [] => mret e | s::r => e' <- exec_s Q f s e ;; if retstop s e' then mret e' else go r e' end.
Lemma exl_cons : forall f x r e sg e2 sg2, exl f (x::r) e sg = (Some e2, sg2) ->
  exists e' s', exec_s Q f x e sg = (Some e', s') /\ ((retstop x e' = true /\ e2 = e' /\ sg2 = s') \/ (retstop x e' = false /\ exl f r e' s' = (Some e2, sg2))).
Proof. intros f x r e sg e2 sg2 H. cbn [exl] in H. unfold mbind in H. destruct (exec_s Q f x e sg) as [[e'|] s'] eqn:X; [|discriminate H].
  exists e', s'. split; [reflexivity|]. destruct (retstop x e') eqn:R; [left; unfold mret in H; injection H as <- <-; auto|right; auto]. Qed.

(* ---------- leaving a scope ---------- *)
Lemma alook_adel_o : forall (A:Type) (l:list (nat*A)) k v, k <> v -> alook (adel l k) v = alook l v.
Proof. intros A l k v N. induction l as [|[a y] r IH]; [reflexivity|]. cbn [adel]. destruct (Nat.eqb_spec a k) as [->|Ne].
  - cbn [alook]. destruct (Nat.eqb_spec k v); [congruence|reflexivity].
  - cbn [alook]. rewrite IH. reflexivity. Qed.
Lemma unbind_keeps : forall e d v, dn d <> v -> alook (ev (unbind e d)) v = alook (ev e) v.
Proof. intros e d v N. unfold unbind. cbn [ev]. unfold restore. destruct (dsv d).
  - rewrite alook_aset_. destruct (Nat.eqb_spec (dn d) v); [congruence|reflexivity].
  - apply alook_adel_o, N. Qed.
Lemma unbind_nd : forall e d, nd e -> nd (unbind e d).
Proof. intros e d [A B]. unfold unbind, nd. cbn [ev eo]. unfold restore. split; [destruct (dsv d); [apply aset_nd, A|apply adel_nd, A]|destruct (dso d); [apply aset_nd, B|apply adel_nd, B]]. Qed.
Lemma kill_keeps : forall e n s e' s', kill_decl e n s = (Some e', s') ->
  decl e' = firstn n (decl e) /\ ewhy e' = ewhy e /\ (nd e -> nd e') /\ forall v, (forall d, In d (skipn n (decl e)) -> dn d <> v) -> alook (ev e') v = alook (ev e) v.
Proof. intros e n s e' s' H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?f ?l e s] => assert (A : forall l0 x s0 y s1, mfold f l0 x s0 = (Some y, s1) ->
      decl y = decl x /\ ewhy y = ewhy x /\ (nd x -> nd y) /\ forall v, (forall d, In d l0 -> dn d <> v) -> alook (ev y) v = alook (ev x) v);
    [|destruct (mfold f l e s) as [[a|] s2] eqn:F; [|discriminate H]] end.
  { induction l0 as [|d r IH]; intros x s0 y s1 G; [injection G as <- _; split; [reflexivity|split; [reflexivity|split; [exact (fun Z => Z)|intros; reflexivity]]]|]. cbn [mfold] in G. unfold mbind in G.
    match type of G with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[x1|] s2] eqn:X; [|discriminate G] end.
    assert (X1 : x1 = unbind x d).
    { destruct (alook (eo x) (dn d)); [destruct (kill n0 s0) as [[u|] s3]; [|discriminate X]|]; unfold mret in X; injection X as <- _; reflexivity. }
    destruct (IH _ _ _ _ G) as (D & W & Nd & K). subst x1. split; [exact D|]. split; [exact W|]. split; [intro Z; apply Nd, unbind_nd, Z|]. intros v N.
    rewrite K by (intros d' J; apply N; right; exact J). apply unbind_keeps, N. left. reflexivity. }
  unfold mret in H. injection H as <- _. cbn [decl ewhy ev]. destruct (A _ _ _ _ _ F) as (D & W & Nd & K). rewrite D. split; [reflexivity|]. split; [exact W|]. split; [intro Z; exact (Nd Z)|].
  intros v N. apply K. intros d J. apply N. apply in_rev. exact J. Qed.

(* ---------- what keeps a variable uninitialized ---------- *)
Definition Ke (s:stmt) (e e1:env) : Prop :=
  (exists ds, decl e1 = decl e ++ ds /\ forall d, In d ds -> In (dn d) (dnums s)) /\ (nd e -> nd e1) /\
  forall v, ~ In v (st_defs s) -> ~ In v (dnums s) -> ~ holds e v -> ~ holds e1 v.
Definition KeL (l:list stmt) (e e1:env) : Prop :=
  (exists ds, decl e1 = decl e ++ ds /\ forall d, In d ds -> In (dn d) (flat_map dnums l)) /\ (nd e -> nd e1) /\
  forall v, ~ In v (flat_map st_defs l) -> ~ In v (flat_map dnums l) -> ~ holds e v -> ~ holds e1 v.
Definition KS (f:nat) : Prop := forall s e sg e1 sg1 O, body_ok Q I rt s -> TyE O I rt e -> TyH O sg -> exec_s Q f s e sg = (Some e1, sg1) -> Ke s e e1.
Lemma ke_nil : forall e, KeL [] e e.
Proof. intro e. split; [exists []; rewrite app_nil_r; split; [reflexivity|intros d []]|split; auto]. Qed.
Lemma ke_list : forall f, KS f -> forall l e sg e1 sg1 O, Forall (body_ok Q I rt) l -> TyE O I rt e -> TyH O sg -> exl f l e sg = (Some e1, sg1) -> KeL l e e1.
Proof. intros f IH. induction l as [|x r IHr]; intros e sg e1 sg1 O B Ty Th X; [cbn [exl] in X; unfold mret in X; injection X as <- _; apply ke_nil|].
  inversion B as [|? ? Bx Br]; subst. destruct (@exl_cons f x r e sg e1 sg1 X) as (e' & s' & Xx & H).
  destruct (IH _ _ _ _ _ _ Bx Ty Th Xx) as ((ds & D & Dn) & Ndx & K). destruct (typed _ _ _ _ _ _ _ Bx Ty Th Xx) as (O' & Ty' & Th').
  destruct H as [(_ & -> & _)|(_ & Xr)].
  - split; [exists ds; split; [exact D|intros d J; cbn [flat_map]; apply in_or_app; left; apply Dn, J]|]. split; [exact Ndx|].
    intros v Nd Nn Nh. cbn [flat_map] in Nd, Nn. apply K; [intro; apply Nd, in_or_app; auto|intro; apply Nn, in_or_app; auto|exact Nh].
  - destruct (IHr _ _ _ _ _ Br Ty' Th' Xr) as ((ds2 & D2 & Dn2) & Nd2 & K2). split; [|split; [intro Z; apply Nd2, Ndx, Z|]].
    + exists (ds ++ ds2). split; [rewrite D2, D, app_assoc; reflexivity|]. intros d J. cbn [flat_map]. apply in_or_app.
      apply in_app_or in J as [J|J]; [left; apply Dn, J|right; apply Dn2, J].
    + intros v Nd Nn Nh. cbn [flat_map] in Nd, Nn. apply K2; [intro; apply Nd, in_or_app; auto|intro; apply Nn, in_or_app; auto|].
      apply K; [intro; apply Nd, in_or_app; auto|intro; apply Nn, in_or_app; auto|exact Nh]. Qed.
Lemma holds_at : forall e e' v, alook (ev e') v = alook (ev e) v -> ~ holds e v -> ~ holds e' v.
Proof. intros e e' v E N (k & l & lam & f & H). apply N. exists k, l, lam, f. change (alk (ev e) v) with (alook (ev e) v). rewrite <- E. exact H. Qed.
(** a block and its end *)
Lemma ke_end : forall l e e2 sg e1 sg1, KeL l e e2 -> kill_decl e2 (length (decl e)) sg = (Some e1, sg1) ->
  decl e1 = decl e /\ ewhy e1 = ewhy e2 /\ (nd e2 -> nd e1) /\ (forall v, ~ In v (flat_map dnums l) -> ~ holds e2 v -> ~ holds e1 v).
Proof. intros l e e2 sg e1 sg1 ((ds & D & Dn) & _) H. destruct (kill_keeps _ _ _ _ _ H) as (A & B & Nd & C).
  split; [rewrite A, D, firstn_app, Nat.sub_diag, firstn_all; cbn; apply app_nil_r|]. split; [exact B|]. split; [exact Nd|].
  intros v N Nh. apply holds_at with e2; [|exact Nh]. apply C. intros d J E. apply N. rewrite <- E. apply Dn.
  rewrite D, skipn_app, skipn_all, Nat.sub_diag in J. exact J. Qed.
Lemma dn_fm : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | x :: r => dnums x ++ go r end) l = flat_map dnums l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [flat_map]. rewrite IH. reflexivity. Qed.
Lemma df_fm : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | x :: r => st_defs x ++ go r end) l = flat_map st_defs l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [flat_map]. rewrite IH. reflexivity. Qed.
Lemma ke_blk : forall l e e2 sg e1 sg1 s, KeL l e e2 -> kill_decl e2 (length (decl e)) sg = (Some e1, sg1) ->
  (forall v, In v (flat_map st_defs l) -> In v (st_defs s)) -> (forall v, In v (flat_map dnums l) -> In v (dnums s)) -> Ke s e e1.
Proof. intros l e e2 sg e1 sg1 s K H Sd Sn. destruct (ke_end _ _ _ _ _ _ K H) as (D & _ & Nd & P). split; [exists []; rewrite app_nil_r; split; [exact D|intros d []]|].
  split; [intro Z; apply Nd, (proj1 (proj2 K)), Z|].
  intros v Nd9 Nn Nh. apply P; [intro J; apply Nn, Sn, J|]. apply (proj2 (proj2 K)); [intro J; apply Nd9, Sd, J|intro J; apply Nn, Sn, J|exact Nh]. Qed.

Lemma recvs_keeps : forall dsts rs e s e' s', recvs e dsts rs s = (Some e', s') ->
  decl e' = decl e /\ (nd e -> nd e') /\ forall v, ~ In v dsts -> ~ holds e v -> ~ holds e' v.
Proof. induction dsts as [|x r IH]; intros rs e s e' s' H; [cbn [recvs] in H; unfold mret in H; injection H as <- _; split; [reflexivity|split; auto]|].
  destruct rs as [|y rr]; [cbn [recvs] in H; unfold mret in H; injection H as <- _; split; [reflexivity|split; auto]|]. cbn [recvs] in H. unfold mbind in H.
  destruct (define e x y s) as [[e2|] s2] eqn:D; [|discriminate H]. destruct (IH _ _ _ _ _ H) as (A & Nd & B). destruct (@define_mod _ _ _ _ _ _ D) as [M _].
  split; [rewrite A; apply (m_decl M)|]. split; [intro Z; apply Nd, (m_nd M), Z|]. intros v N Nh. apply B; [intro J; apply N; right; exact J|]. intro Hd. destruct (m_holds M Hd) as [Y|[Y|[]]]; [exact (Nh Y)|].
  apply N. left. exact Y. Qed.

(** what a call does to its caller: the arguments are read, the receivers are defined *)
Lemma call_keeps : forall f dsts g args e sg e1 sg1 O, body_ok Q I rt (SCall dsts g args) -> TyE O I rt e -> TyH O sg ->
  exec_s Q (S f) (SCall dsts g args) e sg = (Some e1, sg1) ->
  decl e1 = decl e /\ (nd e -> nd e1) /\ (forall v, ~ In v dsts -> ~ holds e v -> ~ holds e1 v) /\ (forall v, transfers Q FK (SCall dsts g args) v = true -> ~ In v dsts -> ~ holds e1 v).
Proof. intros f dsts g args e sg e1 sg1 O B Ty Th H. cbn [exec_s] in H. destruct (find_fn Q g) as [h|] eqn:Fg; [|discriminate H].
  destruct (B _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. rewrite Fg in Wx.
  apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
  match type of H with context [mbind (?m args (params h) e) _ sg] => change (m args (params h) e) with (rdargs args (params h) e) in H end.
  unfold mbind at 1 in H. destruct (rdargs args (params h) e sg) as [[ae|] s1] eqn:Ra; [|discriminate H].
  destruct (@args_env _ O _ _ args (params h) e sg ae s1 Ln Wa Ty Th Ra) as (M1 & D1).
  unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[ne|] s2] eqn:Xc; [|discriminate H] end.
  unfold mbind at 1 in H. match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[u|] s3] eqn:Xk; [|discriminate H] end.
  assert (R : decl e1 = decl (snd ae) /\ (nd (snd ae) -> nd e1) /\ forall v, ~ In v dsts -> ~ holds (snd ae) v -> ~ holds e1 v).
  { destruct dsts as [|d0 dr]; [unfold mret in H; injection H as <- _; split; [reflexivity|split; auto]|].
    destruct (eret ne) as [rs|]; [|discriminate H]. exact (recvs_keeps _ _ _ _ _ _ H). }
  destruct R as (R1 & Rn & R2). split; [rewrite R1; apply (m_decl M1)|]. split; [intro Z; apply Rn, (m_nd M1), Z|]. split.
  - intros v N Nh. apply R2; [exact N|]. intro Hd. destruct (m_holds M1 Hd) as [Y|[]]. exact (Nh Y).
  - intros v T N. apply R2; [exact N|].
    cbn [transfers] in T. rewrite Fg in T. apply andb_prop in T as [X T]. exact (D1 v X T). Qed.

Lemma ke_all : forall f, KS f.
Proof. induction f as [f IH] using lt_wf_ind. intros s e sg e1 sg1 O B Ty Th X. destruct f as [|f0]; [discriminate X|].
  assert (IHf : KS f0) by (apply IH; lia).
  assert (Plain : plain s -> Ke s e e1).
  { intro Pl. destruct (B _ (st_self _)) as (Wx & _).
    destruct (@leaf_env _ Q f0 s e sg e1 sg1 O FK Pl Wx Ty X) as (M & _).
    assert (M' : (match s with SObj v t => exists i t', e1 = decl_obj e v i t' | _ => True end) -> (match s with SObj _ _ => True | _ => Mod e e1 (st_defs s) end) -> Ke s e e1).
    { intros A Bm. destruct s; try (split; [exists []; rewrite app_nil_r; split; [apply (m_decl Bm)|intros d []]
                                        |split; [exact (m_nd Bm)|]; intros v0 Nd _ Nh Hd; destruct (m_holds Bm Hd) as [Y|Y]; [exact (Nh Y)|exact (Nd Y)]]).
      destruct A as (i & t' & ->). split.
      - eexists [_]. split; [reflexivity|]. intros d [<-|[]]. left. reflexivity.
      - split. { intros [P1 P2]. unfold decl_obj, nd. cbn [ev eo]. split; [apply adel_nd, P1|apply aset_nd, P2]. }
        intros v0 _ Nn Nh (k & l & lam & fm & Hd). apply Nh. exists k, l, lam, fm. unfold decl_obj in Hd. cbn [ev] in Hd.
        change (alk (adel (ev e) v) v0) with (alook (adel (ev e) v) v0) in Hd. rewrite alook_adel_o in Hd; [exact Hd|]. intros ->. apply Nn. left. reflexivity. }
    apply M'; destruct s; try exact M; exact Logic.I. }
  destruct s; try (apply Plain; exact Logic.I).
  - (* SIf *) cbn [exec_s] in X. unfold mbind at 1 in X. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|discriminate X].
    assert (Th0 : TyH O sg0). { refine (TyH_hsame _ Th). unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
    destruct (body_ok_if B) as (Ba & Bb). unfold mbind at 1 in X.
    match type of X with context [match ?m sg0 with _ => _ end] => destruct (m sg0) as [[e2|] s2] eqn:L; [|discriminate X] end.
    destruct (Nat.eqb c 0).
    + apply (@ke_blk a e e2 s2 e1 sg1); [exact (@ke_list f0 IHf a e sg0 e2 s2 O Ba Ty Th0 L)|exact X|intros v J; cbn [st_defs]; rewrite !df_fm; apply in_or_app; auto|intros v J; cbn [dnums]; rewrite !dn_fm; apply in_or_app; auto].
    + apply (@ke_blk b e e2 s2 e1 sg1); [exact (@ke_list f0 IHf b e sg0 e2 s2 O Bb Ty Th0 L)|exact X|intros v J; cbn [st_defs]; rewrite !df_fm; apply in_or_app; auto|intros v J; cbn [dnums]; rewrite !dn_fm; apply in_or_app; auto].
  - (* SLoop *) destruct (body_ok_loop B) as (Bl & Bk). cbn [exec_s] in X. unfold mbind at 1 in X. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|discriminate X].
    assert (Th0 : TyH O sg0). { refine (TyH_hsame _ Th). unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
    destruct (Nat.eqb c 1).
    2:{ unfold mret in X. injection X as <- _. split; [exists []; rewrite app_nil_r; split; [reflexivity|intros d []]|split; auto]. }
    unfold mbind in X. destruct (exec_s Q f0 (SBlk b) e sg0) as [[e2|] s2] eqn:Xb; [|discriminate X].
    pose proof (IHf _ _ _ _ _ _ Bk Ty Th0 Xb) as K1.
    assert (K1' : Ke (SLoop b) e e2).
    { destruct K1 as ((ds & D & Dn) & Nk & K). split; [exists ds; split; [exact D|exact Dn]|split; [exact Nk|exact K]]. }
    destruct (retstop (SBlk b) e2); [unfold mret in X; injection X as <- _; exact K1'|].
    destruct (typed _ _ _ _ _ _ _ Bk Ty Th0 Xb) as (O' & Ty' & Th').
    destruct (IHf _ _ _ _ _ _ B Ty' Th' X) as ((ds2 & D2 & Dn2) & Nk2 & K2). destruct K1' as ((ds & D & Dn) & Nk & K). split; [|split; [intro Z; apply Nk2, Nk, Z|]].
    + exists (ds ++ ds2). split; [rewrite D2, D, app_assoc; reflexivity|]. intros d J. apply in_app_or in J as [J|J]; auto.
    + intros v Nd Nn Nh. apply K2; auto.
  - (* SBlk *) pose proof (body_ok_blk B) as Bl. cbn [exec_s] in X. unfold mbind at 1 in X.
    match type of X with context [match ?m sg with _ => _ end] => destruct (m sg) as [[e2|] s2] eqn:L; [|discriminate X] end.
    apply (@ke_blk b e e2 s2 e1 sg1); [exact (@ke_list f0 IHf b e sg e2 s2 O Bl Ty Th L)|exact X|intros v J; cbn [st_defs]; rewrite df_fm; exact J|intros v J; cbn [dnums]; rewrite dn_fm; exact J].
  - (* SCall *) destruct (call_keeps _ _ _ _ _ _ _ _ _ B Ty Th X) as (D & Nk & K & _). split; [exists []; rewrite app_nil_r; split; [exact D|intros d []]|].
    split; [exact Nk|]. intros v Nd _ Nh. exact (K v Nd Nh).
  - (* SDecl *) cbn [exec_s] in X. unfold mret in X. injection X as <- _. split; [|split].
    + eexists [_]. split; [reflexivity|]. intros d [<-|[]]. left. reflexivity.
    + intros [P1 P2]. unfold decl_var, nd. cbn [ev eo]. split; apply adel_nd; assumption.
    + intros v0 _ Nn Nh (k & l & lam & fm & Hd). apply Nh. exists k, l, lam, fm. unfold decl_var in Hd. cbn [ev] in Hd.
      change (alk (adel (ev e) v) v0) with (alook (adel (ev e) v) v0) in Hd. rewrite alook_adel_o in Hd; [exact Hd|]. intros ->. apply Nn. left. reflexivity.
  - (* SLab *) pose proof (body_ok_lab B) as Bk. cbn [exec_s] in X. unfold mbind in X. destruct (exec_s Q f0 (SBlk b) e sg) as [[e2|] s2] eqn:Xb; [|discriminate X].
    unfold mret in X. injection X as <- _. destruct (IHf _ _ _ _ _ _ Bk Ty Th Xb) as (D & Nk & K). split; [exact D|split; [exact Nk|exact K]]. Qed.

(* ---------- what leaves a variable uninitialized ---------- *)
(** what [dout] says of the way by which the run left the statement *)
Definition Says (v:nat) (r:option bool * list (nat*bool)) (e1:env) : Prop :=
  match ewhy e1 with
  | None => exists k, fst r = Some k /\ (k = true -> ~ holds e1 v)
  | Some (WExit m) => exists k, In (m,k) (snd r) /\ (k = true -> ~ holds e1 v)
  | Some (WRet _) => True end.
Definition DS (f:nat) : Prop := forall s e sg e1 sg1 O v d, body_ok Q I rt s -> TyE O I rt e -> TyH O sg -> exec_s Q f s e sg = (Some e1, sg1) ->
  ewhy e = None -> ~ In v (dnums s) -> (d = true -> ~ holds e v) -> Says v (dout v s d) e1.
Lemma says_list : forall f, DS f -> forall l e sg e1 sg1 O v d, Forall (body_ok Q I rt) l -> TyE O I rt e -> TyH O sg -> exl f l e sg = (Some e1, sg1) ->
  ewhy e = None -> ~ In v (flat_map dnums l) -> (d = true -> ~ holds e v) -> Says v (dlist v l d) e1.
Proof. intros f IH. induction l as [|x r IHr]; intros e sg e1 sg1 O v d B Ty Th X N Nn Hd.
  { cbn [exl] in X. unfold mret in X. injection X as <- _. unfold Says. rewrite N. exists d. auto. }
  inversion B as [|? ? Bx Br]; subst. destruct (@exl_cons f x r e sg e1 sg1 X) as (e' & s' & Xx & H).
  cbn [flat_map] in Nn. assert (Nx : ~ In v (dnums x)) by (intro J; apply Nn, in_or_app; auto).
  assert (Nr : ~ In v (flat_map dnums r)) by (intro J; apply Nn, in_or_app; auto).
  pose proof (IH _ _ _ _ _ _ v d Bx Ty Th Xx N Nx Hd) as S0.
  destruct H as [(R & -> & _)|(R & Xr)].
  - unfold retstop in R. unfold Says in S0 |- *. destruct (ewhy e') as [[vs|m]|]; [exact Logic.I| |discriminate R].
    destruct S0 as (k & J & K). exists k. split; [|exact K]. cbn [dlist]. destruct (fst (dout v x d)); cbn [snd]; [apply in_or_app; left|]; exact J.
  - pose proof (@going _ _ R) as Ne. unfold Says in S0. rewrite Ne in S0. destruct S0 as (k & F & K).
    destruct (typed _ _ _ _ _ _ _ Bx Ty Th Xx) as (O' & Ty' & Th').
    pose proof (IHr _ _ _ _ _ v k Br Ty' Th' Xr Ne Nr K) as S1. cbn [dlist]. rewrite F. unfold Says in S1 |- *. cbn [fst snd].
    destruct (ewhy e1) as [[vs|m]|]; [exact Logic.I| |exact S1].
    destruct S1 as (j & J & K1). exists j. split; [apply in_or_app; right; exact J|exact K1]. Qed.
(** the end of a scope changes neither the way nor a variable that it does not declare *)
Lemma says_end : forall v r l e e2 sg e1 sg1, KeL l e e2 -> kill_decl e2 (length (decl e)) sg = (Some e1, sg1) -> ~ In v (flat_map dnums l) ->
  Says v r e2 -> Says v r e1.
Proof. intros v r l e e2 sg e1 sg1 K X N S0. destruct (ke_end _ _ _ _ _ _ K X) as (_ & W & _ & P). unfold Says in *. rewrite W.
  destruct (ewhy e2) as [[vs|m]|]; [exact Logic.I| |]; destruct S0 as (k & J & H); exists k; (split; [exact J|]); intro E; apply P; auto. Qed.

Lemma sound : forall f, DS f.
Proof. induction f as [f IH] using lt_wf_ind. intros s e sg e1 sg1 O v d B Ty Th X N Nn Hd. destruct f as [|f0]; [discriminate X|].
  assert (IHf : DS f0) by (apply IH; lia).
  assert (Plain : plain s -> compound s = false -> stops s = false ->
                  Says v (Some (if smem_ v (st_defs s) || smem_ v (dnums s) then false else transfers Q FK s v || d), []) e1).
  { intros Pl C St. assert (W : ewhy e1 = None) by (rewrite (@step_why _ Q f0 s e sg e1 sg1 C St X); exact N).
    unfold Says. rewrite W. eexists. split; [reflexivity|]. intro Z.
    destruct (smem_ v (st_defs s)) eqn:Df; [discriminate Z|]. destruct (smem_ v (dnums s)); [discriminate Z|]. cbn [orb] in Z.
    apply smem_false in Df. destruct (B _ (st_self _)) as (Wx & _).
    destruct (@leaf_env _ Q f0 s e sg e1 sg1 O FK Pl Wx Ty X) as (M & T).
    apply orb_true_iff in Z as [Z|Z]; [exact (T v Z Df)|]. specialize (Hd Z).
    assert (Keep : Mod e e1 (st_defs s) -> ~ holds e1 v) by (intros Bm Hh; destruct (m_holds Bm Hh) as [Y|Y]; [exact (Hd Y)|exact (Df Y)]).
    destruct s; try (apply Keep; exact M). destruct M as (i & t' & ->). intros (k & l & lam & fm & Hh). apply Hd. exists k, l, lam, fm.
    unfold decl_obj in Hh. cbn [ev] in Hh. change (alk (adel (ev e) v0) v) with (alook (adel (ev e) v0) v) in Hh.
    rewrite alook_adel_o in Hh; [exact Hh|]. intros ->. apply Nn. left. reflexivity. }
  destruct s; try (cbn [dout]; apply Plain; [exact Logic.I|reflexivity|reflexivity]).
  - (* SIf *) rewrite dout_if. cbn [exec_s] in X. unfold mbind at 1 in X. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|discriminate X].
    assert (Th0 : TyH O sg0). { refine (TyH_hsame _ Th). unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
    destruct (body_ok_if B) as (Ba & Bb). unfold mbind at 1 in X.
    match type of X with context [match ?m sg0 with _ => _ end] => destruct (m sg0) as [[e2|] s2] eqn:L; [|discriminate X] end.
    cbn [dnums] in Nn. rewrite !dn_fm in Nn.
    assert (Na : ~ In v (flat_map dnums a)) by (intro J; apply Nn, in_or_app; auto).
    assert (Nb : ~ In v (flat_map dnums b)) by (intro J; apply Nn, in_or_app; auto).
    destruct (Nat.eqb c 0).
    + apply (says_end v _ a e e2 s2 e1 sg1 (@ke_list f0 (@ke_all f0) a e sg0 e2 s2 O Ba Ty Th0 L) X Na).
      pose proof (@says_list f0 IHf a e sg0 e2 s2 O v d Ba Ty Th0 L N Na Hd) as S0. unfold Says in *. cbn [fst snd].
      destruct (ewhy e2) as [[vs|m]|]; [exact Logic.I| |].
      * destruct S0 as (k & J & K). exists k. split; [apply in_or_app; left; exact J|exact K].
      * destruct S0 as (k & F & K). rewrite F. destruct (fst (dlist v b d)) as [q|]; cbn [oand]; eexists; (split; [reflexivity|]); [|exact K].
        intro Z. apply andb_prop in Z. apply K. tauto.
    + apply (says_end v _ b e e2 s2 e1 sg1 (@ke_list f0 (@ke_all f0) b e sg0 e2 s2 O Bb Ty Th0 L) X Nb).
      pose proof (@says_list f0 IHf b e sg0 e2 s2 O v d Bb Ty Th0 L N Nb Hd) as S0. unfold Says in *. cbn [fst snd].
      destruct (ewhy e2) as [[vs|m]|]; [exact Logic.I| |].
      * destruct S0 as (k & J & K). exists k. split; [apply in_or_app; right; exact J|exact K].
      * destruct S0 as (k & F & K). rewrite F. destruct (fst (dlist v a d)) as [p|]; cbn [oand]; eexists; (split; [reflexivity|]); [|exact K].
        intro Z. apply andb_prop in Z. apply K. tauto.
  - (* SLoop *) rewrite dout_loop. destruct (body_ok_loop B) as (Bl & Bk). cbn [exec_s] in X. unfold mbind at 1 in X.
    destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|discriminate X].
    assert (Th0 : TyH O sg0). { refine (TyH_hsame _ Th). unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
    assert (Hh : head v b d = true -> ~ holds e v) by (intro Z; apply Hd; exact (proj1 (head_keeps v b d Z))).
    destruct (Nat.eqb c 1).
    2:{ unfold mret in X. injection X as <- _. unfold Says. rewrite N. eexists. split; [reflexivity|exact Hh]. }
    unfold mbind in X. destruct (exec_s Q f0 (SBlk b) e sg0) as [[e2|] s2] eqn:Xb; [|discriminate X].
    assert (Nb : ~ In v (dnums (SBlk b))) by exact Nn.
    pose proof (IHf _ _ _ _ _ _ v (head v b d) Bk Ty Th0 Xb N Nb Hh) as S0. rewrite dout_blk in S0.
    destruct (retstop (SBlk b) e2) eqn:R.
    + unfold mret in X. injection X as <- _. unfold retstop in R. unfold Says in *. destruct (ewhy e2) as [[vs|m]|]; [exact Logic.I|exact S0|discriminate R].
    + pose proof (@going _ _ R) as Ne. unfold Says in S0. rewrite Ne in S0. destruct S0 as (k & F & K).
      destruct (typed _ _ _ _ _ _ _ Bk Ty Th0 Xb) as (O' & Ty' & Th').
      assert (Hn : head v b d = true -> ~ holds e2 v).
      { intro Z. apply K. pose proof (proj1 (proj2 (head_keeps v b d Z))) as P. rewrite F in P. exact P. }
      pose proof (IHf _ _ _ _ _ _ v (head v b d) B Ty' Th' X Ne Nn Hn) as S1. rewrite dout_loop, head_fix in S1. exact S1.
  - (* SBlk *) rewrite dout_blk. pose proof (body_ok_blk B) as Bl. cbn [exec_s] in X. unfold mbind at 1 in X.
    match type of X with context [match ?m sg with _ => _ end] => destruct (m sg) as [[e2|] s2] eqn:L; [|discriminate X] end.
    cbn [dnums] in Nn. rewrite dn_fm in Nn.
    apply (says_end v _ b e e2 s2 e1 sg1 (@ke_list f0 (@ke_all f0) b e sg e2 s2 O Bl Ty Th L) X Nn).
    exact (@says_list f0 IHf b e sg e2 s2 O v d Bl Ty Th L N Nn Hd).
  - (* SRet *) cbn [exec_s] in X. unfold mbind in X. destruct (rdrets e 0 vs sg) as [[ye|] s2]; [|discriminate X]. unfold mret in X. injection X as <- _. exact Logic.I.
  - (* SCall *) destruct (call_keeps _ _ _ _ _ _ _ _ _ B Ty Th X) as (_ & _ & K & T).
    assert (W : ewhy e1 = None) by (rewrite (@step_why _ Q f0 (SCall dsts f args) e sg e1 sg1 eq_refl eq_refl X); exact N).
    cbn [dout]. unfold Says. rewrite W. eexists. split; [reflexivity|]. intro Z. cbn [st_defs dnums] in Z.
    destruct (smem_ v dsts) eqn:Df; [discriminate Z|]. apply smem_false in Df. change (smem_ v []) with false in Z. cbn [orb] in Z.
    apply orb_true_iff in Z as [Z|Z]; [exact (T v Z Df)|exact (K v Df (Hd Z))].
  - (* SDecl *) cbn [exec_s] in X. unfold mret in X. injection X as <- _. cbn [dout]. unfold Says, decl_var. cbn [ewhy]. rewrite N. eexists. split; [reflexivity|].
    intro Z. destruct (smem_ v (st_defs (SDecl v0 t))); [discriminate Z|]. destruct (smem_ v (dnums (SDecl v0 t))); [discriminate Z|].
    cbn [orb] in Z. change (transfers Q FK (SDecl v0 t) v) with (isx FK v && false) in Z. rewrite andb_false_r in Z. specialize (Hd Z).
    intros (k & l & lam & fm & Hh). apply Hd. exists k, l, lam, fm. cbn [ev] in Hh. change (alk (adel (ev e) v0) v) with (alook (adel (ev e) v0) v) in Hh.
    rewrite alook_adel_o in Hh; [exact Hh|]. intros ->. apply Nn. left. reflexivity.
  - (* SLab *) rewrite dout_lab. pose proof (body_ok_lab B) as Bk. cbn [exec_s] in X. unfold mbind in X.
    destruct (exec_s Q f0 (SBlk b) e sg) as [[e2|] s2] eqn:Xb; [|discriminate X]. unfold mret in X. injection X as <- _.
    pose proof (IHf _ _ _ _ _ _ v d Bk Ty Th Xb N Nn Hd) as S0. rewrite dout_blk in S0. unfold Says in *.
    change (ewhy (at_label l e2)) with (caught l (ewhy e2)). cbn [fst snd].
    assert (Hl : holds (at_label l e2) v <-> holds e2 v) by (split; exact (fun H => H)).
    unfold caught. destruct (ewhy e2) as [[vs|m]|]; [exact Logic.I| |].
    + destruct S0 as (k & J & K). destruct (Nat.eqb_spec m l) as [->|Ne].
      * destruct (caught_in l _ (fst (dlist v b d)) k (or_introl J)) as (j & E & Ij). exists j. split; [exact E|]. intros Z Hh. exact (K (Ij Z) (proj1 Hl Hh)).
      * exists k. split; [|intros Z Hh; exact (K Z (proj1 Hl Hh))]. apply filter_In. split; [exact J|]. cbn [fst]. apply negb_true_iff, Nat.eqb_neq, Ne.
    + destruct S0 as (k & F & K). destruct (caught_in l (snd (dlist v b d)) _ k (or_intror F)) as (j & E & Ij). exists j. split; [exact E|].
      intros Z Hh. exact (K (Ij Z) (proj1 Hl Hh)).
  - (* SExit *) cbn [exec_s] in X. destruct (Nat.eqb _ never_lab); [discriminate X|]. unfold mret in X. injection X as <- _. cbn [dout]. unfold Says. cbn [ewhy snd]. exists d. split; [left; reflexivity|].
    intros Z Hh. exact (Hd Z Hh). Qed.

(** from a state at entry that the run bears out, the state where the statement falls through is borne out *)
Lemma dead_state : forall f s e sg e1 sg1 O v d, body_ok Q I rt s -> TyE O I rt e -> TyH O sg -> exec_s Q f s e sg = (Some e1, sg1) ->
  ewhy e = None -> ewhy e1 = None -> ~ In v (dnums s) -> (d = true -> ~ holds e v) -> fst (dout v s d) = Some true -> ~ holds e1 v.
Proof. intros f s e sg e1 sg1 O v d B Ty Th X N N1 Nn Hd Z.
  pose proof (@sound f s e sg e1 sg1 O v d B Ty Th X N Nn Hd) as S0.
  unfold Says in S0. rewrite N1 in S0. destruct S0 as (k & F & K). rewrite Z in F. injection F as <-. exact (K eq_refl). Qed.
(** a binding that is declared holds nothing *)
Lemma dead_decl : forall f v t e sg e1 sg1, nd e -> exec_s Q f (SDecl v t) e sg = (Some e1, sg1) -> ~ holds e1 v.
Proof. intros f v t e sg e1 sg1 [N _] X. destruct f as [|f]; [discriminate X|]. cbn [exec_s] in X. unfold mret in X. injection X as <- _.
  intros (k & l & lam & fm & H). unfold decl_var in H. cbn [ev] in H. change (alk (adel (ev e) v) v) with (alook (adel (ev e) v) v) in H.
  assert (A : forall a:list (nat*val), NoDup (map fst a) -> alook (adel a v) v = None).
  { induction a as [|[k0 y] r IH]; intro Nd; [reflexivity|]. cbn [map fst] in Nd. inversion Nd as [|? ? Ni Nr]; subst. cbn [adel]. destruct (Nat.eqb_spec k0 v) as [->|Ne].
    - destruct (alook r v) eqn:Q9; [|reflexivity]. exfalso. apply Ni. apply alook_In in Q9. apply in_map_iff. exists (v,v0). auto.
    - cbn [alook]. destruct (Nat.eqb_spec k0 v); [contradiction|exact (IH Nr)]. }
  rewrite (A _ N) in H. discriminate H. Qed.
(** where the analysis, entered with a variable that may hold, falls through with it uninitialized, the run leaves it so; and a declaration
    leaves its binding so *)
Lemma dead_after : forall f s e sg e1 sg1 O v, body_ok Q I rt s -> TyE O I rt e -> TyH O sg -> exec_s Q f s e sg = (Some e1, sg1) ->
  ewhy e = None -> ewhy e1 = None -> nd e -> (dz v s = true /\ ~ In v (dnums s)) \/ (exists t, s = SDecl v t) -> ~ holds e1 v.
Proof. intros f s e sg e1 sg1 O v B Ty Th X N N1 Nd [[Z Nn]|[t ->]].
  - refine (dead_state f s e sg e1 sg1 O v false B Ty Th X N N1 Nn (fun H => match Bool.diff_false_true H with end) _).
    unfold dz in Z. destruct (fst (dout v s false)) as [[|]|]; try discriminate Z. reflexivity.
  - exact (dead_decl f v t e sg e1 sg1 Nd X). Qed.
End Frame.
End WithTable.

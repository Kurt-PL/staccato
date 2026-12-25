(** LoopInduction.v -- the induction over the run: every part of the run leaves a log in which two entries of which the first does not lead to the second
    have between them the exit of a lap of a loop around both ([LPn]), and in which a name in scope twice is in scope all between ([ContL]); and each part
    leads from where it begins to its entries, and from them to where it is left ([PW]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf Resolve TokenGhost UnfoldedFacts WalkCounters Trace TraceSem LoggedRun RunKinds LifetimeCover RecordEventsOk LifetimeCoverRun ResultCellsEmpty LoopWalk LoopRun LoopWalkBeside.
From Staccato Require Import RecordStatement Branches Stops.
From Staccato Require CellNames RecordLog RecordRun DanglingTrace.

Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma reach_grows : forall g g', Reach g g' -> RecordLog.grows g g'.
Proof. intros g g' (l & A & _). exists l. exact A. Qed.
Lemma adel_some : forall (A:Type) (l:list (nat*A)) k u x, NoDup (map fst l) -> alook (adel l k) u = Some x -> alook l u = Some x.
Proof. intros A l k u x N H. rewrite alook_adel in H by exact N. destruct (Nat.eqb k u); [discriminate H|exact H]. Qed.

(** the names that leave the scope *)
Lemma gkill_vm : forall l e g, (forall o, In o (vstack g) -> o = None) -> NoDup (map fst (vm g)) ->
  let g' := snd (fold_left CellNames.pop1 l (e,g)) in
  (forall v c, alook (vm g') v = Some c -> alook (vm g) v = Some c) /\ stk (bks g') = stk (bks g) /\ nv g' = nv g.
Proof. induction l as [|d r IH]; intros e g Vs Nd; cbn [fold_left]; [cbn; auto|].
  set (a := CellNames.pop1 (e,g) d).
  assert (S : (forall v c, alook (vm (snd a)) v = Some c -> alook (vm g) v = Some c) /\ stk (bks (snd a)) = stk (bks g) /\ nv (snd a) = nv g /\
              (forall o, In o (vstack (snd a)) -> o = None) /\ NoDup (map fst (vm (snd a)))).
  { unfold a, CellNames.pop1. cbv zeta.
    set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
    set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
    assert (S2 : CellNames.same_ g g2) by (unfold g2; destruct (alook (eo e) (dn d)); [apply CellNames.emit_same|repeat split]).
    assert (S3 : CellNames.same_ g2 g3) by (unfold g3; destruct (alook (vm g2) (dn d)); [apply CellNames.emit_same|repeat split]).
    destruct S2 as (V2 & T2 & N2 & K2). destruct S3 as (V3 & T3 & N3 & K3). cbn [snd].
    assert (T : vstack g3 = vstack g) by congruence. assert (V : vm g3 = vm g) by congruence.
    unfold gunbind. rewrite T. destruct (rev (vstack g)) as [|o s] eqn:Rv.
    - split; [rewrite V; auto|]. split; [congruence|]. split; [congruence|]. rewrite T, V. auto.
    - assert (In_ : forall x, In x (o :: s) -> x = None) by (intros x Hx; apply Vs; apply in_rev; rewrite Rv; exact Hx).
      rewrite (In_ o (or_introl eq_refl)). cbn [gset vm vstack nv bks restore]. rewrite V.
      split; [intros v c H; exact (adel_some _ _ _ Nd H)|]. split; [congruence|]. split; [congruence|]. split.
      + intros x Hx. apply In_. right. apply in_rev in Hx. exact Hx.
      + apply adel_nd, Nd. }
  destruct S as (A & B & C & D & E). destruct a as [e1 g1] eqn:Ea. cbn [snd] in *.
  destruct (IH e1 g1 D E) as (A' & B' & C'). split; [intros v c H; apply A, A', H|]. split; [congruence|congruence]. Qed.

Lemma kill_top : forall e g sg e1 e2 sg2 ds N, decl e1 = decl e ++ ds -> Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds ->
  nd e1 -> (forall o, In o (vstack g) -> o = None) -> NoDup (map fst (vm g)) ->
  kill_decl e1 (length (decl e)) sg = (Some e2, sg2) ->
  let g' := gkill e1 (length (decl e)) g in
  (forall n, Top (vm g') e2 n -> Top (vm g) e1 n) /\ stk (bks g') = stk (bks g) /\ nv g' = nv g /\ nid sg2 = nid sg.
Proof. intros e g sg e1 e2 sg2 ds N D1 D2 Nd Vs Vn Kd g'.
  destruct (@gkill_vm (rev (skipn (length (decl e)) (decl e1))) e1 g Vs Vn) as (A & B & C). rewrite <- CellNames.gkill_pop in A, B, C. fold g' in A, B, C.
  destruct (@kill_decl_env _ _ _ _ _ Kd) as (Ke1 & Ke2 & _ & _).
  assert (Sk : skipn (length (decl e)) (decl e1) = ds) by (rewrite D1, skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  rewrite Sk in Ke2.
  assert (Hr : Forall (fun d => dsv d = None /\ dso d = None) (rev ds)).
  { apply Forall_rev. eapply Forall_impl; [|exact D2]. intros dd (_ & X). exact X. }
  destruct (@ub_spec (rev ds) e1 Nd Hr) as (_ & _ & Uo).
  split.
  { intros n [(v & c & H & ->)|(o & i & H & ->)].
    - left. exists v, c. split; [exact (A v c H)|reflexivity].
    - right. exists o, i. split; [|reflexivity]. rewrite Ke2, Uo in H. destruct (smem_ o _); [discriminate H|exact H]. }
  split; [exact B|]. split; [exact C|].
  unfold kill_decl in Kd. unfold mbind at 1 in Kd.
  match type of Kd with context [mfold ?f ?l e1 sg] => destruct (mfold f l e1 sg) as [[e'|] s1] eqn:M; [|discriminate Kd] end.
  unfold mret in Kd. injection Kd as <- <-. exact (proj1 (proj2 (@CellNames.kill_env _ _ _ _ _ M))). Qed.

Section Run.
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.
  Hypothesis Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h)).
  Variable ws : facts.
  Hypothesis Wfws : WFb ws.

  Record Typ (I:tinfo) (rt:option ty) (O:RunKinds.oty) (sc:list nat) (K:list (nat*env)) (e:env) (g:ghost) (sg:Sem.st) : Prop := {
    ty_inv : Inv I sc g e; ty_kok : Kok K g; ty_e : TyE O I rt e; ty_h : TyH O sg }.
  Definition WPs (d:nat) (s:stmt) (fr p base:nat) : Prop :=
    match s with
    | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => exists F b w, ffid F = fr /\ WG F w b /\ fpos w = p /\ fnf w = base /\ Inc ws w (snd (WS Q d s b F w))
    | SCall v g args => exists F b w0, ffid F = fr /\ WG F w0 b /\ fpos w0 = S p /\ fnf w0 = base /\
                          Inc ws w0 (snd (call_u Q no_dtor d F w0 v g args b))
    | SRet _ => In (Leave (S p) fr None) (falt ws)
    | SExit l => l <> never_lab -> In (Leave (S p) fr (Some l)) (falt ws)
    | _ => True end.
  Lemma wpl_cons : forall d s r fr p base, WPl Q ws d (s :: r) fr p base ->
    WPs d s fr p base /\ WPl Q ws d r fr (p + npos Q d s) (base + nframes Q d s).
  Proof. intros d s r fr p base (F & b & D & w & Fi & G & P & N & H).
    destruct (@walk_cons _ Q ws d s r b D F w G H) as (A & B & F1 & w1 & D1 & G1 & I1 & P1 & N1 & H1).
    split.
    - destruct s; try exact Logic.I; try (cbn [SubW WPs] in A |- *; rewrite <- P, <- Fi; exact A); try exact (ex_intro _ F (ex_intro _ b (ex_intro _ w (conj Fi (conj G (conj P (conj N A))))))).
      destruct (B _ _ _ eq_refl) as (w0 & G0 & P0 & N0 & H0).
      assert (P0' : fpos w0 = S p) by lia. assert (N0' : fnf w0 = base) by lia.
      exact (ex_intro _ F (ex_intro _ b (ex_intro _ w0 (conj Fi (conj G0 (conj P0' (conj N0' H0))))))).
    - exists F1, b, D1, w1. split; [congruence|]. split; [exact G1|]. split; [lia|]. split; [lia|exact H1]. Qed.

  (** the positions from [p] on, [n] behind it: control goes elsewhere than to the next position only where the part itself has it so ([X]) *)
  Definition Own (X:spot -> nat -> Prop) (p n:nat) : Prop :=
    (forall a r, p <= a < p + n -> In (Goto a r) (falt ws) -> X Jump a) /\ (forall a, p < a <= p + n -> left ws a -> X Out a) /\ p + n < fpos ws /\
    (forall a f o, p < a <= p + n -> In (Ends f o a) (falt ws) -> X Dies a).
  Lemma own_sub : forall (X Y:spot -> nat -> Prop) p n p' n', Own X p n -> p <= p' -> p' + n' <= p + n ->
    (forall k a, X k a -> inr_ k p' n' a -> Y k a) -> Own Y p' n'.
  Proof. intros X Y p n p' n' (A & B & C & D) L1 L2 H. split; [|split; [|split; [lia|]]].
    - intros a r Ra I. apply (H Jump a); [apply (A a r); [lia|exact I]|exact Ra].
    - intros a Ra I. apply (H Out a); [apply (B a); [lia|exact I]|exact Ra].
    - intros a f o Ra I. apply (H Dies a); [apply (D a f o); [lia|exact I]|exact Ra]. Qed.
  (** what is read off the syntax *)
  Definition OwnS (d:nat) (s:stmt) (p:nat) : Prop := Own (fun k a => Ms Q k d a s p) p (npos Q d s).
  Definition OwnL (d:nat) (l:list stmt) (p:nat) : Prop := Own (fun k a => Ml Q k d a l p) p (pl_ Q d l).
  Lemma own_next : forall X p n a, Own X p n -> p <= a < p + n -> ~ X Jump a -> First ws a (S a).
  Proof. intros X p n a (A & _) Ra N. right. right. split; [reflexivity|]. intros r I. exact (N (A a r Ra I)). Qed.
  Lemma own_stay : forall X p n a, Own X p n -> p < a <= p + n -> ~ X Out a -> ~ left ws a.
  Proof. intros X p n a (_ & B & _) Ra N I. exact (N (B a Ra I)). Qed.
  Lemma own_alive : forall X p n a, Own X p n -> p < a <= p + n -> ~ X Dies a -> forall f o, ~ In (Ends f o a) (falt ws).
  Proof. intros X p n a (_ & _ & _ & D) Ra N f o I. exact (N (D a f o Ra I)). Qed.
  Lemma own_head : forall d s r p, OwnL d (s::r) p -> OwnS d s p.
  Proof. intros d s r p H. refine (@own_sub _ _ p _ p (npos Q d s) H (le_n _) _ _); [unfold pl_; cbn [fold_right]; lia|]. cbv beta. intros k a X R.
    rewrite Ml_cons in X. destruct X as [X|X]; [exact X|]. apply Ml_in in X. unfold inr_ in *. destruct k; lia. Qed.
  Lemma own_tail : forall d s r p, OwnL d (s::r) p -> OwnL d r (p + npos Q d s).
  Proof. intros d s r p H. refine (@own_sub _ _ p _ (p + npos Q d s) (pl_ Q d r) H _ _ _); [lia|unfold pl_; cbn [fold_right]; lia|]. cbv beta. intros k a X R.
    rewrite Ml_cons in X. destruct X as [X|X]; [|exact X]. apply Ms_in in X. unfold inr_ in *. destruct k; lia. Qed.

  Definition Kn (K:list (nat*env)) (fr:nat) : Prop := Forall (fun k => fst k < fr) K.
  Lemma rp_range : forall K fr e g sg L p1 n1 p n x, RP ws K fr e g sg L p1 n1 x -> p <= p1 -> p1 + n1 <= p + n -> RP ws K fr e g sg L p n x.
  Proof. intros K fr e g sg L p1 n1 p n x [(N & EN & R & Lp) B C E] A1 A2. constructor; try assumption.
    exists N. split; [exact EN|]. split; [|exact Lp].
    replace (tr (snd (fst x))) with (tr (snd (fst x)) ++ []) by apply app_nil_r. eapply rg_weak; [exact R|exact A1|exact A2]. Qed.

  Definition SOK (fu:nat) : Prop := forall s fr p base d K I rt O sc e g sg L,
    fu <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> body_ok Q I rt s -> nolet s -> (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) ->
    Kn K fr -> fr <= base -> WPs d s fr p base -> Core K fr e g sg L -> Quietp g L -> OwnS d s p -> ~ left ws p ->
    RP ws K fr e g sg L p (npos Q d s) (uexec Q fu p fr base d K s e g sg L) /\ PW ws fr L p (npos Q d s) (uexec Q fu p fr base d K s e g sg L).
  Definition LOK (f:nat) : Prop := forall l fr p base d K I rt O sc e g sg L,
    f <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> Forall (body_ok Q I rt) l -> nolet_l l -> (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) ->
    Kn K fr -> fr <= base -> WPl Q ws d l fr p base -> Core K fr e g sg L -> Quietp g L -> OwnL d l p -> ~ left ws p ->
    RP ws K fr e g sg L p (pl_ Q d l) (ugo Q f fr d K l p base e g sg L) /\ PW ws fr L p (pl_ Q d l) (ugo Q f fr d K l p base e g sg L).

  Lemma ugo_fst : forall f fr d K l p base e g sg L L', fst (ugo Q f fr d K l p base e g sg L) = fst (ugo Q f fr d K l p base e g sg L').
  Proof. intros f fr d K. induction l as [|a r IH]; intros p base e g sg L L'; [reflexivity|]. cbn [ugo].
    assert (E : fst (uexec Q f p fr base d K a e g sg L) = fst (uexec Q f p fr base d K a e g sg L')) by (rewrite !uexec_texec; reflexivity).
    destruct (uexec Q f p fr base d K a e g sg L) as [[r1 g1] L1]; destruct (uexec Q f p fr base d K a e g sg L') as [[r2 g2] L2].
    cbn [fst] in E. injection E as <- <-. destruct r1 as [[e1|] sg1]; [|reflexivity].
    destruct (retstop a e1); [reflexivity|]. apply IH. Qed.

  (** the typing after a statement *)
  Lemma typ_after : forall f s p fr base d K I rt O sc e g sg L e1, Typ I rt O sc K e g sg -> body_ok Q I rt s -> nolet s ->
    (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) ->
    fst (fst (fst (uexec Q f p fr base d K s e g sg L))) = Some e1 ->
    exists ds O1, decl e1 = decl e ++ ds /\ (forall v, In v (names_ ds) -> In v (dnums s)) /\
      Typ I rt O1 (sc ++ names_ ds) K e1 (snd (fst (uexec Q f p fr base d K s e g sg L))) (snd (fst (fst (uexec Q f p fr base d K s e g sg L)))).
  Proof. intros f s p fr base d K I rt O sc e g sg L e1 [V Kk Ty Th] B N Fr Nd E.
    pose proof (@stmt_inv _ Q Po Qst Qnd f s fr p base d K I rt e g sg [] O sc V Kk Ty Th B N Fr Nd (Forall_nil _)) as [_ H].
    destruct (@run_typed _ Q Po f p fr base d K s e g sg L I rt O e1 B Ty Th E) as (O1 & Ty1 & Th1).
    assert (Ef : fst (uexec Q f p fr base d K s e g sg L) = fst (uexec Q f p fr base d K s e g sg [])) by (rewrite !uexec_texec; reflexivity).
    rewrite <- Ef in H. destruct (H e1 E) as (ds & D1 & D2 & _ & D4 & D5 & _).
    exists ds, O1. split; [exact D1|]. split.
    { intros v Hv. apply in_map_iff in Hv as (x & <- & Ix). rewrite Forall_forall in D2. exact (proj1 (D2 x Ix)). }
    constructor; [exact D4|unfold Kok in *; rewrite D5; exact Kk|exact Ty1|exact Th1]. Qed.

  (* ---------- the lists ---------- *)
  Lemma list_of : forall f, SOK f -> LOK f.
  Proof. intros f IH l. induction l as [|s r IHr]; intros fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nl0.
    - cbn [ugo]. split; [|exists []; split; [reflexivity|exact (pth_nil fr _ L e Go Nl0)]].
      apply rp_still; [apply C|apply RecordLog.grows_refl|]. intros e' E. injection E as <-. split; [exact C|]. split; [exact Qp|].
      split; [lia|]. split; [lia|]. split; [auto|apply C].
    - inversion Bo as [|? ? Bs Br]; subst. inversion Nl as [|? ? Ns Nr]; subst.
      change (dnl (s :: r)) with (dnums s ++ dnl r) in Fr, Nd. destruct (nodup_split _ _ _ Nd) as (Us & Ur & Dj).
      assert (Frs : forall v, In v (dnums s) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
      destruct (wpl_cons Wp) as [Ws Wr].
      assert (Pn : pl_ Q d (s :: r) = npos Q d s + pl_ Q d r) by reflexivity. pose proof (proj1 (proj2 (proj2 Ow))) as Lf. rewrite Pn in Lf |- *.
      pose proof (@IH s fr p base d K I rt O sc e g sg L Fd T Go Bs Ns Frs Us Kk Le Ws C Qp (own_head Ow) Nl0) as [P1 W1].
      cbn [ugo].
      pose proof (@typ_after f s p fr base d K I rt O sc e g sg L) as Ta.
      destruct (uexec Q f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1] eqn:U; cbn [fst snd] in Ta.
      2:{ split; [eapply rp_range; [exact P1|apply le_n|lia]|exact (pw_none (pl_ Q d (s::r)) W1 eq_refl)]. }
      destruct (retstop s e1) eqn:Rs.
      { split; [eapply rp_range; [exact P1|apply le_n|lia]|]. refine (pw_exit W1 _ _); [|lia]. unfold retstop in Rs. destruct (ewhy e1); [discriminate|discriminate Rs]. }
      pose proof (going _ _ Rs) as Ew.
      destruct (Ta e1 T Bs Ns Frs Us eq_refl) as (ds & O1 & D1 & D2 & T1).
      destruct (rp_ok P1 eq_refl) as (C1 & Q1 & _). cbn [fst snd] in C1, Q1.
      assert (Fr1 : forall v, In v (dnl r) -> ~ In v (sc ++ names_ ds)).
      { intros v Hv I0. apply in_app_or in I0 as [I0|I0].
        - exact (Fr v (in_or_app _ _ _ (or_intror Hv)) I0).
        - exact (Dj v (D2 v I0) Hv). }
      pose proof (IHr fr (p + npos Q d s) (base + nframes Q d s) d K I rt O1 (sc ++ names_ ds) e1 g1 sg1 L1 Fd T1 Ew Br Nr Fr1 Ur Kk
                    ltac:(lia) Wr C1 Q1 (own_tail Ow) (pw_end W1 Ew)) as [P2 W2].
      exact (rp_seq P1 W1 Ew P2 W2 ltac:(lia)). Qed.

  Lemma gkill_noacc : forall e n g, exists l, RecordLeaf.adds g (gkill e n g) l /\ Forall (fun ev => accs_e ev = []) l.
  Proof. intros e n g. unfold gkill. generalize (rev (skipn n (decl e))). intro ents.
    set (P := fun g9 g8 => exists l, RecordLeaf.adds g9 g8 l /\ Forall (fun ev => accs_e ev = []) l).
    assert (R : forall a, P a a) by (intro a; exists []; split; [apply RecordLeaf.adds_refl|constructor]).
    assert (T : forall a b c, P a b -> P b c -> P a c).
    { intros a b c (l1 & A1 & F1) (l2 & A2 & F2). exists (l1 ++ l2). split; [exact (RecordLeaf.adds_trans A1 A2)|apply Forall_app; split; assumption]. }
    assert (E : forall a i, P a (emit a [EEnd i])) by (intros a i; exists [EEnd i]; split; [apply RecordLeaf.adds_emit|repeat constructor]).
    assert (U : forall a v, P a (gunbind a v)) by (intros a v; unfold gunbind; destruct (rev (vstack a)); exists []; (split; [reflexivity|constructor])).
    change (P g (snd (fold_left (fun (a:env*ghost) d =>
       let '(e1,g1) := a in
       let g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end in
       let g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end in
       (unbind e1 d, gunbind g3 (dn d))) ents (e, g)))).
    revert e g. induction ents as [|d r IH]; intros e g; [apply R|]. cbn [fold_left].
    set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
    set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
    eapply T; [|apply IH].
    assert (A : P g g2) by (unfold g2; destruct (alook (eo e) (dn d)); [apply E|apply R]).
    assert (B : P g2 g3) by (unfold g3; destruct (alook (vm g2) (dn d)); [apply E|apply R]).
    exact (T _ _ _ A (T _ _ _ B (U _ _))). Qed.

  (** with what is silent this makes it still *)
  Lemma still_of : forall g g' l l', RecordLeaf.adds g g' l -> Forall silent l -> RecordLeaf.adds g g' l' -> Forall (fun ev => accs_e ev = []) l' -> Forall still l.
  Proof. intros g g' l l' A S A' N. assert (E : l' = l).
    { apply RecordLog.tr_adds in A, A'. rewrite A in A'. apply app_inv_head in A'. symmetry. exact A'. }
    subst l'. rewrite Forall_forall in *. intros x I. split; auto. Qed.
  Lemma gtemps_noacc : forall n g, exists l, RecordLeaf.adds g (gtemps n g) l /\ Forall (fun ev => accs_e ev = []) l.
  Proof. intros n g. eexists. split; [apply RecordLeaf.adds_emit|]. apply Forall_forall. intros x I. apply in_map_iff in I as (c & <- & _). reflexivity. Qed.
  (* ---------- a block ---------- *)
  Ltac npl := repeat match goal with
    | |- context [pl_ Q ?d ?l] => change (pl_ Q d l) with (nposl Q d l)
    | X : context [pl_ Q ?d ?l] |- _ => change (pl_ Q d l) with (nposl Q d l) in X end.
  Lemma block_ok : forall f, LOK f ->
    forall l fr p base d K I rt O sc e g sg L,
    f <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> Forall (body_ok Q I rt) l -> nolet_l l -> (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) ->
    Kn K fr -> fr <= base -> WPl Q ws d l fr p base -> Core K fr e g sg L -> Quietp g L -> OwnL d l p -> ~ left ws p ->
    (forall f o, ~ In (Ends f o (p + pl_ Q d l + 1)) (falt ws)) ->
    let q := p + pl_ Q d l + 1 in
    let x := blockend q fr K e (length (decl e)) (ugo Q f fr d K l p base e g sg L) in
    RP ws K fr e g sg L p (pl_ Q d l + 1) x /\ PW ws fr L p (pl_ Q d l) x /\
    forall e2, fst (fst (fst x)) = Some e2 ->
      let g2 := snd (fst x) in let sg2 := snd (fst (fst x)) in
      (exists O2, Typ I rt O2 sc K e2 g2 sg2) /\
      exists N0 z, snd x = (z :: N0) ++ L /\ epos z = q /\ en z = length (evs g2) /\ efr z = (fr,e2)::K /\ evms z = vm g2 :: vks g2 /\
        ers z = rslot g2 :: map (fun y => f_rslot (snd y)) (stk (bks g2)) /\ Rg p (pl_ Q d l + 1) (tr g2) (z :: N0) /\
        (forall b n, Named (efr z) (evms z) b n -> ~ Nm fr base (dnl l) b).
  Proof. intros f LO l fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp Nz q x.
    pose proof (@LO l fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp) as [P1 W1].
    pose proof T as [V Kok_ Ty Th].
    pose proof (@LifetimeCoverRun.list_of _ Q Po f (@stmt_inv _ Q Po Qst Qnd f) l fr p base d K I rt e g sg [] O sc V Kok_ Ty Th Bo Nl Fr Nd (Forall_nil _)) as [Lg0 H0].
    rewrite (@ugo_fst f fr d K l p base e g sg [] L) in H0.
    assert (Ty_ : forall e1, fst (fst (fst (ugo Q f fr d K l p base e g sg L))) = Some e1 ->
              exists O1, TyE O1 I rt e1 /\ TyH O1 (snd (fst (fst (ugo Q f fr d K l p base e g sg L))))).
    { intros e1 E.
      assert (Bb : body_ok Q I rt (SBlk l) -> True) by auto. clear Bb.
      assert (G : forall l p base e g sg L O e1, Forall (body_ok Q I rt) l -> TyE O I rt e -> TyH O sg ->
                 fst (fst (fst (ugo Q f fr d K l p base e g sg L))) = Some e1 ->
                 exists O1, TyE O1 I rt e1 /\ TyH O1 (snd (fst (fst (ugo Q f fr d K l p base e g sg L))))).
      { induction l0 as [|a r IH]; intros p0 b0 e0 g0' sg0 L0 O0 e3 B0 Ty0 Th0 E0; cbn [ugo] in *.
        - injection E0 as <-. exists O0. auto.
        - inversion B0 as [|? ? Ba Br]; subst.
          pose proof (@run_typed _ Q Po f p0 fr b0 d K a e0 g0' sg0 L0 I rt O0) as Rt.
          destruct (uexec Q f p0 fr b0 d K a e0 g0' sg0 L0) as [[[[e4|] sg4] g4] L4]; cbn [fst snd] in *; [|discriminate E0].
          destruct (Rt e4 Ba Ty0 Th0 eq_refl) as (O1 & T1 & H1).
          destruct (retstop a e4).
          + cbn [fst snd] in *. injection E0 as <-. eauto.
          + exact (IH _ _ _ _ _ _ _ _ Br T1 H1 E0). }
      exact (G l p base e g sg L O e1 Bo Ty Th E). }
    unfold x. unfold blockend.
    destruct (ugo Q f fr d K l p base e g sg L) as [[[[e1|] sg1] g1] L1] eqn:U.
    2:{ split; [eapply rp_range; [exact P1|apply le_n|lia]|]. split; [exact W1|intros e2 E; discriminate E]. }
    cbn [fst snd] in H0, Ty_.
    destruct (H0 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & N1).
    destruct (Ty_ e1 eq_refl) as (O1 & Ty1 & Th1).
    destruct P1 as [Lg Ct Gr Ok]. cbn [fst snd] in Lg, Ct, Gr, Ok.
    destruct Lg as (N & EN & Rn & Lp). destruct W1 as (N' & EN' & W1). cbn [fst snd] in EN', W1. rewrite EN in EN'. apply app_inv_tail in EN'. subst N'. destruct (Ok e1 eq_refl) as (C1 & Q1 & S1).
    assert (Dc : forall v, in_decl e v = true -> In v sc).
    { intros v H. apply (iv_force V). unfold in_force. rewrite H. reflexivity. }
    pose proof (@exit_post _ I sc (dnl l) q fr K e g e1 sg1 g1 [] true ltac:(exact (Forall_nil _))) as Ex.
    assert (Lg1 : LogOk g1 []) by apply Forall_nil.
    pose proof (@exit_post _ I sc (dnl l) q fr K e g e1 sg1 g1 [] true Lg1 ds D1 D2 V1 K1 R1 N1 Kok_
                  (fun v Hv Hn => Fr v Hn Hv) Dc) as [_ Ep]. clear Ex. cbv zeta in Ep.
    cbv zeta.
    destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2] eqn:Kd.
    2:{ cbn [fst snd].
        set (g2 := gkill e1 (length (decl e)) g1). assert (Qt : RecordRun.quiet_to g1 g2) by apply RecordRun.qt_gkill.
        destruct (RecordRun.qt_grows Qt) as (l0 & A0).
        assert (T2 : tr g2 = tr g1 ++ l0) by exact (RecordLog.tr_adds A0).
        split; [|split; [|intros e2 E; discriminate E]].
        - constructor; cbn [fst snd]; [|exact Ct|exact (RecordLog.grows_trans Gr (ex_intro _ l0 A0))|intros e' E; discriminate E].
          exists N. split; [exact EN|]. rewrite T2. split; [eapply rg_weak; [exact Rn|lia|lia]|]. apply lpn_tr; [|exact Lp]. intros y Iy. exact (proj2 (Rn y Iy)).
        - exists N. split; [exact EN|]. cbn [fst snd]. rewrite T2. apply pth_tr; [intros y Iy; exact (proj2 (Rn y Iy))|]. exact (pth_none _ _ W1 eq_refl). }
    cbn [fst snd] in Ep.
    destruct (Ep e2 eq_refl) as (ds2 & E1 & _ & Ds & V2 & K2 & _ & N2). clear Ep.
    rewrite (Ds eq_refl) in V2. cbn [names_ map] in V2. rewrite app_nil_r in V2.
    set (g2 := snapshot e2 sg2 (gkill e1 (length (decl e)) g1)) in *.
    assert (Vs : forall o, In o (vstack g1) -> o = None).
    { intros o Ho. rewrite (iv_vst V1) in Ho. exact (repeat_spec _ _ _ Ho). }
    destruct (@kill_top e g1 sg1 e1 e2 sg2 ds (dnl l) D1 D2 (iv_nd V1) Vs (iv_vnd V1) Kd) as (Tp & Sk & Nv & Ni).
    assert (Qt : RecordRun.quiet_to g1 g2) by (eapply RecordRun.qt_trans; [apply RecordRun.qt_gkill|apply RecordRun.qt_snap]).
    destruct Qt as (Sk2 & l0 & A0 & Sl & _).
    assert (Gr2 : RecordLog.grows g1 g2) by (exists l0; exact A0).
    assert (S12 : Stp K fr e1 g1 sg1 K fr e2 g2 sg2).
    { assert (H : forall n, HasS K fr e2 g2 n -> HasS K fr e1 g1 n).
      { intros n Hn. unfold HasS, vks in *. rewrite Sk2 in Hn. apply has_cons in Hn. apply has_cons. destruct Hn as [Hn|Hn]; [left|right; exact Hn].
        exact (Tp n Hn). }
      assert (Nv2 : nv g2 = nv g1) by exact Nv.
      split; [lia|]. split; [lia|]. split; [intros n Hn; left; exact (H n Hn)|].
      intros n Hn. destruct C1 as (_ & B & _). apply (@bnd_mono g1 sg1); [lia|lia|apply B, H, Hn]. }
    pose proof (core_stp C1 S12 Gr2) as C2.
    pose proof (core_note q None C2) as C3.
    set (z := mkE (length (evs g2)) q None ((fr,e2)::K) (vm g2 :: vks g2) (rslot g2 :: map (fun y => f_rslot (snd y)) (stk (bks g2)))).
    change (note g2 q None ((fr,e2)::K) L1) with (z :: L1) in *.
    assert (Len : length (evs g1) <= length (evs g2)) by exact (len_grows Gr2).
    assert (Rn2 : Rg p (pl_ Q d l + 1) (tr g2) (z :: N)).
    { intros y [<-|Iy].
      - cbn [epos en z]. unfold tr, q. rewrite length_rev. lia.
      - destruct (Rn y Iy) as [A B]. split; [lia|]. unfold tr in *. rewrite length_rev in *. lia. }
    assert (Sl2 : Forall still l0).
    { destruct (gkill_noacc e1 (length (decl e)) g1) as (l9 & A9 & F9). exact (still_of A0 Sl A9 F9). }
    assert (Q2 : Quietp g2 L1) by exact (quiet_silent C1 Q1 A0 Sl2).
    assert (Ew : ewhy e2 = ewhy e1) by exact (kill_decl_why _ _ _ Kd).
    assert (Sz : Idle ws (tr g2) z L1) by (split; [exact (sg_note Q2 q None ((fr,e2)::K))|intros (_ & f9 & o9 & I9); exact (Nz f9 o9 I9)]).
    assert (T2 : tr g2 = tr g1 ++ l0) by exact (RecordLog.tr_adds A0).
    assert (Lp2 : LPn ws (tr g2) (z :: N) L).
    { change (z :: N) with ([z] ++ N). apply lpn_app; [|apply lpn_one; intro D9; exfalso; exact (proj2 Sz D9)|].
      - rewrite T2. apply lpn_tr; [|exact Lp]. intros y Iy. exact (proj2 (Rn y Iy)).
      - intros B v Cz C1_ u D0 Ep Eq9 _. destruct B as [|b0 B]; cbn [app] in Ep; [|destruct B; discriminate Ep]. injection Ep as <- <-. right. right. cbn [app].
        replace (C1_ ++ u :: D0 ++ L) with L1 by (rewrite EN, Eq9, <- app_assoc; reflexivity). exact Sz. }
    split; [|split].
    - constructor; cbn [fst snd].
      + exists (z :: N). split; [rewrite EN; reflexivity|]. split; [exact Rn2|exact Lp2].
      + exact (proj1 (proj2 (proj2 (proj2 C3)))).
      + exact (RecordLog.grows_trans Gr Gr2).
      + intros e' E. injection E as <-. split; [exact C3|]. split; [apply quiet_note|]. exact (stp_trans S1 S12).
    - exists (z :: N). split; [rewrite EN; reflexivity|]. cbn [fst snd]. apply pth_quiet; [rewrite <- EN; exact Sz|]. rewrite T2.
      apply pth_tr; [intros y Iy; exact (proj2 (Rn y Iy))|]. destruct W1 as [W1 W2]. constructor; [exact W1|]. intros e' E. injection E as <-.
      destruct (W2 e1 eq_refl) as (y & Ty9 & W3). exists y. split; [|exact W3]. unfold Tgt in *. rewrite Ew. exact Ty9.
    - intros e3 E. cbn [fst snd] in *. injection E as <-. split.
      + exists O1. constructor; [exact V2|unfold Kok in *; rewrite K2; exact Kok_| |].
        * exact (proj1 (@kill_decl_typed _ O1 I rt _ _ _ _ _ Ty1 Th1 Kd)).
        * exact (proj2 (@kill_decl_typed _ O1 I rt _ _ _ _ _ Ty1 Th1 Kd)).
      + exists N, z. split; [rewrite EN; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; [exact Rn2|].
        intros b n Hn. cbn [efr evms z] in Hn. destruct b as [|f0 v|f0 o]; [destruct Hn| |].
        * destruct Hn as (e0 & m0 & c & I0 & A & _). cbn [combine] in I0. destruct I0 as [I0|I0].
          -- injection I0 as <- <- <-. pose proof (iv_sc V2 _ A) as Sc. unfold Nm. intros [X|[_ X]]; [lia|exact (Fr v X Sc)].
          -- apply in_combine_l in I0. unfold Kn in Kk. rewrite Forall_forall in Kk. specialize (Kk _ I0). cbn [fst] in Kk.
             unfold Nm. intros [X|[X _]]; lia.
        * destruct Hn as (e0 & i & [I0|I0] & A & _).
          -- injection I0 as <- <-.
             assert (Sc : In o sc).
             { apply (iv_force V2). unfold in_force. rewrite A. apply orb_true_r. }
             unfold Nm. intros [X|[_ X]]; [lia|exact (Fr o X Sc)].
          -- unfold Kn in Kk. rewrite Forall_forall in Kk. specialize (Kk _ I0). cbn [fst] in Kk. unfold Nm. intros [X|[X _]]; lia. Qed.
  Lemma rp_start : forall K fr e g sg sg0 L p n x, Stp K fr e g sg K fr e g sg0 -> RP ws K fr e g sg0 L p n x -> RP ws K fr e g sg L p n x.
  Proof. intros K fr e g sg sg0 L p n x S [A B C D]. constructor; try assumption. intros e' E. destruct (D e' E) as (X & Y & Z).
    split; [exact X|]. split; [exact Y|]. exact (stp_trans S Z). Qed.
  Lemma stp_top : forall K fr e g sg e1 g1 sg1 L, Core K fr e g sg L -> stk (bks g1) = stk (bks g) -> nv g <= nv g1 -> nid sg <= nid sg1 ->
    (forall n, Top (vm g1) e1 n -> Top (vm g) e n \/ (Frsh g sg n /\ Bnd g1 sg1 n)) -> Stp K fr e g sg K fr e1 g1 sg1.
  Proof. intros K fr e g sg e1 g1 sg1 L (_ & B & _) Sk N1 N2 H.
    assert (X : forall n, HasS K fr e1 g1 n -> (HasS K fr e g n /\ Bnd g1 sg1 n) \/ (Frsh g sg n /\ Bnd g1 sg1 n)).
    { intros n Hn. unfold HasS, vks in *. rewrite Sk in Hn. apply has_cons in Hn. destruct Hn as [Hn|Hn].
      - destruct (H n Hn) as [Y|Y]; [left|right; exact Y].
        assert (Z : Has ((fr,e)::K) (vm g :: map (fun x => f_vm (snd x)) (stk (bks g))) n) by (apply has_cons; left; exact Y).
        split; [exact Z|]. exact (@bnd_mono g sg g1 sg1 n N1 N2 (B n Z)).
      - assert (Z : Has ((fr,e)::K) (vm g :: map (fun x => f_vm (snd x)) (stk (bks g))) n) by (apply has_cons; right; exact Hn).
        left. split; [exact Z|]. exact (@bnd_mono g sg g1 sg1 n N1 N2 (B n Z)). }
    split; [exact N1|]. split; [exact N2|]. split.
    - intros n Hn. destruct (X n Hn) as [[Y _]|[Y _]]; auto.
    - intros n Hn. destruct (X n Hn) as [[_ Y]|[_ Y]]; exact Y. Qed.

  (** the statements that make one entry before and one after *)
  Lemma leaf_stp : forall f s e g sg e1 sg1 K fr I rt O sc L, Typ I rt O sc K e g sg -> body_ok Q I rt s ->
    leafp s \/ (exists v t, s = SObj v t) -> exec_s Q (S f) s e sg = (Some e1, sg1) -> Core K fr e g sg L ->
    Stp K fr e g sg K fr e1 (snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1))) sg1.
  Proof. intros f s e g sg e1 sg1 K fr I rt O sc L [V _ _ _] Bo Lp X C.
    assert (Wf0 : wf_stmt Q I rt s = true). { refine (proj1 (Bo s _)). destruct s; cbn; auto. }
    set (a := atom s e g sg e1 sg1).
    set (g1 := snapshot e1 sg1 (gtemps (nv g) a)).
    assert (Ek : stk (bks g1) = stk (bks a)). { unfold g1, gtemps. cbn [snapshot with_books bks stk]. apply LifetimeCoverRun.stk_emit. }
    apply (stp_top (L:=L) C); change (vm g1) with (vm a); change (nv g1) with (nv a); rewrite ?Ek.
    all: destruct Lp as [Lp|(v & t & ->)].
    all: try (destruct (@atom_grow _ Q I rt f s e g sg e1 sg1 Lp Wf0 X) as [Gv Gs _ Gk Gn _]; fold a in Gv, Gs, Gk, Gn;
              destruct (@CellNames.env_leaf _ Q I rt f s e sg e1 sg1 Lp Wf0 X) as (Eo & De & Ni)).
    - exact Gk.
    - reflexivity.
    - exact Gn.
    - apply le_n.
    - exact Ni.
    - cbn [exec_s] in X. unfold mbind, mkobj, mret in X. injection X as _ <-. cbn [nid]. lia.
    - intros n Hn. left. rewrite Gv in Hn. unfold Top in *. rewrite Eo in Hn. exact Hn.
    - cbn [exec_s] in X. unfold mbind, mkobj, mret in X. injection X as <- <-. intros n Hn.
      assert (A1 : vm a = adel (vm g) v) by reflexivity. assert (A3 : nv a = nv g) by reflexivity. rewrite A1 in Hn.
      destruct Hn as [(u & c & H & ->)|(o & i & H & ->)].
      + left. left. exists u, c. split; [exact (adel_some _ _ _ (iv_vnd V) H)|reflexivity].
      + cbn [decl_obj eo] in H. rewrite alook_aset in H. destruct (Nat.eqb_spec v o) as [->|Nvo].
        * injection H as <-. right. split; [right; exists (S (nid sg)); split; [reflexivity|lia]|].
          right. exists (S (nid sg)). split; [reflexivity|]. cbn [nid]. lia.
        * left. right. exists o, i. split; [exact H|reflexivity]. Qed.

  Lemma decl_stp : forall f v t e g sg e1 sg1 K fr I rt O sc L, Typ I rt O sc K e g sg -> exec_s Q (S f) (SDecl v t) e sg = (Some e1, sg1) ->
    Core K fr e g sg L ->
    let g1 := snapshot e1 sg1 (gtemps (nv g) (atom (SDecl v t) e g sg e1 sg1)) in
    Stp K fr e g sg K fr e1 g1 sg1 /\ RecordRun.quiet_to g g1.
  Proof. intros f v t e g sg e1 sg1 K fr I rt O sc L [V _ _ _] X C g1. cbn [exec_s] in X. unfold mret in X. injection X as <- <-.
    set (a := atom (SDecl v t) e g sg (decl_var e v t) sg) in *.
    assert (Qt : RecordRun.quiet_to g g1).
    { unfold g1. fold a. eapply RecordRun.qt_trans; [|eapply RecordRun.qt_trans; [apply RecordRun.qt_gtemps|apply RecordRun.qt_snap]]. apply RecordRun.qt_same; reflexivity. }
    split; [|exact Qt].
    assert (A1 : vm a = aset (vm g) v (nv g)) by reflexivity. assert (A3 : nv a = S (nv g)) by reflexivity.
    apply (stp_top (L:=L) C).
    - exact (proj1 Qt).
    - change (nv g1) with (nv a). rewrite A3. lia.
    - apply le_n.
    - intros n Hn. change (vm g1) with (vm a) in Hn. rewrite A1 in Hn. destruct Hn as [(u & c & H & ->)|(o & i & H & ->)].
      + rewrite alook_aset in H. destruct (Nat.eqb_spec v u) as [->|Nvu].
        * injection H as <-. right. split; [left; exists (nv g); split; [reflexivity|lia]|].
          left. exists (nv g). split; [reflexivity|]. change (nv g1) with (nv a). rewrite A3. lia.
        * left. left. exists u, c. split; [exact H|reflexivity].
      + left. right. exists o, i. split; [exact (adel_some _ _ _ (proj2 (iv_nd V)) H)|reflexivity]. Qed.

  (** the callee at its start *)
  Lemma callee_ok : forall e g sg K fr I rt O sc v gn args callee ae sg1 g1 pm,
    Typ I rt O sc K e g sg -> body_ok Q I rt (SCall v gn args) -> find_fn Q gn = Some callee ->
    RunKinds.rdargs args (params callee) e sg = (Some ae, sg1) -> targs args (params callee) e g sg [] = (g1,pm) ->
    let gf := gfreshn (length (ret_tys (ret callee))) g1 in
    let gin := set_stk (mkG (evs (snd gf)) pm [] (nv (snd gf)) (fst gf) (bks (snd gf)))
                       ((snd ae, frame_of g) :: stk (bks g)) in
    let ne0 := mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti Q callee) (ret callee) in
    Reach g gin /\ nv g <= nv g1 /\ Typ (infer Q callee) (ret callee) O (map fst (params callee)) ((fr, snd ae) :: K) ne0 gin sg1.
  Proof. intros e g sg K fr I rt O sc v gn args callee ae sg1 g1 pm [V Kk Ty Th] Bo Fg Ra Tg gf gin ne0. subst gf.
        destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. rewrite Fg in Wx.
        apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
        pose proof (@Qnd _ _ Fg) as Np. pose proof (@Qst _ _ Fg) as Sc. pose proof (@Po _ _ Fg) as Fo.
        destruct (@targs_spec args (params callee) e g sg [] ae sg1 Ra Np (NoDup_nil _) (iv_sync V))
          as (Tr & Tv & Trs & Tk & Tn & Tnd & Tp & _ & Th2 & Tf).
        rewrite Tg in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf. cbn [fst snd] in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf.
        destruct (rdargs_typed Ln Wa Ty Th Ra) as (Ty1 & Hs1 & Pv).
        destruct (@args_env _ O _ _ args (params callee) e sg ae sg1 Ln Wa Ty Th Ra) as (M1 & _).
        pose proof (@bnd_rdargs args (params callee) e sg ae sg1 Ra) as B1.
        set (e1 := snd ae) in *.
        unfold gfreshn in gin. cbv zeta. cbv zeta in gin. cbn [fst snd] in gin.
        assert (Te1 : ert e1 = ert e) by exact (@TypedStmts.ert_rdargs _ _ _ _ _ _ Ra).
        set (nb := Nat.max 1 (length (ret_tys (ret callee)))) in *.
        set (nv0 := bind_params (combine (params callee) (fst ae)) []) in *.
        set (pns := map fst (params callee)).
        destruct (@bind_spec (combine (params callee) (fst ae)) [] (NoDup_nil _)) as (Bnd & Bkeys). fold nv0 in Bnd, Bkeys.
        assert (Comb : forall (ps:list (nat*ty)) (vs:list val) u, In u (map pname (combine ps vs)) -> In u (map fst ps)).
        { induction ps as [|x ps IHps]; intros vs u H; [destruct H|]. destruct vs as [|v0 vs]; [destruct H|]. destruct H as [<-|H]; [left; reflexivity|right; eauto]. }
        assert (Bin : forall u, bnd ne0 u -> In u (map pname (combine (params callee) (fst ae)))).
        { intros u H. destruct (Bkeys u H) as [I0|I0]; [exact I0|destruct I0; reflexivity]. }
        assert (Fin : forall u, in_force ne0 u = true -> bnd ne0 u).
        { intros u H. unfold in_force, in_decl in H. change (decl ne0) with (@nil dent) in H. change (ev ne0) with nv0 in H. change (eo ne0) with (@nil (nat*nat)) in H.
          cbn [existsb alook orb] in H. unfold bnd. change (ev ne0) with nv0. destruct (alook nv0 u); [discriminate|discriminate H]. }
        assert (Rgin : Reach g gin) by (eapply reach_trans; [exact Tr|apply reach_same; reflexivity]).
        assert (Ngin : nv gin = nb + nv g1) by reflexivity.
        assert (Kgin : stk (bks gin) = (e1, frame_of g) :: stk (bks g)) by reflexivity.
        assert (Vc : Inv (infer Q callee) pns gin ne0).
        { constructor.
          - exact (reach_trans (iv_sync V) Rgin).
          - split; [exact Bnd|constructor].
          - exact Tnd.
          - intros u c H. change (vm gin) with pm in H. destruct (Tp u c H) as [A|[A _]]; [discriminate A|]. lia.
          - intros u H _. change (vm gin) with pm. pose proof (Th2 u (Bin u (Fin u H))) as N.
            destruct (alook pm u); [eauto|congruence].
          - intros u c H. change (vm gin) with pm in H. destruct (Tp u c H) as [A|[_ A]]; [discriminate A|exact A].
          - intros u H. exact (Comb _ _ _ (Bin u (Fin u H))).
          - reflexivity.
          - intros u H. exfalso. apply H. reflexivity.
          - intros x u c Ix Ic. rewrite Kgin in Ix. destruct Ix as [<-|Ix].
            + cbn [snd f_vm frame_of] in Ic. pose proof (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) Ic)). lia.
            + pose proof (iv_deep V _ _ _ Ix Ic). lia.
          - intros o Od F. change (GT gin) with (GT g1) in F. destruct (Tf o Od F) as [F0|(u & c & -> & A & B)].
            + right. destruct (iv_cov V Od F0) as [(v0 & c & Q0 & A & B)|[(x & Ix & H)|H]].
              * left. exists (e1, frame_of g). split; [rewrite Kgin; left; reflexivity|]. exists v0, c.
                split; [exact Q0|]. split; [exact A|exact (B1 v0 B)].
              * left. exists x. split; [rewrite Kgin; right; exact Ix|exact H].
              * right. rewrite (rslots_split gin ne0), map_app. apply in_or_app. right. unfold susp. rewrite Kgin. cbn [flat_map fst snd frame_of f_rslot].
                rewrite (@sblock_ert _ e e1 (rslot g) Te1). fold (susp g). rewrite <- rslots_split. exact H.
            + left. exists u, c. split; [reflexivity|]. split; [exact A|]. unfold bnd. change (ev ne0) with nv0.
              (* the parameter is bound *)
              assert (G : forall l (acc:list (nat*val)), In u (map pname l) \/ alook acc u <> None -> alook (bind_params l acc) u <> None).
              { unfold bind_params. induction l as [|pv l IHl]; intros acc H; [destruct H as [[]|H]; exact H|].
                cbn [fold_left]. apply IHl. destruct H as [[H|H]|H].
                - right. rewrite Resolve.alook_aset. unfold pname in H. rewrite H, Nat.eqb_refl. discriminate.
                - left. exact H.
                - right. rewrite Resolve.alook_aset. destruct (Nat.eqb (fst (fst pv)) u); [discriminate|exact H]. }
              unfold nv0. apply G. left. exact B.
          - change (GT gin) with (GT g1). pose proof (@targs_own args (params callee) e g sg [] ae sg1 Ra (iv_sync V) (iv_own V)) as Z. rewrite Tg in Z. exact Z. }
        assert (Kkc : Kok ((fr,e1)::K) gin) by (unfold Kok; rewrite Kgin; cbn [map snd fst]; f_equal; exact Kk).
        assert (Tyc : TyE O (infer Q callee) (ret callee) ne0) by exact (callee_typed Fo Fg Pv).
        assert (Thc : TyH O sg1) by exact (TyH_hsame Hs1 Th).
        split; [exact Rgin|]. split; [exact Tn|]. constructor; assumption. Qed.
  (* ---------- the statements ---------- *)
  Lemma choose_nid : forall n sg c sg0, choose n sg = (Some c, sg0) -> nid sg <= nid sg0.
  Proof. intros. exact (proj1 (proj2 (@DanglingTrace.pres_choose n sg c sg0 H))). Qed.
  Lemma choose_th : forall n sg c sg0 O, choose n sg = (c, sg0) -> TyH O sg -> TyH O sg0.
  Proof. intros n sg c sg0 O H. apply TyH_hsame. unfold choose in H. destruct (Sem.ch sg); injection H as _ <-; repeat split. Qed.

  (** the end of a block with a label binds and unbinds nothing *)
  Lemma ok_label : forall l K fr e g sg e1 g1 sg1 L1, Core K fr e1 g1 sg1 L1 /\ Quietp g1 L1 /\ Stp K fr e g sg K fr e1 g1 sg1 ->
    Core K fr (at_label l e1) g1 sg1 L1 /\ Quietp g1 L1 /\ Stp K fr e g sg K fr (at_label l e1) g1 sg1.
  Proof. intros l K fr e g sg e1 g1 sg1 L1 ((C1 & C2 & C3 & C4) & Q1 & (S1 & S2 & S3 & S4)).
    assert (H : forall n, HasS K fr (at_label l e1) g1 n -> HasS K fr e1 g1 n).
    { intros n X. unfold HasS in *. apply has_cons in X. apply has_cons. exact X. }
    split; [split; [exact C1|split; [intros n X; exact (C2 n (H n X))|split; [intros n X; exact (C3 n (H n X))|exact C4]]]|].
    split; [exact Q1|]. split; [exact S1|]. split; [exact S2|]. split; [intros n X; exact (S3 n (H n X))|intros n X; exact (S4 n (H n X))]. Qed.
  Theorem sok : forall fu, SOK fu.
  Proof. induction fu as [fu IHfu] using lt_wf_ind. unfold SOK. intros s fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp.
    pose proof T as [V Kok_ Ty Th].
    assert (Gr : RecordLog.grows g (snd (fst (uexec Q fu p fr base d K s e g sg L)))).
    { rewrite uexec_texec. apply reach_grows, texec_reach, sync_even, (iv_sync V). }
    pose proof (proj1 (proj2 (proj2 Ow))) as Lf.
    assert (NzS : forall a, p < a <= p + npos Q d s -> ~ Ms Q Dies d a s p -> forall f o, ~ In (Ends f o a) (falt ws)) by (intros a Ra9 N9; exact (own_alive Ow Ra9 N9)).
    assert (None_ : forall n sg' g', RecordLog.grows g g' -> RP ws K fr e g sg L p n ((None,sg'),g',L) /\ PW ws fr L p n ((None,sg'),g',L)).
    { intros n sg' g' G. split; [apply rp_still; [apply C|exact G|intros e' E; discriminate E]|apply pw_still]. }
    destruct fu as [|f].
    { apply None_, RecordLog.grows_refl. }
    assert (LO : LOK f) by (apply list_of, IHfu; lia).
    assert (Still : forall sg0, nid sg <= nid sg0 -> Core K fr e g sg0 L /\ Stp K fr e g sg K fr e g sg0).
    { intros sg0 N0.
      assert (S0 : Stp K fr e g sg K fr e g sg0).
      { apply (stp_top (L:=L) C); [reflexivity|apply le_n|exact N0|intros n Hn; left; exact Hn]. }
      split; [exact (core_stp C S0 (RecordLog.grows_refl g))|exact S0]. }
    destruct (match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ | SDecl _ _ => true | _ => false end) eqn:Sp.
    - destruct s; try discriminate Sp.
      + (* SIf *)
        rename a into x0, b into y0.
        cbn [uexec] in Gr |- *. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch.
        2:{ apply None_, Gr. }
        destruct (Still sg0 (@choose_nid _ _ _ _ Ch)) as [C0 S0].
        assert (T0 : Typ I rt O sc K e g sg0) by (constructor; try assumption; exact (@choose_th _ _ _ _ O Ch Th)).
        destruct (body_ok_if Bo) as (Fa & Fb). assert (Nl2 : nolet_l x0 /\ nolet_l y0) by (cbn [nolet] in Nl; split; apply nolet_go; apply Nl).
        rewrite dnums_if in Fr, Nd. destruct (nodup_split _ _ _ Nd) as (Na & Nb & _).
        destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H).
        destruct (@walk_if _ Q ws d x0 y0 bb F w G H) as (Wa & Wb & Ga & Gg & _). rewrite Fi, Pw, Nw in Wa, Wb. rewrite Pw in Ga, Gg.
        assert (Np : npos Q d (SIf x0 y0) = (nposl Q d x0 + 1) + (nposl Q d y0 + 1)) by apply npos_sif.
        rewrite Np in Lf.
        assert (Owx : OwnL d x0 p).
        { refine (@own_sub _ _ p _ p (pl_ Q d x0) Ow (le_n _) _ _); rewrite ?Np; npl; [lia|]. cbv beta. intros k a X R. rewrite Ms_if in X.
          destruct X as [[-> ->]|[X|X]]; [unfold inr_ in R; lia|exact X|]. apply Ml_in in X. unfold inr_ in *. destruct k; lia. }
        assert (Owy : OwnL d y0 (p + nposl Q d x0 + 1)).
        { refine (@own_sub _ _ p _ (p + nposl Q d x0 + 1) (pl_ Q d y0) Ow _ _ _); rewrite ?Np; npl; [lia|lia|]. cbv beta. intros k a X R. rewrite Ms_if in X.
          destruct X as [[-> ->]|[X|X]]; [unfold inr_ in R; lia| |exact X]. apply Ml_in in X. unfold inr_ in *. destruct k; lia. }
        assert (Nle : ~ left ws (p + npos Q d (SIf x0 y0))).
        { apply (own_stay Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_if, Np. intros [[X _]|[X|X]]; [discriminate X| |]; apply Ml_in in X; unfold inr_ in X; lia. }
        assert (Nlq : ~ left ws (p + nposl Q d x0 + 1)).
        { apply (own_stay Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_if. intros [[X _]|[X|X]]; [discriminate X| |]; apply Ml_in in X; unfold inr_ in X; lia. }
        destruct (Nat.eqb c 0).
        * match goal with |- context [?go x0 p base e g sg0 L] => change (go x0 p base e g sg0 L) with (ugo Q f fr d K x0 p base e g sg0 L) end.
          assert (Fa0 : forall v, In v (dnl x0) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
          pose proof (@block_ok f LO x0 fr p base d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fa (proj1 Nl2) Fa0 Na Kk Le Wa C0 Qp Owx Nlp ltac:(npl; apply NzS; [lia|intro X; rewrite Ms_if in X; destruct X as [[X _]|[X|X]]; [discriminate X| |]; apply Ml_in in X; unfold inr_ in X; lia])) as (R & W1 & _).
          assert (Le1 : p + (pl_ Q d x0 + 1) <= p + npos Q d (SIf x0 y0)) by (change (pl_ Q d x0) with (nposl Q d x0); lia).
          assert (W2 : PW ws fr L p (npos Q d (SIf x0 y0)) (blockend (p + pl_ Q d x0 + 1) fr K e (length (decl e)) (ugo Q f fr d K x0 p base e g sg0 L))).
          { apply (@pw_close ws fr L p (pl_ Q d x0) (npos Q d (SIf x0 y0)) _ W1); npl; [lia| |lia|exact Nle].
            right. left. rewrite Np. replace (p + (nposl Q d x0 + 1 + (nposl Q d y0 + 1))) with (p + nposl Q d x0 + 1 + nposl Q d y0 + 1) by lia. exact Gg. }
          assert (R2 := rp_start S0 (rp_range (npos Q d (SIf x0 y0)) R (le_n _) Le1)).
          unfold blockend in R2, W2. destruct (ugo Q f fr d K x0 p base e g sg0 L) as [[[[e1|] sg1] g1] L1']; exact (conj R2 W2).
        * match goal with |- context [?go y0 ?p1 ?b1 e g sg0 L] => change (go y0 p1 b1 e g sg0 L) with (ugo Q f fr d K y0 p1 b1 e g sg0 L) end.
          assert (Fb0 : forall v, In v (dnl y0) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; right; exact Hv).
          change (pl_ Q d x0) with (nposl Q d x0). change (fl_ Q d x0) with (nframesl Q d x0).
          pose proof (@block_ok f LO y0 fr (p + nposl Q d x0 + 1) (base + nframesl Q d x0) d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fb (proj2 Nl2) Fb0 Nb Kk ltac:(lia) Wb C0 Qp Owy Nlq ltac:(npl; apply NzS; [lia|intro X; rewrite Ms_if in X; destruct X as [[X _]|[X|X]]; [discriminate X| |]; apply Ml_in in X; unfold inr_ in X; lia])) as (R & W1 & _).
          change (pl_ Q d y0) with (nposl Q d y0) in *.
          assert (La1 : p <= p + nposl Q d x0 + 1) by lia.
          assert (Le1 : p + nposl Q d x0 + 1 + (nposl Q d y0 + 1) <= p + npos Q d (SIf x0 y0)) by lia.
          assert (R2 := rp_start S0 (rp_range (npos Q d (SIf x0 y0)) R La1 Le1)).
          match type of W1 with PW _ _ _ _ _ ?x9 => assert (W2 : PW ws fr L p (npos Q d (SIf x0 y0)) x9) end.
          { apply (@pw_enter ws fr L p (npos Q d (SIf x0 y0)) (p + nposl Q d x0 + 1) (nposl Q d y0 + 1)); [|left; exact Ga|lia|exact Nlq|lia|rewrite Np; lia].
            apply (@pw_close ws fr L (p + nposl Q d x0 + 1) (nposl Q d y0) (nposl Q d y0 + 1) _ W1); [lia| |lia|rewrite Np in Nle; replace (p + nposl Q d x0 + 1 + (nposl Q d y0 + 1)) with (p + (nposl Q d x0 + 1 + (nposl Q d y0 + 1))) by lia; exact Nle].
            replace (p + nposl Q d x0 + 1 + (nposl Q d y0 + 1)) with (S (p + nposl Q d x0 + 1 + nposl Q d y0)) by lia. apply (own_next Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_if.
            intros [[_ X]|[X|X]]; [lia| |]; apply Ml_in in X; unfold inr_ in X; lia. }
          unfold blockend in R2, W2. match type of R2 with context [ugo Q f fr d K y0 ?p1 ?b1 e g sg0 L] => destruct (ugo Q f fr d K y0 p1 b1 e g sg0 L) as [[[[e1|] sg1] g1] L1'] end;
            exact (conj R2 W2).
      + (* SLoop *)
        rename b into l.
        assert (Eq : uexec Q (S f) p fr base d K (SLoop l) e g sg L =
          match choose 2 sg with
          | (Some c, sg0) =>
              if Nat.eqb c 1 then
                match uexec Q f p fr base d K (SBlk l) e g sg0 L with
                | ((Some e1, sg1), g1, L1) => if retstop (SBlk l) e1 then ((Some e1, sg1), g1, L1)
                                              else uexec Q f p fr base d K (SLoop l) e1 g1 sg1 (note g1 (S p) (Some (S p, p + pl_ Q d l)) ((fr,e1)::K) L1)
                | bad => bad end
              else ((Some e, sg0), g, L)
          | (None, sg0) => ((None, sg0), g, L) end) by reflexivity.
        rewrite Eq in Gr |- *. clear Eq. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch.
        2:{ apply None_, Gr. }
        destruct (Still sg0 (@choose_nid _ _ _ _ Ch)) as [C0 S0].
        assert (Np : npos Q d (SLoop l) = nposl Q d l + 1) by apply npos_sloop. rewrite Np in Lf.
        destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H0). destruct (@inc_loop _ Q ws d l bb F w H0) as [H Ga]. rewrite Pw in Ga.
        assert (Up : forall z, left ws z -> p < z <= p + (nposl Q d l + 1) -> z <= p + nposl Q d l).
        { intros z Lz Rz. pose proof (proj1 (proj2 Ow) z ltac:(rewrite Np; exact Rz) Lz) as X. cbv beta in X. rewrite Ms_loop in X. apply Ml_in in X. unfold inr_ in X. lia. }
        assert (Nle : ~ left ws (p + (nposl Q d l + 1))) by (intro X; apply Up in X; lia).
        destruct (Nat.eqb c 1).
        2:{ rewrite Np. split.
            - apply rp_still; [apply C|exact Gr|]. intros e' E. injection E as <-. split; [exact C0|]. split; [exact Qp|exact S0].
            - apply pw_skip; [exact Go|lia|left; rewrite Nat.add_assoc; exact Ga|exact Nle]. }
        assert (T0 : Typ I rt O sc K e g sg0) by (constructor; try assumption; exact (@choose_th _ _ _ _ O Ch Th)).
        destruct (body_ok_loop Bo) as (Fb & Bb).
        assert (Nl0 : nolet_l l) by (apply nolet_loop; exact Nl).
        rewrite dnums_loop in Fr, Nd.
        destruct f as [|f'].
        { cbn [uexec] in Gr |- *. apply None_, Gr. }
        assert (LO' : LOK f') by (apply list_of, IHfu; lia).
        rewrite (@uexec_blk _ Q) in Gr |- *.
        destruct (@walk_blk _ Q ws d true l bb F w G H) as (Fw & bi & D & wo & Fiw & Gwo & Pwo & Nwo & Hwo).
        assert (Wl : WPl Q ws d l fr p base).
        { exists Fw, bi, D, wo. split; [congruence|]. split; [exact Gwo|]. split; [congruence|]. split; [congruence|exact Hwo]. }
        assert (La : LoopAt ws p (nposl Q d l) fr base (dnl l)).
        { pose proof (@loop_at _ Q ws d l bb F w G Wfws H0) as X. rewrite Fi, Pw, Nw in X. exact X. }
        assert (Owl : OwnL d l p).
        { refine (@own_sub _ _ p _ p (pl_ Q d l) Ow (le_n _) _ _); rewrite ?Np; npl; [lia|]. cbv beta. intros k a X _. rewrite Ms_loop in X. exact X. }
        assert (Fn : First ws (p + nposl Q d l) (p + (nposl Q d l + 1))).
        { replace (p + (nposl Q d l + 1)) with (S (p + nposl Q d l)) by lia. apply (own_next Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_loop. intro X. apply Ml_in in X. unfold inr_ in X. lia. }
        pose proof (@block_ok f' LO' l fr p base d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fb Nl0 Fr Nd Kk Le Wl C0 Qp Owl Nlp ltac:(npl; apply NzS; [lia|intro X; rewrite Ms_loop in X; apply Ml_in in X; unfold inr_ in X; lia])) as (R & W1 & Ex).
        cbv zeta in R, W1, Ex.
        destruct (blockend (p + pl_ Q d l + 1) fr K e (length (decl e)) (ugo Q f' fr d K l p base e g sg0 L)) as [[[o1 sg1] g1] L1] eqn:U.
        cbn [fst snd] in Ex.
        change (pl_ Q d l) with (nposl Q d l) in *.
        destruct o1 as [e1|].
        2:{ split; [|exact (pw_none _ W1 eq_refl)]. apply (rp_start S0). eapply rp_range; [exact R|apply le_n|]. lia. }
        destruct (retstop (SBlk l) e1) eqn:Rs.
        { split; [apply (rp_start S0); eapply rp_range; [exact R|apply le_n|lia]|]. refine (pw_exit W1 _ _); [|lia].
          unfold retstop in Rs. destruct (ewhy e1); [discriminate|discriminate Rs]. }
        pose proof (going _ _ Rs) as Ew1.
        destruct (Ex e1 eq_refl) as ((O2 & T1) & N0 & z & EL & Zp & Ze & Zf & Zv & Zr & Rz & Zn). clear Ex.
        destruct R as [(N1 & EN1 & Rn1 & Lp1) Ct1 Gr1 Ok1]. cbn [fst snd] in EN1, Rn1, Lp1, Ct1, Gr1, Ok1.
        rewrite EL in EN1. apply app_inv_tail in EN1. subst N1. destruct W1 as (N1 & EN1 & W1). cbn [fst snd] in EN1, W1. rewrite EL in EN1. apply app_inv_tail in EN1. subst N1.
        destruct (Ok1 e1 eq_refl) as (C1 & Q1 & S1). clear Ok1.
        set (lap := mkE (length (evs g1)) (S p) (Some (S p, p + nposl Q d l)) ((fr,e1)::K) (vm g1 :: vks g1)
                        (rslot g1 :: map (fun y => f_rslot (snd y)) (stk (bks g1)))).
        change (note g1 (S p) (Some (S p, p + nposl Q d l)) ((fr,e1)::K) L1) with (lap :: L1).
        assert (C1' : Core K fr e1 g1 sg1 (lap :: L1)) by exact (core_note (S p) (Some (S p, p + nposl Q d l)) C1).
        assert (Q1' : Quietp g1 (lap :: L1)) by exact (quiet_note g1 (S p) (Some (S p, p + nposl Q d l)) ((fr,e1)::K) L1).
        assert (Wp' : WPs d (SLoop l) fr p base).
        { exact (ex_intro _ F (ex_intro _ bb (ex_intro _ w (conj Fi (conj G (conj Pw (conj Nw H0))))))). }
        assert (Fr' : forall v, In v (dnums (SLoop l)) -> ~ In v sc) by (rewrite dnums_loop; exact Fr).
        assert (Nd' : NoDup (dnums (SLoop l))) by (rewrite dnums_loop; exact Nd).
        pose proof (@IHfu (S f') ltac:(lia) (SLoop l) fr p base d K I rt O2 sc e1 g1 sg1 (lap :: L1) ltac:(lia) T1 Ew1 Bo Nl Fr' Nd' Kk Le Wp' C1' Q1' Ow Nlp) as [R2 W2].
        destruct (uexec Q (S f') p fr base d K (SLoop l) e1 g1 sg1 (lap :: L1)) as [[[o2 sg2] g2] L2] eqn:U2.
        destruct R2 as [(N2 & EN2 & Rn2 & Lp2) Ct2 Gr2 Ok2]. cbn [fst snd] in EN2, Rn2, Lp2, Ct2, Gr2, Ok2.
        rewrite Np in Rn2, W2 |- *. destruct W2 as (N2' & EN2' & W2). cbn [fst snd] in EN2', W2. rewrite EN2 in EN2'. apply app_inv_tail in EN2'. subst N2'.
        assert (Slap : Idle ws (tr g2) lap ((z :: N0) ++ L)).
        { split; [|intros [X9 _]; discriminate X9]. unfold Sg. cbn [app RecordLog.last_en]. rewrite Ze. cbn [en lap]. rewrite Nat.sub_diag. constructor. }
        destruct (tr_grows Gr2) as (l2 & Tr2).
        assert (Lz : en z <= length (tr g1)) by (unfold tr; rewrite length_rev; lia).
        (* the lap entry over the first lap *)
        assert (Lp1' : LPn ws (tr g2) (z :: N0) L).
        { rewrite Tr2. apply lpn_tr; [|exact Lp1]. intros y Iy. exact (proj2 (Rn1 y Iy)). }
        assert (Zin : forall Cc u Dd, z :: N0 = Cc ++ u :: Dd -> In z (Cc ++ [u])).
        { intros Cc u Dd E. destruct Cc as [|c0 Cc]; cbn [app] in E |- *.
          - injection E as <- _. left. reflexivity.
          - injection E as <- _. left. reflexivity. }
        assert (Nbe : ~ left ws (p + nposl Q d l)).
        { destruct W1 as [_ X]. destruct (X e1 eq_refl) as (y & Ty9 & _). unfold Tgt in Ty9. rewrite Ew1 in Ty9. destruct Ty9 as [-> Y]. exact Y. }
        assert (Lap : forall v u S0 M, In u (z :: N0) -> In z M -> In lap S0 -> p < epos v ->
                        (epos v <= p + nposl Q d l \/ epos v <= epos u) -> leads ws (epos u) (p + nposl Q d l) -> Lapped ws S0 M u v).
        { intros v u S9 M Iu Iz Il Pv Bv Nb. exists p, (nposl Q d l), fr, base, (dnl l), z, lap.
          split; [exact Iz|]. split; [rewrite Zp; change (pl_ Q d l) with (nposl Q d l); lia|]. split; [exact Pv|]. split; [exact Bv|].
          split; [destruct (Rn1 u Iu) as [A _]; lia|]. split; [destruct (Rn1 u Iu) as [A _]; lia|]. split; [exact La|]. split; [exact Il|]. split; [discriminate|].
          split; [rewrite Ze; reflexivity|]. split; [unfold esl; rewrite Zf, Zr; reflexivity|]. split; [exact Zn|]. split; [exact Nb|exact Nbe]. }
        assert (W1' : Pth ws p (nposl Q d l) fr (tr g2) (Some e1) (z :: N0) L).
        { rewrite Tr2. apply pth_tr; [intros y Iy; exact (proj2 (Rn1 y Iy))|exact W1]. }
        (* an entry of the lap that did something leads to the end of the lap *)
        assert (NB : forall B u Cy, z :: N0 = B ++ u :: Cy -> Idle ws (tr g2) u (Cy ++ L) \/ forall a, p + nposl Q d l <= a -> path ws a (epos u) (p + nposl Q d l)).
        { intros B u Cy E. destruct W1' as [_ X]. destruct (X e1 eq_refl) as (y & Ty9 & _ & Y). unfold Tgt in Ty9. rewrite Ew1 in Ty9. destruct Ty9 as [-> _].
          exact (Y B u Cy E). }
        assert (Lpa : LPn ws (tr g2) (lap :: z :: N0) L).
        { change (lap :: z :: N0) with ([lap] ++ (z :: N0)). apply lpn_app; [exact Lp1'|apply lpn_one; intros [D9 _]; discriminate D9|].
          intros B v C2 C1_ u Dd E2 E1 _. destruct B as [|b0 B]; cbn [app] in E2; [|destruct B; discriminate E2].
          injection E2 as <- <-. right. right. cbn [app]. change (C1_ ++ u :: Dd ++ L) with (C1_ ++ (u :: Dd) ++ L). rewrite app_assoc, <- E1. exact Slap. }
        assert (Lpb : LPn ws (tr g2) (N2 ++ (lap :: z :: N0)) L).
        { rewrite EL in Lp2. apply lpn_app; [exact Lpa|exact Lp2|]. intros B v C2 C1_ u Dd E2 E1 Ple.
          assert (Iv : In v N2) by (rewrite E2; apply in_or_app; right; left; reflexivity).
          destruct (Rn2 v Iv) as [[Pv Pv2] _].
          destruct C1_ as [|c0 C1_]; cbn [app] in E1.
          - injection E1 as <- <-. right. left. exact Slap.
          - injection E1 as <- E1. cbn [app].
            pose proof E1 as Eu.
            destruct (NB _ u Dd Eu) as [Y|Nb9]; [right; left; exact Y|].
            assert (Iu : In u (z :: N0)) by (rewrite Eu; apply in_or_app; right; left; reflexivity).
            assert (Bv : epos v <= p + nposl Q d l \/ epos v <= epos u).
            { destruct Ple as [Ple|[Ple|Hbr]]; [right; lia|right; lia|]. destruct (le_lt_dec (epos v) (p + nposl Q d l)) as [X|X]; [left; exact X|exfalso].
              apply Hbr. replace (epos v) with (p + (nposl Q d l + 1)) by lia. apply (path_trans (Nb9 (p + (nposl Q d l + 1)) ltac:(lia))). apply path_step.
              apply first_goes; [exact Fn|exact Nbe|lia]. }
            left. apply Lap.
            + exact Iu.
            + right. exact (Zin _ _ _ Eu).
            + apply in_or_app. left. apply in_or_app. right. left. reflexivity.
            + exact Pv.
            + exact Bv.
            + exact (Nb9 _ (le_n _)). }
        split.
        2:{ exists (N2 ++ (lap :: z :: N0)). split; [cbn [fst snd]; rewrite EN2, EL, <- app_assoc; reflexivity|]. cbn [fst snd]. destruct La as (bi9 & par9 & Bb9 & _).
            apply (@pth_lap ws p (nposl Q d l) bi9 par9 fr (tr g2) o2 e1 lap (z :: N0) N2 L Bb9 W1' Ew1 Slap); [|lia|exact Fn|exact Up].
            rewrite EL in W2. exact W2. }
        constructor; cbn [fst snd].
        * exists (N2 ++ (lap :: z :: N0)). split; [rewrite EN2, EL, <- app_assoc; reflexivity|]. split; [|exact Lpb].
          apply rg_app.
          -- intros y Iy. destruct (Rn2 y Iy) as [A B]. split; [lia|exact B].
          -- intros y [<-|Iy].
             ++ cbn [epos en lap]. split; [lia|]. pose proof (len_grows Gr2). unfold tr. rewrite length_rev. assumption.
             ++ destruct (Rn1 y Iy) as [A B]. change (pl_ Q d l) with (nposl Q d l) in A. split; [lia|]. rewrite Tr2, length_app. lia.
        * exact Ct2.
        * exact (RecordLog.grows_trans Gr1 Gr2).
        * intros e' E. destruct (Ok2 e' E) as (A & B & S2). split; [exact A|]. split; [exact B|].
          exact (stp_trans S0 (stp_trans S1 S2)).
      + (* SBlk *)
        rename b into l.
        rewrite (@uexec_blk _ Q) in Gr |- *.
        pose proof (body_ok_blk Bo) as Fb. assert (Nl0 : nolet_l l) by (apply nolet_blk; exact Nl). rewrite dnums_blk in Fr, Nd.
        destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H).
        destruct (@walk_blk _ Q ws d false l bb F w G H) as (Fw & bi & D & wo & Fiw & Gwo & Pwo & Nwo & Hwo).
        assert (Wl : WPl Q ws d l fr p base).
        { exists Fw, bi, D, wo. split; [congruence|]. split; [exact Gwo|]. split; [congruence|]. split; [congruence|exact Hwo]. }
        assert (Np : npos Q d (SBlk l) = nposl Q d l + 1) by apply npos_sblk. rewrite Np in Lf |- *.
        assert (Owl : OwnL d l p).
        { refine (@own_sub _ _ p _ p (pl_ Q d l) Ow (le_n _) _ _); rewrite ?Np; npl; [lia|]. cbv beta. intros k a X _. rewrite Ms_blk in X. exact X. }
        pose proof (@block_ok f LO l fr p base d K I rt O sc e g sg L ltac:(lia) T Go Fb Nl0 Fr Nd Kk Le Wl C Qp Owl Nlp ltac:(npl; apply NzS; [lia|intro X; rewrite Ms_blk in X; apply Ml_in in X; unfold inr_ in X; lia])) as (R & W1 & _).
        split; [exact R|]. apply (pw_close (n' := nposl Q d l + 1) W1); npl; [lia| |lia|].
        * replace (p + (nposl Q d l + 1)) with (S (p + nposl Q d l)) by lia. apply (own_next Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_blk. intro X. apply Ml_in in X. unfold inr_ in X. lia.
        * apply (own_stay Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_blk. intro X. apply Ml_in in X. unfold inr_ in X. lia.
      + (* SCall *)
        rename dsts into v. rename f0 into gn. cbn [uexec] in Gr |- *. destruct (find_fn Q gn) as [callee|] eqn:Fg.
        2:{ apply None_, Gr. }
        set (L1 := note g (S p) None ((fr,e)::K) L) in *.
        assert (N1le : 1 <= npos Q d (SCall v gn args)).
        { destruct d; cbn [npos]; rewrite Fg; lia. }
        match goal with |- context [targs args (params callee) e g sg []] =>
          match goal with |- context [match ?m args (params callee) e sg with _ => _ end] => change (m args (params callee) e sg) with (RunKinds.rdargs args (params callee) e sg) in * end end.
        destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Tg.
        destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] sg1] eqn:Ra.
        2:{ cbn [fst snd] in Gr. apply rp_pre; [exact C|exact Qp|exact Gr|exact N1le|].
            apply (own_next Ow); [lia|]. cbv beta. destruct d as [|d']; [lia|]. rewrite (@Ms_call Q Jump d' _ _ _ callee p p Fg). intro X. apply Ml_in in X. unfold inr_ in X. lia. }
        destruct (@callee_ok e g sg K fr I rt O sc v gn args callee ae sg1 g1 pm T Bo Fg Ra Tg) as (Rgin & Nv1 & Tc).
        destruct (@CellNames.rdargs_keep _ _ _ _ _ _ Ra) as (Eo1 & De1 & Ni1).
        destruct (@CellNames.targs_fresh _ _ _ _ _ _ _ _ Tg (NoDup_nil nat) ltac:(intros ? ? [])) as (Tv & Tk & Tn & Tnd & Tcells).
        set (e1 := snd ae) in *.
        unfold gfreshn in Gr, Tc, Rgin |- *. cbv zeta in Gr, Tc, Rgin |- *. cbn [fst snd] in Tc, Rgin.
        set (nb := Nat.max 1 (length (ret_tys (ret callee)))) in *.
        assert (Nb1 : 1 <= nb) by (unfold nb; lia).
        set (rs := nv g1) in *.
        match type of Tc with Typ _ _ _ _ _ _ ?gg _ => set (gin := gg) in * end.
        set (ne0 := mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti Q callee) (ret callee)) in *.
        try match goal with |- context [set_stk ?a ?k] => change (set_stk a k) with gin in * end.
        match goal with |- context [?go (body callee) (S p) (S base) ne0 gin sg1 ?LL] =>
          change (go (body callee) (S p) (S base) ne0 gin sg1 LL) with (ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 LL) in * end.
        set (L2 := note gin (S p) None ((S base,ne0)::(fr,e1)::K) L1) in *.
        destruct d as [|d']; [lia|]. cbn [pred] in *.
        destruct Wp as (F & bb & w0 & Fi & G & Pw & Nw & H).
        assert (Wl : WPl Q ws d' (body callee) (S base) (S p) (S base)).
        { pose proof (proj1 (@walk_call _ Q ws d' F w0 v gn args bb callee G Fg H)) as X. rewrite Pw, Nw in X. exact X. }
        pose proof (proj2 (@walk_call _ Q ws d' F w0 v gn args bb callee G Fg H)) as Ca. rewrite Pw, Nw in Ca.
        assert (Kkc : Kn ((fr,e1)::K) (S base)).
        { constructor; [cbn [fst]; lia|]. eapply Forall_impl; [|exact Kk]. intros a Ha. cbn in *. lia. }
        assert (Sin : Stp K fr e g sg ((fr,e1)::K) (S base) ne0 gin sg1).
        { split; [change (nv gin) with (nb + nv g1); lia|]. split; [exact Ni1|].
          assert (X : forall n, HasS ((fr,e1)::K) (S base) ne0 gin n -> (HasS K fr e g n /\ Bnd gin sg1 n) \/ (Frsh g sg n /\ Bnd gin sg1 n)).
          { intros n Hn. unfold HasS in Hn. change (vm gin) with pm in Hn. change (vks gin) with (vm g :: vks g) in Hn.
            apply has_cons in Hn. destruct Hn as [[(u & cc & Hu & ->)|(o & i & Ho & _)]|Hn]; [|discriminate Ho|].
            - destruct (Tcells _ _ (alook_In _ _ Hu)) as [A [B|B]]; [destruct B|]. right. split; [left; eauto|].
              left. exists cc. split; [reflexivity|]. change (nv gin) with (nb + nv g1). lia.
            - left. assert (Y : HasS K fr e g n).
              { unfold HasS. apply has_cons in Hn. apply has_cons. unfold Top in *. rewrite Eo1 in Hn. exact Hn. }
              split; [exact Y|]. destruct C as (_ & B & _). refine (@bnd_mono g sg gin sg1 n _ Ni1 (B n Y)). change (nv gin) with (nb + nv g1). lia. }
          split.
          - intros n Hn. destruct (X n Hn) as [[Y _]|[Y _]]; auto.
          - intros n Hn. destruct (X n Hn) as [[_ Y]|[_ Y]]; exact Y. }
        assert (Grin : RecordLog.grows g gin) by exact (reach_grows Rgin).
        assert (C1 : Core K fr e g sg L1) by exact (core_note (S p) None C).
        assert (C2 : Core ((fr,e1)::K) (S base) ne0 gin sg1 L2) by exact (core_note (S p) None (core_stp C1 Sin Grin)).
        assert (Q2 : Quietp gin L2) by apply quiet_note.
        destruct (@Po _ _ Fg) as [Fbody _].
        assert (Boc : Forall (body_ok Q (infer Q callee) (ret callee)) (body callee)) by (apply Forall_forall; exact Fbody).
        pose proof (@Qst _ _ Fg) as Sc.
        assert (Frc : forall u, In u (dnl (body callee)) -> ~ In u (map fst (params callee))).
        { intros u Hu I0. exact (st_disj Sc u I0 Hu). }
        assert (Npc0 : npos Q (S d') (SCall v gn args) = pl_ Q d' (body callee) + 3) by (cbn [npos]; rewrite Fg; reflexivity).
        assert (Mc : forall k a, Ms Q k (S d') a (SCall v gn args) p -> Ml Q k d' a (body callee) (S p)) by (intros k a X; rewrite (@Ms_call Q k d' v gn args callee p a Fg) in X; exact X).
        assert (Owb : OwnL d' (body callee) (S p)).
        { refine (@own_sub _ _ p _ (S p) (pl_ Q d' (body callee)) Ow _ _ _); rewrite ?Npc0; [lia|lia|]. cbv beta. intros k a X _. exact (Mc k a X). }
        assert (Nlc : forall a, p < a <= p + pl_ Q d' (body callee) + 3 -> (a = S p \/ S p + pl_ Q d' (body callee) < a) -> ~ left ws a).
        { intros a Ra9 O9. apply (own_stay Ow); [rewrite Npc0; lia|]. cbv beta. intro X. apply Mc, Ml_in in X. npl. unfold inr_ in X. lia. }
        assert (Fnc : forall a, p <= a < p + pl_ Q d' (body callee) + 3 -> (a = p \/ S p + pl_ Q d' (body callee) <= a) -> First ws a (S a)).
        { intros a Ra9 O9. apply (own_next Ow); [rewrite Npc0; lia|]. cbv beta. intro X. apply Mc, Ml_in in X. npl. unfold inr_ in X. lia. }
        pose proof (@LO (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) _ _ O (map fst (params callee)) ne0 gin sg1 L2 ltac:(lia) Tc eq_refl Boc
                      (st_nolet Sc) Frc (st_nd Sc) Kkc (le_n _) Wl C2 Q2 Owb (Nlc (S p) ltac:(lia) (or_introl eq_refl))) as [R Wb].
        pose proof (@LifetimeCoverRun.list_of _ Q Po f (@stmt_inv _ Q Po Qst Qnd f) (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) _ _ ne0 gin sg1 [] O
                      (map fst (params callee)) (ty_inv Tc) (ty_kok Tc) (ty_e Tc) (ty_h Tc) Boc (st_nolet Sc) Frc (st_nd Sc) (Forall_nil _)) as [_ H0].
        rewrite (@ugo_fst f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 [] L2) in H0.
        destruct (ugo Q f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 L2) as [[[o2 sg2] g3] L3] eqn:U.
        cbn [fst snd] in H0.
        set (pl := pl_ Q d' (body callee)) in *.
        assert (Npc : npos Q (S d') (SCall v gn args) = pl + 3).
        { cbn [npos]. rewrite Fg. reflexivity. }
        destruct R as [(Nb & EN & Rn & Lp) Ct Gr3 Ok3]. cbn [fst snd] in EN, Rn, Lp, Ct, Gr3, Ok3.
        destruct Wb as (Nb' & EN' & Wb). cbn [fst snd] in EN', Wb. rewrite EN in EN'. apply app_inv_tail in EN'. subst Nb'. rewrite Npc in Lf |- *.
        fold pl in Rn.
        (* the two entries of the call and the body *)
        set (pre := mkE (length (evs g)) (S p) None ((fr,e)::K) (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))).
        set (arg := mkE (length (evs gin)) (S p) None ((S base,ne0)::(fr,e1)::K) (vm gin :: vks gin) (rslot gin :: map (fun x => f_rslot (snd x)) (stk (bks gin)))).
        change L2 with ([arg; pre] ++ L) in EN, Lp, Wb.
        assert (Lin : length (evs g) <= length (evs gin)) by exact (len_grows Grin).
        assert (Lin3 : length (evs gin) <= length (evs g3)) by exact (len_grows Gr3).
        assert (Ndy : forall x, epos x = S p -> ~ Dy ws x).
        { intros x Px (_ & f9 & o9 & I9). rewrite Px in I9. refine (NzS (S p) _ _ f9 o9 I9); [lia|]. rewrite (@Ms_call Q Dies d' _ _ _ callee p _ Fg). intro X. apply Ml_in in X. unfold inr_ in X. lia. }
        assert (Spre : Idle ws (tr g3) pre L).
        { split; [|exact (Ndy pre eq_refl)]. destruct (tr_grows (RecordLog.grows_trans Grin Gr3)) as (l3 & T3). rewrite T3. exact (@quiet_sg g L Qp (S p) None ((fr,e)::K) l3). }
        (* the call up to where the body begins *)
        assert (P0 : Pth ws p 1 (S base) (tr g3) (Some e) [arg; pre] L).
        { assert (R0 : forall a, Rch ws p a (S p)).
          { intro a. exists (S p). split; [apply Fnc; [lia|left; reflexivity]|]. split; [lia|apply path_refl]. }
          apply pth_two; [reflexivity|exact R0|]. intros e' E. injection E as <-. exists (S p). split.
          { unfold Tgt. rewrite Go. split; [lia|apply Nlc; [lia|left; reflexivity]]. }
          split; [intro a; right; apply R0|intros; apply path_refl]. }
        assert (Wb' : Pth ws (p + 1) pl (S base) (tr g3) o2 Nb ([arg; pre] ++ L)) by (rewrite Nat.add_1_r; exact Wb).
        assert (Up1 : forall y, In y [arg; pre] -> epos y <= p + 1) by (intros y [<-|[<-|[]]]; cbn [epos arg pre]; lia).
        assert (Body : LPn ws (tr g3) (Nb ++ [arg; pre]) L).
        { apply lpn_lead; [|exact Lp|].
          - change [arg;pre] with ([arg] ++ [pre]). apply lpn_app; [apply lpn_one; intro D9; exfalso; exact (Ndy pre eq_refl D9)|apply lpn_one; intro D9; exfalso; exact (Ndy arg eq_refl D9)|].
            intros B u0 C2_ C1_ u D E2 E1 _. right. left.
            destruct B as [|b0 B]; cbn [app] in E2; [|destruct B; discriminate E2].
            destruct C1_ as [|c0 C1_]; cbn [app] in E1; [|destruct C1_; discriminate E1].
            injection E1 as <- <-. exact Spre.
          - intros B v0 C2_ C1_ u D E2 E1. exact (pth_lead B v0 C2_ C1_ u D P0 Go Wb' ltac:(lia) Up1 E2 E1). }
        assert (RnB : forall y, In y (Nb ++ [arg; pre]) -> (p < epos y <= S (p + pl)) /\ en y <= length (tr g3)).
        { intros y Iy. apply in_app_or in Iy as [Iy|[<-|[<-|[]]]].
          - destruct (Rn y Iy) as [A B]. split; [lia|exact B].
          - cbn [epos en arg]. unfold tr. rewrite length_rev. lia.
          - cbn [epos en pre]. unfold tr. rewrite length_rev. lia. }
        assert (EL3 : L3 = (Nb ++ [arg; pre]) ++ L) by (rewrite EN, <- app_assoc; reflexivity).
        (* a stop after the body: nothing more is noted *)
        assert (Stop : forall o sg' g', RecordLog.grows g g' -> RecordLog.grows g3 g' -> o = None ->
                  RP ws K fr e g sg L p (pl + 3) (o, sg', g', L3) /\ PW ws fr L p (pl + 3) (o, sg', g', L3)).
        { intros o sg' g' Gg G3g ->. destruct (tr_grows G3g) as (l4 & T4). split.
          - constructor; cbn [fst snd]; [|exact Ct|exact Gg|intros e' E; discriminate E].
            exists (Nb ++ [arg; pre]). split; [exact EL3|]. rewrite T4. split.
            + intros y Iy. destruct (RnB y Iy) as [A B]. rewrite length_app. lia.
            + apply lpn_tr; [|exact Body]. intros y Iy. exact (proj2 (RnB y Iy)).
          - exists (Nb ++ [arg; pre]). split; [exact EL3|]. cbn [fst snd]. rewrite T4. apply pth_tr; [intros y Iy; exact (proj2 (RnB y Iy))|].
            exact (pth_none (pl + 3) fr (pth_seq P0 Go Wb' ltac:(lia)) eq_refl). }
        destruct o2 as [ne|].
        2:{ cbn [fst snd] in Gr. apply Stop; [exact Gr|exact (ex_intro _ [] eq_refl)|reflexivity]. }
        destruct (H0 ne eq_refl) as (ds & D1 & D2 & _ & V3 & K3 & R3 & N3). cbn [fst snd] in K3, N3.
        destruct (Ok3 ne eq_refl) as (C3 & Q3 & S3).
        match goal with |- context [emit g3 ?l] => set (ends := l) in * end.
        set (g4 := emit g3 ends) in *.
        set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))) in *.
        assert (G3b : RecordLog.grows g3 back) by (exists ends; reflexivity).
        match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] eqn:Fin end.
        2:{ cbn [fst snd] in Gr. apply Stop; [exact Gr|exact G3b|reflexivity]. }
        destruct (@CellNames.ret_keep _ _ _ _ _ _ Fin) as (Eo3 & _ & Ni3).
        match goal with |- context [snapshot e3 sg3 ?gg] => set (g6 := gg) in * end.
        assert (V6 : vm g6 = vm g /\ nv g6 = nv g3 /\ stk (bks g6) = stk (bks g) /\ RecordLog.grows g3 g6).
        { assert (Bk : vm back = vm g /\ nv back = nv g3 /\ stk (bks back) = stk (bks g) /\ RecordLog.grows g3 back) by (repeat split; exact G3b).
          assert (Rc : forall xs i vals gx, vm (recv_evs gx e1 rs i xs vals) = vm gx /\ nv (recv_evs gx e1 rs i xs vals) = nv gx /\
                        stk (bks (recv_evs gx e1 rs i xs vals)) = stk (bks gx) /\ RecordLog.grows gx (recv_evs gx e1 rs i xs vals)).
          { clear. induction xs as [|x xr IHx]; intros i [|y rr] gx; cbn [recv_evs]; try (repeat split; exact (ex_intro _ [] eq_refl)).
            destruct y as [|k l lam fm]; [apply IHx|]. destruct (IHx (S i) rr (emit gx (move_ev (rloc rs i) (vloc_ (vc gx x)) k (vtk e1 x)))) as (A & B & C & D).
            split; [exact A|]. split; [exact B|]. split; [rewrite C; apply LifetimeCoverRun.stk_emit|]. exact (RecordLog.grows_trans (RecordLog.grows_emit gx _) D). }
          subst g6. rewrite LifetimeCoverRun.stk_emit.
          match goal with |- context [emit ?gg ?ll] => set (g5 := gg) end.
          assert (X : vm g5 = vm g /\ nv g5 = nv g3 /\ stk (bks g5) = stk (bks g) /\ RecordLog.grows g3 g5).
          { subst g5. destruct (eret ne) as [rv|]; [|exact Bk]. destruct (Rc v 0 rv back) as (Ra1 & Rb1 & Rc1 & Rd1). destruct Bk as (A0 & B0 & C0 & D0).
            split; [rewrite Ra1; exact A0|]. split; [rewrite Rb1; exact B0|]. split; [rewrite Rc1; exact C0|exact (RecordLog.grows_trans D0 Rd1)]. }
          destruct X as (A & B & Cc & Dd). split; [exact A|]. split; [exact B|]. split; [exact Cc|].
          exact (RecordLog.grows_trans Dd (RecordLog.grows_emit g5 _)). }
        destruct V6 as (V6 & N6 & K6 & G36).
        set (g7 := snapshot e3 sg3 g6).
        change (note g6 (p + pl + 3) None ((fr,e3)::K) L3) with (note g7 (p + pl + 3) None ((fr,e3)::K) L3).
        assert (Bk7 : RecordLog.grows g3 g7) by exact G36.
        assert (Sb : Stp ((fr,e1)::K) (S base) ne g3 sg2 K fr e3 g7 sg3).
        { assert (Sub : forall n, HasS K fr e3 g7 n -> HasS ((fr,e1)::K) (S base) ne g3 n).
          { intros n Hn. unfold HasS in Hn |- *. change (vm g7) with (vm g6) in Hn. change (vks g7) with (map (fun x => f_vm (snd x)) (stk (bks g6))) in Hn.
            rewrite V6, K6 in Hn. fold (vks g) in Hn.
            apply has_cons. right. unfold vks. rewrite K3. change (stk (bks gin)) with ((e1, frame_of g) :: stk (bks g)).
            cbn [map snd f_vm frame_of]. fold (vks g). apply has_cons in Hn. apply has_cons. unfold Top in *. rewrite Eo3 in Hn. exact Hn. }
          split; [change (nv g7) with (nv g6); lia|]. split; [exact Ni3|]. split.
          - intros n Hn. left. exact (Sub n Hn).
          - intros n Hn. destruct C3 as (_ & B & _). refine (@bnd_mono g3 sg2 g7 sg3 n _ Ni3 (B n (Sub n Hn))). change (nv g7) with (nv g6). lia. }
        pose proof (core_stp C3 Sb Bk7) as C4.
        pose proof (core_note (p + pl + 3) None C4) as C5.
        assert (S07 : Stp K fr e g sg K fr e3 g7 sg3).
        { apply (stp_top (L:=L) C).
          - exact K6.
          - change (nv g7) with (nv g6). change (nv gin) with (nb + nv g1) in N3. lia.
          - pose proof (proj1 (proj2 S3)). lia.
          - intros n Hn. left. change (vm g7) with (vm g6) in Hn. rewrite V6 in Hn. unfold Top in *. rewrite Eo3, Eo1 in Hn. exact Hn. }
        set (res := mkE (length (evs g7)) (p + pl + 3) None ((fr,e3)::K) (vm g7 :: vks g7) (rslot g7 :: map (fun x => f_rslot (snd x)) (stk (bks g7)))).
        change (note g7 (p + pl + 3) None ((fr,e3)::K) L3) with (res :: L3) in *.
        destruct (tr_grows Bk7) as (l7 & T7).
        assert (L37 : length (evs g3) <= length (evs g7)) by exact (len_grows Bk7).
        assert (Ew3 : ewhy e3 = None).
        { rewrite (back_why _ _ _ _ Fin). unfold e1. rewrite (rdargs_why _ _ _ _ Ra). exact Go. }
        assert (Pd3 : ~ left ws (p + 1 + (pl + 2))) by (apply Nlc; lia).
        assert (All : Pth ws p (1 + (pl + 2)) fr (tr g3) (Some e3) (Nb ++ [arg; pre]) L).
        { apply (@pth_fr ws p (1 + (pl + 2)) (S base) fr (tr g3) e e3 _ L); [|exact Go|exact Ew3].
          apply (pth_seq P0 Go); [|lia].
          assert (Wn : Pth ws (p + 1) (pl + 1) (S base) (tr g3) (Some e) Nb ([arg; pre] ++ L)).
          { destruct (ewhy ne) as [y9|] eqn:Y9.
            - apply (@pth_catch ws (p + 1) pl (pl + 1) (S base) (S base) (tr g3) ne e y9 Nb _ Wb' Y9 Go); [lia|lia| |apply Nlc; lia].
              intros z9 Rz Iz. split; [lia|]. intro a. destruct Ca as (i9 & Ic & Wi). apply (@g_leave ws a z9 _ _ i9 None (p + 1 + (pl + 1)) Iz).
              + replace (p + 1 + (pl + 1)) with (S (S p + nposl Q d' (body callee))) by (unfold pl; npl; lia). exact Ic.
              + right. reflexivity.
              + apply Wi. unfold pl in *. npl. lia.
            - apply (@pth_close ws (p + 1) pl (pl + 1) (S base) (tr g3) ne e Nb _ Wb'); [rewrite Y9; exact Go|lia|]. intros _.
              split; [|split; [lia|apply Nlc; lia]]. replace (p + 1 + (pl + 1)) with (S (p + 1 + pl)) by lia. apply Fnc; lia. }
          apply (@pth_close ws (p + 1) (pl + 1) (pl + 2) (S base) (tr g3) e e Nb _ Wn eq_refl); [lia|]. intros _.
          split; [|split; [lia|exact Pd3]]. replace (p + 1 + (pl + 2)) with (S (p + 1 + (pl + 1))) by lia. apply Fnc; lia. }
        assert (All7 : Pth ws p (pl + 3) fr (tr g7) (Some e3) (Nb ++ [arg; pre]) L).
        { replace (pl + 3) with (1 + (pl + 2)) by lia. rewrite T7. apply pth_tr; [intros y Iy; exact (proj2 (RnB y Iy))|exact All]. }
        split.
        2:{ exists (res :: (Nb ++ [arg; pre])). split; [cbn [fst snd]; rewrite EL3; reflexivity|]. cbn [fst snd].
            apply pth_top; [exact All7|exact Ew3|lia|cbn [epos res]; lia]. }
        constructor; cbn [fst snd].
        * exists ([res] ++ (Nb ++ [arg; pre])). split; [rewrite EL3; reflexivity|]. split.
          -- apply rg_app.
             ++ intros y [<-|[]]. cbn [epos en res]. split; [lia|]. unfold tr. rewrite length_rev. apply le_n.
             ++ intros y Iy. destruct (RnB y Iy) as [A B]. split; [lia|]. rewrite T7, length_app. lia.
          -- apply lpn_lead; [rewrite T7; apply lpn_tr; [|exact Body]; intros y Iy; exact (proj2 (RnB y Iy))|apply lpn_one; intros (_ & f9 & o9 & I9); exfalso; cbn [epos res] in I9; refine (NzS (p + pl + 3) _ _ f9 o9 I9); [rewrite Npc; lia|rewrite (@Ms_call Q Dies d' _ _ _ callee p _ Fg); intro X9; apply Ml_in in X9; npl; unfold inr_, pl in X9; npl; lia]|].
             intros B v0 C2_ C1_ u D E2 E1. destruct B as [|b0 B]; cbn [app] in E2; [|destruct B; discriminate E2]. injection E2 as <- <-.
             destruct All7 as [_ X]. destruct (X e3 eq_refl) as (z9 & T9 & _ & Y). unfold Tgt in T9. rewrite Ew3 in T9. destruct T9 as [-> _].
             destruct (Y C1_ u D E1) as [Z|Z]; [left; exact Z|right; right]. cbn [epos res].
             assert (Iu : In u (Nb ++ [arg; pre])) by (rewrite E1; apply in_or_app; right; left; reflexivity). destruct (RnB u Iu) as [Ru _].
             split; [lia|]. replace (p + pl + 3) with (p + (pl + 3)) by lia. exact (Z _ (le_n _)).
        * exact (proj1 (proj2 (proj2 (proj2 C5)))).
        * exact (RecordLog.grows_trans (RecordLog.grows_trans Grin Gr3) Bk7).
        * intros e' E. injection E as <-. split; [exact C5|]. split; [|exact S07].
          exact (quiet_note g7 (p + pl + 3) None ((fr,e3)::K) L3).
      + (* SDecl *)
        cbn [uexec] in Gr |- *. destruct (exec_s Q (S f) (SDecl v t) e sg) as [[e1|] sg1] eqn:X.
        2:{ apply None_, Gr. }
        destruct (@decl_stp f v t e g sg e1 sg1 K fr I rt O sc L T X C) as [S1 Qt].
        assert (Ew1 : ewhy e1 = None) by (pose proof X as X9; cbn [exec_s] in X9; unfold mret in X9; injection X9 as <- _; exact Go).
        assert (N0 : npos Q d (SDecl v t) = 0) by (destruct d; reflexivity). rewrite N0. split; [|exists []; split; [reflexivity|exact (pth_nil fr _ L e1 Ew1 Nlp)]].
        apply rp_still; [apply C|exact Gr|]. intros e' E. injection E as <-.
        split; [exact (core_stp C S1 Gr)|]. split; [|exact S1].
        destruct Qt as (_ & lq & A & Sl & _). refine (quiet_silent C Qp A _).
        destruct (gtemps_noacc (nv g) (atom (SDecl v t) e g sg e1 sg1)) as (l9 & A9 & F9). exact (still_of A Sl A9 F9).
      + (* SLab *)
        assert (Np : npos Q d (SLab l b) = nposl Q d b + 1) by apply npos_lab.
        destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H). destruct (@walk_lab _ Q ws d l b bb F w G H) as [H' Ca]. rewrite Pw, Fi in Ca.
        assert (Wpb : WPs d (SBlk b) fr p base).
        { exists F, bb, w. split; [exact Fi|]. split; [exact G|]. split; [exact Pw|]. split; [exact Nw|exact H']. }
        assert (Owb : OwnS d (SBlk b) p).
        { unfold OwnS. rewrite npos_sblk, <- Np. refine (@own_sub _ _ p _ p _ Ow (le_n _) (le_n _) _). cbv beta. intros k a X _. rewrite Ms_lab in X. rewrite Ms_blk. exact X. }
        pose proof (@IHfu f ltac:(lia) (SBlk b) fr p base d K I rt O sc e g sg L ltac:(lia) T Go (body_ok_lab Bo) Nl Fr Nd Kk Le Wpb C Qp Owb Nlp) as [R W1].
        rewrite npos_sblk in R, W1. rewrite Np in Lf |- *.
        cbn [uexec] in Gr |- *. destruct (uexec Q f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; [|exact (conj R W1)].
        split.
        * destruct R as [R1 R2 R3 R4]. constructor; [exact R1|exact R2|exact R3|]. intros e' E; cbn [fst] in E; injection E as <-; exact (ok_label l (R4 e1 eq_refl)).
        * destruct W1 as (N & EN & W1). exists N. split; [exact EN|]. cbn [fst snd] in *.
          assert (Up : forall z, left ws z -> p < z <= p + (nposl Q d b + 1) -> z <= p + nposl Q d b).
          { intros z Lz Rz. pose proof (proj1 (proj2 Ow) z ltac:(rewrite Np; exact Rz) Lz) as X. cbv beta in X. rewrite Ms_lab in X. apply Ml_in in X. unfold inr_ in X. lia. }
          assert (Nle : ~ left ws (p + (nposl Q d b + 1))) by (intro X; apply Up in X; lia).
          assert (Same : ewhy (at_label l e1) = ewhy e1 -> Pth ws p (nposl Q d b + 1) fr (tr g1) (Some (at_label l e1)) N L).
          { intro Ew. destruct W1 as [A B]. constructor; [exact A|]. intros e' E. injection E as <-. destruct (B e1 eq_refl) as (z & T9 & X). exists z. split; [|exact X].
            unfold Tgt in *. rewrite Ew. exact T9. }
          destruct (ewhy e1) as [[vs|m]|] eqn:Y9; try (apply Same; unfold at_label, caught; cbn [ewhy]; rewrite Y9; reflexivity).
          destruct (Nat.eqb_spec m l) as [->|Ne]; [|apply Same; unfold at_label, caught; cbn [ewhy]; rewrite Y9; apply Nat.eqb_neq in Ne; rewrite Ne; reflexivity].
          apply (@pth_catch ws p (nposl Q d b + 1) (nposl Q d b + 1) fr fr (tr g1) e1 (at_label l e1) (WExit l) N L W1 Y9); [|lia|lia| |exact Nle].
          { unfold at_label, caught. cbn [ewhy]. rewrite Y9, Nat.eqb_refl. reflexivity. }
          intros z Rz Iz. assert (Lz : z <= p + nposl Q d b) by (apply Up; [right; eauto|exact Rz]). split; [lia|]. intro a.
          destruct Ca as (i9 & Ic & Wi). apply (@g_leave ws a z fr (Some l) i9 (Some l) (p + (nposl Q d b + 1)) Iz); [|left; reflexivity|apply Wi; lia].
          replace (p + (nposl Q d b + 1)) with (S (p + nposl Q d b)) by lia. exact Ic.
    - assert (Lp : leafp s \/ (exists v t, s = SObj v t)).
      { destruct s; try discriminate Sp; try (left; exact Logic.I). right. eauto. }
      assert (N1 : 1 <= npos Q d s).
      { destruct s; try discriminate Sp; destruct d; cbn [npos]; lia. }
      assert (E : uexec Q (S f) p fr base d K s e g sg L =
                  let q := S p in let L0 := note g q None ((fr,e)::K) L in
                  match exec_s Q (S f) s e sg with
                  | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 q None ((fr,e1)::K) L0)
                  | (None, sg1) => ((None, sg1), tstuck s e g sg, L0) end).
      { destruct s; try discriminate Sp; reflexivity. }
      rewrite E in Gr |- *. cbv zeta in Gr |- *.
      destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:X; cbn [fst snd] in Gr.
      + assert (N9 : npos Q d s = 1) by (destruct s; try discriminate Sp; destruct d; reflexivity). rewrite N9 in Lf |- *.
        apply rp_leaf; [exact C|exact Qp|exact Gr|exact (@leaf_stp f s e g sg e1 sg1 K fr I rt O sc L T Bo Lp X C)| | |].
        * apply (own_next Ow); [lia|]. cbv beta. destruct s; try discriminate Sp; destruct d; try (intros []; fail); intros [Y _]; discriminate Y.
        * unfold Tgt. destruct (stops s) eqn:St.
          -- destruct s; try discriminate St; cbn [WPs] in Wp.
             ++ cbn [exec_s] in X. unfold mbind in X. destruct (rdrets e 0 vs sg) as [[ye|] s1]; [|discriminate X]. unfold mret in X. injection X as <- _.
                cbn [ewhy]. split; [lia|exact Wp].
             ++ cbn [exec_s] in X. destruct (Nat.eqb_spec l never_lab) as [E9|E9]; [discriminate X|]. unfold mret in X. injection X as <- _.
                cbn [ewhy]. split; [lia|exact (Wp E9)].
          -- rewrite (@step_why _ Q f s e sg e1 sg1 ltac:(destruct s; try discriminate Sp; reflexivity) St X), Go. split; [lia|].
             apply (own_stay Ow); [lia|]. cbv beta. destruct s; try discriminate Sp; try discriminate St; destruct d; try (intros []; fail); intros [Y _]; discriminate Y.
        * destruct (match s with SKill _ => true | _ => false end) eqn:Sk.
          -- right. destruct s; try discriminate Sk. cbn [atom].
             assert (A9 : exists l, evs (match alook (ev e) v with Some VDead => g | Some _ => emit g [EWrite (vloc_ (vc g v))] | None => g end) = rev l ++ evs g /\ Forall (fun ev => forall d s b, ev <> EMake d s b) l).
             { destruct (alook (ev e) v) as [[]|]; try (exists []; split; [reflexivity|constructor]); (exists [EWrite (vloc_ (vc g v))]; split; [reflexivity|constructor; [discriminate|constructor]]). }
             destruct A9 as (l9 & A9 & F9). eexists (l9 ++ _). split.
             ++ unfold snapshot, gtemps. cbn [evs]. unfold emit at 1. cbn [evs]. rewrite A9, rev_app_distr, <- app_assoc. reflexivity.
             ++ apply Forall_app. split; [exact F9|]. apply Forall_forall. intros x Ix. apply in_map_iff in Ix as (c9 & <- & _). discriminate.
          -- left. apply NzS; [rewrite N9; lia|]. intro Y. destruct s; try discriminate Sp; try discriminate Sk; destruct d; try (destruct Y; fail); destruct Y as [Y _]; discriminate Y.
      + apply rp_pre; [exact C|exact Qp|exact Gr|exact N1|].
        apply (own_next Ow); [lia|]. cbv beta. destruct s; try discriminate Sp; destruct d; try (intros []; fail); intros [Y _]; discriminate Y. Qed.
End Run.
End WithTable.

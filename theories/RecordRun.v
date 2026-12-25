(** RecordRun.v -- bridge A: the induction along the run beside the walk, and the theorem. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf Resolve TokenGhost UnfoldedFacts WalkCounters Trace TraceSem LoggedRun RunKinds FrameNames LifetimeCover RecordDefs RecordPlaces RecordStatement RecordLeaf RecordSteps ScopeInv RecordEventsOk LifetimeCoverRun WalkRecords LeafRecordKinds MakingNodes RecordLog RecordLeafStmt RecordCall ResultCellsEmpty GhostTraceRel Temporaries.
From Staccato Require DanglingTrace.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- small facts of the run ---------- *)
Lemma gl_csub : forall s s', csub s s' -> gl s' = gl s.
Proof. intros s s' (_ & A & B & _). unfold gl. congruence. Qed.
Lemma kill_decl_gl : forall e n s e' s', kill_decl e n s = (Some e', s') -> gl s' = gl s.
Proof. intros e1 n sg e2 sg' H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?g ?l e1 sg] =>
    assert (M : forall l0 a s0 b s1, mfold g l0 a s0 = (Some b, s1) -> gl s1 = gl s0) end.
  { induction l0 as [|d r IH]; intros a s0 b s1 X; cbn [mfold] in X.
    - unfold mret in X. injection X as _ <-. reflexivity.
    - unfold mbind in X. match type of X with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[a1|] s2] eqn:Y; [|discriminate] end.
      assert (gl s2 = gl s0).
      { destruct (alook (eo a) (dn d)) as [o|]; [unfold mbind in Y; destruct (kill o s0) as [[u|] s3] eqn:K; [|discriminate]|];
          unfold mret in Y; injection Y as _ <-; [exact (gl_csub (csub_kill _ _ K))|reflexivity]. }
      rewrite (IH _ _ _ _ X). exact H0. }
  match type of H with context [mfold ?g ?l e1 sg] => destruct (mfold g l e1 sg) as [[a|] s2] eqn:F; [|discriminate] end.
  apply M in F. unfold mret in H. injection H as _ <-. exact F. Qed.

Lemma stk_emit_ : forall g l, stk (bks (emit g l)) = stk (bks g).
Proof. intros. exact (stk_books l (bks g)). Qed.
(** leaving a scope adds ends only *)
Definition quiet_to (g g':ghost) : Prop := stk (bks g') = stk (bks g) /\ exists l, adds g g' l /\ Forall silent l /\ ntok l = 0.
Lemma qt_refl : forall g, quiet_to g g.
Proof. intro g. split; [reflexivity|]. exists []. split; [apply adds_refl|]. split; [constructor|reflexivity]. Qed.
Lemma qt_trans : forall a b c, quiet_to a b -> quiet_to b c -> quiet_to a c.
Proof. intros a b c (S1 & l1 & A1 & F1 & N1) (S2 & l2 & A2 & F2 & N2). split; [congruence|]. exists (l1 ++ l2).
  split; [exact (adds_trans A1 A2)|]. split; [apply Forall_app; split; assumption|rewrite ntok_app; lia]. Qed.
Lemma qt_same : forall g g', stk (bks g') = stk (bks g) -> evs g' = evs g -> quiet_to g g'.
Proof. intros g g' S E. split; [exact S|]. exists []. split; [exact E|]. split; [constructor|reflexivity]. Qed.
Lemma qt_ends : forall g (l:list nat), quiet_to g (emit g (map EEnd l)).
Proof. intros g l. split; [apply stk_emit_|]. exists (map EEnd l). split; [apply adds_emit|]. split.
  - apply Forall_forall. intros x H. apply in_map_iff in H as (o & <- & _). apply ends_silent.
  - induction l as [|o r IH]; [reflexivity|exact IH]. Qed.
Lemma qt_end1 : forall g o, quiet_to g (emit g [EEnd o]). Proof. intros. exact (qt_ends g [o]). Qed.
Lemma qt_snap : forall e sg g, quiet_to g (snapshot e sg g). Proof. intros. apply qt_same; reflexivity. Qed.
Lemma qt_gtemps : forall n g, quiet_to g (gtemps n g).
Proof. intros. unfold gtemps.
  match goal with |- quiet_to _ (emit _ (map ?f ?l)) => replace (map f l) with (map EEnd (map vobj l)) by (rewrite map_map; reflexivity) end.
  apply qt_ends. Qed.
Lemma qt_gunbind : forall g v, quiet_to g (gunbind g v).
Proof. intros g v. unfold gunbind. destruct (rev (vstack g)); apply qt_same; reflexivity. Qed.
Lemma qt_gkill : forall e n g, quiet_to g (gkill e n g).
Proof. intros e n g. unfold gkill. generalize (rev (skipn n (decl e))). intro ents. revert e g.
  induction ents as [|d r IH]; intros e g; [apply qt_refl|]. cbn [fold_left].
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  eapply qt_trans; [|apply IH].
  assert (A : quiet_to g g2) by (unfold g2; destruct (alook (eo e) (dn d)); [apply qt_end1|apply qt_refl]).
  assert (B : quiet_to g2 g3) by (unfold g3; destruct (alook (vm g2) (dn d)); [apply qt_end1|apply qt_refl]).
  exact (qt_trans A (qt_trans B (qt_gunbind _ _))). Qed.
Lemma qt_grows : forall g g', quiet_to g g' -> grows g g'.
Proof. intros g g' (_ & l & A & _). exists l. exact A. Qed.
Lemma qt_nt : forall g g', quiet_to g g' -> nt g' = nt g.
Proof. intros g g' (_ & l & A & _ & N). rewrite (nt_adds A). lia. Qed.

Lemma move_free : forall lit vms c c' k tk, rooted vms (vobj c, [Dr]) = false -> rooted vms (vloc_ c) = false ->
  Forall (free lit vms) (move_ev (vloc_ c) (vloc_ c') k tk).
Proof. intros lit vms c c' k [k'|] A B; [eapply free_from_temp; eassumption|].
  replace (move_ev (vloc_ c) (vloc_ c') k None) with (move_ev (vloc_ c) (vloc_ c') k (Some k)) by (destruct k; reflexivity).
  eapply free_from_temp; eassumption. Qed.

(* ---------- the receivers of a result ---------- *)
Lemma NM_disj : forall V a b, NM V a -> NM V b -> (forall e1 e2 c, In e1 a -> In e2 b -> mkc e1 c -> hotc e2 c -> False) -> NM V (a ++ b).
Proof. intros V a b Na Nb D. induction a as [|x a IH]; [exact Nb|]. intros l1 e1 l2 e2 l3 c E M H. destruct l1 as [|y l1]; cbn [app] in E.
  - injection E as -> E.
    assert (G : forall (p q r:list event) z, p ++ q = r ++ z :: l3 -> (exists t, p = r ++ z :: t) \/ In z q).
    { induction p as [|u p IHp]; intros q r z Q; cbn [app] in Q.
      - right. rewrite Q. apply in_or_app. right. left. reflexivity.
      - destruct r as [|v r]; cbn [app] in Q |- *; injection Q as -> Q.
        + left. eauto.
        + destruct (IHp _ _ _ Q) as [(t & ->)|I]; [left; eauto|right; exact I]. }
    destruct (G _ _ _ _ E) as [(t & Ea)|I].
    + exact (Na [] e1 l2 e2 t c (f_equal (cons e1) Ea) M H).
    + exfalso. exact (D e1 e2 c (or_introl eq_refl) I M H).
  - injection E as <- E. refine (IH _ _ l1 e1 l2 e2 l3 c E M H).
    + intros p1 f1 p2 f2 p3 d Q. exact (Na (x :: p1) f1 p2 f2 p3 d (f_equal (cons x) Q)).
    + intros f1 f2 d I1. apply D. right. exact I1. Qed.
Lemma NM_prefix : forall V a b, NM V (a ++ b) -> NM V a.
Proof. intros V a b N l1 e1 l2 e2 l3 c E. apply (N l1 e1 l2 e2 (l3 ++ b)). rewrite E, <- app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity. Qed.
Lemma ntok_moves : forall a b c d k tk, ntok (move_ev a b k tk) = length (filter is_make (move_ev c d k tk)).
Proof. intros a b c d k tk. unfold move_ev. destruct tk as [[]|]; destruct k; reflexivity. Qed.

(* ====================================================================================================================================
   the induction
   ==================================================================================================================================== *)
Section Run.
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.
  Hypothesis Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h)).
  Variables (W:facts) (sn:nat) (sig:nat -> node).

  (** the run does not read its log *)
  Lemma uexec_L : forall fu p fr base d K s e g sg L L', fst (uexec Q fu p fr base d K s e g sg L) = fst (uexec Q fu p fr base d K s e g sg L').
  Proof. intros. rewrite !uexec_texec. reflexivity. Qed.
  Lemma ugo_L : forall f fr d K l p base e g sg L L', fst (ugo Q f fr d K l p base e g sg L) = fst (ugo Q f fr d K l p base e g sg L').
  Proof. intros f fr d K. induction l as [|a r IH]; intros p base e g sg L L'; [reflexivity|]. cbn [ugo].
    pose proof (uexec_L f p fr base d K a e g sg L L') as E.
    destruct (uexec Q f p fr base d K a e g sg L) as [[[ro sg1] g1] L1]. destruct (uexec Q f p fr base d K a e g sg L') as [[[ro' sg1'] g1'] L1'].
    cbn [fst] in E. injection E as <- <- <-. destruct ro as [e1|]; [|reflexivity]. destruct (retstop a e1); [reflexivity|]. apply IH. Qed.

  (** the node stream of a list *)
  Fixpoint ulist (f fr d:nat) (K:list (nat*env)) (R:node) (l:list stmt) (p base cn:nat) (e:env) (g:ghost) (sg:Sem.st) : list node :=
    match l with
    | [] => []
    | s :: r => usigs Q f p fr base cn d K R s e g sg ++
                match uexec Q f p fr base d K s e g sg [] with
                | ((Some e1, sg1), g1, _) => if retstop s e1 then []
                                             else ulist f fr d K R r (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) (cn + TokenGhost.ncalls Q s) e1 g1 sg1
                | _ => [] end
    end.
  Lemma usigs_blk : forall f p fr base cn d K R b e g sg, usigs Q (S f) p fr base cn d K R (SBlk b) e g sg = ulist f fr d K R b p base cn e g sg.
  Proof. intros f p fr base cn d K R b e g sg. cbn [usigs]. revert p base cn e g sg. induction b as [|a r IH]; intros; [reflexivity|].
    cbn [ulist]. f_equal. destruct (uexec Q f p fr base d K a e g sg []) as [[[[e1|] sg1] g1] L1]; [|reflexivity].
    destruct (retstop a e1); [reflexivity|]. apply IH. Qed.
  Lemma ulist_go : forall f fr d K R l p base cn e g sg,
    (fix go (l:list stmt) (p base cn:nat) (e:env) (g:ghost) (sg:Sem.st) {struct l} : list node :=
        match l with
        | [] => []
        | s :: r => usigs Q f p fr base cn d K R s e g sg ++
                    match uexec Q f p fr base d K s e g sg [] with
                    | ((Some e1, sg1), g1, _) => if retstop s e1 then []
                                                  else go r (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) (cn + TokenGhost.ncalls Q s) e1 g1 sg1
                    | _ => [] end
        end) l p base cn e g sg = ulist f fr d K R l p base cn e g sg.
  Proof. intros f fr d K R. induction l as [|a r IH]; intros; [reflexivity|]. cbn [ulist]. f_equal.
    destruct (uexec Q f p fr base d K a e g sg []) as [[[[e1|] sg1] g1] L1]; [|reflexivity]. destruct (retstop a e1); [reflexivity|]. apply IH. Qed.

  (** what every statement keeps *)
  Definition Concl (x:res_) (ns:list node) (g:ghost) (sg:Sem.st) : Prop :=
    chain W sn sig (rev (evs (snd (fst x)))) (snd x) /\
    forall e1, fst (fst (fst x)) = Some e1 ->
      LI W sn sig (snd (fst x)) (snd x) /\ nt (snd (fst x)) = nt g + length ns /\ gl (snd (fst (fst x))) = gl sg /\
      stk (bks (snd (fst x))) = stk (bks g) /\ Reach g0 (snd (fst x)) /\ St (snd (fst x)) e1.

  Lemma stuck_concl : forall sg' g' L' ns g sg, chain W sn sig (rev (evs g')) L' -> Concl (None, sg', g', L') ns g sg.
  Proof. intros. split; [assumption|]. intros e1 E. discriminate E. Qed.

  (** the position of a statement in the walk *)
  Record WSt (F:Rule.frame) (fr:nat) (I:tinfo) (rt:option ty) (R:hid) (cn base:nat) (w:facts) (pos:nat) : Prop := {
    ws_fid : ffid F = fr; ws_ty : fty F = I; ws_ret : fret F = rt; ws_R : fR F = Some R; ws_call : fcall F = cn;
    ws_nf : fnf w = base; ws_pos : fpos w = pos; ws_bnd : Bnd w }.
  Record Run (I:tinfo) (rt:option ty) (O:RunKinds.oty) (sc:list nat) (K:list (nat*env)) (e:env) (g:ghost) (sg:Sem.st) : Prop := {
    r_inv : Inv I sc g e; r_kok : Kok K g; r_ty : TyE O I rt e; r_th : TyH O sg; r_id : ids_ok sn sg; r_st : St g e; r_ne : ewhy e = None }.
  Lemma note_hd : forall g e q lap fs L, Reach g0 g -> St g e -> eret e = None -> map snd fs = e :: map fst (stk (bks g)) ->
    hdpos (rev (evs g)) (note g q lap fs L) q.
  Proof. intros g e q lap fs L R0 H Er Fs. eexists. eexists. split; [reflexivity|]. split; [reflexivity|]. intros rs I. cbn [en] in *.
    unfold esl in I. cbn [ers efr] in I. rewrite Fs in I. cbn [combine flat_map fst snd] in I.
    assert (Es : forall l, flat_map (fun p => sblock (snd p) (fst p)) (combine (map (fun x : env * frame => f_rslot (snd x)) l) (map fst l))
                       = flat_map (fun x => sblock (fst x) (f_rslot (snd x))) l).
    { clear. induction l as [|x r IH]; [reflexivity|]. cbn [map combine flat_map fst snd]. f_equal. exact IH. }
    rewrite Es in I. change (In rs (rslots g e)) in I.
    rewrite <- (length_rev (evs g)), firstn_all. unfold tmem. rewrite length_rev, <- (sync_st R0).
    pose proof (@st_all_empty _ _ _ H Er _ I) as E. destruct (look (sm (GT g)) (vobj rs, [])) eqn:Lk; [|reflexivity].
    exfalso. apply E. destruct (RecordEventsOk.look_In _ _ Lk) as ((o,sp) & I0 & F). cbn [fst] in F. subst o. exists sp, n. exact I0. Qed.
  Lemma note_stl : forall g fr e K q lap, Reach g0 g -> St g e -> Kok K g ->
    Stl (rev (evs g)) (mkE (length (evs g)) q lap ((fr,e)::K) (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))).
  Proof. intros g fr e K q lap R0 H Kk fr1 e1 K1 E Ew. cbn [efr] in E. injection E as _ <- _.
    destruct (@note_hd g e q lap ((fr,e)::K) [] R0 H (eret_none _ Ew)) as (y & r & Q0 & _ & S0); [cbn [map snd]; f_equal; exact Kk|].
    injection Q0 as <- _. exact S0. Qed.
  Definition Fresh (F:Rule.frame) (N:list nat) : Prop := forall v, In v N -> alook_ (fvar F) v = None /\ alook_ (fobj F) v = None.

  Lemma run_len : forall I rt O sc K e g sg x, Run I rt O sc K e g sg -> length (x :: K) = S (length (stk (bks g))).
  Proof. intros I rt O sc K e g sg x R. cbn [length]. f_equal. pose proof (r_kok R) as H. unfold Kok in H.
    rewrite <- (length_map snd), H. apply length_map. Qed.

  (** the exit of a block *)
  Lemma exit_concl : forall (x:res_) ns g sg q fr K e n0,
    Concl x ns g sg -> Kok K g ->
    Concl (blockend q fr K e n0 x) ns g sg.
  Proof. intros [[[ro sg1] g1] L1] ns g sg q fr K e n0 [C H] Kk. assert (Ln : length K = length (stk (bks g))) by (rewrite <- (length_map snd K), Kk; apply length_map). cbn [fst snd] in *. unfold blockend.
    destruct ro as [e1|]; [|split; [exact C|intros ? E; discriminate E]].
    destruct (H e1 eq_refl) as (Li & Nt & Gl & Sk & R1 & S1). cbv zeta.
    destruct (kill_decl e1 n0 sg1) as [[e2|] sg2] eqn:Kd.
    2:{ split; [|intros ? E; discriminate E]. cbn [fst snd]. eapply chain_grows; [exact (qt_grows (qt_gkill e1 n0 g1))|exact C]. }
    set (g2 := snapshot e2 sg2 (gkill e1 n0 g1)).
    assert (Qt : quiet_to g1 g2) by (eapply qt_trans; [apply qt_gkill|apply qt_snap]).
    destruct Qt as (S2 & l & A & Sl & N0).
    assert (C2 : cstep g1 g2).
    { destruct (gkill_sub e1 n0 (st_vn S1)) as (In_ & Nv_ & Kk_). apply cstep_sub; [exact (li_low Li)| |].
      - change (nv g2) with (nv (gkill e1 n0 g1)). lia.
      - apply cells_sub; [exact In_|exact Kk_]. }
    assert (L2 : LI W sn sig g2 L1) by exact (LI_silent Li A Sl C2).
    assert (L3 : LI W sn sig g2 (note g2 q None ((fr,e2)::K) L1)).
    { apply LI_note0; [exact L2| |]. cbn [length]. f_equal. rewrite S2, Sk. exact Ln. apply note_stl; [|unfold g2; exact (@st_scope _ _ _ _ _ _ _ R1 S1 Kd)|unfold Kok in *; rewrite S2, Sk; exact Kk].
      destruct (st_gkill e1 n0 R1 S1) as [R2 _]. unfold g2. eapply reach_trans; [exact R2|]. apply reach_same; reflexivity. }
    split; [exact (proj1 L3)|]. intros e3 E. cbn [fst snd] in *. split; [exact L3|]. split.
    - rewrite (nt_adds A). lia.
    - split; [rewrite <- Gl; exact (kill_decl_gl _ _ _ Kd)|]. split; [congruence|]. split.
      + destruct (st_gkill e1 n0 R1 S1) as [R2 _]. unfold g2. eapply reach_trans; [exact R2|]. apply reach_same; reflexivity.
      + injection E as <-. unfold g2. exact (@st_scope _ _ _ _ _ _ _ R1 S1 Kd). Qed.

  Definition SOK' (fu:nat) : Prop :=
    forall s rest fr p base cn d K R I rt e g sg L O sc F w b Os,
      fu <= d -> (forall v t, s <> SDecl v t) -> Run I rt O sc K e g sg -> body_ok Q I rt s -> nolet s ->
      (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) ->
      WSt F fr I rt R cn base w (if compound s then p else S p) ->
      let w' := snd (WF Q d s rest b F w) in
      Fx w' W -> Fut (b :: Os) w' W -> Forall (fun i => i < fnblk w) (b :: Os) -> NoDup (b :: Os) ->
      Open W (b :: Os) (S p) (fpos w') -> Born F sc (b :: Os) -> Fresh F (dnums s) ->
      LI W sn sig g L -> agr sig (nt g) (usigs Q fu p fr base cn d K (Rule.V R 0) s e g sg) ->
      Concl (uexec Q fu p fr base d K s e g sg L) (usigs Q fu p fr base cn d K (Rule.V R 0) s e g sg) g sg.

  Definition LOK' (f:nat) : Prop :=
    forall l fr p base cn d K R I rt e g sg L O sc F w b Os D,
      f <= d -> Run I rt O sc K e g sg -> Forall (body_ok Q I rt) l -> nolet_l l ->
      (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) ->
      WSt F fr I rt R cn base w p ->
      let w' := snd (WL Q d l b D F w) in
      Fx w' W -> Fut (b :: Os) w' W -> Forall (fun i => i < fnblk w) (b :: Os) -> NoDup (b :: Os) ->
      Open W (b :: Os) (S p) (fpos w') -> Born F sc (b :: Os) -> Fresh F (dnl l) ->
      LI W sn sig g L -> agr sig (nt g) (ulist f fr d K (Rule.V R 0) l p base cn e g sg) ->
      Concl (ugo Q f fr d K l p base e g sg L) (ulist f fr d K (Rule.V R 0) l p base cn e g sg) g sg.

  (** the invariant of the frame after a statement *)
  Lemma inv_after : forall f p fr base d K s e g sg L I rt O sc e1, Run I rt O sc K e g sg -> body_ok Q I rt s -> nolet s ->
    (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) ->
    fst (fst (fst (uexec Q f p fr base d K s e g sg L))) = Some e1 ->
    exists ds, decl e1 = decl e ++ ds /\ (forall v, In v (names_ ds) -> In v (dnums s)) /\ (compound s = true -> ds = []) /\
      Inv I (sc ++ names_ ds) (snd (fst (uexec Q f p fr base d K s e g sg L))) e1.
  Proof. intros f p fr base d K s e g sg L I rt O sc e1 R B N Fr Nd E.
    destruct R as [V Kk Ty Th _].
    pose proof (@stmt_inv _ Q Po Qst Qnd f s fr p base d K I rt e g sg [] O sc V Kk Ty Th B N Fr Nd (Forall_nil _)) as [_ H].
    rewrite (uexec_L f p fr base d K s e g sg L []) in *.
    destruct (H e1 E) as (ds & D1 & D2 & D3 & D4 & _). exists ds. split; [exact D1|]. split.
    { intros v Hv. apply in_map_iff in Hv as (x & <- & Ix). rewrite Forall_forall in D2. exact (proj1 (D2 x Ix)). }
    split; [exact D3|exact D4]. Qed.

  (** a block of a compound statement, or a loop body *)
  Lemma block_concl : forall f, LOK' f ->
    forall l lp fr p base cn d K R I rt e g sg L O sc F w b Os q,
      f <= d -> Run I rt O sc K e g sg -> Forall (body_ok Q I rt) l -> nolet_l l ->
      (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) ->
      WSt F fr I rt R cn base w p ->
      let w' := snd (SUB Q d lp l b F w) in
      Fx w' W -> Fut (b :: Os) w' W -> Forall (fun i => i < fnblk w) (b :: Os) -> NoDup (b :: Os) ->
      Open W (b :: Os) (S p) (fpos w') -> Born F sc (b :: Os) -> Fresh F (dnl l) ->
      LI W sn sig g L -> agr sig (nt g) (ulist f fr d K (Rule.V R 0) l p base cn e g sg) ->
      Concl (blockend q fr K e (length (decl e)) (ugo Q f fr d K l p base e g sg L)) (ulist f fr d K (Rule.V R 0) l p base cn e g sg) g sg.
  Proof. intros f LO l lp fr p base cn d K R I rt e g sg L O sc F w b Os q Fd Rn Bo Nl Fr Nd Ws w' Hx Fu Ob Nb Op Bn Fh Li Ag.
    apply exit_concl; [|exact (r_kok Rn)].
    set (i := fnblk w). set (w1 := open_blk (Some b) lp (S (fpos w)) w).
    pose proof (wl_ext Q d l i [] F w1) as [_ E2].
    unfold w', SUB in *. cbv zeta in *. fold i in Hx, Fu, Op. fold w1 in Hx, Fu, Op.
    destruct (WL Q d l i [] F w1) as [F2 w2] eqn:Wq. cbn [snd] in *.
    assert (W2 : snd (WL Q d l i [] F w1) = w2) by (rewrite Wq; reflexivity).
    set (w3 := w2).
    assert (E3 : WalkCounters.ext 0 0 w2 w3) by apply WalkCounters.ext_refl.
    assert (H3 : fpos w3 = fpos w2) by (rewrite (ext_pos E3); lia).
    assert (Hi1 : i < fnblk w1) by (cbn; lia).
    assert (Hi3 : i < fnblk w3) by (pose proof (ext_nb E2); pose proof (ext_nb E3); lia).
    assert (Ni : ~ In i (b :: Os)).
    { intro J. rewrite Forall_forall in Ob. specialize (Ob i J). unfold i in Ob. lia. }
    destruct (@Fut_close (b :: Os) i w3 W Hi3 Ni Fu) as (Fu3 & Be3 & Bs3).
    assert (Fu2 : Fut (i :: b :: Os) w2 W) by exact (Fut_ext E3 Fu3).
    assert (Hw : fpos (close_blk i w3) = S (fpos w2)) by (cbn; lia).
    assert (Pw : fpos w = p) by exact (ws_pos Ws).
    assert (Bsi : bs (blook W i) = S p).
    { rewrite Bs3, (ext_B E3) by (pose proof (ext_nb E2); lia). rewrite (ext_B E2 Hi1).
      unfold w1, i, blook, alook_. cbn [open_blk fblk find fst snd]. rewrite Nat.eqb_refl. cbn. rewrite Pw. reflexivity. }
    assert (Ob1 : Forall (fun j => j < fnblk w1) (i :: b :: Os)).
    { constructor; [exact Hi1|]. eapply Forall_impl; [|exact Ob]. intros j Hj. cbn in *. lia. }
    assert (Nb1 : NoDup (i :: b :: Os)) by (constructor; assumption).
    assert (Ws1 : WSt F fr I rt R cn base w1 p).
    { destruct Ws. constructor; try assumption. }
    assert (Hx2 : Fx w2 W).
    { eapply fx_trans; [|exact Hx]. apply fx_close. }
    assert (Op1 : Open W (i :: b :: Os) (S p) (fpos w2)).
    { intros j [<-|Hj]; [split; [lia|rewrite Be3; lia]|]. destruct (Op j Hj) as [O1 O2]. change (fpos (close_blk i w2)) with (S (fpos w2)) in O2. split; lia. }
    assert (Bn1 : Born F sc (i :: b :: Os)).
    { destruct Bn as [B0 B1]. split; [right; exact B0|]. intros v Hv. destruct (B1 v Hv) as [X Y]. split; intros x Hz; right; eauto. }
    pose proof (LO l fr p base cn d K R I rt e g sg L O sc F w1 i (b :: Os) [] Fd Rn Bo Nl Fr Nd Ws1) as H.
    cbv zeta in H. rewrite W2 in H. exact (H Hx2 Fu2 Ob1 Nb1 Op1 Bn1 Fh Li Ag).
  Qed.

  Lemma list_ok' : forall f, SOK' f -> LOK' f.
  Proof. intros f IH l. induction l as [|s r IHr]; intros fr p base cn d K R I rt e g sg L O sc F w b Os D Fd Rn Bo Nl Fr Nd Ws w' Hx Fu Ob Nb Op Bn Fh Li Ag.
    { cbn [ugo ulist]. split; [exact (proj1 Li)|]. intros e1 E. cbn [fst snd length] in *. injection E as <-. split; [exact Li|]. split; [lia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact (iv_sync (r_inv Rn))|exact (r_st Rn)]. }
    inversion Bo as [|? ? Bs0 Br]; subst. inversion Nl as [|? ? Ns Nr]; subst.
    change (dnl (s :: r)) with (dnums s ++ dnl r) in Fr, Nd, Fh.
    destruct (nodup_split _ _ _ Nd) as (Us & Ur & Dj).
    assert (Frs : forall v, In v (dnums s) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
    assert (Fhs : Fresh F (dnums s)) by (intros v Hv; apply Fh, in_or_app; left; exact Hv).
    assert (ObL : forall j, In j (b :: Os) -> j < fnblk w) by (apply Forall_forall; exact Ob).
    assert (Pw : fpos w = p) by exact (ws_pos Ws).
    destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
    - (* a declaration *)
      assert (Ex : exists v t, s = SDecl v t) by (destruct s; try discriminate Ds; eauto). destruct Ex as (v & t & ->).
      unfold w' in *. rewrite WL_decl in *. unfold s5_declare in *. cbv zeta in *.
      set (early := s5_early Q F r v) in *. set (F1 := fr_var F v (b, decl_seq w b r v)) in *.
      set (w1 := if early then w else with_C (mkC (vhid F v) (bs (blook w b)) (inl b) (Some (decl_seq w b r v))) w) in *.
      assert (E1 : WalkCounters.ext 0 0 w w1) by (unfold w1; destruct early; [apply WalkCounters.ext_refl|apply e_C]).
      assert (X1 : Fx w w1) by (unfold w1; destruct early; [apply fx_refl|apply fx_C]).
      pose proof (wl_ext Q d r b (v :: D) F1 w1) as [_ E2].
      assert (P1 : fpos w1 = p) by (rewrite (ext_pos E1); lia).
      cbn [ugo ulist] in Ag |- *.
      destruct f as [|f'].
      { cbn [uexec usigs app]. apply stuck_concl. exact (proj1 Li). }
      assert (Nv : ~ In v sc) by (apply Frs; left; reflexivity).
      set (e1 := decl_var e v t).
      set (g1 := snapshot e1 sg (gtemps (nv g) (atom (SDecl v t) e g sg e1 sg))).
      assert (Ux : forall L0, uexec Q (S f') p fr base d K (SDecl v t) e g sg L0 = ((Some e1, sg), g1, L0)).
      { intro L0. cbn [uexec exec_s]. unfold mret. reflexivity. }
      assert (Qt : quiet_to g g1).
      { unfold g1. eapply qt_trans; [|eapply qt_trans; [apply qt_gtemps|apply qt_snap]]. apply qt_same; reflexivity. }
      assert (Sg0 : usigs Q (S f') p fr base cn d K (Rule.V R 0) (SDecl v t) e g sg = []).
      { cbn [usigs]. rewrite Ux. destruct Qt as (_ & lq & A & _ & N0). rewrite (way_toks_eq 0 A), N0. reflexivity. }
      rewrite Sg0 in Ag |- *. rewrite !Ux in Ag |- *. assert (Rst0 : retstop (SDecl v t) e1 = false) by (unfold retstop, e1; change (ewhy (decl_var e v t)) with (ewhy e); rewrite (r_ne Rn); reflexivity). cbn beta iota zeta delta [app] in Ag |- *. rewrite ?Rst0 in Ag |- *. cbn beta iota zeta delta [app] in Ag |- *.
      assert (Np : TokenGhost.npos Q d (SDecl v t) = 0) by (destruct d; reflexivity).
      assert (Nf : TokenGhost.nframes Q d (SDecl v t) = 0) by (destruct d; reflexivity).
      assert (Nc : TokenGhost.ncalls Q (SDecl v t) = 0) by reflexivity.
      rewrite Np, Nf, Nc, !Nat.add_0_r in Ag |- *.
      destruct Rn as [V Kk Ty Th Id Sst Sne].
      assert (Fv : alook (vm g) v = None).
      { destruct (alook (vm g) v) as [c0|] eqn:Ev0; [|reflexivity]. exfalso. exact (Nv (iv_sc V _ Ev0)). }
      destruct (@st_decl _ e v t g sg (iv_sync V) Sst Fv) as [Rd1 Sd1]. fold e1 in Rd1, Sd1. fold g1 in Rd1, Sd1.
      destruct (@sdecl_inv _ I sc v t e g sg V Nv) as (V1 & _ & K1 & _ & _). fold e1 in V1, K1. fold g1 in V1, K1.
      destruct (@run_typed _ Q Po (S f') p fr base d K (SDecl v t) e g sg L _ _ O e1 Bs0 Ty Th) as (O1 & Ty1 & Th1).
      { rewrite Ux. reflexivity. }
      rewrite Ux in Th1. cbn [fst snd] in Th1.
      assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
      assert (Rn1 : Run I rt O1 (sc ++ [v]) K e1 g1 sg) by (constructor; try assumption; exact Sne).
      destruct Qt as (Sk & lq & A & Sl & N0).
      assert (C1 : cstep g g1).
      { split; [change (nv g1) with (S (nv g)); lia|]. intros c Ic. change (nv g1) with (S (nv g)).
        assert (Low := li_low Li). unfold RecordLog.gcells, RecordLog.cv, RecordLog.vks in Ic, Low |- *. rewrite K1 in Ic. change (vm g1) with (aset (vm g) v (nv g)) in Ic.
        cbn [flat_map] in Ic |- *. apply in_app_or in Ic as [Ic|Ic].
        - apply in_map_iff in Ic as (p0 & Ep & Ic). apply CellNames.in_aset in Ic as [->|Ic].
          + cbn [snd] in Ep. subst c. split; [lia|right; apply le_n].
          + assert (J : In c (map snd (vm g) ++ flat_map (map snd) (map (fun x => f_vm (snd x)) (stk (bks g))))).
            { apply in_or_app. left. apply in_map_iff. eauto. }
            pose proof (Low c J). split; [lia|left; exact J].
        - assert (J : In c (map snd (vm g) ++ flat_map (map snd) (map (fun x => f_vm (snd x)) (stk (bks g))))) by (apply in_or_app; right; exact Ic).
          pose proof (Low c J). split; [lia|left; exact J]. }
      assert (Li1 : LI W sn sig g1 L) by exact (LI_silent Li A Sl C1).
      assert (Nt1 : nt g1 = nt g) by (rewrite (nt_adds A); lia).
      assert (Fr1 : forall u, In u (dnl r) -> ~ In u (sc ++ [v])).
      { intros u Hu J. apply in_app_or in J as [J|[<-|[]]].
        - exact (Fr u (in_or_app _ _ _ (or_intror Hu)) J).
        - exact (Dj v (or_introl eq_refl) Hu). }
      assert (Ws1 : WSt F1 fr I rt R cn base w1 p).
      { destruct Ws. constructor; try assumption; [rewrite (ext_nf E1); lia|exact (fx_bnd ws_bnd0 X1)]. }
      assert (Fh1 : Fresh F1 (dnl r)).
      { intros u Hu. unfold F1. cbn [fvar fobj fr_var]. assert (v <> u) by (intros ->; exact (Dj u (or_introl eq_refl) Hu)).
        rewrite alook_cons_ne by assumption. apply Fh, in_or_app. right. exact Hu. }
      assert (Bn1 : Born F1 (sc ++ [v]) (b :: Os)).
      { destruct Bn as [B0 B1]. split; [exact B0|]. intros u Hu. unfold F1. cbn [fvar fobj fr_var]. apply in_app_or in Hu as [Hu|[<-|[]]].
        - assert (v <> u) by (intros ->; contradiction). rewrite alook_cons_ne by assumption. exact (B1 u Hu).
        - split.
          + intros x Hz. unfold alook_ in Hz. cbn [find fst] in Hz. rewrite Nat.eqb_refl in Hz. injection Hz as <-. left. reflexivity.
          + intros x Hz. rewrite (proj2 (Fhs v (or_introl eq_refl))) in Hz. discriminate Hz. }
      assert (Ob1 : Forall (fun j => j < fnblk w1) (b :: Os)).
      { eapply Forall_impl; [|exact Ob]. intros j Hj. cbn in Hj. pose proof (ext_nb E1). lia. }
      rewrite <- Nt1 in Ag.
      pose proof (IHr fr p base cn d K R I rt e1 g1 sg L O1 (sc ++ [v]) F1 w1 b Os (v :: D) Fd Rn1 Br Nr Fr1 Ur Ws1) as H.
      cbv zeta in H. destruct (H Hx Fu Ob1 Nb Op Bn1 Fh1 Li1 Ag) as [C Co]. split; [exact C|].
      intros e2 E. destruct (Co e2 E) as (A1 & A2 & A3 & A4 & A5 & A6). split; [exact A1|]. split; [rewrite A2, Nt1; rewrite ?Ux; cbn beta iota zeta; rewrite ?Rst0; cbn beta iota zeta; rewrite ?Np, ?Nf, ?Nc, ?Nat.add_0_r; reflexivity|]. split; [exact A3|]. split; [congruence|split; assumption].
    - (* another statement *)
      assert (Ndc : forall v t, s <> SDecl v t) by (intros v t ->; discriminate Ds).
      set (wa := if compound s then w else s5_ended Q F (tickw w) b s r D).
      assert (Ea : WalkCounters.ext (if compound s then 0 else 1) 0 w wa).
      { unfold wa. destruct (compound s); [apply WalkCounters.ext_refl|]. eapply WalkCounters.ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]. }
      assert (Xa : Fx w wa).
      { unfold wa. destruct (compound s); [apply fx_refl|]. eapply fx_trans; [apply fx_tick|apply fx_ended]. }
      assert (Eb : WalkCounters.ext (if compound s then npos Q d s else npos Q d s - 1) (nframes Q d s) wa (snd (WF Q d s r b F wa)) /\
                   same (TokenGhost.ncalls Q s) F (fst (WF Q d s r b F wa))).
      { unfold WF. destruct (compound s) eqn:C.
        - destruct (@ws_ext _ Q d s b F wa C) as [A B]. split; [exact B|exact A].
        - destruct (@lf_ext _ Q d s r b F wa C Ndc) as [A B]. split; [exact B|exact A]. }
      assert (Fx1 : Fex (dnums s) F (fst (WF Q d s r b F wa))).
      { unfold WF. destruct (compound s) eqn:C; [exact (proj2 (fex_all Q d s) C b F wa)|exact (proj1 (fex_all Q d s) C Ndc r b F wa)]. }
      set (F1 := fst (WF Q d s r b F wa)) in *. set (wb := snd (WF Q d s r b F wa)) in *.
      destruct Eb as [Eb [_ Sc1]].
      set (wc := if compound s then s5_ended Q F1 wb b s r D else wb).
      assert (Ec : WalkCounters.ext 0 0 wb wc) by (unfold wc; destruct (compound s); [apply e_ended|apply WalkCounters.ext_refl]).
      assert (Xc : Fx wb wc) by (unfold wc; destruct (compound s); [apply fx_ended|apply fx_refl]).
      assert (Wq : WL Q d (s :: r) b D F w = WL Q d r b D F1 wc).
      { unfold wc, F1, wb, wa, WF. destruct (compound s) eqn:C.
        - rewrite WL_comp by exact C. destruct (WS Q d s b F w); reflexivity.
        - rewrite WL_leaf by assumption. destruct (s_leaf _ _ _ _ _ _ _); reflexivity. }
      assert (Np : 1 <= npos Q d s).
      { destruct s; try (discriminate Ds); destruct d; cbn [npos]; try lia; match goal with |- context [find_fn Q ?gg] => destruct (find_fn Q gg) end; lia. }
      assert (Pc : fpos wc = p + npos Q d s).
      { rewrite (ext_pos Ec), (ext_pos Eb), (ext_pos Ea). destruct (compound s); lia. }
      assert (Pb : fpos wb = fpos wc) by (rewrite (ext_pos Ec); lia).
      pose proof (wl_ext Q d r b D F1 wc) as [_ Er].
      pose proof (@body_fx _ Q (call_u Q no_dtor d) (@call_fx _ Q st_never d) r b D F1 wc) as Xr.
      change (walk_list Q no_dtor (call_u Q no_dtor d) (walk_s Q no_dtor (call_u Q no_dtor d)) r b D F1 wc) with (WL Q d r b D F1 wc) in Xr.
      unfold w' in *. rewrite Wq in Hx, Fu, Op. set (wz := snd (WL Q d r b D F1 wc)) in *.
      assert (HH : fpos wc <= fpos wz) by (rewrite (ext_pos Er); lia).
      assert (Fc : Fut (b :: Os) wc W) by exact (Fut_ext Er Fu).
      assert (Fb : Fut (b :: Os) wb W) by exact (Fut_ext Ec Fc).
      assert (Xbw : Fx wb W) by exact (fx_trans Xc (fx_trans Xr Hx)).
      assert (Wsa : WSt F fr I rt R cn base wa (if compound s then p else S p)).
      { destruct Ws. constructor; try assumption.
        - rewrite (ext_nf Ea). lia.
        - rewrite (ext_pos Ea). destruct (compound s); lia.
        - exact (fx_bnd ws_bnd0 Xa). }
      assert (Oba : Forall (fun i => i < fnblk wa) (b :: Os)).
      { eapply Forall_impl; [|exact Ob]. intros i Hi. cbn in Hi. pose proof (ext_nb Ea). lia. }
      assert (Ops : Open W (b :: Os) (S p) (fpos wb)) by (apply (open_sub Op); lia).
      cbn [ugo ulist] in Ag |- *.
      destruct (agr_app sn _ _ Ag) as [Ags Agr].
      pose proof (IH s r fr p base cn d K R I rt e g sg L O sc F wa b Os Fd Ndc Rn Bs0 Ns Frs Us Wsa) as H.
      cbv zeta in H. fold wb in H. specialize (H Xbw Fb Oba Nb Ops Bn Fhs Li Ags). destruct H as [C1 R1].
      pose proof (uexec_L f p fr base d K s e g sg L []) as UL.
      destruct (uexec Q f p fr base d K s e g sg L) as [[[ro sg1] g1] L1] eqn:Ux.
      destruct (uexec Q f p fr base d K s e g sg []) as [[[ro' sg1'] g1'] L1'] eqn:Ux'.
      cbn [fst] in UL. injection UL as <- <- <-. cbn [fst snd] in C1, R1.
      destruct ro as [e1|]; [|apply stuck_concl; exact C1].
      destruct (R1 e1 eq_refl) as (A1 & A2 & A3 & A4 & A5 & A6). clear R1.
      destruct (retstop s e1) eqn:Rs.
      { split; [exact (proj1 A1)|]. intros e2 E. cbn [fst snd] in *. injection E as <-. split; [exact A1|]. split; [rewrite app_nil_r; exact A2|]. split; [exact A3|]. split; [exact A4|split; assumption]. }
      assert (Ne1 : ewhy e1 = None) by exact (going _ _ Rs).
      destruct (@inv_after f p fr base d K s e g sg L I rt O sc e1 Rn Bs0 Ns Frs Us) as (ds & D1 & D2 & D3 & V1).
      { rewrite Ux. reflexivity. }
      rewrite Ux in V1. cbn [fst snd] in V1.
      destruct Rn as [V Kk Ty Th Id Sst Sne].
      destruct (@run_typed _ Q Po f p fr base d K s e g sg L _ _ O e1 Bs0 Ty Th) as (O1 & Ty1 & Th1).
      { rewrite Ux. reflexivity. }
      rewrite Ux in Th1. cbn [fst snd] in Th1.
      assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite A4; exact Kk).
      assert (Rn1 : Run I rt O1 (sc ++ names_ ds) K e1 g1 sg1).
      { constructor; try assumption. exact (ids_gl A3 Id). }
      assert (Pn : p + npos Q d s = fpos wc) by lia.
      assert (Fnc : base + nframes Q d s = fnf wc).
      { rewrite (ext_nf Ec), (ext_nf Eb), (ext_nf Ea). pose proof (ws_nf Ws). lia. }
      rewrite Pn, Fnc in Agr |- *.
      assert (Fr1 : forall v, In v (dnl r) -> ~ In v (sc ++ names_ ds)).
      { intros v Hv J. apply in_app_or in J as [J|J].
        - exact (Fr v (in_or_app _ _ _ (or_intror Hv)) J).
        - exact (Dj v (D2 v J) Hv). }
      assert (T : Fex (dnums s) F F1) by exact Fx1.
      destruct T as (T1 & T2 & T3 & T4 & T5 & T6).
      assert (Ws1 : WSt F1 fr I rt R (cn + TokenGhost.ncalls Q s) (fnf wc) wc (fpos wc)).
      { destruct Ws. constructor; try congruence; try reflexivity; try (rewrite Sc1; lia).
        assert (Xab : Fx wa wb).
        { unfold wb, WF. destruct (compound s) eqn:C.
          - exact (@all_wfx _ Q (call_u Q no_dtor d) (@call_fx _ Q st_never d) s C b F wa).
          - exact (@fx_leaf _ (call_u Q no_dtor d) (@call_fx _ Q st_never d) s r b F wa). }
        exact (fx_bnd (ws_bnd Wsa) (fx_trans Xab Xc)). }
      assert (Fh1 : Fresh F1 (dnl r)).
      { intros v Hv. assert (N : ~ In v (dnums s)) by (intro J; exact (Dj v J Hv)). destruct (T6 v N) as [X Y]. rewrite X, Y.
        apply Fh, in_or_app. right. exact Hv. }
      assert (Bn1 : Born F1 (sc ++ names_ ds) (b :: Os)).
      { destruct Bn as [B0 B1]. split; [rewrite T5; exact B0|]. intros v Hv. apply in_app_or in Hv as [Hv|Hv].
        - assert (N : ~ In v (dnums s)) by (intro J; exact (Frs v J Hv)). destruct (T6 v N) as [X Y]. rewrite X, Y. exact (B1 v Hv).
        - (* the object that the statement declares *)
          assert (So : exists t, s = SObj v t).
          { pose proof (D2 v Hv) as J. destruct (compound s) eqn:C.
            - rewrite (D3 eq_refl) in Hv. destruct Hv.
            - destruct (match s with SObj _ _ | SCall _ _ _ => true | _ => false end) eqn:So.
              + destruct s; try discriminate So; [destruct J as [<-|[]]; eauto|destruct J].
              + destruct s; try discriminate So; try discriminate C; try (destruct J; fail). discriminate Ds. }
          destruct So as (t & ->). unfold F1, WF. cbn [compound s_leaf fst fvar fobj fr_obj]. destruct (Fhs v (or_introl eq_refl)) as [X Y].
          split.
          + intros x Hz. rewrite X in Hz. discriminate Hz.
          + intros x Hz. unfold alook_ in Hz. cbn [find fst] in Hz. rewrite Nat.eqb_refl in Hz. injection Hz as <-. left. reflexivity. }
      assert (Obc : Forall (fun i => i < fnblk wc) (b :: Os)).
      { eapply Forall_impl; [|exact Oba]. intros i Hi. cbn in Hi. pose proof (ext_nb Eb). pose proof (ext_nb Ec). lia. }
      assert (Opc : Open W (b :: Os) (S (fpos wc)) (fpos wz)) by (apply (open_sub Op); lia).
      rewrite <- A2 in Agr.
      pose proof (IHr fr (fpos wc) (fnf wc) (cn + TokenGhost.ncalls Q s) d K R I rt e1 g1 sg1 L1 O1 (sc ++ names_ ds) F1 wc b Os D
                    Fd Rn1 Br Nr Fr1 Ur Ws1) as H.
      cbv zeta in H. fold wz in H. destruct (H Hx Fu Obc Nb Opc Bn1 Fh1 A1 Agr) as [C2 R2]. split; [exact C2|].
      intros e2 E. destruct (R2 e2 E) as (B1 & B2 & B3 & B4 & B5 & B6). split; [exact B1|]. split; [rewrite B2, A2, length_app; lia|].
      split; [congruence|]. split; [congruence|split; assumption].
  Qed.

  Lemma sub_fx : forall d lp l b F w, Fx w (snd (SUB Q d lp l b F w)).
  Proof. intros. unfold SUB. cbv zeta.
    pose proof (@body_fx _ Q (call_u Q no_dtor d) (@call_fx _ Q st_never d) l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as X.
    change (walk_list Q no_dtor (call_u Q no_dtor d) (walk_s Q no_dtor (call_u Q no_dtor d)) l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w))
      with (WL Q d l (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) in X.
    destruct (WL Q d l (fnblk w) [] F _) as [F2 w2]. cbn [snd] in *.
    eapply fx_trans; [apply fx_open|]. eapply fx_trans; [exact X|]. apply fx_close. Qed.

  Lemma goc_eq : forall f fr d K R l p base cn e g sg L,
    (fix goc (l:list stmt) (p base cn:nat) (e:env) (g:ghost) (sg:Sem.st) {struct l} : list node * (option env * ghost) :=
        match l with
        | [] => ([], (Some e, g))
        | s :: r => let ns := usigs Q f p fr base cn d K R s e g sg in
                    match uexec Q f p fr base d K s e g sg [] with
                    | ((Some e2, sg2), g2, _) => if retstop s e2 then (ns, (Some e2, g2))
                          else let rest := goc r (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) (cn + TokenGhost.ncalls Q s) e2 g2 sg2 in
                               (ns ++ fst rest, snd rest)
                    | (_, g2, _) => (ns, (None, g2)) end
        end) l p base cn e g sg
    = (ulist f fr d K R l p base cn e g sg,
       (fst (fst (fst (ugo Q f fr d K l p base e g sg L))), snd (fst (ugo Q f fr d K l p base e g sg L)))).
  Proof. intros f fr d K R. induction l as [|a r IH]; intros; [reflexivity|]. cbn [ulist ugo].
    pose proof (uexec_L f p fr base d K a e g sg L []) as E.
    destruct (uexec Q f p fr base d K a e g sg L) as [[[ro sg1] g1] L1]. destruct (uexec Q f p fr base d K a e g sg []) as [[[ro' sg1'] g1'] L1'].
    cbn [fst] in E. injection E as <- <- <-. destruct ro as [e1|].
    - destruct (retstop a e1); [rewrite app_nil_r; reflexivity|]. rewrite (IH _ _ _ e1 g1 sg1 L1). reflexivity.
    - cbn [fst snd]. rewrite app_nil_r. reflexivity. Qed.

  Lemma choose_run : forall I rt O sc K e g sg n c sg0, Run I rt O sc K e g sg -> choose n sg = (c, sg0) -> Run I rt O sc K e g sg0 /\ gl sg0 = gl sg.
  Proof. intros I rt O sc K e g sg n c sg0 [V Kk Ty Th Id] Ch.
    assert (H : RunKinds.hsame sg sg0). { unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
    pose proof (gl_hsame H) as G. split; [|exact G]. constructor; try assumption; [exact (TyH_hsame H Th)|exact (ids_gl G Id)]. Qed.

  (** a statement that is a step of the log *)
  Lemma step_concl : forall f s rest fr p base cn d K R I rt e g sg L O sc F w b Os,
    (forall v t, s <> SDecl v t) -> compound s = false -> (match s with SCall _ _ _ => False | _ => True end) ->
    Run I rt O sc K e g sg -> body_ok Q I rt s -> (forall v, In v (dnums s) -> ~ In v sc) ->
    WSt F fr I rt R cn base w (S p) ->
    let w' := snd (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w) in
    Fx w' W -> Open W (b :: Os) (S p) (fpos w') -> Born F sc (b :: Os) ->
    LI W sn sig g L -> agr sig (nt g) (usigs Q (S f) p fr base cn d K (Rule.V R 0) s e g sg) ->
    Concl (uexec Q (S f) p fr base d K s e g sg L) (usigs Q (S f) p fr base cn d K (Rule.V R 0) s e g sg) g sg.
  Proof. intros f s rest fr p base cn d K R I rt e g sg L O sc F w b Os Nd C Nc Rn Bo Frs Ws w' Hx Op Bn Li Ag.
    assert (U : forall L0, uexec Q (S f) p fr base d K s e g sg L0 =
        (match exec_s Q (S f) s e sg with
         | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)),
                              note (snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1))) (S p) None ((fr,e1)::K) (note g (S p) None ((fr,e)::K) L0))
         | (None, sg1) => ((None, sg1), tstuck s e g sg, note g (S p) None ((fr,e)::K) L0) end)).
    { intro L0. destruct s; try discriminate C; try (destruct Nc); try reflexivity. exfalso. eapply Nd. reflexivity. }
    assert (Us : usigs Q (S f) p fr base cn d K (Rule.V R 0) s e g sg =
        match uexec Q (S f) p fr base d K s e g sg [] with
        | ((Some _, _), g1, _) => repeat (node_of fr (Rule.V R 0) s) (way_toks g g1) | _ => [] end).
    { destruct s; try discriminate C; try (destruct Nc); try reflexivity; exfalso; eapply Nd; reflexivity. }
    rewrite Us in Ag |- *. rewrite !U in *. clear U Us.
    assert (L0 : LI W sn sig g (note g (S p) None ((fr,e)::K) L)) by (apply LI_note0; [exact Li|exact (run_len (fr,e) Rn)|exact (@note_stl g fr e K (S p) None (iv_sync (r_inv Rn)) (r_st Rn) (r_kok Rn))]).
    pose proof Rn as Rn0. destruct Rn0 as [V Kk Ty Th Id Sst Sne].
    destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:X.
    2:{ apply stuck_concl. destruct (@reach_tstuck s e g sg (sync_even (iv_sync V))) as (l & A & _).
        eapply chain_grows; [exact (ex_intro _ l A)|exact (proj1 L0)]. }
    set (a := atom s e g sg e1 sg1) in *. set (g1 := snapshot e1 sg1 (gtemps (nv g) a)) in *.
    assert (Ra : Reach g a) by exact (@atom_reach _ Q (S f) s e g sg e1 sg1 X (sync_even (iv_sync V))).
    assert (Ga : grows g a) by (destruct Ra as (l & A & _); exists l; exact A).
    assert (Qt : quiet_to a g1) by (eapply qt_trans; [apply qt_gtemps|apply qt_snap]).
    assert (G1 : grows g g1) by exact (grows_trans Ga (qt_grows Qt)).
    assert (Nt1 : nt g1 = nt g + way_toks g g1) by (destruct G1 as (l & A); exact (nt_way A)).
    assert (Gls : gl sg1 = gl sg).
    { assert (R0 : DanglingTrace.Rl sg sg1).
      { apply (@DanglingTrace.leaf_Rl _ Q f s e sg e1 sg1); [destruct s; try discriminate C; try (destruct Nc); try reflexivity; exfalso; eapply Nd; reflexivity|exact X]. }
      destruct R0 as (_ & _ & A1 & A2 & _). unfold gl. congruence. }
    assert (Jx : Jd W (2 * (2 + sn)) sn (S p) ((fr,e1)::K) (vm g1 :: vks g1) sig g g1 (nt g) /\ stk (bks g1) = stk (bks g)).
    { destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
      - destruct s; try discriminate So.
        assert (Ev : evs a = evs g) by reflexivity.
        destruct Qt as (Sk & lq & A & Sl & _). split.
        + apply jd_free with (l := lq); [unfold adds; rewrite A, Ev; reflexivity|].
          eapply Forall_impl; [|exact Sl]. intros x; apply silent_free.
        + rewrite Sk. reflexivity.
      - assert (Pl : leafp s).
        { destruct s; try discriminate C; try (destruct Nc); try discriminate So; try exact Logic.I. exfalso. eapply Nd. reflexivity. }
        destruct (Bo _ (st_self s)) as [Wf0 _].
        pose proof (@atom_grow _ Q I rt f s e g sg e1 sg1 Pl Wf0 X) as Gr. fold a in Gr. destruct Gr as [Gv _ _ Gk _ _].
        assert (Vm1 : vm g1 = vm g) by exact Gv.
        assert (Sk1 : stk (bks g1) = stk (bks g)) by (destruct Qt as (Sk & _); congruence).
        assert (Vk1 : vks g1 = vks g) by (unfold vks; rewrite Sk1; reflexivity).
        split; [|exact Sk1]. rewrite Vm1, Vk1.
        assert (Jl : Jd W (2 * (2 + sn)) sn (S p) ((fr,e1)::K) (vm g :: vks g) sig g a (nt g)).
        { rewrite <- (ws_fid Ws). eapply leaf_just with (I := I) (rt := rt) (O := O) (sc := sc) (w := w) (rest := rest) (b := b) (d := d) (Is := b :: Os) (f := f) (Rh := R);
            try eassumption; try (exact (ws_ty Ws)); try (exact (ws_ret Ws)); try (exact (ws_R Ws)); try (exact (ws_bnd Ws)); try (exact (ws_pos Ws)).
          - apply (open_sub Op); [apply le_n|]. unfold w'. rewrite (ext_pos (proj2 (@lf_ext _ Q d s rest b F w C Nd))), (ws_pos Ws). lia.
          - intros i Hi. eapply (agr_rep sn); [rewrite (ws_fid Ws); exact Ag|]. split; [apply Hi|]. rewrite <- Nt1. rewrite (qt_nt Qt). apply Hi. }
        pose proof (@jd_gtemps W (2 * (2 + sn)) sn (S p) ((fr,e1)::K) (vm g :: vks g) sig (nv g) g a (nt g) Jl eq_refl) as Jg.
        exact Jg. }
    destruct Jx as (Jx & Sk1).
    assert (Sh : match s with SDecl _ _ | SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end).
    { destruct s; try discriminate C; try (destruct Nc); try exact Logic.I. exfalso. eapply Nd. reflexivity. }
    assert (Fob : forall v t, s = SObj v t -> alook (vm g) v = None).
    { intros v t ->. destruct (alook (vm g) v) as [c0|] eqn:Ev0; [|reflexivity]. exfalso. apply (Frs v); [left; reflexivity|exact (iv_sc V _ Ev0)]. }
    destruct (@st_step _ Q I rt f sc O s e g sg e1 sg1 V Ty Bo Sh X Sst (eret_none _ Sne) Fob) as [Rd1 Sd1]. fold a in Rd1, Sd1. fold g1 in Rd1, Sd1.
    assert (L1 : LI W sn sig g1 (note g1 (S p) None ((fr,e1)::K) (note g (S p) None ((fr,e)::K) L))).
    { apply LI_note with (g := g); [exact L0| |exact Jx| | |]. rewrite Sk1. exact (run_len (fr,e1) Rn).
      intros ? _. right. apply (@note_hd g e); [exact (iv_sync V)|exact Sst|exact (eret_none _ Sne)|]. cbn [map snd]. f_equal. exact Kk.
      intros l0 A0. exact (@tp_step _ Q I rt f sc O s e g sg e1 sg1 V Ty Bo Sh X l0 A0).
      apply note_stl; [exact Rd1|exact Sd1|unfold Kok in *; rewrite Sk1; exact Kk]. }
    split; [exact (proj1 L1)|]. intros e2 E. cbn [fst snd] in *. injection E as <-. split; [exact L1|]. split; [rewrite repeat_length; exact Nt1|]. split; [exact Gls|]. split; [exact Sk1|split; assumption].
  Qed.

  Lemma sok : forall fu, SOK' fu.
  Proof.
    induction fu as [fu IH] using lt_wf_ind.
    intros s rest fr p base cn d K R I rt e g sg L O sc F w b Os Fd Nd Rn Bs Ns Frs Us Ws w' Hx Fu Ob Nb Op Bn Fh Li Ag.
    destruct fu as [|f].
    { apply stuck_concl. exact (proj1 Li). }
    assert (IHf : SOK' f) by (apply IH; lia).
    assert (LOf : LOK' f) by (apply list_ok', IHf).
    destruct (match s with SCall _ _ _ => true | _ => false end) eqn:Sc.
    2:{ destruct (compound s) eqn:Cs.
      2:{ unfold w', WF in Hx, Fu, Op. rewrite Cs in Hx, Fu, Op.
          apply (@step_concl f s rest fr p base cn d K R I rt e g sg L O sc F w b Os); try assumption.
          destruct s; try discriminate Sc; exact Logic.I. }
      assert (Ks : (exists a a2, s = SIf a a2) \/ (exists l, s = SLoop l) \/ (exists l, s = SBlk l) \/ (exists n l, s = SLab n l)) by (destruct s; try discriminate Cs; eauto 7).
      destruct Ks as [(a & a2 & ->)|[(l & ->)|[(l & ->)|(n & l & ->)]]]; unfold w', WF in Hx, Fu, Op; cbn [compound] in *.
      - (* SIf *)
        assert (Eif : WS Q d (SIf a a2) b F w =
                  (fst (SUB Q d false a2 b (fst (SUB Q d false a b F w)) (snd (SUB Q d false a b F w))),
                   with_alt (Also (fpos w) (fpos (snd (SUB Q d false a b F w)))) (with_alt (Goto (pred (fpos (snd (SUB Q d false a b F w)))) (fpos (snd (SUB Q d false a2 b (fst (SUB Q d false a b F w)) (snd (SUB Q d false a b F w)))))) (snd (SUB Q d false a2 b (fst (SUB Q d false a b F w)) (snd (SUB Q d false a b F w))))))).
        { change (WS Q d (SIf a a2) b F w) with (let '(F1, w1) := SUB Q d false a b F w in
              let '(F2, w2) := SUB Q d false a2 b F1 w1 in (F2, with_alt (Also (fpos w) (fpos w1)) (with_alt (Goto (pred (fpos w1)) (fpos w2)) w2))).
          destruct (SUB Q d false a b F w) as [G1 v1]. cbn [fst snd]. destruct (SUB Q d false a2 b G1 v1). reflexivity. }
        rewrite Eif in *. clear Eif. cbn [with_alt fpos fnblk fnf] in *.
        destruct (@sub_ext _ Q d false a b F w) as [Ea Ta].
        assert (Fa : Fex (dnl a) F (fst (SUB Q d false a b F w))).
        { unfold SUB. cbv zeta. pose proof (wl_fex Q d a (fnblk w) [] F (open_blk (Some b) false (S (fpos w)) w)) as H.
          destruct (WL Q d a (fnblk w) [] F _) as [F2 w2]. cbn [fst snd] in *. exact H. }
        assert (Ca : fcall (fst (SUB Q d false a b F w)) = fcall F + TokenGhost.ncalls Q (SBlk a)).
        { unfold SUB. cbv zeta. destruct (wl_ext Q d a (fnblk w) [] F (open_blk (Some b) false (S (fpos w)) w)) as [[_ H] _].
          destruct (WL Q d a (fnblk w) [] F _) as [F2 w2]. cbn [fst snd] in *. exact H. }
        pose proof (sub_fx d false a b F w) as Xa.
        destruct (SUB Q d false a b F w) as [F1 w1] eqn:Sa. cbn [fst snd] in *.
        destruct (@sub_ext _ Q d false a2 b F1 w1) as [Eb Tb]. pose proof (Fut_alt (Fut_alt Fu)) as FuS.
        pose proof (sub_fx d false a2 b F1 w1) as Xb.
        destruct (body_ok_if Bs) as [Boa Bob]. apply nolet_if in Ns as [Na Nb2].
        rewrite dnums_if in Frs, Us, Fh. destruct (nodup_split _ _ _ Us) as (Ua & Ub & Dj).
        set (H := fpos (snd (SUB Q d false a2 b F1 w1))) in *.
        assert (Pw : fpos w = p) by exact (ws_pos Ws).
        assert (H1 : fpos w1 = p + nposl Q d a + 1) by (rewrite (ext_pos Ea); lia).
        assert (H2 : H = fpos w1 + nposl Q d a2 + 1) by (unfold H; rewrite (ext_pos Eb); lia).
        cbn [uexec usigs] in Ag |- *. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch0; [|apply stuck_concl; exact (proj1 Li)].
        destruct (@choose_run I rt O sc K e g sg 2 (Some c) sg0 Rn Ch0) as [Rn0 G0].
        assert (Sa' : forall v, In v (dnl a) -> ~ In v sc) by (intros v Hv; apply Frs, in_or_app; left; exact Hv).
        assert (Sb' : forall v, In v (dnl a2) -> ~ In v sc) by (intros v Hv; apply Frs, in_or_app; right; exact Hv).
        assert (Fha : Fresh F (dnl a)) by (intros v Hv; apply Fh, in_or_app; left; exact Hv).
        assert (Cg : forall x ns, Concl x ns g sg0 -> Concl x ns g sg).
        { intros x ns [C Co]. split; [exact C|]. intros e2 E. destruct (Co e2 E) as (B1 & B2 & B3 & B4 & B5 & B6). split; [exact B1|]. split; [exact B2|]. split; [congruence|]. split; [exact B4|split; assumption]. }
        destruct (Nat.eqb c 0).
        + rewrite (ulist_go f fr d K (Rule.V R 0)) in Ag |- *. apply Cg.
          match goal with |- context [?go a p base e g sg0 L] => change (go a p base e g sg0 L) with (ugo Q f fr d K a p base e g sg0 L) end.
          pose proof (@block_concl f LOf a false fr (fpos w) base cn d K R I rt e g sg0 L O sc F w b Os (p + pl_ Q d a + 1) ltac:(lia) Rn0 Boa Na Sa' Ua) as B.
          rewrite Pw in B. specialize (B Ws). cbv zeta in B. rewrite Sa in B. cbn [snd] in B.
          match goal with |- Concl ?x _ _ _ => replace x with (blockend (p + pl_ Q d a + 1) fr K e (length (decl e)) (ugo Q f fr d K a p base e g sg0 L));
            [exact (B (fx_trans Xb Hx) (Fut_ext Eb FuS) Ob Nb ltac:(apply (open_sub Op); unfold H, with_alt; cbn [fpos]; unfold H in *; lia) Bn Fha Li Ag)|] end.
          unfold blockend. destruct (ugo Q f fr d K a p base e g sg0 L) as [[[[e1|] sg1] g1] L1]; [|reflexivity].
          destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; reflexivity.
        + rewrite (ulist_go f fr d K (Rule.V R 0)) in Ag |- *. apply Cg.
          destruct Fa as (T1 & T2 & T3 & T4 & T5 & T6).
          assert (Ws1 : WSt F1 fr I rt R (cn + list_sum (map (TokenGhost.ncalls Q) a)) (base + fl_ Q d a) w1 (p + pl_ Q d a + 1)).
          { destruct Ws. constructor; try congruence.
            - rewrite Ca. change (TokenGhost.ncalls Q (SBlk a)) with (list_sum (map (TokenGhost.ncalls Q) a)) || idtac. rewrite ws_call0. f_equal.
              clear. change (TokenGhost.ncalls Q (SBlk a)) with (ncallsl Q a). unfold ncallsl. induction a as [|x r IHr]; [reflexivity|]. cbn [fold_right map list_sum]. rewrite IHr. reflexivity.
            - rewrite (ext_nf Ea). change (nframesl Q d a) with (fl_ Q d a). lia.
            - change (pl_ Q d a) with (nposl Q d a). lia.
            - exact (fx_bnd ws_bnd0 Xa). }
          assert (Bn1 : Born F1 sc (b :: Os)).
          { destruct Bn as [B0 B1]. split; [rewrite T5; exact B0|]. intros v Hv.
            assert (N : ~ In v (dnl a)) by (intro J; exact (Sa' v J Hv)). destruct (T6 v N) as [X Y]. rewrite X, Y. exact (B1 v Hv). }
          assert (Fhb : Fresh F1 (dnl a2)).
          { intros v Hv. assert (N : ~ In v (dnl a)) by (intro J; exact (Dj v J Hv)). destruct (T6 v N) as [X Y]. rewrite X, Y. apply Fh, in_or_app. right. exact Hv. }
          assert (Obc : Forall (fun i => i < fnblk w1) (b :: Os)).
          { eapply Forall_impl; [|exact Ob]. intros i Hi. cbn in Hi. pose proof (ext_nb Ea). lia. }
          match goal with |- context [?go a2 ?p1 ?b1 e g sg0 L] => change (go a2 p1 b1 e g sg0 L) with (ugo Q f fr d K a2 p1 b1 e g sg0 L) end.
          pose proof (@block_concl f LOf a2 false fr (p + pl_ Q d a + 1) (base + fl_ Q d a) (cn + list_sum (map (TokenGhost.ncalls Q) a)) d K R I rt e g sg0 L O sc F1 w1 b Os
                        (p + pl_ Q d a + 1 + pl_ Q d a2 + 1) ltac:(lia) Rn0 Bob Nb2 Sb' Ub Ws1) as B.
          cbv zeta in B.
          match goal with |- Concl ?x _ _ _ => replace x with (blockend (p + pl_ Q d a + 1 + pl_ Q d a2 + 1) fr K e (length (decl e)) (ugo Q f fr d K a2 (p + pl_ Q d a + 1) (base + fl_ Q d a) e g sg0 L));
            [exact (B Hx FuS Obc Nb ltac:(apply (open_sub Op); change (pl_ Q d a) with (nposl Q d a); unfold H, with_alt; cbn [fpos]; unfold H in *; lia) Bn1 Fhb Li Ag)|] end.
          unfold blockend. destruct (ugo Q f fr d K a2 (p + pl_ Q d a + 1) (base + fl_ Q d a) e g sg0 L) as [[[[e1|] sg1] g1] L1]; [|reflexivity].
          destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; reflexivity.
      - (* SLoop *)
        destruct (body_ok_loop Bs) as [Bl Bb]. apply nolet_loop in Ns as Nl0.
        assert (Elp : WS Q d (SLoop l) b F w = (fst (SUB Q d true l b F w), with_alt (Also (fpos w) (fpos (snd (SUB Q d true l b F w)))) (snd (SUB Q d true l b F w)))).
        { change (WS Q d (SLoop l) b F w) with (let '(F1, w1) := SUB Q d true l b F w in (F1, with_alt (Also (fpos w) (fpos w1)) w1)).
          destruct (SUB Q d true l b F w). reflexivity. }
        rewrite Elp in *. cbn [fst snd] in *.
        repeat match goal with
          | X : context [fpos (with_alt ?r ?u)] |- _ => change (fpos (with_alt r u)) with (fpos u) in X
          | |- context [fpos (with_alt ?r ?u)] => change (fpos (with_alt r u)) with (fpos u) end.
        set (H := fpos (snd (SUB Q d true l b F w))) in *.
        destruct (@sub_ext _ Q d true l b F w) as [El _].
        assert (Pw : fpos w = p) by exact (ws_pos Ws).
        assert (HE : H = p + nposl Q d l + 1) by (unfold H; rewrite (ext_pos El); lia).
        cbn [uexec usigs] in Ag |- *. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch0; [|apply stuck_concl; exact (proj1 Li)].
        destruct (@choose_run I rt O sc K e g sg 2 (Some c) sg0 Rn Ch0) as [Rn0 G0].
        destruct (Nat.eqb c 1).
        2:{ split; [exact (proj1 Li)|]. intros e1 E. cbn [fst snd length] in *. injection E as <-. split; [exact Li|]. split; [lia|]. split; [exact G0|]. split; [reflexivity|]. split; [exact (iv_sync (r_inv Rn0))|exact (r_st Rn0)]. }
        destruct (agr_app sn _ _ Ag) as [Ag1 Ag2].
        assert (Fr' : forall v, In v (dnl l) -> ~ In v sc) by (rewrite <- dnums_loop; exact Frs).
        assert (Cu' : NoDup (dnl l)) by (rewrite <- dnums_loop; exact Us).
        assert (Fh' : Fresh F (dnl l)) by (rewrite <- dnums_loop; exact Fh).
        assert (Run1 : Concl (uexec Q f p fr base d K (SBlk l) e g sg0 L) (usigs Q f p fr base cn d K (Rule.V R 0) (SBlk l) e g sg0) g sg0).
        { destruct f as [|f'].
          - apply stuck_concl. exact (proj1 Li).
          - assert (LOf' : LOK' f') by (apply list_ok', IH; lia).
            rewrite usigs_blk in Ag1 |- *. rewrite (@uexec_blk _ Q).
            pose proof (@block_concl f' LOf' l true fr p base cn d K R I rt e g sg0 L O sc F w b Os (p + pl_ Q d l + 1) ltac:(lia) Rn0 Bl Nl0 Fr' Cu' Ws) as B.
            cbv zeta in B. fold H in B. exact (B Hx (Fut_alt Fu) Ob Nb Op Bn Fh' Li Ag1). }
        pose proof (uexec_L f p fr base d K (SBlk l) e g sg0 L []) as UL.
        destruct (uexec Q f p fr base d K (SBlk l) e g sg0 L) as [[[ro sg1] g1] L1] eqn:U.
        destruct (uexec Q f p fr base d K (SBlk l) e g sg0 []) as [[[ro' sg1'] g1'] L1'] eqn:U'.
        cbn [fst] in UL. injection UL as <- <- <-. destruct Run1 as [C1 R1]. cbn [fst snd] in C1, R1.
        destruct ro as [e1|]; [|apply stuck_concl; exact C1].
        destruct (R1 e1 eq_refl) as (A1 & A2 & A3 & A4 & A5 & A6). clear R1.
        destruct (retstop (SBlk l) e1) eqn:Rsl.
        { split; [exact (proj1 A1)|]. intros e2 E. cbn [fst snd] in *. injection E as <-. split; [exact A1|]. split; [rewrite app_nil_r; exact A2|]. split; [congruence|]. split; [exact A4|split; assumption]. }
        assert (Ne1 : ewhy e1 = None) by exact (going _ _ Rsl).
        assert (Frb : forall v, In v (dnums (SBlk l)) -> ~ In v sc) by exact Fr'.
        assert (Cub : NoDup (dnums (SBlk l))) by exact Cu'.
        assert (Nlb : nolet (SBlk l)) by (apply nolet_blk; exact Nl0).
        destruct (@inv_after f p fr base d K (SBlk l) e g sg0 L I rt O sc e1 Rn0 Bb Nlb Frb Cub) as (ds & D1 & _ & D3 & V1).
        { rewrite U. reflexivity. }
        rewrite U in V1. cbn [fst snd] in V1. rewrite (D3 eq_refl) in V1. cbn [names_ map] in V1. rewrite app_nil_r in V1.
        destruct Rn0 as [V Kk Ty Th Id Sst Sne].
        destruct (@run_typed _ Q Po f p fr base d K (SBlk l) e g sg0 L _ _ O e1 Bb Ty Th) as (O1 & Ty1 & Th1).
        { rewrite U. reflexivity. }
        rewrite U in Th1. cbn [fst snd] in Th1.
        assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite A4; exact Kk).
        assert (Rn1 : Run I rt O1 sc K e1 g1 sg1) by (constructor; try assumption; exact (ids_gl A3 Id)).
        set (L2 := note g1 (S p) (Some (S p, p + pl_ Q d l)) ((fr, e1) :: K) L1).
        assert (Li2 : LI W sn sig g1 L2) by (apply LI_lap; [exact A1|exact (run_len (fr,e1) Rn1)|apply (@note_hd g1 e1); [exact (iv_sync (r_inv Rn1))|exact (r_st Rn1)|exact (eret_none _ (r_ne Rn1))|cbn [map snd]; f_equal; exact (r_kok Rn1)]]).
        rewrite <- A2 in Ag2.
        pose proof (IHf (SLoop l) rest fr p base cn d K R I rt e1 g1 sg1 L2 O1 sc F w b Os ltac:(lia) Nd Rn1 Bs) as St.
        assert (Ns' : nolet (SLoop l)) by (apply nolet_loop; exact Nl0).
        specialize (St Ns' Frs Us). cbn [compound] in St. specialize (St Ws). cbv zeta in St. unfold WF in St. cbn [compound] in St.
        rewrite Elp in St. cbn [fst snd] in St. match type of St with context [fpos (with_alt ?r ?u)] => change (fpos (with_alt r u)) with (fpos u) in St end. fold H in St.
        destruct (St Hx Fu Ob Nb Op Bn Fh Li2 Ag2) as [C2 R2]. split; [exact C2|]. intros e2 E.
        destruct (R2 e2 E) as (B1 & B2 & B3 & B4 & B5 & B6). split; [exact B1|]. split; [rewrite B2, A2, length_app; lia|]. split; [congruence|]. split; [congruence|split; assumption].
      - (* SBlk *)
        pose proof (body_ok_blk Bs) as Bl. apply nolet_blk in Ns as Nl0.
        set (H := fpos (snd (WS Q d (SBlk l) b F w))) in *.
        change (WS Q d (SBlk l) b F w) with (SUB Q d false l b F w) in *.
        assert (Pw : fpos w = p) by exact (ws_pos Ws).
        assert (Fr' : forall v, In v (dnl l) -> ~ In v sc) by (rewrite <- dnums_blk; exact Frs).
        assert (Cu' : NoDup (dnl l)) by (rewrite <- dnums_blk; exact Us).
        assert (Fh' : Fresh F (dnl l)) by (rewrite <- dnums_blk; exact Fh).
        rewrite usigs_blk in Ag |- *. rewrite (@uexec_blk _ Q).
        pose proof (@block_concl f LOf l false fr p base cn d K R I rt e g sg L O sc F w b Os (p + pl_ Q d l + 1) ltac:(lia) Rn Bl Nl0 Fr' Cu' Ws) as B.
        cbv zeta in B. fold H in B. exact (B Hx Fu Ob Nb Op Bn Fh' Li Ag).
      - (* SLab *)
        assert (Al : exists al, WS Q d (SLab n l) b F w = (fst (WS Q d (SBlk l) b F w), with_alt al (snd (WS Q d (SBlk l) b F w)))).
        { change (WS Q d (SLab n l) b F w) with
            (let '(F1,w1) := WS Q d (SBlk l) b F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some n) (fpos w1)) w1)).
          destruct (WS Q d (SBlk l) b F w) as [F1 w1].
          eexists. reflexivity. }
        destruct Al as (al & Al). rewrite Al in Hx, Fu, Op. cbn [snd] in Hx, Fu, Op.
        cbn [uexec usigs] in Ag |- *.
        assert (Wsb : WSt F fr I rt R cn base w (if compound (SBlk l) then p else S p)) by exact Ws.
        pose proof (IHf (SBlk l) rest fr p base cn d K R I rt e g sg L O sc F w b Os ltac:(lia) ltac:(intros; discriminate) Rn (body_ok_lab Bs) Ns Frs Us Wsb) as St.
        cbv zeta in St. unfold WF in St. cbn [compound] in St. destruct (St Hx (Fut_alt Fu) Ob Nb Op Bn Fh Li Ag) as [C1 R1].
        destruct (uexec Q f p fr base d K (SBlk l) e g sg L) as [[[[e1|] sg1] g1] L1]; [|apply stuck_concl; exact C1].
        split; [exact C1|]. intros e2 E. cbn [fst snd] in *. injection E as <-.
        destruct (R1 e1 eq_refl) as (A1 & A2 & A3 & A4 & A5 & A6). split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|exact (st_label n A6)]. }
    (* a call *)
    destruct s; try discriminate Sc. rename dsts into cv. rename f0 into gn. cbn [compound] in *. unfold w', WF in Hx, Fu, Op. cbn [compound s_leaf] in Hx, Fu, Op.
    clear Sc Nd w'. assert (Pw : fpos w = S p) by exact (ws_pos Ws).
    destruct (find_fn Q gn) as [callee|] eqn:Fg.
    2:{ cbn [uexec]. rewrite Fg. apply stuck_concl. exact (proj1 Li). }
    destruct (Bs _ (st_self _)) as [Wf0 _]. cbn [wf_stmt] in Wf0. rewrite Fg in Wf0.
    apply andb_prop in Wf0 as [NdR Wf0]. apply andb_prop in Wf0 as [Wf0 _]. apply andb_prop in Wf0 as [Wf0 Ld]. apply andb_prop in Wf0 as [Ln As]. apply Nat.eqb_eq in Ln.
    pose proof Rn as Rn0. destruct Rn0 as [V Kk Ty Th Id Sst Sne].
    set (L0 := note g (S p) None ((fr,e)::K) L).
    assert (Li0 : LI W sn sig g L0) by (apply LI_note0; [exact Li|exact (run_len (fr,e) Rn)|exact (@note_stl g fr e K (S p) None (iv_sync (r_inv Rn)) (r_st Rn) (r_kok Rn))]).
    (* the node stream and the run of the call *)
    assert (Uc : forall L', uexec Q (S f) p fr base d K (SCall cv gn args) e g sg L' =
       (let L1 := note g (S p) None ((fr,e)::K) L' in
        let '(g1, pm) := targs args (params callee) e g sg [] in
        match RunKinds.rdargs args (params callee) e sg with
        | (None, sg1) => ((None, sg1), tstuck (SCall cv gn args) e g sg, L1)
        | (Some ae, sg1) =>
            let e1 := snd ae in
            let '(rs, g2) := gfreshn (length (ret_tys (ret callee))) g1 in
            let gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((e1, frame_of g) :: stk (bks g)) in
            let ne0 := mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti Q callee) (ret callee) in
            match ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 (note gin (S p) None ((S base,ne0)::(fr,e1)::K) L1) with
            | ((None, sg2), g3, L3) => ((None, sg2), mkG (evs g3) (vm g) (vstack g) (nv g3) (rslot g) (bks g3), L3)
            | ((Some ne, sg2), g3, L3) =>
                let g4 := emit g3 (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)) in
                let back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g)) in
                match (_ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
                       match cv with
                       | [] => mret e1
                       | _ :: _ => match eret ne with None => mabort | Some rs_ => recvs e1 cv rs_ end end) sg2 with
                | (Some e3, sg3) =>
                    let g5 := match eret ne with Some vals => recv_evs back e1 rs 0 cv vals | None => back end in
                    let g6 := emit g5 (map (fun c => EEnd (vobj c)) (seq rs (Nat.max 1 (length (ret_tys (ret callee)))))) in
                    ((Some e3, sg3), snapshot e3 sg3 g6, note g6 (p + pl_ Q (pred d) (body callee) + 3) None ((fr,e3)::K) L3)
                | (None, sg3) => ((None, sg3), back, L3) end
            end
        end)).
    { intro L'. cbn [uexec]. rewrite Fg. cbv zeta. destruct (targs args (params callee) e g sg []) as [g1 pm]. reflexivity. }
    assert (Nc : usigs Q (S f) p fr base cn d K (Rule.V R 0) (SCall cv gn args) e g sg =
       (let '(g1, pm) := targs args (params callee) e g sg [] in
        argsigs fr cn args (params callee) e g sg ++
        match RunKinds.rdargs args (params callee) e sg with
        | (None, _) => []
        | (Some ae, sg1) =>
            let e1 := snd ae in
            let '(rs, g2) := gfreshn (length (ret_tys (ret callee))) g1 in
            let gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((e1, frame_of g) :: stk (bks g)) in
            let ne0 := mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti Q callee) (ret callee) in
            let x := ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 [] in
            ulist f (S base) (pred d) ((fr,e1)::K) (Rule.V (HRes fr cn) 0) (body callee) (S p) (S base) 1 ne0 gin sg1 ++
            match fst (fst (fst x)) with
            | Some ne => match eret ne with Some vals => rsigs fr e1 0 cv vals | None => [] end
            | None => [] end
        end)).
    { cbn [usigs]. rewrite Fg. cbv zeta. destruct (targs args (params callee) e g sg []) as [g1 pm]. f_equal.
      change (RunKinds.rdargs args (params callee) e sg) with
        ((fix rdargs (l : list nat) (ps : list (nat * ty)) (e2 : env) {struct l} : M (list val * env) :=
            match l with
            | [] => mret ([], e2)
            | a :: r => xe <- rdt e2 a (tkind (option_map snd (hd_error ps)));; yr <- rdargs r (tl ps) (snd xe);; mret (fst xe :: fst yr, snd yr)
            end) args (params callee) e sg).
      match goal with |- match ?m with _ => _ end = _ => destruct m as [[ae|] sg1] end; [|reflexivity].
      destruct (gfreshn (length (ret_tys (ret callee))) g1) as [rs g2].
      match goal with |- context [note] => idtac | |- _ => idtac end.
      rewrite (goc_eq f (S base) (pred d) ((fr, snd ae) :: K) (Rule.V (HRes fr cn) 0) (body callee) (S p) (S base) 1) with (L := []).
      cbn [fst snd]. reflexivity. }
    rewrite Nc in Ag |- *. rewrite !Uc. clear Nc. cbv zeta.
    fold L0.
    pose proof (@Qnd _ _ Fg) as Np. pose proof (@Qst _ _ Fg) as Sta. pose proof (@Po _ _ Fg) as Fo.
    destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Tg.
    destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] sg1] eqn:Ra.
    2:{ apply stuck_concl. destruct (@reach_tstuck (SCall cv gn args) e g sg (sync_even (iv_sync V))) as (l & A & _).
        eapply chain_grows; [exact (ex_intro _ l A)|exact (proj1 Li0)]. }
    destruct (@targs_spec args (params callee) e g sg [] ae sg1 Ra Np (NoDup_nil _) (iv_sync V))
      as (Tr & Tv & Trs & Tk & Tn & Tnd & Tp & _ & Th2 & Tf).
    rewrite Tg in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf. cbn [fst snd] in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf.
    destruct (rdargs_typed Ln As Ty Th Ra) as (Ty1 & Hs1 & Pv).
    destruct (@args_env _ O _ _ args (params callee) e sg ae sg1 Ln As Ty Th Ra) as (M1 & _).
    pose proof (@bnd_rdargs args (params callee) e sg ae sg1 Ra) as B1.
    set (e1 := snd ae) in *.
    unfold gfreshn. cbv zeta.
    set (nb := Nat.max 1 (length (ret_tys (ret callee)))).
    set (rs := nv g1).
    match goal with |- context [set_stk ?a ?k] => set (gin := set_stk a k) end.
    set (nv0 := bind_params (combine (params callee) (fst ae)) []).
    set (ne0 := mkEnv nv0 [] [] None (frame_ti Q callee) (ret callee)).
    set (pns := map fst (params callee)).
    (* the walk of the call *)
    destruct d as [|d']; [lia|]. cbn [pred].
    set (WW := snd (call_u Q no_dtor (S d') F w cv gn args b)) in *.
    set (xs := map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) (combine (params callee) args))).
    set (wn := if nodup_b xs then w else with_bad w).
    set (wa := fold_left (astep F (fcall F) (fpos w) b) (combine (params callee) args) wn).
    set (R' := HRes (ffid F) (fcall F)).
    set (i := fnblk wa).
    set (G0 := new_fr Q callee (S (fnf w)) (Some R') (gn :: fstack F) (i, pred (S p))).
    assert (Shape : exists G wb wb' G' wc,
      declare_params Q callee i G0 (open_blk (Some b) false (S p) (new_frame wa)) = (G, wb) /\
      WL Q d' (body callee) i (map fst (params callee)) G wb' = (G', wc) /\
      WalkCounters.ext 0 0 wb wb' /\ Fx wa wb' /\ Fx wc WW /\
      fpos wa = S p /\ fnf wa = fnf w /\ fpos wb = S p /\ fnf wb = S (fnf w) /\ bs (blook wb i) = S p /\ i < fnblk wb /\ fnblk w <= i /\
      WalkCounters.ext 1 0 (with_alt (Catch i (ffid G') None (S (fpos wc))) (close_blk i wc)) WW).
    { assert (En : WalkCounters.ext 0 0 w wn) by (unfold wn; destruct (nodup_b xs); [apply WalkCounters.ext_refl|apply e_bad]).
      assert (Ea : WalkCounters.ext 0 0 w wa).
      { eapply ext0; [exact En|]. unfold wa. apply e_fold. intros u [[p0 pt] a0]. unfold astep.
        eapply ext0; [apply e_moveread|]. eapply ext0; [apply e_C|apply e_put]. }
      assert (Pa : fpos wa = S p) by (rewrite (ext_pos Ea); lia).
      assert (Na : fnf wa = fnf w) by (rewrite (ext_nf Ea); lia).
      destruct (declare_params Q callee i G0 (open_blk (Some b) false (S p) (new_frame wa))) as [G w4] eqn:Dp.
      set (ff := fun (w9:facts) (p0:nat*ty) => match alook_ (map (fun pa => (fst (fst pa), HArg (ffid F) (fcall F) (fst (fst pa))))
                                                (filter (fun pa => holder_ (snd (fst pa))) (combine (params callee) args))) (fst p0) with
                             | Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p0))) w9 | None => w9 end).
      set (w5 := fold_left ff (params callee) w4).
      destruct (WL Q d' (body callee) i (map fst (params callee)) G w5) as [G' wc] eqn:Wq.
      set (w7 := with_alt (Catch i (ffid G') None (S (fpos wc))) (close_blk i wc)).
      assert (Call : call_u Q no_dtor (S d') F w cv gn args b =
        fold_left (recv_one R') cv (fr_call F, with_C (mkC R' (fpos w) (inr (Some (fpos (tickw w7)))) None) (tickw w7))).
      { change (call_u Q no_dtor (S d')) with (call_s Q no_dtor st_never (S d')). cbn [call_s]. rewrite Fg. cbv zeta.
        change (st_never gn (fstack F)) with false. cbv iota.
        match goal with |- context [new_frame ?u] => replace u with wa by
          (unfold wa, wn, xs; reflexivity) end.
        change (fnblk (new_frame wa)) with i. change (fpos (new_frame wa)) with (fpos wa).
        change (fnf (open_blk (Some b) false (fpos wa) (new_frame wa))) with (S (fnf wa)).
        change (fpos (open_blk (Some b) false (fpos wa) (new_frame wa))) with (fpos wa).
        rewrite Pa, Na. fold R'. fold G0. rewrite Dp.
        change (fold_left _ (params callee) w4) with w5.
        change (walk_body Q no_dtor (call_s Q no_dtor st_never d') (body callee) i (map fst (params callee)) G w5)
          with (WL Q d' (body callee) i (map fst (params callee)) G w5). rewrite Wq. reflexivity. }
      exists G, w4, w5, G', wc.
      pose proof (e_params Q callee i G0 (open_blk (Some b) false (S p) (new_frame wa))) as [_ E4]. rewrite Dp in E4. cbn [snd] in E4.
      assert (E5 : WalkCounters.ext 0 0 w4 w5).
      { unfold w5, ff. apply e_fold. intros u0 q0. match goal with |- context [alook_ ?a0 ?k] => destruct (alook_ a0 k) end; [apply e_E|apply WalkCounters.ext_refl]. }
      assert (X45 : Fx wa w5).
      { eapply fx_trans; [|eapply fx_trans].
        - eapply fx_trans; [apply fx_frame|apply (fx_open (new_frame wa) (Some b) false (S p))].
        - pose proof (fx_params Q callee i G0 (open_blk (Some b) false (S p) (new_frame wa))) as Z. rewrite Dp in Z. exact Z.
        - unfold w5, ff. apply fx_fold. intros w0 p0. destruct (alook_ _ _); [apply fx_E|apply fx_refl]. }
      assert (After : WalkCounters.ext 1 0 w7 WW /\ Fx w7 WW).
      { unfold WW. rewrite Call. cbv zeta.
        match goal with |- context [fold_left (recv_one R') cv (fr_call F, ?u)] => set (w8 := u) end.
        assert (R8 : WalkCounters.ext 0 0 w8 (snd (fold_left (recv_one R') cv (fr_call F, w8)))) by exact (recvs_ext R' cv (fr_call F, w8)).
        assert (X8 : Fx w8 (snd (fold_left (recv_one R') cv (fr_call F, w8)))).
        { apply (recvs_inv (fun Y => Fx w8 (snd Y)) R'); [|apply fx_refl]. intros [F0 u0] x K0. unfold recv_one.
          pose proof (fx_define F0 u0 x) as D1. destruct (s1_define F0 u0 x) as [F1 w1]. cbn [snd] in *. eapply fx_trans; [exact K0|]. eapply fx_trans; [exact D1|apply fx_E]. }
        split.
        - eapply WalkCounters.ext_trans; [apply e_tick|eapply ext0; [apply e_C|exact R8]|reflexivity|reflexivity].
        - eapply fx_trans; [apply fx_tick|]. eapply fx_trans; [apply fx_C|exact X8]. }
      destruct After as [E7 X7].
      split; [reflexivity|]. split; [exact Wq|]. split; [exact E5|]. split; [exact X45|].
      split.
      { eapply fx_trans; [apply fx_close|]. eapply fx_trans; [apply fx_alt|exact X7]. }
      split; [exact Pa|]. split; [exact Na|].
      split; [rewrite (ext_pos E4); cbn [open_blk new_frame fpos]; lia|].
      split; [rewrite (ext_nf E4); cbn [open_blk new_frame fnf]; lia|].
      split.
      { rewrite (ext_B E4) by (cbn; unfold i; lia). unfold i, blook, alook_. cbn [open_blk new_frame fblk fnblk find fst snd]. rewrite Nat.eqb_refl. reflexivity. }
      split; [pose proof (ext_nb E4) as Z; cbn in Z; unfold i; lia|].
      split; [unfold i; pose proof (ext_nb Ea); lia|exact E7]. }
    destruct Shape as (G & wb & wb' & G' & wc & Dp & Wq & E5 & X45 & Xc & Pa & Na & Pb & Nfb & Bsb' & Ib & Iw & E7).
    pose proof (wl_ext Q d' (body callee) i (map fst (params callee)) G wb') as [_ E6]. rewrite Wq in E6. cbn [snd] in E6.
    assert (Pb' : fpos wb' = S p) by (rewrite (ext_pos E5); lia).
    set (w3' := with_alt (Catch i (ffid G') None (S (fpos wc))) wc).
    assert (E3 : WalkCounters.ext 0 0 wc w3') by apply WalkCounters.e_alt.
    assert (Pc : fpos wc = S p + nposl Q d' (body callee)) by (rewrite (ext_pos E6); lia).
    assert (HW : fpos WW = S (S (fpos wc))).
    { rewrite (ext_pos E7). cbn [with_alt close_blk fpos]. lia. }
    assert (Fu7 : Fut (b :: Os) (close_blk i w3') W) by exact (Fut_ext E7 Fu).
    assert (Ni : ~ In i (b :: Os)).
    { intro J. rewrite Forall_forall in Ob. specialize (Ob i J). lia. }
    assert (Ic : i < fnblk w3') by (pose proof (ext_nb E5); pose proof (ext_nb E6); pose proof (ext_nb E3); lia).
    destruct (@Fut_close (b :: Os) i w3' W Ic Ni Fu7) as (Fu3 & Be3 & Bs3).
    assert (Fuc : Fut (i :: b :: Os) wc W) by exact (Fut_ext E3 Fu3).
    assert (Bei : be (blook W i) = fpos wc) by (rewrite Be3, (ext_pos E3); lia).
    assert (Bsi : bs (blook W i) = S p).
    { rewrite Bs3, (ext_B E3), (ext_B E6), (ext_B E5); try assumption; pose proof (ext_nb E5); pose proof (ext_nb E6); lia. }
    assert (Xcw : Fx wc W) by exact (fx_trans Xc Hx).
    assert (Xb' : Fx wb' wc).
    { pose proof (@body_fx _ Q (call_u Q no_dtor d') (@call_fx _ Q st_never d') (body callee) i (map fst (params callee)) G wb') as Z.
      change (walk_list Q no_dtor (call_u Q no_dtor d') (walk_s Q no_dtor (call_u Q no_dtor d')) (body callee) i (map fst (params callee)) G wb')
        with (WL Q d' (body callee) i (map fst (params callee)) G wb') in Z. rewrite Wq in Z. exact Z. }
    assert (Xaw : Fx wa W) by exact (fx_trans X45 (fx_trans Xb' Xcw)).
    assert (Bwn : Bnd wn).
    { unfold wn. destruct (nodup_b xs); [exact (ws_bnd Ws)|]. exact (fx_bnd (ws_bnd Ws) (fx_bad w)). }
    assert (Pwn : fpos wn = S p) by (unfold wn; destruct (nodup_b xs); exact Pw).
    (* the arguments *)
    destruct (agr_app sn _ _ Ag) as [Aga Agr].
    unfold gfreshn in Agr; cbn [pred] in Agr; cbv zeta in Agr; fold nb in Agr; fold e1 in Agr; fold rs in Agr; fold nv0 in Agr; fold ne0 in Agr; fold gin in Agr.
    assert (BornA : forall a0, In a0 sc -> forall w0, BornOk W (S p) (Some (born_var F w0 a0))).
    { intros a0 Ha w0. apply (@born_in W F sc (b :: Os) (S p) (S p) (S p) a0 Bn); [|lia|exact Ha].
      apply (open_sub Op); [apply le_n|]. change (snd (call_u Q no_dtor (S d') F w cv gn args b)) with WW. lia. }
    assert (Jarg : exists l, adds g gin l /\ Just W (2 * (2 + sn)) sn (S p) ((S base,ne0)::(fr,e1)::K) (vm gin :: vks gin) sig (nt g) (nacc wn) l
                   /\ ntok l = length (argsigs fr cn args (params callee) e g sg)).
    { pose proof (@args_just _ W sn (S p) ((S base,ne0)::(fr,e1)::K) (vm gin :: vks gin) sig F (fcall F) b e1 (vm g) I rt O sc g e) as A.
      assert (InC : In ((ffid F, e1), vm g) (combine ((S base,ne0)::(fr,e1)::K) (vm gin :: vks gin))).
      { rewrite (ws_fid Ws). right. left. reflexivity. }
      specialize (A InC V eq_refl (ws_ty Ws) BornA args (params callee) e g sg [] wn Ty (fun v H => H) eq_refl As Bwn Pwn).
      assert (X0 : Fx (fold_left (astep F (fcall F) (S p) b) (combine (params callee) args) wn) W).
      { rewrite <- Pw. exact Xaw. }
      specialize (A X0). rewrite (ws_call Ws), (ws_fid Ws) in A. destruct (A Aga) as (l & A1 & J & Nl).
      rewrite Tg in A1. exists l. split; [exact A1|]. split; [exact J|exact Nl]. }
    destruct Jarg as (la & Aa & Ja & Nla).
    assert (Rgin : Reach g gin) by (eapply reach_trans; [exact Tr|apply reach_same; reflexivity]).
    assert (Ngin : nv gin = nb + nv g1) by reflexivity.
    assert (Nb1 : 1 <= nb) by (unfold nb; lia).
    assert (Kgin : stk (bks gin) = (e1, frame_of g) :: stk (bks g)) by reflexivity.
    assert (Ntin : nt gin = nt g + length (argsigs fr cn args (params callee) e g sg)) by (rewrite (nt_adds Aa), Nla; reflexivity).
    set (L2 := note gin (S p) None ((S base,ne0)::(fr,e1)::K) L0).
    destruct (@targs_temp (vmv g) (nv g) _ _ _ _ _ _ _ _ Tg (le_n _) (bd_of V Ty)) as (lt_ & Elt & Nlt & Flt & Mlt & _).
    assert (Low0 : forall c, In c (RecordLog.gcells g) -> c < nv g) by exact (cells_low V).
    assert (Cin : forall c, In c (RecordLog.gcells gin) -> In c (map snd pm) \/ In c (RecordLog.gcells g)).
    { intros c Icc. unfold RecordLog.gcells, RecordLog.cv, RecordLog.vks in Icc |- *. rewrite Kgin in Icc. cbn [map flat_map snd frame_of f_vm] in Icc |- *.
      apply in_app_or in Icc as [Icc|Icc]; [left; exact Icc|right; exact Icc]. }
    assert (Cup : forall c, In c (vmv g) -> In c (RecordLog.gcells gin)).
    { intros c Icc. unfold RecordLog.gcells, RecordLog.cv, RecordLog.vks. rewrite Kgin. cbn [map flat_map snd frame_of f_vm]. apply in_or_app. right. apply in_or_app. left. exact Icc. }
    assert (Tpa : forall l0, adds g gin l0 -> TP g gin l0).
    { intros l0 A0. assert (El : l0 = lt_).
      { unfold adds in A0. change (evs gin) with (evs g1) in A0. rewrite Elt in A0. apply app_inv_tail in A0.
        apply (f_equal (@rev event)) in A0. rewrite !rev_involutive in A0. symmetry. exact A0. }
      rewrite El. split; [|split].
      - split; [rewrite Ngin; lia|]. intros c Icc. rewrite Ngin. destruct (Cin c Icc) as [J|J].
        + apply in_map_iff in J as ((u,c') & Ec & J). cbn [snd] in Ec. subst c'. apply (@alook_In_nd _ pm u c Tnd) in J.
          destruct (Tp u c J) as [A0'|[A0' _]]; [discriminate A0'|]. split; [lia|right; lia].
        + pose proof (Low0 c J). split; [lia|left; exact J].
      - intros x c Ix Hm. rewrite Forall_forall in Flt. destruct (Flt x Ix c Hm) as [Lt B]. rewrite Ngin. split; [lia|].
        destruct B as [B|B]; [left; exact (Cup c B)|right; left; exact B].
      - apply (@NM_incl (vmv g)); [exact Cup|exact (mkv_NM Mlt)]. }
    (* the frame of the callee *)
    destruct (@bind_spec (combine (params callee) (fst ae)) [] (NoDup_nil _)) as (Bndk & Bkeys). fold nv0 in Bndk, Bkeys.
    assert (Comb : forall (ps:list (nat*ty)) (vs:list val) u, In u (map pname (combine ps vs)) -> In u (map fst ps)).
    { induction ps as [|x ps IHps]; intros vs u H; [destruct H|]. destruct vs as [|v0 vs]; [destruct H|]. destruct H as [<-|H]; [left; reflexivity|right; eauto]. }
    assert (Bin : forall u, bnd ne0 u -> In u (map pname (combine (params callee) (fst ae)))).
    { intros u H. destruct (Bkeys u H) as [I0|I0]; [exact I0|destruct I0; reflexivity]. }
    assert (Fin : forall u, in_force ne0 u = true -> bnd ne0 u).
    { intros u H. unfold in_force, in_decl in H. change (decl ne0) with (@nil dent) in H. change (ev ne0) with nv0 in H. change (eo ne0) with (@nil (nat*nat)) in H.
      cbn [existsb alook orb] in H. unfold bnd. change (ev ne0) with nv0. destruct (alook nv0 u); [discriminate|discriminate H]. }
    assert (Vc : Inv (infer Q callee) pns gin ne0).
    { constructor.
      - exact (reach_trans (iv_sync V) Rgin).
      - split; [exact Bndk|constructor].
      - exact Tnd.
      - intros u c H. change (vm gin) with pm in H. destruct (Tp u c H) as [A|[A _]]; [discriminate A|]. lia.
      - intros u H _. change (vm gin) with pm. pose proof (Th2 u (Bin u (Fin u H))) as N.
        destruct (alook pm u); [eauto|congruence].
      - intros u c H. change (vm gin) with pm in H. destruct (Tp u c H) as [A|[_ A]]; [discriminate A|exact A].
      - intros u H. exact (Comb _ _ _ (Bin u (Fin u H))).
      - reflexivity.
      - intros u H. exfalso. apply H. reflexivity.
      - intros x u c Ix Ix2. rewrite Kgin in Ix. destruct Ix as [<-|Ix].
        + cbn [snd f_vm frame_of] in Ix2. pose proof (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) Ix2)). lia.
        + pose proof (iv_deep V _ _ _ Ix Ix2). lia.
      - intros o Od Fi. change (GT gin) with (GT g1) in Fi. destruct (Tf o Od Fi) as [F0|(u & c & -> & A & B)].
        + right. destruct (iv_cov V Od F0) as [(v0 & c & Q0 & A & B)|[(x & Ix & H)|H]].
          * left. exists (e1, frame_of g). split; [rewrite Kgin; left; reflexivity|]. exists v0, c.
            split; [exact Q0|]. split; [exact A|exact (B1 v0 B)].
          * left. exists x. split; [rewrite Kgin; right; exact Ix|exact H].
          * right. rewrite (rslots_split gin ne0), map_app. apply in_or_app. right. unfold susp. rewrite Kgin. cbn [flat_map fst snd frame_of f_rslot].
            rewrite (@sblock_ert _ e e1 (rslot g) (@TypedStmts.ert_rdargs _ _ _ _ _ _ Ra)). fold (susp g). rewrite <- rslots_split. exact H.
        + left. exists u, c. split; [reflexivity|]. split; [exact A|]. unfold bnd. change (ev ne0) with nv0.
          assert (GG : forall l (acc:list (nat*val)), In u (map pname l) \/ alook acc u <> None -> alook (bind_params l acc) u <> None).
          { unfold bind_params. induction l as [|pv l IHl]; intros acc H; [destruct H as [[]|H]; exact H|].
            cbn [fold_left]. apply IHl. destruct H as [[H|H]|H].
            - right. rewrite Resolve.alook_aset. unfold pname in H. rewrite H, Nat.eqb_refl. discriminate.
            - left. exact H.
            - right. rewrite Resolve.alook_aset. destruct (Nat.eqb (fst (fst pv)) u); [discriminate|exact H]. }
          unfold nv0. apply GG. left. exact B.
      - change (GT gin) with (GT g1). pose proof (@targs_own args (params callee) e g sg [] ae sg1 Ra (iv_sync V) (iv_own V)) as Z. rewrite Tg in Z. exact Z. }
    assert (Kkc : Kok ((fr,e1)::K) gin) by (unfold Kok; rewrite Kgin; cbn [map snd fst]; f_equal; exact Kk).
    assert (Tyc : TyE O (infer Q callee) (ret callee) ne0) by exact (callee_typed Fo Fg Pv).
    assert (Thc : TyH O sg1) by exact (TyH_hsame Hs1 Th).
    assert (Boc : Forall (body_ok Q (infer Q callee) (ret callee)) (body callee)) by (apply Forall_forall; exact (fo_body Fo)).
    assert (Frc : forall u, In u (dnl (body callee)) -> ~ In u pns).
    { intros u H I0. exact (st_disj Sta u I0 H). }
    assert (Gls1 : gl sg1 = gl sg) by exact (gl_hsame Hs1).
    assert (Rnc : Run (infer Q callee) (ret callee) O pns ((fr,e1)::K) ne0 gin sg1).
    { constructor; try assumption; [exact (ids_gl Gls1 Id)| |reflexivity].
      refine (@st_in _ _ _ g e g1 pm ne0 (bks g1) V Sst (eret_none _ Sne) Tr Trs Tk Tn eq_refl _ Tnd _ lt_ Elt Mlt e1 (@TypedStmts.ert_rdargs _ _ _ _ _ _ Ra)).
      - intros u c H. destruct (Tp u c H) as [A|[A _]]; [discriminate A|exact A].
      - intros o Od Fi. destruct (Tf o Od Fi) as [F0|(u & c & A & B & _)]; [left; exact F0|right; exists u, c; split; assumption]. }
    assert (Li2 : LI W sn sig gin L2).
    { apply LI_note with (g := g); [exact Li0| | | | |].
      - cbn [length]. rewrite Kgin. cbn [length]. pose proof (run_len (fr,e1) Rn) as Z. cbn [length] in Z. rewrite Z. reflexivity.
      - exists la. split; [exact Aa|]. exact (just_weaken _ _ _ _ _ _ _ _ _ (Nat.le_0_l _) Ja).       - intros ? _. right. apply (@note_hd g e); [exact (iv_sync V)|exact Sst|exact (eret_none _ Sne)|]. cbn [map snd]. f_equal. exact Kk.
      - exact Tpa.
      - exact (@note_stl gin (S base) ne0 ((fr,e1)::K) (S p) None (iv_sync (r_inv Rnc)) (r_st Rnc) (r_kok Rnc)). }
    pose proof (params_frame Q callee i G0 (open_blk (Some b) false (S p) (new_frame wa))) as Pf. rewrite Dp in Pf. cbn [fst] in Pf.
    destruct Pf as (Pfo & Pfd & PfR & Pfc & Pfv & Pfn).
    assert (TG : sameT G0 G).
    { pose proof (@sameT_params _ Q callee i G0 (open_blk (Some b) false (S p) (new_frame wa))) as Z. rewrite Dp in Z. exact Z. }
    assert (Gid : ffid G = S base) by (rewrite (proj1 TG); unfold G0, new_fr; cbn [ffid]; rewrite (ws_nf Ws); reflexivity).
    assert (Wsc : WSt G (S base) (infer Q callee) (ret callee) (HRes (ffid F) (fcall F)) 1 (S base) wb' (S p)).
    { constructor.
      - exact Gid.
      - rewrite (proj1 (proj2 TG)). reflexivity.
      - rewrite (proj2 (proj2 TG)). reflexivity.
      - rewrite PfR. reflexivity.
      - rewrite Pfc. reflexivity.
      - rewrite (ext_nf E5), Nfb, (ws_nf Ws). lia.
      - exact Pb'.
      - exact (fx_bnd (fx_bnd Bwn (fx_args _ _ _ _ _ _)) X45). }
    assert (Ob0 : Forall (fun j => j < fnblk wb') (i :: b :: Os)).
    { constructor; [pose proof (ext_nb E5); lia|]. eapply Forall_impl; [|exact Ob]. intros j Hj. cbn in Hj. pose proof (ext_nb E5). lia. }
    assert (Nb0 : NoDup (i :: b :: Os)) by (constructor; assumption).
    assert (Op0 : Open W (i :: b :: Os) (S (S p)) (fpos wc)).
    { intros j [<-|Hj]; [rewrite Bsi, Bei; lia|]. destruct (Op j Hj) as [O1 O2]. change (snd (call_u Q no_dtor (S d') F w cv gn args b)) with WW in O2. lia. }
    assert (Bn0 : Born G pns (i :: b :: Os)).
    { split.
      - rewrite Pfd. left. reflexivity.
      - intros v Hv. split.
        + intros x Hz. destruct (Pfv v x Hz) as [Hz0|[Hz0 _]]; [discriminate Hz0|]. left. symmetry. exact Hz0.
        + intros x Hz. rewrite Pfo in Hz. discriminate Hz. }
    assert (Fh0 : Fresh G (dnl (body callee))).
    { intros v Hv. split.
      - rewrite Pfn; [reflexivity|]. intro J. exact (Frc v Hv J).
      - rewrite Pfo. reflexivity. }
    destruct (agr_app sn _ _ Agr) as [Agb Agt]. rewrite <- Ntin in Agb, Agt.
    rewrite (ws_fid Ws), (ws_call Ws) in Wsc.
    assert (Fd' : f <= d') by lia.
    pose proof (@LOf (body callee) (S base) (S p) (S base) 1 d' ((fr,e1)::K) (HRes fr cn) (infer Q callee) (ret callee) ne0 gin sg1 L2 O pns G wb' i (b :: Os) (map fst (params callee))
                  Fd' Rnc Boc (st_nolet Sta) Frc (st_nd Sta) Wsc) as LL.
    cbv zeta in LL. rewrite Wq in LL. cbn [snd] in LL.
    specialize (LL Xcw Fuc Ob0 Nb0 Op0 Bn0 Fh0 Li2 Agb).
    rewrite (ugo_L f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 [] L2) in Agt |- *.
    destruct (ugo Q f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 L2) as [[[ro sg2] g3] L3] eqn:Ug.
    cbn [fst snd] in Agt |- *. destruct LL as [C3 R3]. cbn [fst snd] in C3, R3.
    destruct ro as [ne|]; [|apply stuck_concl; exact C3].
    destruct (R3 ne eq_refl) as (A1 & A2 & A3 & A4 & Ar & Ast). clear R3.
    set (ends := map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)).
    set (g4 := emit g3 ends).
    set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))).
    assert (Sil : Forall silent ends).
    { apply Forall_app. split; apply Forall_forall; intros x Hx0; apply in_map_iff in Hx0 as (z & <- & _); apply ends_silent. }
    assert (Ab : adds g3 back ends) by reflexivity.
    match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] eqn:Fin3 end.
    2:{ apply stuck_concl. eapply chain_grows; [exact (ex_intro _ ends Ab)|exact C3]. }
    set (g5 := match eret ne with Some vals => recv_evs back e1 rs 0 cv vals | None => back end).
    set (ends2 := map (fun c => EEnd (vobj c)) (seq rs nb)).
    set (g6 := emit g5 ends2).
    set (pr := p + pl_ Q d' (body callee) + 3).
    (* the receivers *)
    assert (Fin4 : exists u0 s3, mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt sg2 = (Some u0, s3) /\
              match cv with [] => Some e1 = Some e3 /\ s3 = sg3 | _ :: _ => exists vals, eret ne = Some vals /\ recvs e1 cv vals s3 = (Some e3, sg3) end).
    { unfold mbind at 1 in Fin3. match type of Fin3 with context [mfold ?fn ?l tt sg2] => destruct (mfold fn l tt sg2) as [[u0|] s3] eqn:Kl; [|discriminate Fin3] end.
      exists u0, s3. split; [reflexivity|]. destruct cv as [|vv cr].
      - unfold mret in Fin3. injection Fin3 as <- <-. auto.
      - destruct (eret ne) as [vals|]; [exists vals; auto|discriminate Fin3]. }
    destruct Fin4 as (u0 & s3 & Kl & Fin4).
    assert (Rcv : forall vals, cv <> [] -> eret ne = Some vals -> recvs e1 cv vals s3 = (Some e3, sg3)).
    { intros vals Cn Ev. destruct cv as [|vv cr]; [congruence|]. destruct Fin4 as (v2 & E2 & H). congruence. }
    assert (Gl3 : gl sg3 = gl sg2).
    { pose proof (gl_csub (@kill_all_csub _ _ _ _ Kl)) as Z. rewrite <- Z.
      destruct cv as [|vv cr]; [destruct Fin4 as [_ <-]; reflexivity|]. destruct Fin4 as (vals & _ & Rc).
      destruct (@CellNames.recvs_keep _ _ _ _ _ _ Rc) as (_ & _ & ->) || (pose proof (recvs_keep (vv::cr) vals e1) as Q9; destruct (Q9 _ _ _ Rc) as (_ & _ & ->)).
      reflexivity. }
    assert (Te3 : ert e3 = ert e).
    { assert (T1 : ert e1 = ert e) by exact (@TypedStmts.ert_rdargs _ _ _ _ _ _ Ra). rewrite <- T1.
      destruct cv as [|vv cr]; [destruct Fin4 as [[= ->] _]; reflexivity|]. destruct Fin4 as (vals & _ & Rc). exact (@TypedStmts.ert_recvs _ _ _ _ _ _ Rc). }
    assert (Below : below (nv g) (vm g :: vks g)) by exact (@run_below _ I sc g e V).
    assert (Nrs : nv g <= rs) by exact Tn.
    assert (Bv : forall vv vals, eret ne = Some vals -> (in_force e1 vv = true /\ In vv cv) -> forall r, In r (rslots g e) -> vc back vv <> r).
    { intros vv vals _ [F1 Iv] r Ir. pose proof (LifetimeCover.m_force M1 _ F1) as F0.
      assert (No : alook (eo e) vv = None).
      { destruct (alook (eo e) vv) eqn:Eo; [|reflexivity]. exfalso. apply (@def_typed _ Q I rt _ vv Bs Iv). apply (iv_objs V). congruence. }
      destruct (iv_has V _ F0 No) as (c & Hc). unfold vc. change (vm back) with (vm g). rewrite Hc.
      intro X. exact (rs_vm (st_rs Sst) _ _ _ Ir (alook_In _ _ Hc) X). }
    assert (R5 : exists lm, adds back g5 lm /\ Forall (free (2 * (2 + sn)) (vm g :: vks g)) lm /\ vm g5 = vm g /\ stk (bks g5) = stk (bks g)
                 /\ vstack g5 = vstack g /\ rslot g5 = rslot g /\ nv g5 = nv g3
                 /\ (forall x r, In x lm -> In r (rslots g e) -> ~ In (vobj r) (bare_dst x))
                 /\ (forall x c, In x lm -> hotc x c \/ mkc x c -> rs <= c < rs + nb) /\ (forall V0, NM V0 lm)
                 /\ ntok lm = length (match eret ne with Some vals => rsigs (ffid F) e1 0 cv vals | None => [] end)).
    { assert (P0 : exists lm, adds back back lm /\ Forall (free (2 * (2 + sn)) (vm g :: vks g)) lm /\ vm back = vm g /\ stk (bks back) = stk (bks g)
                 /\ vstack back = vstack g /\ rslot back = rslot g /\ nv back = nv g3
                 /\ (forall x r, In x lm -> In r (rslots g e) -> ~ In (vobj r) (bare_dst x))
                 /\ (forall x c, In x lm -> hotc x c \/ mkc x c -> rs <= c < rs + nb) /\ (forall V0, NM V0 lm) /\ ntok lm = 0).
      { exists []. split; [apply adds_refl|]. split; [constructor|]. do 5 (split; [reflexivity|]). split; [intros x r []|]. split; [intros x c []|].
        split; [intros V0 l1 e9 l2 e8 l3 c E; destruct l1; discriminate E|reflexivity]. }
      unfold g5. destruct (eret ne) as [vals|] eqn:Ev; [|exact P0].
      assert (Forc : forall j x, nth_error cv j = Some x -> nth_error vals j <> None -> in_force e1 x = true /\ In x cv).
      { intros j x N1 N2. split; [|exact (nth_error_In _ _ N1)].
        assert (Cn : cv <> []) by (intro E0; rewrite E0 in N1; destruct j; discriminate N1). specialize (Rcv _ Cn eq_refl).
        assert (InF : forall (xs:list nat) (vs:list val) (e0:env) (s0:Sem.st) j y, recvs e0 xs vs s0 = (Some e3, sg3) ->
                  nth_error xs j = Some y -> nth_error vs j <> None -> in_force e0 y = true).
        { clear. induction xs as [|a r IHx]; intros vs e0 s0 j y Rc M1 M2; [destruct j; discriminate M1|].
          destruct vs as [|v vs]; [destruct j; exfalso; apply M2; reflexivity|]. cbn [recvs] in Rc. unfold mbind in Rc.
          destruct (define e0 a v s0) as [[e2|] s2] eqn:Df; [|discriminate Rc]. destruct j as [|j]; cbn [nth_error] in M1, M2.
          - injection M1 as <-. unfold define in Df. destruct (in_force e0 a); [reflexivity|discriminate Df].
          - destruct (@define_mod _ _ _ _ _ _ Df) as [Md _]. exact (LifetimeCover.m_force Md _ (IHx _ _ _ _ _ Rc M1 M2)). }
        exact (InF _ _ _ _ _ _ Rcv N1 N2). }
      assert (Len : length cv <= nb).
      { apply Nat.leb_le in Ld || apply Nat.eqb_eq in Ld. unfold nb. lia. }
      assert (Loop : forall xl ri vs g9, (forall j x, nth_error xl j = Some x -> nth_error vs j <> None -> in_force e1 x = true /\ In x cv) ->
                 ri + length xl <= nb -> vm g9 = vm g -> stk (bks g9) = stk (bks g) -> vstack g9 = vstack g -> rslot g9 = rslot g -> nv g9 = nv g3 ->
                 exists lm, adds g9 (recv_evs g9 e1 rs ri xl vs) lm /\ Forall (free (2 * (2 + sn)) (vm g :: vks g)) lm
                 /\ vm (recv_evs g9 e1 rs ri xl vs) = vm g /\ stk (bks (recv_evs g9 e1 rs ri xl vs)) = stk (bks g)
                 /\ vstack (recv_evs g9 e1 rs ri xl vs) = vstack g /\ rslot (recv_evs g9 e1 rs ri xl vs) = rslot g /\ nv (recv_evs g9 e1 rs ri xl vs) = nv g3
                 /\ (forall x r, In x lm -> In r (rslots g e) -> ~ In (vobj r) (bare_dst x))
                 /\ (forall x c, In x lm -> hotc x c \/ mkc x c -> rs + ri <= c < rs + nb) /\ (forall V0, NM V0 lm)
                 /\ ntok lm = length (rsigs (ffid F) e1 ri xl vs)).
      { induction xl as [|x xr IHx]; intros ri vs g9 Fcq Lq Vq Kq9 Vsq Rq9 N9.
        { exists []. assert (Z0 : recv_evs g9 e1 rs ri [] vs = g9 /\ rsigs (ffid F) e1 ri [] vs = []) by (destruct vs; split; reflexivity). destruct Z0 as [-> ->].
          split; [apply adds_refl|]. split; [constructor|]. do 5 (split; [assumption|]). split; [intros y r []|]. split; [intros y c []|].
          split; [intros V0 l1 e9 l2 e8 l3 c E; destruct l1; discriminate E|reflexivity]. }
        destruct vs as [|vv1 vrr].
        { exists []. cbn [recv_evs rsigs]. split; [apply adds_refl|]. split; [constructor|]. do 5 (split; [assumption|]). split; [intros y r []|]. split; [intros y c []|].
          split; [intros V0 l1 e9 l2 e8 l3 c E; destruct l1; discriminate E|reflexivity]. }
        cbn [recv_evs rsigs]. cbn [length] in Lq. unfold rloc at 1.
        assert (Fcq' : forall j y, nth_error xr j = Some y -> nth_error vrr j <> None -> in_force e1 y = true /\ In y cv) by (intros j y; exact (Fcq (S j) y)).
        destruct vv1 as [|k cl lam cf].
        { destruct (IHx (S ri) vrr g9 Fcq' ltac:(lia) Vq Kq9 Vsq Rq9 N9) as (lm & Aq & Frq & Pa1 & Pa2 & Pa3 & Pa4 & Pa5 & Dq & Hq & Nmq & Ntq).
          exists lm. rewrite app_length, repeat_length. cbn [Nat.add]. do 7 (split; [assumption|]). split; [exact Dq|]. split; [|split; assumption].
          intros y c Iy Hc. pose proof (Hq y c Iy Hc). lia. }
        set (mvq := move_ev (vloc_ (rs + ri)) (vloc_ (vc g9 x)) k (vtk e1 x)).
        destruct (IHx (S ri) vrr (emit g9 mvq) Fcq') as (lm & Aq & Frq & Pa1 & Pa2 & Pa3 & Pa4 & Pa5 & Dq & Hq & Nmq & Ntq); try assumption; try lia.
        { rewrite LifetimeCoverRun.stk_emit. exact Kq9. }
        assert (Hvq : forall y c, In y mvq -> hotc y c \/ mkc y c -> c = rs + ri) by exact (proj1 (move_ret [] (rs+ri) (vc g9 x) k (vtk e1 x))).
        exists (mvq ++ lm). split; [exact (adds_trans (adds_emit g9 mvq) Aq)|]. split.
        { apply Forall_app. split; [|exact Frq]. apply move_free.
          - apply (@fresh_unrooted (vm g :: vks g) (nv g)); [exact Below|lia].
          - apply (@fresh_unrooted (vm g :: vks g) (nv g)); [exact Below|lia]. }
        do 5 (split; [assumption|]). split.
        { intros y r Iy Ir Hb. apply in_app_or in Iy as [Iy|Iy]; [|exact (Dq y r Iy Ir Hb)].
          assert (Dk : Forall (LifetimeCoverRun.dk 0 (fun o => o = vobj (vc g9 x)) 0) mvq) by (apply dk_move, ok_cell; right; reflexivity).
          rewrite Forall_forall in Dk.
          assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul; reflexivity).
          destruct (proj1 (Dk y Iy) _ Hb Od) as [(c & _ & Lc)|Q0]; [lia|].
          assert (Ex : vc g9 x = vc back x) by (unfold vc; rewrite Vq; reflexivity).
          apply (Bv x vals eq_refl (Fcq 0 x eq_refl ltac:(discriminate)) r Ir). unfold vobj in Q0. lia. }
        split.
        { intros y c Iy Hc. apply in_app_or in Iy as [Iy|Iy]; [rewrite (Hvq y c Iy Hc); lia|]. pose proof (Hq y c Iy Hc). lia. }
        split.
        { intro V0. apply NM_disj; [apply (@NM_prefix V0 mvq [EEnd (vobj (rs+ri))]), (proj2 (move_ret V0 (rs+ri) (vc g9 x) k (vtk e1 x)))|apply Nmq|].
          intros y1 y2 c I1 I2 Mk Ho. pose proof (Hvq y1 c I1 (or_intror Mk)). pose proof (Hq y2 c I2 (or_introl Ho)). lia. }
        rewrite ntok_app, length_app, repeat_length, Ntq. f_equal. unfold mvq. apply ntok_moves. }
      destruct (Loop cv 0 vals back Forc) as (lm & A & Fr & P1 & P2 & P3 & P4 & P5 & D1 & H1 & Nm & Nt); try reflexivity; try exact Len.
      exists lm. rewrite (ws_fid Ws) in Nt |- *. do 7 (split; [assumption|]). split; [exact D1|]. split; [|split; assumption].
      intros y c Iy Hc. pose proof (H1 y c Iy Hc). lia. }
    destruct R5 as (lm & A5 & F5 & V5 & S5 & Vs5 & R5r & N5r & Dlm & Hlm & Nlm & Ntl).
    assert (A6 : adds g3 g6 (ends ++ lm ++ ends2)).
    { exact (adds_trans Ab (adds_trans A5 (adds_emit g5 _))). }
    assert (S6 : stk (bks g6) = stk (bks g)) by (unfold g6; rewrite stk_emit_; exact S5).
    assert (V6 : vm g6 = vm g) by exact V5.
    assert (Ste : ert ne = ret callee) by exact (@ert_ugo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ug).
    assert (Ng6 : nv g6 = nv g3) by exact N5r.
    assert (Blk : forall c, rs <= c < rs + nb -> In c (rslots g3 ne)).
    { intros c Hc. assert (Rs3 : rslot g3 = nv g1).
      { pose proof (@list_of _ Q Po f (@stmt_inv _ Q Po Qst Qnd f) (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) (infer Q callee) (ret callee) ne0 gin sg1 []
                    O pns Vc Kkc Tyc Thc Boc (st_nolet Sta) Frc (st_nd Sta) (Forall_nil _)) as Pst.
        destruct Pst as [_ Pst]. pose proof (ugo_L f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 [] L2) as Z. rewrite Ug in Z. cbn [fst] in Z.
        match type of Pst with context [fst (fst (fst ?u))] => destruct u as [x9 l9] eqn:U9 end. cbn [fst snd] in Z, Pst. rewrite Z in Pst. cbn [fst snd] in Pst.
        destruct (Pst ne eq_refl) as (ds & _ & _ & _ & _ & _ & Rsl & _). exact Rsl. }
      rewrite rslots_split. apply in_or_app. left. unfold sblock, nslots. rewrite Ste, Rs3. apply in_seq. fold nb. unfold rs in Hc. lia. }
    assert (Ein : forall x, In x ends2 -> exists c, x = EEnd (vobj c)).
    { intros x Ix. apply in_map_iff in Ix as (c & <- & _). eauto. }
    assert (C36 : RecordLog.gcells g6 = RecordLog.gcells g).
    { unfold RecordLog.gcells, RecordLog.vks. rewrite V6, S6. reflexivity. }
    assert (C63 : forall c, In c (RecordLog.gcells g6) -> In c (RecordLog.gcells g3)).
    { intros c Icc. rewrite C36 in Icc. unfold RecordLog.gcells, RecordLog.cv, RecordLog.vks in Icc |- *. rewrite A4, Kgin. cbn [map flat_map snd frame_of f_vm] in Icc |- *.
      apply in_or_app. right. exact Icc. }
    assert (Tpr : forall l0, adds g3 g6 l0 -> TP g3 g6 l0).
    { intros l0 A0. assert (El : l0 = ends ++ lm ++ ends2).
      { unfold adds in A0, A6. rewrite A0 in A6. apply app_inv_tail in A6. apply (f_equal (@rev event)) in A6. rewrite !rev_involutive in A6. exact A6. }
      rewrite El. assert (Mke : mkless ends).
      { intros x c Ix (d0 & s0 & b0 & E0 & _). unfold ends in Ix. apply in_app_or in Ix as [Ix|Ix]; apply in_map_iff in Ix as (z & <- & _); discriminate E0. }
      assert (Q2 : forall x c, In x ends2 -> ~ (hotc x c \/ mkc x c)).
      { intros x c Ix Hm. destruct (Ein x Ix) as (c0 & ->). destruct Hm as [(a0 & [] & _)|(d0 & s0 & b0 & E0 & _)]. discriminate E0. }
      split; [|split].
      - split; [rewrite Ng6; apply le_n|]. intros c Icc. rewrite Ng6. pose proof (li_low A1 c (C63 c Icc)). split; [assumption|left; exact (C63 c Icc)].
      - intros x c Ix Hm. rewrite Ng6. apply in_app_or in Ix as [Ix|Ix].
        { exfalso. destruct Hm as [(a0 & Ia & _)|Hm]; [|exact (Mke _ _ Ix Hm)].
          unfold ends in Ix. apply in_app_or in Ix as [Ix|Ix]; apply in_map_iff in Ix as (z & <- & _); destruct Ia. }
        apply in_app_or in Ix as [Ix|Ix]; [|exfalso; exact (Q2 _ _ Ix Hm)].
        pose proof (Blk c (Hlm x c Ix Hm)) as Icb. split; [exact (rs_lt (st_rs Ast) _ Icb)|]. right. right. intros e0 I0 Mk. apply in_rev in I0.
        exact (proj1 (st_ns Ast) e0 c I0 Icb Mk).
      - apply NM_app; [exact Mke|]. apply NM_disj; [apply Nlm| |].
        + intros l1 e9 l2 e8 l3 c E Mk. exfalso. apply (Q2 e9 c); [rewrite E; apply in_or_app; right; left; reflexivity|right; exact Mk].
        + intros y1 y2 c _ I2 _ Ho. exact (Q2 y2 c I2 (or_introl Ho)). }
    set (g7 := snapshot e3 sg3 g6).
    assert (C67 : cstep g6 g7).
    { split; [apply le_n|]. intros c Icc. change (RecordLog.gcells g7) with (RecordLog.gcells g6) in Icc. change (nv g7) with (nv g6).
      split; [|left; exact Icc]. rewrite Ng6. exact (li_low A1 c (C63 c Icc)). }
    assert (A7 : adds g3 g7 (ends ++ lm ++ ends2)) by exact A6.
        assert (R37 : Reach g3 g7).
    { assert (E1 : forall g9 (l9:list event), Forall always l9 -> Reach g9 (emit g9 l9)) by (intros g9 l9 F9; apply reach_always, F9).
      assert (B4 : Reach g3 back).
      { eapply reach_trans; [apply (E1 g3 ends)|apply reach_same; reflexivity]. apply Forall_app. split; apply always_ends. }
      assert (B5 : Reach back g5).
      { unfold g5. destruct (eret ne) as [vals|]; [|apply reach_refl].
        assert (RR : forall xl ri vr g9, Reach g9 (recv_evs g9 e1 rs ri xl vr)).
        { induction xl as [|x xr IHx]; intros ri [|v vr] g9; cbn [recv_evs]; try apply reach_refl.
          destruct v as [|k cl lam cf]; [apply IHx|]. eapply reach_trans; [apply (E1 g9), always_move|apply IHx]. }
        apply RR. }
      eapply reach_trans; [exact B4|]. eapply reach_trans; [exact B5|].
      eapply reach_trans; [apply (E1 g5 ends2)|apply reach_same; reflexivity]. exact (always_ends (fun c => vobj c) (seq rs nb)). }
    assert (N57 : vm g7 = vm g /\ vstack g7 = vstack g /\ rslot g7 = rslot g /\ nv g7 = nv g3).
    { repeat split; assumption. }
    destruct N57 as (N5 & N6 & N7 & N8).
    assert (St7 : St g7 e3).
    { refine (@st_out _ g e g3 g7 e3 ne (ends ++ lm ++ ends2) Sst (eret_none _ Sne) Ast R37 Ar A7 _ _ N5 N6 N7 S6 _ _ Te3).
      - intros x r Ix Ir. apply in_app_or in Ix as [Ix|Ix].
        { unfold ends in Ix. apply in_app_or in Ix as [Ix|Ix]; apply in_map_iff in Ix as (z & <- & _); intros []. }
        apply in_app_or in Ix as [Ix|Ix]; [exact (Dlm x r Ix Ir)|]. destruct (Ein x Ix) as (c & ->). intros [].
      - unfold susp. rewrite A4, Kgin. cbn [flat_map fst snd frame_of f_rslot]. rewrite rslots_split. f_equal.
        apply sblock_ert. exact (@TypedStmts.ert_rdargs _ _ _ _ _ _ Ra).
      - lia.
      - intros x c Ix Mk. apply in_app_or in Ix as [Ix|Ix].
        { exfalso. unfold ends in Ix. apply in_app_or in Ix as [Ix|Ix]; apply in_map_iff in Ix as (z & <- & _); destruct Mk as (d0 & s0 & b0 & E0 & _); discriminate E0. }
        apply in_app_or in Ix as [Ix|Ix].
        2:{ exfalso. destruct (Ein x Ix) as (c0 & ->). destruct Mk as (d0 & s0 & b0 & E0 & _). discriminate E0. }
        pose proof (Hlm x c Ix (or_intror Mk)) as Hc. rewrite N8. split; [exact (rs_lt (st_rs Ast) _ (Blk c Hc))|].
        intro J. pose proof (rs_lt (st_rs Sst) _ J). unfold rs in *. lia. }
    assert (Li6 : LI W sn sig g6 (note g6 pr None ((fr,e3)::K) L3)).
    { apply LI_note with (g := g3); [exact A1| | | | |].
      - rewrite S6. exact (run_len (fr,e3) Rn).
      - apply jd_free with (l := ends ++ lm ++ ends2); [exact A6|].
        unfold vks. rewrite V6, S6. fold (vks g).
        apply Forall_app. split; [eapply Forall_impl; [|exact Sil]; intros x; apply silent_free|].
        apply Forall_app. split; [exact F5|]. apply Forall_forall. intros x Ix. destruct (Ein x Ix) as (c & ->). apply silent_free, ends_silent.       - intros l' Al'. left. assert (E : l' = ends ++ lm ++ ends2).
        { unfold adds in Al', A6. rewrite Al' in A6. apply app_inv_tail in A6. apply (f_equal (@rev event)) in A6. rewrite !rev_involutive in A6. exact A6. }
        rewrite E. unfold vks. rewrite V6, S6. fold (vks g).
        apply Forall_app. split; [eapply Forall_impl; [|exact Sil]; intros x; apply silent_cold|].
        apply Forall_app. split; [eapply Forall_impl; [|exact F5]; intros x H; exact (proj1 H)|]. apply Forall_forall. intros x Ix. destruct (Ein x Ix) as (c & ->). apply silent_cold, ends_silent.
      - exact Tpr.
      - refine (@note_stl g7 fr e3 K pr None (reach_trans Ar R37) St7 _). unfold Kok in *. change (stk (bks g7)) with (stk (bks g6)). rewrite S6. exact Kk. }
    assert (Li7 : LI W sn sig g7 (note g6 pr None ((fr,e3)::K) L3)) by exact (LI_same eq_refl C67 Li6).
    split; [exact (proj1 Li7)|]. intros e4 E. cbn [fst snd] in *. injection E as <-. split; [exact Li7|]. split.
    { rewrite !length_app. rewrite (ws_fid Ws) in Ntl. rewrite (nt_adds A7), !ntok_app, A2, Ntin.
      assert (Z1 : ntok ends = 0).
      { assert (Q1 : forall (A:Type) (h:A->nat) l, filter tokb (map (fun z => EEnd (h z)) l) = []).
        { intros A h l. induction l as [|a r IHx]; [reflexivity|exact IHx]. }
        unfold ntok, ends. rewrite filter_app, (Q1 _ (fun po => oobj (snd po))), (Q1 _ vobj). reflexivity. }
      assert (Z2 : ntok ends2 = 0).
      { assert (Q3 : forall l, filter tokb (map (fun c => EEnd (vobj c)) l) = []).
        { intro l. induction l as [|a r IHx]; [reflexivity|exact IHx]. }
        unfold ntok, ends2. rewrite Q3. reflexivity. }
      rewrite Z1, Z2, Ntl. lia. }
    split; [rewrite <- Gls1, <- A3; exact Gl3|]. split; [exact S6|]. split; [exact (reach_trans Ar R37)|exact St7].
  Qed.
End Run.
End WithTable.

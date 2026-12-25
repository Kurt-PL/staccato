(** ObjectEndRunSide.v -- the run side of [ObjectEndLog.H_close]: an induction along [LoggedRun.uexec] in the shape of [LifetimeCoverRun.stmt_inv].  An object that ends has a key
    (frame, name) and a position [E] in the table of the walk side ([ObjectEndWalkSide]); either the log already has an entry past [E] with all result slots
    empty and nothing read in between but the conversion at a return ([DONE]), or, the frame having returned or stuck, nothing has been read since
    ([PEND]).  One record ([Pre]) at a statement boundary, one ([Post]) after it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf Resolve TokenGhost UnfoldedFacts WalkCounters Trace TraceSem LoggedRun RunKinds LifetimeCover DanglingTrace RecordStatement ScopeInv RecordEventsOk GhostTraceRel NoDangling LockstepLog ObjectEndHold LifetimeCoverRun ObjectEndWalkSide ResultCellsEmpty ObjectEndLog Stops WayRun.
From Staccato Require OriginGhost.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- the trace ---------- *)
Definition T (g:ghost) : trace := rev (evs g).
Definition ev_ext (g g':ghost) (l:list event) : Prop := evs g' = rev l ++ evs g.
Lemma T_ext : forall g g' l, ev_ext g g' l -> T g' = T g ++ l.
Proof. intros g g' l E. unfold T. rewrite E, rev_app_distr, rev_involutive. reflexivity. Qed.
Lemma ext_self : forall g, ev_ext g g []. Proof. intro. reflexivity. Qed.
Lemma ext_app : forall a b c l m, ev_ext a b l -> ev_ext b c m -> ev_ext a c (l ++ m).
Proof. intros a b c l m A B. unfold ev_ext in *. rewrite B, A, rev_app_distr, app_assoc. reflexivity. Qed.

Lemma st_app : forall t l j, j <= length t -> st (t ++ l) j = st t j.
Proof. intros t l j L. unfold st. rewrite firstn_app. replace (j - length t) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. Qed.
Lemma loci_app : forall t l j, j < length t -> loci (t ++ l) j = loci t j.
Proof. intros. unfold loci. rewrite nth_error_app1 by assumption. reflexivity. Qed.
Lemma derefs_app : forall t l j, j < length t -> derefs (t ++ l) j = derefs t j.
Proof. intros. unfold derefs. rewrite loci_app, st_app by lia. reflexivity. Qed.
Definition isEnd (x:event) : Prop := exists o, x = EEnd o.
Lemma derefs_ends : forall t l j, Forall isEnd l -> length t <= j -> derefs (t ++ l) j = [].
Proof. intros t l j F L. unfold derefs, loci. rewrite nth_error_app2 by assumption. destruct (nth_error l (j - length t)) as [x|] eqn:N; [|reflexivity].
  apply nth_error_In in N. rewrite Forall_forall in F. destruct (F x N) as (o & ->). reflexivity. Qed.

Definition DONE (g:ghost) (L:ulog) (i E:nat) : Prop := exists x1, In x1 L /\ i < en x1 /\ en x1 <= length (T g) /\
  settled (firstn (en x1) (T g)) x1 /\ (forall m, i < m < en x1 -> Quiet (T g) x1 m) /\ E < epos x1.
Definition PEND (g:ghost) (i E P:nat) : Prop := E <= P /\ forall j, i < j -> derefs (T g) j = [].

Lemma quiet_app : forall t l x m, en x <= length t -> m < en x -> Quiet t x m -> Quiet (t ++ l) x m.
Proof. intros t l x m Le Lm [H|(c & src & b & q & N & V & K)].
  - left. rewrite derefs_app by lia. exact H.
  - right. exists c, src, b, q. split; [rewrite nth_error_app1 by lia; exact N|]. split; [exact V|].
    rewrite firstn_app. replace (en x - length t) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact K. Qed.
Lemma done_mono : forall g g' l L L' i E, ev_ext g g' l -> incl L L' -> DONE g L i E -> DONE g' L' i E.
Proof. intros g g' l L L' i E X I (x1 & Ix & A & B & C & D & F). exists x1. rewrite (T_ext X). split; [apply I, Ix|]. split; [exact A|].
  split; [rewrite length_app; lia|]. split.
  { rewrite firstn_app. replace (en x1 - length (T g)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact C. }
  split; [|exact F]. intros m Hm. apply quiet_app; [exact B|lia|exact (D m Hm)]. Qed.
Lemma pend_mono : forall g g' l i E P P', ev_ext g g' l -> Forall isEnd l -> P <= P' -> PEND g i E P -> PEND g' i E P'.
Proof. intros g g' l i E P P' X F L (A & B). split; [lia|]. intros j Hj. rewrite (T_ext X).
  destruct (le_lt_dec (length (T g)) j) as [G|G]; [exact (derefs_ends _ F G)|]. rewrite derefs_app by exact G. exact (B j Hj). Qed.

(* ---------- the record ---------- *)
Section Inv.
  Variable lit : nat.
  Variable ALL : tab.
  Definition btab := list (nat * key).
  Definition ENV (B:btab) (fr:nat) (e:env) : Prop := forall v o, alook (eo e) v = Some o -> In (o,(fr,v)) B.
  Definition ENVS (B:btab) (l:list (nat*env)) : Prop := forall f, In f l -> ENV B (fst f) (snd f).
  Definition LIVE (g:ghost) (l:list (nat*env)) : Prop := forall f v o, In f l -> alook (eo (snd f)) v = Some o -> ~ In (EEnd (oobj o)) (evs g).
  Definition IDS (B:btab) (n:nat) : Prop := NoDup (map fst B) /\ forall o k, In (o,k) B -> lit < o <= n.
  Definition LOGB (B:btab) (L:ulog) : Prop := forall x, In x L -> ENVS B (efr x).
  Definition MK (g:ghost) : Prop :=
    (forall r dst src b, nth_error (T g) r = Some (EMake dst src b) -> Trace.names (snd src) = true -> exists id, fst src = oobj id) /\
    (forall r i dst src b, nth_error (T g) r = Some (EMake dst src b) -> Trace.names (snd src) = true ->
       nth_error (T g) i = Some (EEnd (fst src)) -> r < i /\ exists id, fst src = oobj id /\ lit < id).
  (** every end of an object so far is that of an object of the frames *)
  Definition ENDS (B:btab) (g:ghost) : Prop := forall o, In (EEnd (oobj o)) (evs g) -> exists k, In (o,k) B.
  Definition UNF (g:ghost) (r:nat) : Prop := ~ filled (GT g) (vobj r).
  (** two names have two cells *)
  Definition VI (g:ghost) : Prop := forall u w c, alook (vm g) u = Some c -> alook (vm g) w = Some c -> u = w.
  Definition RSL (g:ghost) (e:env) : Prop := NoDup (rslots g e) /\ (forall r, In r (rslots g e) -> r < nv g /\ forall v, alook (vm g) v <> Some r) /\ VI g.
  Definition UOUT (g:ghost) : Prop := forall r, In r (susp g) -> UNF g r.
  (** the result objects of the running frame are empty *)
  Definition OWN (g:ghost) (e:env) : Prop := forall r, In r (sblock e (rslot g)) -> UNF g r.
  Definition ALLDONE (B:btab) (g:ghost) (L:ulog) : Prop := forall i o, nth_error (T g) i = Some (EEnd (oobj o)) ->
    exists k E, In (o,k) B /\ In (k,E) ALL /\ E <> 0 /\ DONE g L i E.
  Definition SOME_ (B:btab) (g:ghost) (L:ulog) (P:nat) : Prop := forall i o, nth_error (T g) i = Some (EEnd (oobj o)) ->
    exists k E, In (o,k) B /\ In (k,E) ALL /\ E <> 0 /\ (DONE g L i E \/ PEND g i E P).

  Record Pre (B:btab) (g:ghost) (sg:Sem.st) (L:ulog) (e:env) (fr:nat) (K:list (nat*env)) : Prop := {
    pr_ids : IDS B (nid sg); pr_lit : litid sg = lit; pr_env : ENVS B ((fr,e)::K); pr_live : LIVE g ((fr,e)::K); pr_log : LOGB B L;
    pr_mk : MK g; pr_rsl : RSL g e; pr_uout : UOUT g; pr_own : OWN g e; pr_done : ALLDONE B g L; pr_why : ewhy e = None;
    pr_frs : forall f, In f K -> fst f < fr; pr_lo : lit <= nid sg }.

  (** [tbl]: the objects that the statement may bind, with their end; [sc]: the names before it; [P]: the position after it *)
  Definition Pst (B:btab) (g:ghost) (sg:Sem.st) (L:ulog) (e:env) (fr:nat) (K:list (nat*env)) (sc:list nat) (tbl:tab) (E P:nat) (r:res_) : Prop :=
    exists B', incl B B' /\ NoDup (map fst B') /\ LOGB B' (snd r) /\ incl L (snd r) /\ MK (snd (fst r)) /\
    match fst (fst (fst r)) with
    | Some e1 => IDS B' (nid (snd (fst (fst r)))) /\ nid sg <= nid (snd (fst (fst r))) /\ litid (snd (fst (fst r))) = lit /\
        ENVS B' ((fr,e1)::K) /\ LIVE (snd (fst r)) ((fr,e1)::K) /\ RSL (snd (fst r)) e1 /\ UOUT (snd (fst r)) /\
        (forall v o, alook (eo e1) v = Some o -> alook (eo e) v = Some o \/ (In ((fr,v),E) tbl /\ ~ In v sc)) /\
        (eret e1 = None -> OWN (snd (fst r)) e1 /\ ALLDONE B' (snd (fst r)) (snd r)) /\
        (eret e1 <> None -> SOME_ B' (snd (fst r)) (snd r) P)
    | None => SOME_ B' (snd (fst r)) (snd r) P
    end.

  Lemma done_some : forall B g L P, ALLDONE B g L -> SOME_ B g L P.
  Proof. intros B g L P H i o N. destruct (H i o N) as (k & E & A & C & Z & D). exists k, E. auto. Qed.
  Lemma some_le : forall B g L P P', P <= P' -> SOME_ B g L P -> SOME_ B g L P'.
  Proof. intros B g L P P' Le H i o N. destruct (H i o N) as (k & E & A & C & Z & [D|(D1 & D2)]); exists k, E; (split; [exact A|split; [exact C|split; [exact Z|]]]);
    [left; exact D|right; split; [lia|exact D2]]. Qed.
  Lemma nth_in_evs : forall g i x, nth_error (T g) i = Some x -> In x (evs g).
  Proof. intros g i x H. apply nth_error_In in H. apply in_rev in H. exact H. Qed.

  (* ---- events that end no object and read no object that has ended ---- *)
  Definition safe (live:nat -> Prop) (x:event) : Prop :=
    (forall o, x <> EEnd (oobj o)) /\
    (forall dst src b, x = EMake dst src b -> Trace.names (snd src) = true -> exists id, fst src = oobj id /\ (id <= lit \/ live id)).
  Lemma nth_new : forall g g' l i x, ev_ext g g' l -> nth_error (T g') i = Some x ->
    (i < length (T g) /\ nth_error (T g) i = Some x) \/ (length (T g) <= i /\ In x l).
  Proof. intros g g' l i x X H. rewrite (T_ext X) in H. destruct (le_lt_dec (length (T g)) i) as [G|G].
    - right. split; [exact G|]. rewrite nth_error_app2 in H by exact G. exact (nth_error_In _ _ H).
    - left. split; [exact G|]. rewrite nth_error_app1 in H by exact G. exact H. Qed.
  Lemma safe_none : forall (live:nat -> Prop) g g' l i o, ev_ext g g' l -> Forall (safe live) l -> nth_error (T g') i = Some (EEnd (oobj o)) ->
    i < length (T g) /\ nth_error (T g) i = Some (EEnd (oobj o)).
  Proof. intros live g g' l i o X F H. destruct (@nth_new _ _ _ _ _ X H) as [A|(_ & A)]; [exact A|].
    rewrite Forall_forall in F. destruct (proj1 (F _ A) o eq_refl). Qed.
  Lemma done_safe : forall (live:nat -> Prop) B g g' l L L', ev_ext g g' l -> Forall (safe live) l -> incl L L' -> ALLDONE B g L -> ALLDONE B g' L'.
  Proof. intros live B g g' l L L' X F I H i o N. destruct (@safe_none _ _ _ _ _ _ X F N) as (_ & N0). destruct (H i o N0) as (k & E & A & C & Z & D).
    exists k, E. split; [exact A|]. split; [exact C|]. split; [exact Z|]. exact (@done_mono _ _ _ _ _ _ _ X I D). Qed.
  Lemma ends_done : forall B g L, ALLDONE B g L -> ENDS B g.
  Proof. intros B g L H o I. apply in_rev in I. apply In_nth_error in I as (i & N). destruct (H i o N) as (k & E & A & _). exists k. exact A. Qed.
  Lemma mk_safe : forall (live:nat -> Prop) B g g' l n, ev_ext g g' l -> Forall (safe live) l -> (forall o, live o -> ~ In (EEnd (oobj o)) (evs g)) ->
    ENDS B g -> IDS B n -> MK g -> MK g'.
  Proof. intros live B g g' l n X F Lv En (_ & Id) (M1 & M2). split.
    - intros r dst src b H Nm. destruct (@nth_new _ _ _ _ _ X H) as [(_ & A)|(_ & A)]; [exact (M1 _ _ _ _ A Nm)|].
      rewrite Forall_forall in F. destruct (proj2 (F _ A) _ _ _ eq_refl Nm) as (id & Q & _). eauto.
    - intros r i dst src b H Nm H2. destruct (@nth_new _ _ _ _ _ X H) as [(Lr & A)|(Lr & A)].
      + destruct (@nth_new _ _ _ _ _ X H2) as [(_ & C)|(Li & C)]; [exact (M2 _ _ _ _ _ A Nm C)|].
        destruct (M1 _ _ _ _ A Nm) as (id & Q). rewrite Q in C. rewrite Forall_forall in F. destruct (proj1 (F _ C) id eq_refl).
      + exfalso. rewrite Forall_forall in F. destruct (proj2 (F _ A) _ _ _ eq_refl Nm) as (id & Q & J). rewrite Q in H2.
        destruct (@safe_none _ _ _ _ _ _ X (proj2 (Forall_forall _ _) F) H2) as (_ & N0). apply nth_in_evs in N0.
        destruct J as [J|J]; [|exact (Lv _ J N0)]. destruct (En _ N0) as (k & Ik). pose proof (Id _ _ Ik). lia. Qed.
  (** ends of objects of the frames *)
  Definition goodend (B:btab) (x:event) : Prop := exists o, x = EEnd o /\ forall o', o = oobj o' -> exists k, In (o',k) B.
  Lemma goodend_end : forall B l, Forall (goodend B) l -> Forall isEnd l.
  Proof. intros B l F. eapply Forall_impl; [|exact F]. intros x (o & -> & _). exists o. reflexivity. Qed.
  Lemma mk_ends : forall B g g' l n, ev_ext g g' l -> Forall (goodend B) l -> IDS B n -> MK g -> MK g'.
  Proof. intros B g g' l n X F (_ & Id) (M1 & M2). rewrite Forall_forall in F. split.
    - intros r dst src b H Nm. destruct (@nth_new _ _ _ _ _ X H) as [(_ & A)|(_ & A)]; [exact (M1 _ _ _ _ A Nm)|]. destruct (F _ A) as (o & Q & _). discriminate Q.
    - intros r i dst src b H Nm H2. destruct (@nth_new _ _ _ _ _ X H) as [(Lr & A)|(_ & A)]; [|destruct (F _ A) as (o & Q & _); discriminate Q].
      destruct (@nth_new _ _ _ _ _ X H2) as [(_ & C)|(Li & C)]; [exact (M2 _ _ _ _ _ A Nm C)|]. split; [lia|].
      destruct (M1 _ _ _ _ A Nm) as (id & Q). exists id. split; [exact Q|]. destruct (F _ C) as (o & Eo & G). injection Eo as <-.
      destruct (G id Q) as (k & Ik). pose proof (Id _ _ Ik). lia. Qed.

  (* ---- what is filled ---- *)
  Lemma unf_fill : forall g g' l r, Reach g g' -> Reach g0 g -> ev_ext g g' l -> UNF g r ->
    (forall x, In x l -> ~ In (vobj r) (bare_dst x)) -> UNF g' r.
  Proof. intros g g' l r R S X U N F. assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; apply Nat.odd_spec; exists r; lia).
    destruct (@reach_fill g g' l R S X (vobj r) Od F) as [[A _]|(x & Ix & Bx)]; [exact (U A)|exact (N x Ix Bx)]. Qed.
  Lemma unf_ends : forall g g' l r, Reach g g' -> Reach g0 g -> ev_ext g g' l -> Forall isEnd l -> UNF g r -> UNF g' r.
  Proof. intros g g' l r R S X F U. apply (@unf_fill g g' l r R S X U). intros x Ix. rewrite Forall_forall in F. destruct (F x Ix) as (o & ->). intros []. Qed.
  Lemma unf_settled : forall g x, Reach g0 g -> en x = length (T g) -> (forall r, In r (esl x) -> UNF g r) -> settled (firstn (en x) (T g)) x.
  Proof. intros g x S Ex H r Ir. rewrite Ex, firstn_all. unfold tmem. replace (st (T g) (length (T g))) with (GT g).
    2:{ rewrite (sync_st S). unfold T. rewrite length_rev. reflexivity. }
    destruct (look (sm (GT g)) (vobj r, [])) as [t|] eqn:Lk; [|reflexivity]. exfalso.
    apply look_In in Lk as (p & Ip & Fp). destruct p as [o q]. cbn [fst] in Fp. subst o. apply (H r Ir). exists q, t. exact Ip. Qed.

  (* ---------- the events of a leaf statement are safe ---------- *)
  Section Safe.
    Variable live : nat -> Prop.
    Definition SE (g g':ghost) : Prop := exists l, ev_ext g g' l /\ Forall (safe live) l.
    Lemma se_same : forall g g', evs g' = evs g -> SE g g'.
    Proof. intros g g' H. exists []. split; [exact H|constructor]. Qed.
    Lemma se_refl : forall g, SE g g. Proof. intro. apply se_same. reflexivity. Qed.
    Lemma se_trans : forall a b c, SE a b -> SE b c -> SE a c.
    Proof. intros a b c (l & A & B) (m & C & D). exists (l ++ m). split; [exact (ext_app A C)|apply Forall_app; auto]. Qed.
    Lemma se_emit : forall g l, Forall (safe live) l -> SE g (emit g l).
    Proof. intros g l F. exists l. split; [reflexivity|exact F]. Qed.
    Lemma se_then : forall g g1 l, SE g g1 -> Forall (safe live) l -> SE g (emit g1 l).
    Proof. intros g g1 l A F. exact (se_trans A (se_emit g1 F)). Qed.
    (** no making: nothing to show but that it ends no object *)
    Definition plain_ev (x:event) : Prop := match x with EMake _ src _ => Trace.names (snd src) = false | EEnd o => forall o', o <> oobj o' | _ => True end.
    Lemma plain_safe : forall x, plain_ev x -> safe live x.
    Proof. intros x H. split.
      - intros o ->. exact (H o eq_refl).
      - intros dst src b -> N. cbn in H. congruence. Qed.
    Lemma plains : forall l, Forall plain_ev l -> Forall (safe live) l.
    Proof. intros l F. eapply Forall_impl; [|exact F]. apply plain_safe. Qed.
    Lemma dr_names : forall a, Trace.names (a ++ [Dr]) = false.
    Proof. intro a. unfold Trace.names. rewrite existsb_app. cbn [existsb is_dr]. rewrite orb_true_r. reflexivity. Qed.
    Lemma pl_move : forall src dst k tk, Forall plain_ev (move_ev src dst k tk).
    Proof. intros src dst k tk. unfold move_ev. destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k;
      repeat (apply Forall_cons); try apply Forall_nil; cbn; try exact I; apply dr_names. Qed.
    Lemma pl_mv : forall e g w dst tk, Forall plain_ev (mv_var e g w dst tk).
    Proof. intros. unfold mv_var. destruct (vkd e w); [apply pl_move|constructor]. Qed.
    Lemma se_def_new : forall g g1 v k tk mk0, SE g g1 -> (forall d, Forall (safe live) (mk0 d)) -> SE g (def_new g1 v k tk mk0).
    Proof. intros g g1 v k tk mk0 H M. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try (apply se_then; [exact H|apply M]).
      cbn [gfresh]. eapply se_trans; [exact H|]. apply se_then; [apply se_same; reflexivity|]. apply Forall_app.
      split; [apply M|apply plains, pl_move]. Qed.
    Lemma se_load : forall g g1 lc v k tk, SE g g1 -> SE g (load_ev g1 lc v k tk).
    Proof. intros g g1 lc v k tk H. unfold load_ev.
      assert (Plain : SE g (emit g1 (move_ev lc (vloc_ (vc g1 v)) k tk))) by (apply se_then; [exact H|apply plains, pl_move]).
      destruct k; try exact Plain. destruct tk as [[]|]; try exact Plain.
      cbn [gfresh]. eapply se_trans; [exact H|]. apply se_then; [apply se_same; reflexivity|]. apply plains. constructor; [exact I|apply pl_move]. Qed.
    Lemma se_tload : forall g lc g2 lc2, tload g lc = (g2, lc2) -> SE g g2.
    Proof. intros g lc g2 lc2 H. unfold tload in H.
      destruct (evl (GT g) lc) as [[q ?]|]; [|injection H as <- <-; apply se_refl].
      destruct (look (sm (GT g)) q) as [y|]; [|injection H as <- <-; apply se_refl].
      match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; apply se_refl|].
      cbv zeta in H. match type of H with (if ?c then _ else _) = _ => destruct c end.
      - injection H as <- <-. apply se_emit, plains. constructor; [exact I|constructor].
      - cbn [gfresh] in H. injection H as <- <-. unfold adopt. apply se_then; [apply se_then; [apply se_same; reflexivity|]|];
        apply plains; [|constructor; [exact I|constructor]].
        unfold cut_evs. match goal with |- context [tx ?x] => destruct (tx x) end; repeat (constructor; [exact I|]); constructor. Qed.
    Lemma se_tres : forall e pl g sg g1 lc r s1, tres e g pl sg = (g1, lc, r, s1) -> SE g g1.
    Proof. intros e. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 H; cbn [tres] in H.
      - injection H as <- _ _ _. apply se_refl.
      - injection H as <- _ _ _. apply se_refl.
      - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:T0. pose proof (IH _ _ _ _ _ _ T0) as G0.
        destruct r0 as [[l orig]|]; [|injection H as <- _ _ _; exact G0].
        destruct (cellv s0 l) as [[|[] [o0 p0] lam f]|]; try (injection H as <- _ _ _; exact G0);
          (destruct (tload g0' lc0) as [g2 lc2] eqn:Tl; injection H as <- _ _ _; exact (se_trans G0 (se_tload _ _ Tl))). Qed.
    Lemma se_tplace : forall e pl g sg g1 lc r s1, tplace e g pl sg = (g1, lc, r, s1) -> SE g g1.
    Proof. intros e pl g sg g1 lc r s1 H. exact (se_tres _ _ _ _ H). Qed.
    Lemma se_addw : forall g g1, SE g g1 -> SE g (add_w g1).
    Proof. intros g g1 H. eapply se_trans; [exact H|]. apply se_same. reflexivity. Qed.
    Lemma se_lease : forall g g1 i t, SE g g1 -> SE g (add_lease g1 i t).
    Proof. intros g g1 i t H. eapply se_trans; [exact H|]. apply se_same. reflexivity. Qed.
  End Safe.
End Inv.

(* ---------- the environment and the state of a leaf statement ---------- *)
Lemma rdt_eret : forall e w tk s xe s', rdt e w tk s = (Some xe, s') -> eret (snd xe) = eret e /\ eo (snd xe) = eo e /\ nid s' = nid s /\ litid s' = litid s.
Proof. intros e w tk s xe s' H. unfold rdt in H. destruct (alook (ev e) w) as [[|k l lam f]|]; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- <-. cbn [snd nid litid].
  match goal with |- eret (if ?c then _ else _) = _ /\ _ => destruct c end; repeat split. Qed.
Lemma rd_eret : forall e w mv s xe s', rd e w mv s = (Some xe, s') -> eret (snd xe) = eret e.
Proof. intros e w mv s xe s' H. unfold rd in H. destruct (alook (ev e) w) as [[|k l lam f]|]; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- _. cbn [snd].
  match goal with |- eret (if ?c then _ else _) = _ => destruct c end; reflexivity. Qed.
Lemma define_eret : forall e v x s e' s', define e v x s = (Some e', s') -> eret e' = eret e.
Proof. intros e v x s e' s' H. unfold define in H. destruct (in_force e v); [|discriminate H]. unfold mret in H. injection H as <- _. reflexivity. Qed.

Lemma leaf_eret : forall (Q:prog) I rt f s e sg e1 sg1, leafp s -> wf_stmt Q I rt s = true -> (forall v, s <> SRet v) -> (forall l, s <> SExit l) ->
  exec_s Q (S f) s e sg = (Some e1, sg1) -> eret e1 = eret e.
Proof. intros Q I rt f s e sg e1 sg1 Pl Wf0 Nr Nx H.
  destruct s; try (exfalso; exact Pl); try discriminate Wf0; try (exfalso; eapply Nr; reflexivity); try (exfalso; eapply Nx; reflexivity); cbn [exec_s] in H;
    unfold mbind in H;
    repeat first
      [ match type of H with
        | (match rdt ?e0 ?w ?tk ?s0 with _ => _ end) = _ => let R := fresh "R" in destruct (rdt e0 w tk s0) as [[?|] ?] eqn:R; [apply rdt_eret in R; destruct R as (R & _)|discriminate H]
        | (match rd ?e0 ?w ?b ?s0 with _ => _ end) = _ => let R := fresh "R" in destruct (rd e0 w b s0) as [[?|] ?] eqn:R; [apply rd_eret in R|discriminate H]
        | define _ _ _ _ = _ => apply define_eret in H; congruence
        | mret _ _ = _ => unfold mret in H; injection H as <- _; try reflexivity; try congruence
        | (Some _, _) = _ => injection H as <- _; try reflexivity; try congruence
        | (match ?x with _ => _ end) = _ => destruct x; try (unfold mabort, deadderef in H; discriminate H)
        | (match ?x with _ => _ end) _ = _ => destruct x; try (unfold mabort, deadderef in H; discriminate H)
        | (if ?c then _ else _) = _ => destruct c; try (unfold mabort, deadderef in H; discriminate H)
        | (if ?c then _ else _) _ = _ => destruct c; try (unfold mabort, deadderef in H; discriminate H)
        end ]. Qed.
Lemma ret_eret : forall (Q:prog) f v e sg e1 sg1, exec_s Q (S f) (SRet v) e sg = (Some e1, sg1) -> eret e1 <> None.
Proof. intros Q f v e sg e1 sg1 H. cbn [exec_s] in H. unfold mbind in H. destruct (rdrets e 0 v sg) as [[p|] s1]; [|discriminate H].
  unfold mret in H. injection H as <- _. discriminate. Qed.

(** the name of a place, where the statement runs, is that of an object in force or of a static one *)
Lemma lc_names : forall lit e g pl sg g1 lc r s1 le s', res e pl sg = (Some le, s') -> litid sg = lit ->
  tplace e g pl sg = (g1, lc, r, s1) -> Trace.names (snd lc) = true ->
  exists id, fst lc = oobj id /\ (id <= lit \/ exists v, alook (eo e) v = Some id).
Proof. intros lit e g pl sg g1 lc r s1 le s' Rs Li Tp Nm. pose proof (@res_way e pl g sg le s' Rs _ _ _ _ Tp) as Nn.
  unfold res, mbind in Rs. unfold tplace, chosen in Tp.
  destruct (elems_pl pl sg) as [[pl'|] s0] eqn:El; [|discriminate Rs].
  assert (L0 : litid s0 = lit). { pose proof (pres_elems_pl pl sg pl' s0 El) as (_ & _ & L & _). congruence. }
  destruct pl' as [o p|v p|c p]; cbn [tres] in Tp.
  - injection Tp as _ <- <- _. cbn [snd fst] in *. eexists. split; [reflexivity|].
    destruct (in_force e o).
    + destruct (alook (eo e) o) as [i|] eqn:Eo; [right; eauto|exfalso; apply Nn; reflexivity].
    + destruct (isstatn o && Nat.ltb (stid o) (litid s0)) eqn:C; [|exfalso; apply Nn; reflexivity].
      apply andb_prop in C as [_ C]. apply Nat.ltb_lt in C. left. lia.
  - injection Tp as _ <- <- _. cbn [snd] in Nm. exfalso. destruct (match alook (ev e) v with Some (VRef KR _ _ _) => None | _ => _ end) eqn:Q0;
      [|apply Nn; reflexivity]. discriminate Nm.
  - destruct (tres e g c s0) as [[[g2 lc0] r0] s2]. destruct r0 as [[l orig]|]; [|injection Tp as _ _ <- _; congruence].
    destruct (cellv s2 l) as [[|[] [o0 p0] lam f]|]; try (injection Tp as _ _ <- _; congruence);
      (destruct (tload g2 lc0) as [g3 lc2]; injection Tp as _ <- _ _; cbn [snd] in Nm;
       unfold Trace.names in Nm; rewrite existsb_app in Nm; cbn [existsb is_dr orb] in Nm; rewrite orb_true_r in Nm; discriminate Nm).
Qed.

Section Atom.
  Variables (lit:nat) (e:env).
  Definition lv (id:nat) : Prop := exists v, alook (eo e) v = Some id.
  Lemma se_rets : forall vs i e0 g1 sg0 g, SE lit lv g g1 -> SE lit lv g (ret_evs e0 g1 i vs sg0).
  Proof. induction vs as [|v r IH]; intros i e0 g1 sg0 g G; cbn [ret_evs]; [exact G|].
    assert (A : SE lit lv g (emit g1 (mv_var e0 g1 v (rloc (rslot g1) i) (tkind (ret_ty (ert e0) i))))) by (apply se_then; [exact G|apply plains, pl_mv]).
    destruct (rdt e0 v (tkind (ret_ty (ert e0) i)) sg0) as [[xe|] s1]; [apply IH|]; exact A. Qed.
  Lemma atom_safe : forall (Q:prog) I rt f s g sg e1 sg1, leafp s -> wf_stmt Q I rt s = true -> litid sg = lit ->
    exec_s Q (S f) s e sg = (Some e1, sg1) -> SE lit lv g (atom s e g sg e1 sg1).
  Proof. intros Q I rt f s g sg e1 sg1 Pl Wf0 Li X.
    assert (Pn : forall g0 l, SE lit lv g g0 -> Forall plain_ev l -> SE lit lv g (emit g0 l)) by (intros; apply se_then; [assumption|apply plains; assumption]).
    assert (P1 : forall x, plain_ev x -> Forall plain_ev [x]) by (intros; constructor; [assumption|constructor]).
    pose proof (se_refl lit lv g) as S0.
    destruct s; try (exfalso; exact Pl); try discriminate Wf0; cbn [atom].
    - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (@se_tplace lit lv _ _ _ _ _ _ _ _ T0) as G1.
      apply se_addw, Pn; [exact G1|apply P1; exact Logic.I].
    - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (@se_tplace lit lv _ _ _ _ _ _ _ _ T0) as G1.
      apply Pn; [exact G1|apply P1; exact Logic.I].
    - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (@se_tplace lit lv _ _ _ _ _ _ _ _ T0) as G1.
      cbn [exec_s] in X. unfold mbind at 1 in X. destruct (res e p sg) as [[le|] s'] eqn:Rs; [|discriminate X].
      assert (Mk : forall b d, Forall (safe lit lv) [EMake d lc b]).
      { intros b d. constructor; [|constructor]. split; [discriminate|]. intros dst src b0 Q0 Nm. injection Q0 as -> -> ->.
        exact (@lc_names lit e g p sg g1 src r s1 le s' Rs Li T0 Nm). }
      destruct k.
      + apply se_def_new; [apply se_lease; exact G1|intro; apply Mk].
      + apply se_def_new; [exact G1|intro; apply Mk].
      + apply se_def_new; [exact G1|intro; apply Mk].
      + apply Pn; [exact G1|]. constructor; [exact Logic.I|apply P1; exact Logic.I].
      + apply se_def_new; [apply se_lease; exact G1|intro; apply Mk].
    - apply Pn; [exact S0|apply pl_mv].
    - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. pose proof (@se_tplace lit lv _ _ _ _ _ _ _ _ T0) as G1.
      destruct r as [[l orig]|]; [|exact G1]. destruct (tload g1 lc) as [g2 lc2] eqn:Tl.
      assert (G2 : SE lit lv g g2) by (exact (se_trans G1 (@se_tload lit lv _ _ _ _ Tl))).
      destruct (cellv s1 l) as [[|k cl lam cf]|]; try exact G2.
      assert (G3 : SE lit lv g (load_ev g2 lc2 v k (vtk e v))) by (apply se_load; exact G2).
      match goal with |- context [if ?c then _ else _] => destruct c end; [apply se_addw|]; exact G3.
    - destruct (rdt e w (ptk e p) sg) as [[xe|] s2]; [|exact S0].
      destruct (tplace (snd xe) g p s2) as [[[g1 lc] r] s1] eqn:T0. pose proof (@se_tplace lit lv _ _ _ _ _ _ _ _ T0) as G1.
      apply se_addw, Pn; [exact G1|apply pl_mv].
    - apply se_addw, Pn; [exact S0|apply pl_mv].
    - destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. pose proof (@se_tload lit lv _ _ _ _ Tl) as G2.
      destruct (cellv sg (gid sg, [])) as [[|k cl lam cf]|]; try exact G2. apply se_load; exact G2.
    - apply se_def_new; [exact S0|]. intro d. constructor; [|constructor]. split; [discriminate|]. intros dst src b Q0 _.
      injection Q0 as _ <- _. exists (litid sg). split; [reflexivity|left; lia].
    - apply Pn; [exact S0|]. constructor; [exact Logic.I|apply P1; exact Logic.I].
    - apply Pn; [exact S0|apply P1; exact Logic.I].
    - destruct (alook (ev e) r) as [[|k0 l lam f0]|]; try exact S0.
      destruct k; try (apply Pn; [exact S0|apply P1; exact Logic.I]);
        (apply se_def_new; [try apply se_lease; exact S0|intro d; apply plains; constructor; [exact Logic.I|constructor]]).
    - (* SAcc *) match goal with |- context [tplace e g ?q sg] => destruct (tplace e g q sg) as [[[g1 lc] r] s1] eqn:T0 end. pose proof (@se_tplace lit lv _ _ _ _ _ _ _ _ T0) as G1.
      match goal with |- context [match ?x with AR => _ | _ => _ end] => destruct x end; [|apply se_addw|apply se_addw]; (apply Pn; [exact G1|apply P1; exact Logic.I]).
    - apply se_rets. exact S0.
    - (* SRSet *) exact S0.
    - (* SRPut *)
      match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s7] end; [|exact S0].
      match goal with |- context [rdt ?a ?b ?c s7] => destruct (rdt a b c s7) as [[xe|] s8] end; [|exact S0].
      destruct (fst xe) as [|k0 l0 lam0 fm0]; [exact S0|]. 
      match goal with |- context [if ?c then _ else _] => destruct c end; destruct k0;
        repeat first [exact S0|apply P1; exact Logic.I|apply Pn].
    - (* SRTake *)
      match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s7] end; [|exact S0].
      destruct (cellv sg cl) as [[|k0 l0 lam0 fm0]|]; try exact S0.
      match goal with |- context [tribe_of ?kk] => destruct kk end; try (apply Pn; [exact S0|apply P1; exact Logic.I]);
        (apply se_def_new; [try apply se_lease; exact S0|intro d; apply plains; constructor; [exact Logic.I|constructor]]).
    - destruct (alook (ev e) v) as [[|]|]; try exact S0; apply Pn; [exact S0|apply P1; exact Logic.I].
    - exact S0.
  Qed.
End Atom.

(** the temporaries of a statement *)
Lemma se_temps : forall lit live n0 g, SE lit live g (gtemps n0 g).
Proof. intros. unfold gtemps. apply se_emit, plains. apply Forall_forall. intros x I. apply in_map_iff in I as (c & <- & _).
  intros o. unfold vobj, oobj. lia. Qed.

(* ---------- leaving a scope ---------- *)
Lemma gkill_gen : forall ents e1 g n, vstack g = repeat None n -> length ents <= n -> NoDup (map fst (vm g)) -> NoDup (map fst (eo e1)) ->
  Forall (fun d => dso d = None) ents ->
  let g' := snd (fold_left gk1 ents (e1,g)) in
  exists l, ev_ext g g' l /\
    Forall (fun x => exists o, x = EEnd o /\ forall o', o = oobj o' -> exists d, In d ents /\ alook (eo e1) (dn d) = Some o') l /\
    rslot g' = rslot g /\ stk (bks g') = stk (bks g) /\ nv g' = nv g /\ (forall v c, alook (vm g') v = Some c -> alook (vm g) v = Some c).
Proof.
  induction ents as [|d ents IH]; intros e1 g n Vs Le Nv Ne Fd; cbv zeta.
  - exists []. cbn [fold_left snd]. split; [apply ext_self|]. split; [constructor|]. auto.
  - cbn [fold_left]. inversion Fd as [|? ? Dd Fd']; subst. cbn [length] in Le. destruct n as [|n]; [lia|].
    set (g2 := match alook (eo e1) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
    set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
    set (g4 := gunbind g3 (dn d)).
    assert (E1 : gk1 (e1,g) d = (unbind e1 d, g4)) by reflexivity. rewrite E1.
    assert (A : exists l, ev_ext g g3 l /\ Forall (fun x => exists o, x = EEnd o /\ forall o', o = oobj o' -> alook (eo e1) (dn d) = Some o') l
              /\ vm g3 = vm g /\ vstack g3 = vstack g /\ rslot g3 = rslot g /\ stk (bks g3) = stk (bks g) /\ nv g3 = nv g).
    { assert (B : exists l, ev_ext g g2 l /\ Forall (fun x => exists o, x = EEnd o /\ forall o', o = oobj o' -> alook (eo e1) (dn d) = Some o') l
                  /\ vm g2 = vm g /\ vstack g2 = vstack g /\ rslot g2 = rslot g /\ stk (bks g2) = stk (bks g) /\ nv g2 = nv g).
      { unfold g2. destruct (alook (eo e1) (dn d)) as [oid|] eqn:Eo.
        - exists [EEnd (oobj oid)]. split; [reflexivity|]. split; [|repeat split].
          constructor; [|constructor]. exists (oobj oid). split; [reflexivity|]. intros o' Q. apply oobj_inj in Q. congruence.
        - exists []. split; [apply ext_self|]. split; [constructor|]. repeat split. }
      destruct B as (l & Xl & Fl & V2 & S2 & R2 & K2 & N2).
      unfold g3. destruct (alook (vm g2) (dn d)) as [c|].
      - exists (l ++ [EEnd (vobj c)]). split; [exact (ext_app Xl (eq_refl : ev_ext g2 (emit g2 [EEnd (vobj c)]) [EEnd (vobj c)]))|].
        split; [|repeat split; assumption]. apply Forall_app. split; [exact Fl|]. constructor; [|constructor]. exists (vobj c).
        split; [reflexivity|]. intros o' Q. exfalso. exact (vobj_oobj _ _ Q).
      - exists l. repeat split; assumption. }
    destruct A as (l & Xl & Fl & V3 & S3 & R3 & K3 & N3).
    assert (G4 : evs g4 = evs g3 /\ rslot g4 = rslot g3 /\ stk (bks g4) = stk (bks g3) /\ nv g4 = nv g3 /\
                 vm g4 = adel (vm g) (dn d) /\ vstack g4 = repeat None n).
    { unfold g4, gunbind. rewrite S3, Vs. rewrite repeat_rev. cbn [repeat]. cbn [gset evs rslot bks nv vm vstack restore]. rewrite repeat_rev, V3. repeat split. }
    destruct G4 as (E4 & R4 & K4 & N4 & V4 & S4).
    assert (Eu : eo (unbind e1 d) = adel (eo e1) (dn d)) by (unfold unbind; cbn [eo]; rewrite Dd; reflexivity).
    destruct (IH (unbind e1 d) g4 n S4 ltac:(lia)) as (m & Xm & Fm & Rm & Km & Nm & Vm).
    { rewrite V4. apply Resolve.adel_nd, Nv. }
    { rewrite Eu. apply Resolve.adel_nd, Ne. }
    { exact Fd'. }
    set (g' := snd (fold_left gk1 ents (unbind e1 d, g4))) in *.
    assert (X4 : ev_ext g g4 l) by (unfold ev_ext in *; rewrite E4; exact Xl).
    exists (l ++ m). split; [exact (ext_app X4 Xm)|]. split.
    { apply Forall_app. split.
      - eapply Forall_impl; [|exact Fl]. intros x (o & Q & G). exists o. split; [exact Q|]. intros o' Qo. exists d. split; [left; reflexivity|exact (G o' Qo)].
      - eapply Forall_impl; [|exact Fm]. intros x (o & Q & G). exists o. split; [exact Q|]. intros o' Qo. destruct (G o' Qo) as (d' & I & A).
        exists d'. split; [right; exact I|]. rewrite Eu, Resolve.alook_adel in A by exact Ne. destruct (Nat.eqb (dn d) (dn d')); [discriminate A|exact A]. }
    split; [congruence|]. split; [congruence|]. split; [congruence|]. intros v c H. apply Vm in H. rewrite V4, Resolve.alook_adel in H by exact Nv.
    destruct (Nat.eqb (dn d) v); [discriminate H|exact H].
Qed.

Lemma kill_fold : forall ents e0 sg e' sg', mfold (fun d e => match alook (eo e) (dn d) with
          | Some oid => _ <- kill oid ;; mret (unbind e d)
          | None => mret (unbind e d) end) ents e0 sg = (Some e', sg') ->
  NoDup (map fst (eo e0)) -> Forall (fun d => dso d = None) ents ->
  eret e' = eret e0 /\ nid sg' = nid sg /\ litid sg' = litid sg /\ (forall v o, alook (eo e') v = Some o -> alook (eo e0) v = Some o).
Proof.
  induction ents as [|d ents IH]; intros e0 sg e' sg' H Ne Fd; cbn [mfold] in H.
  - unfold mret in H. injection H as <- <-. auto.
  - inversion Fd as [|? ? Dd Fd']; subst. unfold mbind at 1 in H.
    match type of H with context [match ?m with _ => _ end] => destruct m as [[e2|] s2] eqn:St; [|discriminate H] end.
    assert (A : e2 = unbind e0 d /\ nid s2 = nid sg /\ litid s2 = litid sg).
    { destruct (alook (eo e0) (dn d)) as [oid|].
      - unfold mbind in St. destruct (kill oid sg) as [[u|] s3] eqn:Kl; [|discriminate St]. unfold mret in St. injection St as <- <-.
        destruct (kill_spec _ _ _ _ Kl) as (_ & N & L & _). auto.
      - unfold mret in St. injection St as <- <-. auto. }
    destruct A as (-> & N2 & L2).
    assert (Eu : eo (unbind e0 d) = adel (eo e0) (dn d)) by (unfold unbind; cbn [eo]; rewrite Dd; reflexivity).
    destruct (IH _ _ _ _ H) as (A & B & C & D); [rewrite Eu; apply Resolve.adel_nd, Ne|exact Fd'|].
    split; [exact A|]. split; [congruence|]. split; [congruence|]. intros v o Hv. apply D in Hv. rewrite Eu, Resolve.alook_adel in Hv by exact Ne.
    destruct (Nat.eqb (dn d) v); [discriminate Hv|exact Hv].
Qed.

Lemma uniq : forall (B:btab) o k k', NoDup (map fst B) -> In (o,k) B -> In (o,k') B -> k = k'.
Proof. induction B as [|[a x] B IH]; intros o k k' N H H'; [destruct H|]. cbn [map fst] in N. inversion N as [|? ? Ni Nr]; subst.
  destruct H as [H|H], H' as [H'|H'].
  - congruence.
  - injection H as -> ->. exfalso. apply Ni. apply (in_map fst) in H'. exact H'.
  - injection H' as -> ->. exfalso. apply Ni. apply (in_map fst) in H. exact H.
  - exact (IH _ _ _ Nr H H'). Qed.

(** the result of the exit of a block, as [uexec] computes it *)
Definition blockend (q fr:nat) (K:list (nat*env)) (e:env) (n0:nat) (x:res_) : res_ :=
  match x with
  | ((Some e1, sg1), g1, L1) => let r := kill_decl e1 n0 sg1 in
      let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
      (r, g2, match r with (Some e2, _) => note g2 q None ((fr,e2)::K) L1 | _ => L1 end)
  | bad => bad end.

(** the result objects that a log entry names *)
Lemma esl_note : forall n p l (fr:nat) e K ms (g:ghost), map snd K = map fst (stk (bks g)) ->
  esl (mkE n p l ((fr,e)::K) ms (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))) = rslots g e.
Proof. intros n p l fr e K ms g H. unfold esl, rslots. cbn [ers efr map snd combine flat_map fst]. f_equal. rewrite H.
  generalize (stk (bks g)) as st_. clear. induction st_ as [|x r IH]; [reflexivity|]. cbn [map combine flat_map fst snd]. f_equal. exact IH. Qed.

Section Run.
  Variables (lit:nat) (ALL:tab).

  Lemma exit_pst : forall B g sg L e fr K sc tbl Eb E P P0 q N I g1 e1 sg1 L1 B1 ds,
    incl B B1 -> NoDup (map fst B1) -> LOGB B1 L1 -> incl L L1 -> MK lit g1 -> IDS lit B1 (nid sg1) -> nid sg <= nid sg1 -> litid sg1 = lit ->
    ENVS B1 ((fr,e1)::K) -> LIVE g1 ((fr,e1)::K) -> RSL g1 e1 -> UOUT g1 -> Kok K g1 ->
    (forall v o, alook (eo e1) v = Some o -> alook (eo e) v = Some o \/ (In ((fr,v),Eb) tbl /\ Eb <> 0 /\ ~ In v sc)) ->
    (eret e1 = None -> OWN g1 e1 /\ ALLDONE ALL B1 g1 L1) -> (eret e1 <> None -> SOME_ ALL B1 g1 L1 P0) ->
    LifetimeCoverRun.Inv I (sc ++ names_ ds) g1 e1 -> decl e1 = decl e ++ ds -> Forall (fun d => In (dn d) N /\ dsv d = None /\ dso d = None) ds ->
    (forall v, In v sc -> ~ In v N) -> (forall v, in_force e v = true -> In v sc) -> (forall f, In f K -> fst f < fr) ->
    incl tbl ALL -> P0 <= P -> Eb <= P -> Eb < q ->
    Pst lit ALL B g sg L e fr K sc tbl E P (blockend q fr K e (length (decl e)) ((Some e1, sg1), g1, L1)).
  Proof.
    intros B g sg L e fr K sc tbl Eb E P P0 q N I g1 e1 sg1 L1 B1 ds IB ND Lg IL Mk Ids Ni Lt Env Lv Rs Uo Kk1 New Dn So V D Fd Fr Fc Frs Sub P0P EbP Ebq.
    unfold blockend. cbv zeta. set (n0 := length (decl e)).
    assert (Sk : skipn n0 (decl e1) = ds). { unfold n0. rewrite D, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    assert (Fds : Forall (fun d => dso d = None) (rev ds)). { apply Forall_rev. eapply Forall_impl; [|exact Fd]. intros d (_ & _ & H). exact H. }
    assert (Neo : NoDup (map fst (eo e1))) by exact (proj2 (iv_nd V)).
    assert (Vs : vstack g1 = repeat None (length (decl e) + length (rev ds))). { rewrite (iv_vst V), D, length_app, length_rev. reflexivity. }
    pose proof (@gkill_gen (rev ds) e1 g1 (length (decl e) + length (rev ds)) Vs ltac:(lia) (iv_vnd V) Neo Fds) as G. cbv zeta in G.
    assert (Gk : snd (fold_left gk1 (rev ds) (e1, g1)) = gkill e1 n0 g1) by (rewrite gkill_eq, Sk; reflexivity).
    rewrite Gk in G. destruct G as (l & X & Fl & Rr & Rk & Rn & Rv). set (g' := gkill e1 n0 g1) in *.
    assert (Env1 : ENV B1 fr e1) by exact (Env (fr,e1) (or_introl eq_refl)).
    (* the objects that end here: those of the names that the block declared *)
    assert (Gone : forall o, In (EEnd (oobj o)) l -> exists v, ~ In v sc /\ In (o,(fr,v)) B1 /\ In ((fr,v),Eb) tbl /\ Eb <> 0).
    { intros o I0. rewrite Forall_forall in Fl. destruct (Fl _ I0) as (o0 & Q & H). injection Q as <-. destruct (H o eq_refl) as (d & Id & A).
      apply in_rev in Id. assert (Nsc : ~ In (dn d) sc). { intro J. rewrite Forall_forall in Fd. exact (Fr _ J (proj1 (Fd d Id))). }
      exists (dn d). split; [exact Nsc|]. split; [exact (Env1 _ _ A)|]. destruct (New _ _ A) as [Old|(Tb & Ez & _)]; [|split; assumption].
      exfalso. apply Nsc, Fc. unfold in_force. rewrite Old. apply orb_true_r. }
    assert (Good : Forall (goodend B1) l).
    { apply Forall_forall. intros x Ix. pose proof (proj1 (Forall_forall _ _) Fl x Ix) as (o & -> & H). exists o. split; [reflexivity|].
      intros o' ->. destruct (Gone o' Ix) as (v & _ & Ik & _). eauto. }
    assert (Ends : Forall isEnd l) by exact (goodend_end Good).
    assert (R1 : Reach g1 g') by apply reach_gkill.
    assert (S1 : Reach g0 g') by exact (reach_trans (iv_sync V) R1).
    assert (Mk' : MK lit g') by exact (@mk_ends lit B1 g1 g' l _ X Good Ids Mk).
    assert (Uo' : UOUT g').
    { intros r Ir. unfold susp in Ir. rewrite Rk in Ir. exact (@unf_ends g1 g' l r R1 (iv_sync V) X Ends (Uo r Ir)). }
    assert (Rs' : RSL g' e1).
    { assert (Sl : rslots g' e1 = rslots g1 e1) by (unfold rslots; rewrite Rr, Rk; reflexivity). split; [rewrite Sl; exact (proj1 Rs)|].
      split; [|intros u w c Av1 Bv9; exact (proj2 (proj2 Rs) u w c (Rv _ _ Av1) (Rv _ _ Bv9))].
      intros r Ir. assert (Ir1 : In r (rslots g1 e1)) by (rewrite <- Sl; exact Ir). destruct (proj1 (proj2 Rs) r Ir1) as [A C].
      split; [lia|]. intros v H. exact (C v (Rv _ _ H)). }
    (* ends that were there, and ends that are new *)
    assert (Split : forall i o, nth_error (T g') i = Some (EEnd (oobj o)) ->
              (nth_error (T g1) i = Some (EEnd (oobj o))) \/
              (length (T g1) <= i /\ exists v, In (o,(fr,v)) B1 /\ In ((fr,v),Eb) tbl /\ Eb <> 0)).
    { intros i o H. destruct (@nth_new g1 g' l i _ X H) as [(_ & A)|(Le & A)]; [left; exact A|right]. split; [exact Le|].
      destruct (Gone o A) as (v & _ & Ik & Tb). eauto. }
    assert (Some' : SOME_ ALL B1 g' L1 P).
    { intros i o H. destruct (Split i o H) as [A|(Le & v & Ik & Tb & Ez)].
      - destruct (eret e1) eqn:Er.
        + match type of So with ?A9 -> _ => assert (Nn : A9) by discriminate end. destruct (So Nn i o A) as (k & Ek & K1 & K2 & Kz & [K3|K3]); exists k, Ek; (split; [exact K1|split; [exact K2|split; [exact Kz|]]]).
          * left. exact (@done_mono _ _ _ _ _ _ _ X (incl_refl _) K3).
          * right. exact (@pend_mono g1 g' l i Ek P0 P X Ends P0P K3).
        + destruct (Dn eq_refl) as [_ Ad]. destruct (Ad i o A) as (k & Ek & K1 & K2 & Kz & K3). exists k, Ek. split; [exact K1|]. split; [exact K2|]. split; [exact Kz|].
          left. exact (@done_mono _ _ _ _ _ _ _ X (incl_refl _) K3).
      - exists (fr,v), Eb. split; [exact Ik|]. split; [apply Sub, Tb|]. split; [exact Ez|]. right. split; [exact EbP|]. intros j Hj. rewrite (T_ext X).
        apply derefs_ends; [exact Ends|lia]. }
    destruct (kill_decl e1 n0 sg1) as [[e2|] sg2] eqn:Kd.
    2:{ exists B1. cbn [fst snd]. split; [exact IB|]. split; [exact ND|]. split; [exact Lg|]. split; [exact IL|]. split; [exact Mk'|exact Some']. }
    set (g2 := snapshot e2 sg2 g').
    assert (Ex : kill_decl e1 n0 sg1 = (Some e2, sg2)) by exact Kd.
    destruct (@block_exit _ I sc N g1 e e1 sg1 e2 sg2 ds V D Fd Fr (fun v H => Fc v ltac:(unfold in_force; rewrite H; reflexivity)) Ex) as (V2 & D3 & K2 & Rr2 & N2).
    change (gkill e1 (length (decl e)) g1) with g' in V2, K2, Rr2, N2. change (snapshot e2 sg2 g') with g2 in V2, K2, Rr2, N2.
    unfold kill_decl in Kd. unfold mbind in Kd. rewrite Sk in Kd.
    match type of Kd with context [mfold ?f ?l0 e1 sg1] => destruct (mfold f l0 e1 sg1) as [[e'|] s'] eqn:Mf; [|discriminate Kd] end.
    unfold mret in Kd. injection Kd as <- <-.
    destruct (@kill_fold _ _ _ _ _ Mf Neo Fds) as (Er & En & El & Esub).
    match type of V2 with LifetimeCoverRun.Inv _ _ _ ?x => set (e2 := x) in * end.
    assert (Eo2 : forall v o, alook (eo e2) v = Some o -> alook (eo e1) v = Some o) by (intros v o H; exact (Esub v o H)).
    assert (Er2 : eret e2 = eret e1) by exact Er.
    assert (Te2 : ert e2 = ert e1) by (exact (@TypedStmts.ert_kill_decl _ _ _ _ _ Ex)).
    assert (X2 : ev_ext g1 g2 l) by exact X.
    set (L2 := note g2 q None ((fr,e2)::K) L1).
    assert (IL2 : incl L1 L2) by (apply incl_tl, incl_refl).
    assert (Env2 : ENVS B1 ((fr,e2)::K)).
    { intros f [<-|Jf]; [|apply Env; right; exact Jf]. intros v o H. exact (Env1 _ _ (Eo2 _ _ H)). }
    assert (Lg2 : LOGB B1 L2).
    { intros x [<-|Ix]; [exact Env2|exact (Lg x Ix)]. }
    exists B1. cbn [fst snd]. split; [exact IB|]. split; [exact ND|]. split; [exact Lg2|]. split; [exact (incl_tran IL IL2)|]. split; [exact Mk'|].
    split. { split; [exact (proj1 Ids)|]. intros o k H. rewrite En. exact (proj2 Ids o k H). }
    split; [lia|]. split; [congruence|]. split; [exact Env2|].
    split.
    { intros f v o If H J. rewrite X2 in J. apply in_app_or in J as [J|J].
      - apply in_rev in J. destruct (Gone o J) as (v' & Nsc & Ik & _). destruct If as [<-|If]; cbn [snd] in H.
        + assert (Iv : In v sc). { apply (iv_force V2). unfold in_force. rewrite H. apply orb_true_r. }
          pose proof (@uniq _ _ _ _ (proj1 Ids) Ik (Env1 _ _ (Eo2 _ _ H))) as Q. injection Q as ->. exact (Nsc Iv).
        + pose proof (@uniq _ _ _ _ (proj1 Ids) Ik (Env f (or_intror If) v o H)) as Q. injection Q as Qf _. pose proof (Frs f If). lia.
      - destruct If as [<-|If]; cbn [snd] in H; [exact (Lv (fr,e1) v o (or_introl eq_refl) (Eo2 _ _ H) J)|exact (Lv f v o (or_intror If) H J)]. }
    split. { destruct Rs' as (Rn1 & Rn2 & Rn3). assert (Sl : rslots g2 e2 = rslots g' e1) by (unfold rslots, sblock, nslots; rewrite Te2; reflexivity). split; [rewrite Sl; exact Rn1|]. split; [|exact Rn3]. intros r Ir. rewrite Sl in Ir. exact (Rn2 r Ir). }
    split; [exact Uo'|].
    split.
    { intros v o H. assert (Iv : In v sc). { apply (iv_force V2). unfold in_force. rewrite H. apply orb_true_r. }
      destruct (New _ _ (Eo2 _ _ H)) as [A|(_ & _ & A)]; [left; exact A|destruct (A Iv)]. }
    split.
    2:{ intros Hr i o H. destruct (Some' i o H) as (k & Ek & A1 & A2 & Az & [A3|A3]); exists k, Ek; (split; [exact A1|split; [exact A2|split; [exact Az|]]]).
        - left. exact (@done_mono g' g2 [] L1 L2 i Ek eq_refl IL2 A3).
        - right. exact (@pend_mono g' g2 [] i Ek P P eq_refl (Forall_nil _) (le_n _) A3). }
    intro Hr. rewrite Er2 in Hr. destruct (Dn Hr) as [Own Ad].
    assert (Unf : forall r, In r (rslots g2 e2) -> UNF g2 r).
    { intros r Ir. assert (Ir1 : In r (rslots g1 e1)).
      { replace (rslots g1 e1) with (rslots g2 e2); [exact Ir|]. unfold rslots, sblock, nslots. rewrite Te2. change (rslot g2) with (rslot g'). change (stk (bks g2)) with (stk (bks g')). rewrite Rr, Rk. reflexivity. }
      apply (@unf_ends g1 g' l r R1 (iv_sync V) X Ends). rewrite rslots_split in Ir1. apply in_app_or in Ir1 as [Ir1|Ir1]; [exact (Own r Ir1)|exact (Uo r Ir1)]. }
    split. { intros r Ir. apply Unf. rewrite rslots_split. apply in_or_app. left. exact Ir. }
    intros i o H. destruct (Split i o H) as [A|(Le & v & Ik & Tb & Ez)].
    - destruct (Ad i o A) as (k & Ek & K1 & K3 & Kz & K4). exists k, Ek. split; [exact K1|]. split; [exact K3|]. split; [exact Kz|].
      exact (@done_mono g1 g2 l L1 L2 i Ek X2 IL2 K4).
    - exists (fr,v), Eb. split; [exact Ik|]. split; [apply Sub, Tb|]. split; [exact Ez|].
      assert (Len : length (evs g2) = length (T g2)) by (unfold T; rewrite length_rev; reflexivity).
      assert (Li : i < length (T g2)). { apply nth_error_Some. assert (H2 : nth_error (T g2) i = Some (EEnd (oobj o))) by exact H. rewrite H2. discriminate. }
      set (x1 := mkE (length (evs g2)) q None ((fr,e2)::K) (vm g2 :: map (fun x => f_vm (snd x)) (stk (bks g2))) (rslot g2 :: map (fun x => f_rslot (snd x)) (stk (bks g2)))).
      assert (Kk2 : map snd K = map fst (stk (bks g2))). { change (stk (bks g2)) with (stk (bks g')). rewrite Rk. exact Kk1. }
      exists x1. split; [left; reflexivity|]. split; [unfold x1; cbn [en]; lia|]. split; [unfold x1; cbn [en]; lia|]. split.
      { apply unf_settled; [exact (iv_sync V2)|exact Len|]. intros r Ir. apply Unf. unfold x1 in Ir. rewrite (@esl_note _ _ _ _ _ _ _ _ Kk2) in Ir. exact Ir. }
      split; [|exact Ebq]. intros m Hm. left. change (T g2) with (T g'). rewrite (T_ext X). apply derefs_ends; [exact Ends|lia].
  Qed.
End Run.

(** what a statement that gets stuck had read *)
Lemma se_tstuck : forall lit live s e g sg, SE lit live g (tstuck s e g sg).
Proof. intros lit live s e g sg. unfold tstuck.
  assert (A : SE lit live g (fst (stuck_loci s e g sg))).
  { unfold stuck_loci. destruct s; try apply se_refl;
      (match goal with |- context [tplace e g ?pl sg] => destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:T0; cbn [fst]; exact (@se_tplace lit live _ _ _ _ _ _ _ _ T0) end). }
  destruct (stuck_loci s e g sg) as [g1 l]. cbn [fst] in A. apply se_then; [exact A|]. apply plains, Forall_forall.
  intros x I. apply in_map_iff in I as (lc & <- & _). exact Logic.I. Qed.

Section Main.
  Variables (lit:nat) (ALL:tab).
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> LifetimeCover.Stat h.
  Hypothesis Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h)).

  (** a stretch of safe events, then the same records *)
  Lemma safe_step : forall (live:nat -> Prop) B g g' sg L L' e fr K, SE lit live g g' -> (forall o, live o -> ~ In (EEnd (oobj o)) (evs g)) ->
    Pre lit ALL B g sg L e fr K -> incl L L' ->
    MK lit g' /\ ALLDONE ALL B g' L' /\ (forall o, In (EEnd (oobj o)) (evs g') -> In (EEnd (oobj o)) (evs g)).
  Proof. intros live B g g' sg L L' e fr K (l & X & F) Lv Pr I.
    split; [exact (@mk_safe lit live B g g' l _ X F Lv (ends_done (pr_done Pr)) (pr_ids Pr) (pr_mk Pr))|].
    split; [exact (@done_safe lit ALL live B g g' l L L' X F I (pr_done Pr))|].
    intros o J. rewrite X in J. apply in_app_or in J as [J|J]; [|exact J]. apply in_rev in J. rewrite Forall_forall in F.
    destruct (proj1 (F _ J) o eq_refl). Qed.

  Lemma NoDup_app_disj : forall (a b:list nat) x, NoDup (a ++ b) -> In x a -> In x b -> False.
  Proof. induction a as [|y a IH]; intros b x N Ia Ib; [destruct Ia|]. cbn [app] in N. inversion N as [|? ? Nn Nr]; subst.
    destruct Ia as [->|Ia]; [apply Nn, in_or_app; right; exact Ib|exact (IH _ _ Nr Ia Ib)]. Qed.

  Definition Stops (s:stmt) (x:res_) : Prop := forall e1, fst (fst (fst x)) = Some e1 -> eret e1 <> None -> compound s = true \/ exists v, s = SRet v.

  Lemma leaf_step : forall f s p fr K e g sg L I rt O sc B tbl E P,
    leafp s -> LifetimeCoverRun.Inv I sc g e -> TyE O I rt e -> body_ok Q I rt s -> (forall v, In v (dnums s) -> ~ In v sc) ->
    Pre lit ALL B g sg L e fr K -> (forall v t, s = SObj v t -> incl [((fr,v),E)] tbl) ->
    let x := match exec_s Q (S f) s e sg with
             | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in
                                 ((Some e1, sg1), g1, note g1 (S p) None ((fr,e1)::K) (note g (S p) None ((fr,e)::K) L))
             | (None, sg1) => ((None, sg1), tstuck s e g sg, note g (S p) None ((fr,e)::K) L) end in
    (forall v t, s <> SObj v t) ->
    Pst lit ALL B g sg L e fr K sc tbl E P x /\ Stops s x.
  Proof.
    intros f s p fr K e g sg L I rt O sc B tbl E P Pl V Ty Bo Fr Pr Sub x No.
    assert (Lv : forall o, lv e o -> ~ In (EEnd (oobj o)) (evs g)).
    { intros o (v & H). exact ((pr_live Pr : LIVE _ _) (fr,e) v o (or_introl eq_refl) H). }
    set (L0 := note g (S p) None ((fr,e)::K) L) in *.
    assert (IL0 : incl L L0) by (apply incl_tl, incl_refl).
    assert (Lg0 : LOGB B L0).
    { intros y [<-|Iy]; [exact (pr_env Pr)|exact ((pr_log Pr : LOGB _ _) y Iy)]. }
    destruct (Bo s (st_self s)) as [Wf0 _].
    destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:X.
    2:{ subst x. split; [|intros ? H; discriminate H]. exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|].
        split; [exact Lg0|]. split; [exact IL0|].
        destruct (@safe_step (lv e) B g (tstuck s e g sg) sg L L0 e fr K (@se_tstuck lit (lv e) s e g sg) Lv Pr IL0) as (M & A & _).
        split; [exact M|apply done_some, A]. }
    assert (Nd : forall v t, s <> SDecl v t) by (intros v t ->; exact Pl).
    assert (Nc : leaf s = true) by (destruct s; try reflexivity; destruct Pl).
    pose proof (@leaf_inv _ Q f I rt sc O s e g sg e1 sg1 V Ty Bo Pl X) as LI. cbv zeta in LI. destruct LI as (V1 & D1 & K1 & R1 & N1).
    set (a := atom s e g sg e1 sg1) in *. set (g1 := snapshot e1 sg1 (gtemps (nv g) a)) in *.
    destruct (@leaf_env _ Q f s O I rt e sg e1 sg1 Nc Wf0 No Nd Ty X) as [Eo De].
    destruct (@leaf_Rl _ Q f s e sg e1 sg1 Nc X) as (_ & Nid & Lid & _ & _).
    assert (Se : SE lit (lv e) g g1).
    { eapply se_trans; [exact (@atom_safe lit e Q I rt f s g sg e1 sg1 Pl Wf0 (pr_lit Pr) X)|]. eapply se_trans; [apply se_temps|]. apply se_same. reflexivity. }
    set (L1 := note g1 (S p) None ((fr,e1)::K) L0) in *.
    assert (IL1 : incl L L1) by (apply (incl_tran IL0), incl_tl, incl_refl).
    destruct (@safe_step (lv e) B g g1 sg L L1 e fr K Se Lv Pr IL1) as (M & A & Old).
    pose proof (@atom_grow _ Q I rt f s e g sg e1 sg1 Pl Wf0 X) as Gw. fold a in Gw. destruct Gw as [Gv Gs Gr Gk Gn (l & El & Fl)].
    assert (Ra : Reach g a) by (apply (@atom_reach _ Q (S f) s e g sg e1 sg1 X), sync_even, (iv_sync V)).
    assert (Te1 : ert e1 = ert e) by exact (@TypedStmts.ert_exec _ _ _ _ _ _ _ _ X).
    assert (Sl : rslots g1 e1 = rslots g e) by (unfold rslots, sblock, nslots; rewrite R1, K1, Te1; reflexivity).
    (* a slot that the statement does not fill *)
    assert (Keep : forall r, In r (rslots g e) -> (forall l, s = SRet l -> ~ In r (sblock e (rslot g))) -> UNF g r -> UNF g1 r).
    { intros r Ir Ns U.
      assert (Ua : UNF a r).
      { apply (@unf_fill g a l r Ra (iv_sync V) El U). intros y Iy By. rewrite Forall_forall in Fl.
        assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; apply Nat.odd_spec; exists r; lia).
        destruct (proj1 (proj2 (pr_rsl Pr)) r Ir) as [Lr Nr].
        destruct (proj1 (Fl y Iy) (vobj r) By Od) as [(c & Q0 & Lc)|[(v & Iv & Q0)|(lr & j & Sv & Lj & Q0)]].
        - unfold vobj in Q0. lia.
        - assert (Q1 : r = vc g v) by (unfold vobj in Q0; lia).
          destruct (@leaf_bnd _ Q I rt f s e sg e1 sg1 Pl Wf0 X) as [_ Bd].
          assert (F1 : in_force e1 v = true).
          { unfold in_force. pose proof (Bd v Iv) as C. unfold bnd in C. destruct (alook (ev e1) v); [|congruence]. rewrite orb_true_r. reflexivity. }
          assert (Nob : alook (eo e1) v = None).
          { rewrite Eo. destruct (alook (eo e) v) eqn:Ev; [|reflexivity]. exfalso. apply (@def_typed _ Q I rt s v Bo Iv). apply (iv_objs V). congruence. }
          destruct (iv_has V1 _ F1 Nob) as (c & Hc). change (vm g1) with (vm a) in Hc. rewrite Gv in Hc.
          unfold vc in Q1. rewrite Hc in Q1. subst c. exact (Nr v Hc).
        - apply (Ns lr Sv). assert (Q1 : r = rslot g + j) by (unfold vobj in Q0; lia). unfold sblock. apply in_seq. split; [lia|].
          assert (Lr9 : length lr <= nslots e).
          { pose proof Wf0 as W9. rewrite Sv in W9. cbn [wf_stmt] in W9. apply andb_prop in W9 as [W9 _]. apply Nat.eqb_eq in W9. unfold nslots. rewrite (te_ert Ty). lia. }
          lia. }
      assert (Re : Reach a (gtemps (nv g) a)) by apply reach_gtemps.
      assert (Ug : UNF (gtemps (nv g) a) r).
      { apply (@unf_ends a (gtemps (nv g) a) (map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))) r Re (reach_trans (iv_sync V) Ra) eq_refl); [|exact Ua].
        apply Forall_forall. intros y Iy. apply in_map_iff in Iy as (c & <- & _). eexists. reflexivity. }
      exact Ug. }
    assert (Nv1 : nv g <= nv g1) by exact N1.
    assert (Rs1 : RSL g1 e1).
    { split; [rewrite Sl; exact (proj1 (pr_rsl Pr))|]. split.
      2:{ intros u w c Av1 Bv9. change (vm g1) with (vm a) in Av1, Bv9. rewrite Gv in Av1, Bv9. exact (proj2 (proj2 (pr_rsl Pr)) u w c Av1 Bv9). }
      rewrite Sl. intros r Ir. destruct (proj1 (proj2 (pr_rsl Pr)) r Ir) as [C D]. split; [lia|].
      intros v H. change (vm g1) with (vm a) in H. rewrite Gv in H. exact (D v H). }
    assert (Out : forall r, In r (susp g) -> UNF g1 r).
    { intros r Ir. apply Keep; [rewrite rslots_split; apply in_or_app; right; exact Ir| |exact ((pr_uout Pr : UOUT _) r Ir)]. intros lr _ J.
      pose proof (proj1 (pr_rsl Pr)) as N. rewrite rslots_split in N. exact (@NoDup_app_disj _ _ _ N J Ir). }
    assert (Env1 : ENVS B ((fr,e1)::K)).
    { intros h [<-|Jh]; [|exact ((pr_env Pr : ENVS _ _) h (or_intror Jh))]. intros v o H. cbn [snd fst] in *. rewrite Eo in H. exact ((pr_env Pr : ENVS _ _) (fr,e) (or_introl eq_refl) v o H). }
    assert (Lg1 : LOGB B L1).
    { intros y [<-|Iy]; [exact Env1|exact (Lg0 y Iy)]. }
    split.
    2:{ subst x. intros e2 H Hr. cbn [fst] in H. injection H as <-. right.
        destruct (match s with SRet _ => true | _ => false end) eqn:Sr; [destruct s; try discriminate Sr; eauto|].
        exfalso. apply Hr. destruct (match s with SExit _ => true | _ => false end) eqn:Sx.
        { destruct s; try discriminate Sx. cbn [exec_s] in X. destruct (Nat.eqb _ never_lab); [discriminate X|]. unfold mret in X. injection X as <- _. reflexivity. }
        rewrite <- (eret_none _ (pr_why Pr)). apply (@leaf_eret Q I rt f s e sg e1 sg1 Pl Wf0); [| |exact X]; intros ? ->; [discriminate Sr|discriminate Sx]. }
    subst x. exists B. cbn [fst snd]. change (snapshot e1 sg1 (gtemps (nv g) a)) with g1.
    split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|]. split; [exact Lg1|]. split; [exact IL1|]. split; [exact M|].
    split. { split; [exact (proj1 (pr_ids Pr))|]. intros o k H. pose proof (proj2 (pr_ids Pr) o k H). lia. }
    split; [exact Nid|]. split; [rewrite Lid; exact (pr_lit Pr)|]. split; [exact Env1|].
    split.
    { intros h v o Ih H J. apply Old in J. destruct Ih as [<-|Ih]; cbn [snd] in H; [|exact ((pr_live Pr : LIVE _ _) h v o (or_intror Ih) H J)].
      rewrite Eo in H. exact ((pr_live Pr : LIVE _ _) (fr,e) v o (or_introl eq_refl) H J). }
    split; [exact Rs1|].
    split. { intros r Ir. unfold susp in Ir. rewrite K1 in Ir. exact (Out r Ir). }
    split. { intros v o H. left. rewrite Eo in H. exact H. }
    split.
    - intro Hr. split; [|exact A]. intros r Ir. rewrite (@sblock_ert _ e e1 (rslot g1) Te1), R1 in Ir.
      apply Keep; [rewrite rslots_split; apply in_or_app; left; exact Ir| |exact ((pr_own Pr : OWN _ _) _ Ir)].
      intros v ->. exfalso. exact (@ret_eret Q f v e sg e1 sg1 X Hr).
    - intros _. apply done_some, A.
  Qed.

  (** a new object *)
  Lemma obj_step : forall f v t p fr K e g sg L I sc B tbl E P,
    LifetimeCoverRun.Inv I sc g e -> ~ In v sc -> Pre lit ALL B g sg L e fr K -> incl [((fr,v),E)] tbl ->
    let s := SObj v t in
    let x := match exec_s Q (S f) s e sg with
             | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in
                                 ((Some e1, sg1), g1, note g1 (S p) None ((fr,e1)::K) (note g (S p) None ((fr,e)::K) L))
             | (None, sg1) => ((None, sg1), tstuck s e g sg, note g (S p) None ((fr,e)::K) L) end in
    Pst lit ALL B g sg L e fr K sc tbl E P x /\ Stops s x.
  Proof.
    intros f v t p fr K e g sg L I sc B tbl E P V Nv Pr Sub s x.
    set (L0 := note g (S p) None ((fr,e)::K) L) in *.
    set (i := S (nid sg)).
    set (sg1 := Sem.mkSt (Sem.clk sg) (aset (Sem.objt sg) i (mkObj true [] 0 true [])) i (Sem.gid sg) (Sem.litid sg) (Sem.leases sg) (Sem.nl sg) (Sem.uses sg)
                         (Sem.writes sg) (Sem.dang sg) (Sem.prem sg) (Sem.ch sg) (Sem.nm sg) (Sem.dangx sg) (aset (Sem.otys sg) i t)).
    set (e1 := decl_obj e v i t).
    assert (X : exec_s Q (S f) s e sg = (Some e1, sg1)) by reflexivity.
    subst x. rewrite X. cbv zeta.
    set (a := atom s e g sg e1 sg1). set (g1 := snapshot e1 sg1 (gtemps (nv g) a)).
    assert (En : filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)) = []).
    { change (nv a) with (nv g). rewrite Nat.sub_diag. reflexivity. }
    assert (Ev : evs g1 = evs g). { unfold g1, gtemps. rewrite En. reflexivity. }
    assert (Gt : GT g1 = GT g). { unfold g1, gtemps. rewrite En. reflexivity. }
    assert (Nn : nv g1 = nv g) by reflexivity.
    assert (Vm : vm g1 = adel (vm g) v) by reflexivity.
    assert (Kk : stk (bks g1) = stk (bks g)). { unfold g1, gtemps. rewrite En. reflexivity. }
    assert (Rr : rslot g1 = rslot g) by reflexivity.
    assert (Te1 : ert e1 = ert e) by reflexivity.
    assert (Sl : rslots g1 e1 = rslots g e) by (unfold rslots, sblock, nslots; rewrite Rr, Kk, Te1; reflexivity).
    set (L1 := note g1 (S p) None ((fr,e1)::K) L0).
    assert (IL1 : incl L L1) by (apply (@incl_tran _ L L0); apply incl_tl, incl_refl).
    set (B' := (i,(fr,v)) :: B).
    assert (Fresh : forall o k, In (o,k) B -> o <> i). { intros o k H. pose proof (proj2 (pr_ids Pr) o k H). unfold i. lia. }
    assert (ND : NoDup (map fst B')).
    { cbn [map fst B']. constructor; [|exact (proj1 (pr_ids Pr))]. intro J. apply in_map_iff in J as ([o k] & Qo & J). cbn in Qo. exact (Fresh o k J Qo). }
    assert (IB : incl B B') by (apply incl_tl, incl_refl).
    assert (Env1 : ENVS B' ((fr,e1)::K)).
    { intros h [<-|Jh]; [|intros u o H; right; exact ((pr_env Pr : ENVS _ _) h (or_intror Jh) u o H)]. intros u o H. cbn [fst snd] in *.
      unfold e1, decl_obj in H. cbn [eo] in H. rewrite Resolve.alook_aset in H. destruct (Nat.eqb_spec v u) as [<-|Ne].
      - injection H as <-. left. reflexivity.
      - right. exact ((pr_env Pr : ENVS _ _) (fr,e) (or_introl eq_refl) u o H). }
    assert (Lg0 : LOGB B' L0).
    { intros y [<-|Iy]; intros h Ih u o H; right; [exact ((pr_env Pr : ENVS _ _) h Ih u o H)|exact ((pr_log Pr : LOGB _ _) y Iy h Ih u o H)]. }
    assert (Lg1 : LOGB B' L1).
    { intros y [<-|Iy]; [exact Env1|exact (Lg0 y Iy)]. }
    assert (Ex : ev_ext g g1 []) by exact Ev.
    assert (Te : T g1 = T g) by (unfold T; rewrite Ev; reflexivity).
    assert (Mk1 : MK lit g1). { unfold MK. rewrite Te. exact (pr_mk Pr). }
    assert (Ad : ALLDONE ALL B' g1 L1).
    { intros j o H. rewrite Te in H. destruct ((pr_done Pr : ALLDONE _ _ _ _) j o H) as (k & Ek & A1 & A2 & Az & A3). exists k, Ek. split; [right; exact A1|]. split; [exact A2|]. split; [exact Az|].
      exact (@done_mono g g1 [] L L1 j Ek Ex IL1 A3). }
    assert (Unf : forall r, UNF g r -> UNF g1 r) by (intros r H; unfold UNF; rewrite Gt; exact H).
    split.
    2:{ intros e2 H Hr. cbn [fst] in H. injection H as <-. exfalso. apply Hr. exact (eret_none _ (pr_why Pr)). }
    exists B'. cbn [fst snd]. change (snapshot e1 sg1 (gtemps (nv g) a)) with g1.
    split; [exact IB|]. split; [exact ND|]. split; [exact Lg1|]. split; [exact IL1|]. split; [exact Mk1|].
    assert (Ni : nid sg1 = i) by reflexivity.
    split. { split; [exact ND|]. intros o k [H|H].
      - injection H as <- _. rewrite Ni. pose proof (pr_lo Pr). unfold i. lia.
      - pose proof (proj2 (pr_ids Pr) o k H). rewrite Ni. unfold i. lia. }
    split; [unfold i in Ni; lia|]. split; [exact (pr_lit Pr)|]. split; [exact Env1|].
    split.
    { intros h u o Ih H J. rewrite Ev in J. destruct Ih as [<-|Ih]; cbn [snd] in H; [|exact ((pr_live Pr : LIVE _ _) h u o (or_intror Ih) H J)].
      unfold e1, decl_obj in H. cbn [eo] in H. rewrite Resolve.alook_aset in H. destruct (Nat.eqb_spec v u) as [<-|Ne].
      - injection H as <-. destruct (ends_done (pr_done Pr) _ J) as (k & Ik). exact (Fresh _ _ Ik eq_refl).
      - exact ((pr_live Pr : LIVE _ _) (fr,e) u o (or_introl eq_refl) H J). }
    split.
    { split; [rewrite Sl; exact (proj1 (pr_rsl Pr))|]. split.
      2:{ intros u w c Av1 Bv9. rewrite Vm, Resolve.alook_adel in Av1, Bv9 by exact (iv_vnd V). destruct (Nat.eqb v u); [discriminate Av1|]. destruct (Nat.eqb v w); [discriminate Bv9|].
          exact (proj2 (proj2 (pr_rsl Pr)) u w c Av1 Bv9). }
      rewrite Sl. intros r Ir. destruct (proj1 (proj2 (pr_rsl Pr)) r Ir) as [C D]. split; [lia|].
      intros u H. rewrite Vm, Resolve.alook_adel in H by exact (iv_vnd V). destruct (Nat.eqb v u); [discriminate H|exact (D u H)]. }
    split. { intros r Ir. unfold susp in Ir. rewrite Kk in Ir. apply Unf, ((pr_uout Pr : UOUT _) r Ir). }
    split.
    { intros u o H. unfold e1, decl_obj in H. cbn [eo] in H. rewrite Resolve.alook_aset in H. destruct (Nat.eqb_spec v u) as [<-|Ne]; [right|left; exact H].
      split; [apply Sub; left; reflexivity|exact Nv]. }
    split.
    - intros _. split; [|exact Ad]. intros r Ir. rewrite (@sblock_ert _ e e1 (rslot g1) Te1), Rr in Ir. exact (Unf r ((pr_own Pr : OWN _ _) _ Ir)).
    - intros _. apply done_some, Ad.
  Qed.

  (** a declaration *)
  Lemma sdecl_step : forall f v t fr K e g sg L I sc B tbl E P,
    LifetimeCoverRun.Inv I sc g e -> ~ In v sc -> Pre lit ALL B g sg L e fr K ->
    let s := SDecl v t in
    let x := match exec_s Q (S f) s e sg with
             | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)), L)
             | (None, sg1) => ((None, sg1), tstuck s e g sg, L) end in
    Pst lit ALL B g sg L e fr K sc tbl E P x /\ Stops s x.
  Proof.
    intros f v t fr K e g sg L I sc B tbl E P V Nv Pr s x.
    set (e1 := decl_var e v t).
    assert (X : exec_s Q (S f) s e sg = (Some e1, sg)) by reflexivity.
    subst x. rewrite X.
    set (a := atom s e g sg e1 sg). set (g1 := snapshot e1 sg (gtemps (nv g) a)).
    assert (Se : SE lit (fun _ => False) g g1).
    { eapply se_trans; [apply (@se_same lit (fun _ => False) g a); reflexivity|]. eapply se_trans; [apply se_temps|]. apply se_same. reflexivity. }
    assert (Lv : forall o : nat, False -> ~ In (EEnd (oobj o)) (evs g)) by (intros o []).
    destruct (@safe_step (fun _ => False) B g g1 sg L L e fr K Se Lv Pr (incl_refl _)) as (M & A & Old).
    assert (Vm : vm g1 = aset (vm g) v (nv g)) by reflexivity.
    assert (Kk : stk (bks g1) = stk (bks g)). { change (stk (bks g1)) with (stk (bks (gtemps (nv g) a))). unfold gtemps. rewrite stk_emit. reflexivity. }
    assert (Rr : rslot g1 = rslot g) by reflexivity.
    assert (Te1 : ert e1 = ert e) by reflexivity.
    assert (Sl : rslots g1 e1 = rslots g e) by (unfold rslots, sblock, nslots; rewrite Rr, Kk, Te1; reflexivity).
    assert (Nn : nv g1 = S (nv g)) by reflexivity.
    assert (Unf : forall r, UNF g r -> UNF g1 r).
    { intros r U. assert (Ra : Reach g a) by (apply reach_same; reflexivity).
      assert (Ua : UNF a r) by exact U.
      assert (Re : Reach a (gtemps (nv g) a)) by apply reach_gtemps.
      apply (@unf_ends a (gtemps (nv g) a) (map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))) r Re (reach_trans (iv_sync V) Ra) eq_refl); [|exact Ua].
      apply Forall_forall. intros y Iy. apply in_map_iff in Iy as (c & <- & _). eexists. reflexivity. }
    assert (Neo : NoDup (map fst (eo e))) by exact (proj2 (iv_nd V)).
    assert (Sub : forall u o, alook (eo e1) u = Some o -> alook (eo e) u = Some o).
    { intros u o H. unfold e1, decl_var in H. cbn [eo] in H. rewrite Resolve.alook_adel in H by exact Neo. destruct (Nat.eqb v u); [discriminate H|exact H]. }
    assert (Env1 : ENVS B ((fr,e1)::K)).
    { intros h [<-|Jh]; [|exact ((pr_env Pr : ENVS _ _) h (or_intror Jh))]. intros u o H. exact ((pr_env Pr : ENVS _ _) (fr,e) (or_introl eq_refl) u o (Sub _ _ H)). }
    split.
    2:{ intros e2 H Hr. cbn [fst] in H. injection H as <-. exfalso. apply Hr. exact (eret_none _ (pr_why Pr)). }
    exists B. cbn [fst snd]. change (snapshot e1 sg (gtemps (nv g) a)) with g1.
    split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|]. split; [exact (pr_log Pr)|]. split; [apply incl_refl|]. split; [exact M|].
    split; [exact (pr_ids Pr)|]. split; [apply le_n|]. split; [exact (pr_lit Pr)|]. split; [exact Env1|].
    split.
    { intros h u o Ih H J. apply Old in J. destruct Ih as [<-|Ih]; cbn [snd] in H; [|exact ((pr_live Pr : LIVE _ _) h u o (or_intror Ih) H J)].
      exact ((pr_live Pr : LIVE _ _) (fr,e) u o (or_introl eq_refl) (Sub _ _ H) J). }
    split.
    { split; [rewrite Sl; exact (proj1 (pr_rsl Pr))|]. split.
      2:{ intros u w c Av1 Bv9. rewrite Vm, Resolve.alook_aset in Av1, Bv9. destruct (Nat.eqb_spec v u) as [->|]; destruct (Nat.eqb_spec u w) as [|Nw]; try assumption.
          - destruct (Nat.eqb_spec u w); [assumption|]. injection Av1 as <-. pose proof (iv_lt V _ Bv9). lia.
          - destruct (Nat.eqb_spec v w) as [->|]; [injection Bv9 as <-; pose proof (iv_lt V _ Av1); lia|]. exact (proj2 (proj2 (pr_rsl Pr)) u w c Av1 Bv9). }
      rewrite Sl. intros r Ir. destruct (proj1 (proj2 (pr_rsl Pr)) r Ir) as [C D]. split; [lia|].
      intros u H. rewrite Vm, Resolve.alook_aset in H. destruct (Nat.eqb v u); [injection H as H; lia|exact (D u H)]. }
    split. { intros r Ir. unfold susp in Ir. rewrite Kk in Ir. apply Unf, ((pr_uout Pr : UOUT _) r Ir). }
    split. { intros u o H. left. exact (Sub _ _ H). }
    split.
    - intros _. split; [|exact A]. intros r Ir. rewrite (@sblock_ert _ e e1 (rslot g1) Te1), Rr in Ir. exact (Unf r ((pr_own Pr : OWN _ _) _ Ir)).
    - intros _. apply done_some, A.
  Qed.

  (* ---------- the induction ---------- *)
  Definition SOKc (fu:nat) : Prop :=
    forall s fr p base d K I rt e g sg L O sc B E,
      LifetimeCoverRun.Inv I sc g e -> Kok K g -> TyE O I rt e -> TyH O sg -> body_ok Q I rt s -> nolet s ->
      (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) -> LogOk g L ->
      fu <= d -> fr <= base -> Pre lit ALL B g sg L e fr K -> incl (objs Q d s fr base p E) ALL ->
      let x := uexec Q fu p fr base d K s e g sg L in
      Pst lit ALL B g sg L e fr K sc (objs Q d s fr base p E) E (p + TokenGhost.npos Q d s) x /\ Stops s x.
  Definition LOKc (f:nat) : Prop :=
    forall l fr p base d K I rt e g sg L O sc B E,
      LifetimeCoverRun.Inv I sc g e -> Kok K g -> TyE O I rt e -> TyH O sg -> Forall (body_ok Q I rt) l -> nolet_l l ->
      (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) -> LogOk g L ->
      f <= d -> fr <= base -> Pre lit ALL B g sg L e fr K -> incl (objsl Q d l fr base p E) ALL ->
      Pst lit ALL B g sg L e fr K sc (objsl Q d l fr base p E) E (p + nposl Q d l) (LifetimeCover.ugo Q f fr d K l p base e g sg L).

  Lemma ugo_outs : forall (Q0:prog) f fr d K r p base e g sg L e2,
    fst (fst (fst (LifetimeCover.ugo Q0 f fr d K r p base e g sg L))) = Some e2 -> ewhy e = None -> by_outs (outsl r) (ewhy e2).
  Proof. intros Q0 f fr d K. induction r as [|s r IH]; intros p base e g sg L e2 H N; cbn [LifetimeCover.ugo] in H.
    - cbn [fst] in H. injection H as <-. rewrite N. reflexivity.
    - pose proof (uexec_exec Q0 f p fr base d K s e g sg L) as Ux.
      destruct (uexec Q0 f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1]; [|discriminate H]. cbn [fst snd] in Ux. symmetry in Ux.
      pose proof (@outs_run _ Q0 f s e sg e1 sg1 Ux N) as A. cbn [outsl]. unfold retstop in H. destruct (ewhy e1) as [y|] eqn:Y.
      + cbn [fst] in H. injection H as <-. rewrite Y. destruct (outs s) as [[b e0] t]. destruct (outsl r) as [[b2 e3] t2]. destruct b; cbn [by_outs] in A |- *;
          destruct y; try (apply in_or_app; left; exact A); try (rewrite A; reflexivity); exact A.
      + pose proof (IH _ _ _ _ _ _ _ H Y) as R. destruct (outs s) as [[b e0] t]. cbn [by_outs] in A. rewrite A. destruct (outsl r) as [[b2 e3] t2]. cbn [by_outs] in R |- *.
        destruct (ewhy e2) as [[vs|k]|]; [rewrite R; apply orb_true_r|apply in_or_app; right; exact R|exact R]. Qed.

  Lemma list_c : forall f, SOKc f -> LOKc f.
  Proof.
    intros f IH. unfold LOKc. induction l as [|s r IHr]; intros fr p base d K I rt e g sg L O sc B E V Kk Ty Th Bo Nl Fr Nd Lg Le Fb Pr Sub.
    - cbn [LifetimeCover.ugo]. exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|]. split; [exact (pr_log Pr)|].
      split; [apply incl_refl|]. split; [exact (pr_mk Pr)|]. split; [exact (pr_ids Pr)|]. split; [apply le_n|]. split; [exact (pr_lit Pr)|].
      split; [exact (pr_env Pr)|]. split; [exact (pr_live Pr)|]. split; [exact (pr_rsl Pr)|]. split; [exact (pr_uout Pr)|].
      split. { intros v o H. left. exact H. }
      split. { intros _. split; [exact (pr_own Pr)|exact (pr_done Pr)]. }
      intros _. apply done_some, (pr_done Pr).
    - inversion Bo as [|? ? Bs Br]; subst. inversion Nl as [|? ? Ns Nr]; subst.
      change (dnl (s :: r)) with (dnums s ++ dnl r) in *.
      destruct (@nodup_split _ _ _ Nd) as (Us & Ur & Dj).
      assert (Fs : forall v, In v (dnums s) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
      rewrite objsl_cons in Sub |- *.
      assert (Subs : incl (objs Q d s fr base p (ent s r E)) ALL) by (intros y Hy; apply Sub, in_or_app; left; exact Hy).
      assert (Subr : incl (objsl Q d r fr (base + TokenGhost.nframes Q d s) (p + TokenGhost.npos Q d s) E) ALL) by (intros y Hy; apply Sub, in_or_app; right; exact Hy).
      pose proof (IH s fr p base d K I rt e g sg L O sc B (ent s r E) V Kk Ty Th Bs Ns Fs Us Lg Le Fb Pr Subs) as P1. cbv zeta in P1.
      pose proof (@stmt_inv _ Q Po Qst Qnd f s fr p base d K I rt e g sg L O sc V Kk Ty Th Bs Ns Fs Us Lg) as C1.
      pose proof (@run_typed _ Q Po f p fr base d K s e g sg L I rt O) as Rt.
      assert (Np : p + TokenGhost.npos Q d s <= p + nposl Q d (s::r)) by (unfold nposl; cbn [fold_right]; lia).
      cbn [LifetimeCover.ugo].
      (* a statement that notes its object is left in no way but its end, and what follows it is left in none *)
      assert (Stay : ent s r E = E \/ (exists v t, s = SObj v t) /\ gets_out r = false).
      { destruct s; try (left; reflexivity). cbn [ent]. destruct (gets_out r); [left; reflexivity|right; split; eauto]. }
      pose proof (uexec_exec Q f p fr base d K s e g sg L) as Ux.
      destruct (uexec Q f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [(B1 & I1 & N1 & Lg1 & IL1 & M1 & P1) St];
        destruct C1 as [Lk1 C1]; cbn [fst snd] in *.
      2:{ exists B1. cbn [fst snd]. split; [exact I1|]. split; [exact N1|]. split; [exact Lg1|]. split; [exact IL1|]. split; [exact M1|].
          exact (some_le Np P1). }
      destruct P1 as (Ids & Ni & Li & Env & Lv & Rs & Uo & New & Dn & So).
      assert (Ev : ewhy e1 = None \/ ent s r E = E).
      { destruct Stay as [H|((v & t & ->) & _)]; [right; exact H|left]. cbn [fst snd] in Ux. symmetry in Ux. destruct f as [|f']; [discriminate Ux|].
        exact (eq_trans (@step_why _ Q f' (SObj v t) e sg e1 sg1 eq_refl eq_refl Ux) (pr_why Pr)). }
      assert (New1 : ent s r E = E -> forall v o, alook (eo e1) v = Some o -> alook (eo e) v = Some o \/
                  (In ((fr,v),E) (objs Q d s fr base p (ent s r E) ++ objsl Q d r fr (base + TokenGhost.nframes Q d s) (p + TokenGhost.npos Q d s) E) /\ ~ In v sc)).
      { intros He v o H. destruct (New v o H) as [A|[A C]]; [left; exact A|right; split; [apply in_or_app; left; rewrite He in A |- *; exact A|exact C]]. }
      destruct (retstop s e1) eqn:Rst.
      { exists B1. cbn [fst snd]. split; [exact I1|]. split; [exact N1|]. split; [exact Lg1|]. split; [exact IL1|]. split; [exact M1|].
        split; [exact Ids|]. split; [exact Ni|]. split; [exact Li|]. split; [exact Env|]. split; [exact Lv|]. split; [exact Rs|]. split; [exact Uo|].
        split; [apply New1; destruct Ev as [Ev|Ev]; [unfold retstop in Rst; rewrite Ev in Rst; discriminate Rst|exact Ev]|].
        split; [exact Dn|]. intro H. exact (some_le Np (So H)). }
      assert (Er : eret e1 = None) by exact (eret_none _ (going _ _ Rst)).
      destruct (Dn Er) as [Own Ad].
      destruct (C1 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & Nv1).
      destruct (Rt e1 Bs Ty Th eq_refl) as (O1 & Ty1 & Th1).
      assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
      assert (Fr1 : forall v, In v (dnl r) -> ~ In v (sc ++ names_ ds)).
      { intros v Hv J. apply in_app_or in J as [J|J].
        - exact (Fr v (in_or_app _ _ _ (or_intror Hv)) J).
        - apply in_map_iff in J as (dd & <- & J). rewrite Forall_forall in D2. exact (Dj _ (proj1 (D2 dd J)) Hv). }
      assert (Pr1 : Pre lit ALL B1 g1 sg1 L1 e1 fr K).
      { constructor; try assumption; [exact (going _ _ Rst)|exact (pr_frs Pr)|pose proof (pr_lo Pr); lia]. }
      pose proof (IHr fr (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) d K I rt e1 g1 sg1 L1 O1 (sc ++ names_ ds) B1 E
                    V1 Kk1 Ty1 Th1 Br Nr Fr1 Ur Lk1 Le ltac:(lia) Pr1 Subr) as P2.
      assert (Np2 : p + TokenGhost.npos Q d s + nposl Q d r <= p + nposl Q d (s::r)) by (unfold nposl; cbn [fold_right]; lia).
      destruct P2 as (B2 & I2 & N2 & Lg2 & IL2 & M2 & P2). exists B2. split; [exact (incl_tran I1 I2)|]. split; [exact N2|]. split; [exact Lg2|].
      split; [exact (incl_tran IL1 IL2)|]. split; [exact M2|].
      destruct (fst (fst (fst (LifetimeCover.ugo Q f fr d K r (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) e1 g1 sg1 L1)))) as [e2|] eqn:F2.
      2:{ exact (some_le Np2 P2). }
      destruct P2 as (Ids2 & Ni2 & Li2 & Env2 & Lv2 & Rs2 & Uo2 & New2 & Dn2 & So2).
      split; [exact Ids2|]. split; [lia|]. split; [exact Li2|]. split; [exact Env2|]. split; [exact Lv2|]. split; [exact Rs2|]. split; [exact Uo2|].
      assert (He : ent s r E = E).
      { destruct Stay as [He|[_ G]]; [exact He|]. exfalso. exact (outs_stuck _ _ G (ugo_outs _ _ _ _ _ _ _ _ _ _ _ _ F2 (going _ _ Rst))). }
      split.
      { intros v o H. destruct (New2 v o H) as [A|[A C]]; [exact (New1 He v o A)|right]. split; [apply in_or_app; right; exact A|].
        intro J. apply C, in_or_app. left. exact J. }
      split; [exact Dn2|]. intro H. exact (some_le Np2 (So2 H)).
  Qed.

  (** the exit of a block of a compound statement, from what its list gives *)
  Lemma block_c : forall f, LOKc f ->
    forall l fr p1 base1 d K I rt e g sg sg0 L O sc B E q P tbl N,
      LifetimeCoverRun.Inv I sc g e -> Kok K g -> TyE O I rt e -> TyH O sg0 -> Forall (body_ok Q I rt) l -> nolet_l l ->
      (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) -> LogOk g L -> f <= d -> fr <= base1 ->
      Pre lit ALL B g sg L e fr K -> nid sg0 = nid sg -> litid sg0 = litid sg ->
      incl (objsl Q d l fr base1 p1 (p1 + nposl Q d l)) ALL -> incl (objsl Q d l fr base1 p1 (p1 + nposl Q d l)) tbl -> incl tbl ALL ->
      (forall v, In v (dnl l) -> In v N) -> (forall v, In v sc -> ~ In v N) ->
      p1 + nposl Q d l < q -> p1 + nposl Q d l <= P ->
      Pst lit ALL B g sg L e fr K sc tbl E P (blockend q fr K e (length (decl e)) (LifetimeCover.ugo Q f fr d K l p1 base1 e g sg0 L)).
  Proof.
    intros f LO l fr p1 base1 d K I rt e g sg sg0 L O sc B E q P tbl N V Kk Ty Th Bo Nl Fr Nd Lg Le Fb Pr En El Sub Stbl Tbl SubN ScN Lq LP.
    assert (Pr0 : Pre lit ALL B g sg0 L e fr K).
    { destruct Pr; constructor; try assumption; rewrite ?En, ?El; assumption. }
    set (Eb := p1 + nposl Q d l) in *.
    pose proof (LO l fr p1 base1 d K I rt e g sg0 L O sc B Eb V Kk Ty Th Bo Nl Fr Nd Lg Le Fb Pr0 Sub) as P1.
    pose proof (@list_of _ Q Po f (@stmt_inv _ Q Po Qst Qnd f) l fr p1 base1 d K I rt e g sg0 L O sc V Kk Ty Th Bo Nl Fr Nd Lg) as C1.
    change (@LifetimeCover.ugo _ Q f fr d K) with (LifetimeCover.ugo Q f fr d K) in *.
    destruct (LifetimeCover.ugo Q f fr d K l p1 base1 e g sg0 L) as [[[[e1|] sg1] g1] L1]; destruct P1 as (B1 & I1 & N1 & Lg1 & IL1 & M1 & P1);
      destruct C1 as [Lk1 C1]; cbn [fst snd] in *.
    2:{ unfold blockend. exists B1. cbn [fst snd]. split; [exact I1|]. split; [exact N1|]. split; [exact Lg1|]. split; [exact IL1|].
        split; [exact M1|]. exact (some_le LP P1). }
    destruct P1 as (Ids & Ni & Li & Env & Lv & Rs & Uo & New & Dn & So).
    destruct (C1 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & K1 & R1 & Nv1).
    assert (D2' : Forall (fun d0 => In (dn d0) N /\ dsv d0 = None /\ dso d0 = None) ds).
    { eapply Forall_impl; [|exact D2]. intros dd (A & C). split; [apply SubN, A|exact C]. }
    apply (@exit_pst lit ALL B g sg L e fr K sc tbl Eb E P (p1 + nposl Q d l) q N I g1 e1 sg1 L1 B1 ds I1 N1 Lg1 IL1 M1 Ids ltac:(lia) Li Env Lv Rs Uo ltac:(unfold Kok in *; rewrite K1; exact Kk)).
    - intros v o H. destruct (New v o H) as [A|[A C]]; [left; exact A|right; split; [apply Stbl, A|split; [|exact C]]].
      pose proof (objsl_pos _ _ _ _ _ _ _ _ (in_map fst _ _ A)) as Q1. unfold Eb. lia.
    - exact Dn.
    - exact So.
    - exact V1.
    - exact D1.
    - exact D2'.
    - exact ScN.
    - exact (iv_force V).
    - exact (pr_frs Pr).
    - exact Tbl.
    - exact LP.
    - exact LP.
    - exact Lq.
  Qed.

  (* ---- the call ---- *)
  Lemma rdargs_keeps : forall args ps e sg r s', RunKinds.rdargs args ps e sg = (Some r, s') ->
    eret (snd r) = eret e /\ eo (snd r) = eo e /\ nid s' = nid sg /\ litid s' = litid sg.
  Proof. induction args as [|a args IH]; intros ps e sg r s' H; cbn [RunKinds.rdargs] in H.
    - unfold mret in H. injection H as <- <-. auto.
    - unfold mbind at 1 in H. destruct (rdt e a (tkind (option_map snd (hd_error ps))) sg) as [[xe|] s1] eqn:R; [|discriminate H].
      unfold mbind at 1 in H. match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[yr|] s2] eqn:Y; [|discriminate H] end.
      unfold mret in H. injection H as <- <-. cbn [snd]. destruct (rdt_eret _ _ _ _ R) as (A1&A2&A3&A4). destruct (IH _ _ _ _ _ Y) as (C1&C2&C3&C4).
      repeat split; congruence. Qed.
  Lemma se_targs : forall (live:nat -> Prop) args ps e g sg acc, SE lit live g (fst (targs args ps e g sg acc)).
  Proof. intros live. induction args as [|a args IH]; intros ps e g sg acc; [apply se_refl|]. destruct ps as [|q ps]; [apply se_refl|].
    cbn [targs gfresh].
    match goal with |- context [emit ?g1 ?l] => assert (A : SE lit live g (emit g1 l)) end.
    { apply se_then; [apply se_same; reflexivity|apply plains, pl_mv]. }
    destruct (rdt e a (tkind (Some (snd q))) sg) as [[xe|] s1]; [|exact A]. eapply se_trans; [exact A|apply IH]. Qed.
  Lemma targs_vi : forall args ps e g sg g1 pm, targs args ps e g sg [] = (g1,pm) ->
    forall u w c, alook pm u = Some c -> alook pm w = Some c -> u = w.
  Proof. intros args ps e g sg g1 pm H.
    assert (G : forall args ps e g sg acc g1 pm, targs args ps e g sg acc = (g1,pm) -> (forall u c, alook acc u = Some c -> c < nv g) ->
              (forall u w c, alook acc u = Some c -> alook acc w = Some c -> u = w) -> forall u w c, alook pm u = Some c -> alook pm w = Some c -> u = w).
    { clear. induction args as [|a args IH]; intros ps e g sg acc g1 pm H B I; [cbn [targs] in H; injection H as _ <-; exact I|].
      destruct ps as [|q ps]; [cbn [targs] in H; injection H as _ <-; exact I|]. cbn [targs gfresh] in H.
      match type of H with context [emit ?g0 ?l] => set (g2 := emit g0 l) in H end.
      assert (N2 : nv g2 = S (nv g)) by reflexivity.
      assert (B2 : forall u c, alook (aset acc (fst q) (nv g)) u = Some c -> c < nv g2).
      { intros u c A. rewrite Resolve.alook_aset in A. destruct (Nat.eqb (fst q) u); [injection A as <-; lia|]. pose proof (B u c A). lia. }
      assert (I2 : forall u w c, alook (aset acc (fst q) (nv g)) u = Some c -> alook (aset acc (fst q) (nv g)) w = Some c -> u = w).
      { intros u w c A C. rewrite Resolve.alook_aset in A, C. destruct (Nat.eqb_spec (fst q) u) as [<-|Nu]; destruct (Nat.eqb_spec (fst q) w) as [<-|Nw].
        - reflexivity.
        - injection A as <-. pose proof (B w _ C). lia.
        - injection C as <-. pose proof (B u _ A). lia.
        - exact (I u w c A C). }
      destruct (rdt e a (tkind (Some (snd q))) sg) as [[xe|] s1].
      - exact (IH _ _ _ _ _ _ _ H B2 I2).
      - injection H as _ <-. first [exact I2|exact I]. }
    apply (G _ _ _ _ _ _ _ _ H); intros; discriminate. Qed.
  Lemma kill_all : forall (l:list (nat*nat)) (u:unit) sg u' sg', mfold (fun po (_:unit) => kill (snd po)) l u sg = (Some u', sg') ->
    nid sg' = nid sg /\ litid sg' = litid sg.
  Proof. induction l as [|x l IH]; intros u sg u' sg' H; cbn [mfold] in H.
    - unfold mret in H. injection H as _ <-. auto.
    - unfold mbind at 1 in H. destruct (kill (snd x) sg) as [[w|] s1] eqn:K; [|discriminate H].
      destruct (kill_spec _ _ _ _ K) as (_ & N & L & _). destruct (IH _ _ _ _ H) as (A & C). split; congruence. Qed.
  Lemma filled_lt : forall I sc g e c, LifetimeCoverRun.Inv I sc g e -> RSL g e -> filled (GT g) (vobj c) -> c < nv g.
  Proof. intros I sc g e c V Rs F.
    assert (Od : Nat.odd (vobj c) = true) by (unfold vobj; apply Nat.odd_spec; exists c; lia).
    destruct (iv_cov V Od F) as [(v & c0 & Q0 & A & _)|[(x & Ix & v & c0 & Q0 & A & _)|H]].
    - unfold vobj in Q0. assert (c0 = c) by lia. subst c0. exact (iv_lt V _ A).
    - unfold vobj in Q0. assert (c0 = c) by lia. subst c0. exact (iv_deep V _ _ _ Ix (alook_In _ _ A)).
    - apply in_map_iff in H as (r & Q0 & Ir). unfold vobj in Q0. assert (r = c) by lia. subst r. exact (proj1 (proj1 (proj2 Rs) c Ir)). Qed.

  (** an event that leaves the variable cell [c] as it is *)
  Definition notouch (c:nat) (x:event) : Prop :=
    (exists a, a <> c /\ x = ERead (vloc_ a)) \/ (exists b, b <> c /\ x = EWrite (vloc_ b)) \/
    (exists a b, a <> c /\ b <> c /\ x = ECopy (vloc_ a) (vloc_ b)) \/ (exists a b, a <> c /\ b <> c /\ x = EMove (vloc_ a) (vloc_ b)) \/
    (exists b src tr_, b <> c /\ x = EMake (vloc_ b) src tr_) \/ (exists a, a <> c /\ x = EEnd (vobj a)).
  Lemma notouch_step : forall c i x s, notouch c x -> look (sm (exec1 i x s)) (vobj c, []) = look (sm s) (vobj c, []).
  Proof. intros c i x s H.
    assert (P : forall b, b <> c -> plc s (vloc_ b) = (vobj b, []) /\ pleqb (vobj b, []) (vobj c, []) = false).
    { intros b N. split; [reflexivity|]. unfold pleqb. cbn [fst snd]. replace (Nat.eqb (vobj b) (vobj c)) with false; [reflexivity|].
      symmetry. apply Nat.eqb_neq. unfold vobj. lia. }
    destruct H as [(a & N & ->)|[(b & N & ->)|[(a & b & Na & Nb & ->)|[(a & b & Na & Nb & ->)|[(b & src & tr_ & N & ->)|(a & N & ->)]]]]]; cbn [exec1 sm].
    - reflexivity.
    - destruct (P _ N) as [-> Q1]. change (del (sm s) (vobj b, [])) with (put (sm s) (vobj b, []) None). rewrite TraceProof.look_put, Q1. reflexivity.
    - destruct (P _ Nb) as [-> Q1]. rewrite TraceProof.look_put, Q1. reflexivity.
    - destruct (P _ Nb) as [-> Q1]. destruct (P _ Na) as [-> Q2]. rewrite TraceProof.look_put, Q1. change (del (sm s) (vobj a, [])) with (put (sm s) (vobj a, []) None).
      rewrite TraceProof.look_put, Q2. reflexivity.
    - destruct (P _ N) as [-> Q1]. rewrite TraceProof.look_put, Q1. reflexivity.
    - rewrite TraceProof.look_wipe. unfold isunder, under. cbn [fst snd]. replace (Nat.eqb (vobj a) (vobj c)) with false; [reflexivity|].
      symmetry. apply Nat.eqb_neq. unfold vobj. lia. Qed.
  Lemma notouch_run : forall c l, Forall (notouch c) l -> forall i s, look (sm (run_from i l s)) (vobj c, []) = look (sm s) (vobj c, []).
  Proof. intros c l F. induction F as [|x r H _ IH]; intros i s; cbn [run_from]; [reflexivity|]. rewrite IH. apply notouch_step, H. Qed.
  Lemma move_notouch : forall c a b k tk, a <> c -> b <> c -> Forall (notouch c) (move_ev (vloc_ a) (vloc_ b) k tk).
  Proof. intros c a b k tk Na Nb. unfold move_ev. destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k;
    repeat (apply Forall_cons); try apply Forall_nil; unfold notouch; eauto 12. Qed.

  (** the conversion of the returned value: quiet for the entry that names the variable it goes into *)
  Lemma conv_quiet : forall t rs c k tk (x1:lentry) e3 (fr:nat) K (vv:nat) vms y l,
    rs <> c -> efr x1 = (fr,e3) :: K -> evms x1 = vms -> (exists m0 ms, vms = m0 :: ms /\ alook m0 vv = Some c) ->
    alook (ev e3) vv = Some y -> ((forall k', tk = Some k' -> kd_decays k k' = true -> k' <> KR -> OriginGhost.managedv y = Some l)) ->
    forall rest, Forall (notouch c) rest ->
    let full := t ++ move_ev (vloc_ rs) (vloc_ c) k tk ++ rest in
    en x1 = length full -> forall m, length t <= m < length t + length (move_ev (vloc_ rs) (vloc_ c) k tk) -> Quiet full x1 m.
  Proof.
    intros t rs c k tk x1 e3 fr K vv vms y l Ne Ef Ev (m0 & ms & Vm & Lm) Ey Man rest Nt full En m Hm.
    (* the only event that reads through is a making *)
    assert (Quiets : forall ev0, nth_error full m = Some ev0 ->
              (forall l0, In l0 (map fst (main_accs ev0)) -> ~ In Dr (snd l0)) -> Quiet full x1 m).
    { intros ev0 N H. left. unfold derefs, loci. rewrite N. induction (map fst (main_accs ev0)) as [|[o sp] r IH]; [reflexivity|].
      cbn [flat_map]. rewrite IH by (intros l0 I; apply H; right; exact I). rewrite app_nil_r.
      assert (Nd : ~ In Dr sp) by (exact (H (o,sp) (or_introl eq_refl))).
      unfold derefs_l, evl. cbn [fst snd]. assert (G : forall sp0 s0 p0 ds, ~ In Dr sp0 -> exists p1, eval s0 sp0 p0 ds = Some (p1, ds)).
      { induction sp0 as [|[n|] sp0 IH0]; intros s0 p0 ds H0; cbn [eval]; [eauto| |exfalso; apply H0; left; reflexivity].
        apply IH0. intro J. apply H0. right. exact J. }
      destruct (G sp (st full m) (o, []) [] Nd) as (p1 & ->). reflexivity. }
    assert (Plain : forall mv, full = t ++ mv ++ rest -> length t <= m < length t + length mv ->
              Forall (fun ev0 => forall l0, In l0 (map fst (main_accs ev0)) -> ~ In Dr (snd l0)) mv -> Quiet full x1 m).
    { intros mv Fq Hm2 F.
      assert (Hn : nth_error mv (m - length t) <> None) by (apply nth_error_Some; lia).
      destruct (nth_error mv (m - length t)) as [ev0|] eqn:N; [|congruence].
      apply (Quiets ev0); [rewrite Fq, nth_error_app2 by lia; rewrite nth_error_app1 by lia; exact N|].
      apply nth_error_In in N. rewrite Forall_forall in F. exact (F _ N). }
    set (k0 := match tk with Some k' => if kd_decays k k' then k' else k | None => k end).
    assert (Cases : (Forall (fun ev0 => forall l0, In l0 (map fst (main_accs ev0)) -> ~ In Dr (snd l0)) (move_ev (vloc_ rs) (vloc_ c) k tk)) \/
              (move_ev (vloc_ rs) (vloc_ c) k tk = [EMake (vloc_ c) (vobj rs, [Dr]) (tribe_of k0)] /\
               exists k', tk = Some k' /\ kd_decays k k' = true /\ k' <> KR)).
    { unfold move_ev, k0. destruct tk as [k'|]; [destruct (kd_decays k k') eqn:D|]; try (destruct k'); destruct k; try discriminate D;
        try (left; repeat constructor; cbn; intros l0 J; repeat (destruct J as [<-|J]; [intros []|]); destruct J);
        right; (split; [reflexivity|eexists; split; [reflexivity|split; [first [reflexivity|exact D]|discriminate]]]). }
    destruct Cases as [F|(Mv & k' & Et & Dk & Nr)].
    { exact (Plain _ eq_refl Hm F). }
    assert (Fq : full = t ++ EMake (vloc_ c) (vobj rs, [Dr]) (tribe_of k0) :: rest) by (unfold full; rewrite Mv; reflexivity).
    assert (Em : m = length t) by (rewrite Mv in Hm; cbn [length] in Hm; lia). subst m.
    right. exists c, (vobj rs, [Dr]), (tribe_of k0), (vobj c, []). split.
    { rewrite Fq, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
    split.
    { exists fr, e3, m0, vv, y, l, c. rewrite Ef, Ev, Vm. split; [left; reflexivity|]. split; [exact Ey|].
      split; [exact (Man k' Et Dk Nr)|]. split; [exact Lm|reflexivity]. }
    rewrite En, firstn_all. unfold tmem, st. rewrite firstn_all, Fq.
    assert (Run : forall a i s0 b, run_from i (a ++ b) s0 = run_from (i + length a) b (run_from i a s0)).
    { induction a as [|x a IHa]; intros i s0 b; cbn [app run_from length]; [rewrite Nat.add_0_r; reflexivity|]. rewrite IHa. f_equal. lia. }
    rewrite Run. cbn [run_from Nat.add]. rewrite (@notouch_run c rest Nt). cbn [exec1 sm]. unfold vloc_ at 1. unfold plc at 1, evl. cbn [fst snd eval]. unfold put.
    cbn [look]. unfold pleqb. cbn [fst snd]. rewrite Nat.eqb_refl. reflexivity.
  Qed.

  Lemma move_bare : forall src c k tk, Forall (fun x => forall o, In o (bare_dst x) -> o = vobj c) (move_ev src (vloc_ c) k tk).
  Proof. intros src c k tk. unfold move_ev. destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k;
    repeat (apply Forall_cons); try apply Forall_nil; cbn; intros o J; repeat (destruct J as [<-|J]; [reflexivity|]); destruct J. Qed.

  (** the events of the receivers: one move per (receiver, result object) pair *)
  Fixpoint mvl (g:ghost) (e1:env) (rs i:nat) (xs:list nat) (vals:list val) : list event :=
    match xs, vals with
    | x :: xr, r :: rr => (match r with VRef k _ _ _ => move_ev (vloc_ (rs+i)) (vloc_ (vc g x)) k (vtk e1 x) | _ => [] end) ++ mvl g e1 rs (S i) xr rr
    | _, _ => []
    end.
  Lemma recv_mvl : forall g e1 rs xs i vals g9, vm g9 = vm g ->
    let g' := recv_evs g9 e1 rs i xs vals in
    ev_ext g9 g' (mvl g e1 rs i xs vals) /\ vm g' = vm g9 /\ rslot g' = rslot g9 /\ stk (bks g') = stk (bks g9) /\ nv g' = nv g9 /\ Reach g9 g'.
  Proof. intros g e1 rs. induction xs as [|x xr IH]; intros i vals g9 Vq g'.
    { assert (Z : g' = g9 /\ mvl g e1 rs i [] vals = []) by (unfold g'; destruct vals; split; reflexivity). destruct Z as [-> ->].
      split; [apply ext_self|]. repeat (split; [reflexivity|]). apply reach_refl. }
    destruct vals as [|y rr].
    { unfold g'. cbn [recv_evs mvl]. split; [apply ext_self|]. repeat (split; [reflexivity|]). apply reach_refl. }
    unfold g'. cbn [recv_evs mvl]. destruct y as [|k l lam fm].
    { destruct (IH (S i) rr g9 Vq) as (A & B & C & D & F & G). cbn [app]. auto 8. }
    assert (Vc : vc g9 x = vc g x) by (unfold vc; rewrite Vq; reflexivity). rewrite Vc. change (rloc rs i) with (vloc_ (rs + i)).
    set (mv := move_ev (vloc_ (rs + i)) (vloc_ (vc g x)) k (vtk e1 x)).
    destruct (IH (S i) rr (emit g9 mv) Vq) as (A & B & C & D & F & G).
    split; [exact (@ext_app g9 (emit g9 mv) _ mv _ eq_refl A)|]. split; [exact B|]. split; [exact C|]. split; [rewrite D; apply stk_emit|]. split; [exact F|].
    eapply reach_trans; [apply (@reach_always g9 mv), always_move|exact G]. Qed.
  Lemma mvl_plain : forall g e1 rs xs i vals, Forall plain_ev (mvl g e1 rs i xs vals).
  Proof. intros g e1 rs. induction xs as [|x xr IH]; intros i [|y rr]; cbn [mvl]; try constructor.
    apply Forall_app. split; [|apply IH]. destruct y; [constructor|apply pl_move]. Qed.
  Lemma mvl_bare : forall g e1 rs xs i vals, Forall (fun ev0 => forall o, In o (bare_dst ev0) ->
      exists j x y, nth_error xs j = Some x /\ nth_error vals j = Some y /\ o = vobj (vc g x)) (mvl g e1 rs i xs vals).
  Proof. intros g e1 rs. induction xs as [|x xr IH]; intros i [|y rr]; cbn [mvl]; try constructor. apply Forall_app. split.
    - destruct y as [|k l lam fm]; [constructor|]. eapply Forall_impl; [|apply (move_bare (vloc_ (rs+i)) (vc g x) k (vtk e1 x))].
      intros ev0 H o Io. exists 0, x, (VRef k l lam fm). cbn [nth_error]. auto.
    - eapply Forall_impl; [|exact (IH (S i) rr)]. intros ev0 H o Io. destruct (H o Io) as (j & z & w_ & A & B & C). exists (S j), z, w_. auto. Qed.
  Lemma mvl_notouch : forall g e1 rs c xs i vals, c < rs -> (forall j x y, nth_error xs j = Some x -> nth_error vals j = Some y -> vc g x <> c) ->
    Forall (notouch c) (mvl g e1 rs i xs vals).
  Proof. intros g e1 rs c. induction xs as [|x xr IH]; intros i [|y rr] Lt H; cbn [mvl]; try constructor. apply Forall_app. split.
    - destruct y as [|k l lam fm]; [constructor|]. apply move_notouch; [lia|exact (H 0 x (VRef k l lam fm) eq_refl eq_refl)].
    - apply IH; [exact Lt|]. intros j z w_ A B. exact (H (S j) z w_ A B). Qed.
  Lemma end_quiet : forall t tail x1 m, Forall (fun ev0 => exists o, ev0 = EEnd o) tail -> length t <= m -> Quiet (t ++ tail) x1 m.
  Proof. intros t tail x1 m F L. left. unfold derefs, loci. rewrite nth_error_app2 by exact L. destruct (nth_error tail (m - length t)) as [ev0|] eqn:N; [|reflexivity].
    apply nth_error_In in N. rewrite Forall_forall in F. destruct (F _ N) as (o & ->). reflexivity. Qed.
  Lemma mvl_quiet : forall (g:ghost) e1 rs x1 e3 fr K ms xs i vals t tail,
    efr x1 = (fr,e3) :: K -> evms x1 = vm g :: ms -> VI g -> NoDup xs ->
    (forall j x y, nth_error xs j = Some x -> nth_error vals j = Some y -> alook (vm g) x = Some (vc g x) /\ vc g x < rs) ->
    (forall j x k l lam fm, nth_error xs j = Some x -> nth_error vals j = Some (VRef k l lam fm) -> alook (ev e3) x = Some (conv (vtk e1 x) (VRef k l lam fm))) ->
    Forall (fun ev0 => exists a, ev0 = EEnd (vobj a) /\ rs <= a) tail ->
    let full := t ++ mvl g e1 rs i xs vals ++ tail in
    en x1 = length full -> forall m, length t <= m < length full -> Quiet full x1 m.
  Proof. intros g e1 rs x1 e3 fr K ms. induction xs as [|x xr IH]; intros i vals t tail Ef Ev Nf Nd Hr Hv Ht full En m Hm.
    all: assert (Ht2 : Forall (fun ev0 => exists o, ev0 = EEnd o) tail) by (eapply Forall_impl; [|exact Ht]; intros ev0 (a & -> & _); eauto).
    { assert (Z : mvl g e1 rs i [] vals = []) by (destruct vals; reflexivity). unfold full. rewrite Z. apply end_quiet; [exact Ht2|lia]. }
    destruct vals as [|y rr]; [unfold full; cbn [mvl app]; apply end_quiet; [exact Ht2|lia]|].
    inversion Nd as [|? ? Nx Ndr]; subst.
    assert (Hr' : forall j z w_, nth_error xr j = Some z -> nth_error rr j = Some w_ -> alook (vm g) z = Some (vc g z) /\ vc g z < rs)
      by (intros j z w_; exact (Hr (S j) z w_)).
    assert (Hv' : forall j z k l lam fm, nth_error xr j = Some z -> nth_error rr j = Some (VRef k l lam fm) -> alook (ev e3) z = Some (conv (vtk e1 z) (VRef k l lam fm)))
      by (intros j z k l lam fm; exact (Hv (S j) z k l lam fm)).
    destruct y as [|k l lam fm].
    { assert (Z : full = t ++ mvl g e1 rs (S i) xr rr ++ tail) by reflexivity.
      rewrite Z in En, Hm |- *. exact (IH (S i) rr t tail Ef Ev Nf Ndr Hr' Hv' Ht En m Hm). }
    set (c := vc g x). set (mv := move_ev (vloc_ (rs + i)) (vloc_ c) k (vtk e1 x)).
    destruct (Hr 0 x (VRef k l lam fm) eq_refl eq_refl) as [Ax Lx]. fold c in Ax, Lx.
    assert (Fq : full = t ++ mv ++ (mvl g e1 rs (S i) xr rr ++ tail)).
    { unfold full. cbn [mvl]. fold c. fold mv. rewrite <- app_assoc. reflexivity. }
    assert (Rest : Forall (notouch c) (mvl g e1 rs (S i) xr rr ++ tail)).
    { apply Forall_app. split.
      - apply mvl_notouch; [exact Lx|]. intros j z w_ A B Eq. destruct (Hr' j z w_ A B) as [Az _]. rewrite Eq in Az.
        apply Nx. rewrite (Nf x z c Ax Az). exact (nth_error_In _ _ A).
      - eapply Forall_impl; [|exact Ht]. intros ev0 (a & -> & La). right. right. right. right. right. exists a. split; [lia|reflexivity]. }
    destruct (le_lt_dec (length t + length mv) m) as [Ge|Lt].
    - assert (Fq2 : full = (t ++ mv) ++ mvl g e1 rs (S i) xr rr ++ tail) by (rewrite Fq, <- app_assoc; reflexivity).
      rewrite Fq2 in En, Hm |- *. apply (IH (S i) rr (t ++ mv) tail Ef Ev Nf Ndr Hr' Hv' Ht En m). rewrite (length_app t mv). lia.
    - rewrite Fq in En |- *. apply (@conv_quiet t (rs+i) c k (vtk e1 x) x1 e3 fr K x (evms x1) (conv (vtk e1 x) (VRef k l lam fm)) l).
      + lia.
      + exact Ef.
      + reflexivity.
      + exists (vm g), ms. split; [exact Ev|exact Ax].
      + exact (Hv 0 x k l lam fm eq_refl eq_refl).
      + intros k' Et Dk Nr'. unfold conv. rewrite Et, Dk. destruct k'; try (exfalso; apply Nr'; reflexivity); reflexivity.
      + exact Rest.
      + exact En.
      + unfold mv in Lt. lia.
  Qed.
  Lemma recvs_eret_ : forall xs vals e s e3 s', recvs e xs vals s = (Some e3, s') -> eret e3 = eret e.
  Proof. induction xs as [|x r IH]; intros vals e s e3 s' H; [cbn [recvs] in H; unfold mret in H; injection H as <- _; reflexivity|].
    destruct vals as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as <- _; reflexivity|]. unfold mbind in H.
    destruct (define e x y s) as [[e2|] s2] eqn:Df; [|discriminate H]. rewrite (IH _ _ _ _ _ H). exact (define_eret _ _ _ _ Df). Qed.
  Lemma recvs_vals : forall xs vals e s e3 s', NoDup xs -> recvs e xs vals s = (Some e3, s') ->
    (forall z, ~ In z xs -> alook (ev e3) z = alook (ev e) z) /\
    (forall j x y, nth_error xs j = Some x -> nth_error vals j = Some y -> alook (ev e3) x = Some (conv (vtk e x) y) /\ in_force e x = true).
  Proof. induction xs as [|x r IH]; intros vals e s e3 s' Nd H.
    { cbn [recvs] in H. unfold mret in H. injection H as <- _. split; [reflexivity|]. intros [|j] z w_ A; discriminate A. }
    destruct vals as [|y rr].
    { cbn [recvs] in H. unfold mret in H. injection H as <- _. split; [reflexivity|]. intros [|j] z w_ _ B; discriminate B. }
    cbn [recvs] in H. unfold mbind in H. destruct (define e x y s) as [[e2|] s2] eqn:Df; [|discriminate H].
    inversion Nd as [|? ? Nx Ndr]; subst. destruct (IH _ _ _ _ _ Ndr H) as [Keep Got].
    assert (Fc : in_force e x = true /\ e2 = env_set e x (conv (vtk e x) y)).
    { unfold define in Df. destruct (in_force e x); [|discriminate Df]. unfold mret in Df. injection Df as <- _. auto. }
    destruct Fc as [Fc E2]. split.
    - intros z Nz. rewrite (Keep z (fun J => Nz (or_intror J))), E2. cbn [env_set ev]. rewrite Resolve.alook_aset.
      destruct (Nat.eqb_spec x z) as [->|]; [exfalso; apply Nz; left; reflexivity|reflexivity].
    - intros [|j] z w_ A B; cbn [nth_error] in A, B.
      + injection A as <-. injection B as <-. split; [|exact Fc]. rewrite (Keep x Nx), E2. cbn [env_set ev]. rewrite Resolve.alook_aset, Nat.eqb_refl. reflexivity.
      + destruct (Got j z w_ A B) as [G F]. assert (Vt : vtk e2 z = vtk e z) by (rewrite E2; reflexivity). rewrite Vt in G. split; [exact G|].
        destruct (@define_mod _ _ _ _ _ _ Df) as [Md _]. exact (LifetimeCover.m_force Md _ F). Qed.

  Lemma call_c : forall f, SOKc f ->
    forall v gn args fr p base d K I rt e g sg L O sc B E,
      LifetimeCoverRun.Inv I sc g e -> Kok K g -> TyE O I rt e -> TyH O sg -> body_ok Q I rt (SCall v gn args) -> LogOk g L ->
      S f <= d -> fr <= base -> Pre lit ALL B g sg L e fr K -> incl (objs Q d (SCall v gn args) fr base p E) ALL ->
      let x := uexec Q (S f) p fr base d K (SCall v gn args) e g sg L in
      Pst lit ALL B g sg L e fr K sc (objs Q d (SCall v gn args) fr base p E) E (p + TokenGhost.npos Q d (SCall v gn args)) x /\
      Stops (SCall v gn args) x.
  Proof.
    intros f IH v gn args fr p base d K I rt e g sg L O sc B E V Kk Ty Th Bo Lg Le Fb Pr Sub x.
    pose proof (list_c IH) as LO.
    set (tbl := objs Q d (SCall v gn args) fr base p E) in *.
    set (P := p + TokenGhost.npos Q d (SCall v gn args)).
    assert (Lv : forall o, lv e o -> ~ In (EEnd (oobj o)) (evs g)).
    { intros o (u & H). exact ((pr_live Pr : LIVE _ _) (fr,e) u o (or_introl eq_refl) H). }
    subst x. cbn [uexec]. destruct (find_fn Q gn) as [callee|] eqn:Fg.
    2:{ split; [|intros ? H; discriminate H]. exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|].
        split; [exact (pr_log Pr)|]. split; [apply incl_refl|]. split; [exact (pr_mk Pr)|]. apply done_some, (pr_done Pr). }
    destruct (Bo _ (st_self _)) as (Wx & _). cbn [wf_stmt] in Wx. rewrite Fg in Wx.
    apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln. apply Nat.leb_le in Ld.
    assert (Ndd : NoDup v).
    { clear - NdR. induction v as [|a r IH]; [constructor|]. cbn [nodup_b] in NdR. apply andb_prop in NdR as [A B]. constructor; [|exact (IH B)].
      intro J. apply negb_true_iff in A. assert (T_ : smem_ a r = true) by (apply existsb_exists; exists a; split; [exact J|apply Nat.eqb_refl]). congruence. }
    match goal with |- context [targs args (params callee) e g sg []] =>
      match goal with |- context [match ?m args (params callee) e sg with _ => _ end] => change (m args (params callee) e sg) with (RunKinds.rdargs args (params callee) e sg) end end.
    set (L0 := note g (S p) None ((fr,e)::K) L).
    assert (IL0 : incl L L0) by (apply incl_tl, incl_refl).
    assert (Lg0 : LogOk g L0) by (eapply log_note; eassumption).
    assert (Lb0 : LOGB B L0).
    { intros y [<-|Iy]; [exact (pr_env Pr)|exact ((pr_log Pr : LOGB _ _) y Iy)]. }
    destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Tg.
    destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] sg1] eqn:Ra.
    2:{ split; [|intros ? H; discriminate H]. exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|].
        split; [exact Lb0|]. split; [exact IL0|].
        destruct (@safe_step (lv e) B g (tstuck (SCall v gn args) e g sg) sg L L0 e fr K (@se_tstuck lit (lv e) _ e g sg) Lv Pr IL0) as (M & A & _).
        split; [exact M|apply done_some, A]. }
    pose proof (@Qnd _ _ Fg) as Np. pose proof (@Qst _ _ Fg) as Sc. pose proof (@Po _ _ Fg) as Fo.
    destruct (@targs_spec args (params callee) e g sg [] ae sg1 Ra Np (NoDup_nil _) (iv_sync V))
      as (Tr & Tv & Trs & Tk & Tn & Tnd & Tp & _ & Th2 & Tf).
    pose proof (se_targs (lv e) args (params callee) e g sg []) as Se1.
    rewrite Tg in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf, Se1. cbn [fst snd] in Tr, Tv, Trs, Tk, Tn, Tnd, Tp, Th2, Tf, Se1.
    destruct (rdargs_typed Ln Wa Ty Th Ra) as (Ty1 & Hs1 & Pv).
    destruct (@args_env _ O _ _ args (params callee) e sg ae sg1 Ln Wa Ty Th Ra) as (M1 & _).
    pose proof (@bnd_rdargs args (params callee) e sg ae sg1 Ra) as B1.
    destruct (rdargs_keeps _ _ _ _ Ra) as (Er1 & Eo1 & Ni1 & Li1).
    set (e1 := snd ae) in *.
    unfold gfreshn. cbv zeta.
    set (nb := Nat.max 1 (length (ret_tys (ret callee)))).
    assert (Nb1 : 1 <= nb) by (unfold nb; lia).
    assert (Te1 : ert e1 = ert e) by exact (@TypedStmts.ert_rdargs _ _ _ _ _ _ Ra).
    set (rs := nv g1).
    match goal with |- context [set_stk ?a ?k] => set (gin := set_stk a k) end.
    set (nv0 := bind_params (combine (params callee) (fst ae)) []).
    set (ne0 := mkEnv nv0 [] [] None (frame_ti Q callee) (ret callee)).
    match goal with |- context [?go (body callee) (S p) (S base) ne0 gin sg1 ?LL] =>
      change (go (body callee) (S p) (S base) ne0 gin sg1 LL) with (LifetimeCover.ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 LL) end.
    set (pns := map fst (params callee)).
    destruct (@bind_spec (combine (params callee) (fst ae)) [] (NoDup_nil _)) as (Bnd & Bkeys). fold nv0 in Bnd, Bkeys.
    assert (Comb : forall (ps:list (nat*ty)) (vs:list val) u, In u (map pname (combine ps vs)) -> In u (map fst ps)).
    { induction ps as [|y ps IHps]; intros vs u H; [destruct H|]. destruct vs as [|v0 vs]; [destruct H|]. destruct H as [<-|H]; [left; reflexivity|right; eauto]. }
    assert (Bin : forall u, bnd ne0 u -> In u (map pname (combine (params callee) (fst ae)))).
    { intros u H. destruct (Bkeys u H) as [I0|I0]; [exact I0|destruct I0; reflexivity]. }
    assert (Fin : forall u, in_force ne0 u = true -> bnd ne0 u).
    { intros u H. unfold in_force, in_decl in H. change (decl ne0) with (@nil dent) in H. change (ev ne0) with nv0 in H. change (eo ne0) with (@nil (nat*nat)) in H.
      cbn [existsb alook orb] in H. unfold bnd. change (ev ne0) with nv0. destruct (alook nv0 u); [discriminate|discriminate H]. }
    assert (Rgin : Reach g gin) by (eapply reach_trans; [exact Tr|apply reach_same; reflexivity]).
    assert (Ngin : nv gin = nb + nv g1) by reflexivity.
    assert (Kgin : stk (bks gin) = (e1, frame_of g) :: stk (bks g)) by reflexivity.
    assert (Vc : LifetimeCoverRun.Inv (infer Q callee) pns gin ne0).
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
      - intros y u c Ix Ic. rewrite Kgin in Ix. destruct Ix as [<-|Ix].
        + cbn [snd f_vm frame_of] in Ic. pose proof (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) Ic)). lia.
        + pose proof (iv_deep V _ _ _ Ix Ic). lia.
      - intros o Od F. change (GT gin) with (GT g1) in F. destruct (Tf o Od F) as [F0|(u & c & -> & A & C)].
        + right. destruct (iv_cov V Od F0) as [(v0 & c & Q0 & A & C)|[(y & Ix & H)|H]].
          * left. exists (e1, frame_of g). split; [rewrite Kgin; left; reflexivity|]. exists v0, c.
            split; [exact Q0|]. split; [exact A|exact (B1 v0 C)].
          * left. exists y. split; [rewrite Kgin; right; exact Ix|exact H].
          * right. rewrite (rslots_split gin ne0), map_app. apply in_or_app. right. unfold susp. rewrite Kgin. cbn [flat_map fst snd frame_of f_rslot].
            rewrite (@sblock_ert _ e e1 (rslot g) Te1). fold (susp g). rewrite <- rslots_split. exact H.
        + left. exists u, c. split; [reflexivity|]. split; [exact A|]. unfold bnd. change (ev ne0) with nv0.
          assert (G : forall l (acc:list (nat*val)), In u (map pname l) \/ alook acc u <> None -> alook (bind_params l acc) u <> None).
          { unfold bind_params. induction l as [|pv l IHl]; intros acc H; [destruct H as [[]|H]; exact H|].
            cbn [fold_left]. apply IHl. destruct H as [[H|H]|H].
            - right. rewrite Resolve.alook_aset. unfold pname in H. rewrite H, Nat.eqb_refl. discriminate.
            - left. exact H.
            - right. rewrite Resolve.alook_aset. destruct (Nat.eqb (fst (fst pv)) u); [discriminate|exact H]. }
          unfold nv0. apply G. left. exact C.
      - change (GT gin) with (GT g1). pose proof (@targs_own args (params callee) e g sg [] ae sg1 Ra (iv_sync V) (iv_own V)) as Z. rewrite Tg in Z. exact Z. }
    assert (Kkc : Kok ((fr,e1)::K) gin) by (unfold Kok; rewrite Kgin; cbn [map snd fst]; f_equal; exact Kk).
    set (L0' := note gin (S p) None ((S base,ne0)::(fr,e1)::K) L0).
    assert (Lgin : LogOk gin L0').
    { eapply log_note; [exact Vc|exact Kkc|]. eapply log_reach; eassumption. }
    assert (Tyc : TyE O (infer Q callee) (ret callee) ne0) by exact (callee_typed Fo Fg Pv).
    assert (Thc : TyH O sg1) by exact (TyH_hsame Hs1 Th).
    assert (Boc : Forall (body_ok Q (infer Q callee) (ret callee)) (body callee)) by (apply Forall_forall; exact (fo_body Fo)).
    assert (Frc : forall u, In u (dnl (body callee)) -> ~ In u pns).
    { intros u H I0. exact (st_disj Sc u I0 H). }
    (* the record at the start of the body *)
    assert (IL0' : incl L L0') by (apply (incl_tran IL0), incl_tl, incl_refl).
    assert (Se : SE lit (lv e) g gin) by (eapply se_trans; [exact Se1|apply se_same; reflexivity]).
    destruct (@safe_step (lv e) B g gin sg L L0' e fr K Se Lv Pr IL0') as (Mi & Ai & Oi).
    assert (Sl : forall r, In r (rslots g e) -> r < nv g) by (intros r Ir; exact (proj1 (proj1 (proj2 (pr_rsl Pr)) r Ir))).
    assert (Ssp : susp gin = rslots g e).
    { unfold susp. rewrite Kgin. cbn [flat_map fst snd frame_of f_rslot]. rewrite (@sblock_ert _ e e1 (rslot g) Te1). fold (susp g). symmetry. apply rslots_split. }
    assert (Rsin : rslots gin ne0 = seq rs nb ++ rslots g e) by (rewrite (rslots_split gin ne0), Ssp; reflexivity).
    assert (Sq : forall r, In r (seq rs nb) <-> rs <= r < rs + nb) by (intro r; apply in_seq).
    assert (Rsl : RSL gin ne0).
    { split; [|split; [|exact (@targs_vi _ _ _ _ _ _ _ Tg)]].
      - rewrite Rsin. generalize (seq_NoDup nb rs) (proj1 (pr_rsl Pr)).
        assert (Dj : forall r, In r (seq rs nb) -> ~ In r (rslots g e)).
        { intros r J J2. apply Sq in J. pose proof (Sl _ J2). unfold rs in *. lia. }
        clear - Dj. induction (seq rs nb) as [|a l IH]; intros A B; [exact B|]. cbn [app]. inversion A; subst. constructor.
        + intro J. apply in_app_or in J as [J|J]; [contradiction|exact (Dj a (or_introl eq_refl) J)].
        + apply IH; [intros r J; exact (Dj r (or_intror J))|assumption|exact B].
      - rewrite Rsin. intros r Ir. apply in_app_or in Ir as [Ir|Ir].
        + apply Sq in Ir. split; [rewrite Ngin; unfold rs in *; lia|]. intros u Hu. change (vm gin) with pm in Hu. destruct (Tp u _ Hu) as [A|[A _]]; [discriminate A|]. unfold rs in *; lia.
        + pose proof (Sl _ Ir). split; [rewrite Ngin; lia|]. intros u Hu. change (vm gin) with pm in Hu. destruct (Tp u _ Hu) as [A|[A _]]; [discriminate A|]. lia. }
    assert (Old : forall r, In r (rslots g e) -> UNF g r).
    { intros r Ir. rewrite rslots_split in Ir. apply in_app_or in Ir as [Ir|Ir]; [exact ((pr_own Pr : OWN _ _) _ Ir)|exact ((pr_uout Pr : UOUT _) r Ir)]. }
    assert (Uin : UOUT gin).
    { intros r Ir. rewrite Ssp in Ir.
      intro F. change (GT gin) with (GT g1) in F.
      assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; apply Nat.odd_spec; exists r; lia).
      destruct (Tf _ Od F) as [F0|(u & c & Q0 & A & _)]; [exact (Old r Ir F0)|].
      unfold vobj in Q0. destruct (Tp u c A) as [J|[J _]]; [discriminate J|]. pose proof (Sl _ Ir). lia. }
    assert (Own : OWN gin ne0).
    { intros r Ir F. assert (Lr : rs <= r) by (apply in_seq in Ir; change (rslot gin) with rs in Ir; lia). change (GT gin) with (GT g1) in F.
      assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; apply Nat.odd_spec; exists r; lia).
      destruct (Tf _ Od F) as [F0|(u & c & Q0 & A & _)].
      - pose proof (@filled_lt _ _ _ _ _ V (pr_rsl Pr) F0). unfold rs in *. lia.
      - unfold vobj in Q0. destruct (Tp u c A) as [J|[_ J]]; [discriminate J|]. destruct (Tp u c A) as [J2|[J2 _]]; [discriminate J2|]. unfold rs in *. lia. }
    assert (Envin : ENVS B ((S base,ne0)::(fr,e1)::K)).
    { intros h [<-|[<-|Jh]].
      - intros u o H. discriminate H.
      - intros u o H. cbn [fst snd] in *. rewrite Eo1 in H. exact ((pr_env Pr : ENVS _ _) (fr,e) (or_introl eq_refl) u o H).
      - exact ((pr_env Pr : ENVS _ _) h (or_intror Jh)). }
    assert (Livein : LIVE gin ((S base,ne0)::(fr,e1)::K)).
    { intros h u o Ih H J. apply Oi in J. destruct Ih as [<-|[<-|Ih]].
      - discriminate H.
      - cbn [snd] in H. rewrite Eo1 in H. exact ((pr_live Pr : LIVE _ _) (fr,e) u o (or_introl eq_refl) H J).
      - exact ((pr_live Pr : LIVE _ _) h u o (or_intror Ih) H J). }
    assert (Lbin : LOGB B L0').
    { intros y [<-|Iy]; [exact Envin|exact (Lb0 y Iy)]. }
    assert (Frs : forall h, In h ((fr,e1)::K) -> fst h < S base).
    { intros h [<-|Ih]; cbn [fst]; [lia|]. pose proof (pr_frs Pr _ Ih). lia. }
    assert (Prin : Pre lit ALL B gin sg1 L0' ne0 (S base) ((fr,e1)::K)).
    { constructor; try assumption; try reflexivity.
      - rewrite Ni1. exact (pr_ids Pr).
      - rewrite Li1. exact (pr_lit Pr).
      - rewrite Ni1. exact (pr_lo Pr). }
    (* the depth of the walk *)
    destruct d as [|d']; [lia|]. cbn [pred] in *.
    set (Eb := S p + nposl Q d' (body callee)).
    set (tb := objsl Q d' (body callee) (S base) (S base) (S p) Eb).
    assert (Tbl : tbl = tb). { unfold tbl, tb, Eb. rewrite objs_call, Fg. reflexivity. }
    assert (Npc : TokenGhost.npos Q (S d') (SCall v gn args) = nposl Q d' (body callee) + 3).
    { cbn [TokenGhost.npos]. rewrite Fg. reflexivity. }
    assert (EbP : Eb <= P) by (unfold P, Eb; rewrite Npc; lia).
    pose proof (LO (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) _ _ ne0 gin sg1 L0' O pns B Eb
                  Vc Kkc Tyc Thc Boc (st_nolet Sc) Frc (st_nd Sc) Lgin ltac:(lia) (le_n _) Prin) as P1.
    assert (Subb : incl (objsl Q d' (body callee) (S base) (S base) (S p) Eb) ALL).
    { intros y Hy. apply Sub. rewrite Tbl. exact Hy. }
    specialize (P1 Subb). fold tb in P1.
    pose proof (@list_of _ Q Po f (@stmt_inv _ Q Po Qst Qnd f) (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) _ _ ne0 gin sg1 L0' O pns
                  Vc Kkc Tyc Thc Boc (st_nolet Sc) Frc (st_nd Sc) Lgin) as C1.
    fold (nposl Q d' (body callee)) in P1. change (S p + nposl Q d' (body callee)) with Eb in P1.
    change (pl_ Q d' (body callee)) with (nposl Q d' (body callee)).
    fold L0'.
    destruct (LifetimeCover.ugo Q f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 L0') as [[[[ne|] sg2] g3] L3];
      destruct P1 as (B3 & I3 & N3 & Lb3 & IL3 & M3 & P1); destruct C1 as [Lg3 C1]; cbn [fst snd] in *.
    2:{ split; [|intros ? H; discriminate H]. exists B3. cbn [fst snd]. split; [exact I3|]. split; [exact N3|]. split; [exact Lb3|].
        split; [exact (incl_tran IL0' IL3)|]. split; [exact M3|]. exact (some_le EbP P1). }
    destruct P1 as (Ids3 & Ni3 & Li3 & Env3 & Lv3 & Rs3 & Uo3 & New3 & Dn3 & So3).
    destruct (C1 ne eq_refl) as (ds & D1 & D2 & _ & V3 & K3 & R3 & Nv3).
    set (ends := map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3)).
    set (g4 := emit g3 ends).
    set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))).
    assert (X4 : ev_ext g3 g4 ends) by reflexivity.
    assert (R4 : Reach g3 g4).
    { apply reach_always. apply Forall_app. split; apply always_ends. }
    assert (Ne3 : NoDup (map fst (eo ne))) by exact (proj2 (iv_nd V3)).
    assert (Env3n : ENV B3 (S base) ne) by exact (Env3 (S base, ne) (or_introl eq_refl)).
    assert (Gone : forall o, In (EEnd (oobj o)) ends -> exists u, In (o,(S base,u)) B3 /\ In ((S base,u),Eb) tb).
    { intros o J. unfold ends in J. apply in_app_or in J as [J|J].
      - apply in_map_iff in J as ([u o'] & Q0 & J). cbn [snd] in Q0. injection Q0 as Q0. apply oobj_inj in Q0. subst o'.
        pose proof (alook_In_nd _ _ _ Ne3 J) as A. exists u. split; [exact (Env3n _ _ A)|]. destruct (New3 _ _ A) as [C|[C _]]; [discriminate C|exact C].
      - apply in_map_iff in J as (c & Q0 & _). injection Q0 as Q0. exfalso. exact (vobj_oobj _ _ Q0). }
    assert (Good : Forall (goodend B3) ends).
    { apply Forall_forall. intros y Iy. assert (exists o, y = EEnd o) as (o & ->).
      { unfold ends in Iy. apply in_app_or in Iy as [Iy|Iy]; apply in_map_iff in Iy as (z & <- & _); eauto. }
      exists o. split; [reflexivity|]. intros o' ->. destruct (Gone _ Iy) as (u & A & _). eauto. }
    assert (Ends : Forall isEnd ends) by exact (goodend_end Good).
    assert (M4 : MK lit g4) by exact (@mk_ends lit B3 g3 g4 ends _ X4 Good Ids3 M3).
    assert (S4 : SOME_ ALL B3 g4 L3 Eb).
    { intros i o H. destruct (@nth_new g3 g4 ends i _ X4 H) as [(_ & A)|(Lx & A)].
      - assert (Sm : SOME_ ALL B3 g3 L3 Eb).
        { destruct (eret ne) eqn:Er; [apply So3; discriminate|apply done_some, (proj2 (Dn3 eq_refl))]. }
        destruct (Sm i o A) as (k & Ek & A1 & A2 & Az & [A3|A3]); exists k, Ek; (split; [exact A1|split; [exact A2|split; [exact Az|]]]).
        + left. exact (@done_mono g3 g4 ends L3 L3 i Ek X4 (incl_refl _) A3).
        + right. exact (@pend_mono g3 g4 ends i Ek Eb Eb X4 Ends (le_n _) A3).
      - destruct (Gone o A) as (u & Ik & Tb). exists (S base, u), Eb. split; [exact Ik|]. split; [apply Subb, Tb|]. split; [unfold Eb; lia|]. right.
        split; [apply le_n|]. intros j Hj. rewrite (T_ext X4). apply derefs_ends; [exact Ends|lia]. }
    assert (Lv4 : LIVE g4 ((fr,e1)::K)).
    { intros h u o Ih H J. rewrite X4 in J. apply in_app_or in J as [J|J].
      - apply in_rev in J. destruct (Gone o J) as (u' & Ik & _).
        assert (Ik2 : In (o,(fst h,u)) B3) by exact (Env3 h (or_intror Ih) u o H).
        pose proof (@uniq _ _ _ _ (proj1 Ids3) Ik Ik2) as Q0. injection Q0 as Q0 _. pose proof (Frs h Ih). lia.
      - exact (Lv3 h u o (or_intror Ih) H J). }
    assert (Rsl3 : susp g3 = rslots g e) by (rewrite <- Ssp; unfold susp; rewrite K3; reflexivity).
    assert (U4 : forall r, In r (rslots g e) -> UNF g4 r).
    { intros r Ir. apply (@unf_ends g3 g4 ends r R4 (iv_sync V3) X4 Ends). apply Uo3. rewrite Rsl3. exact Ir. }
    assert (Rb : Reach g3 back) by (eapply reach_trans; [exact R4|apply reach_same; reflexivity]).
    match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] eqn:Fin3 end.
    2:{ split; [|intros ? H; discriminate H]. exists B3. cbn [fst snd]. split; [exact I3|]. split; [exact N3|]. split; [exact Lb3|].
        split; [exact (incl_tran IL0' IL3)|]. split; [exact M4|]. exact (some_le EbP S4). }
    (* what the call leaves in the environment *)
    set (vals := match eret ne with Some rv => rv | None => [] end).
    assert (E3 : eret e3 = eret e1 /\ eo e3 = eo e1 /\ ert e3 = ert e1 /\ nid sg3 = nid sg2 /\ litid sg3 = litid sg2 /\
                 (forall j x y, nth_error v j = Some x -> nth_error vals j = Some y -> alook (ev e3) x = Some (conv (vtk e1 x) y) /\ in_force e1 x = true)).
    { unfold mbind at 1 in Fin3. match type of Fin3 with context [mfold ?fn0 ?l tt sg2] => destruct (mfold fn0 l tt sg2) as [[u0|] s3] eqn:Kl; [|discriminate Fin3] end.
      destruct (kill_all _ _ _ Kl) as (Kn & Kli). destruct v as [|vv vr].
      - unfold mret in Fin3. injection Fin3 as <- <-. repeat (split; [assumption || reflexivity|]). intros [|j] x y A; discriminate A.
      - unfold vals. destruct (eret ne) as [rv|] eqn:Ern; [|unfold mabort in Fin3; discriminate Fin3].
        destruct (@CellNames.recvs_keep _ _ _ _ _ _ Fin3) as (Keo & Kdc & Ks) || (pose proof (recvs_keep (vv::vr) rv e1) as Q9; destruct (Q9 _ _ _ Fin3) as (Keo & Kdc & Ks)).
        subst sg3. split; [exact (@recvs_eret_ _ _ _ _ _ _ Fin3)|]. split; [exact Keo|]. split; [exact (@TypedStmts.ert_recvs _ _ _ _ _ _ Fin3)|]. split; [exact Kn|]. split; [exact Kli|].
        exact (proj2 (@recvs_vals _ _ _ _ _ _ Ndd Fin3)). }
    destruct E3 as (Er3 & Eo3 & Et3 & Nid3 & Lid3 & Got).
    set (g5 := match eret ne with Some rv => recv_evs back e1 rs 0 v rv | None => back end).
    set (ends2 := map (fun c => EEnd (vobj c)) (seq rs nb)).
    set (g6 := emit g5 ends2).
    set (g7 := snapshot e3 sg3 g6).
    set (pr := p + nposl Q d' (body callee) + 3).
    set (L4 := note g6 pr None ((fr,e3)::K) L3).
    assert (Rsl7 : rslots g e3 = rslots g e) by (unfold rslots, sblock, nslots; rewrite Et3, Te1; reflexivity).
    (* the cells of the variables that take the result *)
    assert (Cell : forall j x y, nth_error v j = Some x -> nth_error vals j = Some y ->
              alook (vm g) x = Some (vc g x) /\ vc g x < nv g /\ ~ In (vc g x) (rslots g e)).
    { intros j x y A Bv. destruct (Got j x y A Bv) as [_ F1]. pose proof (LifetimeCover.m_force M1 _ F1) as F0.
      assert (No : alook (eo e) x = None).
      { destruct (alook (eo e) x) eqn:Eo; [|reflexivity]. exfalso.
        apply (@def_typed _ Q I rt (SCall v gn args) x Bo); [exact (nth_error_In _ _ A)|]. apply (iv_objs V). congruence. }
      destruct (iv_has V _ F0 No) as (c & Hc). assert (Vc0 : vc g x = c) by (unfold vc; rewrite Hc; reflexivity). rewrite Vc0.
      split; [exact Hc|]. split; [exact (iv_lt V _ Hc)|]. intro J. exact (proj2 (proj1 (proj2 (pr_rsl Pr)) c J) x Hc). }
    (* the events of the receivers *)
    set (mv := mvl g e1 rs 0 v vals).
    assert (G5 : ev_ext back g5 mv /\ vm g5 = vm g /\ rslot g5 = rslot g /\ stk (bks g5) = stk (bks g) /\ nv g5 = nv g3 /\ Reach back g5).
    { unfold g5, mv, vals. destruct (eret ne) as [rv|].
      - destruct (@recv_mvl g e1 rs v 0 rv back eq_refl) as (A & B0 & C & D & F & G). split; [exact A|]. split; [exact B0|]. split; [exact C|].
        split; [exact D|]. split; [exact F|exact G].
      - assert (Z : mvl g e1 rs 0 v [] = []) by (destruct v; reflexivity). rewrite Z. split; [apply ext_self|]. repeat (split; [reflexivity|]). apply reach_refl. }
    destruct G5 as (X5 & V5 & Rr5 & K5 & N5 & R5).
    assert (Pl2 : Forall plain_ev ends2).
    { apply Forall_forall. intros x Ix. apply in_map_iff in Ix as (c & <- & _). intros o. unfold vobj, oobj. lia. }
    assert (Safemv : Forall (safe lit (fun _ => False)) (mv ++ ends2)).
    { apply plains, Forall_app. split; [apply mvl_plain|exact Pl2]. }
    assert (X56 : ev_ext g5 g7 ends2) by reflexivity.
    assert (X47 : ev_ext g4 g7 (mv ++ ends2)).
    { apply (@ext_app g4 back g7 [] (mv ++ ends2)); [reflexivity|]. exact (@ext_app back g5 g7 mv ends2 X5 X56). }
    assert (Ends4 : ENDS B3 g4).
    { intros o J. apply in_rev in J. apply In_nth_error in J as (i & H). destruct (S4 i o H) as (k & Ek & A & _). exists k. exact A. }
    assert (Ids33 : IDS lit B3 (nid sg3)) by (rewrite Nid3; exact Ids3).
    assert (M7 : MK lit g7).
    { apply (@mk_safe lit (fun _ => False) B3 g4 g7 _ _ X47 Safemv (fun o (F0:False) => match F0 with end) Ends4 Ids3 M4). }
    assert (R56 : Reach g5 g7).
    { apply reach_snap. unfold g6, ends2. apply reach_always. exact (always_ends (fun c => vobj c) (seq rs nb)). }
    assert (Rb7 : Reach back g7) by exact (reach_trans R5 R56).
    assert (R47 : Reach g3 g7) by exact (reach_trans Rb Rb7).
    assert (Sb : Reach g0 back) by exact (reach_trans (iv_sync V3) Rb).
    assert (Sl7 : rslots g7 e3 = rslots g e).
    { rewrite <- Rsl7. unfold rslots. change (rslot g7) with (rslot g5). change (stk (bks g7)) with (stk (bks g6)). unfold g6. rewrite stk_emit, Rr5, K5. reflexivity. }
    assert (U7 : forall r, In r (rslots g e) -> UNF g7 r).
    { intros r Ir. assert (Ub : UNF back r) by exact (U4 r Ir).
      apply (@unf_fill back g7 (mv ++ ends2) r Rb7 Sb).
      - exact (@ext_app back g5 g7 mv ends2 X5 X56).
      - exact Ub.
      - intros y Iy J. apply in_app_or in Iy as [Iy|Iy].
        2:{ apply in_map_iff in Iy as (c & <- & _). destruct J. }
        pose proof (mvl_bare g e1 rs v 0 vals) as F. rewrite Forall_forall in F. destruct (F y Iy _ J) as (j & x & w_ & A & Bw & Q0).
        destruct (Cell j x w_ A Bw) as (_ & _ & Nc). apply Nc. assert (vc g x = r) by (unfold vobj in Q0; lia). subst r. exact Ir. }
    assert (IL4 : incl L3 L4) by (apply incl_tl, incl_refl).
    assert (Env7 : ENVS B3 ((fr,e3)::K)).
    { intros h [<-|Jh]; [|exact (Env3 h (or_intror (or_intror Jh)))]. intros u o H. cbn [fst snd] in *. rewrite Eo3 in H.
      exact (Env3 (fr,e1) (or_intror (or_introl eq_refl)) u o H). }
    assert (Lb4 : LOGB B3 L4).
    { intros y [<-|Iy]; [exact Env7|exact (Lb3 y Iy)]. }
    assert (Ad7 : ALLDONE ALL B3 g7 L4).
    { intros i o H.
      assert (A : nth_error (T g4) i = Some (EEnd (oobj o))) by exact (proj2 (@safe_none lit _ g4 g7 _ i o X47 Safemv H)).
      assert (Li4 : i < length (T g4)) by (apply nth_error_Some; congruence).
      destruct (S4 i o A) as (k & Ek & A1 & A2 & Az & [A3|(Le4 & Nr)]); exists k, Ek; (split; [exact A1|split; [exact A2|split; [exact Az|]]]).
      { exact (@done_mono g4 g7 _ L3 L4 i Ek X47 IL4 A3). }
      set (x1 := mkE (length (evs g6)) pr None ((fr,e3)::K) (vm g6 :: map (fun y => f_vm (snd y)) (stk (bks g6))) (rslot g6 :: map (fun y => f_rslot (snd y)) (stk (bks g6)))).
      assert (Kk7 : map snd K = map fst (stk (bks g7))). { change (stk (bks g7)) with (stk (bks g6)). unfold g6. rewrite stk_emit, K5. exact Kk. }
      assert (Len : en x1 = length (T g7)) by (unfold x1, T; cbn [en]; rewrite length_rev; reflexivity).
      assert (Lt7 : T g7 = T g4 ++ mv ++ ends2) by exact (T_ext X47).
      exists x1. split; [left; reflexivity|]. split; [rewrite Len, Lt7, length_app; lia|]. split; [lia|]. split.
      { apply unf_settled; [exact (reach_trans (iv_sync V3) R47)|exact Len|].
        intros r Ir. unfold x1 in Ir. change (rslot g6 :: map (fun y => f_rslot (snd y)) (stk (bks g6))) with (rslot g7 :: map (fun y => f_rslot (snd y)) (stk (bks g7))) in Ir.
        change ((fr,e3)::K) with ((fr,e3)::K) in Ir. rewrite (@esl_note _ _ _ _ e3 K _ g7) in Ir by exact Kk7. rewrite Sl7 in Ir. exact (U7 r Ir). }
      split.
      2:{ unfold x1, pr, Eb in *. cbn [epos]. lia. }
      intros m Hm.
      destruct (le_lt_dec (length (T g4)) m) as [Ge|Lt].
      2:{ left. rewrite Lt7, derefs_app by exact Lt. apply Nr. lia. }
      assert (Hm2 : length (T g4) <= m < length (T g4 ++ mv ++ ends2)) by (rewrite <- Lt7; lia).
      rewrite Lt7. unfold mv.
      apply (@mvl_quiet g e1 rs x1 e3 fr K (map (fun y => f_vm (snd y)) (stk (bks g6))) v 0 vals (T g4) ends2).
      - reflexivity.
      - unfold x1. cbn [evms]. change (vm g6) with (vm g5). rewrite V5. reflexivity.
      - exact (proj2 (proj2 (pr_rsl Pr))).
      - exact Ndd.
      - intros j x y Av1 Bw. destruct (Cell j x y Av1 Bw) as (C1_ & C2_ & _). split; [exact C1_|unfold rs; lia].
      - intros j9 x k9 l9 lam9 fm9 Av1 Bw. exact (proj1 (Got j9 x _ Av1 Bw)).
      - apply Forall_forall. intros y Iy. apply in_map_iff in Iy as (c & <- & Ic). apply in_seq in Ic. exists c. split; [reflexivity|lia].
      - fold mv. rewrite <- Lt7. exact Len.
      - exact Hm2. }
    split.
    2:{ intros e4 H Hr. cbn [fst] in H. injection H as <-. exfalso. apply Hr. rewrite Er3, Er1. exact (eret_none _ (pr_why Pr)). }
    fold g5. fold ends2. fold g6. fold g7. exists B3. cbn [fst snd]. change (length (evs (emit back _))) with (length (evs back)).
    change (note g6 (p + nposl Q d' (body callee) + 3) None ((fr, e3) :: K) L3) with L4.
    split; [exact I3|]. split; [exact N3|]. split; [exact Lb4|]. split; [exact (incl_tran (incl_tran IL0' IL3) IL4)|]. split; [exact M7|].
    split; [exact Ids33|]. split; [lia|]. split; [rewrite Lid3; exact Li3|]. split; [exact Env7|].
    split.
    { intros h u o Ih H J. rewrite X47 in J. apply in_app_or in J as [J|J].
      - apply in_rev in J. rewrite Forall_forall in Safemv. exact (proj1 (Safemv _ J) o eq_refl).
      - destruct Ih as [<-|Ih]; cbn [snd] in H.
        + rewrite Eo3 in H. exact (Lv4 (fr,e1) u o (or_introl eq_refl) H J).
        + exact (Lv4 h u o (or_intror Ih) H J). }
    split.
    { split; [rewrite Sl7; exact (proj1 (pr_rsl Pr))|]. split.
      2:{ intros u w c Av1 Bv9. change (vm g7) with (vm g5) in Av1, Bv9. rewrite V5 in Av1, Bv9. exact (proj2 (proj2 (pr_rsl Pr)) u w c Av1 Bv9). }
      rewrite Sl7. intros r Ir. destruct (proj1 (proj2 (pr_rsl Pr)) r Ir) as [C D].
      change (nv g7) with (nv g5). change (vm g7) with (vm g5). rewrite N5, V5. split; [lia|exact D]. }
    split.
    { intros r Ir. apply U7. rewrite <- Sl7. rewrite rslots_split. apply in_or_app. right. exact Ir. }
    split. { intros u o H. left. rewrite Eo3, Eo1 in H. exact H. }
    split.
    - intros _. split; [|exact Ad7]. intros r Ir. apply U7. rewrite <- Sl7. rewrite rslots_split. apply in_or_app. left. exact Ir.
    - intros _. apply done_some, Ad7.
  Qed.

  Lemma choose_same : forall n sg c sg0, choose n sg = (c, sg0) -> nid sg0 = nid sg /\ litid sg0 = litid sg.
  Proof. intros n sg c sg0 H. unfold choose in H. destruct (Sem.ch sg); injection H as _ <-; auto. Qed.

  Lemma uexec_if : forall f p fr base d K a b e g sg L,
    uexec Q (S f) p fr base d K (SIf a b) e g sg L =
    match choose 2 sg with
    | (Some c, sg0) =>
        if Nat.eqb c 0 then blockend (p + nposl Q d a + 1) fr K e (length (decl e)) (LifetimeCover.ugo Q f fr d K a p base e g sg0 L)
        else blockend (p + nposl Q d a + 1 + nposl Q d b + 1) fr K e (length (decl e))
               (LifetimeCover.ugo Q f fr d K b (p + nposl Q d a + 1) (base + nframesl Q d a) e g sg0 L)
    | (None, sg0) => ((None, sg0), g, L) end.
  Proof.
    intros. cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0]; [|reflexivity]. unfold blockend, LifetimeCover.ugo.
    change (nposl Q d a) with (pl_ Q d a). change (nposl Q d b) with (pl_ Q d b). change (nframesl Q d a) with (fl_ Q d a).
    destruct (Nat.eqb c 0).
    - match goal with |- context [?go a p base e g sg0 L] => destruct (go a p base e g sg0 L) as [[[[e1|] sg1] g1] L1] end; reflexivity.
    - match goal with |- context [?go b ?p1 ?b1 e g sg0 L] => destruct (go b p1 b1 e g sg0 L) as [[[[e1|] sg1] g1] L1] end; reflexivity.
  Qed.
  Lemma uexec_block : forall f p fr base d K b e g sg L,
    uexec Q (S f) p fr base d K (SBlk b) e g sg L =
    blockend (p + nposl Q d b + 1) fr K e (length (decl e)) (LifetimeCover.ugo Q f fr d K b p base e g sg L).
  Proof. intros. cbn [uexec]. unfold blockend, LifetimeCover.ugo. change (nposl Q d b) with (pl_ Q d b).
    match goal with |- context [?go b p base e g sg L] => destruct (go b p base e g sg L) as [[[[e1|] sg1] g1] L1] end; reflexivity. Qed.

  Theorem stmt_c : forall fu, SOKc fu.
  Proof.
    induction fu as [|f IH]; unfold SOKc; intros s fr p base d K I rt e g sg L O sc B E V Kk Ty Th Bo Nl Fr Nd Lg Le Fb Pr Sub; cbv zeta.
    { split; [|intros ? H; discriminate H]. cbn [uexec]. exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|].
      split; [exact (pr_log Pr)|]. split; [apply incl_refl|]. split; [exact (pr_mk Pr)|]. apply done_some, (pr_done Pr). }
    pose proof (list_c IH) as LO. pose proof (block_c LO) as BC.
    assert (Triv : forall (tbl:tab) P sg0 (x:res_), x = ((None, sg0), g, L) -> Pst lit ALL B g sg L e fr K sc tbl E P x).
    { intros tbl P sg0 x ->. exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|].
      split; [exact (pr_log Pr)|]. split; [apply incl_refl|]. split; [exact (pr_mk Pr)|]. apply done_some, (pr_done Pr). }
    destruct (match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ | SDecl _ _ => true | _ => false end) eqn:Sp.
    - destruct s; try discriminate Sp.
      + (* SIf *)
        split; [|intros ? _ _; left; reflexivity]. rewrite uexec_if.
        destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|exact (Triv _ _ sg0 _ eq_refl)].
        destruct (choose_same _ _ Ch) as (En & El).
        assert (Th0 : TyH O sg0).
        { eapply TyH_hsame; [|exact Th]. unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
        destruct (body_ok_if Bo) as (Fa & Fbb).
        assert (Nl2 : nolet_l a /\ nolet_l b). { cbn [nolet] in Nl. split; apply nolet_go; apply Nl. }
        rewrite dnums_if in Fr, Nd. destruct (@nodup_split _ _ _ Nd) as (Na & Nb & _).
        rewrite objs_if in Sub |- *. rewrite npos_sif.
        assert (Suba : incl (objsl Q d a fr base p (p + nposl Q d a)) ALL) by (intros y Hy; apply Sub, in_or_app; left; exact Hy).
        assert (Subb : incl (objsl Q d b fr (base + nframesl Q d a) (p + nposl Q d a + 1) (p + nposl Q d a + 1 + nposl Q d b)) ALL)
          by (intros y Hy; apply Sub, in_or_app; right; exact Hy).
        destruct (Nat.eqb c 0).
        * assert (Fa0 : forall v, In v (dnl a) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
          apply (BC a fr p base d K I rt e g sg sg0 L O sc B E (p + nposl Q d a + 1) (p + (nposl Q d a + 1 + (nposl Q d b + 1)))
                    (objsl Q d a fr base p (p + nposl Q d a) ++
                     objsl Q d b fr (base + nframesl Q d a) (p + nposl Q d a + 1) (p + nposl Q d a + 1 + nposl Q d b))
                    (dnl a ++ dnl b) V Kk Ty Th0 Fa (proj1 Nl2) Fa0 Na Lg ltac:(lia) Fb Pr En El Suba).
          -- intros y Hy. apply in_or_app. left. exact Hy.
          -- exact Sub.
          -- intros v Hv. apply in_or_app. left. exact Hv.
          -- intros v Hv Hn. exact (Fr v Hn Hv).
          -- lia.
          -- lia.
        * assert (Fb0 : forall v, In v (dnl b) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; right; exact Hv).
          apply (BC b fr (p + nposl Q d a + 1) (base + nframesl Q d a) d K I rt e g sg sg0 L O sc B E (p + nposl Q d a + 1 + nposl Q d b + 1)
                    (p + (nposl Q d a + 1 + (nposl Q d b + 1)))
                    (objsl Q d a fr base p (p + nposl Q d a) ++
                     objsl Q d b fr (base + nframesl Q d a) (p + nposl Q d a + 1) (p + nposl Q d a + 1 + nposl Q d b))
                    (dnl a ++ dnl b) V Kk Ty Th0 Fbb (proj2 Nl2) Fb0 Nb Lg ltac:(lia) ltac:(lia) Pr En El Subb).
          -- intros y Hy. apply in_or_app. right. exact Hy.
          -- exact Sub.
          -- intros v Hv. apply in_or_app. right. exact Hv.
          -- intros v Hv Hn. exact (Fr v Hn Hv).
          -- lia.
          -- lia.
      + (* SLoop *)
        split; [|intros ? _ _; left; reflexivity]. cbn [uexec].
        destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|exact (Triv _ _ sg0 _ eq_refl)].
        destruct (choose_same _ _ Ch) as (En & El).
        assert (Th0 : TyH O sg0).
        { eapply TyH_hsame; [|exact Th]. unfold choose in Ch. destruct (Sem.ch sg); injection Ch as _ <-; repeat split. }
        destruct (Nat.eqb c 1).
        2:{ exists B. cbn [fst snd]. split; [apply incl_refl|]. split; [exact (proj1 (pr_ids Pr))|]. split; [exact (pr_log Pr)|].
            split; [apply incl_refl|]. split; [exact (pr_mk Pr)|]. split; [rewrite En; exact (pr_ids Pr)|]. split; [lia|].
            split; [rewrite El; exact (pr_lit Pr)|]. split; [exact (pr_env Pr)|]. split; [exact (pr_live Pr)|]. split; [exact (pr_rsl Pr)|].
            split; [exact (pr_uout Pr)|]. split. { intros v o H. left. exact H. }
            split. { intros _. split; [exact (pr_own Pr)|exact (pr_done Pr)]. } intros _. apply done_some, (pr_done Pr). }
        destruct (body_ok_loop Bo) as (Fbb & Bb).
        assert (Pr0 : Pre lit ALL B g sg0 L e fr K).
        { destruct Pr; constructor; try assumption; rewrite ?En, ?El; assumption. }
        assert (Same : objs Q d (SLoop b) fr base p E = objs Q d (SBlk b) fr base p E) by (rewrite objs_loop, objs_blk; reflexivity).
        assert (Snp : TokenGhost.npos Q d (SLoop b) = TokenGhost.npos Q d (SBlk b)) by (destruct d; reflexivity).
        rewrite Same, Snp. rewrite Same in Sub.
        pose proof (IH (SBlk b) fr p base d K I rt e g sg0 L O sc B E V Kk Ty Th0 Bb Nl Fr Nd Lg ltac:(lia) Fb Pr0 Sub) as P1.
        cbv zeta in P1.
        pose proof (@stmt_inv _ Q Po Qst Qnd f (SBlk b) fr p base d K I rt e g sg0 L O sc V Kk Ty Th0 Bb Nl Fr Nd Lg) as C1.
        pose proof (@run_typed _ Q Po f p fr base d K (SBlk b) e g sg0 L I rt O) as Rt.
        destruct (uexec Q f p fr base d K (SBlk b) e g sg0 L) as [[[[e1|] sg1] g1] L1]; destruct P1 as [(B1 & I1 & N1 & Lg1 & IL1 & M1 & P1) _];
          destruct C1 as [Lk1 C1]; cbn [fst snd] in *.
        2:{ exists B1. cbn [fst snd]. repeat (split; [assumption|]). exact P1. }
        destruct P1 as (Ids & Ni & Li & Env & Lv & Rs & Uo & New & Dn & So).
        destruct (retstop (SBlk b) e1) eqn:Rst.
        { exists B1. cbn [fst snd]. repeat (split; [first [assumption | lia]|]). exact So. }
        assert (Er : eret e1 = None) by exact (eret_none _ (going _ _ Rst)).
        destruct (Dn Er) as [Own Ad].
        destruct (C1 e1 eq_refl) as (ds & D1 & D2 & Cp & V1 & K1 & R1 & Nv1).
        rewrite (Cp eq_refl) in *. cbn [names_ map] in V1. rewrite app_nil_r in V1, D1.
        destruct (Rt e1 Bb Ty Th0 eq_refl) as (O1 & Ty1 & Th1).
        assert (Kk1 : Kok K g1) by (unfold Kok in *; rewrite K1; exact Kk).
        set (L2 := note g1 (S p) (Some (S p, p + pl_ Q d b)) ((fr, e1) :: K) L1).
        assert (Lk2 : LogOk g1 L2) by (eapply log_note; eassumption).
        assert (IL2 : incl L1 L2) by (apply incl_tl, incl_refl).
        assert (Pr1 : Pre lit ALL B1 g1 sg1 L2 e1 fr K).
        { constructor; try assumption.
          - intros y [<-|Iy]; [exact Env|exact (Lg1 y Iy)].
          - intros i o H. destruct (Ad i o H) as (k & Ek & A1 & A2 & Az & A3). exists k, Ek. split; [exact A1|]. split; [exact A2|]. split; [exact Az|].
            exact (@done_mono g1 g1 [] L1 L2 i Ek eq_refl IL2 A3).
          - exact (going _ _ Rst).
          - exact (pr_frs Pr).
          - pose proof (pr_lo Pr). lia. }
        rewrite <- Same, <- Snp. rewrite <- Same in Sub.
        pose proof (IH (SLoop b) fr p base d K I rt e1 g1 sg1 L2 O1 sc B1 E V1 Kk1 Ty1 Th1 Bo Nl Fr Nd Lk2 ltac:(lia) Fb Pr1 Sub) as P2.
        cbv zeta in P2. destruct P2 as [(B2 & I2 & N2 & Lg2 & IL3 & M2 & P2) _].
        exists B2. split; [exact (incl_tran I1 I2)|]. split; [exact N2|]. split; [exact Lg2|]. split; [exact (incl_tran IL1 (incl_tran IL2 IL3))|].
        split; [exact M2|].
        destruct (fst (fst (fst (uexec Q f p fr base d K (SLoop b) e1 g1 sg1 L2)))) as [e2|]; [|exact P2].
        destruct P2 as (Ids2 & Ni2 & Li2 & Env2 & Lv2 & Rs2 & Uo2 & New2 & Dn2 & So2).
        split; [exact Ids2|]. split; [lia|]. split; [exact Li2|]. split; [exact Env2|]. split; [exact Lv2|]. split; [exact Rs2|]. split; [exact Uo2|].
        split. { intros v o H. destruct (New2 v o H) as [A|A]; [rewrite Same; exact (New v o A)|right; exact A]. }
        split; [exact Dn2|exact So2].
      + (* SBlk *)
        split; [|intros ? _ _; left; reflexivity]. rewrite uexec_block.
        pose proof (body_ok_blk Bo) as Fbb. rewrite dnums_blk in Fr, Nd.
        assert (Nlb : nolet_l b). { apply nolet_go. exact Nl. }
        rewrite objs_blk in Sub |- *. rewrite npos_sblk.
        apply (BC b fr p base d K I rt e g sg sg L O sc B E (p + nposl Q d b + 1) (p + (nposl Q d b + 1)) _ (dnl b) V Kk Ty Th Fbb Nlb Fr Nd Lg
                  ltac:(lia) Fb Pr eq_refl eq_refl Sub (incl_refl _) Sub (fun v H => H) (fun v Hv Hn => Fr v Hn Hv)); lia.
      + (* SCall *)
        apply (@call_c f IH dsts f0 args fr p base d K I rt e g sg L O sc B E V Kk Ty Th Bo Lg Le Fb Pr Sub).
      + (* SDecl *)
        assert (Nv : ~ In v sc) by (apply Fr; left; reflexivity).
        exact (@sdecl_step f v t fr K e g sg L I sc B (objs Q d (SDecl v t) fr base p E) E (p + TokenGhost.npos Q d (SDecl v t)) V Nv Pr).
      + (* SLab *)
        split; [|intros ? _ _; left; reflexivity]. rewrite objs_lab in Sub |- *.
        replace (TokenGhost.npos Q d (SLab l b)) with (TokenGhost.npos Q d (SBlk b)) by (destruct d; reflexivity).
        destruct (IH (SBlk b) fr p base d K I rt e g sg L O sc B E V Kk Ty Th (body_ok_lab Bo) Nl Fr Nd Lg ltac:(lia) Fb Pr Sub) as [(B1 & I1 & N1 & Lg1 & IL1 & M1 & P1) _].
        cbn [uexec]. destruct (uexec Q f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *; exists B1; cbn [fst snd].
        2:{ repeat (split; [assumption|]). exact P1. }
        destruct P1 as (Ids & Ni & Li & Env & Lv & Rs & Uo & New & Dn & So). rewrite !eret_label.
        split; [exact I1|]. split; [exact N1|]. split; [exact Lg1|]. split; [exact IL1|]. split; [exact M1|]. split; [exact Ids|]. split; [exact Ni|]. split; [exact Li|].
        split; [intros h [<-|Jh]; [exact (Env (fr,e1) (or_introl eq_refl))|exact (Env h (or_intror Jh))]|].
        split; [intros h v o [<-|Jh] H; [exact (Lv (fr,e1) v o (or_introl eq_refl) H)|exact (Lv h v o (or_intror Jh) H)]|].
        split; [exact Rs|]. split; [exact Uo|]. split; [exact New|]. split; [exact Dn|exact So].
    - (* the statements that are a step of the log *)
      assert (U : uexec Q (S f) p fr base d K s e g sg L =
        match exec_s Q (S f) s e sg with
        | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in
                            ((Some e1, sg1), g1, note g1 (S p) None ((fr,e1)::K) (note g (S p) None ((fr,e)::K) L))
        | (None, sg1) => ((None, sg1), tstuck s e g sg, note g (S p) None ((fr,e)::K) L) end).
      { destruct s; try discriminate Sp; reflexivity. }
      rewrite U.
      destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
      + destruct s; try discriminate So.
        assert (Nv : ~ In v sc) by (apply Fr; left; reflexivity).
        assert (Sb : incl [((fr,v),E)] (objs Q d (SObj v t) fr base p E)) by (rewrite objs_obj; apply incl_refl).
        exact (@obj_step f v t p fr K e g sg L I sc B (objs Q d (SObj v t) fr base p E) E (p + TokenGhost.npos Q d (SObj v t)) V Nv Pr Sb).
      + assert (Pl : leafp s) by (destruct s; try discriminate Sp; try discriminate So; exact Logic.I).
        assert (No : forall v t, s <> SObj v t) by (intros v t ->; discriminate So).
        refine (@leaf_step f s p fr K e g sg L I rt O sc B (objs Q d s fr base p E) E (p + TokenGhost.npos Q d s) Pl V Ty Bo Fr Pr _ No).
        intros v t Q0. exfalso. exact (No v t Q0).
  Qed.
End Main.

Lemma tab_uniq : forall (t:tab) k a b, NoDup (map fst t) -> In (k,a) t -> In (k,b) t -> a = b.
Proof. induction t as [|[x y] t IH]; intros k a b N H H'; [destruct H|]. cbn [map fst] in N. inversion N as [|? ? Nn Nr]; subst.
  destruct H as [H|H], H' as [H'|H'].
  - congruence.
  - injection H as -> ->. exfalso. apply Nn. apply (in_map fst) in H'. exact H'.
  - injection H' as -> ->. exfalso. apply Nn. apply (in_map fst) in H. exact H.
  - exact (IH _ _ _ Nr H H'). Qed.

(* ---------- the run ---------- *)
Lemma close_run : forall P entry m fuel chs,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  H_close P entry fuel chs (facts_u (res_prog P) no_dtor fuel m).
Proof.
  intros P entry m fuel chs W Fm. unfold H_close. cbv zeta.
  set (Q := res_prog P) in *. set (w := facts_u Q no_dtor fuel m).
  set (sn := snum_prog Q). set (lit := 2 + sn).
  set (ALL := objsl Q fuel (body m) 0 0 1 (1 + nposl Q fuel (body m))).
  assert (Fm' : find_fn (map resolve_fn P) entry = Some m) by exact Fm.
  pose proof (@wf_prog_ok _ P entry W) as Po. change (map resolve_fn P) with Q in Po.
  assert (Qst : forall n h, find_fn Q n = Some h -> LifetimeCover.Stat h) by (intros n h; apply (@find_resolved P)).
  assert (Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h))) by (intros n h; apply (@resolved_params P)).
  destruct (@root_typed _ P entry m W Fm') as (Ty & Bo & Pm). change (map resolve_fn P) with Q in Ty, Bo.
  assert (En : env_for Q m = mkEnv [] [] [] None (frame_ti Q m) (ret m)) by (unfold env_for; rewrite Pm; reflexivity).
  assert (V : LifetimeCoverRun.Inv (infer Q m) [] (groot m) (env_for Q m)).
  { rewrite En. constructor; cbn.
    - apply reach_same; reflexivity.
    - split; constructor.
    - constructor.
    - intros ? ? H. discriminate H.
    - intros v H. discriminate H.
    - intros ? ? H. discriminate H.
    - intros v H. discriminate H.
    - reflexivity.
    - intros v H. congruence.
    - intros ? ? ? [].
    - intros o _ (p & t & []).
    - intros o t _ []. }
  assert (Pr : Pre lit ALL [] (groot m) (init_stn sn chs) [] (env_for Q m) 0 []).
  { assert (T0 : T (groot m) = []) by reflexivity.
    assert (Sb : forall r, In r (rslots (groot m) (env_for Q m)) -> r < nv (groot m)).
    { intros r I. rewrite rslots_split in I. apply in_app_or in I as [I|[]]. unfold sblock, nslots in I. rewrite En in I. cbn [ert] in I. apply in_seq in I.
      change (nv (groot m)) with (Nat.max 1 (length (ret_tys (ret m)))). change (rslot (groot m)) with 0 in I. lia. }
    rewrite En in *. constructor.
    - split; [constructor|intros ? ? []].
    - reflexivity.
    - intros h [<-|[]] v o H. discriminate H.
    - intros h v o [<-|[]] H. discriminate H.
    - intros x [].
    - split; [intros r dst src b H|intros r i dst src b H]; rewrite T0 in H; destruct r; discriminate H.
    - split; [|split].
      + rewrite rslots_split. unfold susp. cbn [groot bks b0 stk flat_map]. rewrite app_nil_r. apply seq_NoDup.
      + intros r I. split; [exact (Sb r I)|]. intros v H. discriminate H.
      + intros u w0 c H. discriminate H.
    - intros r [].
    - intros r _ (p & t & []).
    - intros i o H. rewrite T0 in H. destruct i; discriminate H.
    - reflexivity.
    - intros h [].
    - apply le_n. }
  assert (Fk : NoDup (map fst ALL)).
  { apply objsl_nodup; [|apply le_n|].
    - intros g h Fg. exact (st_nd (Qst _ _ Fg)).
    - exact (st_nd (Qst _ _ Fm)). }
  assert (Sub : incl (objs Q fuel (SBlk (body m)) 0 0 1 0) ALL) by (rewrite objs_blk; apply incl_refl).
  assert (Nl0 : nolet (SBlk (body m))) by (apply nolet_go; exact (st_nolet (Qst _ _ Fm))).
  assert (Nd0 : NoDup (dnums (SBlk (body m)))) by (rewrite dnums_blk; exact (st_nd (Qst _ _ Fm))).
  pose proof (@stmt_c lit ALL Q Po Qst Qnd fuel (SBlk (body m)) 0 1 0 fuel [] _ _ (env_for Q m) (groot m) (init_stn sn chs) []
                (init_oty_n sn) [] [] 0 V eq_refl Ty (TyH_init _ _) Bo Nl0 (fun v _ (F:In v []) => F) Nd0 (Forall_nil _) (le_n _) (le_n _) Pr Sub) as R.
  cbv zeta in R. destruct R as [(B' & _ & N' & Lb & _ & Mk & R) _].
  assert (U : urun Q entry fuel chs = uexec Q fuel 1 0 0 fuel [] (SBlk (body m)) (env_for Q m) (groot m) (init_stn sn chs) []).
  { unfold urun. rewrite Fm. reflexivity. }
  set (x := uexec Q fuel 1 0 0 fuel [] (SBlk (body m)) (env_for Q m) (groot m) (init_stn sn chs) []) in *.
  assert (Ft : full_tr Q entry fuel chs = T (snd (fst x))) by (unfold full_tr, T; rewrite U; reflexivity).
  assert (Lo : log_of Q entry fuel chs = rev (snd x)) by (unfold log_of; rewrite U; reflexivity).
  rewrite Ft, Lo. set (g' := snd (fst x)) in *. set (L' := snd x) in *.
  split.
  - intros i r dst src b Nr Nm Ni. destruct (proj2 Mk _ _ _ _ _ Nr Nm Ni) as (Li & id & Qi & Big). exists id. split; [exact Qi|].
    split; [exact Big|exact Li].
  - intros i id Ni Big (j & Lj & Dj).
    assert (S' : SOME_ ALL B' g' L' (1 + TokenGhost.npos Q fuel (SBlk (body m)))).
    { destruct (fst (fst (fst x))) as [e1|]; [|exact R]. destruct R as (_ & _ & _ & _ & _ & _ & _ & _ & Dn & So).
      destruct (eret e1) eqn:Er; [apply So; discriminate|apply done_some, (proj2 (Dn eq_refl))]. }
    destruct (S' i id Ni) as (k & Ek & Ik & Ia & Ez & [D|(_ & Np)]); [|destruct (Dj (Np j Lj))].
    destruct D as (x1 & I1 & Lt1 & Le1 & St & Qt & Ep). exists x1. split; [apply in_rev; rewrite rev_involutive; exact I1|].
    split; [exact Lt1|]. split; [exact St|]. split; [exact Qt|].
    intros x0 f e v bo so I0 Ie Hv Ic. apply in_rev in I0.
    assert (Ik2 : In (id,(f,v)) B') by exact (Lb x0 I0 (f,e) Ie v id Hv).
    pose proof (@uniq _ _ _ _ N' Ik Ik2) as Qk. subst k.
    destruct (@walk_objs _ Q no_dtor fuel m f v bo so Ic) as (e0 & Tb & Me). fold w in Me. change (In ((f,v), e0) ALL) in Tb.
    assert (e0 = Ek) by exact (tab_uniq _ _ _ _ Fk Tb Ia). subst e0. destruct (Me Ez) as [Be Nk]. split; [lia|exact Nk].
Qed.

(** [NoDangling.end_moment] from bridge A and [H_use_s]: [ObjectEndHold.end_moment_from_end] after [ObjectEndLog.end_from_close], with
    [H_close] discharged *)
Theorem end_moment_from_use : forall P entry m fuel chs bnd,
  A_bridge -> wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let w := facts_u (res_prog P) no_dtor fuel m in
  H_use_s P entry fuel chs bnd -> end_moment P entry fuel chs bnd w.
Proof. intros P entry m fuel chs bnd AB W F w Hu.
  exact (@end_moment_from_end _ P entry m fuel chs bnd AB W F (@end_from_close _ P entry m fuel chs bnd W F (@close_run P entry m fuel chs W F) Hu)). Qed.
End WithTable.

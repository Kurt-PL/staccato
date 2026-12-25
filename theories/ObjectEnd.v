(** ObjectEnd.v -- definitions and lemmas for the end of an object: the trace of the whole run, what a log entry holds usable ([sv_of], [Other]),
    the everlasting cover of immortal storage, the number of a making, the log entry that justifies an event, and what a hold of a making
    satisfies ([make_fits]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf CallContract UnfoldedFacts Trace TraceSem Honest ScopeSurvivors LifetimeCover OriginGhost OriginInvEdges OriginInv GhostTraceRel LoggedRun NoDangling LockstepLog Custody RecordDefs RecordStatement.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [LockstepLog.sigs_of] is [RecordDefs.sigs_of] *)
Lemma sigs_same : forall Q entry fuel chs, LockstepLog.sigs_of Q entry fuel chs = RecordDefs.sigs_of Q entry fuel chs.
Proof. reflexivity. Qed.

Lemma tr_full : forall P entry fuel chs, tr_of P entry fuel chs = full_tr (res_prog P) entry fuel chs.
Proof. intros. unfold tr_of, full_tr, trace_of. rewrite urun_trun. reflexivity. Qed.

(** what holds at an entry and is still there afterwards: immortal storage, for ever; the objects and the holding variables of the live frames *)
(** the facts of the unfolded root *)
Definition run_facts (Q:prog) (entry fuel:nat) : facts := match find_fn Q entry with Some m => facts_u Q no_dtor fuel m | None => facts0 end.
(** ... of the objects those whose lifetime in the facts goes on: the others are not read again by name ([EndedUse]) *)
Definition sv_of (w:facts) (x:lentry) : hid -> Prop := fun b => b = HStat \/ exists fr e, In (fr,e) (efr x) /\
  ((exists v o, b = HObj fr v /\ alook (eo e) v = Some o /\ covered w (HObj fr v) (epos x) = true) \/ (exists v, b = HVar fr v /\ LifetimeCover.holds e v)).

(** the walk has an everlasting cover of immortal storage *)
Lemma static_cover : forall P entry m fuel, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  In (mkC HStat 0 (inr None) None) (fC (facts_u (res_prog P) no_dtor fuel m)).
Proof.
  intros P entry m fuel W Fm. change (res_prog P) with (map resolve_fn P) in *. set (Q := map resolve_fn P) in *.
  destruct (@RunKinds.root_typed _ P entry m W Fm) as (_ & _ & Pm).
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (F0 := new_fr Q m 0 (Some HRet) [fname m] (0,0)).
  set (WL_ := walk_body Q no_dtor (call_u Q no_dtor fuel) (body m) 0 [] F0 w0).
  assert (Ws : facts_u Q no_dtor fuel m = close_blk 0 (snd WL_)).
  { unfold facts_u. cbv zeta. fold w0. fold F0. unfold declare_params at 1. rewrite Pm. cbn [fold_left filter map]. fold WL_.
    destruct WL_ as [F2 w2]. reflexivity. }
  rewrite Ws. change (fC (close_blk 0 ?w)) with (fC w).
  assert (I0 : In (mkC HStat 0 (inr None) None) (fC w0)) by (cbn; auto).
  eapply WalkCounters.app_In; [exact (WalkCounters.ext_C (WalkCounters.ext_refl (snd WL_)))|].
  unfold WL_. destruct (WalkCounters.walk_body_ok no_dtor (WalkCounters.call_u_ok Q no_dtor fuel) (body m) 0 [] F0 w0) as [_ E2].
  eapply WalkCounters.app_In; [exact (WalkCounters.ext_C E2)|exact I0]. Qed.
Lemma static_ends : forall P entry m fuel bo so, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  ends_after_ (facts_u (res_prog P) no_dtor fuel m) HStat bo so.
Proof. intros P entry m fuel bo so W F. exists (mkC HStat 0 (inr None) None). split; [exact (@static_cover _ _ _ fuel W F)|]. split; [reflexivity|].
  reflexivity. Qed.
(** the cell [q] is the cell of a name of a live frame that holds a managed reference *)
Definition VarCell (x:lentry) (q:Trace.place) : Prop :=
  exists fr e vm v y l c, In (fr,e,vm) (combine (efr x) (evms x)) /\ alook (ev e) v = Some y /\ OriginGhost.managedv y = Some l /\
    alook vm v = Some c /\ q = (vobj c, []).
(** some usable holder, among the entry's survivors, has the token of the cell [q] *)
Definition Other (w:facts) (E:list edge) (t:trace) (gh:OriginGhost.ghost) (x:lentry) (q:Trace.place) : Prop :=
  exists n k y l, usable E gh (sv_of w x) n /\ depth_ok n /\ OriginInv.good E gh n (Some k) y /\ OriginGhost.managedv y = Some l /\ GhostTraceRel.holds t gh q (Some k).

Lemma managed_holds : forall e v y l, alook (ev e) v = Some y -> OriginGhost.managedv y = Some l -> LifetimeCover.holds e v.
Proof. intros e v y l H M. destruct y; cbn in M; try discriminate M. unfold LifetimeCover.holds.
  do 4 eexists. exact H. Qed.

(* ---------- the number of a making ---------- *)
Lemma tokb_tok : forall (tr:trace) r e, nth_error tr r = Some e -> Trace.tok tr r = tokb e.
Proof. intros tr r e H. unfold Trace.tok. rewrite H. destruct e; reflexivity. Qed.
Lemma count_before : forall (tr:trace) r, r <= length tr -> length (filter (Trace.tok tr) (seq 0 r)) = ntok (firstn r tr).
Proof. intros tr. induction r as [|r IH]; intro L; [reflexivity|]. destruct (nth_error tr r) as [e|] eqn:E.
  2:{ apply nth_error_None in E. lia. }
  rewrite seq_S, filter_app, length_app, IH by lia. rewrite (@firstn_S tr r e E). unfold ntok. rewrite filter_app, length_app.
  cbn [Nat.add filter]. rewrite (@tokb_tok tr r e E). destruct (tokb e); reflexivity. Qed.
Lemma mk_number : forall (tr:trace) r rk, r < length tr -> Trace.tok tr r = true -> 1 <= rk <= length (mks tr) -> r = mk tr rk ->
  ntok (firstn r tr) = pred rk.
Proof.
  intros tr r rk L T R E. rewrite <- count_before by lia. set (A := filter (Trace.tok tr) (seq 0 r)).
  assert (S : mks tr = A ++ r :: filter (Trace.tok tr) (seq (S r) (length tr - S r))).
  { unfold mks. replace (length tr) with (r + Datatypes.S (length tr - Datatypes.S r)) at 1 by lia. rewrite seq_app, filter_app.
    cbn [seq Nat.add filter]. rewrite T. reflexivity. }
  assert (N : mk tr (Datatypes.S (length A)) = r).
  { unfold mk. rewrite S. cbn [pred]. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. }
  assert (Datatypes.S (length A) = rk).
  { apply (@GhostTraceRel.mk_inj tr); [rewrite S, length_app; cbn [length]; lia|exact R|congruence]. }
  lia. Qed.

(* ---------- what bridge A gives for one making ---------- *)
Lemma just_nth : forall w lit sn q fs vms sig seg k lo i e, Just w lit sn q fs vms sig k lo seg -> nth_error seg i = Some e ->
  exists lo' hi, ev_rec w lit sn q fs vms sig (k + ntok (firstn i seg)) lo' hi e.
Proof. intros w lit sn q fs vms sig. induction seg as [|x l IH]; intros k lo i e J N; [destruct i; discriminate N|].
  cbn [Just] in J. destruct J as (m & _ & E & J). destruct i as [|i].
  - injection N as ->. exists lo, m. cbn [firstn ntok filter length]. rewrite Nat.add_0_r. exact E.
  - cbn [nth_error] in N. destruct (IH _ _ _ _ J N) as (lo' & hi & R). exists lo', hi.
    replace (k + ntok (firstn (Datatypes.S i) (x :: l))) with (k + ntok [x] + ntok (firstn i l)); [exact R|].
    cbn [firstn]. unfold ntok. cbn [filter]. destruct (tokb x); cbn [length]; lia. Qed.
Lemma ntok_split : forall (tr:trace) n0 r, n0 <= r -> ntok (firstn r tr) = ntok (firstn n0 tr) + ntok (firstn (r - n0) (skipn n0 tr)).
Proof. intros tr n0 r L. unfold ntok. rewrite <- length_app, <- filter_app. f_equal. f_equal.
  rewrite <- (firstn_skipn n0 (firstn r tr)). rewrite firstn_firstn, Nat.min_l by exact L. rewrite skipn_firstn_comm. reflexivity. Qed.
(** [x0] is the first entry of the log that is past the event [r] *)
Definition first_past (L:ulog) (r:nat) (x0:lentry) : Prop := exists L1 L2, L = L1 ++ x0 :: L2 /\ Forall (fun x => en x <= r) L1 /\ r < en x0.
Lemma log_nth : forall w lit sn sig (full:trace) r e, nth_error full r = Some e -> forall L n0, A_log w lit sn sig full n0 L -> n0 <= r ->
  (exists x, In x L /\ r < en x) ->
  exists x0 lo hi, first_past L r x0 /\ ev_rec w lit sn (epos x0) (efr x0) (evms x0) sig (ntok (firstn r full)) lo hi e.
Proof.
  intros w lit sn sig full r e N. induction L as [|x l IH]; intros n0 A Ln Ex; [destruct Ex as (x & [] & _)|].
  cbn [A_log] in A. destruct A as (_ & J & A). destruct (le_lt_dec (en x) r) as [H|H].
  - destruct Ex as (y & [->|Iy] & Ly); [lia|]. destruct (IH (en x) A H (ex_intro _ y (conj Iy Ly))) as (x0 & lo & hi & L0 & R).
    exists x0, lo, hi. destruct L0 as (L1 & L2 & -> & Fa & Lt). split; [|exact R]. exists (x :: L1), L2. split; [reflexivity|].
    split; [constructor; assumption|exact Lt].
  - assert (Ns : nth_error (firstn (en x - n0) (skipn n0 full)) (r - n0) = Some e).
    { rewrite nth_error_firstn. destruct (Nat.ltb_spec (r - n0) (en x - n0)); [|lia]. rewrite nth_error_skipn.
      replace (n0 + (r - n0)) with r by lia. exact N. }
    destruct (just_nth _ _ _ _ _ _ _ _ _ _ _ J Ns) as (lo' & hi & R). exists x, lo', hi. split; [exists [], l; split; [reflexivity|split; [constructor|exact H]]|].
    replace (ntok (firstn r full)) with (ntok (firstn n0 full) + ntok (firstn (r - n0) (firstn (en x - n0) (skipn n0 full)))); [exact R|].
    rewrite firstn_firstn, Nat.min_l by lia. symmetry. apply ntok_split. exact Ln. Qed.

(* ---------- the hold of a making ---------- *)
(** what [RecordStatement.make_rec] says of the hold of a making, but for the interval *)
Definition make_fits (w:facts) (sn q:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (n:node) (src:locus) (b:tribe) (h:hold) : Prop :=
  In h (fH w) /\ hpos h = q /\ loc_is sn fs vms src (hbase h) (hpath h) = true /\ hnode h = n /\ kd_tr (htr h) b = true /\ born_at w q h /\
  exists x, nth_error (fA w) (hown h) = Some x /\ apos x = q /\ abase x = hbase h /\ apath x = hpath h /\ amode x = md_of (htr h) /\
    alook_ (fend w) (hown h) = None.

End WithTable.

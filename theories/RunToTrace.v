(** RunToTrace.v -- from a run of [Sem.v] to the theorem of [TraceProof.v]: the facts about the trace of every run of a well-formed programme
    ([run_walk]: valid, T1, and typed, which gives T2, T3, T4, W; [run_hyps]), and a run that dangles has, in its trace, a dereference of an ended
    object ([dang_in_trace]). *)

From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Wf Trace TraceSem Honest.
From Staccato Require Export TraceExec.
From Staccato Require Resolve FrameWalk RunKinds TypeReach TypedTrace VouchedEvents DanglingTrace TypedStmts RunWalk.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(** what [wf] says of the typing of every function of the resolved programme *)
Lemma tlookup_snd : forall e v t, tlookup e v = Some t -> In t (map snd e).
Proof. induction e as [|[a u] r IH]; intros v t H; [discriminate|]. cbn [tlookup] in H. cbn [map snd]. destruct (Nat.eqb a v).
  - injection H as ->. left. reflexivity.
  - right. exact (IH _ _ H). Qed.
Lemma wf_facts : forall P entry, wf P entry = true -> RunWalk.facts (map resolve_fn P).
Proof.
  intros P entry W n h F. set (Q := map resolve_fn P). unfold wf in W. fold Q in W.
  do 4 (apply andb_prop in W as [W _]). apply andb_prop in W as [Lo Wq].
  unfold lowered in Lo. apply andb_prop in Lo as [_ Lf]. assert (Ih : In h Q). { unfold find_fn in F. apply find_some in F. exact (proj1 F). }
  assert (Wh : wf_fn Q h = true) by (rewrite forallb_forall in Wq; exact (Wq _ Ih)).
  unfold Q in Ih. apply in_map_iff in Ih as (g & Eh & Ig). rewrite forallb_forall in Lf. specialize (Lf _ Ig). unfold lower_fn in Lf.
    apply andb_prop in Lf as [Lf _]. apply andb_prop in Lf as [Sp _].
    assert (Ig0 : infer P (resolve_fn g) = infer Q h) by (subst h; unfold infer, Q; symmetry; apply Resolve.infer_b_res).
    intros v t H. unfold sep_fn in Sp. rewrite Ig0 in Sp. rewrite forallb_forall in Sp.
    destruct (RunKinds.tlookup_some_in _ _ H) as (p & Ip & <-). specialize (Sp _ Ip). destruct (tlookup (vars (infer Q h)) (fst p)); [discriminate|reflexivity].
Qed.

(** the walk of a run: whatever its outcome, the trace is valid, T1 and typed *)
Theorem run_walk : forall P entry fuel chs, wf P entry = true ->
  Valid (tr_of P entry fuel chs) /\ T1 (tr_of P entry fuel chs) /\ TypedTrace.Typed (tr_of P entry fuel chs) /\ VouchedEvents.Vouched (tr_of P entry fuel chs)
  /\ (Dangling (map resolve_fn P) entry fuel chs -> DanglingTrace.DT (tr_of P entry fuel chs)).
Proof.
  intros P entry fuel chs W. unfold tr_of, trace_of, trun.
  destruct (find_fn (map resolve_fn P) entry) as [m|] eqn:F.
  2:{ cbn [snd g0 evs rev]. split; [|split; [|split; [exact TypedTrace.typed_nil|split; [exact VouchedEvents.vouched_nil|]]]].
      3:{ unfold Dangling, run. rewrite F. intros D. cbn in D. discriminate D. }
      - intros i l I. unfold loci in I. destruct i; destruct I.
      - intros i src dst E. destruct i; discriminate. }
  set (Q := map resolve_fn P) in *.
  destruct (@RunKinds.root_typed _ P entry m W F) as (E & Bo & Np). fold Q in E, Bo.
  set (n := snum_prog Q). destruct (texec Q fuel (SBlk (body m)) (env_for Q m) (groot m) (init_stn n chs)) as [[r sg'] g'] eqn:T. cbn [snd].
  pose proof (@RunKinds.wf_prog_ok _ P entry W) as Po. fold Q in Po.
  pose proof (wf_facts P entry W) as Fx. fold Q in Fx.
  pose proof (Fx _ _ F) as Dj.
  assert (W0 : RunWalk.Wr (groot m) [] (env_for Q m) (init_stn n chs) []).
  { split.
    - change (RunWalk.hret (env_for Q m) (groot m) ++ []) with (@nil SimInv.holding). apply FrameWalk.init_wk. exact Np.
    - assert (N : RunWalk.nres (env_for Q m) = Nat.max 1 (length (ret_tys (ret m)))) by reflexivity.
      constructor; [rewrite N; cbn [groot rslot nv]; lia|intros c _ []|intros h c []|intros xs J; discriminate J]. }
  assert (F0 : RunWalk.Frc (infer Q m) (env_for Q m) (groot m)) by (intros v t _ Dc; discriminate Dc).
  assert (A0 : DanglingTrace.Alv [] (init_stn n chs) (env_for Q m) []).
  { split; [|constructor]. assert (Al0 : forall o ob, alook (objt (init_stn n chs)) o = Some ob -> alive ob = true /\ o <= 2 + n).
    { intros o ob H. apply RunKinds.alook_In in H. cbn [init_stn objt] in H. destruct H as [H|H]; [injection H as <- <-; split; [reflexivity|lia]|].
      apply in_app_iff in H as [H|[H|[]]].
      - unfold static_objs in H. apply in_map_iff in H as (k & H & K). injection H as <- <-. apply in_seq in K. split; [reflexivity|lia].
      - injection H as <- <-. split; [reflexivity|lia]. }
    change (DanglingTrace.eids (env_for Q m) (decl (env_for Q m)) ++ []) with (@nil nat). constructor.
    - reflexivity.
    - intros o ob H Z. rewrite (proj1 (Al0 _ _ H)) in Z. discriminate.
    - constructor.
    - intros o [].
    - cbn. lia.
    - cbn. lia.
    - intros o ob H. exact (proj2 (Al0 _ _ H)). }
  destruct (RunWalk.walk2 Q Po Fx fuel (SBlk (body m)) _ _ _ _ _ _ _ _ _ [] [] [] T Bo E (RunKinds.TyH_init n chs) Dj W0 F0 A0)
    as [[(t & (Ev & _) & Gd) Ty] [_ Da]].
  cbn [app] in Ev, Gd. assert (Ty' : TypedStmts.TY g').
  { apply Ty. split; [exact TypedTrace.typed_nil|]. split; [exact VouchedEvents.vouched_nil|]. split; [split; reflexivity|repeat split]. }
  unfold TypedStmts.TY in Ty'. destruct Gd as [Va H1]. assert (Dg : Dangling Q entry fuel chs -> DanglingTrace.DT (rev (evs g'))).
  { unfold Dangling, run. rewrite F. fold n. rewrite <- (texec_exec Q fuel (SBlk (body m)) (env_for Q m) (groot m)), T. cbn [fst snd].
    intros D. destruct r as [e9|]; [|exact (Da D)]. cbn [RunWalk.DA] in Da. rewrite (DanglingTrace.al_dang _ _ _ (proj1 Da)) in D. discriminate. }
  rewrite Ev in Ty', Dg |- *. destruct Ty' as (T_&V_&_). auto.
Qed.
(** a run that dangles has, in its trace, a dereference of a token after
    the end of the object that the token designates *)
Theorem dang_in_trace : forall P entry fuel chs, wf P entry = true -> Dangling P entry fuel chs ->
  Valid (tr_of P entry fuel chs) /\ exists i j t o, i < j /\ j < length (tr_of P entry fuel chs) /\ nth_error (tr_of P entry fuel chs) i = Some (EEnd o)
    /\ In t (derefs (tr_of P entry fuel chs) j) /\ tok (tr_of P entry fuel chs) t = true /\ fst (des (tr_of P entry fuel chs) t) = o.
Proof.
  intros P entry fuel chs W D. destruct (run_walk P entry fuel chs W) as (Va&_&_&_&Dg). split; [exact Va|]. apply Dg.
  assert (L : lowered P = true). { unfold wf in W. do 5 (apply andb_prop in W as [W _]). exact W. }
  apply (proj1 (proj2 (Resolve.bridge_verdicts P entry L))). exact D.
Qed.
Theorem tr_T4 : forall P entry fuel chs, wf P entry = true -> T4 (tr_of P entry fuel chs).
Proof. intros. apply TypedTrace.typed_T4. apply (run_walk P entry fuel chs). assumption. Qed.
Theorem tr_W : forall P entry fuel chs, wf P entry = true -> Trace.W (tr_of P entry fuel chs).
Proof. intros. apply TypedTrace.typed_W. apply (run_walk P entry fuel chs). assumption. Qed.

Theorem run_hyps : forall P entry fuel chs, wf P entry = true ->
  Valid (tr_of P entry fuel chs) /\ T1 (tr_of P entry fuel chs) /\ T2 (tr_of P entry fuel chs) /\ T3 (tr_of P entry fuel chs).
Proof.
  intros P entry fuel chs W. destruct (run_walk P entry fuel chs W) as (Va & H1 & Ty & _).
  split; [exact Va|]. split; [exact H1|]. split; [exact (TypedTrace.typed_T2 _ Ty)|]. exact (TypedTrace.typed_T3 _ Ty).
Qed.

End WithTable.

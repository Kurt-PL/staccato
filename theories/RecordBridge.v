(** RecordBridge.v -- bridge A: the walk of the rule recorded what the run does.  [RecordStatement.A_log] along every run of an unfolded root, with [sig]
    the node stream of [MakingNodes.sig_run]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf Resolve UnfoldedFacts WalkCounters TraceSem LoggedRun RunKinds LifetimeCover RecordStatement RecordEventsOk LifetimeCoverRun WalkRecords MakingNodes RecordLog RecordLeafStmt RecordRun.

From Staccato Require Import ResultCellsEmpty.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition A_bridge_at (sigs:prog -> nat -> nat -> list nat -> list node) : Prop := forall P entry m fuel chs,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let Q := res_prog P in
  A_log (facts_u Q no_dtor fuel m) (2 * (2 + snum_prog Q)) (snum_prog Q) (fun k => nth k (sigs Q entry fuel chs) (Rule.V HStat 2))
    (run_tr Q entry fuel chs) 0 (log_of Q entry fuel chs).

(** the justified log: also its entries do not go back ([RecordLog.chain]) *)
Theorem chain_run : forall P entry m fuel chs, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  chain (facts_u (res_prog P) no_dtor fuel m) (snum_prog (res_prog P))
        (fun k => nth k (sig_run (res_prog P) entry fuel chs) (Rule.V HStat 2))
        (rev (evs (snd (fst (urun (res_prog P) entry fuel chs))))) (snd (urun (res_prog P) entry fuel chs)).
Proof.
  intros P entry m fuel chs W0 Fm. set (Q := res_prog P) in *.
  set (ws := facts_u Q no_dtor fuel m). set (sn := snum_prog Q). set (sig := fun k => nth k (sig_run Q entry fuel chs) (Rule.V HStat 2)).
  unfold urun. rewrite Fm. destruct fuel as [|f]; [exact I|].
  assert (Fm' : find_fn (map resolve_fn P) entry = Some m) by exact Fm.
  pose proof (@wf_prog_ok _ P entry W0) as Po. change (map resolve_fn P) with Q in Po.
  assert (Qst : forall n h, find_fn Q n = Some h -> Stat h) by (intros n h; apply (@find_resolved P)).
  assert (Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h))) by (intros n h; apply (@resolved_params P)).
  destruct (@root_typed _ P entry m W0 Fm') as (Ty & Bo & Pm). change (map resolve_fn P) with Q in Ty, Bo.
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (F0 := new_fr Q m 0 (Some HRet) [fname m] (0,0)).
  destruct (WL Q (S f) (body m) 0 [] F0 w0) as [F2 w2] eqn:Wq.
  assert (W2 : snd (WL Q (S f) (body m) 0 [] F0 w0) = w2) by (rewrite Wq; reflexivity).
  set (w3 := w2).
  assert (Ws : ws = close_blk 0 w3).
  { unfold ws, facts_u. cbv zeta. fold w0. fold F0. unfold declare_params at 1. rewrite Pm. cbn [fold_left filter map].
    change (walk_body Q no_dtor (call_u Q no_dtor (S f)) (body m) 0 [] F0 w0) with (WL Q (S f) (body m) 0 [] F0 w0). rewrite Wq. reflexivity. }
  pose proof (@wl_ext _ Q (S f) (body m) 0 [] F0 w0) as [_ E2]. rewrite W2 in E2.
  assert (E3 : WalkCounters.ext 0 0 w2 w3) by apply WalkCounters.ext_refl.
  assert (H3 : fpos w3 = fpos w2) by (rewrite (ext_pos E3); lia).
  assert (B0 : 0 < fnblk w0) by (cbn; lia).
  assert (B3 : 0 < fnblk w3) by (pose proof (ext_nb E2); pose proof (ext_nb E3); lia).
  assert (R : Fut [] (close_blk 0 w3) ws).
  { rewrite Ws. split; [apply app_refl|]. split; [split; [lia|apply incl_refl]|]. intros i _. split; [intros []|reflexivity]. }
  destruct (@Fut_close [] 0 w3 ws B3 (fun x => x) R) as (Fu3 & Be3 & Bs3).
  assert (Fu2 : Fut [0] w2 ws) by exact (Fut_ext E3 Fu3).
  assert (Bs0 : bs (blook ws 0) = 1).
  { rewrite Bs3, (ext_B E3) by (pose proof (ext_nb E2); lia). rewrite (ext_B E2 B0). reflexivity. }
  assert (X2 : Fx w2 ws).
  { rewrite Ws. apply fx_close. }
  assert (En : env_for Q m = mkEnv [] [] [] None (frame_ti Q m) (ret m)) by (unfold env_for; rewrite Pm; reflexivity).
  set (s0 := init_stn (snum_prog Q) chs).
  assert (V : Inv (infer Q m) [] (groot m) (env_for Q m)).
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
  assert (Id : ids_ok sn s0) by (split; [reflexivity|change (gid s0) with 1; unfold sn; lia]).
  assert (Rn : Run sn (infer Q m) (ret m) (init_oty_n (snum_prog Q)) [] [] (env_for Q m) (groot m) s0).
  { constructor; [exact V|reflexivity|exact Ty|apply TyH_init|exact Id| |rewrite En; reflexivity].
    assert (E0 : forall r, empty (groot m) r) by (intros r (p & t & [])).
    assert (Sb : forall r, In r (rslots (groot m) (env_for Q m)) -> r < nv (groot m)).
    { intros r I. rewrite rslots_split in I. apply in_app_or in I as [I|[]]. unfold sblock, nslots in I. rewrite En in I. cbn [ert] in I. apply in_seq in I.
      change (nv (groot m)) with (Nat.max 1 (length (ret_tys (ret m)))). change (rslot (groot m)) with 0 in I. lia. }
    constructor; [intros c []|split; [intros x r []|intros x c []]|constructor|intros r []|intros _ r _; apply E0].
    - exact Sb.
    - intros r v c _ [].
    - intros r c _ [].
    - intros r _ []. }
  assert (Ws0 : WSt F0 0 (infer Q m) (ret m) HRet 1 0 w0 1).
  { constructor; try reflexivity. constructor. }
  assert (Op : Open ws [0] 2 (fpos w2)).
  { intros i [<-|[]]. rewrite Bs0, Be3, H3. lia. }
  assert (Bn : Born F0 [] [0]).
  { split; [left; reflexivity|intros v []]. }
  assert (Fh : Fresh F0 (dnl (body m))) by (intros v _; split; reflexivity).
  assert (Li : LI ws sn sig (groot m) []).
  { split; [exact I|]. split; [constructor|]. exists 0. split; [exact I|]. split; [apply Nat.le_0_l|]. intros c []. }
  assert (Sg : sig_run Q entry (S f) chs = ulist Q f 0 (S f) [] (Rule.V HRet 0) (body m) 1 0 1 (env_for Q m) (groot m) s0).
  { unfold sig_run. rewrite Fm. rewrite usigs_blk. reflexivity. }
  assert (Ag : agr sig (nt (groot m)) (ulist Q f 0 (S f) [] (Rule.V HRet 0) (body m) 1 0 1 (env_for Q m) (groot m) s0)).
  { intros i _. unfold sig. rewrite Sg. reflexivity. }
  assert (LO : LOK' Q ws sn sig f) by (apply (@list_ok' _ Q Po Qst Qnd), (@sok _ Q Po Qst Qnd)).
  pose proof (LO (body m) 0 1 0 1 (S f) [] HRet (infer Q m) (ret m) (env_for Q m) (groot m) s0 [] (init_oty_n (snum_prog Q)) [] F0 w0 0 [] []
                 ltac:(lia) Rn (body_ok_blk Bo) (st_nolet (Qst _ _ Fm)) (fun v _ (I0:In v []) => match I0 with end) (st_nd (Qst _ _ Fm)) Ws0) as H.
  cbv zeta in H. rewrite W2 in H.
  specialize (H X2 Fu2 ltac:(constructor; [exact B0|constructor]) ltac:(constructor; [intros []|constructor]) Op Bn Fh Li Ag).
  fold s0. rewrite (@uexec_blk _ Q).
  pose proof (@exit_concl _ ws sn sig _ _ _ _ (1 + pl_ Q (S f) (body m) + 1) 0 [] (env_for Q m) (length (decl (env_for Q m))) H eq_refl) as [C _].
  exact C.
Qed.

Theorem A_bridge_run : A_bridge_at sig_run.
Proof. intros P entry m fuel chs W Fm. cbv zeta. unfold run_tr, log_of.
  exact (proj1 (chain_A_log _ _ _ _ _ (chain_run P entry fuel chs W Fm))). Qed.
End WithTable.

(** RunLap.v -- the two log facts of [LoopInduction] for the whole run ([run_lap]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf CallContract Resolve UnfoldedFacts Trace TraceSem LifetimeCover LoggedRun.
From Staccato Require Import Branches.
From Staccato Require Import WalkCounters RunKinds RecordEventsOk LifetimeCoverRun LoopWalk LoopRun LoopWalkBeside LoopInduction NamedLoci EndedNames.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the two log facts, for the whole run *)
Theorem run_lap : forall P entry m fuel chs, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let Q := res_prog P in let W := facts_u Q no_dtor fuel m in let S0 := snd (urun Q entry fuel chs) in
  ContL S0 /\ LPn W (rev (evs (snd (fst (urun Q entry fuel chs))))) S0 [] /\
  (fbad W = false -> LN W (2 + snum_prog Q) (rev (evs (snd (fst (urun Q entry fuel chs))))) S0 [] /\ TN W (2 + snum_prog Q) (rev (evs (snd (fst (urun Q entry fuel chs))))) S0).
Proof.
  intros P entry m fuel chs W0 Fm Q W S0. unfold S0, urun. change (find_fn Q entry) with (find_fn (res_prog P) entry). rewrite Fm.
  destruct fuel as [|f]; [split; [exact Logic.I|split; [apply lpn_nil|intros _; split; [apply ln_nil|constructor]]]|].
  assert (Fm' : find_fn (map resolve_fn P) entry = Some m) by exact Fm.
  pose proof (@wf_prog_ok _ P entry W0) as Po. change (map resolve_fn P) with Q in Po.
  assert (Qst : forall n h, find_fn Q n = Some h -> LifetimeCover.Stat h) by (intros n h; apply (@find_resolved P)).
  assert (Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h))) by (intros n h; apply (@resolved_params P)).
  destruct (@root_typed _ P entry m W0 Fm') as (Ty & Bo & Pm). change (map resolve_fn P) with Q in Ty, Bo.
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (F0 := new_fr Q m 0 (Some HRet) [fname m] (0,0)).
  assert (G0 : WG F0 w0 0).
  { split.
    - split; [intros ? ? ? H; discriminate H|]. split; [intros ? ? ? H; discriminate H|]. cbn. lia.
    - split; [cbn; lia|]. split.
      + intros j q H. unfold blook, alook_, w0 in H. cbn [with_C open_blk facts0 fblk fnblk find fst snd] in H.
        destruct (Nat.eqb 0 j); cbn [snd bpar] in H; discriminate H.
      + split; [intros h []|intros f0 o0 a0 []]. }
  pose proof (@wl_res _ Q (S f) (body m) 0 [] F0 w0 G0) as R. destruct (res_wg R G0) as (G2 & _ & _).
  destruct (WL Q (S f) (body m) 0 [] F0 w0) as [F2 w2] eqn:Wq. cbn [fst snd] in G2.
  assert (Ws : W = close_blk 0 w2).
  { unfold W, facts_u. cbv zeta. fold w0. fold F0. unfold declare_params at 1. rewrite Pm. cbn [fold_left filter map].
    change (walk_body Q no_dtor (call_u Q no_dtor (S f)) (body m) 0 [] F0 w0) with (WL Q (S f) (body m) 0 [] F0 w0). rewrite Wq. reflexivity. }
  assert (Bk : forall j, bpar (blook W j) = bpar (blook w2 j)).
  { intro j. rewrite Ws, close_bpar. reflexivity. }
  assert (Wfw : WFb W).
  { intros j q H. rewrite Bk in H. destruct G2 as (_ & _ & Wf & _ & _). exact (Wf j q H). }
  assert (Fnb : fnblk W = fnblk w2) by (rewrite Ws; reflexivity).
  assert (In0 : Inc W w0 w2).
  { split; [lia|]. split.
    - intros j Hj. change (fnblk w0) with 1 in Hj. rewrite Ws.
      rewrite (@blook_cons w2 (close_blk 0 w2) j 0 _ eq_refl) by lia. reflexivity.
    - split; [intros h H _; rewrite Ws in H; cbn [close_blk fH] in H; exact H|split; [rewrite Ws; apply incl_refl|split; [intros f0 o0 a0 H _; rewrite Ws in H; exact H|rewrite Ws; intro H; exact H]]]. }
  assert (Wp : WPl Q W (S f) (body m) 0 1 0).
  { exists F0, 0, [], w0. split; [reflexivity|]. split; [exact G0|]. split; [reflexivity|]. split; [reflexivity|]. rewrite Wq. exact In0. }
  set (s0 := init_stn (snum_prog Q) chs).
  assert (En : env_for Q m = mkEnv [] [] [] None (frame_ti Q m) (ret m)) by (unfold env_for; rewrite Pm; reflexivity).
  assert (V : Inv (infer Q m) [] (TraceSem.groot m) (env_for Q m)).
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
  assert (T : Typ (infer Q m) (ret m) (init_oty_n (snum_prog Q)) [] [] (env_for Q m) (TraceSem.groot m) s0).
  { constructor; [exact V|reflexivity|exact Ty|apply TyH_init]. }
  assert (C : Core [] 0 (env_for Q m) (TraceSem.groot m) s0 []).
  { assert (No : forall n, ~ HasS [] 0 (env_for Q m) (TraceSem.groot m) n).
    { intros n H. unfold HasS in H. apply has_cons in H. rewrite En in H. destruct H as [[(v & c & H & _)|(o & i & H & _)]|(b & H)]; try discriminate H.
      destruct b as [|f0 v|f0 o]; cbn [Named] in H; [exact H| |].
      - destruct H as (e0 & m0 & c & [] & _).
      - destruct H as (e0 & i & [] & _). }
    split; [intros x n []|]. split; [intros n H; destruct (No n H)|]. split; [intros n H; destruct (No n H)|].
    split; [exact Logic.I|intros x []]. }
  assert (LO : LOK Q W f) by (apply list_of; try assumption; apply sok; assumption).
  rewrite (@uexec_blk _ Q).
  assert (Ow : OwnL Q W (S f) (body m) 1).
  { split; [intros a r _ I; exact (@facts_jump TB Q no_dtor (S f) m a r I)|]. split; [intros a _ I; exact (@facts_left TB Q no_dtor (S f) m a I)|].
    split; [|intros a f0 o0 _ I; exact (proj1 (Forall_forall _ _) (@facts_known TB Q no_dtor (S f) m) _ I)].
    rewrite Ws. cbn [close_blk fpos]. pose proof (wl_walk Q (S f) (body m) 0 [] F0 w0) as E. rewrite Wq in E. cbn [snd] in E. rewrite (WalkCounters.ext_pos E).
    change (pl_ Q (S f) (body m)) with (WalkCounters.nposl Q (S f) (body m)). cbn [w0 with_C open_blk facts0 fpos]. lia. }
  assert (Nl1 : ~ left W 1).
  { intro I. apply (@facts_left TB Q no_dtor (S f) m 1), Ml_in in I. unfold inr_ in I. lia. }
  assert (Ew0 : ewhy (env_for Q m) = None) by (rewrite En; reflexivity).
  assert (Nm9 : fbad W = false -> NR W (2 + snum_prog Q) [] true (env_for Q m) [] (blockend (1 + pl_ Q (S f) (body m) + 1) 0 [] (env_for Q m) (length (decl (env_for Q m))) (ugo Q f 0 (S f) [] (body m) 1 0 (env_for Q m) (TraceSem.groot m) s0 []))).
  { intro Bd. apply (@block_n _ Q Po Qst Qnd W Wfw (2 + snum_prog Q) f) with (I := infer Q m) (rt := ret m) (O := init_oty_n (snum_prog Q)); try assumption.
    - apply list_n; try assumption. apply sokn; assumption.
    - lia.
    - exact (body_ok_blk Bo).
    - exact (st_nolet (Qst _ _ Fm)).
    - intros v _ [].
    - exact (st_nd (Qst _ _ Fm)).
    - constructor.
    - apply le_n.
    - constructor.
    - split; [reflexivity|]. cbn. lia.
    - intros v i Hv. rewrite En in Hv. discriminate Hv. }
  pose proof (@block_ok _ Q Po Qst Qnd W f LO (body m) 0 1 0 (S f) [] (infer Q m) (ret m) (init_oty_n (snum_prog Q)) [] (env_for Q m) (TraceSem.groot m) s0 []
                ltac:(lia) T Ew0 (body_ok_blk Bo) (st_nolet (Qst _ _ Fm)) (fun v _ (I0:In v []) => match I0 with end) (st_nd (Qst _ _ Fm))
                (Forall_nil _) (le_n _) Wp C (Forall_nil _) Ow Nl1
                (fun f0 o0 (I0 : In (Ends f0 o0 (1 + pl_ Q (S f) (body m) + 1)) (falt W)) => ltac:(pose proof (proj1 (Forall_forall _ _) (@facts_known TB Q no_dtor (S f) m) _ I0) as X; cbn [known] in X; apply Ml_in in X; unfold inr_ in X; change (nposl Q (S f) (body m)) with (pl_ Q (S f) (body m)) in X; lia))) as [Rp _].
  cbv zeta in Rp. destruct Rp as [(N & EN & _ & Lp) Ct _ Okk].
  rewrite app_nil_r in EN. rewrite <- EN in Lp. split; [exact Ct|]. split; [exact Lp|]. intro Bd. specialize (Nm9 Bd).
  destruct Nm9 as [(N9 & E9 & A9) B9 _]. rewrite app_nil_r in E9. rewrite <- E9 in A9. split; [exact A9|].
  match type of B9 with fst (fst (fst ?x)) = None -> _ => destruct (fst (fst (fst x))) as [e9|] eqn:O9 end; [|exact (B9 eq_refl)].
  destruct (Okk e9 eq_refl) as (_ & Qe & _). exact (still_av _ Qe). Qed.

End WithTable.

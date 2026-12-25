(** Lockstep.v -- [B1]: the relation between the ghost by origins and the trace holds at every boundary of every run of a well-formed
    (resolved) programme. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Resolve TraceSem SimInv FrameWalk RunKinds TypedTrace VouchedEvents DanglingTrace TypedStmts RunWalk GhostTraceRel LockstepBase LockstepWay LockstepRun LockstepCalls RunToTrace.
From Staccato Require OriginGhost OriginInvRun.
From Staccato Require MakingNodes GhostNodes.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma names_res : forall P, names_ok (map resolve_fn P).
Proof. intros P g h F. rewrite Resolve.find_fn_res in F. destruct (find_fn P g) as [g0_|]; [|discriminate F]. injection F as <-. apply OriginInvRun.fn_names. Qed.

(** [chk] is any test that the relation passes; [ibad = None]: no boundary that the run reaches fails it, and so the relation is what every
    boundary satisfies.  Where the run completes, its final state is related to the trace; the runs stay the same runs. *)
Theorem B1 : forall P entry m fuel chs chk, wf P entry = true -> find_fn (map resolve_fn P) entry = Some m -> passes chk ->
  let Q := map resolve_fn P in let s := init_stn (snum_prog Q) chs in
  let J := OriginGhost.iexec Q chk fuel 0 0 1 (Rule.V HRet 0) fuel (SBlk (body m)) (OriginGhost.mkI (env_for Q m) s (OriginGhost.g0 (OriginGhost.init_alpha s)) None true 0) in
  let '((r, sg'), g') := trun Q entry fuel chs in
  OriginGhost.ibad J = None /\
  match r with
  | Some e' => OriginGhost.is_ J = sg' /\ OriginGhost.ie J = e' /\ OriginGhost.iok J = true /\ Rel (rev (evs g')) (vm g') (rslot g') (OriginGhost.ig J) e' sg'
  | None => OriginGhost.iok J = false
  end /\
  (forall p Ks, GhostNodes.NA (groot m) g' (MakingNodes.usigs Q fuel p 0 0 1 fuel Ks (Rule.V HRet 0) (SBlk (body m)) (env_for Q m) (groot m) s)
                  (OriginGhost.g0 (OriginGhost.init_alpha s)) (OriginGhost.ig J) (match r with Some _ => true | None => false end)).
Proof.
  intros P entry m fuel chs chk W F Pa Q s J. fold Q in F. unfold trun. rewrite F. set (n := snum_prog Q) in *. change (init_stn n chs) with s.
  destruct (texec Q fuel (SBlk (body m)) (env_for Q m) (groot m) s) as [[r sg'] g'] eqn:T.
  destruct (@RunKinds.root_typed _ P entry m W F) as (E & Bo & Np). fold Q in E, Bo.
  pose proof (@RunKinds.wf_prog_ok _ P entry W) as Po. fold Q in Po.
  pose proof (wf_facts P entry W) as Fx. fold Q in Fx.
  pose proof (Fx _ _ F) as Dj.
  pose proof (names_res P) as Na. fold Q in Na.
  assert (W0 : RunWalk.Wr (groot m) [] (env_for Q m) s []).
  { split.
    - change (RunWalk.hret (env_for Q m) (groot m) ++ []) with (@nil SimInv.holding). apply FrameWalk.init_wk. exact Np.
    - constructor; [apply le_n|intros c _ []|intros h c []|intros x X; discriminate X]. }
  assert (F0 : RunWalk.Frc (infer Q m) (env_for Q m) (groot m)) by (intros v t _ Dc; discriminate Dc).
  assert (A0 : DanglingTrace.Alv [] s (env_for Q m) []).
  { split; [|constructor]. assert (Al0 : forall o ob, alook (objt s) o = Some ob -> alive ob = true /\ o <= 2 + n).
    { intros o ob H. apply RunKinds.alook_In in H. cbn [s init_stn objt] in H. destruct H as [H|H]; [injection H as <- <-; split; [reflexivity|lia]|].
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
  assert (Ty0 : TypedStmts.TY (groot m)).
  { split; [exact TypedTrace.typed_nil|]. split; [exact VouchedEvents.vouched_nil|]. split; [split; reflexivity|repeat split]. }
  assert (Cb0 : Bc (groot m) []) by (split; reflexivity).
  assert (Sc0 : OriginInvRun.Sc [] (env_for Q m)).
  { unfold env_for. rewrite Np. cbn [map]. constructor; unfold OriginInvRun.dns, OriginInvRun.keys; cbn [ev eo decl map].
    - intros v [[]|[]].
    - constructor.
    - constructor.
    - intros d []. }
  assert (Nd : NoDup (Resolve.dnums (SBlk (body m)))).
  { destruct (Na _ _ F) as (_ & Nd & _). exact Nd. }
  assert (Ah : OriginInvRun.ahead [] (env_for Q m) (Resolve.dnums (SBlk (body m)))).
  { intros v _. unfold OriginInvRun.dns, env_for. cbn [decl map]. auto. }
  assert (Rl0 : grel [] (groot m) (OriginGhost.g0 (OriginGhost.init_alpha s)) (env_for Q m) s).
  { unfold grel. constructor.
    - constructor; [reflexivity|]. intros k Rk. cbn in Rk. lia.
    - intros v x l Hv. unfold env_for in Hv. rewrite Np in Hv. discriminate Hv.
    - intros o ob q x l Ho _ Hq. apply RunKinds.alook_In in Ho. exfalso. cbn [s init_stn objt] in Ho.
      assert (C : cells ob = []).
      { destruct Ho as [H|H]; [injection H as _ <-; reflexivity|]. apply in_app_iff in H as [H|[H|[]]].
        - unfold static_objs in H. apply in_map_iff in H as (k & H & _). injection H as _ <-. reflexivity.
        - injection H as _ <-. reflexivity. }
      rewrite C in Hq. discriminate Hq.
    - constructor.
      + intros k X Rk. cbn in Rk. lia.
      + intros o ob q x l Ho _ Hq. apply RunKinds.alook_In in Ho. exfalso. cbn [s init_stn objt] in Ho.
        assert (C : cells ob = []).
        { destruct Ho as [H|H]; [injection H as _ <-; reflexivity|]. apply in_app_iff in H as [H|[H|[]]].
          - unfold static_objs in H. apply in_map_iff in H as (k & H & _). injection H as _ <-. reflexivity.
          - injection H as _ <-. reflexivity. }
        rewrite C in Hq. discriminate Hq.
      + cbn [s init_stn litid nid]. lia.
      + intros v oid X. unfold env_for in X. cbn [eo] in X. destruct X.
    - intros xs i x l X. discriminate X. }
  assert (Kp0 : Kept [] (OriginGhost.g0 (OriginGhost.init_alpha s)) []) by (intros q k []).
  assert (Aw0 : Away (groot m) []) by (intros q k []).
  pose proof (@lockstep _ Q Po Fx Na fuel (SBlk (body m)) [] chk 0 0 1 (Rule.V HRet 0) fuel (init_oty_n n) (infer Q m) (ret m) (env_for Q m) (groot m) s r sg' g'
                [] [] [] [] (OriginGhost.g0 (OriginGhost.init_alpha s)) None 0 (le_n _) T Bo E (RunKinds.TyH_init n chs) Dj W0 F0 A0 Ty0 Cb0 Sc0 Ah Nd Rl0 Kp0 Aw0 Pa) as L.
  cbv zeta in L. fold J in L. destruct L as [[B L] NS]. split; [exact B|]. split; [|exact NS]. destruct r as [e'|]; [|exact L].
  destruct L as (A1 & A2 & A3 & A4 & _). auto. Qed.
End WithTable.

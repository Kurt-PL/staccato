(** NodeAgreement.v -- the two node streams agree ([Sigs_agree]: the nodes of [MakingNodes.sig_run] and the signatures of [OriginGhost], [RecordDefs.sigs_of], at every making
    by a reference expression), from the strengthened lockstep; hence bridge A in the form of [RecordStatement.A_bridge]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceSem LoggedRun RecordDefs RecordStatement MakingNodes RecordBridge.
From Staccato Require RecordLeaf Lockstep.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition Sigs_agree : Prop := forall P entry m fuel chs k dst src x,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let Q := res_prog P in
  nth_error (filter tokb (run_tr Q entry fuel chs)) k = Some (EMake dst src x) ->
  nth k (sig_run Q entry fuel chs) (V HStat 2) = nth k (sigs_of Q entry fuel chs) (V HStat 2).

Theorem sigs_agree : Sigs_agree.
Proof.
  intros P entry m fuel chs k dst src x W F Q N.
  pose proof (@Lockstep.B1 _ P entry m fuel chs (fun _ _ _ _ _ => 0) W F (fun _ _ _ _ _ _ => eq_refl)) as H.
  cbv zeta in H. change (map resolve_fn P) with Q in H.
  assert (F' : find_fn Q entry = Some m) by exact F.
  unfold run_tr in N. rewrite <- (urun_trun Q entry fuel chs) in H.
  destruct (urun Q entry fuel chs) as [[[r sg'] g'] L] eqn:U. cbn [fst snd] in H, N.
  destruct H as (_ & _ & NS). destruct (NS 1 []) as (l & ts & A & T & G & _).
  assert (El : rev (evs g') = l).
  { unfold RecordLeaf.adds in A. rewrite A. cbn [evs g0]. rewrite app_nil_r. apply rev_involutive. }
  rewrite El in N. destruct (G _ _ _ _ N) as (n & P1 & P2).
  assert (S1 : sig_run Q entry fuel chs = usigs Q fuel 1 0 0 1 fuel [] (V HRet 0) (SBlk (body m)) (env_for Q m) (groot m) (init_stn (snum_prog Q) chs))
    by (unfold sig_run; rewrite F'; reflexivity).
  assert (S2 : sigs_of Q entry fuel chs = ts).
  { unfold sigs_of. rewrite F'. exact T. }
  rewrite S1, S2. rewrite (nth_error_nth _ _ (V HStat 2) P1), (nth_error_nth _ _ (V HStat 2) P2). reflexivity. Qed.

Section C.
  Variables (w:facts) (lit sn:nat) (s1 s2:nat -> node) (tr:trace).
  Hypothesis Ag : forall k dst src x, nth_error (filter tokb tr) k = Some (EMake dst src x) -> needs_hold lit src x = true -> s1 k = s2 k.
  Lemma just_agree : forall q fs vms seg pre post lo, tr = pre ++ seg ++ post ->
    Just w lit sn q fs vms s1 (ntok pre) lo seg -> Just w lit sn q fs vms s2 (ntok pre) lo seg.
  Proof. intros q fs vms. induction seg as [|e r IH]; intros pre post lo E J; [exact I|]. cbn [Just] in *.
    destruct J as (m & L & [A B] & J). exists m. split; [exact L|]. split; [split; [exact A|]|].
    - intros d s x Ee H. assert (S : s1 (ntok pre) = s2 (ntok pre)).
      { assert (Nh : needs_hold lit s x = true) by (apply andb_prop in H as [H _]; exact H).
        eapply Ag; [|exact Nh]. rewrite E, filter_app. unfold ntok.
        rewrite nth_error_app2 by apply le_n. rewrite Nat.sub_diag. cbn [app filter]. rewrite Ee. reflexivity. }
      rewrite <- S. exact (B d s x Ee H).
    - replace (ntok pre + ntok [e]) with (ntok (pre ++ [e])) in * by (unfold ntok; rewrite filter_app, length_app; reflexivity).
      apply (IH (pre ++ [e]) post); [rewrite <- app_assoc; exact E|exact J]. Qed.
  Lemma log_agree : forall L n0, A_log w lit sn s1 tr n0 L -> A_log w lit sn s2 tr n0 L.
  Proof. induction L as [|y r IH]; intros n0 H; [exact I|]. cbn [A_log] in *. cbv zeta in *. destruct H as (A & J & H).
    split; [exact A|]. split; [|apply IH, H].
    apply (@just_agree (epos y) (efr y) (evms y) _ (firstn n0 tr) (skipn (en y - n0) (skipn n0 tr))); [|exact J].
    rewrite firstn_skipn, firstn_skipn. reflexivity. Qed.
End C.

(** bridge A *)
Theorem a_bridge : A_bridge.
Proof. intros P entry m fuel chs W Fm. cbv zeta.
  eapply log_agree; [|exact (A_bridge_run P entry fuel chs W Fm)].
  intros k dst src x N _. exact (@sigs_agree P entry m fuel chs k dst src x W Fm N). Qed.
End WithTable.

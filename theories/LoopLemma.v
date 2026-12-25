(** LoopLemma.v -- [H_lap] of [NoDisturbRun.run_D7_from]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf CallContract UnfoldedFacts Trace TraceSem LifetimeCover GhostTraceRel LoggedRun LockstepLog RecordDefs.
From Staccato Require Import Branches.
From Staccato Require Import WalkCounters RunKinds RecordEventsOk LifetimeCoverRun LoopWalk LoopRun LoopWalkBeside LoopInduction RunLap NoDisturbRun.
From Staccato Require RecordBridge RecordLog CellNames.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma named_loc : forall sn fs vms b n, Named fs vms b n -> loc_is sn fs vms (n, []) b [] = true.
Proof. intros sn fs vms [|f v|f o] n H; cbn [Named] in H; [destruct H| |]; unfold loc_is; cbn [fst snd map nl_eqb andb].
  - destruct H as (e & m & c & I & A & ->). apply existsb_exists. exists ((f,e),m). split; [exact I|]. cbn [fst snd].
    rewrite Nat.eqb_refl, A, Nat.eqb_refl. reflexivity.
  - destruct H as (e & i & I & A & ->). apply existsb_exists. exists (f,e). split; [exact I|]. cbn [fst snd].
    rewrite Nat.eqb_refl, A, Nat.eqb_refl. reflexivity. Qed.
Lemma loc_named : forall sn fs vms l b p, loc_is sn fs vms l b p = true -> b <> BStat -> Named fs vms b (fst l).
Proof. intros sn fs vms l [|f v|f o] p H N; [congruence| |]; unfold loc_is in H; apply andb_prop in H as [_ H]; cbn [Named].
  - apply existsb_exists in H as ([[fr e] m] & I & H). cbn [fst snd] in H. apply andb_prop in H as [A B]. apply Nat.eqb_eq in A. subst fr.
    destruct (alook m v) as [c|] eqn:C; [|discriminate B]. apply Nat.eqb_eq in B. exists e, m, c. auto.
  - apply existsb_exists in H as ([fr e] & I & H). cbn [fst snd] in H. apply andb_prop in H as [A B]. apply Nat.eqb_eq in A. subst fr.
    destruct (alook (eo e) o) as [i|] eqn:C; [|discriminate B]. apply Nat.eqb_eq in B. exists e, i. auto. Qed.

Lemma last_rev : forall L1 n0, RecordLog.lasten n0 L1 = match rev L1 with [] => n0 | x :: _ => en x end.
Proof. induction L1 as [|a r IH]; intro n0; [reflexivity|]. cbn [RecordLog.lasten rev]. rewrite IH. destruct (rev r); reflexivity. Qed.
Lemma last_en_rev : forall L1, RecordLog.last_en (rev L1) = RecordLog.lasten 0 L1.
Proof. intro L1. rewrite last_rev. destruct (rev L1); reflexivity. Qed.

Lemma lap_settled : forall w sn0 sig t C x D, RecordLog.chain w sn0 sig t (C ++ x :: D) -> elap x <> None ->
  forall rs, In rs (esl x) -> look (tmem (firstn (en x) t)) (vobj rs, []) = None.
Proof. intros w sn0 sig t. induction C as [|c C IH]; intros x D H N.
  - cbn [app RecordLog.chain] in H. destruct H as (_ & _ & _ & _ & _ & _ & [H _] & _). destruct (H N) as (y & r & E & _ & S). injection E as <- _. exact S.
  - cbn [app RecordLog.chain] in H. exact (IH x D (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 H))))))) N). Qed.

Theorem h_lap : forall P entry m fuel chs, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  NoDisturbRun.H_lap P entry fuel chs m.
Proof.
  intros P entry m fuel chs W0 Fm. unfold H_lap. cbv zeta.
  intros t i dst lt x l k L1 xt L2 M1 xi M2 h Pr Ft Fi Le Pos Ih Hpos Hloc Hborn (p' & Hxi).
  set (Q := res_prog P) in *. set (W := facts_u Q no_dtor fuel m) in *. set (S0 := snd (urun Q entry fuel chs)).
  set (full := full_tr Q entry fuel chs) in *.
  destruct (@run_lap _ P entry m fuel chs W0 Fm) as (Ct & [Lp Lk] & _). fold Q in Ct, Lp, Lk. fold W in Lp, Lk. fold S0 in Ct, Lp, Lk.
  change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in Lp, Lk.
  assert (EL : log_of Q entry fuel chs = rev S0) by reflexivity.
  assert (Lt : t < i) by exact (pr_lt Pr).
  destruct Ft as (Et & Ft1 & Ft2). destruct Fi as (Ei & Fi1 & Fi2).
  destruct (@NoDisturbRun.first_order (log_of Q entry fuel chs) t i L1 xt L2 M1 xi M2 Lt (conj Et (conj Ft1 Ft2)) (conj Ei (conj Fi1 Fi2)))
    as [(_ & Q2 & _)|(C & QC)].
  { subst xi. lia. }
  assert (EL2 : log_of Q entry fuel chs = L1 ++ xt :: C ++ xi :: M2) by (rewrite Ei, QC, <- app_assoc; reflexivity).
  assert (ES : S0 = rev M2 ++ xi :: rev C ++ xt :: rev L1).
  { rewrite EL in EL2. apply (f_equal (@rev lentry)) in EL2. rewrite rev_involutive in EL2. rewrite EL2.
    rewrite rev_app_distr. cbn [rev]. rewrite rev_app_distr. cbn [rev]. rewrite <- !app_assoc. reflexivity. }
  (* the entry behind the making is not one where an object ends *)
  assert (Ndy : ~ Dy W xt).
  { intro Dx. assert (EK : S0 = (rev M2 ++ xi :: rev C) ++ xt :: rev L1) by (rewrite ES, <- app_assoc; reflexivity).
    pose proof (Lk _ xt _ EK Dx) as Nk9. unfold Nk in Nk9. rewrite app_nil_r, last_en_rev in Nk9.
    assert (Nt : RecordLog.lasten 0 L1 <= t) by (apply NoDisturbRun.lasten_le; [exact Ft1|lia]).
    pose proof (@NoDisturbRun.seg_nth full (RecordLog.lasten 0 L1) (en xt) t _ Nt Ft2 (pr_t Pr)) as Sn. apply nth_error_In in Sn.
    rewrite Forall_forall in Nk9. exact (Nk9 _ Sn _ _ _ eq_refl). }
  assert (Pos' : Away W xt xi).
  { rewrite Hpos in Pos. unfold Away. destruct Pos as [Pos|Pos]; [|right; right; exact Pos]. destruct (le_lt_eq_dec _ _ Pos) as [X|X]; [left; exact X|right; left; split; [exact X|exact Ndy]]. }
  destruct (Lp (rev M2) xi (rev C) xt (rev L1) ES Pos') as [La|[[Si _]|[Sv _]]].
  3:{ exfalso. rewrite app_nil_r in Sv.
      replace (rev C ++ xt :: rev L1) with (rev M1) in Sv by (rewrite QC, rev_app_distr; cbn [rev]; rewrite <- app_assoc; reflexivity).
      unfold Sg in Sv. rewrite last_en_rev in Sv.
      assert (Nt : RecordLog.lasten 0 M1 <= i) by (apply NoDisturbRun.lasten_le; [exact Fi1|lia]).
      pose proof (@NoDisturbRun.seg_nth full (RecordLog.lasten 0 M1) (en xi) i) as Sn.
      pose proof (pr_acc Pr) as Ac. unfold accs in Ac.
      match type of Ac with context [nth_error ?t9 i] => destruct (nth_error t9 i) as [ev9|] eqn:Ev end; [|destruct Ac].
      specialize (Sn ev9 Nt Fi2 Ev). apply nth_error_In in Sn. rewrite Forall_forall in Sv. rewrite (proj2 (Sv _ Sn)) in Ac. destruct Ac. }
  2:{ exfalso. rewrite app_nil_r in Si. unfold Sg in Si. rewrite last_en_rev in Si.
      assert (Nt : RecordLog.lasten 0 L1 <= t) by (apply NoDisturbRun.lasten_le; [exact Ft1|lia]).
      pose proof (@NoDisturbRun.seg_nth full (RecordLog.lasten 0 L1) (en xt) t _ Nt Ft2 (pr_t Pr)) as Sn. apply nth_error_In in Sn.
      rewrite Forall_forall in Si. destruct (Si _ Sn) as [[_ Nm_] _]. exact (Nm_ _ _ _ eq_refl). }
  destruct La as (p & pl & fr & base & N & z & zl & Iz & Zp & Pv & Bv & Pu0 & Pu & Lo & Il & El & Ze & Zr & Zn & Ldb & Nbr).
  rewrite app_nil_r in Il.
  destruct Lo as (b & par & Bb & Hh & _).
  destruct (Hh h Ih ltac:(lia)) as (Hle & Ib & Bw).
  destruct (in_split _ _ Iz) as (C1 & C2 & Ec).
  assert (Uz : xt = z \/ In xt (C2 ++ rev L1)).
  { destruct C2 as [|c C2] using rev_ind.
    - apply app_inj_tail in Ec as [_ <-]. left. reflexivity.
    - right. rewrite app_comm_cons, app_assoc in Ec. apply app_inj_tail in Ec as [_ <-]. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
  assert (ES2 : S0 = rev M2 ++ xi :: C1 ++ z :: (C2 ++ rev L1)).
  { rewrite ES. f_equal. f_equal. change (rev C ++ xt :: rev L1) with (rev C ++ [xt] ++ rev L1). rewrite app_assoc, Ec, <- app_assoc. reflexivity. }
  assert (IzS : In z S0). { rewrite ES2. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity. }
  assert (IzL : In z (log_of Q entry fuel chs)) by (rewrite EL; apply -> in_rev; exact IzS).
  assert (IzM : In z M1).
  { rewrite QC. apply in_or_app. right. apply in_app_or in Iz as [Iz|[<-|[]]]; [right; apply in_rev; exact Iz|left; reflexivity]. }
  (* settled: the lap entry is, and stands where [z] does *)
  assert (Sz : NoDisturbRun.settled (firstn (en z) full) z).
  { pose proof (@RecordBridge.chain_run _ P entry m fuel chs W0 Fm) as Ch. fold Q in Ch. fold S0 in Ch.
    change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in Ch.
    destruct (in_split _ _ Il) as (A1 & A2 & Ea). rewrite Ea in Ch.
    intros rs Ir. rewrite <- Ze. apply (@lap_settled _ _ _ _ A1 zl A2 Ch El). rewrite Zr. exact Ir. }
  assert (Born : born_within W h b = false).
  { destruct Bw as [Bw|Bw]; [exact Bw|exfalso].
    assert (Ns : hbase h <> BStat) by (intro E; rewrite E in Bw; exact Bw).
    assert (Fst : fst l = fst lt) by exact (proj1 (@breaks_loci _ _ _ _ _ (pr_br Pr))).
    assert (Nxt : Named (efr xt) (evms xt) (hbase h) (fst lt)) by exact (@loc_named _ _ _ _ _ _ Hloc Ns).
    assert (Nxi : Named (efr xi) (evms xi) (hbase h) (fst lt)) by (rewrite <- Fst; exact (@loc_named _ _ _ _ _ _ Hxi Ns)).
    assert (Hz : HasE z (fst lt)).
    { rewrite ES2 in Ct. apply (@cont_between (fst lt) (rev M2) xi C1 z (C2 ++ rev L1) xt Ct); [exists (hbase h); exact Nxi|exact Uz|exists (hbase h); exact Nxt]. }
    destruct Hz as (b' & Hz).
    assert (Ixt : In xt (log_of Q entry fuel chs)) by (rewrite Et; apply in_or_app; right; left; reflexivity).
    assert (E : b' = hbase h).
    { exact (@CellNames.name_of _ P entry m fuel chs W0 Fm z xt (fst lt, []) lt b' (hbase h) [] (hpath h) IzL Ixt
               (@named_loc _ _ _ _ _ Hz) Hloc eq_refl). }
    rewrite E in Hz. exact (Zn _ _ Hz Bw). }
  exists b, z. split; [exact IzL|]. split; [exact Sz|]. split.
  { apply in_app_or in Iz as [Iz|[<-|[]]]; [|apply le_n]. apply in_rev in Iz. destruct (in_split _ _ Iz) as (A1 & A2 & Ea).
    apply (@NoDisturbRun.log_mono _ P entry fuel chs m W0 Fm (L1 ++ xt :: A1) z (A2 ++ xi :: M2) xt).
    - change (log_of (res_prog P) entry fuel chs) with (log_of Q entry fuel chs). rewrite EL2, Ea, <- !app_assoc. reflexivity.
    - apply in_or_app. right. left. reflexivity. }
  split. { rewrite Forall_forall in Fi1. exact (Fi1 z IzM). }
  rewrite Bb. cbn [bs be bloop]. split; [exact Zp|]. split; [exact Ib|]. split; [reflexivity|]. split; [exact Born|]. split; [lia|]. rewrite Hpos. exact (conj Ldb Nbr). Qed.

(** [NoDisturbRun.run_D7_from] with [H_lap] discharged *)
Theorem run_D7_lap : forall P entry m fuel chs bnd, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  ok_u P entry fuel -> UseCells.H_use P entry fuel chs bnd ->
  let full := LockstepLog.full_tr (res_prog P) entry fuel chs in
  forall t i lt l k, lc full t = Some lt -> t < i -> NoDisturbRun.liveB P entry fuel chs bnd t i -> In (l,k) (accs full i) ->
  breaks (excl full t) (wide full t) lt l k = false.
Proof. intros P entry m fuel chs bnd W0 Fm Ok Hu.
  exact (@NoDisturbRun.run_D7_from _ P entry fuel chs m bnd W0 Fm Ok Hu (@h_lap P entry m fuel chs W0 Fm)). Qed.
End WithTable.

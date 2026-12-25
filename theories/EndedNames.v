(** EndedNames.v -- once the end of an object is behind (an entry of the log at the position of its [SKill]), no event starts at the object by its
    name: one induction over the run ([LN], [TN]), beside [LoopInduction.sok], which gives the positions of the entries. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule CallContract Wf Resolve TokenGhost UnfoldedFacts WalkCounters Trace TraceSem LoggedRun RunKinds LifetimeCover RecordEventsOk LifetimeCoverRun ResultCellsEmpty LoopWalk LoopRun LoopWalkBeside LoopInduction.
From Staccato Require Import RecordStatement Branches Stops NamedLoci.
From Staccato Require CellNames RecordLog RecordRun DanglingTrace LockstepCalls.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [z] stands at the end of the object [v] of the frame [f], which is [i] there *)
Definition Kill (W:facts) (f v i:nat) (z:lentry) : Prop :=
  elap z = None /\ In (Ends f v (epos z)) (falt W) /\ exists e, In (f,e) (efr z) /\ alook (eo e) v = Some i.
(** where an event of the statement of the entry [x] may start: [L] is the log before the statement *)
Definition Rx (W:facts) (lim:nat) (x:lentry) (L:ulog) (n:nat) : Prop :=
  n <= 2 * lim \/ exists fr e K v i, efr x = (fr,e) :: K /\ alook (eo e) v = Some i /\ n = oobj i /\ forall z, In z L -> ~ Kill W fr v i z.
Definition Rt (W:facts) (lim:nat) (L:ulog) (n:nat) : Prop := match L with [] => n <= 2 * lim | x :: _ => Rx W lim x L n end.
Definition LN (W:facts) (lim:nat) (t:trace) (N L0:ulog) : Prop := forall B x C, N = B ++ x :: C ->
  Forall (AV (Rx W lim x (C ++ L0))) (firstn (en x - RecordLog.last_en (C ++ L0)) (skipn (RecordLog.last_en (C ++ L0)) t)).
(** the events behind the last entry *)
Definition TN (W:facts) (lim:nat) (t:trace) (L:ulog) : Prop := Forall (AV (Rt W lim L)) (skipn (RecordLog.last_en L) t).

Lemma av_mono : forall (R R':nat -> Prop) l, (forall n, R n -> R' n) -> Forall (AV R) l -> Forall (AV R') l.
Proof. intros R R' l H F. eapply Forall_impl; [|exact F]. intros ev [K|K]; [left; exact K|right]. eapply Forall_impl; [|exact K]. intros x [X|X]; [left; exact X|right; auto]. Qed.
Lemma still_av : forall R l, Forall still l -> Forall (AV R) l.
Proof. intros R l F. eapply Forall_impl; [|exact F]. intros ev [_ K]. right. unfold accs_e in K. destruct (main_accs ev) as [|a r]; [constructor|discriminate K]. Qed.
Lemma ln_nil : forall W lim t L0, LN W lim t [] L0. Proof. intros W lim t L0 B x C E. destruct B; discriminate E. Qed.
Lemma ln_app : forall W lim t N2 N1 L0, LN W lim t N1 L0 -> LN W lim t N2 (N1 ++ L0) -> LN W lim t (N2 ++ N1) L0.
Proof. intros W lim t N2 N1 L0 H1 H2 B x C E. destruct (@split_at _ _ _ _ _ _ E) as [(C2 & E2 & ->)|(B1 & -> & E1)]; [rewrite <- app_assoc; exact (H2 B x C2 E2)|exact (H1 B1 x C E1)]. Qed.
Lemma ln_tr : forall W lim t l N L0, (forall x, In x N -> en x <= length t) -> LN W lim t N L0 -> LN W lim (t ++ l) N L0.
Proof. intros W lim t l N L0 Le H B x C E. specialize (H B x C E). assert (L : en x <= length t) by (apply Le; rewrite E; apply in_or_app; right; left; reflexivity).
  rewrite skipn_app, firstn_app, length_skipn. destruct (le_lt_dec (RecordLog.last_en (C ++ L0)) (length t)) as [A|A].
  - replace (RecordLog.last_en (C ++ L0) - length t) with 0 by lia.
    replace (en x - RecordLog.last_en (C ++ L0) - (length t - RecordLog.last_en (C ++ L0))) with 0 by lia. cbn [skipn firstn]. rewrite app_nil_r. exact H.
  - replace (en x - RecordLog.last_en (C ++ L0)) with 0 by lia. constructor. Qed.

(** the events since the last entry *)
Lemma pend_gd : forall R g g' L, RecordLog.last_en L <= length (evs g) -> Forall (AV R) (RecordLog.pend g L) -> Gd R g g' -> Forall (AV R) (RecordLog.pend g' L).
Proof. intros R g g' L Le P (l & E & F). unfold RecordLog.pend in *. rewrite E, rev_app_distr, rev_involutive, skipn_app, length_rev.
  replace (RecordLog.last_en L - length (evs g)) with 0 by lia. cbn [skipn]. apply Forall_app. split; assumption. Qed.
Lemma ln_one : forall W lim g q lap fs L, Forall (AV (Rx W lim (mkE (length (evs g)) q lap fs (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))) L)) (RecordLog.pend g L) ->
  LN W lim (tr g) [mkE (length (evs g)) q lap fs (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))] L.
Proof. intros W lim g q lap fs L H B x C E. destruct B as [|b B]; [|destruct B; discriminate E]. injection E as <- <-. cbn [app en].
  unfold RecordLog.pend in H. unfold tr. rewrite firstn_all2 by (rewrite length_skipn, length_rev; lia). exact H. Qed.

Section Run.
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.
  Hypothesis Qnd : forall n h, find_fn Q n = Some h -> NoDup (map fst (params h)).
  Variable ws : facts.
  Hypothesis Wfws : WFb ws.
  Hypothesis Bad : fbad ws = false.
  Variable lim : nat.
  Notation KillW := (Kill ws).
  Notation WPs := (LoopInduction.WPs Q ws).
  Notation OwnS := (LoopInduction.OwnS Q ws).
  Notation OwnL := (LoopInduction.OwnL Q ws).

  Definition Lit (sg:Sem.st) : Prop := litid sg = lim /\ gid sg <= lim.
  Lemma lit_eq : forall s s', LockstepCalls.glit s' = LockstepCalls.glit s -> Lit s -> Lit s'.
  Proof. intros s s' E [A B]. unfold LockstepCalls.glit in E. injection E as E1 E2. split; congruence. Qed.
  (** what the statement names, of the objects in scope, has not ended *)
  Definition Pre (fr:nat) (e:env) (nm:nat -> bool) (L:ulog) : Prop :=
    forall v i, alook (eo e) v = Some i -> nm v = true -> forall z, In z L -> ~ KillW fr v i z.
  Definition nml (l:list stmt) (v:nat) : bool := existsb (fun s => Rule.names s v) l.

  Record NR (sc:list nat) (cp:bool) (e:env) (L:ulog) (x:res_) : Prop := {
    nr_log : exists N, snd x = N ++ L /\ LN ws lim (tr (snd (fst x))) N L;
    nr_none : fst (fst (fst x)) = None -> TN ws lim (tr (snd (fst x))) (snd x);
    nr_ok : forall e1, fst (fst (fst x)) = Some e1 -> (forall v, In v sc -> alook (eo e1) v = alook (eo e) v) /\ (cp = true -> decl e1 = decl e) }.

  Definition SOKn (fu:nat) : Prop := forall s fr p base d K I rt O sc e g sg L,
    fu <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> body_ok Q I rt s -> nolet s -> (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) ->
    Kn K fr -> fr <= base -> WPs d s fr p base -> Core K fr e g sg L -> Quietp g L -> OwnS d s p -> ~ left ws p ->
    Lit sg -> Pre fr e (Rule.names s) L ->
    NR sc (compound s) e L (uexec Q fu p fr base d K s e g sg L).
  Definition LOKn (f:nat) : Prop := forall l fr p base d K I rt O sc e g sg L,
    f <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> Forall (body_ok Q I rt) l -> nolet_l l -> (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) ->
    Kn K fr -> fr <= base -> WPl Q ws d l fr p base -> Core K fr e g sg L -> Quietp g L -> OwnL d l p -> ~ left ws p ->
    Lit sg -> Pre fr e (nml l) L ->
    NR sc false e L (ugo Q f fr d K l p base e g sg L).

  (* ---------- where the ends of a statement lie ---------- *)
  Lemma wps_ins : forall d s fr p base, compound s = true -> WPs d s fr p base -> Ins ws p (npos Q d s) fr base (dnums s).
  Proof. intros d s fr p base C H. destruct s; try discriminate C; destruct H as (F & b9 & w & Fi & G & P & N & H); subst fr p base.
    - destruct (@walk_if _ Q ws d a b b9 F w G H) as (_ & _ & _ & _ & X). exact X.
    - destruct (@inc_loop _ Q ws d b b9 F w H) as [H' _]. rewrite npos_sloop, dnums_loop. exact (@sub_ins _ Q ws d true b b9 F w G H').
    - rewrite npos_sblk, dnums_blk. exact (@sub_ins _ Q ws d false b b9 F w G H).
    - destruct (@walk_lab _ Q ws d l b b9 F w G H) as [H' _]. replace (npos Q d (SLab l b)) with (nposl Q d b + 1) by (symmetry; apply npos_lab).
      change (dnums (SLab l b)) with (dnums (SBlk b)). rewrite dnums_blk. exact (@sub_ins _ Q ws d false b b9 F w G H'). Qed.
  Lemma wpl_kill : forall d u r fr p base, WPl Q ws d (SKill u :: r) fr p base -> forall f v, In (Ends f v (S p)) (falt ws) -> f = fr /\ v = u /\ nml r u = false.
  Proof. intros d u r fr p base (F & b & D & w & <- & G & <- & N & H) f v I. exact (@walk_kill _ Q ws d u r b D F w G H Bad f v I). Qed.
  Lemma wps_call : forall d v g args fr p base, WPs d (SCall v g args) fr p base -> forall f o a, In (Ends f o a) (falt ws) -> S p < a <= p + npos Q d (SCall v g args) -> base < f.
  Proof. intros d v g args fr p base (F & b & w & Fi & G & P & N & H) f o a I R. subst base. apply (@call_ins _ Q ws d F w v g args b G H f o a I). rewrite P. split; [lia|].
    pose proof (@lf_walk _ Q d (SCall v g args) [] b F w eq_refl ltac:(intros; discriminate)) as E. cbn [s_leaf] in E. rewrite (WalkCounters.ext_pos E). lia. Qed.

  (** the entries of a statement [s] kill nothing that the rest [r] names *)
  Lemma pre_rest : forall f s r fr p base d K I rt O sc e g sg L e1, f <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> body_ok Q I rt s -> nolet s ->
    (forall v, In v (dnums s) -> ~ In v sc) -> NoDup (dnums s) -> Kn K fr -> fr <= base -> WPl Q ws d (s :: r) fr p base -> Core K fr e g sg L -> Quietp g L -> OwnS d s p -> ~ left ws p ->
    let x := uexec Q f p fr base d K s e g sg L in
    fst (fst (fst x)) = Some e1 -> NR sc (compound s) e L x -> Pre fr e (nml (s :: r)) L -> Pre fr e1 (nml r) (snd x).
  Proof. intros f s r fr p base d K I rt O sc e g sg L e1 Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp x E1 NRx Pr.
    destruct (wpl_cons Wp) as [Ws _].
    pose proof (@sok _ Q Po Qst Qnd ws Wfws f s fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Ws C Qp Ow Nlp) as [R _]. fold x in R.
    destruct (@typ_after _ Q Po Qst Qnd f s p fr base d K I rt O sc e g sg L e1 T Bo Nl Fr Nd E1) as (ds & O1 & D1 & D2 & T1). fold x in T1.
    destruct (rp_ok R E1) as (C1 & _ & S1). destruct (nr_ok NRx E1) as [Eo Dc]. destruct (rp_log R) as (N & EN & Rn & _).
    intros v i Hv Nm z Iz (Lz & Iend & ez & Ifr & Hz).
    assert (Hsc : In v sc \/ In v (names_ ds)).
    { apply in_app_or. apply (iv_force (ty_inv T1)). unfold in_force. rewrite Hv. apply orb_true_r. }
    assert (Hz' : HasE z (oobj i)) by (exists (BObj fr v); exists ez, i; auto).
    rewrite EN in Iz. apply in_app_or in Iz as [Iz|Iz].
    - (* an entry of the statement *)
      destruct (Rn z Iz) as [Rz _].
      destruct (compound s) eqn:Cs.
      { destruct (@wps_ins d s fr p base Cs Ws fr v (epos z) Iend Rz) as [X|[_ X]]; [lia|]. destruct Hsc as [Y|Y]; [exact (Fr v X Y)|].
        specialize (Dc eq_refl). rewrite Dc in D1. rewrite <- (app_nil_r (decl e)) in D1 at 1. apply app_inv_head in D1. subst ds. destruct Y. }
      destruct (match s with SCall _ _ _ | SKill _ => true | _ => false end) eqn:Ks.
      + destruct s; try discriminate Ks.
        * (* SCall *) destruct (Nat.eq_dec (epos z) (S p)) as [Ez|Nz].
          -- pose proof (proj2 (proj2 (proj2 Ow)) (epos z) fr v Rz Iend) as X. cbv beta in X. rewrite Ez in X. destruct d as [|d'].
             ++ cbn [Ms] in X. destruct (find_fn Q f0); destruct X.
             ++ destruct (find_fn Q f0) as [callee|] eqn:Fg; [|cbn [Ms] in X; rewrite Fg in X; destruct X].
                rewrite (@Ms_call Q Dies d' _ _ _ callee p _ Fg) in X. apply Ml_in in X. unfold inr_ in X. lia.
          -- pose proof (@wps_call d _ _ _ fr p base Ws fr v (epos z) Iend ltac:(lia)). lia.
        * (* SKill *) assert (Np : npos Q d (SKill v0) = 1) by (destruct d; reflexivity). rewrite Np in Rz. replace (epos z) with (S p) in Iend by lia.
          destruct (wpl_kill Wp fr v Iend) as (_ & -> & X). congruence.
      + pose proof (proj2 (proj2 (proj2 Ow)) (epos z) fr v Rz Iend) as X. cbv beta in X.
        destruct s; try discriminate Ks; try discriminate Cs; destruct d; try (destruct X; fail); destruct X as [X _]; discriminate X.
    - (* an older one *)
      destruct Hsc as [Y|Y].
      + rewrite (Eo v Y) in Hv. refine (Pr v i Hv _ z Iz _); [unfold nml; cbn [existsb]; apply orb_true_iff; right; exact Nm|split; [exact Lz|split; [exact Iend|eauto]]].
      + (* a new object *)
        assert (Ns : compound s = false).
        { destruct (compound s) eqn:Cs; [|reflexivity]. specialize (Dc eq_refl). rewrite Dc in D1. rewrite <- (app_nil_r (decl e)) in D1 at 1. apply app_inv_head in D1. subst ds. destruct Y. }
        destruct C as (Cb & _). pose proof (Cb z _ Iz Hz') as Bz.
        assert (Ex : exec_s Q f s e sg = (Some e1, snd (fst (fst x)))).
        { pose proof (@uexec_exec _ Q f p fr base d K s e g sg L) as Z. fold x in Z. rewrite <- Z, <- E1. destruct (fst (fst x)); reflexivity. }
        assert (Fv : ~ In v sc) by (intro J; exact (Fr v (D2 v Y) J)).
        assert (Ev : alook (eo e) v = None).
        { destruct (alook (eo e) v) as [j|] eqn:J; [|reflexivity]. exfalso. apply Fv, (iv_force (ty_inv T)). unfold in_force. rewrite J. apply orb_true_r. }
        destruct f as [|f']; [discriminate Ex|].
        destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
        * destruct s; try discriminate So. cbn [exec_s] in Ex. unfold mbind, mkobj, mret in Ex. apply (f_equal fst) in Ex. cbn [fst] in Ex. injection Ex as Ex. rewrite <- Ex in Hv. cbn [decl_obj eo] in Hv. rewrite alook_aset in Hv.
          destruct (Nat.eqb v0 v); [|congruence]. injection Hv as <-. destruct Bz as [(c & B1 & _)|(j & B1 & B2)]; unfold oobj, vobj in B1; lia.
        * assert (Eq : eo e1 = eo e \/ (forall u, alook (eo e1) u = Some i -> alook (eo e) u = Some i)); [|destruct Eq as [Eq|Eq]; [congruence|specialize (Eq v Hv); congruence]].
          destruct (match s with SDecl _ _ => true | _ => false end) eqn:Sd.
          { destruct s; try discriminate Sd. right. cbn [exec_s] in Ex. unfold mret in Ex. apply (f_equal fst) in Ex. cbn [fst] in Ex. injection Ex as Ex. rewrite <- Ex. intros u Hu. exact (adel_some _ _ _ (proj2 (iv_nd (ty_inv T))) Hu). }
          left. destruct (match s with SCall _ _ _ => true | _ => false end) eqn:Sc.
          { destruct s; try discriminate Sc. exfalso. destruct (Bo _ (st_self _)) as [_ _]. assert (Z : dnums (SCall dsts f args) = []) by reflexivity. specialize (D2 v Y). rewrite Z in D2. destruct D2. }
          assert (Lp : leafp s) by (destruct s; try discriminate So; try discriminate Sd; try discriminate Sc; try discriminate Ns; exact Logic.I).
          destruct (Bo _ (st_self s)) as [Wf0 _]. exact (proj1 (@CellNames.env_leaf _ Q I rt f' s e sg e1 _ Lp Wf0 Ex)). Qed.
  Lemma exec_lit : forall f p fr base d K s e g sg L, Lit sg -> Lit (snd (fst (fst (uexec Q f p fr base d K s e g sg L)))).
  Proof. intros f p fr base d K s e g sg L H. pose proof (@uexec_exec _ Q f p fr base d K s e g sg L) as E. destruct (fst (fst (uexec Q f p fr base d K s e g sg L))) as [o s1] eqn:Z.
    refine (lit_eq _ H). exact (@LockstepCalls.lm_exec _ Q f s e sg o s1 (eq_sym E)). Qed.
  Lemma nr_weak : forall sc cp cp' e L x, NR sc cp e L x -> (cp' = true -> cp = true) -> NR sc cp' e L x.
  Proof. intros sc cp cp' e L x [A B C] H. constructor; [exact A|exact B|]. intros e1 E. destruct (C e1 E) as [X Y]. split; [exact X|intro Z; exact (Y (H Z))]. Qed.

  (** a part that notes nothing *)
  Lemma nr_stop : forall sc cp e L s1 g g', Quietp g L -> RecordLog.last_en L <= length (evs g) -> Gd (Rt ws lim L) g g' -> NR sc cp e L ((None,s1),g',L).
  Proof. intros sc cp e L s1 g g' H Le G. constructor; cbn [fst snd]; [exists []; split; [reflexivity|apply ln_nil]| |discriminate].
    intros _. exact (@pend_gd _ _ _ L Le (still_av _ H) G). Qed.
  Lemma core_le : forall K fr e g sg L, Core K fr e g sg L -> RecordLog.last_en L <= length (evs g).
  Proof. intros K fr e g sg L (_ & _ & _ & _ & Ce). destruct L as [|x r]; [apply Nat.le_0_l|exact (Ce x (or_introl eq_refl))]. Qed.
  Lemma names_go : forall l v, smem_ v ((fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_objs s ++ go r end) l) = nml l v.
  Proof. intros l v. induction l as [|s r IH]; [reflexivity|]. unfold nml in *. cbn [existsb]. rewrite <- IH. unfold smem_, Rule.names. apply existsb_app. Qed.
  Lemma names_if : forall a b v, Rule.names (SIf a b) v = nml a v || nml b v.
  Proof. intros a b v. unfold Rule.names. cbn [st_objs]. unfold smem_ at 1. rewrite existsb_app. fold (smem_ v). rewrite <- !names_go. reflexivity. Qed.
  Lemma names_loop : forall b v, Rule.names (SLoop b) v = nml b v. Proof. intros. exact (names_go b v). Qed.
  Lemma names_blk : forall b v, Rule.names (SBlk b) v = nml b v. Proof. intros. exact (names_go b v). Qed.
  Lemma names_lab : forall n b v, Rule.names (SLab n b) v = nml b v. Proof. intros. exact (names_go b v). Qed.
  Lemma nr_none_only : forall sc cp e L s1 g1 L1, NR sc false e L ((None,s1),g1,L1) -> NR sc cp e L ((None,s1),g1,L1).
  Proof. intros sc cp e L s1 g1 L1 [A B _]. constructor; [exact A|exact B|discriminate]. Qed.

  (* ---------- the lists ---------- *)
  Lemma list_n : forall f, SOKn f -> LOKn f.
  Proof. intros f IH l. induction l as [|s r IHr]; intros fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nl0 Li Pr.
    - cbn [ugo]. constructor; cbn [fst snd]; [exists []; split; [reflexivity|apply ln_nil]|discriminate|]. intros e1 E. injection E as <-. split; [reflexivity|discriminate].
    - inversion Bo as [|? ? Bs Br]; subst. inversion Nl as [|? ? Ns Nr]; subst. pose proof Fr as Fr0. pose proof Nd as Nd0.
      change (dnl (s :: r)) with (dnums s ++ dnl r) in Fr, Nd. destruct (nodup_split _ _ _ Nd) as (Us & Ur & Dj).
      assert (Frs : forall v, In v (dnums s) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
      destruct (wpl_cons Wp) as [Ws Wr].
      assert (Pn : pl_ Q d (s :: r) = npos Q d s + pl_ Q d r) by reflexivity.
      assert (Prs : Pre fr e (Rule.names s) L) by (intros v i Hv Nm; apply (Pr v i Hv); unfold nml; cbn [existsb]; rewrite Nm; reflexivity).
      pose proof (@IH s fr p base d K I rt O sc e g sg L Fd T Go Bs Ns Frs Us Kk Le Ws C Qp (own_head Ow) Nl0 Li Prs) as NS.
      pose proof (@sok _ Q Po Qst Qnd ws Wfws f s fr p base d K I rt O sc e g sg L Fd T Go Bs Ns Frs Us Kk Le Ws C Qp (own_head Ow) Nl0) as [P1 W1].
      pose proof (fun e1 => @typ_after _ Q Po Qst Qnd f s p fr base d K I rt O sc e g sg L e1 T Bs Ns Frs Us) as Ta.
      pose proof (fun e1 H => @pre_rest f s r fr p base d K I rt O sc e g sg L e1 Fd T Go Bs Ns Frs Us Kk Le Wp C Qp (own_head Ow) Nl0 H NS Pr) as Prr.
      pose proof (exec_lit f p fr base d K s e g L Li) as Li1.
      cbn [ugo]. destruct (uexec Q f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1] eqn:U; cbn [fst snd] in Ta, Prr, Li1.
      2:{ refine (@nr_weak _ _ false _ _ _ NS _); discriminate. }
      destruct (retstop s e1) eqn:Rs; [refine (@nr_weak _ _ false _ _ _ NS _); discriminate|]. pose proof (going _ _ Rs) as Ew.
      destruct (Ta e1 eq_refl) as (ds & O1 & D1 & D2 & T1). destruct (rp_ok P1 eq_refl) as (C1 & Q1 & _). cbn [fst snd] in C1, Q1.
      assert (Fr1 : forall v, In v (dnl r) -> ~ In v (sc ++ names_ ds)).
      { intros v Hv I0. apply in_app_or in I0 as [I0|I0]; [exact (Fr v (in_or_app _ _ _ (or_intror Hv)) I0)|exact (Dj v (D2 v I0) Hv)]. }
      pose proof (IHr fr (p + npos Q d s) (base + nframes Q d s) d K I rt O1 (sc ++ names_ ds) e1 g1 sg1 L1 Fd T1 Ew Br Nr Fr1 Ur Kk
                    ltac:(lia) Wr C1 Q1 (own_tail Ow) (pw_end W1 Ew) Li1 (Prr e1 eq_refl)) as NRr.
      pose proof (@LoopInduction.list_of _ Q Po Qst Qnd ws f (@sok _ Q Po Qst Qnd ws Wfws f) r fr (p + npos Q d s) (base + nframes Q d s) d K I rt O1 (sc ++ names_ ds) e1 g1 sg1 L1 Fd T1 Ew Br Nr Fr1 Ur Kk
                    ltac:(lia) Wr C1 Q1 (own_tail Ow) (pw_end W1 Ew)) as [P2 _].
      destruct NS as [(N1 & E1 & A1) _ B1]. cbn [fst snd] in E1, A1, B1. destruct (B1 e1 eq_refl) as [B1' _]. destruct NRr as [(N2 & E2 & A2) B2 B3].
      destruct (tr_grows (rp_grow P2)) as (l & Tl).
      constructor; [|exact B2|].
      + exists (N2 ++ N1). split; [rewrite E2, E1, app_assoc; reflexivity|]. apply ln_app; [|rewrite <- E1; exact A2]. rewrite Tl. apply ln_tr; [|exact A1].
        intros x Ix. destruct C1 as (_ & _ & _ & _ & Ce). unfold tr. rewrite length_rev. apply Ce. rewrite E1. apply in_or_app. left. exact Ix.
      + intros e2 E. destruct (B3 e2 E) as [X _]. split; [|discriminate]. intros v Iv. rewrite (X v (in_or_app _ _ _ (or_introl Iv))). exact (B1' v Iv). Qed.

  (* ---------- a block ---------- *)
  Lemma block_n : forall f, LOKn f -> forall l fr p base d K I rt O sc e g sg L,
    f <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> Forall (body_ok Q I rt) l -> nolet_l l -> (forall v, In v (dnl l) -> ~ In v sc) -> NoDup (dnl l) ->
    Kn K fr -> fr <= base -> WPl Q ws d l fr p base -> Core K fr e g sg L -> Quietp g L -> OwnL d l p -> ~ left ws p ->
    Lit sg -> Pre fr e (nml l) L ->
    forall q, NR sc true e L (blockend q fr K e (length (decl e)) (ugo Q f fr d K l p base e g sg L)).
  Proof. intros f LO l fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp Li Pr q.
    pose proof (@LO l fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp Li Pr) as NRl.
    pose proof (@LoopInduction.list_of _ Q Po Qst Qnd ws f (@sok _ Q Po Qst Qnd ws Wfws f) l fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp) as [P1 _].
    pose proof T as [V Kok_ Ty Th].
    pose proof (@LifetimeCoverRun.list_of _ Q Po f (@stmt_inv _ Q Po Qst Qnd f) l fr p base d K I rt e g sg [] O sc V Kok_ Ty Th Bo Nl Fr Nd (Forall_nil _)) as [_ H0].
    rewrite (@ugo_fst _ Q f fr d K l p base e g sg [] L) in H0.
    unfold blockend. destruct (ugo Q f fr d K l p base e g sg L) as [[[[e1|] sg1] g1] L1] eqn:U; [|exact (@nr_none_only sc true e L _ _ _ NRl)].
    cbn [fst snd] in H0. destruct (H0 e1 eq_refl) as (ds & D1 & D2 & _ & V1 & _ & _ & _). destruct (rp_ok P1 eq_refl) as (C1 & Q1 & _). cbn [fst snd] in C1, Q1.
    destruct NRl as [(N & EN & A) _ B]. cbn [fst snd] in EN, A, B. destruct (B e1 eq_refl) as [B' _].
    pose proof C1 as (_ & _ & _ & _ & Ce). assert (Ls : RecordLog.last_en L1 <= length (evs g1)) by (destruct L1 as [|x r]; [apply Nat.le_0_l|exact (Ce x (or_introl eq_refl))]).
    assert (Gk : forall R, Gd R g1 (gkill e1 (length (decl e)) g1)) by (intro R; apply gkill_gd, gd_refl).
    assert (Pk : forall R, Forall (AV R) (RecordLog.pend (gkill e1 (length (decl e)) g1) L1)) by (intro R; exact (@pend_gd _ _ _ L1 Ls (still_av R Q1) (Gk R))).
    assert (Ak : LN ws lim (tr (gkill e1 (length (decl e)) g1)) N L).
    { destruct (Gk (fun _ => True)) as (l0 & El & _). unfold tr. rewrite El, rev_app_distr, rev_involutive. apply ln_tr; [|exact A].
      intros x Ix. rewrite length_rev. apply Ce. rewrite EN. apply in_or_app. left. exact Ix. }
    cbv zeta. destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2] eqn:Kd.
    2:{ constructor; cbn [fst snd]; [exists N; auto|intros _; apply Pk|discriminate]. }
    assert (Dc : forall v, in_decl e v = true -> In v sc) by (intros v H; apply (iv_force V); unfold in_force; rewrite H; reflexivity).
    destruct (@kill_post e e1 sg1 e2 sg2 ds sc (dnl l) (iv_nd V1) D1 D2 (fun v H => in_app_or _ _ _ (iv_force V1 v H)) (fun v Iv In_ => Fr v In_ Iv) Dc Kd) as (_ & Dd & _ & _ & Eo & _).
    constructor; cbn [fst snd]; [|discriminate|].
    - set (g2 := snapshot e2 sg2 (gkill e1 (length (decl e)) g1)). eexists (_ :: N). split; [rewrite EN; reflexivity|].
      change (?z :: N) with ([z] ++ N). apply ln_app; [exact Ak|]. rewrite <- EN. apply (@ln_one ws lim g2 q None ((fr,e2)::K) L1). apply Pk.
    - intros e3 E. injection E as <-. split; [|intros _; exact Dd]. intros v Iv. rewrite (Eo v Iv). exact (B' v Iv). Qed.
  (* ---------- the statements ---------- *)
  (** a statement of one step *)
  Lemma leaf_n : forall f s fr p d K I rt O sc e g sg L, S f <= d -> Typ I rt O sc K e g sg -> ewhy e = None -> body_ok Q I rt s ->
    (forall v, In v (dnums s) -> ~ In v sc) -> leafp s \/ (exists v t, s = SObj v t) -> Core K fr e g sg L -> Quietp g L -> OwnS d s p -> Lit sg -> Pre fr e (Rule.names s) L ->
    NR sc (compound s) e L (let q := S p in let L0 := note g q None ((fr,e)::K) L in
      match exec_s Q (S f) s e sg with
      | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 q None ((fr,e1)::K) L0)
      | (None, sg1) => ((None, sg1), tstuck s e g sg, L0) end).
  Proof. intros f s fr p d K I rt O sc e g sg L Fd T Go Bo Fr Lp C Qp Ow Li Pr. cbv zeta.
    pose proof (core_note (S p) None C) as C1. pose proof (quiet_note g (S p) None ((fr,e)::K) L) as Q1.
    set (y := mkE (length (evs g)) (S p) None ((fr,e)::K) (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))).
    change (note g (S p) None ((fr,e)::K) L) with (y :: L) in *.
    assert (A1 : LN ws lim (tr g) [y] L) by (apply (@ln_one ws lim g (S p) None ((fr,e)::K) L), still_av, Qp).
    assert (Np : npos Q d s = 1) by (destruct Lp as [Lp|(v & t & ->)]; [destruct s; try (exfalso; exact Lp)|]; destruct d; reflexivity).
    assert (Cs : compound s = false) by (destruct Lp as [Lp|(v & t & ->)]; [destruct s; try (exfalso; exact Lp)|]; reflexivity).
    (* what the statement names *)
    assert (Nam : forall x, efr x = (fr,e)::K \/ (exists e1, efr x = (fr,e1)::K /\ eo e1 = eo e) ->
      forall pl, In pl (match s with SSetk p | SRead p | SRef _ _ p | SLoad _ p | SAcc _ p | SStore p _ => [p] | _ => [] end) ->
      forall e' s', eo e' = eo e -> litid s' = litid sg -> okp (Rx ws lim x (y :: L)) e' s' pl).
    { intros x Hx pl Ipl e' s' Ee El o Io. destruct (in_force e' o) eqn:Fo.
      - destruct (alook (eo e') o) as [i|] eqn:Eo; [|left; unfold oobj; lia]. right. rewrite Ee in Eo.
        assert (Nm : Rule.names s o = true).
        { unfold Rule.names, smem_. apply existsb_exists. exists o. split; [|apply Nat.eqb_refl]. destruct s; try (destruct Ipl; fail); destruct Ipl as [<-|[]]; exact Io. }
        assert (Nk : forall z, In z (y :: L) -> ~ KillW fr o i z).
        { intros z [<-|Iz]; [|exact (Pr o i Eo Nm z Iz)]. intros (_ & Iend & _). cbn [epos y] in Iend.
          pose proof (proj2 (proj2 (proj2 Ow)) (S p) fr o ltac:(rewrite Np; lia) Iend) as X. cbv beta in X.
          destruct s; try (destruct Ipl; fail); destruct d; destruct X. }
        destruct Hx as [Hx|(e1 & Hx & He1)]; [exists fr, e, K, o, i|exists fr, e1, K, o, i; rewrite He1]; auto.
      - left. rewrite El, (proj1 Li). destruct (isstatn o); cbn [andb]; [|unfold oobj; lia]. destruct (Nat.ltb_spec (stid o) lim); unfold oobj; lia. }
    destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:X.
    - (* it completes *)
      set (a := atom s e g sg e1 sg1). set (g1 := snapshot e1 sg1 (gtemps (nv g) a)).
      set (x := mkE (length (evs g1)) (S p) None ((fr,e1)::K) (vm g1 :: vks g1) (rslot g1 :: map (fun z => f_rslot (snd z)) (stk (bks g1)))).
      assert (Eo : (exists v t, s = SObj v t) \/ eo e1 = eo e).
      { destruct Lp as [Lp|Lp]; [right|left; exact Lp]. destruct (Bo _ (st_self s)) as [Wf0 _]. exact (proj1 (@CellNames.env_leaf _ Q I rt f s e sg e1 sg1 Lp Wf0 X)). }
      assert (G1 : Gd (Rx ws lim x (y :: L)) g g1).
      { unfold g1. apply (gd_trans (b := gtemps (nv g) a)); [|apply gd_same; reflexivity]. apply gtemps_gd.
        apply (@atom_gd _ (Rx ws lim x (y :: L)) Q f g s e g sg e1 sg1 (gd_refl _ g)); [| | |exact X].
        - intros pl e' s' Ipl Ee _ El. apply (Nam x); [|exact Ipl|exact Ee|exact El]. right. exists e1. split; [reflexivity|]. destruct Eo as [(v & t & ->)|Eo]; [destruct Ipl|exact Eo].
        - left. destruct Li as [_ Lg]. unfold oobj. lia.
        - left. destruct Li as [Ll _]. unfold oobj. lia. }
      assert (P1 : Forall (AV (Rx ws lim x (y :: L))) (RecordLog.pend g1 (y :: L))) by (exact (@pend_gd _ g g1 (y :: L) (core_le C1) (still_av _ Q1) G1)).
      destruct G1 as (l1 & E1 & _). assert (T1 : tr g1 = tr g ++ l1) by (unfold tr; rewrite E1, rev_app_distr, rev_involutive; reflexivity).
      constructor; cbn [fst snd]; [|discriminate|].
      + exists ([x] ++ [y]). split; [reflexivity|]. apply ln_app; [|exact (@ln_one ws lim g1 (S p) None ((fr,e1)::K) (y :: L) P1)].
        rewrite T1. apply ln_tr; [|exact A1]. intros z [<-|[]]. cbn [en y]. unfold tr. rewrite length_rev. apply le_n.
      + intros e2 E. injection E as <-. split; [|rewrite Cs; discriminate]. intros v Iv. destruct Eo as [(v0 & t & ->)|Eo]; [|rewrite Eo; reflexivity].
        cbn [exec_s] in X. unfold mbind, mkobj, mret in X. apply (f_equal fst) in X. cbn [fst] in X. injection X as <-. cbn [decl_obj eo]. rewrite alook_aset.
        destruct (Nat.eqb_spec v0 v) as [->|_]; [exfalso; exact (Fr v (or_introl eq_refl) Iv)|reflexivity].
    - (* it stops *)
      constructor; cbn [fst snd]; [| |discriminate].
      + exists [y]. split; [reflexivity|]. destruct (@tstuck_gd (fun _ => True) g s e g sg (gd_refl _ g) (fun pl _ o _ => Logic.I)) as (l1 & E1 & _).
        unfold tr. rewrite E1, rev_app_distr, rev_involutive. apply ln_tr; [|exact A1]. intros z [<-|[]]. cbn [en y]. unfold tr. rewrite length_rev. apply le_n.
      + intros _. refine (@pend_gd _ g _ (y :: L) (core_le C1) (still_av _ Q1) _). apply tstuck_gd; [apply gd_refl|].
        intros pl Ipl. exact (Nam y (or_introl eq_refl) pl Ipl e sg eq_refl eq_refl). Qed.
  Ltac npl := repeat match goal with
    | |- context [pl_ Q ?d ?l] => change (pl_ Q d l) with (nposl Q d l)
    | X : context [pl_ Q ?d ?l] |- _ => change (pl_ Q d l) with (nposl Q d l) in X end.
  Theorem sokn : forall fu, SOKn fu.
  Proof. induction fu as [fu IHfu] using lt_wf_ind. unfold SOKn. intros s fr p base d K I rt O sc e g sg L Fd T Go Bo Nl Fr Nd Kk Le Wp C Qp Ow Nlp Li Pr.
    pose proof (proj1 (proj2 (proj2 Ow))) as Lf. pose proof (core_le C) as Cl.
    assert (Stop : forall s1, NR sc (compound s) e L ((None,s1),g,L)) by (intro s1; exact (nr_stop _ _ _ _ Qp Cl (gd_refl _ g))).
    destruct fu as [|f]; [apply Stop|].
    assert (LO : LOKn f) by (apply list_n, IHfu; lia).
    assert (Still : forall sg0, nid sg <= nid sg0 -> Core K fr e g sg0 L).
    { intros sg0 N0. apply (core_stp C); [|apply RecordLog.grows_refl]. apply (stp_top (L:=L) C); [reflexivity|apply le_n|exact N0|intros n Hn; left; exact Hn]. }
    assert (Ltc : forall c sg0, choose 2 sg = (Some c, sg0) -> Lit sg0).
    { intros c sg0 Ch. refine (lit_eq _ Li). exact (@LockstepCalls.lm_choose 2 sg _ sg0 Ch). }
    destruct (match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ | SDecl _ _ => true | _ => false end) eqn:Sp.
    2:{ assert (Lp : leafp s \/ (exists v t, s = SObj v t)) by (destruct s; try discriminate Sp; try (left; exact Logic.I); right; eauto).
        pose proof (@leaf_n f s fr p d K I rt O sc e g sg L Fd T Go Bo Fr Lp C Qp Ow Li Pr) as H. destruct s; try discriminate Sp; exact H. }
    destruct s; try discriminate Sp.
    - (* SIf *)
      rename a into x0, b into y0. cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|apply Stop].
      pose proof (Still sg0 (@choose_nid _ _ _ _ Ch)) as C0. pose proof (Ltc _ _ eq_refl) as Li0.
      assert (T0 : Typ I rt O sc K e g sg0) by (destruct T; constructor; try assumption; exact (@choose_th _ 2 sg _ sg0 O Ch ty_h)).
      destruct (body_ok_if Bo) as (Fa & Fb). assert (Nl2 : nolet_l x0 /\ nolet_l y0) by (cbn [nolet] in Nl; split; apply nolet_go; apply Nl).
      rewrite dnums_if in Fr, Nd. destruct (nodup_split _ _ _ Nd) as (Na & Nb & _).
      destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H).
      destruct (@walk_if _ Q ws d x0 y0 bb F w G H) as (Wa & Wb & _). rewrite Fi, Pw, Nw in Wa, Wb.
      assert (Np : npos Q d (SIf x0 y0) = (nposl Q d x0 + 1) + (nposl Q d y0 + 1)) by apply npos_sif.
      assert (Owx : OwnL d x0 p).
      { refine (@own_sub _ _ _ p _ p (pl_ Q d x0) Ow (le_n _) _ _); rewrite ?Np; npl; [lia|]. cbv beta. intros k a X R. rewrite Ms_if in X.
        destruct X as [[-> ->]|[X|X]]; [unfold inr_ in R; lia|exact X|]. apply Ml_in in X. unfold inr_ in *. destruct k; lia. }
      assert (Owy : OwnL d y0 (p + nposl Q d x0 + 1)).
      { refine (@own_sub _ _ _ p _ (p + nposl Q d x0 + 1) (pl_ Q d y0) Ow _ _ _); rewrite ?Np; npl; [lia|lia|]. cbv beta. intros k a X R. rewrite Ms_if in X.
        destruct X as [[-> ->]|[X|X]]; [unfold inr_ in R; lia| |exact X]. apply Ml_in in X. unfold inr_ in *. destruct k; lia. }
      assert (Nlq : ~ left ws (p + nposl Q d x0 + 1)).
      { apply (own_stay Ow); [rewrite Np; lia|]. cbv beta. rewrite Ms_if. intros [[X _]|[X|X]]; [discriminate X| |]; apply Ml_in in X; unfold inr_ in X; lia. }
      destruct (Nat.eqb c 0).
      + match goal with |- context [?go x0 p base e g sg0 L] => change (go x0 p base e g sg0 L) with (ugo Q f fr d K x0 p base e g sg0 L) end.
        assert (Fa0 : forall v, In v (dnl x0) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; left; exact Hv).
        assert (Px : Pre fr e (nml x0) L) by (intros v i Hv Nm; apply (Pr v i Hv); rewrite names_if, Nm; reflexivity).
        pose proof (@block_n f LO x0 fr p base d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fa (proj1 Nl2) Fa0 Na Kk Le Wa C0 Qp Owx Nlp Li0 Px (p + pl_ Q d x0 + 1)) as R.
        unfold blockend in R. destruct (ugo Q f fr d K x0 p base e g sg0 L) as [[[[e1|] sg1] g1] L1']; exact R.
      + match goal with |- context [?go y0 ?p1 ?b1 e g sg0 L] => change (go y0 p1 b1 e g sg0 L) with (ugo Q f fr d K y0 p1 b1 e g sg0 L) end.
        assert (Fb0 : forall v, In v (dnl y0) -> ~ In v sc) by (intros v Hv; apply Fr, in_or_app; right; exact Hv).
        assert (Px : Pre fr e (nml y0) L) by (intros v i Hv Nm; apply (Pr v i Hv); rewrite names_if, Nm; apply orb_true_r).
        change (pl_ Q d x0) with (nposl Q d x0). change (fl_ Q d x0) with (nframesl Q d x0).
        pose proof (@block_n f LO y0 fr (p + nposl Q d x0 + 1) (base + nframesl Q d x0) d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fb (proj2 Nl2) Fb0 Nb Kk ltac:(lia) Wb C0 Qp Owy Nlq Li0 Px
                      (p + nposl Q d x0 + 1 + pl_ Q d y0 + 1)) as R.
        unfold blockend in R. match type of R with context [ugo Q f fr d K y0 ?p1 ?b1 e g sg0 L] => destruct (ugo Q f fr d K y0 p1 b1 e g sg0 L) as [[[[e1|] sg1] g1] L1'] end; exact R.
    - (* SLoop *)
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
      rewrite Eq. clear Eq. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|apply Stop].
      pose proof (Still sg0 (@choose_nid _ _ _ _ Ch)) as C0. pose proof (Ltc _ _ eq_refl) as Li0.
      destruct (Nat.eqb c 1).
      2:{ constructor; cbn [fst snd]; [exists []; split; [reflexivity|apply ln_nil]|discriminate|]. intros e1 E. injection E as <-. auto. }
      assert (Np : npos Q d (SLoop l) = nposl Q d l + 1) by apply npos_sloop.
      pose proof Wp as (F & bb & w & Fi & G & Pw & Nw & H0). destruct (@inc_loop _ Q ws d l bb F w H0) as [H _].
      assert (T0 : Typ I rt O sc K e g sg0) by (destruct T; constructor; try assumption; exact (@choose_th _ 2 sg _ sg0 O Ch ty_h)).
      destruct (body_ok_loop Bo) as (Fb & _). assert (Nl0 : nolet_l l) by (apply nolet_loop; exact Nl).
      pose proof Fr as Fr'. pose proof Nd as Nd'. rewrite dnums_loop in Fr, Nd.
      destruct f as [|f']; [exact (nr_stop _ _ _ _ Qp Cl (gd_refl _ g))|].
      assert (LO' : LOKn f') by (apply list_n, IHfu; lia).
      assert (LOi : LoopInduction.LOK Q ws f') by (apply (@LoopInduction.list_of _ Q Po Qst Qnd ws), (@sok _ Q Po Qst Qnd ws Wfws)).
      rewrite (@uexec_blk _ Q).
      destruct (@walk_blk _ Q ws d true l bb F w G H) as (Fw & bi & D & wo & Fiw & Gwo & Pwo & Nwo & Hwo).
      assert (Wl : WPl Q ws d l fr p base).
      { exists Fw, bi, D, wo. split; [congruence|]. split; [exact Gwo|]. split; [congruence|]. split; [congruence|exact Hwo]. }
      assert (Owl : OwnL d l p).
      { refine (@own_sub _ _ _ p _ p (pl_ Q d l) Ow (le_n _) _ _); rewrite ?Np; npl; [lia|]. cbv beta. intros k a X _. rewrite Ms_loop in X. exact X. }
      assert (Px : Pre fr e (nml l) L) by (intros v i Hv Nm; apply (Pr v i Hv); rewrite names_loop; exact Nm).
      assert (Nz : forall f0 o, ~ In (Ends f0 o (p + pl_ Q d l + 1)) (falt ws)).
      { npl. apply (own_alive Ow); [lia|]. cbv beta. rewrite Ms_loop. intro X. apply Ml_in in X. unfold inr_ in X. lia. }
      pose proof (@block_n f' LO' l fr p base d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fb Nl0 Fr Nd Kk Le Wl C0 Qp Owl Nlp Li0 Px (p + pl_ Q d l + 1)) as NB.
      pose proof (@block_ok _ Q Po Qst Qnd ws f' LOi l fr p base d K I rt O sc e g sg0 L ltac:(lia) T0 Go Fb Nl0 Fr Nd Kk Le Wl C0 Qp Owl Nlp Nz) as (R & _ & Ex).
      pose proof (exec_lit (S f') p fr base d K (SBlk l) e g L Li0) as Li1. rewrite (@uexec_blk _ Q) in Li1. cbv zeta in R, Ex.
      destruct (blockend (p + pl_ Q d l + 1) fr K e (length (decl e)) (ugo Q f' fr d K l p base e g sg0 L)) as [[[o1 sg1] g1] L1] eqn:U. cbn [fst snd] in Ex, Li1.
      destruct o1 as [e1|]; [|exact NB]. destruct (retstop (SBlk l) e1) eqn:Rs; [exact NB|].
      pose proof (going _ _ Rs) as Ew1. destruct (Ex e1 eq_refl) as ((O2 & T1) & N0 & z & EL & Zp & Ze & _ & _ & _ & Rz & _). clear Ex.
      destruct (rp_ok R eq_refl) as (C1 & Q1 & _). cbn [fst snd] in C1, Q1.
      destruct NB as [(N1 & E1 & A1) _ B1]. cbn [fst snd] in E1, A1, B1. destruct (B1 e1 eq_refl) as [Eo1 Dc1]. specialize (Dc1 eq_refl).
      pose proof E1 as E1'. rewrite EL in E1'. apply app_inv_tail in E1'. subst N1.
      set (lap := mkE (length (evs g1)) (S p) (Some (S p, p + pl_ Q d l)) ((fr,e1)::K) (vm g1 :: vks g1) (rslot g1 :: map (fun y => f_rslot (snd y)) (stk (bks g1)))).
      change (note g1 (S p) (Some (S p, p + pl_ Q d l)) ((fr,e1)::K) L1) with (lap :: L1).
      assert (C1' : Core K fr e1 g1 sg1 (lap :: L1)) by exact (core_note (S p) (Some (S p, p + pl_ Q d l)) C1).
      assert (Q1' : Quietp g1 (lap :: L1)) by exact (quiet_note g1 (S p) (Some (S p, p + pl_ Q d l)) ((fr,e1)::K) L1).
      assert (Pr1 : Pre fr e1 (Rule.names (SLoop l)) (lap :: L1)).
      { intros v i Hv Nm y Iy Ky. assert (Iv : In v sc) by (apply (iv_force (ty_inv T1)); unfold in_force; rewrite Hv; apply orb_true_r).
        destruct Iy as [<-|Iy]; [destruct Ky as [X _]; discriminate X|]. rewrite E1 in Iy. apply in_app_or in Iy as [Iy|Iy].
        - destruct (Rz y Iy) as [Ry _]. destruct Ky as (_ & Iend & _).
          destruct (@wps_ins d (SLoop l) fr p base eq_refl Wp fr v (epos y) Iend ltac:(rewrite Np; npl; lia)) as [X|[_ X]]; [lia|exact (Fr' v X Iv)].
        - rewrite (Eo1 v Iv) in Hv. exact (Pr v i Hv Nm y Iy Ky). }
      pose proof (@IHfu (S f') ltac:(lia) (SLoop l) fr p base d K I rt O2 sc e1 g1 sg1 (lap :: L1) ltac:(lia) T1 Ew1 Bo Nl Fr' Nd' Kk Le Wp C1' Q1' Ow Nlp Li1 Pr1) as [(N2 & E2 & A2) B2 B3].
      pose proof (@sok _ Q Po Qst Qnd ws Wfws (S f') (SLoop l) fr p base d K I rt O2 sc e1 g1 sg1 (lap :: L1) ltac:(lia) T1 Ew1 Bo Nl Fr' Nd' Kk Le Wp C1' Q1' Ow Nlp) as [R2 _].
      destruct (tr_grows (rp_grow R2)) as (l2 & T2).
      constructor; [|exact B2|].
      + exists (N2 ++ (lap :: z :: N0)). split; [rewrite E2, EL, <- app_assoc; reflexivity|]. apply ln_app; [|replace ((lap :: z :: N0) ++ L) with (lap :: L1) by (rewrite EL; reflexivity); exact A2]. rewrite T2.
        apply ln_tr; [intros x Ix; destruct C1' as (_ & _ & _ & _ & Ce); unfold tr; rewrite length_rev; apply Ce; rewrite EL; destruct Ix as [Ix|Ix]; [left; exact Ix|right; apply in_or_app; left; exact Ix]|].
        change (lap :: z :: N0) with ([lap] ++ (z :: N0)). apply ln_app; [exact A1|]. rewrite <- EL.
        apply (@ln_one ws lim g1 (S p) (Some (S p, p + pl_ Q d l)) ((fr,e1)::K) L1), still_av, Q1.
      + intros e2 E. destruct (B3 e2 E) as [X Y]. split; [intros v Iv; rewrite (X v Iv); exact (Eo1 v Iv)|intros _; rewrite (Y eq_refl); exact Dc1].
    - (* SBlk *)
      rename b into l. rewrite (@uexec_blk _ Q).
      pose proof (body_ok_blk Bo) as Fb. assert (Nl0 : nolet_l l) by (apply nolet_blk; exact Nl). rewrite dnums_blk in Fr, Nd.
      destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H).
      destruct (@walk_blk _ Q ws d false l bb F w G H) as (Fw & bi & D & wo & Fiw & Gwo & Pwo & Nwo & Hwo).
      assert (Wl : WPl Q ws d l fr p base).
      { exists Fw, bi, D, wo. split; [congruence|]. split; [exact Gwo|]. split; [congruence|]. split; [congruence|exact Hwo]. }
      assert (Np : npos Q d (SBlk l) = nposl Q d l + 1) by apply npos_sblk.
      assert (Owl : OwnL d l p).
      { refine (@own_sub _ _ _ p _ p (pl_ Q d l) Ow (le_n _) _ _); rewrite ?Np; npl; [lia|]. cbv beta. intros k a X _. rewrite Ms_blk in X. exact X. }
      apply (@block_n f LO l fr p base d K I rt O sc e g sg L); try assumption; [lia|]. intros v i Hv Nm. apply (Pr v i Hv). rewrite names_blk. exact Nm.
    - (* SCall *)
      rename dsts into v. rename f0 into gn. cbn [uexec]. destruct (find_fn Q gn) as [callee|] eqn:Fg; [|exact (Stop sg)].
      pose proof (core_note (S p) None C) as Cn. pose proof (quiet_note g (S p) None ((fr,e)::K) L) as Qn.
      set (y := mkE (length (evs g)) (S p) None ((fr,e)::K) (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))).
      change (note g (S p) None ((fr,e)::K) L) with (y :: L) in *.
      assert (A1 : LN ws lim (tr g) [y] L) by (apply (@ln_one ws lim g (S p) None ((fr,e)::K) L), still_av, Qp).
      assert (Ly : forall x, In x [y] -> en x <= length (tr g)) by (intros x [<-|[]]; cbn [en y]; unfold tr; rewrite length_rev; apply le_n).
      match goal with |- context [targs args (params callee) e g sg []] =>
        match goal with |- context [match ?m args (params callee) e sg with _ => _ end] => change (m args (params callee) e sg) with (RunKinds.rdargs args (params callee) e sg) end end.
      destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Tg.
      destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] sg1] eqn:Ra.
      2:{ assert (Ts : forall R, Gd R g (tstuck (SCall v gn args) e g sg)) by (intro R; apply tstuck_gd; [apply gd_refl|intros pl []]).
          constructor; cbn [fst snd]; [| |discriminate].
          - exists [y]. split; [reflexivity|]. destruct (Ts (fun _ => True)) as (l1 & E1 & _). unfold tr. rewrite E1, rev_app_distr, rev_involutive. exact (@ln_tr _ _ _ (l1) _ _ Ly A1).
          - intros _. exact (@pend_gd _ g _ (y :: L) (core_le Cn) (still_av _ Qn) (Ts _)). }
      destruct (@callee_ok _ Q Po Qst Qnd e g sg K fr I rt O sc v gn args callee ae sg1 g1 pm T Bo Fg Ra Tg) as (Rgin & Nv1 & Tc).
      destruct (@CellNames.rdargs_keep _ _ _ _ _ _ Ra) as (Eo1 & De1 & Ni1).
      destruct (@CellNames.targs_fresh _ _ _ _ _ _ _ _ Tg (NoDup_nil nat) ltac:(intros ? ? [])) as (Tv & Tk & Tn & Tnd & Tcells).
      assert (Li1 : Lit sg1) by (refine (lit_eq _ Li); exact (@LockstepCalls.lm_rdargs args (params callee) e sg _ sg1 Ra)).
      set (e1 := snd ae) in *.
      unfold gfreshn in Tc, Rgin |- *. cbv zeta in Tc, Rgin |- *. cbn [fst snd] in Tc, Rgin.
      set (nb := Nat.max 1 (length (ret_tys (ret callee)))) in *.
      assert (Nb1 : 1 <= nb) by (unfold nb; lia).
      set (gin := set_stk _ _) in *. set (ne0 := mkEnv7 _ _ _ _ _ _) in *.
      match goal with |- context [?go (body callee) (S p) (S base) ne0 gin sg1 ?LL] =>
        change (go (body callee) (S p) (S base) ne0 gin sg1 LL) with (ugo Q f (S base) (pred d) ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 LL) end.
      set (L2 := note gin (S p) None ((S base,ne0)::(fr,e1)::K) (y :: L)) in *.
      destruct d as [|d']; [lia|]. cbn [pred] in *.
      destruct Wp as (F & bb & w0 & Fi & G & Pw & Nw & H).
      assert (Wl : WPl Q ws d' (body callee) (S base) (S p) (S base)).
      { pose proof (proj1 (@walk_call _ Q ws d' F w0 v gn args bb callee G Fg H)) as X. rewrite Pw, Nw in X. exact X. }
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
      assert (C2 : Core ((fr,e1)::K) (S base) ne0 gin sg1 L2) by exact (core_note (S p) None (core_stp Cn Sin Grin)).
      assert (Q2 : Quietp gin L2) by apply quiet_note.
      destruct (@Po _ _ Fg) as [Fbody _].
      assert (Boc : Forall (body_ok Q (infer Q callee) (ret callee)) (body callee)) by (apply Forall_forall; exact Fbody).
      pose proof (@Qst _ _ Fg) as Sc.
      assert (Frc : forall u, In u (dnl (body callee)) -> ~ In u (map fst (params callee))).
      { intros u Hu I0. exact (st_disj Sc u I0 Hu). }
      assert (Npc0 : npos Q (S d') (SCall v gn args) = pl_ Q d' (body callee) + 3) by (cbn [npos]; rewrite Fg; reflexivity).
      assert (Mc : forall k a, Ms Q k (S d') a (SCall v gn args) p -> Ml Q k d' a (body callee) (S p)) by (intros k a X; rewrite (@Ms_call Q k d' v gn args callee p a Fg) in X; exact X).
      assert (Owb : OwnL d' (body callee) (S p)).
      { refine (@own_sub _ _ _ p _ (S p) (pl_ Q d' (body callee)) Ow _ _ _); rewrite ?Npc0; [lia|lia|]. cbv beta. intros k a X _. exact (Mc k a X). }
      assert (Nlc : ~ left ws (S p)).
      { apply (own_stay Ow); [rewrite Npc0; lia|]. cbv beta. intro X. apply Mc, Ml_in in X. npl. unfold inr_ in X. lia. }
      assert (Pc : Pre (S base) ne0 (nml (body callee)) L2) by (intros u i Hu; discriminate Hu).
      pose proof (@LO (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) _ _ O (map fst (params callee)) ne0 gin sg1 L2 ltac:(lia) Tc eq_refl Boc
                    (st_nolet Sc) Frc (st_nd Sc) Kkc (le_n _) Wl C2 Q2 Owb Nlc Li1 Pc) as NB.
      pose proof (@LoopInduction.list_of _ Q Po Qst Qnd ws f (@sok _ Q Po Qst Qnd ws Wfws f) (body callee) (S base) (S p) (S base) d' ((fr,e1)::K) _ _ O (map fst (params callee)) ne0 gin sg1 L2 ltac:(lia) Tc eq_refl Boc
                    (st_nolet Sc) Frc (st_nd Sc) Kkc (le_n _) Wl C2 Q2 Owb Nlc) as [R _].
      destruct (ugo Q f (S base) d' ((fr,e1)::K) (body callee) (S p) (S base) ne0 gin sg1 L2) as [[[o2 sg2] g3] L3] eqn:U.
      (* the log up to the end of the body *)
      set (arg := mkE (length (evs gin)) (S p) None ((S base,ne0)::(fr,e1)::K) (vm gin :: vks gin) (rslot gin :: map (fun x => f_rslot (snd x)) (stk (bks gin)))) in *.
      change L2 with (arg :: y :: L) in *.
      assert (Ga : forall Z, Gd Z g gin) by (intro Z; apply (gd_trans (b := g1)); [exact (@targs_gd _ g _ _ _ _ _ _ _ _ (gd_refl _ g) Tg)|apply gd_same; reflexivity]).
      assert (A2 : LN ws lim (tr gin) [arg; y] L).
      { change [arg; y] with ([arg] ++ [y]). apply ln_app.
        - destruct (Ga (fun _ => True)) as (l1 & E1 & _). unfold tr. rewrite E1, rev_app_distr, rev_involutive. exact (@ln_tr _ _ _ l1 _ _ Ly A1).
        - apply (@ln_one ws lim gin (S p) None ((S base,ne0)::(fr,e1)::K) (y :: L)). exact (@pend_gd _ g _ (y :: L) (core_le Cn) (still_av _ Qn) (Ga _)). }
      destruct NB as [(Nb & EN & A3) B3 _]. cbn [fst snd] in EN, A3, B3.
      destruct (tr_grows (rp_grow R)) as (l3 & T3). cbn [fst snd] in T3.
      assert (A4 : LN ws lim (tr g3) (Nb ++ [arg; y]) L).
      { apply ln_app; [|exact A3]. rewrite T3. apply ln_tr; [|exact A2]. intros x Ix. destruct C2 as (_ & _ & _ & _ & Ce). unfold tr. rewrite length_rev. apply Ce.
        destruct Ix as [<-|[<-|[]]]; [left; reflexivity|right; left; reflexivity]. }
      assert (E3 : L3 = (Nb ++ [arg; y]) ++ L) by (rewrite EN, <- app_assoc; reflexivity).
      destruct o2 as [ne|].
      2:{ constructor; cbn [fst snd]; [exists (Nb ++ [arg; y]); split; [exact E3|exact A4]|intros _; exact (B3 eq_refl)|discriminate]. }
      destruct (rp_ok R eq_refl) as (C3 & Q3 & _). cbn [fst snd] in C3, Q3.
      match goal with |- context [emit g3 ?l] => set (ends := l) end.
      set (g4 := emit g3 ends).
      set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))).
      assert (Gb : forall R, Gd R g3 back).
      { intro R0. apply (gd_trans (b := g4)); [|apply gd_same; reflexivity]. apply gd_emit; [apply gd_refl|]. unfold ends. apply Forall_app. split; [apply (ends_av _ (fun po => oobj (snd po)))|apply (ends_av _ vobj)]. }
      assert (Le3 : forall x, In x (Nb ++ [arg; y]) -> en x <= length (tr g3)).
      { intros x Ix. destruct C3 as (_ & _ & _ & _ & Ce). unfold tr. rewrite length_rev. apply Ce. rewrite E3. apply in_or_app. left. exact Ix. }
      assert (Al : forall g', Gd (fun _ => True) g3 g' -> LN ws lim (tr g') (Nb ++ [arg; y]) L).
      { intros g' (l1 & E1 & _). unfold tr. rewrite E1, rev_app_distr, rev_involutive. exact (@ln_tr _ _ _ l1 _ _ Le3 A4). }
      match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] eqn:Fin end.
      2:{ constructor; cbn [fst snd]; [exists (Nb ++ [arg; y]); split; [exact E3|exact (Al back (Gb _))]| |discriminate].
          intros _. exact (@pend_gd _ g3 _ L3 (core_le C3) (still_av _ Q3) (Gb _)). }
      destruct (@CellNames.ret_keep _ _ _ _ _ _ Fin) as (Eo3 & De3 & _).
      match goal with |- context [snapshot e3 sg3 ?gg] => set (g6 := gg) end.
      assert (G6 : forall R, Gd R g3 g6).
      { intro R0. unfold g6. apply gd_emit; [|apply (ends_av _ vobj)]. destruct (eret ne) as [rv|]; [apply recv_gd|]; apply Gb. }
      constructor; cbn [fst snd]; [|discriminate|].
      + eexists ([_] ++ (Nb ++ [arg; y])). split; [unfold note; rewrite E3; reflexivity|]. change (tr (snapshot e3 sg3 g6)) with (tr g6). apply ln_app; [exact (Al g6 (G6 _))|].
        rewrite <- E3. apply (@ln_one ws lim g6 (p + pl_ Q d' (body callee) + 3) None ((fr,e3)::K) L3). exact (@pend_gd _ g3 _ L3 (core_le C3) (still_av _ Q3) (G6 _)).
      + intros e4 E. injection E as <-. split; [|discriminate]. intros u _. rewrite Eo3, Eo1. reflexivity.
    - (* SDecl *)
      cbn [uexec exec_s]. unfold mret. set (e1 := decl_var e v t). set (g1 := snapshot e1 sg (gtemps (nv g) (atom (SDecl v t) e g sg e1 sg))).
      constructor; cbn [fst snd]; [exists []; split; [reflexivity|apply ln_nil]|discriminate|]. intros e2 E. injection E as <-. split; [|discriminate].
      intros u Iu. unfold e1, decl_var. cbn [eo]. apply alook_adel_ne. intros ->. exact (Fr u (or_introl eq_refl) Iu).
    - (* SLab *)
      assert (Np : npos Q d (SLab l b) = nposl Q d b + 1) by apply npos_lab.
      destruct Wp as (F & bb & w & Fi & G & Pw & Nw & H). destruct (@walk_lab _ Q ws d l b bb F w G H) as [H' _].
      assert (Wpb : WPs d (SBlk b) fr p base).
      { exists F, bb, w. split; [exact Fi|]. split; [exact G|]. split; [exact Pw|]. split; [exact Nw|exact H']. }
      assert (Owb : OwnS d (SBlk b) p).
      { unfold LoopInduction.OwnS. rewrite npos_sblk, <- Np. refine (@own_sub _ _ _ p _ p _ Ow (le_n _) (le_n _) _). cbv beta. intros k a X _. rewrite Ms_lab in X. rewrite Ms_blk. exact X. }
      assert (Px : Pre fr e (Rule.names (SBlk b)) L) by (intros v i Hv Nm; apply (Pr v i Hv); rewrite names_lab; rewrite names_blk in Nm; exact Nm).
      pose proof (@IHfu f ltac:(lia) (SBlk b) fr p base d K I rt O sc e g sg L ltac:(lia) T Go (body_ok_lab Bo) Nl Fr Nd Kk Le Wpb C Qp Owb Nlp Li Px) as R.
      cbn [uexec]. destruct (uexec Q f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; [|exact R].
      destruct R as [R1 R2 R3]. constructor; [exact R1|discriminate|]. intros e2 E. cbn [fst] in E. injection E as <-. exact (R3 e1 eq_refl). Qed.
End Run.
End WithTable.

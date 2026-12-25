(** UseHypothesis.v -- the use hypothesis at one entry of the log ([UseCells.H_use_at]) for the uses before an event [bnd] ([use_at]), from one statement
    about the objects whose end lies behind ([NoRd], proved in [EndedUse.no_read]): the slot of a named object, which its cell records as its origin, is
    usable at a settled entry, or the cell is not read again.  With the converse of [Rel] at the entry (every cell of the memory of the trace is the cell of
    a holder), the marks along a read ([VouchedEvents.Vouched]), and an induction that finds the holder of the origin of a cell stored through a reference
    made from [%].  [EndedUse.use_all] is [H_use] whole. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require SimInv PlaceLemma TraceProof VouchedEvents RunToTrace GhostTraceRel NoDangling.
From Staccato Require CustodyAtUse WayStart.
From Staccato Require Import TypedTrace.
From Staccato Require Import Custody.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceSem Honest OriginGhost OriginInv GhostTraceRel LoggedRun NoDangling LockstepLog RecordDefs RecordStatement ObjectEnd UseCells.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [NoRd]: an object in scope whose lifetime in the facts is over at the entry [x] is not read again by its name, nor through a reference made by
    its name ([EndedUse.no_read]) *)
(* ====================== facts of traces ====================== *)
(** the token [v] is read on the way through [sp] from [p]: the step that reads it splits the way *)
Lemma eval_split : forall s sp p q v ds, eval s sp p [] = Some (q, v :: ds) ->
  exists sp1 sp2 p1, sp = sp1 ++ Dr :: sp2 /\ eval s sp1 p [] = Some (p1, ds) /\ look (sm s) p1 = Some v.
Proof.
  intros s sp. induction sp as [|x sp IH] using rev_ind; intros p q v ds H; [cbn [eval] in H; discriminate H|].
  rewrite TraceProof.eval_app in H. destruct (eval s sp p []) as [[p2 d2]|] eqn:E; [|discriminate H]. destruct x as [f|].
  - cbn [eval] in H. injection H as <- ->. destruct (IH _ _ _ _ E) as (sp1 & sp2 & p1 & -> & A & B).
    exists sp1, (sp2 ++ [F f]), p1. split; [rewrite <- app_assoc; reflexivity|]. split; assumption.
  - cbn [eval] in H. destruct (look (sm s) p2) as [t|] eqn:L; [|discriminate H]. injection H as <- -> ->.
    exists sp, [], p2. split; [reflexivity|]. split; assumption. Qed.
Lemma eval_in : forall s sp p q ds v, eval s sp p [] = Some (q, ds) -> In v ds ->
  exists sp1 sp2 p1 ds1, sp = sp1 ++ Dr :: sp2 /\ eval s sp1 p [] = Some (p1, ds1) /\ look (sm s) p1 = Some v.
Proof.
  intros s sp. induction sp as [|x sp IH] using rev_ind; intros p q ds v H I; [cbn [eval] in H; injection H as _ <-; destruct I|].
  rewrite TraceProof.eval_app in H. destruct (eval s sp p []) as [[p2 d2]|] eqn:E; [|discriminate H].
  assert (Rec : In v d2 -> exists sp1 sp2 p1 ds1, sp ++ [x] = sp1 ++ Dr :: sp2 /\ eval s sp1 p [] = Some (p1, ds1) /\ look (sm s) p1 = Some v).
  { intro J. destruct (IH _ _ _ _ E J) as (sp1 & sp2 & p1 & ds1 & -> & A & B). exists sp1, (sp2 ++ [x]), p1, ds1.
    split; [rewrite <- app_assoc; reflexivity|]. split; assumption. }
  destruct x as [f|].
  - cbn [eval] in H. injection H as _ <-. exact (Rec I).
  - cbn [eval] in H. destruct (look (sm s) p2) as [t|] eqn:L; [|discriminate H]. injection H as _ <-. destruct I as [<-|I]; [|exact (Rec I)].
    exists sp, [], p2, d2. split; [reflexivity|]. split; assumption. Qed.

(** a place of the memory holds one token *)
Lemma uniq_look : forall tr j q v, In (q,v) (sm (st tr j)) -> look (sm (st tr j)) q = Some v.
Proof.
  intros tr j. induction j as [|j IH]; intros q v H; [unfold st in H; cbn in H; destruct H|].
  destruct (nth_error tr j) as [e|] eqn:N.
  2:{ rewrite (st_past _ _ N) in *. exact (IH _ _ H). }
  rewrite (st_S _ _ _ N) in *. set (m := sm (st tr j)) in *.
  assert (Del : forall mm a, (forall q0 v0, In (q0,v0) mm -> look mm q0 = Some v0) ->
            forall q0 v0, In (q0,v0) (del mm a) -> pleqb a q0 = false /\ look (del mm a) q0 = Some v0).
  { intros mm a U q0 v0 J. unfold del in J. apply filter_In in J as [J B]. cbn [fst] in B. apply negb_true_iff in B. split; [exact B|].
    rewrite TraceProof.look_del, B. exact (U _ _ J). }
  assert (Put : forall mm d o, (forall q0 v0, In (q0,v0) mm -> look mm q0 = Some v0) ->
            forall q0 v0, In (q0,v0) (put mm d o) -> look (put mm d o) q0 = Some v0).
  { intros mm d o U q0 v0 J. destruct o as [t0|]; cbn [put] in J |- *.
    - cbn [look]. destruct J as [J|J]; [injection J as -> ->; rewrite (proj2 (TraceProof.pleqb_eq q0 q0) eq_refl); reflexivity|].
      destruct (Del _ d U _ _ J) as [B L]. rewrite B. exact L.
    - exact (proj2 (Del _ d U _ _ J)). }
  destruct e; cbn [exec1 sm] in H |- *; try exact (IH _ _ H).
  - exact (Put _ _ _ IH _ _ H).
  - exact (Put _ _ _ IH _ _ H).
  - exact (Put _ _ _ IH _ _ H).
  - refine (Put _ _ _ _ _ _ H). intros q0 v0 J. exact (proj2 (Del _ _ IH _ _ J)).
  - exact (proj2 (Del _ _ IH _ _ H)).
  - exact (Put _ _ _ IH _ _ H).
  - exact (Put _ _ _ IH _ _ H).
  - unfold wipe in H. apply filter_In in H as [H B]. cbn [fst] in B. apply negb_true_iff in B.
    change (look (wipe m (o, [])) q = Some v). rewrite TraceProof.look_wipe, B. exact (IH _ _ H). Qed.

(** a variable cell is filled at the path [] only, a temporary of a load at [0] only *)
Lemma var_paths : forall tr, VouchedEvents.Vouched tr -> forall j q v, In (q,v) (sm (st tr j)) -> Nat.odd (fst q) = true -> snd q = [] \/ snd q = [0].
Proof.
  intros tr V. induction j as [|j IH]; intros q v H Od; [unfold st in H; cbn in H; destruct H|].
  destruct (nth_error tr j) as [e|] eqn:N.
  2:{ rewrite (st_past _ _ N) in H. exact (IH _ _ H Od). }
  rewrite (st_S _ _ _ N) in H. destruct (V _ _ N) as (_ & _ & _ & Wp).
  assert (Put_ : forall m d o, (Nat.odd (fst d) = true -> snd d = [] \/ snd d = [0]) -> In (q,v) (put m d o) -> In (q,v) m \/ (snd q = [] \/ snd q = [0])).
  { intros m d o C J. apply put_In in J as [J|[-> _]]; [left; exact J|right; exact (C Od)]. }
  assert (Put : forall m d o, (Nat.odd (fst d) = true -> snd d = []) -> In (q,v) (put m d o) -> In (q,v) m \/ (snd q = [] \/ snd q = [0])).
  { intros m d o C. apply Put_. intro O. left. exact (C O). }
  assert (Put0 : forall m d o, (Nat.odd (fst d) = true -> snd d = [0]) -> In (q,v) (put m d o) -> In (q,v) m \/ (snd q = [] \/ snd q = [0])).
  { intros m d o C. apply Put_. intro O. right. exact (C O). }
  destruct e; cbn [exec1 sm VouchedEvents.wpath] in H, Wp; try exact (IH _ _ H Od).
  - destruct (Put _ _ _ Wp H) as [J|J]; [exact (IH _ _ J Od)|exact J].
  - destruct (Put _ _ _ Wp H) as [J|J]; [exact (IH _ _ J Od)|exact J].
  - destruct (Put _ _ _ Wp H) as [J|J]; [exact (IH _ _ J Od)|exact J].
  - destruct (Put _ _ _ Wp H) as [J|J]; [exact (IH _ _ (del_In _ _ _ J) Od)|exact J].
  - exact (IH _ _ (del_In _ _ _ H) Od).
  - destruct (Put0 _ _ _ Wp H) as [J|J]; [exact (IH _ _ J Od)|exact J].
  - destruct (Put _ _ _ Wp H) as [J|J]; [exact (IH _ _ J Od)|exact J].
  - unfold wipe in H. apply filter_In in H as [H _]. exact (IH _ _ H Od). Qed.

(** origins and marks before the event [j] *)
Definition mrk_ (tr:trace) (j:nat) : list (Trace.place * origin) := VouchedEvents.mrk (firstn j tr).
Definition tor_ (tr:trace) : list (nat*origin) := VouchedEvents.tor tr.
Lemma tor_firstn : forall tr j t, t < j -> j <= length tr -> alook (VouchedEvents.tor (firstn j tr)) t = alook (tor_ tr) t.
Proof. intros tr j t L Le. unfold tor_. rewrite <- (firstn_skipn j tr) at 2. rewrite VouchedEvents.tor_old; [reflexivity|]. rewrite firstn_length_le; lia. Qed.
Lemma porig_firstn : forall tr j p ds, (forall u, In u ds -> u < j) -> j <= length tr ->
  VouchedEvents.porig (VouchedEvents.tor (firstn j tr)) p ds = VouchedEvents.porig (tor_ tr) p ds.
Proof. intros tr j p [|u r] L Le; [reflexivity|]. cbn [VouchedEvents.porig]. rewrite tor_firstn by (try exact Le; apply L; left; reflexivity). reflexivity. Qed.
Lemma obk_at : forall tr j, j <= length tr -> tst (VouchedEvents.obk (firstn j tr)) = st tr j /\ tn (VouchedEvents.obk (firstn j tr)) = j.
Proof. intros tr j L. destruct (VouchedEvents.obk_st (firstn j tr)) as [A B]. rewrite B, firstn_length_le by exact L. split; [|reflexivity].
  rewrite A. unfold now, st. rewrite firstn_length_le by exact L. rewrite firstn_firstn, Nat.min_id. reflexivity. Qed.
Lemma mrk_step : forall tr j e, nth_error tr j = Some e ->
  mrk_ tr (Datatypes.S j) = marks (book (VouchedEvents.obk (firstn j tr)) e) /\ tor_ (firstn (Datatypes.S j) tr) = TraceSem.torig (book (VouchedEvents.obk (firstn j tr)) e).
Proof. intros tr j e N. unfold mrk_, tor_, VouchedEvents.mrk, VouchedEvents.tor. rewrite (@firstn_S tr j e N), VouchedEvents.obk_snoc. auto. Qed.
(** the origin that the making at [j] gives its token *)
Lemma tor_make : forall tr j dst src b, nth_error tr j = Some (EMake dst src b) -> j < length tr ->
  alook (tor_ tr) j = Some (path_orig (VouchedEvents.obk (firstn j tr)) src).
Proof. intros tr j dst src b N L. rewrite <- (@tor_firstn tr (Datatypes.S j) j) by lia.
  change (VouchedEvents.tor (firstn (Datatypes.S j) tr)) with (tor_ (firstn (Datatypes.S j) tr)). rewrite (proj2 (@mrk_step tr j _ N)). cbn [book TraceSem.torig].
  rewrite (proj2 (@obk_at tr j ltac:(lia))). cbn [alook]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma tor_wild : forall tr j e, nth_error tr j = Some e -> (exists d b p, e = EWild d b p) \/ (exists q b p v, e = EAdopt q b p v) \/ (exists q b p, e = EPut q b p) -> j < length tr ->
  alook (tor_ tr) j = Some (TraceSem.OW j).
Proof. intros tr j e N K L. rewrite <- (@tor_firstn tr (Datatypes.S j) j) by lia.
  change (VouchedEvents.tor (firstn (Datatypes.S j) tr)) with (tor_ (firstn (Datatypes.S j) tr)). rewrite (proj2 (@mrk_step tr j _ N)).
  destruct K as [(d & b & p & ->)|[(q & b & p & v & ->)|(q & b & p & ->)]]; cbn [book TraceSem.torig]; rewrite (proj2 (@obk_at tr j ltac:(lia))); cbn [alook]; rewrite Nat.eqb_refl; reflexivity. Qed.

(** a token whose origin is the object [o] refers into [o] *)
Lemma on_origin : forall tr, Valid tr -> forall t o, Trace.tok tr t = true -> alook (tor_ tr) t = Some (TraceSem.ON o) -> fst (des tr t) = o.
Proof.
  intros tr Va t. induction t as [t IH] using lt_wf_ind. intros o Tk Tu. unfold Trace.tok in Tk.
  destruct (nth_error tr t) as [e|] eqn:N; [|discriminate Tk].
  assert (Lt : t < length tr) by (apply nth_error_Some; congruence).
  destruct e as [dst src b|dst b p| | | | |q b p v|epq epx epp| |]; try discriminate Tk.
  2:{ rewrite (@tor_wild tr t _ N ltac:(left; do 3 eexists; reflexivity) Lt) in Tu. discriminate Tu. }
  2:{ rewrite (@tor_wild tr t _ N ltac:(right; left; do 4 eexists; reflexivity) Lt) in Tu. discriminate Tu. }
  2:{ rewrite (@tor_wild tr t _ N ltac:(right; right; do 3 eexists; reflexivity) Lt) in Tu. discriminate Tu. }
  assert (Il : In src (loci tr t)) by (unfold loci; rewrite N; left; reflexivity).
  pose proof (Va t src Il) as Ev. destruct (evl (st tr t) src) as [[q ds]|] eqn:Es; [|contradiction].
  assert (Dq : des tr t = q).
  { unfold des. rewrite (st_S _ _ _ N). cbn [exec1 dsm]. unfold upd. rewrite Nat.eqb_refl. unfold plc. rewrite Es. reflexivity. }
  rewrite (@tor_make tr t dst src b N Lt) in Tu. unfold path_orig in Tu. rewrite (proj1 (@obk_at tr t ltac:(lia))), Es in Tu. rewrite Dq.
  unfold evl in Es. destruct ds as [|u ds0]; [injection Tu as <-; reflexivity|].
  destruct (eval_split _ _ _ Es) as (s1 & s2 & p1 & _ & _ & Lu).
  destruct (@Custody.look_In _ _ _ Lu) as (p9 & M9 & _).
  destruct (NoDangling.mem_old _ _ _ _ M9) as [Lu1 Tu1].
  destruct (NoDangling.eval_obj _ _ _ _ Es) as [(_ & _ & D)|[(u' & r & D & Fq & _)|(_ & [])]]; [discriminate D|]. injection D as <- <-.
  assert (Du : dsm (st tr t) u = des tr u) by exact (@NoDangling.dsm_stable tr t u Lu1).
  rewrite Du in Fq. change (TraceSem.torig (VouchedEvents.obk (firstn t tr))) with (VouchedEvents.tor (firstn t tr)) in Tu.
  rewrite tor_firstn in Tu by lia. destruct (alook (tor_ tr) u) as [ow|] eqn:Ou.
  - injection Tu as ->. rewrite Fq. exact (IH u Lu1 o Tu1 Ou).
  - injection Tu as <-. reflexivity. Qed.

(* ====================== the induction ====================== *)
Section Ind.
  Variables (full:trace) (n bnd:nat).
  Hypothesis V : VouchedEvents.Vouched full.
  Hypothesis Va : Valid full.
  Hypothesis Wf : CustodyAtUse.ways_from full n.
  (** the event [k] reads the token [u] out of the cell [q]; [ds]: the tokens read on the way to that cell, the last first *)
  Definition R (k:nat) (q:Trace.place) (u:nat) (ds:list nat) : Prop :=
    look (sm (st full k)) q = Some u /\
    ((exists l sp1 sp2, In l (loci full k) /\ snd l = sp1 ++ Dr :: sp2 /\ eval (st full k) sp1 (fst l, []) [] = Some (q, ds))
     \/ (exists src dst, (nth_error full k = Some (ECopy src dst) \/ nth_error full k = Some (EMove src dst)) /\ evl (st full k) src = Some (q, ds))
     \/ (exists e l pl, nth_error full k = Some e /\ (e = ERead l \/ (exists d, e = ECopy l d) \/ (exists d, e = EMove l d)) /\
           evl (st full k) l = Some (pl, ds) /\ isunder pl q = true /\
           read_as_is (books_at full k) q (path_orig (books_at full k) l) = true)).

  Lemma R_lt : forall k q u ds, R k q u ds -> k < length full.
  Proof. intros k q u ds (_ & [(l & sp1 & sp2 & I & _)|[(src & dst & N & _)|(e & l & pl & N & _)]]).
    - unfold loci in I. destruct (nth_error full k) eqn:N; [|destruct I]. apply nth_error_Some. congruence.
    - apply nth_error_Some. destruct N; congruence.
    - apply nth_error_Some. congruence. Qed.
  (** the tokens of a way are older than the event *)
  Lemma ways_old : forall k sp p q ds u, eval (st full k) sp p [] = Some (q, ds) -> In u ds -> u < k.
  Proof. intros k sp p q ds u E I. destruct (Custody.eval_held _ _ _ _ _ _ E u I) as [[]|[c M]].
    destruct (NoDangling.mem_old _ _ _ _ M) as [A _]. exact A. Qed.

  (** the mark of a cell of an object that is read is the origin of the way, where the cell has a mark *)
  Lemma read_mark : forall k q u ds, R k q u ds -> Nat.even (fst q) = true ->
    mlook (mrk_ full k) q = None \/ mlook (mrk_ full k) q = Some (VouchedEvents.porig (tor_ full) q ds).
  Proof.
    intros k q u ds Rr Ev. pose proof (R_lt Rr) as Lk. destruct Rr as (Lq & K).
    destruct (nth_error full k) as [e|] eqn:N; [|apply nth_error_None in N; lia].
    destruct (V k N) as ((Vl_ & Sm) & _).
    assert (Tk : forall sp p q0 ds0, eval (st full k) sp p [] = Some (q0, ds0) ->
              VouchedEvents.porig (VouchedEvents.tor (firstn k full)) q ds0 = VouchedEvents.porig (tor_ full) q ds0).
    { intros sp p q0 ds0 E0. apply porig_firstn; [|lia]. intros u0 I0. exact (@ways_old _ _ _ _ _ _ E0 I0). }
    destruct K as [(l & sp1 & sp2 & Il & Sp & Es)|[(src & dst & Nc & Es)|(e0 & l & pl & N0 & Kd & Es & Un & Ra)]].
    - right. unfold loci in Il. rewrite N in Il. pose proof (Vl_ l Il) as Vv. unfold VouchedEvents.vl in Vv. rewrite Sp in Vv.
      pose proof (@VouchedEvents.vch_app _ _ _ sp1 (Dr :: sp2) _ _ _ _ Vv Es) as Vq. cbn [VouchedEvents.vch] in Vq. rewrite Lq in Vq. destruct Vq as [Vq _].
      unfold mrk_. rewrite (Vq Ev). rewrite (Tk _ _ _ _ Es). reflexivity.
    - right. assert (Ee : e = ECopy src dst \/ e = EMove src dst) by (destruct Nc; [left|right]; congruence).
      assert (Pl : plc (st full k) src = q) by (unfold plc; rewrite Es; reflexivity).
      assert (Dl : derefs_l (st full k) src = ds) by (unfold derefs_l; rewrite Es; reflexivity).
      destruct Ee as [-> | ->]; cbn [VouchedEvents.srcm] in Sm; rewrite Pl, Dl in Sm; unfold mrk_; rewrite (Sm Ev); unfold evl in Es; rewrite (Tk _ _ _ _ Es); reflexivity.
    - unfold read_as_is in Ra. change (books_at full k) with (VouchedEvents.obk (firstn k full)) in Ra.
      change (marks (VouchedEvents.obk (firstn k full))) with (mrk_ full k) in Ra. destruct (mlook (mrk_ full k) q) as [mm|] eqn:Mk; [|left; reflexivity].
      right. f_equal. apply VouchedEvents.orig_eqb_eq in Ra. rewrite Ra. unfold path_orig. rewrite (proj1 (@obk_at full k ltac:(lia))). rewrite Es.
      assert (Fq : fst pl = fst q). { unfold isunder, under in Un. destruct (Nat.eqb (fst pl) (fst q)) eqn:Qo; [apply Nat.eqb_eq; exact Qo|discriminate Un]. }
      unfold evl in Es. destruct ds as [|w ds0]; [cbn [VouchedEvents.porig]; rewrite Fq; reflexivity|].
      rewrite <- (Tk _ _ _ _ Es). cbn [VouchedEvents.porig]. rewrite Fq. reflexivity. Qed.

  (** the last token of the way is read earlier on the same way *)
  Lemma R_prev : forall k q u w ds0, R k q u (w :: ds0) -> exists q1, R k q1 w ds0.
  Proof.
    intros k q u w ds0 (Lq & K).
    assert (From : forall l sp p1, In l (loci full k) -> snd l = sp -> eval (st full k) sp (fst l, []) [] = Some (p1, w :: ds0) -> exists q1, R k q1 w ds0).
    { intros l sp p1 Il Sp E0. destruct (eval_split _ _ _ E0) as (s1 & s2 & q1 & Q1 & E1 & L1). exists q1. split; [exact L1|]. left.
      exists l, s1, s2. split; [exact Il|]. split; [congruence|exact E1]. }
    destruct K as [(l & sp1 & sp2 & Il & Sp & Es)|[(src & dst & Nc & Es)|(e & l & pl & N & Kd & Es & _)]].
    - destruct (eval_split _ _ _ Es) as (s1 & s2 & q1 & Q1 & E1 & L1). exists q1. split; [exact L1|]. left. exists l, s1, (s2 ++ Dr :: sp2).
      split; [exact Il|]. split; [rewrite Sp, Q1, <- app_assoc; reflexivity|exact E1].
    - apply (From src (snd src) q); [|reflexivity|exact Es]. unfold loci. destruct Nc as [-> | ->]; left; reflexivity.
    - apply (From l (snd l) pl); [|reflexivity|exact Es]. unfold loci. rewrite N. destruct Kd as [->|[(d & ->)|(d & ->)]]; left; reflexivity. Qed.
  (** a token read through by an event is read out of some cell of its way *)
  Lemma R_derefs : forall k u, In u (derefs full k) -> exists q ds, R k q u ds.
  Proof. intros k u H. unfold derefs in H. apply in_flat_map in H as (l & Il & H). unfold derefs_l in H.
    destruct (evl (st full k) l) as [[p ds]|] eqn:E; [|destruct H]. unfold evl in E.
    destruct (eval_in _ _ _ _ E H) as (s1 & s2 & q1 & ds1 & Q1 & E1 & L1). exists q1, ds1. split; [exact L1|]. left. exists l, s1, s2. auto. Qed.

  (** what makes a cell holds a token: [G] at [n] *)
  Variables (Good : Trace.place -> Prop) (Holder : nat -> Prop).
  Hypothesis good_read : forall q u k ds, look (sm (st full n)) q = Some u -> n <= k -> k < bnd -> R k q u ds ->
    mlook (mrk_ full n) q = mlook (mrk_ full k) q ->
    (forall w ds0 i q1, ds = w :: ds0 -> R k q1 w ds0 -> i < n -> alook (tor_ full) w = Some (TraceSem.OW i) -> Holder i) -> Good q.
  Hypothesis good_holder : forall q u i, look (sm (st full n)) q = Some u -> Good q -> alook (tor_ full) u = Some (TraceSem.OW i) -> Holder i.

  Definition Goal (k:nat) (u:nat) : Prop :=
    (forall a, a < n -> anc full a u -> exists q' u', anc full a u' /\ look (sm (st full n)) q' = Some u' /\ Good q') /\
    (forall i, i < n -> alook (tor_ full) u = Some (TraceSem.OW i) -> Holder i).

  (** the walk back from the event [k] to [n]: the cell is as it was, or an event in between filled it *)
  Definition writes_ (m:nat) (q:Trace.place) (u:nat) : Prop :=
    exists e, nth_error full m = Some e /\
      ((exists dst src b, e = EMake dst src b /\ u = m) \/ (exists dst b p, e = EWild dst b p /\ u = m) \/ (exists qq b p v, e = EAdopt qq b p v /\ u = m) \/ (exists qq b p, e = EPut qq b p /\ u = m)
       \/ (exists src dst, (e = ECopy src dst \/ e = EMove src dst) /\ look (sm (st full m)) (plc (st full m) src) = Some u)).
  Lemma back : forall q u m, n <= m -> look (sm (st full m)) q = Some u ->
    (look (sm (st full n)) q = Some u /\ mlook (mrk_ full n) q = mlook (mrk_ full m) q) \/ (exists m', n <= m' /\ m' < m /\ writes_ m' q u).
  Proof.
    intros q u m Le. induction Le as [|m Le IH]; intro H; [left; auto|].
    destruct (nth_error full m) as [e|] eqn:N.
    2:{ assert (Sp : st full (Datatypes.S m) = st full m) by (exact (st_past _ _ N)).
        assert (Mp : mrk_ full (Datatypes.S m) = mrk_ full m).
        { unfold mrk_. apply nth_error_None in N. rewrite !firstn_all2 by lia. reflexivity. }
        rewrite Sp in H. destruct (IH H) as [[A B]|(m' & X & Y & Z)]; [left; split; [exact A|congruence]|right; exists m'; repeat split; auto]. }
    assert (Keep : look (sm (st full m)) q = Some u -> mlook (mrk_ full (Datatypes.S m)) q = mlook (mrk_ full m) q ->
              (look (sm (st full n)) q = Some u /\ mlook (mrk_ full n) q = mlook (mrk_ full (Datatypes.S m)) q) \/
              (exists m', n <= m' /\ m' < Datatypes.S m /\ writes_ m' q u)).
    { intros A B. destruct (IH A) as [[C D]|(m' & X & Y & Z)]; [left; split; [exact C|congruence]|right; exists m'; repeat split; auto]. }
    assert (Wr : writes_ m q u -> (look (sm (st full n)) q = Some u /\ mlook (mrk_ full n) q = mlook (mrk_ full (Datatypes.S m)) q) \/
              (exists m', n <= m' /\ m' < Datatypes.S m /\ writes_ m' q u)).
    { intro W. right. exists m. repeat split; auto. }
    rewrite (st_S _ _ _ N) in H. pose proof (proj1 (@mrk_step full m _ N)) as Mk.
    assert (Pst : tst (VouchedEvents.obk (firstn m full)) = st full m).
    { apply obk_at. assert (m < length full) by (apply nth_error_Some; congruence). lia. }
    assert (Put : forall mm d o, look (put mm d o) q = if pleqb d q then o else look mm q).
    { intros mm d [t|]; [apply TraceProof.look_put|cbn [put]; apply TraceProof.look_del]. }
    assert (Mq : forall d po, pleqb d q = false -> mlook ((d, po) :: mrk_ full m) q = mlook (mrk_ full m) q).
    { intros d po F. cbn [mlook]. rewrite F. reflexivity. }
    change (marks (VouchedEvents.obk (firstn m full))) with (mrk_ full m) in *.
    destruct e as [dst src b|dst b p|src dst|src dst|dst|l|qq b p v|epq epx epp|dst|o]; cbn [exec1 sm] in H; cbn [book marks] in Mk; rewrite ?Pst in Mk.
    - rewrite Put in H. destruct (pleqb (plc (st full m) dst) q) eqn:F.
      + injection H as <-. apply Wr. exists (EMake dst src b). split; [exact N|]. left. do 3 eexists. split; reflexivity.
      + apply Keep; [exact H|]. rewrite Mk. apply Mq, F.
    - rewrite Put in H. destruct (pleqb (plc (st full m) dst) q) eqn:F.
      + injection H as <-. apply Wr. exists (EWild dst b p). split; [exact N|]. right. left. do 3 eexists. split; reflexivity.
      + apply Keep; [exact H|]. rewrite Mk. apply Mq, F.
    - rewrite Put in H. destruct (pleqb (plc (st full m) dst) q) eqn:F.
      + apply Wr. exists (ECopy src dst). split; [exact N|]. right. right. right. right. exists src, dst. split; [left; reflexivity|exact H].
      + apply Keep; [exact H|]. rewrite Mk. apply Mq, F.
    - rewrite Put in H. destruct (pleqb (plc (st full m) dst) q) eqn:F.
      + apply Wr. exists (EMove src dst). split; [exact N|]. right. right. right. right. exists src, dst. split; [right; reflexivity|exact H].
      + rewrite TraceProof.look_del in H. destruct (pleqb (plc (st full m) src) q); [discriminate H|]. apply Keep; [exact H|]. rewrite Mk. apply Mq, F.
    - rewrite TraceProof.look_del in H. destruct (pleqb (plc (st full m) dst) q); [discriminate H|]. apply Keep; [exact H|]. rewrite Mk. reflexivity.
    - apply Keep; [exact H|]. rewrite Mk. reflexivity.
    - rewrite Put in H. destruct (pleqb qq q) eqn:F.
      + injection H as <-. apply Wr. exists (EAdopt qq b p v). split; [exact N|]. right. right. left. do 4 eexists. split; reflexivity.
      + apply Keep; [exact H|]. rewrite Mk. destruct (Trace.tx b); [apply Mq, F|reflexivity].
    - rewrite Put in H. destruct (pleqb epq q) eqn:F.
      + injection H as <-. apply Wr. exists (EPut epq epx epp). split; [exact N|]. right. right. right. left. do 3 eexists. split; reflexivity.
      + apply Keep; [exact H|]. rewrite Mk. apply Mq, F.
    - apply Keep; [exact H|]. rewrite Mk. reflexivity.
    - rewrite TraceProof.look_wipe in H. destruct (isunder _ q); [discriminate H|]. apply Keep; [exact H|]. rewrite Mk. reflexivity. Qed.

  Theorem all_reads : forall k, n <= k -> k < bnd -> forall q u ds, R k q u ds -> Goal k u.
  Proof.
    induction k as [k IHk] using lt_wf_ind. intros Lk Kb q u ds. remember (length ds) as len eqn:Len. revert q u ds Len.
    induction len as [len IHl] using lt_wf_ind. intros q u ds Len Rr.
    assert (Lf : k < length full) by exact (R_lt Rr).
    destruct (back q Lk (proj1 Rr)) as [[Lq Mk]|(m & Lm & Lmk & (e & N & W))].
    - (* the cell is as it was at [n] *)
      assert (Gq : Good q).
      { apply (@good_read q u k ds Lq Lk Kb Rr Mk). intros w ds0 i q1 -> R1 Li Tw.
        exact (proj2 (IHl (length ds0) ltac:(cbn in Len; lia) q1 w ds0 eq_refl R1) i Li Tw). }
      split.
      + intros a _ An. exists q, u. auto.
      + intros i _ Tu. exact (@good_holder q u i Lq Gq Tu).
    - (* an event between [n] and [k] filled it *)
      assert (Lmf : m < length full) by lia.
      assert (Sub : forall qs us dss, R m qs us dss -> Goal m us).
      { intros qs us dss Rs. exact (IHk m Lmk Lm ltac:(lia) qs us dss Rs). }
      destruct W as [(dst & src & b & -> & ->)|[(dst & b & p & -> & ->)|[(qq & b & p & v & -> & ->)|[(pq & pb & pp & -> & ->)|(src & dst & Ke & Ls)]]]].
      + (* a making *)
        assert (Via : via full m = derefs_l (st full m) src) by (unfold via, lc; rewrite N; reflexivity).
        assert (Isrc : In src (loci full m)) by (unfold loci; rewrite N; left; reflexivity).
        assert (Rd : forall w, In w (via full m) -> exists q1 d1, R m q1 w d1).
        { intros w Iw. apply R_derefs. unfold derefs. apply in_flat_map. exists src. split; [exact Isrc|]. rewrite <- Via. exact Iw. }
        split.
        * intros a La An. inversion An as [t0 Q1 Q2|a0 t0 w Iw An' Q1 Q2]; [lia|]. subst a0 t0.
          destruct (@Wf m w Lm Iw) as (m' & Lo & Hi & Dm). destruct (R_derefs _ _ Dm) as (q1 & d1 & R1).
          exact (proj1 (IHk m' ltac:(lia) Lo ltac:(lia) _ _ _ R1) a La An').
        * intros i Li Tu. rewrite (@tor_make full m dst src b N Lmf) in Tu. unfold path_orig in Tu.
          rewrite (proj1 (@obk_at full m ltac:(lia))) in Tu.
          destruct (evl (st full m) src) as [[pp [|w d0]]|] eqn:Es; try discriminate Tu.
          assert (Iw : In w (via full m)) by (rewrite Via; unfold derefs_l; rewrite Es; left; reflexivity).
          destruct (Rd w Iw) as (q1 & d1 & R1). apply (proj2 (Sub _ _ _ R1) i Li).
          assert (Lw : w < m). { unfold evl in Es. exact (@ways_old _ _ _ _ _ _ Es (or_introl eq_refl)). }
          rewrite <- (@tor_firstn full m w Lw ltac:(lia)). change (TraceSem.torig (VouchedEvents.obk (firstn m full))) with (VouchedEvents.tor (firstn m full)) in Tu.
          destruct (alook (VouchedEvents.tor (firstn m full)) w) as [ow|] eqn:Ow; [congruence|discriminate Tu].
      + split.
        * intros a La An. inversion An as [t0 Q1 Q2|a0 t0 w Iw An' Q1 Q2]; [lia|]. subst a0 t0. unfold made, via, lc in Iw. rewrite N in Iw. destruct Iw.
        * intros i Li Tu. rewrite (@tor_wild full m _ N ltac:(left; do 3 eexists; reflexivity) Lmf) in Tu. injection Tu as <-. lia.
      + split.
        * intros a La An. inversion An as [t0 Q1 Q2|a0 t0 w Iw An' Q1 Q2]; [lia|]. subst a0 t0. unfold made, via, lc in Iw. rewrite N in Iw. destruct Iw.
        * intros i Li Tu. rewrite (@tor_wild full m _ N ltac:(right; left; do 4 eexists; reflexivity) Lmf) in Tu. injection Tu as <-. lia.
      + split.
        * intros a La An. inversion An as [t0 Q1 Q2|a0 t0 w Iw An' Q1 Q2]; [lia|]. subst a0 t0. unfold made, via, lc in Iw. rewrite N in Iw. destruct Iw.
        * intros i Li Tu. rewrite (@tor_wild full m _ N ltac:(right; right; do 3 eexists; reflexivity) Lmf) in Tu. injection Tu as <-. lia.
      + (* a copy or a transfer: the source was read *)
        assert (Isrc : In src (loci full m)) by (unfold loci; rewrite N; destruct Ke as [-> | ->]; left; reflexivity).
        pose proof (Va m src Isrc) as Ev. destruct (evl (st full m) src) as [[ps dss]|] eqn:Es; [|contradiction].
        assert (Pl : plc (st full m) src = ps) by (unfold plc; rewrite Es; reflexivity). rewrite Pl in Ls.
        assert (Rs : R m ps u dss).
        { split; [exact Ls|]. right. left. exists src, dst. split; [destruct Ke as [-> | ->]; [left|right]; exact N|exact Es]. }
        exact (Sub _ _ _ Rs). Qed.
End Ind.

Definition NoRd (P:prog) (entry fuel:nat) (chs:list nat) (bnd:nat) (x:lentry) : Prop :=
  let Q := res_prog P in let full := full_tr Q entry fuel chs in
  forall f e v o, In (f,e) (efr x) -> alook (eo e) v = Some o ->
    LifetimeCover.covered (run_facts Q entry fuel) (HObj f v) (epos x) = true \/
    (forall k p u ds, en x <= k -> k < bnd -> R full k (oobj o, p) u ds -> VouchedEvents.porig (tor_ full) (oobj o, p) ds = TraceSem.ON (oobj o) -> False).
Theorem use_at : forall P entry fuel chs bnd x, wf P entry = true -> In x (log_of (res_prog P) entry fuel chs) ->
  NoRd P entry fuel chs bnd x -> H_use_at P entry fuel chs bnd x.
Proof.
  intros P entry fuel chs bnd x W Ix Hn. unfold NoRd in Hn. cbv zeta in Hn. unfold H_use_at. cbv zeta. set (Q := res_prog P). set (E := OriginGhost.body_edges Q entry fuel).
  set (full := full_tr Q entry fuel chs) in *. set (Wr := run_facts Q entry fuel) in *. intros St fr R0 e s gh vm0 rs0 Fs K Ea a La (qa & ua & k & An & Lk & Kb & Hh & (Hk & Us)).
  pose proof Ea as (Ef & Ev_ & Ers & Le & Rl & Iv & Fc & Hd_ & Kp & Sg & Sl). cbv zeta in Rl, Fc, Hd_, Kp.
  set (n := en x) in *. set (t := firstn n full) in *.
  assert (F : exists m, find_fn (res_prog P) entry = Some m).
  { destruct (find_fn (res_prog P) entry) as [m|] eqn:F; [eauto|]. unfold log_of, urun in Ix. fold Q in Ix. change (res_prog P) with Q in F. rewrite F in Ix. destruct Ix. }
  destruct F as (m & F).
  destruct (RunToTrace.run_walk P entry fuel chs W) as (Va_ & _ & _ & V_ & _). rewrite tr_full in Va_, V_. fold Q full in Va_, V_.
  assert (Mem : tmem t = sm (st full n)).
  { unfold tmem, t, st. rewrite firstn_length_le by exact Le. rewrite firstn_firstn, Nat.min_id. reflexivity. }
  assert (Mrk : marks (books_of t) = mrk_ full n) by reflexivity.
  pose proof (rl_tab Rl) as Tb. pose proof (og_tok (rl_org Rl)) as Otk. pose proof (og_cell (rl_org Rl)) as Ocl.
  (* what a holder of a token is, and a good cell *)
  set (Good := fun q => VarCell x q \/ Other Wr E t gh x q).
  set (Holder := fun i => exists nd k0 y l, usable E gh (sv_of Wr x) nd /\ OriginInv.good E gh nd (Some k0) y /\ OriginGhost.managedv y = Some l /\
                          1 <= k0 <= OriginGhost.gn gh /\ alook (tor_ full) (GhostTraceRel.mk t k0) = Some (TraceSem.OW i)).
  assert (Of : forall q u, look (tmem t) q = Some u -> Good q -> exists nd k0 y l, usable E gh (sv_of Wr x) nd /\ OriginInv.good E gh nd (Some k0) y /\
                          OriginGhost.managedv y = Some l /\ 1 <= k0 <= OriginGhost.gn gh /\ GhostTraceRel.mk t k0 = u).
  { intros q u Lq [VC|(nd & k0 & y & l & U & _ & Gd & M & (k9 & Q9 & Rk & Lk9))].
    2:{ injection Q9 as <-. exists nd, k0, y, l. split; [exact U|]. split; [exact Gd|]. split; [exact M|]. split; [exact Rk|congruence]. }
    destruct VC as (fr9 & e9 & vm9 & v & y & l & c & In_ & Hv & M & Vc & ->).
    exists (Rule.V (HVar fr9 v) 0).
    assert (Ie : In (fr9,e9) (efr x)) by exact (in_combine_l (efr x) (evms x) (fr9,e9) vm9 In_).
    assert (Us9 : usable E gh (sv_of Wr x) (Rule.V (HVar fr9 v) 0)).
    { apply us_base; [|cbn; lia|reflexivity]. right. exists fr9, e9. split; [exact Ie|]. right. exists v. split; [reflexivity|].
      exact (managed_holds _ _ Hv M). }
    assert (Comb : combine (efr x) (evms x) = (fr, e, vm0) :: map (fun F9 => (sfr F9, sen F9, svm F9)) Fs).
    { rewrite Ef, Ev_. cbn [combine]. f_equal. clear. induction Fs as [|a0 l0 IH]; [reflexivity|]. cbn [map combine]. rewrite IH. reflexivity. }
    rewrite Comb in In_. destruct In_ as [In_|In_].
    - injection In_ as Q1 Q2 Q3. rewrite <- Q2 in Hv. rewrite <- Q3 in Vc. destruct (rl_var Rl _ Hv M) as (c' & Vc' & (k0 & Qk & Rk & Lk0)).
      rewrite Vc in Vc'. injection Vc' as <-. pose proof (OriginInv.iv Iv v Hv) as Gd. rewrite Qk, Q1 in Gd.
      exists k0, y, l. split; [exact Us9|]. split; [exact Gd|]. split; [exact M|]. split; [exact Rk|congruence].
    - apply in_map_iff in In_ as (F9 & Q9 & I9). injection Q9 as <- <- <-. rewrite Forall_forall in Sg. destruct (Sg _ I9) as [Sa _].
      destruct (Sa v y c Hv Vc l M) as (k0 & Ik & Gd). destruct (Kp _ _ Ik) as (k9 & Q9 & Rk & Lk9). injection Q9 as <-.
      exists k0, y, l. split; [exact Us9|]. split; [exact Gd|]. split; [exact M|]. split; [exact Rk|congruence]. }
  assert (Hold : forall q u i, look (sm (st full n)) q = Some u -> Good q -> alook (tor_ full) u = Some (TraceSem.OW i) -> Holder i).
  { intros q u i Lq G Tu. rewrite <- Mem in Lq. destruct (Of q u Lq G) as (nd & k0 & y & l & U & Gd & M & Rk & Mkk).
    exists nd, k0, y, l. split; [exact U|]. split; [exact Gd|]. split; [exact M|]. split; [exact Rk|]. rewrite Mkk. exact Tu. }
  assert (Gr : forall q u k0 ds, look (sm (st full n)) q = Some u -> n <= k0 -> k0 < bnd -> R full k0 q u ds -> mlook (mrk_ full n) q = mlook (mrk_ full k0) q ->
     (forall w ds0 i q1, ds = w :: ds0 -> R full k0 q1 w ds0 -> i < n -> alook (tor_ full) w = Some (TraceSem.OW i) -> Holder i) -> Good q).
  { intros q u k0 ds Lq Lk0 Kb0 Rr Mk0 Prev. assert (Lt : look (tmem t) q = Some u) by (rewrite Mem; exact Lq).
    destruct Hd_ as (H & Rp & Hrun & Hc & Hst & Nd0 & Ho).
    assert (Cl : VarCell x q \/ ObjCell s q \/ (Nat.odd (fst q) = true /\ snd q <> [])).
    { destruct (Nat.even (fst q)) eqn:Ev.
      - right. left. pose proof (Fc q u Ev Lt) as In_. apply in_map_iff in In_ as ([q' y] & Eq & In_). cbn [fst] in Eq. subst q'.
        destruct (@rep_managed _ _ _ _ _ Rp (Hc _ In_) Lt) as (l & M). pose proof In_ as In2. apply PlaceLemma.in_cells in In2 as (o&ob&ky&y'&J&Al&K0&Eq).
        injection Eq as -> ->. exists o, ob, ky, y', l. split; [reflexivity|].
        assert (Ob : alook (objt s) o = Some ob).
        { destruct Ho as [N _]. clear - N J. induction (objt s) as [|[a0 z] r IH]; [destruct J|]. cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst.
          cbn [alook]. destruct (Nat.eqb a0 o) eqn:Qa.
          - apply Nat.eqb_eq in Qa. subst a0. destruct J as [J|J]; [injection J as ->; reflexivity|]. exfalso. apply Na. apply (in_map fst _ _ J).
          - destruct J as [J|J]; [injection J as -> ->; rewrite Nat.eqb_refl in Qa; discriminate|]. exact (IH Nr J). }
        split; [exact Ob|]. split; [exact Al|]. split; [|exact M].
        pose proof (proj2 Ho _ _ J) as Nc. clear - Nc K0. induction (cells ob) as [|[a0 z] r IH]; [destruct K0|]. cbn [map fst] in Nc.
        inversion Nc as [|? ? Na Nr]; subst. cbn [plook]. destruct (peq a0 ky) eqn:Qa.
        + apply PlaceLemma.peq_eq in Qa. subst a0. destruct K0 as [K0|K0]; [injection K0 as ->; reflexivity|]. exfalso. apply Na. apply (in_map fst _ _ K0).
        + destruct K0 as [K0|K0]; [injection K0 as -> ->; rewrite (proj2 (PlaceLemma.peq_eq ky ky) eq_refl) in Qa; discriminate|]. exact (IH K0 Nr).
      - assert (Od : Nat.odd (fst q) = true) by (rewrite <- Nat.negb_even, Ev; reflexivity).
        destruct (snd q) as [|a0 p0] eqn:Sq; [|right; right; split; [exact Od|discriminate]].
        left. destruct q as [o p]. cbn [fst snd] in Od, Sq. subst p. pose proof (@LifetimeCoverRun.cover_run _ P entry m fuel chs x W F Ix) as Cv. unfold Cover_at in Cv.
        destruct (@Custody.look_In _ _ _ Lq) as (p9 & M9 & E9). apply TraceProof.pleqb_eq in E9. subst p9.
        change (run_tr (res_prog P) entry fuel chs) with full in Cv. fold n in Cv.
        destruct (Cv _ _ _ M9 Od) as [Nm|(rr & Ir & ->)].
        2:{ rewrite (St rr Ir) in Lt. discriminate Lt. }
        unfold named_cell in Nm. apply existsb_exists in Nm as ([[fr9 e9] vm] & In_ & B). apply existsb_exists in B as ([v c] & Ic & B).
        cbn [fst snd] in B. apply andb_prop in B as [Eo Bd]. apply Nat.eqb_eq in Eo. subst o.
        destruct (alook (ev e9) v) as [y|] eqn:Hv; [|discriminate Bd].
        assert (Fr_ : (forall h, In h (SimInv.h_frame e9 vm) -> In h H) /\ NoDup (map fst vm)).
        { assert (Comb : combine (efr x) (evms x) = (fr, e, vm0) :: map (fun F9 => (sfr F9, sen F9, svm F9)) Fs).
          { rewrite Ef, Ev_. cbn [combine]. f_equal. clear. induction Fs as [|z l0 IH]; [reflexivity|]. cbn [map combine]. rewrite IH. reflexivity. }
          rewrite Comb in In_. destruct In_ as [In_|In_]; [injection In_ as <- <- <-; auto|].
          apply in_map_iff in In_ as (F9 & Q9 & I9). injection Q9 as <- <- <-. rewrite Forall_forall in Hst. exact (Hst _ I9). }
        destruct Fr_ as [Sb Nd].
        assert (Vc : alook vm v = Some c).
        { clear - Nd Ic. induction vm as [|[a0 z] r IH]; [destruct Ic|]. cbn [map fst] in Nd. inversion Nd as [|? ? Na Nr]; subst. cbn [alook].
          destruct (Nat.eqb a0 v) eqn:Qa.
          - apply Nat.eqb_eq in Qa. subst a0. destruct Ic as [Ic|Ic]; [injection Ic as ->; reflexivity|]. exfalso. apply Na. apply (in_map fst _ _ Ic).
          - destruct Ic as [Ic|Ic]; [injection Ic as -> ->; rewrite Nat.eqb_refl in Qa; discriminate|]. exact (IH Ic Nr). }
        destruct (@rep_managed _ _ _ _ _ Rp (Sb _ (frame_holding _ _ _ Hv Vc)) Lt) as (l & Mg).
        exists fr9, e9, vm, v, y, l, c. repeat split; assumption. }
    destruct Cl as [VC|[(o & ob & p & y & l & -> & Ob & Al & Pl & M)|(Od & Sq)]].
    - left. exact VC.
    - (* a cell of a living object: the slot of the origin that stored it *)
      right. apply (@obj_other _ Wr E fr R0 t vm0 rs0 gh e s x o ob p y l Rl Iv Ob Al Pl M).
      destruct (rl_cell Rl _ _ Ob Al Pl M) as (_ & Im & Rj).
      pose proof (Ocl o ob p y l Ob Al Pl M) as Os.
      assert (Ev : Nat.even (fst (oobj o, p)) = true) by (cbn [fst]; unfold oobj; apply Nat.even_spec; exists o; lia).
      rewrite Mrk in Im.
      (* the mark of the cell is the origin of the way by which it is read *)
      assert (Mo : mlook (mrk_ full n) (oobj o, p) = Some (VouchedEvents.porig (tor_ full) (oobj o, p) ds)).
      { assert (Ex : exists w9, mlook (mrk_ full n) (oobj o, p) = Some w9).
        { assert (Some_ : exists w9, GhostTraceRel.image t (OriginGhost.corig gh o p) = Some w9).
          { destruct (OriginGhost.corig gh o p) as [o'|j] eqn:Co; [cbn [GhostTraceRel.image]; eauto|].
            cbn [GhostTraceRel.osound] in Os. destruct Os as [_ Os]. rewrite Os. eauto. }
          destruct Some_ as (w9 & S9). exists w9. exact (eq_trans (eq_sym Im) S9). }
        destruct Ex as (w9 & Ex). destruct (@read_mark full V_ k0 (oobj o, p) u ds Rr Ev) as [Z|Z]; [congruence|]. congruence. }
      destruct (OriginGhost.corig gh o p) as [o'|j] eqn:Co.
      + (* stored by name, or through a reference made by name: the object itself *)
        assert (Qo : o' = o).
        { cbn [GhostTraceRel.image] in Im. apply (fun H0 => eq_trans H0 Mo) in Im. injection Im as Im.
          assert (Z : TraceSem.ON (fst (oobj o, p)) = TraceSem.ON (oobj o') -> o' = o).
          { cbn [fst]. intro Z. injection Z as Z. unfold oobj in Z. lia. }
          destruct ds as [|w ds0]; [cbn [VouchedEvents.porig] in Im; apply Z; congruence|]. cbn [VouchedEvents.porig] in Im.
          destruct (alook (tor_ full) w) as [ow|] eqn:Ow; [|apply Z; congruence]. subst ow.
          assert (Wt : Trace.tok full w = true /\ fst (des full w) = fst (oobj o, p)).
          { destruct Rr as (Lq0 & Kd).
            assert (Es : exists sp p0 q1, eval (st full k0) sp p0 [] = Some (q1, w :: ds0) /\ fst q1 = fst (oobj o, p)).
            { destruct Kd as [(l0 & sp1 & sp2 & _ & _ & Es)|[(src & dst & _ & Es)|(e0 & l0 & pl & _ & _ & Es & Un & _)]].
              - do 3 eexists. split; [exact Es|reflexivity].
              - unfold evl in Es. do 3 eexists. split; [exact Es|reflexivity].
              - unfold evl in Es. do 3 eexists. split; [exact Es|]. unfold isunder, under in Un. destruct (Nat.eqb (fst pl) (fst (oobj o, p))) eqn:Qo; [apply Nat.eqb_eq; exact Qo|discriminate Un]. }
            destruct Es as (sp & p0 & qq & Es & Fqq). destruct (eval_split _ _ _ Es) as (s1 & s2 & p1 & _ & _ & Lw).
            destruct (@Custody.look_In _ _ _ Lw) as (p9 & M9 & _). destruct (NoDangling.mem_old _ _ _ _ M9) as [Lw1 Tw1]. split; [exact Tw1|].
            destruct (NoDangling.eval_obj _ _ _ _ Es) as [(_ & _ & D)|[(u' & r & D & Fq & _)|(_ & [])]]; [discriminate D|]. injection D as <- <-.
            rewrite <- Fqq, Fq. rewrite (@NoDangling.dsm_stable full k0 w Lw1). reflexivity. }
          destruct Wt as [Wt Wd]. pose proof (@on_origin full Va_ w (oobj o') Wt ltac:(congruence)) as Z2. rewrite Wd in Z2. cbn [fst] in Z2.
          unfold oobj in Z2. lia. }
        subst o'. cbn [OriginGhost.alpha_w]. destruct (alook (OriginGhost.ga gh) o) as [nd|] eqn:Ga.
        * destruct (Sl o ob nd Ob Al Ga) as [->|[(_ & Nc)|(f9 & e9 & v9 & In9 & -> & Ev9)]].
          -- apply us_base; [left; reflexivity|cbn; lia|reflexivity].
          -- rewrite (Nc _ _ Pl) in M. discriminate M.
          -- assert (In9' : In (f9,e9) (efr x)) by (rewrite Ef; exact In9).
             destruct (Hn f9 e9 v9 o In9' Ev9) as [Cv9|Nr9].
             ++ apply us_base; [|cbn; lia|reflexivity]. right. exists f9, e9. split; [exact In9'|]. left. cbn [nh Rule.V]. exists v9, o. auto.
             ++ exfalso. apply (Nr9 k0 p u ds Lk0 Kb0 Rr). pose proof (eq_trans Im Mo) as Z9.
                change (Some (TraceSem.ON (oobj o)) = Some (VouchedEvents.porig (tor_ full) (oobj o, p) ds)) in Z9. injection Z9 as Z9. exact (eq_sym Z9).
        * apply us_base; [left; reflexivity|cbn; lia|reflexivity].
      + (* stored through a reference made from [%]: a holder of that origin *)
        cbn [GhostTraceRel.osound] in Os. destruct Os as [Rj2 Os]. cbn [GhostTraceRel.image] in Os, Im. apply (fun H0 => eq_trans H0 Mo) in Im.
        assert (Z : VouchedEvents.porig (tor_ full) (oobj o, p) ds = TraceSem.OW (GhostTraceRel.mk t j)) by congruence.
        destruct ds as [|w ds0]; [cbn [VouchedEvents.porig] in Z; discriminate Z|]. cbn [VouchedEvents.porig] in Z.
        assert (Tw : alook (tor_ full) w = Some (TraceSem.OW (GhostTraceRel.mk t j))).
        { destruct (alook (tor_ full) w) as [ow|]; [congruence|discriminate Z]. }
        assert (Lj : GhostTraceRel.mk t j < n).
        { destruct (@mk_in t j) as [Lm _]; [rewrite (tb_n Tb); exact Rj2|]. unfold t in Lm at 2. rewrite firstn_length_le in Lm by exact Le. exact Lm. }
        destruct (R_prev Rr) as (q1 & R1_).
        destruct (Prev w ds0 (GhostTraceRel.mk t j) q1 eq_refl R1_ Lj Tw) as (nd & k9 & y9 & l9 & U & Gd & M9 & Rk & T9).
        assert (Al_ : OriginInv.al gh k9 = OriginGhost.alpha_w gh (OriginGhost.OW j)).
        { destruct (tb_tok Tb Rk) as (T & Lt9 & En9). unfold OriginInv.al, OriginGhost.torig_of. rewrite Lt9. f_equal.
          destruct (@mk_in t k9) as [Lm9 _]; [rewrite (tb_n Tb); exact Rk|]. unfold t in Lm9 at 2. rewrite firstn_length_le in Lm9 by exact Le.
          assert (Tt : alook (TraceSem.torig (books_of t)) (GhostTraceRel.mk t k9) = Some (TraceSem.OW (GhostTraceRel.mk t j))).
          { change (TraceSem.torig (books_of t)) with (VouchedEvents.tor (firstn n full)). rewrite tor_firstn by (try exact Le; exact Lm9). exact T9. }
          pose proof (e_orig En9) as Eo_. rewrite Tt in Eo_.
          destruct (Otk k9 T Rk Lt9) as [So|[Li _]].
          - destruct (OriginGhost.torig T) as [o9|j9] eqn:To; [cbn [GhostTraceRel.image] in Eo_; discriminate Eo_|].
            cbn [GhostTraceRel.osound] in So. destruct So as [Rj9 So]. rewrite So in Eo_. injection Eo_ as Eo_. f_equal.
            exact (@GhostTraceRel.mk_inj t j9 j ltac:(rewrite (tb_n Tb); exact Rj9) ltac:(rewrite (tb_n Tb); exact Rj2) Eo_).
          - rewrite Eo_ in Li. discriminate Li. }
        assert (Um : OriginGhost.marked (OriginGhost.alpha_w gh (OriginGhost.torig_of gh (Some k9))) = false).
        { change (OriginGhost.marked (OriginInv.al gh k9) = false). rewrite Al_. cbn [OriginGhost.alpha_w].
          destruct (alook (OriginGhost.gl gh) j) as [a9|] eqn:G9; [exact (proj2 (OriginInv.igl Iv _ G9))|reflexivity]. }
        rewrite <- Al_. exact (@us_origin E gh (sv_of Wr x) nd k9 y9 l9 U Gd M9 Um).
    - exfalso. destruct (@Custody.look_In _ _ _ Lq) as (p9 & M9 & E9). apply TraceProof.pleqb_eq in E9. subst p9.
      destruct (@var_paths full V_ n q u M9 Od) as [Z|Z]; [exact (Sq Z)|].
      pose proof (proj1 (proj2 (@LifetimeCoverRun.cover_own _ P entry m fuel chs x W F Ix))) as No. change (run_tr (res_prog P) entry fuel chs) with full in No. fold n in No.
      apply (No (fst q) u Od). rewrite <- Z. destruct q; exact M9. }
  (* the use is a read of a cell *)
  assert (Rd : exists q1 ds, R full k q1 ua ds).
  { destruct Us as [U|[U|(e9 & q0 & N9 & So & L9)]].
    - exact (@R_derefs full k ua U).
    - unfold vuses in U. destruct (nth_error full k) as [e9|] eqn:N9; [|destruct U].
      assert (Go : forall l, (e9 = ERead l \/ (exists d, e9 = ECopy l d) \/ (exists d, e9 = EMove l d)) ->
                In ua (map snd (filter (fun z => isunder (plc (st full k) l) (fst z) && read_as_is (books_at full k) (fst z) (path_orig (books_at full k) l))
                                  (sm (st full k)))) -> exists q1 ds, R full k q1 ua ds).
      { intros l Kd J. apply in_map_iff in J as ([q1 u1] & Eq & J). cbn [snd] in Eq. subst u1. apply filter_In in J as [J B]. cbn [fst] in B.
        apply andb_prop in B as [Un Ra].
        assert (Il : In l (loci full k)). { unfold loci. rewrite N9. destruct Kd as [->|[(d & ->)|(d & ->)]]; left; reflexivity. }
        pose proof (Va_ k l Il) as Ev. destruct (evl (st full k) l) as [[pl ds]|] eqn:Es; [|contradiction].
        assert (Plc : plc (st full k) l = pl) by (unfold plc; rewrite Es; reflexivity). rewrite Plc in Un.
        assert (L1 : look (sm (st full k)) q1 = Some ua). { exact (@uniq_look full k q1 ua J). }
        exists q1, ds. split; [exact L1|]. right. right. exists e9, l, pl. repeat split; assumption. }
      destruct e9; try (destruct U; fail); (eapply Go; [|exact U]); [right; left; eauto|right; right; eauto|left; reflexivity].
    - destruct e9 as [| |src dst|src dst| | | | | |]; try discriminate So; cbn [Custody.source] in So; injection So as <-.
      + assert (Il : In src (loci full k)) by (unfold loci; rewrite N9; left; reflexivity).
        pose proof (Va_ k src Il) as Ev. destruct (evl (st full k) src) as [[ps ds]|] eqn:Es; [|contradiction].
        assert (Plc : plc (st full k) src = ps) by (unfold plc; rewrite Es; reflexivity). rewrite Plc in L9.
        exists ps, ds. split; [exact L9|]. right. left. exists src, dst. split; [left; exact N9|exact Es].
      + assert (Il : In src (loci full k)) by (unfold loci; rewrite N9; left; reflexivity).
        pose proof (Va_ k src Il) as Ev. destruct (evl (st full k) src) as [[ps ds]|] eqn:Es; [|contradiction].
        assert (Plc : plc (st full k) src = ps) by (unfold plc; rewrite Es; reflexivity). rewrite Plc in L9.
        exists ps, ds. split; [exact L9|]. right. left. exists src, dst. split; [right; exact N9|exact Es]. }
  destruct Rd as (q1 & ds & Rr).
  assert (All : Goal full n Good Holder k ua) by (eapply all_reads; try eassumption; exact (@WayStart.ways_from_log _ P entry m fuel chs x W F Ix)). destruct All as [GA _].
  destruct (GA a La An) as (q' & u' & An' & Lq' & G'). exists q', u'. split; [exact An'|]. rewrite <- Mem in Lq'. split; [exact Lq'|exact G']. Qed.

End WithTable.

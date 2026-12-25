(** ObjectEndLog.v -- [ObjectEndHold.H_end] for the dereferences before an event [bnd], from [H_use_s] ([UseCells.H_use]
    asked at settled entries only, for the reads before [bnd]) and one statement about the run, [H_close]. *)
(** [H_close]: an object's end is followed by a log entry
    past the block of the object, if anything is read through after the end; between the end and that entry nothing is read through, except the conversion of a returned reference into a
    variable that the entry names.  The walk fact is [HoldBirth.holds_born].  [H_close] is proved in [ObjectEndRunSide.close_run]; examples in [ObjectEndTest]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require WayStart.
From Staccato Require Import Syntax Sem Rule Wf CallContract UnfoldedFacts Trace TraceSem Custody OriginGhost GhostTraceRel LoggedRun LockstepLog RecordDefs RecordPlaces CustodyAtUse ObjectEnd UseCells ObjectEndHold HoldBirth.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the event [m] reads through nothing, or it makes a reference into a variable cell that the entry [x] names, where it still is *)
Definition Quiet (full:trace) (x:lentry) (m:nat) : Prop :=
  derefs full m = [] \/
  (exists c src b q, nth_error full m = Some (EMake (vobj c, []) src b) /\ VarCell x q /\ look (tmem (firstn (en x) full)) q = Some m).

(** no result slot of the entry is filled: a reference on its way out of a callee has arrived *)
Definition settled (t:trace) (x:lentry) : Prop := forall rs, In rs (esl x) -> look (tmem t) (vobj rs, []) = None.
Definition H_use_s (P:prog) (entry fuel:nat) (chs:list nat) (bnd:nat) : Prop :=
  let Q := res_prog P in let E := OriginGhost.body_edges Q entry fuel in let full := full_tr Q entry fuel chs in
  forall x, In x (log_of Q entry fuel chs) -> settled (firstn (en x) full) x -> forall fr R e s gh vm0 rs0 Fs K,
    Entry_at E full x fr R e s gh vm0 rs0 Fs K -> let t := firstn (en x) full in
    forall a, a < en x -> (exists q u k, anc full a u /\ en x <= k /\ k < bnd /\ held full (en x) q u /\ reads full k q u) ->
    exists q u, anc full a u /\ look (tmem t) q = Some u /\ (VarCell x q \/ Other (run_facts Q entry fuel) E t gh x q).
Definition H_close (P:prog) (entry fuel:nat) (chs:list nat) (w:facts) : Prop :=
  let Q := res_prog P in let full := full_tr Q entry fuel chs in let L := log_of Q entry fuel chs in let sn := snum_prog Q in
  (forall i r dst src b, nth_error full r = Some (EMake dst src b) -> Trace.names (snd src) = true ->
     nth_error full i = Some (EEnd (fst src)) -> exists id, fst src = oobj id /\ 2 + sn < id /\ r < i) /\
  (forall i id, nth_error full i = Some (EEnd (oobj id)) -> 2 + sn < id ->
     (* something is read through after the end: else the reference may still lie in the result slot of the root when the run is over *)
     (exists j, i < j /\ derefs full j <> []) ->
     exists x1, In x1 L /\ i < en x1 /\ settled (firstn (en x1) full) x1 /\ (forall m, i < m < en x1 -> Quiet full x1 m) /\
       (forall x0 f e v bo so, In x0 L -> In (f,e) (efr x0) -> Sem.alook (eo e) v = Some id -> obj_at w f v bo so ->
          be (blook w bo) < epos x1 /\ ~ In (stay_mark (bo,so)) (falt w))).

Lemma fields_no_star : forall sp, Trace.names sp = true -> ~ In Rule.star (map tstep sp).
Proof. intros sp N I. apply in_map_iff in I as (s & E & I). unfold Trace.names in N. apply negb_true_iff in N.
  destruct s as [n|].
  - cbn in E. unfold Rule.pstep, Rule.star in E. destruct (is_elf n); discriminate E.
  - assert (existsb is_dr sp = true) by (apply existsb_exists; exists Dr; split; [exact I|reflexivity]). congruence. Qed.

Lemma oobj_inj : forall a b, oobj a = oobj b -> a = b.
Proof. unfold oobj. intros. lia. Qed.
Lemma vobj_oobj : forall a b, vobj a <> oobj b.
Proof. unfold vobj, oobj. intros. lia. Qed.

Theorem end_from_close : forall P entry m fuel chs bnd,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let w := facts_u (res_prog P) no_dtor fuel m in
  H_close P entry fuel chs w -> H_use_s P entry fuel chs bnd -> H_end P entry fuel chs bnd w.
Proof.
  intros P entry m fuel chs bnd W F w [Hn Hc] Hu. unfold H_end. cbv zeta.
  set (Q := res_prog P) in *. set (full := full_tr Q entry fuel chs) in *. set (L := log_of Q entry fuel chs) in *.
  intros i j t o r dst src b Ne Lij Jb Lj Dr An Nm Fo Nr.
  assert (Sr : Trace.names (snd src) = true /\ fst src = o).
  { destruct Nm as (l0 & Lc & N & E). unfold lc in Lc. rewrite Nr in Lc. injection Lc as <-. split; [exact N|congruence]. }
  destruct Sr as [Ns So]. rewrite <- So in Ne.
  destruct (Hn i r dst src b Nr Ns Ne) as (id & Ei & Big & Lri). rewrite Ei in Ne.
  assert (Later : exists j0, i < j0 /\ derefs full j0 <> []).
  { exists j. split; [exact Lij|]. intro E0. rewrite E0 in Dr. destruct Dr. }
  destruct (Hc i id Ne Big Later) as (x1 & I1 & Lt1 & St & Qt & Past).
  split; [exists x1; split; [exact I1|lia]|].
  intros x0 F0.
  assert (Ev : Nat.even (fst src) = true). { rewrite Ei. unfold oobj. apply Nat.even_spec. exists id. lia. }
  split.
  { apply andb_true_iff. split.
    - unfold needs_hold. apply orb_true_iff. right. rewrite Ev. cbn [andb]. apply negb_true_iff, Nat.eqb_neq. rewrite Ei. unfold oobj. lia.
    - unfold rooted. rewrite Ev. reflexivity. }
  intros h (Ih & _ & Lc_ & _ & _ & _ & _).
  (* the base of the hold is the object *)
  unfold loc_is in Lc_. apply andb_prop in Lc_ as [Pa Bs]. apply nl_eqb_eq in Pa.
  assert (Ob : exists f v e, hbase h = BObj f v /\ In (f,e) (efr x0) /\ Sem.alook (eo e) v = Some id).
  { destruct (hbase h) as [|f v|f v].
    - exfalso. apply andb_prop in Bs as [_ Le]. apply Nat.leb_le in Le. rewrite Ei in Le. unfold oobj in Le. lia.
    - exfalso. apply existsb_exists in Bs as (z & _ & B). apply andb_prop in B as [_ B].
      destruct (Sem.alook (snd z) v) as [c|]; [|discriminate B].
      apply Nat.eqb_eq in B. rewrite Ei in B. symmetry in B. exact (vobj_oobj _ _ B).
    - apply existsb_exists in Bs as ([f' e] & I & B). cbn [fst snd] in B. apply andb_prop in B as [Ef B]. apply Nat.eqb_eq in Ef. subst f'.
      destruct (Sem.alook (eo e) v) as [id'|] eqn:E; [|discriminate B]. apply Nat.eqb_eq in B. rewrite Ei in B. apply oobj_inj in B. subst id'.
      exists f, v, e. auto. }
  destruct Ob as (f & v & e & Hb & Ie & Hv).
  destruct (@holds_born _ P entry m fuel W F h f v Ih Hb) as (bo & so & Bo & Cv). fold Q w in Cv.
  assert (I0 : In x0 L). { destruct F0 as (L1 & L2 & -> & _). apply in_or_app. right. left. reflexivity. }
  exists x1, bo, so. split; [exact I1|]. split; [lia|]. split; [exact Bo|]. split.
  { rewrite <- Pa. apply fields_no_star, Ns. }
  split; [exact (proj2 (Past x0 f e v bo so I0 Ie Hv Cv))|].
  split; [exact (proj1 (Past x0 f e v bo so I0 Ie Hv Cv))|].
  (* a usable holder at x1 *)
  intros fr R e1 s gh vm0 rs0 Fs K Ea tx.
  destruct (le_lt_dec (en x1) j) as [Le|Gt].
  - unfold derefs in Dr. apply in_flat_map in Dr as (loc_ & Il & Dr).
    assert (Dr' : In t (derefs full j)) by (unfold derefs; apply in_flat_map; exists loc_; split; assumption).
    destruct (derefs_reads _ _ _ Dr') as (qj & Rj).
    destruct (@custody_use full (reads full) (fun _ _ _ H => H) (fun _ _ _ H => proj1 H) r (en x1) (@WayStart.ways_from_log _ P entry m fuel chs x1 W F I1) j qj t An Rj ltac:(lia) Le) as (q1 & u1 & k1 & A1 & K1 & Kj & H1 & R1).
    assert (Kb : k1 < bnd) by lia.
    exact (Hu x1 I1 St fr R e1 s gh vm0 rs0 Fs K Ea r ltac:(lia) (ex_intro _ q1 (ex_intro _ u1 (ex_intro _ k1 (conj A1 (conj K1 (conj Kb (conj H1 R1)))))))).
  - destruct (Qt j (conj Lij Gt)) as [Nd|(d2 & s2 & b2 & q & Nj & Vc & Lk)].
    { rewrite Nd in Dr. destruct Dr. }
    exists q, j. split; [|split; [exact Lk|left; exact Vc]].
    assert (Via : In t (via full j)).
    { unfold derefs, loci in Dr. rewrite Nj in Dr. cbn [main_accs map fst flat_map] in Dr. unfold via, lc. rewrite Nj.
      apply in_app_or in Dr as [Dr|Dr]; [exact Dr|].
      exfalso. exact Dr. }
    exact (@anc_via full r j t (in_or_app _ _ _ (or_introl Via)) An).
Qed.
End WithTable.

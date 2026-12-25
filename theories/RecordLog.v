(** RecordLog.v -- bridge A: the justified log as an invariant of the run ([LI]), and the agreement of [sig] with a segment of the node stream. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Sem.
From Staccato Require Import Syntax Rule Trace TraceSem LoggedRun RecordStatement RecordLeaf RecordSteps GhostTraceRel Temporaries.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma ntok_app : forall a b, ntok (a ++ b) = ntok a + ntok b.
Proof. intros. unfold ntok. rewrite filter_app, length_app. reflexivity. Qed.
(** the makings so far *)
Definition nt (g:ghost) : nat := ntok (rev (evs g)).
Lemma tr_adds : forall g g' l, adds g g' l -> rev (evs g') = rev (evs g) ++ l.
Proof. intros g g' l A. rewrite A, rev_app_distr, rev_involutive. reflexivity. Qed.
Lemma nt_adds : forall g g' l, adds g g' l -> nt g' = nt g + ntok l.
Proof. intros g g' l A. unfold nt. rewrite (tr_adds A). apply ntok_app. Qed.
Lemma nt_way : forall g g' l, adds g g' l -> nt g' = nt g + way_toks g g'.
Proof. intros g g' l A. rewrite (nt_adds A), (way_toks_eq 0 A). reflexivity. Qed.
Definition grows (g g':ghost) : Prop := exists l, adds g g' l.
Lemma grows_refl : forall g, grows g g. Proof. intro g. exists []. apply adds_refl. Qed.
Lemma grows_trans : forall a b c, grows a b -> grows b c -> grows a c.
Proof. intros a b c [x X] [y Y]. exists (x ++ y). exact (adds_trans X Y). Qed.
Lemma grows_emit : forall g l, grows g (emit g l). Proof. intros. exists l. apply adds_emit. Qed.

Definition vks (g:ghost) : list (list (nat*nat)) := map (fun x => f_vm (snd x)) (stk (bks g)).
Definition last_en (L:ulog) : nat := match L with [] => 0 | x :: _ => en x end.
(** no write that asks for a record; a segment with one starts at an entry of the same position ([H_pre]) *)
Definition cold (vms:list (list (nat*nat))) (e:event) : Prop := forall a, In a (accs_e e) -> asks vms a = false.
Definition hdpos (tr:trace) (L:ulog) (q:nat) : Prop :=
  exists y r, L = y :: r /\ epos y = q /\ (forall rs, In rs (esl y) -> look (tmem (firstn (en y) tr)) (vobj rs, []) = None).
Lemma hdpos_app : forall tr l L q, (forall y r, L = y :: r -> en y <= length tr) -> hdpos tr L q -> hdpos (tr ++ l) L q.
Proof. intros tr l L q Le (y & r & E & P & S). exists y, r. split; [exact E|]. split; [exact P|]. intros rs I.
  rewrite firstn_app. replace (en y - length tr) with 0 by (pose proof (Le y r E); lia). cbn [firstn]. rewrite app_nil_r. exact (S rs I). Qed.
(** at an entry whose frame goes on, no result slot is filled *)
Definition Stl (tr:trace) (x:lentry) : Prop := forall fr e K, efr x = (fr,e) :: K -> Sem.ewhy e = None ->
  forall rs, In rs (esl x) -> look (tmem (firstn (en x) tr)) (vobj rs, []) = None.
Lemma stl_app : forall tr l x, en x <= length tr -> Stl tr x -> Stl (tr ++ l) x.
Proof. intros tr l x Le H fr e K E W rs I. rewrite firstn_app. replace (en x - length tr) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact (H fr e K E W rs I). Qed.
Lemma silent_cold : forall vms e, silent e -> cold vms e.
Proof. intros vms e [S _] a I. unfold asks. rewrite (S a I). reflexivity. Qed.

(* ---------- the gcells of the temporaries (Temporaries.v) ---------- *)
Definition cv (vms:list (list (nat*nat))) : list nat := flat_map (map snd) vms.
Definition gcells (g:ghost) : list nat := cv (vm g :: vks g).
Definition hdv (L:ulog) : list nat := match L with [] => [] | y :: _ => cv (evms y) end.
(** a segment: [V'] the names' gcells at the entry before, [V] at the entry after; the gcells of the segment are numbered in [m, n1) *)
Definition SEG (V' V:list nat) (m n1:nat) (tr0 l:list event) : Prop :=
  (forall e c, In e l -> hotc e c \/ mkc e c -> c < n1 /\ (In c V \/ m <= c \/ (forall e0, In e0 tr0 -> ~ mkc e0 c))) /\
  NM V l /\ (forall c, In c V -> c < n1) /\ (forall c, In c V -> In c V' \/ m <= c).
Fixpoint tlk (tr:trace) (L:ulog) (n:nat) : Prop :=
  match L with
  | [] => True
  | x :: r => exists m n1 n', tlk tr r n' /\ n' <= m /\ m <= n1 /\ n1 <= n /\
      SEG (hdv r) (cv (evms x)) m n1 (firstn (last_en r) tr) (firstn (en x - last_en r) (skipn (last_en r) tr))
  end.
(** the gcells of the ghost [g'] are those of [g] or new ones *)
Definition cstep (g g':ghost) : Prop := nv g <= nv g' /\ (forall c, In c (gcells g') -> c < nv g' /\ (In c (gcells g) \/ nv g <= c)).
Definition TP (g g':ghost) (l:list event) : Prop :=
  cstep g g' /\
  (forall e c, In e l -> hotc e c \/ mkc e c -> c < nv g' /\ (In c (gcells g') \/ nv g <= c \/ (forall e0, In e0 (rev (evs g)) -> ~ mkc e0 c))) /\
  NM (gcells g') l.
Lemma silent_nohot : forall e c, silent e -> ~ (hotc e c \/ mkc e c).
Proof. intros e c [S N] [(a & I & W & _)|(d & s & b & E & _)]; [rewrite (S a I) in W; discriminate W|exact (N d s b E)]. Qed.

Section A.
  Variables (W:facts) (sn:nat) (sig:nat -> node).
  Let lit := 2 * (2 + sn).

  (** [RecordStatement.A_log] on the log as it is built (last first) *)
  Fixpoint chain (tr:trace) (L:ulog) : Prop :=
    match L with
    | [] => True
    | x :: r => length (efr x) = length (evms x) /\ last_en r <= en x /\ en x <= length tr /\
        Just W lit sn (epos x) (efr x) (evms x) sig (ntok (firstn (last_en r) tr)) 0 (firstn (en x - last_en r) (skipn (last_en r) tr)) /\
        (Forall (cold (evms x)) (firstn (en x - last_en r) (skipn (last_en r) tr)) \/ hdpos tr r (epos x)) /\
        (exists n, tlk tr (x :: r) n) /\
        ((elap x <> None -> hdpos tr (x :: r) (epos x)) /\ Stl tr x) /\
        chain tr r
    end.
  Lemma chain_le : forall tr L, chain tr L -> last_en L <= length tr.
  Proof. intros tr [|x r] H; [apply Nat.le_0_l|]. exact (proj1 (proj2 (proj2 H))). Qed.
  Lemma tlk_app : forall l tr L n, chain tr L -> tlk tr L n -> tlk (tr ++ l) L n.
  Proof. intros l tr. induction L as [|x r IH]; intros n C T; [exact I|]. destruct T as (m & n1 & n' & T & A & B & D & Sg).
    cbn [chain] in C. destruct C as (_ & Le & Lx & _ & _ & _ & _ & C). exists m, n1, n'. split; [exact (IH _ C T)|].
    split; [exact A|]. split; [exact B|]. split; [exact D|]. pose proof (chain_le _ _ C) as Lr.
    assert (E1 : firstn (last_en r) (tr ++ l) = firstn (last_en r) tr).
    { rewrite firstn_app. replace (last_en r - length tr) with 0 by lia. cbn [firstn]. apply app_nil_r. }
    assert (E2 : firstn (en x - last_en r) (skipn (last_en r) (tr ++ l)) = firstn (en x - last_en r) (skipn (last_en r) tr)).
    { rewrite skipn_app, firstn_app, length_skipn. replace (last_en r - length tr) with 0 by lia.
      replace (en x - last_en r - (length tr - last_en r)) with 0 by lia. cbn [firstn skipn]. apply app_nil_r. }
    rewrite E1, E2. exact Sg. Qed.
  Lemma chain_app : forall l tr L, chain tr L -> chain (tr ++ l) L.
  Proof. intros l tr. induction L as [|x r IH]; [auto|]. intros Hc. pose proof Hc as Hc'. cbn [chain] in Hc.
    destruct Hc as (A0 & B0 & C0 & J & P & (nx & Tx) & Lp & H). cbn [chain].
    pose proof (@tlk_app l tr (x :: r) _ Hc' Tx) as Tx'.
    assert (P' : Forall (cold (evms x)) (firstn (en x - last_en r) (skipn (last_en r) tr)) \/ hdpos (tr ++ l) r (epos x)).
    { destruct P as [P|P]; [left; exact P|right]. apply hdpos_app; [|exact P]. intros y r0 ->. exact (proj1 (proj2 (proj2 H))). }
    assert (E : firstn (en x - last_en r) (skipn (last_en r) (tr ++ l)) = firstn (en x - last_en r) (skipn (last_en r) tr)).
    { pose proof (chain_le _ _ H). rewrite skipn_app, firstn_app, length_skipn.
      replace (last_en r - length tr) with 0 by lia. replace (en x - last_en r - (length tr - last_en r)) with 0 by lia.
      cbn [firstn skipn]. rewrite app_nil_r. reflexivity. }
    rewrite E. split; [exact A0|]. split; [exact B0|]. split; [rewrite length_app; lia|]. split; [|split; [exact P'|split; [exists nx; exact Tx'|split; [|exact (IH H)]]]].
    2:{ destruct Lp as [Lp Se]. split; [|exact (stl_app l C0 Se)]. intro N. apply hdpos_app; [|exact (Lp N)]. intros y r0 Q. injection Q as <- _. exact C0. }
    pose proof (chain_le _ _ H). rewrite firstn_app. replace (last_en r - length tr) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact J. Qed.
  Lemma chain_grows : forall g g' L, grows g g' -> chain (rev (evs g)) L -> chain (rev (evs g')) L.
  Proof. intros g g' L [l A] H. rewrite (tr_adds A). apply chain_app, H. Qed.

  Definition pend (g:ghost) (L:ulog) : list event := skipn (last_en L) (rev (evs g)).
  Lemma pend_adds : forall g g' l L, chain (rev (evs g)) L -> adds g g' l -> pend g' L = pend g L ++ l.
  Proof. intros g g' l L H A. unfold pend. rewrite (tr_adds A), skipn_app. pose proof (chain_le _ _ H).
    replace (last_en L - length (rev (evs g))) with 0 by lia. reflexivity. Qed.

  (** a new entry: the events since the last one are [pend], then [l] *)
  Lemma chain_note : forall g g' l L q lap fs, chain (rev (evs g)) L -> adds g g' l ->
    length fs = S (length (stk (bks g'))) ->
    Just W lit sn q fs (vm g' :: vks g') sig (ntok (firstn (last_en L) (rev (evs g)))) 0 (pend g L ++ l) ->
    (Forall (cold (vm g' :: vks g')) (pend g L ++ l) \/ hdpos (rev (evs g)) L q) ->
    (exists n, tlk (rev (evs g')) (note g' q lap fs L) n) ->
    (lap <> None -> hdpos (rev (evs g')) (note g' q lap fs L) q) -> Stl (rev (evs g')) (mkE (length (evs g')) q lap fs (vm g' :: vks g') (rslot g' :: map (fun x => f_rslot (snd x)) (stk (bks g')))) ->
    chain (rev (evs g')) (note g' q lap fs L).
  Proof. intros g g' l L q lap fs H A Ln J Pc Tk Lp Se. unfold note. cbn [chain en efr evms epos].
    pose proof (chain_le _ _ H) as Le. pose proof (tr_adds A) as T.
    assert (Lg : length (evs g') = length (rev (evs g)) + length l).
    { rewrite <- (length_rev (evs g')), T, length_app. reflexivity. }
    split; [cbn [length]; rewrite length_map; exact Ln|]. split; [lia|]. split; [rewrite length_rev; lia|].
      assert (E : firstn (length (evs g') - last_en L) (skipn (last_en L) (rev (evs g) ++ l)) = pend g L ++ l).
      { rewrite skipn_app. replace (last_en L - length (rev (evs g))) with 0 by lia. cbn [skipn].
        fold (pend g L). apply firstn_all2. rewrite length_app. unfold pend. rewrite length_skipn. lia. }
      fold (vks g'). rewrite T, E.
      replace (firstn (last_en L) (rev (evs g) ++ l)) with (firstn (last_en L) (rev (evs g))).
      2:{ rewrite firstn_app. replace (last_en L - length (rev (evs g))) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
      split; [exact J|]. split; [|split; [|split; [|apply chain_app, H]]].
      3:{ split; [intro N; specialize (Lp N); unfold note in Lp; rewrite T in Lp; exact Lp|rewrite T in Se; exact Se]. }
      2:{ destruct Tk as (n & Tk). exists n. unfold note in Tk. rewrite T in Tk. exact Tk. }
      destruct Pc as [C|C]; [left; exact C|right].
      apply hdpos_app; [|exact C]. intros y r ->. exact (proj1 (proj2 (proj2 H))). Qed.
  Lemma last_note : forall g q lap fs L, pend g (note g q lap fs L) = [].
  Proof. intros. unfold pend, note. cbn [last_en en]. rewrite <- (length_rev (evs g)). apply skipn_all. Qed.

  (** the invariant of the log at a statement boundary *)
  Definition LI (g:ghost) (L:ulog) : Prop := chain (rev (evs g)) L /\ Forall silent (pend g L) /\
    exists n, tlk (rev (evs g)) L n /\ n <= nv g /\ (forall c, In c (gcells g) -> c < nv g /\ (In c (hdv L) \/ n <= c)).
  Lemma LI_silent : forall g g' l L, LI g L -> adds g g' l -> Forall silent l -> cstep g g' -> LI g' L.
  Proof. intros g g' l L (H & S & n & T & Nn & C) A F [Nv Cs]. split; [exact (chain_grows L (ex_intro _ l A) H)|].
    split; [rewrite (@pend_adds g g' l L H A); apply Forall_app; split; assumption|].
    exists n. split; [rewrite (tr_adds A); apply tlk_app; assumption|]. split; [lia|].
    intros c I0. destruct (Cs c I0) as [Lt [Io|Ge]]; (split; [exact Lt|]); [exact (proj2 (C c Io))|right; lia]. Qed.
  Lemma LI_same : forall g g' L, evs g' = evs g -> cstep g g' -> LI g L -> LI g' L.
  Proof. intros g g' L E Cs H. exact (LI_silent (l:=[]) H E (Forall_nil _) Cs). Qed.
  (** the silent events before a statement do not disturb its justification *)
  Lemma pend_just : forall g L q fs vms l k lo, chain (rev (evs g)) L -> Forall silent (pend g L) -> k = nt g ->
    Just W lit sn q fs vms sig k lo l -> Just W lit sn q fs vms sig (ntok (firstn (last_en L) (rev (evs g)))) lo (pend g L ++ l).
  Proof. intros g L q fs vms l k lo H S -> J. apply silent_just; [exact S|].
    replace (ntok (firstn (last_en L) (rev (evs g))) + ntok (pend g L)) with (nt g); [exact J|].
    unfold nt, pend. rewrite <- ntok_app, firstn_skipn. reflexivity. Qed.
  Lemma LI_note : forall g g' L q fs, LI g L -> length fs = S (length (stk (bks g'))) ->
    Jd W lit sn q fs (vm g' :: vks g') sig g g' (nt g) ->
    (forall l, adds g g' l -> Forall (cold (vm g' :: vks g')) l \/ hdpos (rev (evs g)) L q) ->
    (forall l, adds g g' l -> TP g g' l) -> Stl (rev (evs g')) (mkE (length (evs g')) q None fs (vm g' :: vks g') (rslot g' :: map (fun x => f_rslot (snd x)) (stk (bks g')))) -> LI g' (note g' q None fs L).
  Proof. intros g g' L q fs (H & S & n & T & Nn & C) Ln (l & A & J) Pc Tp Se.
    destruct (Tp l A) as ((Nv & Cs) & Ec & Nm).
    assert (Tk : tlk (rev (evs g')) (note g' q None fs L) (nv g')).
    { unfold note. cbn [tlk en evms]. exists n, (nv g'), n. pose proof (chain_le _ _ H) as Le.
      split; [rewrite (tr_adds A); apply tlk_app; assumption|]. split; [apply le_n|]. split; [lia|]. split; [apply le_n|].
      assert (E1 : firstn (last_en L) (rev (evs g')) = firstn (last_en L) (rev (evs g))).
      { rewrite (tr_adds A), firstn_app. replace (last_en L - length (rev (evs g))) with 0 by lia. cbn [firstn]. apply app_nil_r. }
      assert (E2 : firstn (length (evs g') - last_en L) (skipn (last_en L) (rev (evs g'))) = pend g L ++ l).
      { rewrite (tr_adds A), skipn_app. replace (last_en L - length (rev (evs g))) with 0 by lia. cbn [skipn]. fold (pend g L).
        apply firstn_all2. assert (Lg : length (evs g') = length (rev (evs g)) + length l) by (rewrite <- (length_rev (evs g')), (tr_adds A), length_app; reflexivity).
        rewrite length_app. unfold pend. rewrite length_skipn. lia. }
      rewrite E1, E2. change (cv (vm g' :: map (fun x => f_vm (snd x)) (stk (bks g')))) with (gcells g'). split; [|split; [|split]].
      - intros e c Ie X. apply in_app_or in Ie as [Ie|Ie].
        + rewrite Forall_forall in S. destruct (@silent_nohot e c (S e Ie) X).
        + destruct (Ec e c Ie X) as [Lt [Iv|[Ge|Nk]]]; (split; [exact Lt|]); [left; exact Iv|right; left; lia|right; right].
          intros e0 I0. apply Nk. rewrite <- (firstn_skipn (last_en L) (rev (evs g))). apply in_or_app. left. exact I0.
      - apply NM_app; [|exact Nm]. intros e c Ie Mk. rewrite Forall_forall in S. exact (@silent_nohot e c (S e Ie) (or_intror Mk)).
      - intros c I0. exact (proj1 (Cs c I0)).
      - intros c I0. destruct (Cs c I0) as [_ [Io|Ge]]; [|right; lia]. destruct (proj2 (C c Io)) as [Hd|Ge]; [left; exact Hd|right; exact Ge]. }
    split; [|split].
    - eapply chain_note; [exact H|exact A|exact Ln| | |exists (nv g'); exact Tk| |exact Se].
      + eapply pend_just; [exact H|exact S|reflexivity|exact J].
      + destruct (Pc l A) as [Cd|Cd]; [left|right; exact Cd]. apply Forall_app. split; [|exact Cd].
        eapply Forall_impl; [|exact S]. intros e. apply silent_cold.
      + intro N. exfalso. apply N. reflexivity.
    - rewrite last_note. constructor.
    - exists (nv g'). split; [exact Tk|]. split; [apply le_n|]. intros c I0.
      split; [exact (proj1 (Cs c I0))|left; exact I0]. Qed.
  (** an entry right after silent events *)
  Lemma LI_note0 : forall g L q fs, LI g L -> length fs = S (length (stk (bks g))) -> Stl (rev (evs g)) (mkE (length (evs g)) q None fs (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))) -> LI g (note g q None fs L).
  Proof. intros g L q fs H Ln Se.
    assert (E0 : forall l, adds g g l -> l = []).
    { intros l A. unfold adds in A. apply (f_equal (@length event)) in A. rewrite length_app, length_rev in A. destruct l; [reflexivity|cbn in A; lia]. }
    apply LI_note with (g := g); [exact H|exact Ln| | | |exact Se].
    - exists []. split; [apply adds_refl|exact I].
    - intros l A. left. rewrite (E0 l A). constructor.
    - intros l A. rewrite (E0 l A). split; [|split].
      + split; [apply le_n|]. intros c I0. destruct H as (_ & _ & n & _ & _ & C). split; [exact (proj1 (C c I0))|left; exact I0].
      + intros e c [].
      + intros l1 e1 l2 e2 l3 c E. destruct l1; discriminate E. Qed.

  (** the first entry of a new lap: its result cells are empty *)
  Lemma LI_lap : forall g L q lap fs, LI g L -> length fs = S (length (stk (bks g))) -> hdpos (rev (evs g)) (note g q lap fs L) q ->
    LI g (note g q lap fs L).
  Proof. intros g L q lap fs H Ln Se. assert (Se' : Stl (rev (evs g)) (mkE (length (evs g)) q None fs (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g))))).
    { intros fr0 e0 K0 _ _. destruct Se as (y0 & r0 & E0 & _ & S0). injection E0 as <- _. exact S0. }
    destruct (@LI_note0 g L q fs H Ln Se') as (Ch & S & T). unfold note in Ch, S, T, Se |- *.
    split; [|split; [exact S|exact T]]. cbn [chain elap en efr evms epos] in Ch |- *.
    destruct Ch as (A1 & A2 & A3 & J & P & Tk & _ & C).
    split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact J|]. split; [exact P|]. split; [exact Tk|]. split; [split; [intros _; exact Se|exact Se']|exact C]. Qed.

  (* ---------- from the chain to [A_log] ---------- *)
  Fixpoint lasten (n0:nat) (L:list lentry) : nat := match L with [] => n0 | x :: r => lasten (en x) r end.
  Lemma A_log_app : forall tr a b n0, A_log W lit sn sig tr n0 a -> A_log W lit sn sig tr (lasten n0 a) b -> A_log W lit sn sig tr n0 (a ++ b).
  Proof. intros tr a b. induction a as [|x a IH]; intros n0 A B; [exact B|]. cbn [app A_log lasten] in *. cbv zeta in *.
    destruct A as (A1 & A2 & A3). split; [exact A1|]. split; [exact A2|]. apply IH; assumption. Qed.
  Lemma lasten_snoc : forall a x n0, lasten n0 (a ++ [x]) = en x.
  Proof. induction a as [|y a IH]; intros; [reflexivity|]. cbn [app lasten]. apply IH. Qed.
  Lemma chain_A_log : forall tr L, chain tr L -> A_log W lit sn sig tr 0 (rev L) /\ lasten 0 (rev L) = last_en L.
  Proof. intros tr. induction L as [|x r IH]; intro H; [split; [exact I|reflexivity]|].
    destruct H as (A1 & A2 & A3 & J & _ & _ & _ & H). destruct (IH H) as [B1 B2]. cbn [rev last_en]. split; [|apply lasten_snoc].
    apply A_log_app; [exact B1|]. rewrite B2. cbn [A_log]. cbv zeta. split; [exact A1|]. split; [exact J|exact I]. Qed.

  (* ---------- the node stream ---------- *)
  Definition agr (k:nat) (ns:list node) : Prop := forall i, i < length ns -> sig (k + i) = nth i ns (V HStat 2).
  Lemma agr_app : forall k a b, agr k (a ++ b) -> agr k a /\ agr (k + length a) b.
  Proof. intros k a b H. split; intros i Hi.
    - rewrite (H i) by (rewrite length_app; lia). apply app_nth1, Hi.
    - replace (k + length a + i) with (k + (length a + i)) by lia. rewrite (H (length a + i)) by (rewrite length_app; lia).
      rewrite app_nth2 by lia. f_equal. lia. Qed.
  Lemma agr_rep : forall k n m i, agr k (repeat n m) -> k <= i < k + m -> sig i = n.
  Proof. intros k n m i H L. replace i with (k + (i - k)) by lia. rewrite H by (rewrite repeat_length; lia).
    assert (R : forall m j, j < m -> nth j (repeat n m) (V HStat 2) = n).
    { induction m0 as [|m0 IHm]; intros j Hj; [lia|]. destruct j; [reflexivity|]. cbn [repeat nth]. apply IHm. lia. }
    apply R. lia. Qed.
End A.
End WithTable.

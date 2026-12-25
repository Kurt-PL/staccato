(** VouchedEvents.v -- [Hvouch] from a property of each event ([Vouched]): whenever a locus of the event dereferences a token that it
    reads from a cell of an object, the mark of the cell is the origin of the way so far.  Origins and marks are functions of the trace ([obk]:
    the books of [TraceSem] along it).  Part 1: [Vouched] and [T1] give [Hvouch], on traces alone.  Part 2: the events of a run are vouched: a load
    leaves the way so far as it was, or the statement goes on from an object of its own ([TraceSem.tload]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceProof TraceSem SimInv CoreInv PlaceLemma TypedTrace.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- origins and marks of a trace ---------- *)
Definition obk (tr:trace) : TraceSem.books := fold_left book tr b0.
Definition tor (tr:trace) : list (nat*origin) := torig (obk tr).
Definition mrk (tr:trace) : list (Trace.place * origin) := marks (obk tr).
(** the origin of the way to the place [p], the tokens [ds] read on it *)
Definition porig (T:list (nat*origin)) (p:Trace.place) (ds:list nat) : origin :=
  match ds with u::_ => match alook T u with Some o => o | None => ON (fst p) end | [] => ON (fst p) end.

Lemma obk_snoc : forall tr e, obk (tr ++ [e]) = book (obk tr) e.
Proof. intros. unfold obk. rewrite fold_left_app. reflexivity. Qed.
Lemma obk_st : forall tr, tst (obk tr) = now tr /\ tn (obk tr) = length tr.
Proof. intros tr. exact (books_fold tr b0 [] eq_refl eq_refl). Qed.
Lemma tor_snoc : forall tr e, tor (tr ++ [e]) = tor tr \/ exists o, tor (tr ++ [e]) = (length tr, o) :: tor tr.
Proof. intros tr e. unfold tor. rewrite obk_snoc. destruct (obk_st tr) as [_ N]. unfold book. destruct e; cbn [torig]; rewrite ?N; eauto. Qed.
Lemma tor_old : forall l tr t, t < length tr -> alook (tor (tr ++ l)) t = alook (tor tr) t.
Proof. induction l as [|e l IH]; intros tr t L; [rewrite app_nil_r; reflexivity|]. change (e::l) with ([e] ++ l). rewrite app_assoc.
  rewrite IH by (rewrite snoc_len; lia). destruct (tor_snoc tr e) as [->|[o ->]]; [reflexivity|]. cbn [alook].
  rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity. Qed.
Lemma porig_old : forall l tr p ds, (forall u, In u ds -> u < length tr) -> porig (tor (tr ++ l)) p ds = porig (tor tr) p ds.
Proof. intros l tr p [|u r] L; [reflexivity|]. cbn [porig]. rewrite tor_old by (apply L; left; reflexivity). reflexivity. Qed.

(* ---------- the ways of a locus ---------- *)
(** every token read from a cell of an object is read where the cell is marked with the origin of the way *)
Fixpoint vch (s:Trace.state) (T:list (nat*origin)) (M:list (Trace.place*origin)) (sp:list Trace.step) (p:Trace.place)
    (ds:list nat) : Prop :=
  match sp with
  | [] => True
  | F f :: r => vch s T M r (papp p [f]) ds
  | Dr :: r => match look (sm s) p with
               | Some t => (Nat.even (fst p) = true -> mlook M p = Some (porig T p ds)) /\ vch s T M r (dsm s t) (t::ds)
               | None => True end
  end.
Definition vl (s:Trace.state) T M (l:locus) : Prop := vch s T M (snd l) (fst l, []) [].

Lemma vch_app : forall s T M a b p ds q ds', vch s T M (a ++ b) p ds -> eval s a p ds = Some (q,ds') -> vch s T M b q ds'.
Proof. intros s T M. induction a as [|x a IH]; intros b p ds q ds' V E; cbn [app vch eval] in *.
  - injection E as <- <-. exact V.
  - destruct x; [eapply IH; eauto|]. destruct (look (sm s) p) as [t|]; [|discriminate]. eapply IH; [exact (proj2 V)|exact E]. Qed.
Lemma vch_snoc : forall s T M a b p ds q ds', vch s T M a p ds -> eval s a p ds = Some (q,ds') -> vch s T M b q ds' -> vch s T M (a ++ b) p ds.
Proof. intros s T M. induction a as [|x a IH]; intros b p ds q ds' V E W; cbn [app vch eval] in *.
  - injection E as <- <-. exact W.
  - destruct x; [eapply IH; eauto|]. destruct (look (sm s) p) as [t|]; [|discriminate]. destruct V as [V1 V2]. split; [exact V1|eapply IH; eauto]. Qed.
Lemma drs_app : forall s a b p ds q ds', eval s a p ds = Some (q,ds') -> drs s (a ++ b) p = drs s a p ++ drs s b q.
Proof. intros s. induction a as [|x a IH]; intros b p ds q ds' E; cbn [app drs eval] in *.
  - injection E as <- <-. reflexivity.
  - destruct x; [eapply IH; eauto|]. destruct (look (sm s) p) as [t|]; [|discriminate]. cbn [app]. f_equal. eapply IH; eauto. Qed.
Lemma vch_F : forall s T M fs p ds, vch s T M (map F fs) p ds.
Proof. intros s T M. induction fs as [|f r IH]; intros p ds; cbn [map vch]; auto. Qed.
Lemma vch_names : forall s T M sp p ds, names sp = true -> vch s T M sp p ds.
Proof. intros s T M. induction sp as [|x r IH]; intros p ds N; cbn [vch]; auto. destruct x; [apply IH; exact N|discriminate N]. Qed.
Lemma vl_names : forall s T M l, names (snd l) = true -> vl s T M l.
Proof. intros. apply vch_names. assumption. Qed.
(** the same way in another state: the same content and marks at the places it dereferences, the same tokens *)
Lemma vch_ext : forall s s' T T' M M' (P:nat->Prop) sp p ds q ds', eval s sp p ds = Some (q,ds') ->
  (forall u, In u ds' -> P u) ->
  (forall u, P u -> alook T' u = alook T u /\ dsm s' u = dsm s u) ->
  (forall r, In r (drs s sp p) -> look (sm s') r = look (sm s) r /\ mlook M' r = mlook M r) ->
  eval s' sp p ds = Some (q,ds') /\ drs s' sp p = drs s sp p /\ (vch s T M sp p ds -> vch s' T' M' sp p ds).
Proof.
  intros s s' T T' M M' P. induction sp as [|x r IH]; intros p ds q ds' E Pd Tk Pl; cbn [eval drs vch] in *; [auto|].
  destruct x; [exact (IH _ _ _ _ E Pd Tk Pl)|]. destruct (look (sm s) p) as [t|] eqn:L; [|discriminate].
  destruct (Pl p (or_introl eq_refl)) as [L' M_]. rewrite L', L.
  assert (Pt : P t). { apply Pd. destruct (eval_suffix _ _ _ _ _ _ E) as [ext ->]. apply in_or_app. right. left. reflexivity. }
  destruct (Tk t Pt) as (_&Dt). rewrite Dt.
  destruct (IH _ _ _ _ E Pd Tk (fun r0 I => Pl r0 (or_intror I))) as (A&B&C). split; [exact A|]. split; [rewrite B; reflexivity|].
  intros [V1 V2]. split; [|exact (C V2)]. intros Ev. rewrite M_, (V1 Ev). f_equal.
  destruct ds as [|u ds0]; [reflexivity|]. cbn [porig].
  assert (Pu : P u). { apply Pd. destruct (eval_suffix _ _ _ _ _ _ E) as [ext ->]. apply in_or_app. right. right. left. reflexivity. }
  rewrite (proj1 (Tk u Pu)). reflexivity.
Qed.

(* ---------- what is asked of an event ---------- *)
(** referents are places of objects *)
Definition reven (s:Trace.state) (e:event) : Prop :=
  match e with EMake _ src _ => Nat.even (fst (plc s src)) = true | EWild _ _ p => Nat.even (fst p) = true
             | EAdopt _ _ p _ => Nat.even (fst p) = true | EPut _ _ p => Nat.even (fst p) = true | _ => True end.
(** a transfer does not store a token where it was, but by name *)
Definition emv (s:Trace.state) (e:event) : Prop :=
  match e with EMove src dst => names (snd dst) = true \/ plc s src <> plc s dst | _ => True end.
(** a cell of a variable is filled at the path [] only *)
Definition wpath (s:Trace.state) (e:event) : Prop :=
  match e with
  | EMake dst _ _ | EWild dst _ _ | ECopy _ dst | EMove _ dst => Nat.odd (fst (plc s dst)) = true -> snd (plc s dst) = []
  | EAdopt q _ _ _ => Nat.odd (fst q) = true -> snd q = [0]
  | EPut q _ _ => Nat.odd (fst q) = true -> snd q = []
  | _ => True end.
(** a cell of an object that is copied or transferred out is marked with the origin of the way to it *)
Definition srcm (s:Trace.state) (T:list (nat*origin)) (M:list (Trace.place*origin)) (e:event) : Prop :=
  match e with
  | ECopy src _ | EMove src _ => Nat.even (fst (plc s src)) = true -> mlook M (plc s src) = Some (porig T (plc s src) (derefs_l s src))
  | _ => True end.
Definition vok (s:Trace.state) (T:list (nat*origin)) (M:list (Trace.place*origin)) (e:event) : Prop :=
  ((forall l, In l (map fst (main_accs e)) -> vl s T M l) /\ srcm s T M e) /\ reven s e /\ emv s e /\ wpath s e.
Definition Vouched (tr:trace) : Prop :=
  forall i e, nth_error tr i = Some e -> vok (Trace.st tr i) (tor (firstn i tr)) (mrk (firstn i tr)) e.
Definition vnow (tr:trace) (e:event) : Prop := vok (now tr) (tor tr) (mrk tr) e.
(** a locus is vouched now *)
Definition vlw (tr:trace) (l:locus) : Prop := vl (now tr) (tor tr) (mrk tr) l.
Lemma vlw_names : forall tr l, names (snd l) = true -> vlw tr l.
Proof. intros tr l N. apply vch_names. exact N. Qed.
Lemma vouched_nil : Vouched [].
Proof. intros i e H. destruct i; discriminate. Qed.
Lemma vouched_snoc : forall tr e, Vouched tr -> vnow tr e -> Vouched (tr ++ [e]).
Proof.
  intros tr e V N i e0 H. destruct (Nat.lt_ge_cases i (length tr)) as [L|L].
  - rewrite nth_old in H by exact L. rewrite st_app by lia.
    replace (firstn i (tr ++ [e])) with (firstn i tr) by (rewrite firstn_app, (proj2 (Nat.sub_0_le i (length tr))) by lia; cbn; rewrite app_nil_r; reflexivity).
    exact (V _ _ H).
  - destruct (Nat.eq_dec i (length tr)) as [->|Ne].
    + rewrite nth_new in H. injection H as <-. rewrite st_app by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. exact N.
    + rewrite (proj2 (nth_error_None _ _)) in H; [discriminate|]. rewrite snoc_len. lia.
Qed.

(* ================= part 1: from [Vouched] to [Hvouch], on traces alone ================= *)
(** the referent of a token is a place of an object *)
Lemma des_even : forall tr i t, Vouched tr -> i <= length tr -> t < i -> tok tr t = true -> Nat.even (fst (dsm (Trace.st tr i) t)) = true.
Proof.
  intros tr i t V Li Lt Tk. rewrite dsm_des by exact Lt. unfold tok in Tk. destruct (nth_error tr t) as [e|] eqn:E; [|discriminate].
  destruct (V _ _ E) as (_&R&_). unfold des. rewrite (st_S _ _ _ E).
  destruct e; try discriminate Tk; cbn [exec1 dsm reven] in *; unfold upd; rewrite Nat.eqb_refl; exact R.
Qed.
(** a way that dereferences ends in an object's place *)
Lemma eval_end : forall s sp p ds q ds', eval s sp p ds = Some (q,ds') ->
  (ds' = ds /\ fst q = fst p) \/ (exists z r, ds' = z :: r /\ fst q = fst (dsm s z)).
Proof. intros s. induction sp as [|x sp IH]; intros p ds q ds' E; cbn [eval] in E.
  - injection E as <- <-. left. auto.
  - destruct x.
    + destruct (IH _ _ _ _ E) as [[A B]|R]; [left; split; [exact A|exact B]|right; exact R].
    + destruct (look (sm s) p) as [t|]; [|discriminate]. destruct (IH _ _ _ _ E) as [[A B]|R]; [right; exists t, ds; auto|right; exact R]. Qed.
(** the origin of a token along a chain of bases that begins in a wild one *)
Lemma tor_wild : forall tr w, wild tr w = true -> forall j, w < j -> j <= length tr -> alook (tor (firstn j tr)) w = Some (OW w).
Proof.
  intros tr w Wd j Lt Le. unfold wild in Wd. destruct (nth_error tr w) as [e|] eqn:E; [|discriminate].
  assert (Lw : w < length tr) by (apply nth_error_Some; congruence).
  assert (Q : firstn j tr = (firstn w tr ++ [e]) ++ skipn (S w) (firstn j tr)).
  { rewrite <- (firstn_skipn (S w) (firstn j tr)) at 1. rewrite firstn_firstn, Nat.min_l by lia. f_equal.
    clear - E Lw. revert w E Lw. induction tr as [|a r IH]; intros [|w] E Lw; cbn in *; try lia; [injection E as ->; reflexivity|]. f_equal. apply IH; [exact E|lia]. }
  rewrite Q, tor_old by (rewrite snoc_len, firstn_length_le; lia).
  unfold tor. rewrite obk_snoc. destruct (obk_st (firstn w tr)) as [_ N]. rewrite firstn_length_le in N by lia.
  destruct e; try discriminate Wd; cbn [book torig alook]; rewrite N, Nat.eqb_refl; reflexivity.
Qed.
Lemma tor_chain : forall tr w z, wild tr w = true -> ch tr w z -> forall j, z < j -> j <= length tr -> alook (tor (firstn j tr)) z = Some (OW w).
Proof.
  intros tr w z Wd C. induction C as [t|a t b B C IH]; intros j Lt Le; [apply tor_wild; assumption|].
  unfold base, via, lc in B. destruct (nth_error tr t) as [[dst src x| | | | | | | | |]|] eqn:E; try discriminate.
  unfold derefs_l in B. destruct (evl (Trace.st tr t) src) as [[p [|u r]]|] eqn:Ev; try discriminate. injection B as ->.
  assert (Lt_ : t < length tr) by lia.
  assert (Lb : b < t). { assert (I : In b (derefs_l (now (firstn t tr)) src)).
    { replace (now (firstn t tr)) with (Trace.st tr t); [unfold derefs_l; rewrite Ev; left; reflexivity|].
      unfold now. rewrite firstn_length_le by lia. unfold Trace.st. rewrite firstn_firstn, Nat.min_id. reflexivity. }
    destruct (derefs_toks _ _ _ I) as [q L]. pose proof (proj1 (tok_in_mem _ _ _ L)). rewrite firstn_length_le in H by lia. exact H. }
  assert (Q : firstn j tr = (firstn t tr ++ [EMake dst src x]) ++ skipn (S t) (firstn j tr)).
  { rewrite <- (firstn_skipn (S t) (firstn j tr)) at 1. rewrite firstn_firstn, Nat.min_l by lia. f_equal.
    clear - E Lt_. revert t E Lt_. induction tr as [|a0 r0 IH0]; intros [|t] E Lt_; cbn in *; try lia; [injection E as ->; reflexivity|]. f_equal. apply IH0; [exact E|lia]. }
  rewrite Q, tor_old by (rewrite snoc_len, firstn_length_le; lia).
  unfold tor at 1. rewrite obk_snoc. destruct (obk_st (firstn t tr)) as [St N]. rewrite firstn_length_le in N by lia.
  cbn [book torig alook]. rewrite N, Nat.eqb_refl. f_equal. unfold path_orig. rewrite St.
  replace (now (firstn t tr)) with (Trace.st tr t) by (unfold now; rewrite firstn_length_le by lia; unfold Trace.st; rewrite firstn_firstn, Nat.min_id; reflexivity).
  rewrite Ev. fold (tor (firstn t tr)). rewrite (IH Wd t Lb ltac:(lia)). reflexivity.
Qed.
(** origins that are there before the time [j] *)
Definition obound (j:nat) (o:origin) : Prop := match o with OW u => u < j | ON _ => True end.
Lemma obound_le : forall j k o, j <= k -> obound j o -> obound k o.
Proof. intros j k [x|u] L H; cbn in *; lia. Qed.
Lemma alook_bound : forall (T:list (nat*origin)) u o (P:origin->Prop), (forall t a, In (t,a) T -> P a) -> alook T u = Some o -> P o.
Proof. intros T u o P H A. apply (H u). apply alook_some_in. exact A. Qed.
Lemma mlook_in : forall M q o, mlook M q = Some o -> exists p, In (p,o) M.
Proof. induction M as [|[p a] r IH]; intros q o H; cbn in H; [discriminate|]. destruct (pleqb p q); [injection H as ->; exists p; left; reflexivity|].
  destruct (IH _ _ H) as [p' I]. exists p'. right. exact I. Qed.
Lemma books_bound : forall tr, (forall t a, In (t,a) (tor tr) -> obound (length tr) a) /\ (forall p a, In (p,a) (mrk tr) -> obound (length tr) a).
Proof.
  intros tr. induction tr as [|e tr IH] using rev_ind; [split; intros ? ? []|]. destruct IH as [IT IM]. rewrite snoc_len.
  destruct (obk_st tr) as [St N].
  assert (PO : forall l, obound (length tr) (path_orig (obk tr) l)).
  { intros l. unfold path_orig. destruct (evl (tst (obk tr)) l) as [[p [|u r]]|]; try exact I.
    destruct (alook (torig (obk tr)) u) as [o|] eqn:A; [|exact I]. eapply alook_bound; [exact IT|exact A]. }
  assert (T' : forall t a, In (t,a) (tor tr) -> obound (S (length tr)) a) by (intros t a I; eapply obound_le; [|eapply IT; exact I]; lia).
  assert (M' : forall p a, In (p,a) (mrk tr) -> obound (S (length tr)) a) by (intros p a I; eapply obound_le; [|eapply IM; exact I]; lia).
  assert (PO' : forall l, obound (S (length tr)) (path_orig (obk tr) l)) by (intros l; eapply obound_le; [|apply PO]; lia).
  unfold tor, mrk. rewrite obk_snoc.
  destruct e as [dst src x|dst x p|src dst|src dst|dst|l|aq ax ap av|epq epx epp|tc|o]; cbn [book torig marks]; rewrite ?N; split; try exact T'; try exact M'.
  - intros t a [Q|I]; [injection Q as <- <-; apply PO'|exact (T' _ _ I)].
  - intros q a [Q|I]; [injection Q as <- <-; apply PO'|exact (M' _ _ I)].
  - intros t a [Q|I]; [injection Q as <- <-; cbn; lia|exact (T' _ _ I)].
  - intros q a [Q|I]; [injection Q as <- <-; apply PO'|exact (M' _ _ I)].
  - intros q a [Q|I]; [injection Q as <- <-; apply PO'|exact (M' _ _ I)].
  - intros q a [Q|I]; [injection Q as <- <-; apply PO'|exact (M' _ _ I)].
  - intros t a [Q|I]; [injection Q as <- <-; cbn; lia|exact (T' _ _ I)].
  - intros q a I. destruct (tx ax); [destruct I as [Q|I]; [injection Q as <- <-; apply PO'|exact (M' _ _ I)]|exact (M' _ _ I)].
  - intros t a [Q|I]; [injection Q as <- <-; cbn; lia|exact (T' _ _ I)].
  - intros q a [Q|I]; [injection Q as <- <-; cbn; lia|exact (M' _ _ I)].
Qed.
(** an exclusive token that lies in [q] since before [w] was made: [q] is not marked with [w] *)
Lemma not_marked : forall tr w q y, T1 tr -> Vouched tr -> excl tr y = true -> y < w ->
  forall n, w <= n -> n <= length tr -> (forall j, w <= j -> j <= n -> look (sm (Trace.st tr j)) q = Some y) ->
  mlook (mrk (firstn n tr)) q <> Some (OW w).
Proof.
  intros tr w q y H1 V Xy Ly. induction n as [|n IH]; intros Ln Le Stay H.
  - assert (w = 0) by lia. subst w. lia.
  - destruct (Nat.eq_dec w (S n)) as [E|Ne].
    + destruct (mlook_in _ _ _ H) as [p I]. pose proof (proj2 (books_bound (firstn (S n) tr)) _ _ I) as B.
      rewrite firstn_length_le in B by lia. cbn in B. lia.
    + assert (Wn : w <= n) by lia. assert (Lt : n < length tr) by lia.
      destruct (nth_error tr n) as [e|] eqn:En; [|apply nth_error_None in En; lia].
      assert (Q : firstn (S n) tr = firstn n tr ++ [e]).
      { clear - En. revert n En. induction tr as [|a r IH0]; intros [|n] En; try discriminate; cbn in *; [injection En as ->; reflexivity|]. f_equal. apply IH0, En. }
      assert (Old : mlook (mrk (firstn n tr)) q <> Some (OW w)) by (apply IH; [exact Wn|lia|intros j A B; apply Stay; lia]).
      assert (Lq : look (sm (Trace.st tr n)) q = Some y) by (apply Stay; lia).
      assert (Lq' : look (sm (Trace.st tr (S n))) q = Some y) by (apply Stay; lia).
      rewrite (st_S _ _ _ En) in Lq'.
      rewrite Q in H. unfold mrk in H, Old. rewrite obk_snoc in H.
      destruct (obk_st (firstn n tr)) as [St N]. rewrite firstn_length_le in N by lia.
      assert (Nw : now (firstn n tr) = Trace.st tr n) by (unfold now; rewrite firstn_length_le by lia; unfold Trace.st; rewrite firstn_firstn, Nat.min_id; reflexivity).
      rewrite Nw in St.
      assert (New : forall d, pleqb (plc (Trace.st tr n) d) q = true -> path_orig (obk (firstn n tr)) d = OW w -> names (snd d) = true -> False).
      { intros d _ P Nm. unfold path_orig in P. destruct (evl (tst (obk (firstn n tr))) d) as [[p ds]|] eqn:Ev; [|discriminate].
        assert (ds = []) as ->. { unfold evl in Ev. eapply eval_names; eauto. } discriminate. }
      destruct e as [dst src x|dst x p|src dst|src dst|dst|l|aq ax ap av|epq epx epp|tc|o]; cbn [book marks mlook] in H; cbn [exec1 sm] in Lq'; try (exact (Old H)).
      * rewrite look_put in Lq'. rewrite St in H. destruct (pleqb (plc (Trace.st tr n) dst) q); [injection Lq' as Z; lia|exact (Old H)].
      * rewrite look_put in Lq'. rewrite St in H. destruct (pleqb (plc (Trace.st tr n) dst) q); [injection Lq' as Z; lia|exact (Old H)].
      * rewrite look_put in Lq'. rewrite St in H. destruct (pleqb (plc (Trace.st tr n) dst) q) eqn:Eq; [|exact (Old H)].
        pose proof (H1 n src dst En y Lq'). congruence.
      * rewrite look_put in Lq'. rewrite St in H. destruct (pleqb (plc (Trace.st tr n) dst) q) eqn:Eq; [|exact (Old H)].
        injection H as H. apply pleqb_eq in Eq.
        assert (Ps : plc (Trace.st tr n) src = q) by (exact (excl_one tr H1 n _ _ y Xy Lq' Lq)).
        destruct (V _ _ En) as (_&_&Mv&_). cbn [emv] in Mv. destruct Mv as [Nm|Df]; [|congruence].
        eapply New; [rewrite Eq; apply pleqb_eq; reflexivity|exact H|exact Nm].
      * destruct (tx ax); [|exact (Old H)]. cbn [mlook] in H. rewrite look_put in Lq'. destruct (pleqb aq q); [injection Lq' as Z; lia|exact (Old H)].
      * cbn [mlook] in H. rewrite look_put in Lq'. destruct (pleqb epq q); [injection Lq' as Z; lia|exact (Old H)].
Qed.
(** the theorem of part 1 *)
Theorem vouched_Hvouch : forall tr, T1 tr -> Vouched tr -> Hvouch tr.
Proof.
  intros tr H1 V w i q y l k z ds Ww Xw Xy Lw Stay Acc Ev C (r&k'&Acc').
  assert (Li : i < length tr).
  { unfold accs in Acc. destruct (nth_error tr i) eqn:E; [apply nth_error_Some; congruence|destruct Acc]. }
  assert (Ly : y < w) by (exact (proj1 (mem_tok _ _ _ _ (Stay w (le_n _) ltac:(lia))))).
  assert (Lq : look (sm (Trace.st tr i)) q = Some y) by (apply Stay; lia).
  assert (Dz : In z (derefs_l (Trace.st tr i) l)) by (unfold derefs_l; rewrite Ev; left; reflexivity).
  assert (Mz : exists p, look (sm (Trace.st tr i)) p = Some z).
  { assert (Nw : now (firstn i tr) = Trace.st tr i) by (unfold now; rewrite firstn_length_le by lia; unfold Trace.st; rewrite firstn_firstn, Nat.min_id; reflexivity).
    rewrite <- Nw in Dz |- *. exact (derefs_toks _ _ _ Dz). }
  destruct Mz as [pz Lz]. destruct (mem_tok _ _ _ _ Lz) as [Zi Zt].
  (* [q] is the place of an object *)
  assert (Eq : Nat.even (fst q) = true).
  { unfold evl in Ev. destruct (eval_end _ _ _ _ _ _ Ev) as [[Q _]|(z0&r0&Q&Fq)]; [discriminate|]. injection Q as <- _.
    rewrite Fq. apply des_even; [exact V|lia|exact Zi|exact Zt]. }
  (* the main locus that goes on through [q] *)
  destruct (accs_main _ _ _ _ Acc') as (L&r2&ML&Fo&Fs). cbn [fst snd] in Fo, Fs.
  unfold loci in ML. destruct (nth_error tr i) as [e|] eqn:En; [|destruct ML].
  destruct (V _ _ En) as ((Vl & _) & _). specialize (Vl _ ML). unfold vl in Vl. rewrite Fs, Fo, <- app_assoc in Vl.
  unfold evl in Ev. pose proof (vch_app _ _ _ _ _ _ _ _ _ Vl Ev) as Vq. cbn [app vch] in Vq. rewrite Lq in Vq.
  destruct Vq as [Vq _]. specialize (Vq Eq). cbn [porig] in Vq.
  rewrite (tor_chain tr w z Ww C i Zi ltac:(lia)) in Vq.
  exact (not_marked tr w q y H1 V Xy Ly i ltac:(lia) ltac:(lia) ltac:(intros j A B; apply Stay; lia) Vq).
Qed.

(* ================= part 2: the events of a run ================= *)
(** the marks and origins of the ghost are those of its trace *)
Definition BK (g:ghost) : Prop := torig (bks g) = tor (rev (evs g)) /\ marks (bks g) = mrk (rev (evs g)).
Definition bsim (b b':TraceSem.books) : Prop := tst b = tst b' /\ tn b = tn b' /\ torig b = torig b' /\ marks b = marks b'.
Lemma book_sim : forall b b' e, bsim b b' -> bsim (book b e) (book b' e).
Proof. intros b b' e (A&B&C&D). unfold bsim, book, path_orig. destruct e; cbn [tst tn torig marks]; rewrite A, B, C, D; auto. Qed.
Lemma fold_sim : forall l b b', bsim b b' -> bsim (fold_left book l b) (fold_left book l b').
Proof. induction l as [|e l IH]; intros b b' H; [exact H|]. cbn [fold_left]. apply IH, book_sim, H. Qed.
Lemma bk_emit : forall g l tr, books g tr -> BK g -> BK (emit g l).
Proof.
  intros g l tr (E&S&N) (A&B). unfold BK, emit. cbn [bks evs]. rewrite rev_app_distr, rev_involutive. rewrite E in A, B |- *.
  destruct (obk_st tr) as [So No].
  assert (H : bsim (bks g) (obk tr)). { repeat split; [rewrite S, So; reflexivity|congruence|exact A|exact B]. }
  destruct (fold_sim l _ _ H) as (_&_&C&D). unfold tor, mrk, obk. rewrite fold_left_app. auto.
Qed.
Lemma bk_same : forall g g', evs g' = evs g -> torig (bks g') = torig (bks g) -> marks (bks g') = marks (bks g) -> BK g -> BK g'.
Proof. intros g g' E A B (C&D). unfold BK. rewrite E, A, B. auto. Qed.

(** events that change no origin and no mark *)
Definition vfree (e:event) : bool :=
  match e with ERead l | EWrite l | ETouch l => names (snd l) | EEnd _ => true | _ => false end.
Lemma vfree_now : forall tr e, vfree e = true -> vnow tr e.
Proof. intros tr e H. unfold vnow, vok.
  assert (N : forall l, In l (map fst (main_accs e)) -> vl (now tr) (tor tr) (mrk tr) l).
  { destruct e; try discriminate H; cbn [main_accs map fst]; intros x [<-|[]] || intros x []; apply vl_names; exact H. }
  split; [split; [exact N|]|]; destruct e; try discriminate H; repeat split. Qed.
Lemma vouched_free : forall l tr, Vouched tr -> (forall e, In e l -> vfree e = true) -> Vouched (tr ++ l).
Proof. induction l as [|e l IH]; intros tr V H; [rewrite app_nil_r; exact V|]. change (e::l) with ([e] ++ l). rewrite app_assoc.
  apply IH; [apply vouched_snoc; [exact V|apply vfree_now; apply H; left; reflexivity]|intros x I; apply H; right; exact I]. Qed.
Lemma mem_even : forall tr q t, Vouched tr -> look (sm (now tr)) q = Some t -> Nat.even (fst (dsm (now tr) t)) = true.
Proof. intros tr q t V L. destruct (tok_in_mem _ _ _ L) as [A B]. apply des_even; auto. Qed.
Lemma eloc_even : forall l, Nat.even (fst (eloc l)) = true.
Proof. intros l. unfold eloc, oobj. cbn [fst]. rewrite Nat.even_mul. reflexivity. Qed.
Lemma vobj_odd : forall c, Nat.even (vobj c) = false.
Proof. intros c. unfold vobj. rewrite Nat.add_1_r, Nat.even_succ, Nat.odd_mul. reflexivity. Qed.

(** one event at one locus *)
Lemma vnow_one : forall tr e l k, main_accs e = [(l,k)] -> vlw tr l ->
  reven (now tr) e -> emv (now tr) e ->
  wpath (now tr) e -> srcm (now tr) (tor tr) (mrk tr) e -> vnow tr e.
Proof. intros tr e l k M V R E Wp Sm. split; [|repeat split; assumption]. rewrite M.
  split; [intros x [<-|[]]; exact V|exact Sm]. Qed.
Lemma vnow_two : forall tr e a ka b kb, main_accs e = [(a,ka);(b,kb)] -> vlw tr a ->
  vlw tr b -> reven (now tr) e -> emv (now tr) e ->
  wpath (now tr) e -> srcm (now tr) (tor tr) (mrk tr) e -> vnow tr e.
Proof. intros tr e a ka b kb M Va Vb R E Wp Sm. split; [|repeat split; assumption]. rewrite M. cbn [map fst].
  split; [intros x [<-|[<-|[]]]; assumption|exact Sm]. Qed.

Lemma vlw_snoc : forall tr l pa ds z fs, evl (now tr) l = Some (pa,ds) -> vlw tr l -> look (sm (now tr)) pa = Some z ->
  (Nat.even (fst pa) = true -> mlook (mrk tr) pa = Some (porig (tor tr) pa ds)) -> vlw tr (fst l, snd l ++ Dr :: map F fs).
Proof.
  intros tr l pa ds z fs E V L Mk. unfold vlw, vl. cbn [fst snd]. unfold evl in E.
  eapply vch_snoc; [exact V|exact E|]. cbn [vch]. rewrite L. split; [exact Mk|apply vch_F].
Qed.

(** a movement of a value from [a] into [b] *)
Lemma vmove : forall tr a b sk tk pa dsa pb dsb, Vouched tr ->
  evl (now tr) a = Some (pa,dsa) -> vlw tr a ->
  evl (now tr) b = Some (pb,dsb) -> vlw tr b ->
  (sk <> KR -> exists t, look (sm (now tr)) pa = Some t /\ excl tr t = xk sk) ->
  (sk <> KR -> Nat.even (fst pa) = true -> mlook (mrk tr) pa = Some (porig (tor tr) pa dsa)) ->
  (kx sk = true -> names (snd b) = true \/ pa <> pb) ->
  (Nat.odd (fst pb) = true -> snd pb = []) ->
  Vouched (tr ++ move_ev a b sk tk).
Proof.
  intros tr a b sk tk pa dsa pb dsb V Ea Va Eb Vb Tok Mk Df Wp.
  assert (Src : sk <> KR -> Nat.even (fst (plc (now tr) a)) = true -> mlook (mrk tr) (plc (now tr) a) = Some (porig (tor tr) (plc (now tr) a) (derefs_l (now tr) a))).
  { intros NK. assert (Q1 : plc (now tr) a = pa) by (unfold plc; rewrite Ea; reflexivity).
    assert (Q2 : derefs_l (now tr) a = dsa) by (unfold derefs_l; rewrite Ea; reflexivity). rewrite Q1, Q2. exact (Mk NK). }
  assert (Pa : plc (now tr) a = pa) by (unfold plc; rewrite Ea; reflexivity).
  assert (Pb : plc (now tr) b = pb) by (unfold plc; rewrite Eb; reflexivity).
  assert (Wpb : Nat.odd (fst (plc (now tr) b)) = true -> snd (plc (now tr) b) = []) by (rewrite Pb; exact Wp).
  assert (Copy : sk <> KR -> Vouched (tr ++ [ECopy a b])).
  { intros NK. apply vouched_snoc; [exact V|]. eapply vnow_two; [reflexivity|exact Va|exact Vb|exact I|exact I|exact Wpb|exact (Src NK)]. }
  assert (Raw : Vouched (tr ++ [ERead a; EWrite b])).
  { change [ERead a; EWrite b] with ([ERead a] ++ [EWrite b]). rewrite app_assoc.
    assert (R : Vouched (tr ++ [ERead a])). { apply vouched_snoc; [exact V|]. eapply vnow_one; [reflexivity|exact Va|exact I|exact I|exact I|exact I]. }
    apply vouched_snoc; [exact R|]. assert (Q : now (tr ++ [ERead a]) = now tr) by (rewrite now_snoc; reflexivity).
    eapply vnow_one; [reflexivity| |exact I|exact I|exact I|exact I].
    unfold vlw. rewrite Q. replace (tor (tr ++ [ERead a])) with (tor tr) by (unfold tor; rewrite obk_snoc; reflexivity).
    replace (mrk (tr ++ [ERead a])) with (mrk tr) by (unfold mrk; rewrite obk_snoc; reflexivity).
    exact Vb. }
  assert (Move : kx sk = true -> Vouched (tr ++ [EMove a b])).
  { intros Kx. assert (NK : sk <> KR) by (intros ->; discriminate Kx).
    assert (Ev_ : emv (now tr) (EMove a b)) by (cbn [emv]; rewrite Pa, Pb; exact (Df Kx)).
    apply vouched_snoc; [exact V|]. eapply vnow_two; [reflexivity|exact Va|exact Vb|exact I|exact Ev_|exact Wpb|exact (Src NK)]. }
  assert (Decay : forall x, sk <> KR -> Vouched (tr ++ [EMake b (fst a, snd a ++ [Dr]) x])).
  { intros x NK. destruct (Tok NK) as (t&Lt&Xt).
    assert (Es : evl (now tr) (fst a, snd a ++ [Dr]) = Some (dsm (now tr) t, t :: dsa)).
    { unfold evl in *. cbn [fst snd]. rewrite eval_app, Ea. cbn [eval]. rewrite Lt. reflexivity. }
    apply vouched_snoc; [exact V|]. eapply vnow_two; [reflexivity| |exact Vb| |exact I|exact Wpb|exact I].
    - apply (vlw_snoc tr a pa dsa t [] Ea Va Lt). exact (Mk NK).
    - cbn [reven]. unfold plc. rewrite Es. exact (mem_even _ _ _ V Lt). }
  unfold move_ev. set (k := match tk with Some k' => if kd_decays sk k' then k' else sk | None => sk end).
  clearbody k. destruct sk, k; try exact Raw; try (apply Copy; discriminate); try (apply Move; reflexivity); apply Decay; discriminate.
Qed.

(* ---------- one load ---------- *)
Lemma orig_eqb_eq : forall a b, orig_eqb a b = true -> a = b.
Proof. intros [x|x] [y|y] H; try discriminate; apply Nat.eqb_eq in H; congruence. Qed.
Lemma path_orig_bk : forall g tr l q ds, books g tr -> BK g -> evl (now tr) l = Some (q,ds) -> path_orig (bks g) l = porig (tor tr) q ds.
Proof. intros g tr l q ds (E&S&_) (T&_) Ev. unfold path_orig. rewrite S. change (Trace.st tr (length tr)) with (now tr). rewrite Ev, T, E. reflexivity. Qed.

Lemma place_dec : forall a b : Trace.place, {a = b} + {a <> b}.
Proof. decide equality; [apply (list_eq_dec Nat.eq_dec)|apply Nat.eq_dec]. Qed.
(** what the cell [pa] that was just loaded from is marked with *)
Definition marked (tr:trace) (pa:Trace.place) (ds:list nat) : Prop :=
  forall t, look (sm (now tr)) pa = Some t -> Nat.even (fst pa) = true ->
    mlook (mrk tr) pa = Some (porig (tor tr) pa ds).
Definition loaded (g2:ghost) (tr:trace) (lc2:locus) : Prop :=
  exists tr' pa ds2, books g2 (tr ++ tr') /\ BK g2 /\ Vouched (tr ++ tr') /\ evl (now (tr ++ tr')) lc2 = Some (pa,ds2)
    /\ vlw (tr ++ tr') lc2 /\ marked (tr ++ tr') pa ds2.

(** every token has an origin *)
Lemma tor_tok : forall tr t, tok tr t = true -> exists o, alook (tor tr) t = Some o.
Proof.
  intros tr t Tk. unfold tok in Tk. destruct (nth_error tr t) as [e|] eqn:E; [|discriminate].
  assert (Lt : t < length tr) by (apply nth_error_Some; congruence).
  assert (Q : tr = (firstn t tr ++ [e]) ++ skipn (S t) tr).
  { rewrite <- (firstn_skipn (S t) tr) at 1. f_equal. clear - E. revert t E.
    induction tr as [|a r IH]; intros [|t] E; cbn in *; try discriminate; [injection E as ->; reflexivity|]. f_equal. apply IH, E. }
  rewrite Q, tor_old by (rewrite snoc_len, firstn_length_le; lia).
  unfold tor. rewrite obk_snoc. destruct (obk_st (firstn t tr)) as [_ N]. rewrite firstn_length_le in N by lia.
  destruct e; try discriminate Tk; cbn [book torig alook]; rewrite N, Nat.eqb_refl; eauto.
Qed.

Theorem tload_vouched : forall g lc g2 lc2 tr q ds, tload g lc = (g2,lc2) -> books g tr -> BK g -> Vouched tr ->
  evl (now tr) lc = Some (q,ds) -> vlw tr lc -> Nat.even (fst q) = true -> loaded g2 tr lc2.
Proof.
  intros g lc g2 lc2 tr q ds T B K V Ev Vl Eq. pose proof B as (Evs & St & Tn). unfold tload in T.
  change (Trace.st tr (length tr)) with (now tr) in St. rewrite St, Ev in T.
  assert (Same : marked tr q ds -> (g,lc) = (g2,lc2) -> loaded g2 tr lc2).
  { intros Mk E. injection E as <- <-. exists [], q, ds. rewrite app_nil_r. auto 7. }
  destruct (look (sm (now tr)) q) as [y|] eqn:Ly.
  2:{ apply Same; [intros t H; congruence|exact T]. }
  pose proof (path_orig_bk g tr lc q ds B K Ev) as PO.
  assert (Km : marks (bks g) = mrk tr) by (destruct K as (_&Km); rewrite Km, Evs; reflexivity).
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc) | None => false end) eqn:Mm.
  { apply Same; [|exact T]. intros t _ _. rewrite Km, PO in Mm. destruct (mlook (mrk tr) q) as [m|]; [|discriminate].
    apply orig_eqb_eq in Mm. rewrite Mm. reflexivity. }
  assert (Tk : tok tr y = true) by exact (proj2 (tok_in_mem _ _ _ Ly)).
  assert (Ly_ : y < length tr) by exact (proj1 (tok_in_mem _ _ _ Ly)).
  destruct (tok_tribe _ _ Tk) as (b & Bt & Xb & Sb). rewrite (Bt g Evs) in T.
  assert (P : dsm (now tr) y = des tr y) by (unfold now; apply dsm_des; exact Ly_).
  assert (Ev_ : Nat.even (fst (des tr y)) = true) by (rewrite <- P; exact (mem_even _ _ _ V Ly)).
  assert (Dlt : forall u, In u ds -> u < length tr).
  { intros u I. assert (J : In u (derefs_l (now tr) lc)) by (unfold derefs_l; rewrite Ev; exact I).
    destruct (derefs_toks _ _ _ J) as [q' L']. exact (proj1 (tok_in_mem _ _ _ L')). }
  assert (Wq : Nat.odd (fst q) = true -> snd q = [0]) by (rewrite <- Nat.negb_even, Eq; discriminate).
  rewrite P in T. destruct (tx b && negb (existsb (pleqb q) (drl (now tr) lc))) eqn:TX_.
  - (* a `$` of a cell that the way did not pass: made anew in its cell; the way so far is as it was *)
    injection T as <- <-. apply andb_prop in TX_ as [TX_ NI].
    assert (NI' : ~ In q (drl (now tr) lc)).
    { intros I9. apply negb_true_iff in NI. rewrite (proj2 (existsb_exists _ _)) in NI; [discriminate NI|]. exists q. split; [exact I9|apply pleqb_eq; reflexivity]. }
    set (e := EAdopt q b (des tr y) lc). destruct (books_adopt g q b (des tr y) lc tr B) as [B1 _]. fold e in B1.
    assert (V1 : Vouched (tr ++ [e])).
    { apply vouched_snoc; [exact V|]. split; [split; [intros l []|exact I]|]. split; [exact Ev_|]. split; [exact I|]. exact Wq. }
    assert (Q : now (tr ++ [e]) = mkS (put (sm (now tr)) q (Some (length tr))) (upd (dsm (now tr)) (length tr) (des tr y)))
      by (rewrite now_snoc; reflexivity).
    assert (Mk : mrk (tr ++ [e]) = (q, porig (tor tr) q ds) :: mrk tr).
    { unfold mrk, tor, e. rewrite obk_snoc. cbn [book marks]. rewrite TX_. destruct (obk_st tr) as [So _]. unfold path_orig. rewrite So, Ev. reflexivity. }
    destruct (vch_ext (now tr) (now (tr ++ [e])) (tor tr) (tor (tr ++ [e])) (mrk tr) (mrk (tr ++ [e]))
              (fun u => u < length tr) (snd lc) (fst lc, []) [] q ds Ev Dlt) as (Ev2&_&Vc2).
    { intros u L. split; [apply tor_old; exact L|]. rewrite Q. cbn [dsm]. unfold upd. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity. }
    { intros r I9. assert (Ne : pleqb q r = false). { apply pleqb_neq. intros Z. apply NI'. unfold drl. rewrite Z. exact I9. }
      split; [rewrite Q; cbn [sm]; rewrite look_put, Ne; reflexivity|rewrite Mk; cbn [mlook]; rewrite Ne; reflexivity]. }
    exists [e], q, ds. split; [exact B1|]. split; [unfold adopt; eapply bk_emit; [exact B|exact K]|]. split; [exact V1|].
    split; [exact Ev2|]. split; [exact (Vc2 Vl)|]. intros t Lt _. rewrite Mk. cbn [mlook]. rewrite (proj2 (pleqb_eq q q) eq_refl).
    rewrite (porig_old [e] tr q ds Dlt). reflexivity.
  - (* the statement goes on from an object of its own *)
    destruct (gfresh g) as [c g1] eqn:F. unfold gfresh in F. injection F as <- <-.
    set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) in *.
    injection T as <- <-.
    assert (B1 : books g1 tr) by exact B. assert (K1 : BK g1) by exact K.
    set (cut := cut_evs lc q b (des tr y)) in *.
    pose proof (books_emit g1 cut tr B1) as B2. pose proof (bk_emit g1 cut tr B1 K1) as K2.
    set (vb := if tx b then own_l (nv g) else lc) in *.
    destruct (books_adopt (emit g1 cut) (own_p (nv g)) b (des tr y) vb _ B2) as [B3 _].
    set (e := EAdopt (own_p (nv g)) b (des tr y) vb) in *.
    assert (Vr : Vouched (tr ++ [ERead lc])). { apply vouched_snoc; [exact V|]. eapply vnow_one; [reflexivity|exact Vl|exact I|exact I|exact I|exact I]. }
    assert (V1 : Vouched (tr ++ cut)).
    { unfold cut, cut_evs. destruct (tx b); [|exact Vr].
      change [ERead lc; EAdopt q b (des tr y) lc] with ([ERead lc] ++ [EAdopt q b (des tr y) lc]). rewrite app_assoc. apply vouched_snoc; [exact Vr|].
      split; [split; [intros l []|exact I]|]. split; [exact Ev_|]. split; [exact I|exact Wq]. }
    assert (V2 : Vouched ((tr ++ cut) ++ [e])). { apply vouched_snoc; [exact V1|]. split; [split; [intros l []|exact I]|]. split; [exact Ev_|].
      split; [exact I|]. intros _; reflexivity. }
    exists (cut ++ [e]), (own_p (nv g)), []. rewrite app_assoc. split; [exact B3|].
    split; [unfold adopt; eapply bk_emit; [exact B2|exact K2]|]. split; [exact V2|]. split; [reflexivity|].
    split; [apply vlw_names; reflexivity|].
    intros t _ Ev0. unfold own_p in Ev0. cbn [fst] in Ev0. rewrite vobj_odd in Ev0. discriminate.
Qed.
Lemma eloc_wq : forall l, Nat.odd (fst (eloc l)) = true -> snd (eloc l) = [].
Proof. intros l H. rewrite <- Nat.negb_even, eloc_even in H. discriminate H. Qed.
End WithTable.

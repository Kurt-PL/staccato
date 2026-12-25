(** RecordStatement.v -- bridge A and Cover as propositions, and lemmas towards their proof.  [A_bridge] and
    [Cover_run] are [Definition]s here; they are proved in [NodeAgreement.a_bridge] and [LifetimeCoverRun.cover_run]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf CallContract Trace TraceSem UnfoldedFacts LoggedRun RecordDefs.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** an access that asks for a record: it writes; it is no store into a bare variable cell (that breaks no token); it starts at an object or at
    the cell of a name (the other names end with their statement) *)
Definition asks (vms:list (list (nat*nat))) (a:locus*Trace.kind) : bool :=
  writes (snd a) && negb (bare_write (fst a) (snd a)) && rooted vms (fst a).
Definition born_at (w:facts) (q:nat) (h:hold) : Prop :=
  match hborn h with Some (bo,_) => bs (blook w bo) <= q <= be (blook w bo) | None => True end.

Section Seg.
  Variables (w:facts) (lit sn q:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (sig:nat -> node).
  (** A2: the access [a] has a record of the walk with an index in [lo, hi) *)
  Definition acc_rec (lo hi:nat) (a:locus*Trace.kind) : Prop :=
    exists j x, lo <= j < hi /\ nth_error (fA w) j = Some x /\ apos x = q /\ mode_is (snd a) (amode x) = true
      /\ loc_is sn fs vms (fst a) (abase x) (apath x) = true /\ alook_ (fend w) j = None.
  (** A1: the making of a token of tribe [b] from [src], at the node [n], has a hold whose own access has an index in [lo, hi) *)
  Definition make_rec (lo hi:nat) (n:node) (src:locus) (b:tribe) : Prop :=
    exists h x, In h (fH w) /\ hpos h = q /\ loc_is sn fs vms src (hbase h) (hpath h) = true /\ hnode h = n /\ kd_tr (htr h) b = true
      /\ born_at w q h /\ lo <= hown h < hi /\ nth_error (fA w) (hown h) = Some x /\ apos x = q /\ abase x = hbase h /\ apath x = hpath h
      /\ amode x = md_of (htr h) /\ alook_ (fend w) (hown h) = None.
  Definition ev_rec (k lo hi:nat) (e:event) : Prop :=
    (forall a, In a (accs_e e) -> asks vms a = true -> acc_rec lo hi a) /\
    (forall dst src b, e = EMake dst src b -> needs_hold lit src b && rooted vms src = true -> make_rec lo hi (sig k) src b).
  Definition ntok (l:trace) : nat := length (filter tokb l).
  (** the events of one segment, in order: each has its records in an interval of its own, the intervals in the order of the events.
      [k]: the makings before the segment *)
  Fixpoint Just (k lo:nat) (seg:trace) : Prop :=
    match seg with
    | [] => True
    | e :: r => exists m, lo <= m /\ ev_rec k lo m e /\ Just (k + ntok [e]) m r
    end.
End Seg.

(** every non-empty variable cell is the cell of a name in scope of a live frame, or a result slot *)
Definition Cover_at (tr:trace) (x:lentry) : Prop :=
  forall o p t, In (o,p,t) (sm (st tr (en x))) -> Nat.odd o = true ->
    named_cell (efr x) (evms x) o = true \/ exists r, In r (esl x) /\ o = vobj r.

(** the log, oldest first: the segment between two entries is justified at the position of the later one *)
Fixpoint A_log (w:facts) (lit sn:nat) (sig:nat -> node) (tr:trace) (n0:nat) (L:list lentry) : Prop :=
  match L with
  | [] => True
  | x :: r => let seg := firstn (en x - n0) (skipn n0 tr) in
      length (efr x) = length (evms x) /\
      Just w lit sn (epos x) (efr x) (evms x) sig (ntok (firstn n0 tr)) 0 seg /\ A_log w lit sn sig tr (en x) r
  end.

Definition run_tr (Q:prog) (entry fuel:nat) (chs:list nat) : trace := rev (evs (snd (fst (urun Q entry fuel chs)))).

Definition A_bridge : Prop := forall P entry m fuel chs,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let Q := res_prog P in
  A_log (facts_u Q no_dtor fuel m) (2 * (2 + snum_prog Q)) (snum_prog Q) (fun k => nth k (sigs_of Q entry fuel chs) (V HStat 2))
    (run_tr Q entry fuel chs) 0 (log_of Q entry fuel chs).
Definition Cover_run : Prop := forall P entry m fuel chs x,
  wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  In x (log_of (res_prog P) entry fuel chs) -> Cover_at (run_tr (res_prog P) entry fuel chs) x.

(* ====================================================================================================================================
   first lemmas
   ==================================================================================================================================== *)
Definition silent (e:event) : Prop := (forall a, In a (accs_e e) -> writes (snd a) = false) /\ (forall d s b, e <> EMake d s b).
Lemma reads_silent : forall l, silent (ERead l).
Proof. intro l. split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I.
  destruct I as [<-|I]; [reflexivity|]. apply in_map_iff in I as (p & <- & _). reflexivity. Qed.
Lemma adopt_silent : forall q x p v, silent (EAdopt q x p v).
Proof. intros. split; [intros a []|discriminate]. Qed.
(** the way to a place makes silent events only *)
Definition quietly (g g':ghost) : Prop := exists l, evs g' = rev l ++ evs g /\ Forall silent l.
Lemma quietly_refl : forall g, quietly g g. Proof. intro g. exists []. split; [reflexivity|constructor]. Qed.
Lemma quietly_trans : forall a b c, quietly a b -> quietly b c -> quietly a c.
Proof. intros a b c (l & E & F) (l' & E' & F'). exists (l ++ l'). split; [rewrite E', E, rev_app_distr, app_assoc; reflexivity|].
  apply Forall_app. split; assumption. Qed.
Lemma quietly_emit : forall g l, Forall silent l -> quietly g (emit g l).
Proof. intros g l F. exists l. split; [reflexivity|exact F]. Qed.
Lemma tload_quiet : forall g lc g2 lc2, tload g lc = (g2, lc2) -> quietly g g2.
Proof. intros g lc g2 lc2 H. unfold tload in H. destruct (evl (tst (bks g)) lc) as [[q ?]|]; [|injection H as <- <-; apply quietly_refl].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection H as <- <-; apply quietly_refl].
  match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; apply quietly_refl|].
  cbv zeta in H. match type of H with (if ?c then _ else _) = _ => destruct c end.
  - injection H as <- <-. apply quietly_emit. constructor; [apply adopt_silent|constructor].
  - cbn [gfresh] in H. injection H as <- <-. unfold adopt. eapply quietly_trans; [|apply quietly_emit; constructor; [apply adopt_silent|constructor]].
    eapply quietly_trans; [|apply quietly_emit; constructor; [apply reads_silent|]].
    + exists []. split; [reflexivity|constructor].
    + match goal with |- context [tx ?x] => destruct (tx x) end; [constructor; [split; [intros a []|discriminate]|constructor]|constructor]. Qed.
Lemma tres_quiet : forall e pl g sg g1 lc r s1, tres e g pl sg = (g1, lc, r, s1) -> quietly g g1.
Proof. intros e. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 H; cbn [tres] in H.
  - injection H as <- <- <- <-. apply quietly_refl.
  - injection H as <- <- <- <-. apply quietly_refl.
  - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:E. specialize (IH _ _ _ _ _ _ E).
    destruct r0 as [[l orig]|]; [|injection H as <- <- <- <-; exact IH].
    destruct (cellv s0 l) as [[|[] [o0 p0] lam f]|]; try (injection H as <- <- <- <-; exact IH);
      (destruct (tload g0' lc0) as [g2 lc2] eqn:T; injection H as <- <- <- <-; exact (quietly_trans IH (tload_quiet _ _ T))). Qed.

(** silent events need no record: a segment goes through them with an empty interval each *)
Lemma silent_just : forall w lit sn q fs vms sig l r k lo, Forall silent l ->
  Just w lit sn q fs vms sig (k + ntok l) lo r -> Just w lit sn q fs vms sig k lo (l ++ r).
Proof. intros w lit sn q fs vms sig l r. induction l as [|e l IH]; intros k lo F J.
  - cbn [app]. unfold ntok in J. cbn in J. rewrite Nat.add_0_r in J. exact J.
  - inversion F as [|? ? [A B] F']; subst. cbn [app Just]. exists lo. split; [apply le_n|]. split.
    + split.
      * intros a I As. unfold asks in As. rewrite (A a I) in As. discriminate As.
      * intros d s b E. exfalso. exact (B d s b E).
    + apply IH; [exact F'|]. replace (k + ntok [e] + ntok l) with (k + ntok (e :: l)); [exact J|].
      unfold ntok. cbn [filter]. destruct (tokb e); cbn [length]; lia. Qed.

Lemma ends_silent : forall o, silent (EEnd o).
Proof. intro. split; [intros a []|discriminate]. Qed.
End WithTable.

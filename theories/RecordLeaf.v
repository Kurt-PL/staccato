(** RecordLeaf.v -- bridge A for every statement that is not compound and no call: the events that [atom] adds are justified ([RecordStatement.Just])
    from the records of the walk that are given as hypotheses.  The place loci come from [RecordPlaces.place_loc]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Trace TraceSem RecordDefs RecordStatement.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Section L.
  Variables (W:facts) (lit sn q:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (sig:nat -> node).
  (** an event that asks for no record *)
  Definition free (x:event) : Prop :=
    (forall a, In a (accs_e x) -> asks vms a = false) /\
    (forall d s b, x = EMake d s b -> needs_hold lit s b && rooted vms s = false).
  Lemma silent_free : forall x, silent x -> free x.
  Proof. intros x [A B]. split.
    - intros a I. unfold asks. rewrite (A a I). reflexivity.
    - intros d s b E. exfalso. exact (B d s b E). Qed.

  Lemma free_just : forall l r k lo, Forall free l -> Just W lit sn q fs vms sig (k + ntok l) lo r -> Just W lit sn q fs vms sig k lo (l ++ r).
  Proof. intros l r. induction l as [|x l IH]; intros k lo F J.
    - cbn [app]. unfold ntok in J. cbn in J. rewrite Nat.add_0_r in J. exact J.
    - inversion F as [|? ? [A B] F']; subst. cbn [app Just]. exists lo. split; [apply le_n|]. split.
      + split.
        * intros a I As. rewrite (A a I) in As. discriminate As.
        * intros d s b E H. rewrite (B d s b E) in H. discriminate H.
      + apply IH; [exact F'|]. replace (k + ntok [x] + ntok l) with (k + ntok (x :: l)); [exact J|].
        unfold ntok. cbn [filter]. destruct (tokb x); cbn [length]; lia. Qed.

  (** what the ghost [g'] adds to [g], in order *)
  Definition adds (g g':ghost) (l:list event) : Prop := evs g' = rev l ++ evs g.
  Lemma adds_refl : forall g, adds g g []. Proof. reflexivity. Qed.
  Lemma adds_emit : forall g l, adds g (emit g l) l. Proof. reflexivity. Qed.
  Lemma adds_trans : forall a b c l l', adds a b l -> adds b c l' -> adds a c (l ++ l').
  Proof. unfold adds. intros a b c l l' E E'. rewrite E', E, rev_app_distr, app_assoc. reflexivity. Qed.

  Definition Jd (g g':ghost) (k:nat) : Prop := exists l, adds g g' l /\ Just W lit sn q fs vms sig k 0 l.
  Lemma jd_free : forall g g' k l, adds g g' l -> Forall free l -> Jd g g' k.
  Proof. intros g g' k l A F. exists l. split; [exact A|]. rewrite <- (app_nil_r l). apply free_just; [exact F|exact I]. Qed.
  (** free events, one event with its records, free events *)
  Lemma jd_one : forall g g1 g2 g3 k pre x post m, adds g g1 pre -> Forall free pre -> adds g1 g2 [x] -> adds g2 g3 post -> Forall free post ->
    ev_rec W lit sn q fs vms sig (k + ntok pre) 0 m x -> Jd g g3 k.
  Proof. intros g g1 g2 g3 k pre x post m A1 F1 A2 A3 F3 R. exists (pre ++ x :: post). split.
    - exact (adds_trans A1 (adds_trans A2 A3)).
    - apply free_just; [exact F1|]. cbn [Just]. exists m. split; [apply Nat.le_0_l|]. split; [exact R|].
      rewrite <- (app_nil_r post). apply free_just; [exact F3|exact I]. Qed.

  Lemma ends_free : forall l, Forall (fun x => exists o, x = EEnd o) l -> Forall free l.
  Proof. intros l H. eapply Forall_impl; [|exact H]. intros x (o & ->). apply silent_free, ends_silent. Qed.
  Lemma jd_gtemps : forall n0 g g' k, Jd g g' k -> ntok [] = 0 -> Jd g (gtemps n0 g') k.
  Proof. intros n0 g g' k (l & A & J) _. unfold gtemps.
    set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells g'))) (seq n0 (nv g' - n0)))).
    exists (l ++ ends). split; [exact (adds_trans A (adds_emit g' ends))|].
    assert (F : Forall free ends). { apply ends_free. apply Forall_forall. intros x I. apply in_map_iff in I as (c & <- & _). eauto. }
    clear A. revert J. generalize k 0. induction l as [|x r IH]; intros k0 lo J; cbn [app Just] in *.
    - rewrite <- (app_nil_r ends). apply free_just; [exact F|exact I].
    - destruct J as (m & L & R & J). exists m. split; [exact L|]. split; [exact R|]. apply IH, J. Qed.

  (* ---------- the accesses of one event ---------- *)
  Lemma asks_bare : forall c, asks vms (vloc_ c, KWrite) = false.
  Proof. intro c. unfold asks, bare_write. cbn [writes fst snd vloc_ andb].
    assert (O : Nat.odd (vobj c) = true).
    { unfold vobj. replace (2*c+1) with (1 + 2*c) by lia. rewrite Nat.odd_add_mul_2. reflexivity. }
    rewrite O. reflexivity. Qed.
  (** the recorded main accesses are enough: the intermediate loads are reads *)
  Lemma accs_recs : forall lo hi x, (forall a, In a (main_accs x) -> asks vms a = true -> acc_rec W sn q fs vms lo hi a) ->
    forall a, In a (accs_e x) -> asks vms a = true -> acc_rec W sn q fs vms lo hi a.
  Proof. intros lo hi x H a I As. unfold accs_e in I. apply in_flat_map in I as (b & Ib & I). destruct I as [<-|I]; [exact (H _ Ib As)|].
    apply in_map_iff in I as (p & <- & _). discriminate As. Qed.
  Definition rec_if (lo hi:nat) (a:locus*Trace.kind) : Prop := asks vms a = true -> acc_rec W sn q fs vms lo hi a.
  Definition make_if (k lo hi:nat) (src:locus) (b:tribe) : Prop :=
    needs_hold lit src b && rooted vms src = true -> make_rec W sn q fs vms lo hi (sig k) src b.

  Lemma ev_write : forall k m dst, rec_if 0 m (dst, KWrite) ->
    ev_rec W lit sn q fs vms sig k 0 m (EWrite dst) /\ ev_rec W lit sn q fs vms sig k 0 m (ETouch dst).
  Proof. intros k m dst H. split; (split; [|discriminate]); apply accs_recs; intros a [<-|[]]; exact H. Qed.
  Lemma ev_copy : forall k m src dst, rec_if 0 m (dst, KWrite) -> ev_rec W lit sn q fs vms sig k 0 m (ECopy src dst).
  Proof. intros k m src dst H. split; [|discriminate]. apply accs_recs. intros a [<-|[<-|[]]] As; [discriminate As|exact (H As)]. Qed.
  Lemma ev_move : forall k m src dst, rec_if 0 m (src, KXfer) -> rec_if 0 m (dst, KWrite) -> ev_rec W lit sn q fs vms sig k 0 m (EMove src dst).
  Proof. intros k m src dst A B. split; [|discriminate]. apply accs_recs. intros a [<-|[<-|[]]]; assumption. Qed.
  Lemma ev_make : forall k m dst src b, rec_if 0 m (src, mk b) -> rec_if 0 m (dst, KWrite) -> make_if k 0 m src b ->
    ev_rec W lit sn q fs vms sig k 0 m (EMake dst src b).
  Proof. intros k m dst src b A B C. split.
    - apply accs_recs. intros a [<-|[<-|[]]]; assumption.
    - intros d s x E H. injection E as <- <- <-. exact (C H). Qed.

  (* ---------- a value goes from one holder to another ---------- *)
  (** the kind with which it arrives *)
  Definition arrives (k:kd) (tk:option kd) : kd := kind_to k tk.
  Definition is_xfer (k:kd) (tk:option kd) : bool := is_transfer k tk.
  Definition is_decay (k:kd) (tk:option kd) : bool :=
    match k, arrives k tk with KR, _ | _, KR | KX, KX | KM, KM | KS, KS | KN, KN => false | _, _ => true end.
  Theorem move_just : forall src dst k0 tk k m,
    (is_xfer k0 tk = true -> rec_if 0 m (src, KXfer)) ->
    rec_if 0 m (dst, KWrite) ->
    (is_decay k0 tk = true -> rec_if 0 m ((fst src, snd src ++ [Dr]), mk (tribe_of (arrives k0 tk))) /\
                             make_if k 0 m (fst src, snd src ++ [Dr]) (tribe_of (arrives k0 tk))) ->
    (exists x, move_ev src dst k0 tk = [x] /\ ev_rec W lit sn q fs vms sig k 0 m x) \/
    (move_ev src dst k0 tk = [ERead src; EWrite dst] /\ free (ERead src) /\ ev_rec W lit sn q fs vms sig k 0 m (EWrite dst)).
  Proof.
    intros src dst k0 tk k m X D C.
    assert (Fr : free (ERead src)) by apply silent_free, reads_silent.
    assert (Wd : ev_rec W lit sn q fs vms sig k 0 m (EWrite dst)) by (apply (proj1 (ev_write k D))).
    unfold move_ev, is_xfer, is_transfer, is_decay, arrives, kind_to in *.
    destruct tk as [[]|]; destruct k0; cbn -[rec_if make_if ev_rec free] in *;
      try (right; split; [reflexivity|split; [exact Fr|exact Wd]]; fail);
      try (left; eexists; split; [reflexivity|]; apply ev_copy; exact D);
      try (left; eexists; split; [reflexivity|]; apply ev_move; [apply X; reflexivity|exact D]);
      (left; eexists; split; [reflexivity|]; destruct (C eq_refl) as [C1 C2]; apply ev_make; [exact C1|exact D|exact C2]). Qed.
  Lemma jd_move : forall g g1 src dst k0 tk k m pre,
    adds g g1 pre -> Forall free pre ->
    (is_xfer k0 tk = true -> rec_if 0 m (src, KXfer)) ->
    rec_if 0 m (dst, KWrite) ->
    (is_decay k0 tk = true -> rec_if 0 m ((fst src, snd src ++ [Dr]), mk (tribe_of (arrives k0 tk))) /\
                             make_if (k + ntok pre) 0 m (fst src, snd src ++ [Dr]) (tribe_of (arrives k0 tk))) ->
    Jd g (emit g1 (move_ev src dst k0 tk)) k.
  Proof.
    intros g g1 src dst k0 tk k m pre A F X D C.
    destruct (@move_just src dst k0 tk (k + ntok pre) m X D C) as [(x & E & R)|(E & Fr & R)]; rewrite E.
    - eapply jd_one with (post := []); [exact A|exact F|apply adds_emit|apply adds_refl|constructor|exact R].
    - eapply jd_one with (pre := pre ++ [ERead src]) (g1 := emit g1 [ERead src]) (g2 := emit (emit g1 [ERead src]) [EWrite dst]) (post := []).
      + exact (adds_trans A (adds_emit g1 [ERead src])).
      + apply Forall_app. split; [exact F|constructor; [exact Fr|constructor]].
      + apply adds_emit.
      + unfold emit. apply adds_refl.
      + constructor.
      + assert (N : ntok (pre ++ [ERead src]) = ntok pre) by (unfold ntok; rewrite filter_app; cbn; rewrite app_nil_r; reflexivity).
        rewrite N. exact R. Qed.
End L.
End WithTable.

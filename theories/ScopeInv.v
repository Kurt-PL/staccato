(** ScopeInv.v -- toward the scope invariant:
    1. every referent of a token is an object, so only an event with a bare destination can fill the cell of a variable ([fill_step]);
    2. a way that [Sem] can take, [tres] takes to the end ([tres_res]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceSem Custody PlaceLemma.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- 1 ---------- *)
Definition evenrefs (s:state) : Prop := forall u, Nat.even (fst (dsm s u)) = true.
Lemma eval_even : forall s sp p ds r, evenrefs s -> eval s sp p ds = Some r -> Nat.even (fst p) = true \/ negb (names sp) = true ->
  Nat.even (fst (fst r)) = true.
Proof. intros s sp. induction sp as [|x sp IH]; intros p ds r E H C; cbn [eval] in H.
  - injection H as <-. destruct C as [C|C]; [exact C|discriminate C].
  - destruct x as [f|].
    + apply (IH _ _ _ E H). destruct C as [C|C]; [left; exact C|right; exact C].
    + destruct (look (sm s) p) as [t|]; [|discriminate]. apply (IH _ _ _ E H). left. apply E. Qed.
Lemma plc_even : forall s l, evenrefs s -> Nat.even (fst l) = true \/ negb (names (snd l)) = true -> Nat.even (fst (plc s l)) = true.
Proof. intros s l E C. unfold plc. destruct (evl s l) as [[p ds]|] eqn:H; [|reflexivity]. unfold evl in H.
  exact (@eval_even s _ _ _ _ E H C). Qed.
(** a place of a locus that does not dereference is on the object that the locus starts at *)
Lemma eval_names : forall s sp p ds r, names sp = true -> eval s sp p ds = Some r -> fst (fst r) = fst p.
Proof. intros s sp. induction sp as [|x sp IH]; intros p ds r N H; cbn [eval] in H; [injection H as <-; reflexivity|].
  destruct x as [f|]; [|discriminate N]. rewrite (IH _ _ _ N H). reflexivity. Qed.

(** a vouched load that goes on from an object of its own *)
Definition own_cell (q:place) (via:locus) : bool := Nat.odd (fst via) && Nat.eqb (fst via) (fst q) && match snd via with [F _] => true | _ => false end.
(** what the events of a run satisfy: a source is an object or is reached through a dereference; a raw referent is an object; a vouched load
    replaces a reference in an object or in a cell that holds one *)
Definition ev_ok (s:state) (e:event) : Prop :=
  match e with
  | EMake _ src _ => Nat.even (fst src) = true \/ negb (names (snd src)) = true
  | EWild _ _ p => Nat.even (fst p) = true
  (* a vouched [$] replaces the reference where it lies; a vouched copy, and that by which a way that came back goes on, go into a temporary *)
  | EAdopt q x p via => Nat.even (fst p) = true /\ (tx x && negb (own_cell q via) = true -> Nat.even (fst q) = true) /\ (own_cell q via = true -> sm s <> [])
  | EPut q _ p => Nat.even (fst p) = true /\ Nat.even (fst q) = true
  | _ => True end.
(** the names that an event can fill: its destination where that dereferences nothing *)
Definition bare_dst (e:event) : list nat :=
  match e with
  | EMake dst _ _ | EWild dst _ _ | ECopy _ dst | EMove _ dst => if names (snd dst) then [fst dst] else []
  | EAdopt q x _ via => if tx x && negb (own_cell q via) then [] else [fst q]
  | _ => [] end.
Definition filled (s:state) (o:nat) : Prop := exists p t, In ((o,p),t) (sm s).

Lemma evenrefs_step : forall i e s, evenrefs s -> ev_ok s e -> evenrefs (exec1 i e s).
Proof. intros i e s E H u. destruct e; cbn [exec1 dsm]; try exact (E u); unfold upd; destruct (Nat.eqb u i); try exact (E u).
  - apply plc_even; assumption.
  - exact H.
  - exact (proj1 H).
  - exact (proj1 H). Qed.

Lemma put_dst : forall s dst o0 o p t, evenrefs s -> In ((o,p),t) (put (sm s) (plc s dst) o0) -> Nat.odd o = true ->
  filled s o \/ In o (if names (snd dst) then [fst dst] else []).
Proof. intros s dst o0 o p t E I Od. apply put_In in I as [I|[Q _]]; [left; exists p, t; exact I|]. right.
  assert (O : fst (plc s dst) = o) by (rewrite <- Q; reflexivity). destruct (names (snd dst)) eqn:N.
  - left. unfold plc in O. destruct (evl s dst) as [[q ds]|] eqn:H.
    + unfold evl in H. pose proof (@eval_names s _ _ _ _ N H) as K. cbn [fst] in K. congruence.
    + cbn [fst] in O. subst o. discriminate Od.
  - exfalso. assert (V : Nat.even (fst (plc s dst)) = true) by (apply plc_even; [exact E|right; rewrite N; reflexivity]).
    rewrite O, <- Nat.negb_odd, Od in V. discriminate V. Qed.
Lemma del_filled : forall s q o p t, In ((o,p),t) (del (sm s) q) -> filled s o.
Proof. intros s q o p t I. exists p, t. exact (del_In _ _ _ I). Qed.

(** only a bare destination fills the cell of a variable, and an end empties it *)
Theorem fill_step : forall i e s o, evenrefs s -> ev_ok s e -> Nat.odd o = true -> filled (exec1 i e s) o ->
  (filled s o \/ In o (bare_dst e)) /\ e <> EEnd o.
Proof. intros i e s o E H Od (p & t & I). destruct e; cbn [exec1 sm bare_dst] in *.
  - split; [exact (@put_dst _ _ _ _ _ _ E I Od)|discriminate].
  - split; [exact (@put_dst _ _ _ _ _ _ E I Od)|discriminate].
  - split; [exact (@put_dst _ _ _ _ _ _ E I Od)|discriminate].
  - split; [|discriminate]. apply put_In in I as [I|[Q _]].
    + left. exact (@del_filled _ _ _ _ _ I).
    + assert (I2 : In ((o,p),t) (put (sm s) (plc s dst) (Some t))) by (rewrite Q; unfold put; left; reflexivity).
      exact (@put_dst _ _ _ _ _ _ E I2 Od).
  - split; [left; exact (@del_filled _ _ _ _ _ I)|discriminate].
  - split; [left; exists p, t; exact I|discriminate].
  - split; [|discriminate]. apply put_In in I as [I|[Q _]]; [left; exists p, t; exact I|].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:Tx end; [left|right; left; rewrite <- Q; reflexivity].
    destruct H as [_ [H _]]. pose proof (H Tx) as V.
    exfalso. rewrite <- Q in V. cbn [fst] in V. rewrite <- Nat.negb_odd, Od in V. discriminate V.
  - split; [|discriminate]. apply put_In in I as [I|[Q _]]; [left; exists p, t; exact I|].
    exfalso. destruct H as [_ V]. rewrite <- Q in V. cbn [fst] in V. rewrite <- Nat.negb_odd, Od in V. discriminate V.
  - split; [left; exists p, t; exact I|discriminate].
  - unfold wipe in I. apply filter_In in I as [I N]. split; [left; exists p, t; exact I|]. intro Q. injection Q as ->.
    unfold isunder, under in N. cbn [fst snd] in N. rewrite Nat.eqb_refl in N. cbn [strip] in N. discriminate N. Qed.

(** the temporaries of the loads ([own_p]): filled at the path [0], where a variable cell is filled at [] *)
Definition dst0 (dst:locus) : list nat := match snd dst with [F 0] => [fst dst] | _ => [] end.
Definition own_of (e:event) : list nat :=
  match e with
  | EMake dst _ _ | EWild dst _ _ | ECopy _ dst | EMove _ dst => dst0 dst
  | EAdopt q x _ via => if tx x && negb (own_cell q via) then [] else match snd q with [0] => [fst q] | _ => [] end
  | _ => [] end.
Lemma own_sub : forall e o, In o (own_of e) -> In o (bare_dst e).
Proof. intros e o. assert (D : forall dst, In o (dst0 dst) -> In o (if names (snd dst) then [fst dst] else [])).
  { intros [d sp]. unfold dst0. cbn [fst snd]. destruct sp as [|[[|f]|] [|x r]]; try (intros []; fail). exact (fun H => H). }
  destruct e; cbn [own_of bare_dst]; try exact (D _); try (intros []; fail).
  match goal with |- context [if ?c then _ else _] => destruct c end; [intros []|]. destruct (snd q) as [|[|n] [|y r]]; try (intros []; fail). exact (fun H => H). Qed.
Definition nown (s:state) : Prop := forall o t, Nat.odd o = true -> ~ In ((o,[0]),t) (sm s).
Lemma names_len : forall s sp p ds, names sp = true -> exists p' ds', eval s sp p ds = Some ((fst p, p'), ds') /\ length p' = length (snd p) + length sp.
Proof. intro s. induction sp as [|[f|] sp IH]; intros p ds N; [exists (snd p), ds; split; [destruct p; reflexivity|cbn; lia]| |discriminate N].
  cbn [eval]. destruct (IH (papp p [f]) ds N) as (p' & ds' & A & B). exists p', ds'. split; [exact A|]. rewrite B. unfold papp. cbn [snd]. rewrite length_app. cbn. lia. Qed.
Lemma put_own : forall s dst o0 o t, evenrefs s -> In ((o,[0]),t) (put (sm s) (plc s dst) o0) -> Nat.odd o = true ->
  In ((o,[0]),t) (sm s) \/ In o (dst0 dst).
Proof. intros s dst o0 o t E I Od. apply put_In in I as [I|[Q _]]; [left; exact I|]. right.
  destruct (names (snd dst)) eqn:N.
  - unfold plc, evl in Q. destruct (@names_len s (snd dst) (fst dst,[]) [] N) as (p' & ds' & A & B). rewrite A in Q. cbn [fst snd length] in *.
    injection Q as Qo Qp. subst p' o. unfold dst0. destruct dst as [d sp]. cbn [fst snd] in *. destruct sp as [|[f|] [|x r]]; try discriminate B; try discriminate N.
    cbn in A. injection A as Qf _. subst f. left. reflexivity.
  - exfalso. assert (V : Nat.even (fst (plc s dst)) = true) by (apply plc_even; [exact E|right; rewrite N; reflexivity]).
    rewrite <- Q in V. cbn [fst] in V. rewrite <- Nat.negb_odd, Od in V. discriminate V. Qed.
Theorem own_step : forall i e s o t, evenrefs s -> ev_ok s e -> Nat.odd o = true -> In ((o,[0]),t) (sm (exec1 i e s)) ->
  (In ((o,[0]),t) (sm s) \/ In o (own_of e)) /\ e <> EEnd o.
Proof. intros i e s o t E H Od I. destruct e; cbn [exec1 sm own_of] in *.
  - split; [exact (@put_own _ _ _ _ _ E I Od)|discriminate].
  - split; [exact (@put_own _ _ _ _ _ E I Od)|discriminate].
  - split; [exact (@put_own _ _ _ _ _ E I Od)|discriminate].
  - split; [|discriminate]. apply put_In in I as [I|[Q _]].
    + left. exact (del_In _ _ _ I).
    + assert (I2 : In ((o,[0]),t) (put (sm s) (plc s dst) (Some t))) by (rewrite Q; unfold put; left; reflexivity).
      exact (@put_own _ _ _ _ _ E I2 Od).
  - split; [left; exact (del_In _ _ _ I)|discriminate].
  - split; [left; exact I|discriminate].
  - split; [|discriminate]. apply put_In in I as [I|[Q _]]; [left; exact I|].
    match goal with |- context [if ?c then _ else _] => destruct c eqn:Tx end; [|right; rewrite <- Q; left; reflexivity].
    destruct H as [_ [H _]]. pose proof (H Tx) as V. exfalso. rewrite <- Q in V. cbn [fst] in V. rewrite <- Nat.negb_odd, Od in V. discriminate V.
  - split; [|discriminate]. apply put_In in I as [I|[Q _]]; [left; exact I|].
    exfalso. destruct H as [_ V]. rewrite <- Q in V. cbn [fst] in V. rewrite <- Nat.negb_odd, Od in V. discriminate V.
  - split; [left; exact I|discriminate].
  - unfold wipe in I. apply filter_In in I as [I N]. split; [left; exact I|]. intro Q. injection Q as ->.
    unfold isunder, under in N. cbn [fst snd] in N. rewrite Nat.eqb_refl in N. cbn [strip] in N. discriminate N. Qed.

(* ---------- 2 ---------- *)

(** the run of [Sem] takes the way [pl] from [s]: then [tres] takes it to the end, to the same location, from any state with the same memory *)
Theorem tres_res : forall e pl s r s', res_old e pl s = (Some r, s') -> forall g sg, same_mem s sg ->
  exists g1 lc, tres e g pl sg = (g1, lc, Some (fst (fst r), snd r), sg).
Proof. intros e. induction pl as [o p|v p|c IH p]; intros s r s' H g sg M; cbn [res_old] in H; cbn [tres].
  - exists g, (oobj (if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid s) then stid o else 0), fields p).
    destruct (in_force e o) eqn:F.
    + destruct (alook (eo e) o) as [oid|]; [|discriminate H]. unfold mret in H. injection H as <- _. reflexivity.
    + destruct (isstatn o); [|discriminate H]. unfold mbind, mget in H. destruct (Nat.ltb (stid o) (litid s)) eqn:L; [|discriminate H].
      unfold mret in H. injection H as <- _. destruct M as (_ & _ & _ & Ml & _). rewrite Ml, L. reflexivity.
  - unfold mbind at 1 in H. destruct (rd e v false s) as [[[x e']|] s1] eqn:R; [|discriminate H]. cbn [fst] in H.
    destruct (@rd_spec _ _ _ _ _ _ R) as (E & _ & _). destruct (@thru_spec _ _ _ _ _ H) as (k & oid & p0 & lam & f & -> & K & A & _).
    assert (B : snd r = f). { cbn [thru] in H. destruct k; try contradiction; unfold mbind, getobj in H; destruct (alook (objt s1) oid) as [ob|]; try discriminate H; destruct (alive ob); try discriminate H; injection H as <- _; reflexivity. }
    rewrite E. exists g, (vobj (vc g v), Dr :: fields p). rewrite A, B. destruct k; solve [reflexivity|contradiction].
  - unfold mbind at 1 in H. destruct (res_old e c s) as [[le|] s1] eqn:Rc; [|discriminate H].
    destruct (IH _ _ _ Rc g sg M) as (g1 & lc & T). rewrite T.
    pose proof (@res_old_mem _ _ _ _ _ Rc) as M1.
    unfold mbind at 1 in H. destruct (getobj (fst (fst (fst le))) s1) as [[ob|] s2] eqn:Gt; [|discriminate H].
    assert (Gs : alook (objt s1) (fst (fst (fst le))) = Some ob /\ s2 = s1).
    { unfold getobj in Gt. destruct (alook (objt s1) (fst (fst (fst le)))) eqn:A; [|discriminate Gt]. injection Gt as <- <-. split; reflexivity. }
    destruct Gs as [Ob ->]. destruct (alive ob) eqn:Al; cbn [negb] in H; [|discriminate H].
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|k0 l0 lam0 f0]|] eqn:Pl; try discriminate H.
    set (q := VRef k0 l0 lam0 f0) in *.
    assert (Cv : cellv sg (fst (fst le)) = Some q).
    { assert (O : objt sg = objt s1) by (destruct M as (A & _), M1 as (B & _); congruence).
      unfold cellv. rewrite O, Ob, Al. exact Pl. }
    unfold mbind at 1 in H. destruct (tick s1) as [[t|] s3]; [|discriminate H].
    unfold mbind at 1 in H. destruct (add_use (isX q) t (vlam q) s3) as [[u|] s4]; [|discriminate H].
    unfold mbind at 1 in H. destruct (thru q p s4) as [[r0|] s5] eqn:Th; [|discriminate H]. unfold mret in H. injection H as <- _.
    destruct (@thru_spec _ _ _ _ _ Th) as (k & oid & p0 & lam & f & Q & K & A & _). unfold q in Q. injection Q as -> -> -> ->.
    assert (B : snd r0 = f). { unfold q in Th. cbn [thru] in Th. destruct k; try contradiction; unfold mbind, getobj in Th; destruct (alook (objt s4) oid) as [ob1|]; try discriminate Th; destruct (alive ob1); try discriminate Th; injection Th as <- _; reflexivity. }
    rewrite Cv. unfold q. destruct (tload g1 lc) as [g2 lc2]. cbn [fst snd]. rewrite A, B.
    exists g2, (fst lc2, snd lc2 ++ Dr :: fields p). destruct k; solve [reflexivity|contradiction]. Qed.

End WithTable.

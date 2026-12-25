(** LeadsMap.v -- [Rule.leads] along a map of positions, of blocks and of frames.  A step of the first facts is a step of the second, or none where
    the map takes both ends to one position. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule.
Import ListNotations.
Set Implicit Arguments.

Section Map.
  Variables (x y:facts) (pos beta psi : nat -> nat).
  (** [p] is the last position with its image *)
  Definition lastp (p:nat) : Prop := pos (S p) = S (pos p).
  Record wmap : Prop := {
    w_next : forall p, p < fpos x -> pos (S p) = pos p \/ lastp p /\ pos p < fpos y;
    w_also : forall p q, In (Also p q) (falt x) -> lastp p /\ In (Also (pos p) (pos q)) (falt y);
    w_goto : forall p q, In (Goto p q) (falt x) -> lastp p /\ In (Goto (pos p) (pos q)) (falt y);
    w_leave : forall p f l, In (Leave p f l) (falt x) -> In (Leave (pos p) (psi f) l) (falt y);
    w_catch : forall i f l q, In (Catch i f l q) (falt x) -> In (Catch (beta i) (psi f) l (pos q)) (falt y) /\
                bs (blook y (beta i)) = pos (bs (blook x i)) /\ be (blook y (beta i)) = pos (be (blook x i));
    w_mono : forall p q, p <= q -> pos p <= pos q;
    (* what [y] says of the image of a last position, [x] says of it *)
    w_left : forall p, lastp p -> left y (pos p) -> left x p;
    w_jump : forall p q, lastp p -> In (Goto (pos p) q) (falt y) -> exists q0, In (Goto p q0) (falt x);
    w_loop : forall b, bloop (blook x b) = true -> bloop (blook y (beta b)) = true /\ lastp (be (blook x b)) /\ lastp (pred (bs (blook x b))) /\
                1 <= bs (blook x b) /\ bs (blook y (beta b)) = pos (bs (blook x b)) /\ be (blook y (beta b)) = pos (be (blook x b)) }.
  Hypothesis M : wmap.

  Lemma lastp_lt : forall p q, lastp p -> pos q <= pos p -> q <= p.
  Proof. intros p q L H. destruct (le_lt_dec q p) as [G|G]; [exact G|]. exfalso. pose proof (w_mono M G) as W. unfold lastp in L. lia. Qed.
  Lemma within_back : forall b a, bloop (blook x b) = true -> within_b y (beta b) (pos a) -> within_b x b a.
  Proof. intros b a L [A B]. destruct (w_loop M b L) as (_ & Le & Lb & P & Es & Ee). rewrite Es in A. rewrite Ee in B. split; [|exact (@lastp_lt _ _ Le B)].
    destruct (le_lt_dec (bs (blook x b)) a) as [G|G]; [exact G|]. exfalso. assert (H : a <= pred (bs (blook x b))) by lia. pose proof (w_mono M H) as W.
    unfold lastp in Lb. replace (S (pred (bs (blook x b)))) with (bs (blook x b)) in Lb by lia. lia. Qed.
  Lemma step_map : forall a p q, goes x a p q -> clos_refl_trans nat (goes y (pos a)) (pos p) (pos q).
  Proof. intros a p q G. destruct G as [p L N J|p q I N|p q I N|p f l i l' q I C E W|b q L N Na En].
    - destruct (w_next M L) as [Q|[Q Lt]]; [rewrite Q; apply rt_refl|]. pose proof Q as Q0. unfold lastp in Q0. rewrite Q0. apply rt_step. apply g_next; [exact Lt|intro Z; exact (N (@w_left M _ Q Z))|].
      intros r Z. destruct (@w_jump M _ r Q Z) as (r0 & Z0). exact (J _ Z0).
    - destruct (w_also M _ _ I) as [Q I']. apply rt_step. apply g_also; [exact I'|intro Z; exact (N (@w_left M _ Q Z))].
    - destruct (w_goto M _ _ I) as [Q I']. apply rt_step. apply g_goto; [exact I'|intro Z; exact (N (@w_left M _ Q Z))].
    - destruct (w_catch M _ _ _ _ C) as (C' & Es & Ee). apply rt_step. eapply g_leave; [exact (w_leave M _ _ _ I)|exact C'|exact E|].
      destruct W as [W1 W2]. split; rewrite ?Es, ?Ee; apply (w_mono M); assumption.
    - destruct (w_loop M b L) as (L' & Le & Lb & P & Es & Ee). rewrite <- Ee. apply rt_step. apply g_lap; [exact L'|rewrite Ee; intro Z; exact (N (@w_left M _ Le Z))|intro Z; exact (Na (@within_back _ _ L Z))|].
      destruct En as [->|[I [W1 W2]]]; [left; symmetry; exact Es|right].
      assert (I' : In (Also (pos (pred (bs (blook x b)))) (pos q)) (falt y) \/ In (Goto (pos (pred (bs (blook x b)))) (pos q)) (falt y))
        by (destruct I as [I|I]; [left; exact (proj2 (w_also M _ _ I))|right; exact (proj2 (w_goto M _ _ I))]). split.
      + rewrite Es. replace (pred (pos (bs (blook x b)))) with (pos (pred (bs (blook x b)))); [exact I'|]. unfold lastp in Lb.
        replace (S (pred (bs (blook x b)))) with (bs (blook x b)) in Lb by lia. lia.
      + split; rewrite ?Es, ?Ee; apply (w_mono M); assumption. Qed.
  Theorem leads_map : forall p a, leads x p a -> leads y (pos p) (pos a).
  Proof. intros p a H. unfold leads in *. generalize dependent H. generalize a at 2 4. intros z H.
    induction H as [u v S|u|u v w _ IH1 _ IH2]; [exact (step_map S)|apply rt_refl|eapply rt_trans; eassumption]. Qed.
End Map.

Lemma leads_same : forall x y, fpos x = fpos y -> fblk x = fblk y -> falt x = falt y -> forall p a, leads x p a -> leads y p a.
Proof. intros x y P B T p a H. unfold leads in *. generalize dependent H. generalize a at 2 4. intros z H.
  assert (K : forall b, blook y b = blook x b) by (intro b; unfold blook; rewrite B; reflexivity).
  assert (N : forall q, left y q -> left x q) by (intros q Z; unfold left in *; rewrite T; exact Z).
  induction H as [u v G|u|u v w _ IH1 _ IH2]; [|apply rt_refl|eapply rt_trans; eassumption]. apply rt_step.
  destruct G as [u L M J|u q I M|u q I M|u f l i l' q I C E W|b q L M Na En].
  - apply g_next; [rewrite <- P; exact L|auto|rewrite <- T; exact J].
  - apply g_also; [rewrite <- T; exact I|auto].
  - apply g_goto; [rewrite <- T; exact I|auto].
  - eapply g_leave; [rewrite <- T; exact I|rewrite <- T; exact C|exact E|]. unfold within_b. rewrite K. exact W.
  - rewrite <- (K b) in *. apply g_lap; [exact L|auto| |].
    + intro Z. apply Na. unfold within_b in *. rewrite <- K. exact Z.
    + unfold enters, within_b in *. rewrite K, <- T in *. exact En. Qed.

(** the converse, where the second facts are the first renamed: positions by a strictly increasing map, with places in the gaps where nothing is
    noted; the entries are the images of the entries *)
Definition rway (pos beta psi : nat -> nat) (r:way) : way :=
  match r with
  | Also p q => Also (pos p) (pos q) | Goto p q => Goto (pos p) (pos q) | Leave p f l => Leave (pos p) (psi f) l | Stop p => Stop (pos p)
  | Catch i f l q => Catch (beta i) (psi f) l (pos q) | Stay b s => Stay (beta b) (pos s)
  | Born f o b s => Born (psi f) o (beta b) (pos s) | Ends f o p => Ends (psi f) o (pos p) end.
Section Back.
  Variables (x y:facts) (pos beta psi : nat -> nat).
  Hypothesis Ps : forall p q, p < q -> pos p < pos q.
  Hypothesis Fi : forall f g, psi f = psi g -> f = g.
  Hypothesis Bi : forall i j, beta i = beta j -> i = j.
  Hypothesis At : falt y = map (rway pos beta psi) (falt x).
  Hypothesis Ep : fpos y = pos (fpos x).
  (** the blocks that the entries name, and the loops *)
  Definition same_blk (i:nat) : Prop := bloop (blook y (beta i)) = bloop (blook x i) /\ bs (blook y (beta i)) = pos (bs (blook x i)) /\ be (blook y (beta i)) = pos (be (blook x i)).
  Hypothesis Ct : forall i f l q, In (Catch i f l q) (falt x) -> same_blk i.
  Hypothesis Lo : forall j, bloop (blook y j) = true -> exists i, j = beta i /\ same_blk i /\ S (pos (pred (bs (blook x i)))) = pos (bs (blook x i)) /\ 1 <= bs (blook x i).

  Lemma pos_le : forall p q, pos p <= pos q <-> p <= q.
  Proof. intros p q. split; intro H.
    - destruct (le_lt_dec p q) as [G|G]; [exact G|]. apply Ps in G. lia.
    - destruct (Nat.eq_dec p q) as [->|N]; [apply le_n|]. assert (G : p < q) by lia. apply Ps in G. lia. Qed.
  Lemma pos_inj : forall p q, pos p = pos q -> p = q.
  Proof. intros p q H. apply Nat.le_antisymm; apply pos_le; lia. Qed.
  Lemma left_back : forall p, left x p <-> left y (pos p).
  Proof. intro p. unfold left. rewrite At. split.
    - intros [I|(f & l & I)]; [left|right; exists (psi f), l]; apply in_map_iff; (eexists; split; [|exact I]); reflexivity.
    - intros [I|(f & l & I)]; apply in_map_iff in I as (r & E & I); destruct r; try discriminate E; injection E; intros.
      + left. match goal with H : pos _ = pos p |- _ => apply pos_inj in H; subst end. exact I.
      + right. match goal with H : pos _ = pos p |- _ => apply pos_inj in H; subst end. eauto. Qed.
  Lemma left_img : forall q, left y q -> exists p, q = pos p.
  Proof. intros q. unfold left. rewrite At. intros [I|(f & l & I)]; apply in_map_iff in I as (r & E & I); destruct r; try discriminate E; injection E; intros; subst; eauto. Qed.
  Theorem leads_back : forall s a, leads y (pos s) (pos a) -> leads x s a.
  Proof. intros s a H.
    assert (Inv : forall q, clos_refl_trans nat (goes y (pos a)) (pos s) q ->
              exists n, clos_refl_trans nat (goes x a) s n /\ (q = pos n \/ (pos n < q < pos (S n) /\ goes x a n (S n)))).
    { intros q Hq. apply clos_rt_rtn1 in Hq. induction Hq as [|q q' G _ IH]; [exists s; split; [apply rt_refl|left; reflexivity]|].
      destruct IH as (n & P & [->|[Lq Gn]]).
      - (* from the image of [n] *)
        assert (St : forall z, goes x a n z -> q' = pos z -> exists n0, clos_refl_trans nat (goes x a) s n0 /\ (q' = pos n0 \/ (pos n0 < q' < pos (S n0) /\ goes x a n0 (S n0)))).
        { intros z Gz ->. exists z. split; [eapply rt_trans; [exact P|apply rt_step; exact Gz]|left; reflexivity]. }
        remember (pos n) as pn eqn:En. destruct G as [q Lq A B|q q' I A|q q' I A|q f l i l' q' I C E W|j q' Lj A Na En'].
        + subst q. assert (Gs : goes x a n (S n)).
          { apply g_next; [|intro Z; apply A, left_back; exact Z|intros z Z; apply (B (pos z)); rewrite At; apply in_map_iff; eexists; split; [|exact Z]; reflexivity].
            rewrite Ep in Lq. destruct (le_lt_dec (fpos x) n) as [G|G]; [apply pos_le in G; lia|exact G]. }
          pose proof (Ps (Nat.lt_succ_diag_r n)) as Q. destruct (Nat.eq_dec (S (pos n)) (pos (S n))) as [E|N]; [exact (St _ Gs E)|].
          exists n. split; [exact P|right]. split; [lia|exact Gs].
        + rewrite At in I. apply in_map_iff in I as (r & E & I). destruct r as [p z|p z|p f l|p|i f l z|b0 s0|f9 o9 b9 s9|f9 o9 p9]; try discriminate E. injection E as E1 E2.
          assert (p = n) as -> by (apply pos_inj; congruence). apply (St z); [|symmetry; exact E2]. apply g_also; [exact I|]. intro Z. apply A. subst q. apply left_back. exact Z.
        + rewrite At in I. apply in_map_iff in I as (r & E & I). destruct r as [p z|p z|p f l|p|i f l z|b0 s0|f9 o9 b9 s9|f9 o9 p9]; try discriminate E. injection E as E1 E2.
          assert (p = n) as -> by (apply pos_inj; congruence). apply (St z); [|symmetry; exact E2]. apply g_goto; [exact I|]. intro Z. apply A. subst q. apply left_back. exact Z.
        + rewrite At in I, C. apply in_map_iff in I as (r & Er & I). destruct r as [p z|p z|p f0 l0|p|i0 f0 l0 z|b0 s0|f9 o9 b9 s9|f9 o9 p9]; try discriminate Er. injection Er as E1 E2 E3.
          apply in_map_iff in C as (r & Er & C). destruct r as [p1 z|p1 z|p1 f1 l1|p1|i1 f1 l1 z|b0 s0|f9 o9 b9 s9|f9 o9 p9]; try discriminate Er. injection Er as E4 E5 E6 E7.
          assert (p = n) as -> by (apply pos_inj; congruence). assert (f1 = f0) as -> by (apply Fi; congruence). subst l0 l1 i q'.
          destruct (Ct _ _ _ _ C) as (_ & Es & Ee). apply (St z); [|reflexivity]. eapply g_leave; [exact I|exact C|exact E|].
          unfold within_b in *. rewrite Es, Ee in W. subst q. destruct W as [W1 W2]. split; apply pos_le; assumption.
        + destruct (Lo j Lj) as (i & -> & (Eb & Es & Ee) & Sp & B1). rewrite Ee in En. apply pos_inj in En. subst n.
          assert (Wi : forall z, within_b y (beta i) (pos z) <-> within_b x i z) by (intro z; unfold within_b; rewrite Es, Ee, !pos_le; reflexivity).
          assert (Q : exists z, q' = pos z /\ enters x i z).
          { destruct En' as [->|[I W]]; [exists (bs (blook x i)); split; [exact Es|left; reflexivity]|].
            rewrite Es in I. replace (pred (pos (bs (blook x i)))) with (pos (pred (bs (blook x i)))) in I by lia. rewrite At in I.
            assert (Q : exists z, q' = pos z /\ (In (Also (pred (bs (blook x i))) z) (falt x) \/ In (Goto (pred (bs (blook x i))) z) (falt x))).
            { destruct I as [I|I]; apply in_map_iff in I as (r & E & I); destruct r as [p z|p z|p f0 l0|p|i0 f0 l0 z|b0 s0|f9 o9 b9 s9|f9 o9 p9]; try discriminate E; injection E as E1 E2;
                apply pos_inj in E1; subst p; exists z; (split; [symmetry; exact E2|auto]). }
            destruct Q as (z & -> & Q). exists z. split; [reflexivity|right]. split; [exact Q|apply Wi; exact W]. }
          destruct Q as (z & -> & Q). apply (St z); [|reflexivity]. apply g_lap; [congruence|intro Z; apply A; rewrite Ee; apply left_back; exact Z|intro Z; apply Na, Wi; exact Z|exact Q].
      - (* in a gap *)
        assert (No : forall p, q <> pos p).
        { intros p ->. destruct (le_lt_dec p n) as [K|K]; [apply pos_le in K; lia|]. assert (K' : S n <= p) by lia. apply pos_le in K'. lia. }
        destruct G as [q _ _ _|q q' I _|q q' I _|q f l i l' q' I _ _ _|j q' Lj _ _ _].
        + destruct (Nat.eq_dec (S q) (pos (S n))) as [E|N]; [exists (S n); split; [eapply rt_trans; [exact P|apply rt_step; exact Gn]|left; exact E]|].
          exists n. split; [exact P|right]. split; [lia|exact Gn].
        + exfalso. rewrite At in I. apply in_map_iff in I as (r & E & _). destruct r; try discriminate E. injection E as E _. exact (No _ (eq_sym E)).
        + exfalso. rewrite At in I. apply in_map_iff in I as (r & E & _). destruct r; try discriminate E. injection E as E _. exact (No _ (eq_sym E)).
        + exfalso. rewrite At in I. apply in_map_iff in I as (r & E & _). destruct r; try discriminate E. injection E as E _ _. exact (No _ (eq_sym E)).
        + exfalso. destruct (Lo j Lj) as (i & -> & (_ & _ & Ee) & _). exact (No _ Ee). }
    destruct (Inv (pos a) H) as (n & P & [E|[[L1 L2] _]]).
    - apply pos_inj in E. subst n. exact P.
    - exfalso. destruct (le_lt_dec a n) as [G|G]; [apply pos_le in G; lia|]. assert (G' : S n <= a) by lia. apply pos_le in G'. lia. Qed.
End Back.

(** one more block that catches, with a place behind all else: before that place nothing changes *)
Lemma leads_drop : forall y z i f l q, fpos z = fpos y -> fblk z = fblk y -> falt z = Catch i f l q :: falt y ->
  (forall r, In r (falt z) -> match r with Also a b | Goto a b => a <= b | Catch j _ _ b => be (blook z j) <= b | _ => True end) ->
  forall s a, a < q -> leads z s a -> leads y s a.
Proof. intros y z i f l q Ep Eb Ea Up s a La H.
  assert (K : forall b, blook z b = blook y b) by (intro b; unfold blook; rewrite Eb; reflexivity).
  assert (Lf : forall p, left z p <-> left y p).
  { intro p. unfold left. rewrite Ea. cbn [In]. split; (intros [I|(g & m & I)]; [left|right; exists g, m]); repeat match goal with H : _ \/ _ |- _ => destruct H end; try discriminate; auto. }
  assert (Inv : forall p, clos_refl_trans nat (goes z a) s p -> clos_refl_trans nat (goes y a) s p \/ a < p).
  { intros p Hp. apply clos_rt_rtn1 in Hp. induction Hp as [|p p' G _ IH]; [left; apply rt_refl|].
    destruct IH as [P|L].
    - assert (St : goes y a p p' -> clos_refl_trans nat (goes y a) s p' \/ a < p') by (intro Q; left; eapply rt_trans; [exact P|apply rt_step; exact Q]).
      destruct G as [p Lp A B|p p' I A|p p' I A|p g m j m' p' I C E W|b p' Lb A Na En].
      + apply St, g_next; [rewrite <- Ep; exact Lp|rewrite <- Lf; exact A|]. intros r I. apply (B r). rewrite Ea. right. exact I.
      + rewrite Ea in I. destruct I as [I|I]; [discriminate I|]. apply St, g_also; [exact I|rewrite <- Lf; exact A].
      + rewrite Ea in I. destruct I as [I|I]; [discriminate I|]. apply St, g_goto; [exact I|rewrite <- Lf; exact A].
      + rewrite Ea in I, C. destruct I as [I|I]; [discriminate I|]. destruct C as [C|C]; [injection C as <- <- <- <-; right; exact La|].
        apply St. eapply g_leave; [exact I|exact C|exact E|]. unfold within_b in *. rewrite <- K. exact W.
      + rewrite !K in *. apply St. apply g_lap; [exact Lb|rewrite <- Lf; exact A|unfold within_b in *; rewrite <- K; exact Na|].
        unfold enters, within_b in *. rewrite K, Ea in En. destruct En as [En|[I W]]; [left; exact En|right]. split; [|exact W].
        destruct I as [[I|I]|[I|I]]; try discriminate I; auto.
    - right. destruct G as [p Lp A B|p p' I A|p p' I A|p g m j m' p' I C E W|b p' Lb A Na En].
      + lia.
      + pose proof (Up _ I) as Q. cbn beta iota in Q. lia.
      + pose proof (Up _ I) as Q. cbn beta iota in Q. lia.
      + pose proof (Up _ C) as Q. cbn beta iota in Q. unfold within_b in W. lia.
      + unfold within_b in Na. destruct En as [->|[_ W]]; [lia|]. unfold within_b in W. lia. }
  destruct (Inv a H) as [P|L]; [exact P|lia]. Qed.

(** Renaming.v -- (6)-(8) do not change under a renaming that keeps order and nesting: of nodes and loci (injective), of positions, block ids and
    access indices (strictly increasing).  A statement about facts alone. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(** [h] of the facts [wi] can be disturbed by [a] at all: (7) asks it of the loci and of the two strengths.  (Nothing below unfolds what (7) asks
    beyond [disturbs_needs]: if (7) is weakened, the witness has to provide for fewer pairs) *)
Definition may_disturb (h:hold) (a:access) : Prop :=
  s4_overlap (abase a) (apath a) (hbase h) (hpath h) = true /\ clash (amode a) (htr h) = true.
Lemma disturbs_needs : forall w h i a, disturbs w h i a -> may_disturb h a.
Proof. intros w h i a (O & _ & _ & S & _). split; assumption. Qed.
Definition strict (f:nat -> nat) : Prop := forall x y, x < y -> f x < f y.
Lemma strict_lt : forall f, strict f -> forall x y, f x < f y <-> x < y.
Proof. intros f S x y. split; [|apply S]. intro H. destruct (lt_eq_lt_dec x y) as [[L|E]|G]; [exact L|subst; lia|apply S in G; lia]. Qed.
Lemma strict_le : forall f, strict f -> forall x y, f x <= f y <-> x <= y.
Proof. intros f S x y. pose proof (strict_lt S y x). lia. Qed.
Lemma strict_eq : forall f, strict f -> forall x y, f x = f y <-> x = y.
Proof. intros f S x y. split; [|congruence]. intro H. pose proof (strict_le S x y). pose proof (strict_le S y x). lia. Qed.

Section Ren.
  Variables (rh : hid -> hid) (rb : base -> base) (phi beta iota : nat -> nat).
  Hypothesis rh_inj : forall a b, rh a = rh b -> a = b.
  Hypothesis rb_inj : forall a b, rb a = rb b -> a = b.
  Hypothesis phi_s : strict phi.
  Hypothesis iota_s : strict iota.
  Definition rn (n:node) : node := mkN (rh (nh n)) (nd n) (ng n).
  Definition re (e:edge) : edge := (rn (fst e), rn (snd e)).
  Definition rbs (p:nat*nat) : nat*nat := (beta (fst p), phi (snd p)).
  Definition rhold (h:hold) : hold :=
    mkH (phi (hpos h)) (rb (hbase h)) (hpath h) (htr h) (rn (hnode h)) (beta (hblk h)) (option_map rbs (hborn h)) (iota (hown h)).
  Definition rcov (c:cover) : cover :=
    mkC (rh (chid c)) (phi (clo c)) (match chi_blk c with inl i => inl (beta i) | inr e => inr (option_map phi e) end) (option_map phi (cseq c)).
  Definition racc (a:access) : access := mkA (phi (apos a)) (rb (abase a)) (apath a) (amode a).
  Definition rlend (k:lend_) : lend_ := (option_map phi (fst k), option_map phi (snd k)).

  Lemma rn_inj : forall a b, rn a = rn b -> a = b.
  Proof. intros [h d g] [h' d' g'] H. injection H as E -> ->. apply rh_inj in E. subst. reflexivity. Qed.
  Lemma depends_ren : forall E x y', depends (map re E) (rn x) y' -> exists y, y' = rn y /\ depends E x y.
  Proof. intros E x y' H. apply clos_rt_rtn1 in H. induction H as [|b c S H IH].
    - exists x. split; [reflexivity|apply rt_refl].
    - destruct IH as (y & -> & D). unfold edge_rel in S. apply in_map_iff in S as ([u v] & Q & I). unfold re in Q. cbn [fst snd] in Q.
      injection Q as Qu Qv. assert (u = y) by (apply rn_inj; unfold rn; congruence). subst u.
      exists v. split; [congruence|]. eapply rt_trans; [exact D|apply rt_step; exact I]. Qed.
  Lemma nodes_ren : forall h m, In (rn m) (nodes (rh h)) -> In m (nodes h).
  Proof. intros h m H. assert (E : nodes (rh h) = map rn (nodes h)) by reflexivity. rewrite E in H. apply in_map_iff in H as (x & Q & I).
    apply rn_inj in Q. subst. exact I. Qed.
  Lemma later_ren : forall a b, later (rlend a) (rlend b) = later a b.
  Proof. intros [[x|] s1] [[y|] s2]; unfold later, rlend; cbn [fst snd option_map]; try reflexivity.
    assert (L : forall u v, (phi u <? phi v) = (u <? v)).
    { intros u v. apply Bool.eq_iff_eq_true. rewrite !Nat.ltb_lt. apply strict_lt, phi_s. }
    assert (Q : (phi x =? phi y) = (x =? y)).
    { apply Bool.eq_iff_eq_true. rewrite !Nat.eqb_eq. apply strict_eq, phi_s. }
    rewrite L, Q. destruct s1 as [p|], s2 as [q|]; cbn [option_map]; try reflexivity. rewrite L. reflexivity. Qed.
  Lemma reaches_ren : forall e a, reaches (option_map phi e) (phi a) = reaches e a.
  Proof. intros [x|] a; [|reflexivity]. cbn. apply Bool.eq_iff_eq_true. rewrite !Nat.leb_le. apply strict_le, phi_s. Qed.
  Lemma prefix_refl_ren : forall b p b' p', s4_overlap (rb b) p (rb b') p' = s4_overlap b p b' p'.
  Proof. intros. unfold s4_overlap. f_equal. apply Bool.eq_iff_eq_true.
    assert (B : forall x y, base_eqb x y = true <-> x = y).
    { intros [|f v|f v] [|g w|g w]; cbn; split; try discriminate; try reflexivity;
        rewrite andb_true_iff, !Nat.eqb_eq; [intros [-> ->]; reflexivity|intro H; injection H; auto|intros [-> ->]; reflexivity|intro H; injection H; auto]. }
    rewrite !B. split; [apply rb_inj|congruence]. Qed.

  (** what the two facts must have to do with one another, hold by hold *)
  Record renamed (wm wk:facts) : Prop := mkRen {
    r_bad : fbad wk = fbad wm;
    r_br : forall h i a, In h (fH wm) -> nth_error (fA wm) i = Some a -> leads wk (phi (hpos h)) (phi (apos a)) -> leads wm (hpos h) (apos a);
    r_E : fE_ wk = map re (fE_ wm);
    (* an object that is noted as never destroyed stays noted *)
    r_stay : forall h bo so, In h (fH wm) -> hborn h = Some (bo,so) -> In (stay_mark (bo,so)) (falt wm) -> In (stay_mark (beta bo, phi so)) (falt wk);
    r_H : forall h, In h (fH wk) -> exists h0, In h0 (fH wm) /\ h = rhold h0;
    r_C : forall c, In c (fC wk) -> exists c0, In c0 (fC wm) /\ c = rcov c0;
    (* the ends of blocks that lifetimes, birth places and destructors name *)
    r_end_c : forall c i, In c (fC wm) -> chi_blk c = inl i -> be (blook wk (beta i)) = phi (be (blook wm i));
    r_end_h : forall h bo so, In h (fH wm) -> hborn h = Some (bo,so) -> be (blook wk (beta bo)) = phi (be (blook wm bo));
    r_end_d : forall i o, alook_ (fend wm) i = Some o -> be (blook wk (beta (fst o))) = phi (be (blook wm (fst o)));
    r_dtor : forall i, (exists h, In h (fH wm)) -> alook_ (fend wk) (iota i) = option_map rbs (alook_ (fend wm) i);
    (* the loops a hold can be carried around *)
    r_loop : forall h b', In h (fH wm) -> In b' (blocks_of wk (beta (hblk h))) -> bloop (blook wk b') = true -> born_within wk (rhold h) b' = false ->
       exists b, b' = beta b /\ In b (blocks_of wm (hblk h)) /\ bloop (blook wm b) = true /\ born_within wm h b = false /\
                 bs (blook wk b') = phi (bs (blook wm b)) /\ be (blook wk b') = phi (be (blook wm b)) /\
                 (leads wk (phi (hpos h)) (be (blook wk b')) -> leads wm (hpos h) (be (blook wm b))) /\
                 (left wm (be (blook wm b)) -> left wk (be (blook wk b')));
    (* every access that can disturb comes from one that can *)
    r_acc : forall h j a', In h (fH wm) -> nth_error (fA wk) j = Some a' -> may_disturb (rhold h) a' ->
       exists i a, j = iota i /\ a' = racc a /\ nth_error (fA wm) i = Some a }.

  Section Ok.
    Variables wm wk : facts.
    Hypothesis R : renamed wm wk.
    Lemma end_ren : forall c, In c (fC wm) -> cov_end wk (rcov c) = rlend (cov_end wm c).
    Proof. intros c I. unfold cov_end, rcov, rlend. cbn [chi_blk cseq fst snd]. destruct (chi_blk c) as [i|e] eqn:Q; [|reflexivity].
      cbn [option_map]. rewrite (r_end_c R c I Q). reflexivity. Qed.
    Lemma dep_ren : forall h c, dep_cover wk (rn (hnode h)) c -> exists c0, c = rcov c0 /\ dep_cover wm (hnode h) c0.
    Proof. intros h c (I & m & D & M). destruct (r_C R c I) as (c0 & I0 & ->). exists c0. split; [reflexivity|split; [exact I0|]].
      rewrite (r_E R) in D. apply depends_ren in D as (y & -> & D). exists y. split; [exact D|]. apply nodes_ren. exact M. Qed.
    Lemma carried_ren : forall h b', In h (fH wm) -> s6_carried wk (rhold h) b' ->
      exists b, b' = beta b /\ s6_carried wm h b /\ bs (blook wk b') = phi (bs (blook wm b)) /\ be (blook wk b') = phi (be (blook wm b)).
    Proof. intros h b' Ih (I & L & N & Nb & Nl & c & Hc & Q). cbn [rhold hblk hnode] in *.
      destruct (r_loop R h Ih I L N) as (b & Eb & I0 & L0 & N0 & Es & Ee & Br & Bl). destruct (dep_ren h Hc) as (c0 & -> & Hc0).
      exists b. split; [exact Eb|split; [|split; assumption]]. split; [exact I0|]. split; [exact L0|]. split; [exact N0|]. split; [exact (Br Nb)|]. split; [intro Z; exact (Nl (Bl Z))|]. exists c0. split; [exact Hc0|].
      destruct Q as [Q|Q].
      - left. unfold cov_lo, rcov in *. cbn [clo] in Q. rewrite Es in Q. apply (strict_lt phi_s). exact Q.
      - right. rewrite (end_ren c0 (proj1 Hc0)) in Q. rewrite Ee in Q. unfold rlend in Q. cbn [fst] in Q.
        destruct (fst (cov_end wm c0)) as [x|]; [|reflexivity]. unfold option_map, reaches in Q |- *.
        apply Nat.leb_le in Q. apply Nat.leb_le. exact (proj1 (@strict_lt phi phi_s (be (blook wm b)) x) Q). Qed.
    Lemma holds_ren : forall h a, In h (fH wm) -> holds_at wk (rhold h) (phi a) -> holds_at wm h a.
    Proof. intros h a Ih (c & Hc & L & Q). cbn [rhold hnode] in Hc. destruct (dep_ren h Hc) as (c0 & -> & Hc0). exists c0. split; [exact Hc0|].
      rewrite (end_ren c0 (proj1 Hc0)) in Q. unfold rlend in Q. cbn [fst] in Q. rewrite reaches_ren in Q. split; [|exact Q].
      unfold cov_lo, rcov in *. cbn [clo] in L. apply (strict_le phi_s). exact L. Qed.
    Lemma used_ren : forall h i x, In h (fH wm) -> nth_error (fA wm) i = Some x -> still_used wk (rhold h) (phi (apos x)) -> still_used wm h (apos x).
    Proof. intros h i x Ih Ix. set (a := apos x). intros [[[L Q] Na]|(b' & C & Q)].
      - left. split; [|exact (@r_br _ _ R h i x Ih Ix Na)].
        cbn [rhold hpos hnode] in *. split; [apply (strict_le phi_s); exact L|]. destruct Q as [Q|Q]; [left; apply (strict_le phi_s); exact Q|right].
        exact (holds_ren Ih Q).
      - right. destruct (carried_ren Ih C) as (b & -> & C0 & Es & Ee). exists b. split; [exact C0|]. destruct Q as [Q Hq]. rewrite Es, Ee in Q.
        split; [split; apply (strict_le phi_s); apply Q|exact (holds_ren Ih Hq)]. Qed.
    Theorem renaming_ok : s7_s8_ok wm -> s7_s8_ok wk.
    Proof. intros [Hb Hh]. split; [rewrite (r_bad R); exact Hb|]. intros h Ih. destruct (r_H R h Ih) as (h0 & I0 & ->).
      destruct (Hh h0 I0) as [Nd Nx]. split.
      - intro D. apply Nd. unfold dangles in *. cbn [rhold hborn hpath hnode] in D. destruct (hborn h0) as [[bo so]|] eqn:B; [|destruct D].
        cbn [option_map rbs fst snd] in D. destruct D as [N [Ns (c & Hc & Q)]]. split; [exact N|]. split; [intro Sm; exact (Ns (r_stay R h0 I0 B Sm))|].
        destruct (dep_ren h0 Hc) as (c0 & -> & Hc0).
        exists c0. split; [exact Hc0|]. rewrite (end_ren c0 (proj1 Hc0)), (r_end_h R h0 I0 B) in Q.
        change (Some (phi (be (blook wm bo))), Some (phi so)) with (rlend (Some (be (blook wm bo)), Some so)) in Q. rewrite later_ren in Q. exact Q.
      - intros j a' Ha D. pose proof (disturbs_needs D) as M. destruct (r_acc R j I0 Ha M) as (i & a & -> & -> & Ha0).
        apply (Nx i a Ha0). destruct D as (O & U & Own & St & En). cbn [racc abase apath apos amode rhold hbase hpath hown htr] in *.
        rewrite prefix_refl_ren in O. split; [exact O|]. split; [exact (@used_ren h0 i a I0 Ha0 U)|]. split.
        + destruct Own as [Own|(b' & C)]; [left; apply (strict_lt iota_s); exact Own|right]. destruct (carried_ren I0 C) as (b & _ & C0 & _). exists b. exact C0.
        + split; [exact St|]. intros o Fo Eb.
          assert (F1 : alook_ (fend wk) (iota i) = Some (rbs o)) by (rewrite (r_dtor R i (ex_intro _ h0 I0)), Fo; reflexivity).
          apply (En _ F1). intros c Hc. destruct (dep_ren h0 Hc) as (c0 & -> & Hc0). rewrite (end_ren c0 (proj1 Hc0)).
          unfold rbs. cbn [fst snd]. rewrite (r_end_d R i Fo).
          change (Some (phi (be (blook wm (fst o)))), Some (phi (snd o))) with (rlend (Some (be (blook wm (fst o))), Some (snd o))).
          rewrite later_ren. exact (Eb c0 Hc0). Qed.
  End Ok.
  (** (11) reads only the edges *)
  Lemma routes_same_edges : forall g w w' A R, fE_ w' = fE_ w -> s11_routes_ok g w A R -> s11_routes_ok g w' A R.
  Proof. intros g w w' A R E H. unfold s11_routes_ok in *. rewrite E. exact H. Qed.
End Ren.

(* positive instance: facts are a renaming of themselves; negative: [strict] excludes merging positions *)
Example strict_pos : strict (fun x => x + 3). Proof. intros x y H. lia. Qed.
Example strict_neg : ~ strict (fun _ => 0). Proof. intro H. specialize (H 0 1 Nat.lt_0_1). lia. Qed.
End WithTable.

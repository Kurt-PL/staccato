(** LoopWalk.v -- the walk half of the lap lemma [H_lap]: which holds a stretch of the walk adds, at which positions, in which blocks, and
    where the object of their locus was declared. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule UnfoldedFacts WalkCounters Resolve.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** [j] is the block [i] or lies inside it *)
Inductive Desc (w:facts) (i:nat) : nat -> Prop :=
| D0 : i < fnblk w -> Desc w i i
| D1 : forall j p, j < fnblk w -> bpar (blook w j) = Some p -> Desc w i p -> Desc w i j.
#[global] Arguments D0 {w i}. Arguments D1 {w i} j p.
Lemma desc_lt : forall w i j, Desc w i j -> j < fnblk w.
Proof. intros w i j H. destruct H; assumption. Qed.
Lemma desc_mono : forall w w' i j, (forall k, k < fnblk w -> bpar (blook w' k) = bpar (blook w k)) -> fnblk w <= fnblk w' -> Desc w i j -> Desc w' i j.
Proof. intros w w' i j B L H. induction H as [H|j p H P D IH]; [apply D0; lia|]. apply (D1 j p); [lia| |exact IH]. rewrite B; assumption. Qed.
Lemma desc_trans : forall w a b j, Desc w b j -> Desc w a b -> Desc w a j.
Proof. intros w a b j H A. induction H as [H|j p H P D IH]; [exact A|]. exact (D1 j p H P IH). Qed.
(** a parent is older than its child *)
Definition WFb (w:facts) : Prop := forall j p, bpar (blook w j) = Some p -> p < j.

Section H.
  (** [i0], [Nm], [base0]: a block, the names declared inside it, the frames open when it was opened *)
  Variables (i0:nat) (Nm:nat -> nat -> Prop) (base0:nat).
  Hypothesis Nmb : forall f v, base0 < f -> Nm f v.

  Definition Below (F:frame) (n:nat) : Prop :=
    (forall v b s, alook_ (fvar F) v = Some (b,s) -> b < n) /\ (forall o b s, alook_ (fobj F) o = Some (b,s) -> b < n) /\ fst (fdflt F) < n.
  Definition FI (F:frame) : Prop :=
    (forall v b s, alook_ (fvar F) v = Some (b,s) -> i0 <= b -> Nm (ffid F) v) /\
    (forall o b s, alook_ (fobj F) o = Some (b,s) -> i0 <= b -> Nm (ffid F) o) /\
    (i0 <= fst (fdflt F) -> forall v, Nm (ffid F) v).
  Definition BornP (r:base) (born:option (nat*nat)) : Prop :=
    forall bo so, born = Some (bo,so) -> i0 <= bo -> match r with BVar f v | BObj f v => Nm f v | BStat => False end.
  Definition Hq (w:facts) (b lo:nat) (h:hold) : Prop := lo <= hpos h <= fpos w /\ Desc w b (hblk h) /\ BornP (hbase h) (hborn h).
  (** the end of an object, written in the block [b] at a position from [lo] to [n] *)
  Definition He (b lo n:nat) (r:way) : Prop := match r with Ends f o a => lo <= a <= n /\ (i0 <= b -> Nm f o) | _ => True end.
  Definition Ea (b lo:nat) (w w':facts) : Prop := exists new, falt w' = new ++ falt w /\ Forall (He b lo (fpos w')) new.
  Definition Step (eb b lo:nat) (w w':facts) : Prop :=
    (exists new, fH w' = fH w ++ new /\ Forall (Hq w' b lo) new) /\
    fpos w <= fpos w' /\ fnblk w <= fnblk w' /\ fnf w <= fnf w' /\
    (forall j, j < fnblk w -> bpar (blook w' j) = bpar (blook w j)) /\ (WFb w -> WFb w') /\ Ea eb lo w w'.
  Definition Good (F:frame) (w:facts) (b:nat) : Prop :=
    Below F (fnblk w) /\ FI F /\ b < fnblk w /\ i0 <= fnblk w /\ base0 <= fnf w /\ WFb w.
  Definition Res (eb b lo:nat) (F:frame) (w:facts) (x:frame*facts) : Prop :=
    Step eb b lo w (snd x) /\ Good (fst x) (snd x) b /\ ffid (fst x) = ffid F.

  Lemma ea_refl : forall b lo w w', falt w' = falt w -> Ea b lo w w'.
  Proof. intros b lo w w' E. exists []. split; [exact E|constructor]. Qed.
  Lemma he_up : forall b lo lo' n n' r, He b lo' n r -> lo <= lo' -> n <= n' -> He b lo n' r.
  Proof. intros b lo lo' n n' r H L1 L2. destruct r; cbn in *; try exact I. destruct H as [H1 H2]. split; [lia|exact H2]. Qed.
  Lemma ea_trans : forall b lo lo' w w1 w2, Ea b lo w w1 -> Ea b lo' w1 w2 -> lo <= lo' -> fpos w1 <= fpos w2 -> Ea b lo w w2.
  Proof. intros b lo lo' w w1 w2 (n1 & E1 & F1) (n2 & E2 & F2) L P. exists (n2 ++ n1). split; [rewrite E2, E1, app_assoc; reflexivity|]. apply Forall_app. split.
    - eapply Forall_impl; [|exact F2]. intros r H. exact (@he_up b lo lo' _ _ r H L (le_n _)).
    - eapply Forall_impl; [|exact F1]. intros r H. exact (@he_up b lo lo _ _ r H (le_n _) P). Qed.
  Lemma step_alt : forall r eb b lo w x, Step eb b lo w x -> He eb lo (fpos x) r -> Step eb b lo w (with_alt r x).
  Proof. intros r eb b lo w x ((new & E & Fn) & P & A & B & C & D & (na & Ena & Fa)) Hr.
    assert (X : fpos w <= fpos (with_alt r x) /\ fnblk w <= fnblk (with_alt r x) /\ fnf w <= fnf (with_alt r x) /\
      (forall j, j < fnblk w -> bpar (blook (with_alt r x) j) = bpar (blook w j)) /\ (WFb w -> WFb (with_alt r x)) /\ Ea eb lo w (with_alt r x)).
    { repeat (split; [assumption|]). exists (r :: na). split; [cbn [with_alt falt]; rewrite Ena; reflexivity|constructor; assumption]. }
    split; [|exact X]. exists new. split; [exact E|]. eapply Forall_impl; [|exact Fn]. intros h (H1 & H2 & H3).
    split; [exact H1|]. split; [|exact H3]. exact (@desc_mono x (with_alt r x) b (hblk h) (fun k _ => eq_refl) (le_n _) H2). Qed.
  Lemma step_trans : forall eb b lo lo' w w1 w2, Step eb b lo w w1 -> Step eb b lo' w1 w2 -> lo <= lo' -> Step eb b lo w w2.
  Proof. intros eb b lo lo' w w1 w2 ((n1 & E1 & F1) & P1 & B1 & N1 & Q1 & W1 & A1) ((n2 & E2 & F2) & P2 & B2 & N2 & Q2 & W2 & A2) L.
    split; [|split; [lia|split; [lia|split; [lia|split; [|split; [auto|exact (ea_trans A1 A2 L P2)]]]]]].
    - exists (n1 ++ n2). split; [rewrite E2, E1, app_assoc; reflexivity|]. apply Forall_app. split.
      + eapply Forall_impl; [|exact F1]. intros h (H1 & H2 & H3). split; [lia|]. split; [|exact H3]. exact (desc_mono _ Q2 B2 H2).
      + eapply Forall_impl; [|exact F2]. intros h (H1 & H2 & H3). split; [lia|]. split; assumption.
    - intros j Hj. rewrite Q2 by lia. apply Q1, Hj. Qed.

  (** what changes neither the holds nor the blocks nor the numbers *)
  Definition Quiet (w w':facts) : Prop := fH w' = fH w /\ fpos w' = fpos w /\ fnblk w' = fnblk w /\ fnf w' = fnf w /\ fblk w' = fblk w /\ falt w' = falt w.
  Lemma qr : forall w, Quiet w w. Proof. intro. repeat split. Qed.
  Lemma qtr : forall a b c, Quiet a b -> Quiet b c -> Quiet a c.
  Proof. intros a b c (A & B & C & D & E & G) (A' & B' & C' & D' & E' & G'). repeat split; congruence. Qed.
  Lemma q_blook : forall w w', Quiet w w' -> forall j, blook w' j = blook w j.
  Proof. intros w w' (_ & _ & _ & _ & E & _) j. unfold blook. rewrite E. reflexivity. Qed.
  Lemma q_wfb : forall w w', Quiet w w' -> WFb w -> WFb w'.
  Proof. intros w w' Q H j p P. rewrite (q_blook Q) in P. exact (H j p P). Qed.
  Lemma q_step : forall eb b lo w w', Quiet w w' -> Step eb b lo w w'.
  Proof. intros eb b lo w w' Q. pose proof Q as (A & B & C & D & E & G). split; [exists []; rewrite app_nil_r; split; [exact A|constructor]|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [intros j _; rewrite (q_blook Q); reflexivity|split; [apply (q_wfb Q)|apply ea_refl, G]]. Qed.
  Lemma q_E : forall w e, Quiet w (with_E e w). Proof. intros. repeat split. Qed.
  Lemma q_C : forall w c, Quiet w (with_C c w). Proof. intros. repeat split. Qed.
  Lemma q_A : forall w a, Quiet w (with_A a w). Proof. intros. repeat split. Qed.
  Lemma q_bad : forall w, Quiet w (with_bad w). Proof. intros. repeat split. Qed.
  Lemma q_acc : forall w b p m, Quiet w (acc w b p m). Proof. intros. apply q_A. Qed.
  Lemma q_fold : forall (A:Type) (f:facts -> A -> facts), (forall w a, Quiet w (f w a)) -> forall l w, Quiet w (fold_left f l w).
  Proof. intros A f H. induction l as [|a r IH]; intro w; [apply qr|]. cbn [fold_left]. eapply qtr; [apply H|apply IH]. Qed.
  Lemma q_moveread : forall F w v d, Quiet w (s9_moveread F w v d). Proof. intros. apply q_acc. Qed.
  Lemma q_through : forall F w pl, Quiet w (s7_read_through F w pl).
  Proof. intros. unfold s7_read_through. cbv zeta. apply q_fold. intros. apply q_acc. Qed.
  Lemma q_ended : forall P F w b st rest D, Quiet w (s5_ended P F w b st rest D).
  Proof. intros. unfold s5_ended. apply q_fold. intros u v. destruct (ends_here P F st rest v); [apply q_C|apply qr]. Qed.
  (** frames that differ only in what is defined and in the number of calls *)
  Definition FrEq (F F':frame) : Prop := fvar F' = fvar F /\ fobj F' = fobj F /\ fdflt F' = fdflt F /\ ffid F' = ffid F.
  Lemma freq_refl : forall F, FrEq F F. Proof. intro. repeat split. Qed.
  Lemma freq_trans : forall a b c, FrEq a b -> FrEq b c -> FrEq a c.
  Proof. intros a b c (A & B & C & D) (A' & B' & C' & D'). repeat split; congruence. Qed.
  Lemma freq_below : forall F F' n, FrEq F F' -> Below F n -> Below F' n.
  Proof. intros F F' n (A & B & C & D) H. unfold Below. rewrite A, B, C. exact H. Qed.
  Lemma freq_FI : forall F F', FrEq F F' -> FI F -> FI F'.
  Proof. intros F F' (A & B & C & D) H. unfold FI. rewrite A, B, C, D. exact H. Qed.
  Lemma freq_define : forall F w v, FrEq F (fst (s1_define F w v)) /\ Quiet w (snd (s1_define F w v)).
  Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); (split; [repeat split|]); [apply q_acc|apply qr]. Qed.

  Lemma below_le : forall F n n', Below F n -> n <= n' -> Below F n'.
  Proof. intros F n n' (A & B & C) L. split; [|split]; [intros v b s H; specialize (A v b s H); lia|intros o b s H; specialize (B o b s H); lia|lia]. Qed.
  Lemma good_step : forall eb F F' w w' b lo, Good F w b -> Step eb b lo w w' -> FrEq F F' -> Good F' w' b.
  Proof. intros eb F F' w w' b lo (B & I & L & L0 & Lf & Wf) (_ & P & Nb & Nf & _ & Wf' & _) E.
    split; [eapply freq_below; [exact E|]; eapply below_le; eauto|]. split; [exact (freq_FI E I)|].
    split; [lia|]. split; [lia|]. split; [lia|auto]. Qed.
  Lemma res_of : forall eb F F' w w' b lo, Good F w b -> Step eb b lo w w' -> FrEq F F' -> Res eb b lo F w (F', w').
  Proof. intros. split; [assumption|]. split; [eapply good_step; eauto|]. cbn [fst]. apply H1. Qed.

  Lemma var_born : forall F w v, FI F -> BornP (BVar (ffid F) v) (Some (born_var F w v)).
  Proof. intros F w v (A & _ & C) bo so E L. injection E as E. unfold born_var in E. destruct (alook_ (fvar F) v) as [[b s]|] eqn:H.
    - injection E as -> ->. exact (A v bo so H L).
    - apply C. rewrite E. exact L. Qed.
  Lemma resolve_born : forall F w pl, FI F -> BornP (rbase (s4_resolve F w pl)) (rborn (s4_resolve F w pl)).
  Proof. intros F w pl I. induction pl as [o p|n p|c IH p]; cbn [s4_resolve].
    - destruct (isstatn o); cbn [rbase rborn]; [intros bo so E; discriminate E|]. intros bo so E L.
      destruct (alook_ (fobj F) o) as [[b s]|] eqn:H; [|discriminate E]. injection E as -> ->. exact (proj1 (proj2 I) o bo so H L).
    - cbn [rbase rborn]. apply var_born, I.
    - cbn [rbase rborn]. exact IH. Qed.

  (** one hold, made at the position of the walk, in the block [b] *)
  Lemma step_hold : forall eb b lo w w1 r p tr n born own, Quiet w w1 -> lo <= fpos w -> b < fnblk w -> BornP r born ->
    Step eb b lo w (s4_hold w1 r p tr n b born own).
  Proof. intros eb b lo w w1 r p tr n born own Q L Lb Bo. pose proof Q as (A & B & C & D & E & G). unfold s4_hold.
    split.
    - exists [mkH (fpos w1) r p tr n b born own]. cbn [with_H fH]. split; [rewrite A; reflexivity|]. constructor; [|constructor].
      split; [cbn; lia|]. split; [|exact Bo]. apply D0. cbn. lia.
    - cbn [with_H fpos fnblk fnf]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [intros j _; exact (f_equal bpar (q_blook Q j))|].
      split; [intros Wf; change (WFb w1); exact (q_wfb Q Wf)|apply ea_refl, G]. Qed.
  Lemma step_decay : forall eb b lo F w w1 v d n, Quiet w w1 -> lo <= fpos w -> b < fnblk w -> FI F -> Step eb b lo w (s1_decay F w1 v d n b).
  Proof. intros eb b lo F w w1 v d n Q L Lb I. unfold s1_decay.
    destruct (vtype F v) as [[| |k s]|]; try exact (q_step eb b lo Q). destruct k; try exact (q_step eb b lo Q);
    (destruct d as [[| |k' s']|]; try exact (q_step eb b lo Q)); destruct k'; try exact (q_step eb b lo Q); cbv zeta;
      (apply step_hold; [eapply qtr; [exact Q|apply q_acc]|exact L|exact Lb|apply var_born, I]). Qed.
  Lemma step_put : forall eb b lo F w w1 u d c, Quiet w w1 -> lo <= fpos w -> b < fnblk w -> FI F -> Step eb b lo w (s3_put F w1 u d c b).
  Proof. intros eb b lo F w w1 u d c Q L Lb I. unfold s3_put. apply step_decay; assumption. Qed.

  (* ---------- declarations ---------- *)
  Lemma alook_cons : forall (A:Type) (l:list (nat*A)) k x u, alook_ ((k,x)::l) u = if Nat.eqb k u then Some x else alook_ l u.
  Proof. intros. unfold alook_. cbn [find fst]. destruct (Nat.eqb k u); reflexivity. Qed.
  Lemma good_var : forall F w b v sq, Good F w b -> Nm (ffid F) v -> Good (fr_var F v (b,sq)) w b.
  Proof. intros F w b v sq ((B1 & B2 & B3) & (I1 & I2 & I3) & R) N. pose proof (proj1 R) as L.
    split; [split; [|split; [exact B2|exact B3]]|split; [split; [|split; [exact I2|exact I3]]|exact R]]; cbn [fr_var fvar ffid]; intros u b' s; rewrite alook_cons;
      destruct (Nat.eqb_spec v u) as [->|_]; intro H.
    - injection H as <- <-. exact L.
    - exact (B1 u b' s H).
    - intros _. exact N.
    - exact (I1 u b' s H). Qed.
  Lemma good_obj : forall F w b o sq, Good F w b -> Nm (ffid F) o -> Good (fr_obj F o (b,sq)) w b.
  Proof. intros F w b o sq ((B1 & B2 & B3) & (I1 & I2 & I3) & R) N. pose proof (proj1 R) as L.
    split; [split; [exact B1|split; [|exact B3]]|split; [split; [exact I1|split; [|exact I3]]|exact R]]; cbn [fr_obj fobj ffid]; intros u b' s; rewrite alook_cons;
      destruct (Nat.eqb_spec o u) as [->|_]; intro H.
    - injection H as <- <-. exact L.
    - exact (B2 u b' s H).
    - intros _. exact N.
    - exact (I2 u b' s H). Qed.

  (* ====================================================================================================================================
     the walk
     ==================================================================================================================================== *)
  Section W.
    Variables (P:prog) (dt:nat -> bool) (call:caller).
    Hypothesis CallOk : forall eb F w v g args b, Good F w b -> Res eb b (fpos w) F w (call F w v g args b).

    Definition LeafR (s:stmt) : Prop := forall rest b F w, (forall v t, s <> SDecl v t) -> Good F w b ->
      (forall v, In v (dnums s) -> Nm (ffid F) v) -> Res b b (fpos w) F w (s_leaf dt call s rest b F w).
    Definition CompR (s:stmt) : Prop := forall eb b F w, Good F w b -> (forall v, In v (dnums s) -> Nm (ffid F) v) ->
      Res eb b (S (fpos w)) F w (walk_s P dt call s b F w).
    Definition SR (s:stmt) : Prop := (compound s = false -> LeafR s) /\ (compound s = true -> CompR s).

    Lemma leaf_R : forall s, compound s = false -> LeafR s.
    Proof. intros s C rest b F w Nd G N. pose proof G as (Bl & I & Lb & _). pose proof (le_n (fpos w)) as Le.
      assert (Q : forall F' w', FrEq F F' -> Quiet w w' -> Res b b (fpos w) F w (F', w')).
      { intros F' w' E Qq. apply res_of; [exact G|apply q_step, Qq|exact E]. }
      assert (Df : forall w0 v, Quiet w w0 -> Res b b (fpos w) F w (s1_define F w0 v)).
      { intros w0 v Qq. destruct (freq_define F w0 v) as [E Qd]. destruct (s1_define F w0 v) as [F' u]. exact (Q F' u E (qtr Qq Qd)). }
      destruct s; try discriminate C; cbn [s_leaf].
      all: try first [ apply CallOk, G
                 | apply Q; [apply freq_refl|apply q_bad]
                 | apply Q; [apply freq_refl|apply qr]
                 | apply Df, qr
                 | apply Df, q_acc
                 | exfalso; eapply Nd; reflexivity ].
      - (* SObj *) assert (Qo : Step b b (fpos w) w (note_obj F w v b rest)).
        { apply (note_obj_inv (Step b b (fpos w) w)); [| | |apply q_step, qr].
          - intros c0 x H. exact (step_trans H (q_step b b (fpos w) (q_C x c0)) (le_n _)).
          - intros x0 x H. apply step_alt; [exact H|exact Logic.I].
          - intros f0 o0 b0 s0 x H. apply step_alt; [exact H|exact Logic.I]. }
        split; [exact Qo|]. split; [|reflexivity]. cbn [fst snd].
        apply good_obj with (o := v) (sq := fpos w) in G; [|apply N; left; reflexivity].
        eapply good_step; [exact G|exact Qo|apply freq_refl].
      - (* SRef *)
        assert (G0 : forall k0, k0 <> KR -> Res b b (fpos w) F w (
          let r := s4_resolve F w p in let ex := kx k0 in
          let w0 := if ex && base_eqb (rbase r) BStat then with_bad w else w in let own := nacc w0 in
          let w1 := acc w0 (rbase r) (rpath r) (md_of k0) in
          let w2 := w1 in
          let '(F0, w3) := s1_define F w2 v in
          let w4 := with_E (s3_through (rthru r) (Rule.V (vhid F0 v) 0)) w3 in
          let w5 := with_E (s3_copy (Rule.behind p (rcont r)) [Rule.V (vhid F0 v) 1; Rule.V (vhid F0 v) 2; Rule.V (vhid F0 v) 2]) w4 in let w5 := with_E (Rule.at_static p (Rule.vnodes F0 v)) w5 in
          (F0, s4_hold w5 (rbase r) (rpath r) k0 (Rule.V (vhid F0 v) 0) b (rborn r) own))).
        { intros k0 _. cbv zeta.
          set (r := s4_resolve F w p). set (w0 := if kx k0 && base_eqb (rbase r) BStat then with_bad w else w).
          assert (Q0 : Quiet w w0) by (unfold w0; destruct (kx k0 && base_eqb (rbase r) BStat); [apply q_bad|apply qr]).
          set (w1 := acc w0 (rbase r) (rpath r) (md_of k0)). assert (Q1 : Quiet w w1) by (eapply qtr; [exact Q0|apply q_acc]).
          set (w2 := w1).
          assert (Q2 : Quiet w w2).
          { exact Q1. }
          destruct (freq_define F w2 v) as [E Qd]. destruct (s1_define F w2 v) as [F0 w3]. cbn [fst snd] in E, Qd.
          apply res_of; [exact G| |exact E]. apply step_hold; [|exact Le|exact Lb|apply resolve_born, I].
          eapply qtr; [exact Q2|]. eapply qtr; [exact Qd|]. eapply qtr; [apply q_E|]. eapply qtr; [apply q_E|apply q_E]. }
        destruct k; try (apply G0; discriminate). apply Df, q_through.
      - (* SCopy *)
        destruct (freq_define F (s9_moveread F w w0 (vtype F v)) v) as [E Qd].
        destruct (s1_define F (s9_moveread F w w0 (vtype F v)) v) as [F' u]. cbn [fst snd] in E, Qd.
        apply res_of; [exact G| |exact E]. apply step_put; [eapply qtr; [apply q_moveread|exact Qd]|exact Le|exact Lb|exact (freq_FI E I)].
      - (* SLoad *)
        cbv zeta. set (r := s4_resolve F w p).
        match goal with |- context [if ?c then with_bad w else w] => set (wl := if c then with_bad w else w); assert (Al : Quiet w wl) by (unfold wl; destruct c; [apply q_bad|apply qr]) end.
        set (w1 := acc wl (rbase r) (rpath r) _). assert (Q1 : Quiet w w1) by (eapply qtr; [exact Al|apply q_acc]).
        destruct (freq_define F w1 v) as [E Qd]. destruct (s1_define F w1 v) as [F' u]. cbn [fst snd] in E, Qd.
        match goal with |- context [if ?c then _ else (F', ?x)] => set (w3 := x); destruct c end;
          assert (Q3 : Quiet w w3) by (eapply qtr; [exact Q1|eapply qtr; [exact Qd|apply q_E]]).
        + apply res_of; [exact G| |exact E]. apply step_hold; [|exact Le|exact Lb|apply resolve_born, I].
          eapply qtr; [exact Q3|]. eapply qtr; [apply q_E|apply q_acc].
        + exact (Q F' w3 E Q3).
      - (* SStore *) cbv zeta. apply res_of; [exact G| |apply freq_refl].
        apply step_put; [eapply qtr; [apply q_moveread|apply q_acc]|exact Le|exact Lb|exact I].
      - (* SGst *) cbv zeta. apply res_of; [exact G| |apply freq_refl].
        apply step_put; [eapply qtr; [apply q_moveread|apply q_acc]|exact Le|exact Lb|exact I].
      - (* SGld *)
        destruct (freq_define F (acc w BStat [] MR) v) as [E Qd]. destruct (s1_define F (acc w BStat [] MR) v) as [F' u].
        cbn [fst snd] in E, Qd. apply Q; [exact E|]. eapply qtr; [apply q_acc|eapply qtr; [exact Qd|apply q_E]].
      - (* SAcc *) cbv zeta. apply Q; [apply freq_refl|].
        match goal with |- Quiet w (acc ?wl ?bb ?pp ?mm) => assert (Al : Quiet w wl); [|exact (qtr Al (q_acc _ _ _ _))] end.
        destruct m; try apply qr. destruct (base_eqb _ BStat); [apply q_bad|apply qr].
      - (* SRet *) apply res_of; [exact G| |apply freq_refl]. cbn [snd].
        apply step_alt; [|exact Logic.I]. apply (rets_inv (Step b b (fpos w) w) F b); [|apply q_step, qr].
        intros w0 iv H0. pose proof H0 as (_ & P0 & B0 & _).
        eapply (@step_trans b b (fpos w) (fpos w) w w0); [exact H0| |apply Nat.le_refl]. unfold ret_one. cbv zeta.
        destruct (fR F); [apply step_put; [apply q_moveread| | |]|apply q_step, q_moveread].
        all: try assumption; lia.
      - (* SKill *) apply res_of; [exact G| |apply freq_refl]. unfold end_obj. destruct (alook_ (fobj F) v) as [[bo so]|] eqn:Fo; [|apply q_step, qr].
        destruct (Nat.eqb_spec bo b) as [->|_]; [|apply q_step, q_bad]. cbv zeta.
        assert (X : forall x, Quiet w x -> Step b b (fpos w) w (with_alt (Ends (ffid F) v (fpos w)) x)).
        { intros x Qx. apply step_alt; [apply q_step, Qx|]. cbn [He]. destruct Qx as (_ & Px & _). split; [lia|]. intro Le0. exact (proj1 (proj2 I) v b so Fo Le0). }
        assert (Y : Step b b (fpos w) w (with_alt (Ends (ffid F) v (fpos w)) (with_C (mkC (HObj (ffid F) v) (bs (blook w b)) (inr (Some (fpos w))) (Some so)) (acc w (BObj (ffid F) v) [] MV)))).
        { apply X. repeat split. }
        destruct (existsb _ rest); [|exact Y]. exact (step_trans Y (q_step b b (fpos w) (q_bad _)) (le_n _)).
      - (* SExit *) apply res_of; [exact G| |apply freq_refl]. apply step_alt; [apply q_step, qr|]. destruct (Nat.eqb l never_lab); exact Logic.I. Qed.

    Lemma list_R : forall l, Forall SR l -> forall b D F w, Good F w b -> (forall v, In v (dnl l) -> Nm (ffid F) v) ->
      Res b b (S (fpos w)) F w (walk_list P dt call (walk_s P dt call) l b D F w).
    Proof. intros l H. induction H as [|s r [Hl Hc] _ IH]; intros b D F w G N.
      - cbn [walk_list]. apply res_of; [exact G|apply q_step, qr|apply freq_refl].
      - assert (Ns : forall v, In v (dnums s) -> Nm (ffid F) v) by (intros v Hv; apply N; unfold dnl; cbn [flat_map]; apply in_or_app; left; exact Hv).
        assert (Nr : forall v, In v (dnl r) -> Nm (ffid F) v) by (intros v Hv; apply N; unfold dnl; cbn [flat_map]; apply in_or_app; right; exact Hv).
        assert (Seq : forall F1 w1 D1 w0, Step b b (S (fpos w)) w w0 -> Res b b (S (fpos w0)) F w0 (F1,w1) -> S (fpos w) <= S (fpos w0) ->
                  Res b b (S (fpos w)) F w (walk_list P dt call (walk_s P dt call) r b D1 F1 w1)).
        { intros F1 w1 D1 w0 S0 (S1 & G1 & I1) Le. cbn [fst snd] in *.
          assert (Nr1 : forall v, In v (dnl r) -> Nm (ffid F1) v) by (rewrite I1; exact Nr).
          destruct (IH b D1 F1 w1 G1 Nr1) as (S2 & G2 & I2). split; [|split; [exact G2|congruence]].
          assert (S01 : Step b b (S (fpos w)) w w1) by exact (step_trans S0 S1 Le).
          refine (step_trans S01 S2 _). pose proof (proj1 (proj2 S01)). lia. }
        destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
        + destruct s; try discriminate Ds. cbn [walk_list]. unfold s5_declare.
          set (sq := decl_seq w b r v). set (w1 := if s5_early P F r v then w else _).
          assert (Q1 : Quiet w w1) by (unfold w1; destruct (s5_early P F r v); [apply qr|apply q_C]).
          assert (G1 : Good (fr_var F v (b,sq)) w1 b).
          { eapply good_step; [apply good_var; [exact G|apply Ns; left; reflexivity]|apply (q_step b b (fpos w)), Q1|apply freq_refl]. }
          destruct (IH b (v::D) (fr_var F v (b,sq)) w1 G1 Nr) as (S2 & G2 & I2). split; [|split; [exact G2|exact I2]].
          destruct Q1 as (A & B & C & Dd & E & Ef). rewrite B in S2.
          refine (step_trans (q_step b b (S (fpos w)) _) S2 (le_n _)). repeat split; assumption.
        + assert (Nd : forall v t, s <> SDecl v t) by (intros v t ->; discriminate Ds).
          destruct (compound s) eqn:C.
          * assert (E : walk_list P dt call (walk_s P dt call) (s :: r) b D F w =
                        let '(F1,w1) := walk_s P dt call s b F w in walk_list P dt call (walk_s P dt call) r b D F1 (s5_ended P F1 w1 b s r D)).
            { destruct s; try discriminate C; reflexivity. }
            rewrite E. pose proof (Hc eq_refl b b F w G Ns) as (S1 & G1 & I1). destruct (walk_s P dt call s b F w) as [F1 w1]. cbn [fst snd] in *.
            apply (Seq F1 (s5_ended P F1 w1 b s r D) D w); [apply q_step, qr| |apply le_n]. cbn [fst snd].
            split; [|split; [|exact I1]].
            -- refine (step_trans S1 (q_step b b (S (fpos w)) (q_ended _ _ _ _ _ _ _)) (le_n _)).
            -- eapply good_step; [exact G1|apply (q_step b b (fpos w1)), q_ended|apply freq_refl].
          * assert (E : walk_list P dt call (walk_s P dt call) (s :: r) b D F w =
                        let '(F1,w1) := s_leaf dt call s r b F (s5_ended P F (tickw w) b s r D) in walk_list P dt call (walk_s P dt call) r b D F1 w1).
            { destruct s; try discriminate C; try reflexivity. discriminate Ds. }
            rewrite E. set (w0 := s5_ended P F (tickw w) b s r D).
            assert (Q0 : Quiet (tickw w) w0) by apply q_ended.
            assert (S0 : Step b b (S (fpos w)) w w0).
            { destruct Q0 as (A & B & Cc & Dd & Ee & Ff). split; [exists []; rewrite app_nil_r; split; [exact A|constructor]|].
              rewrite B, Cc, Dd. cbn [tickw fpos fnblk fnf]. split; [lia|]. split; [lia|]. split; [lia|].
              assert (Bk : forall j, blook w0 j = blook w j) by (intro j; unfold blook; rewrite Ee; reflexivity).
              split; [intros j _; rewrite Bk; reflexivity|]. split; [intros Wf j p Hp; rewrite Bk in Hp; exact (Wf j p Hp)|apply ea_refl; exact Ff]. }
            assert (G0 : Good F w0 b) by (eapply good_step; [exact G|exact S0|apply freq_refl]).
            pose proof (Hl eq_refl r b F w0 Nd G0 Ns) as (S1 & G1 & I1).
            assert (P0 : fpos w0 = S (fpos w)) by (destruct Q0 as (_ & B & _); exact B). rewrite P0 in S1.
            destruct (s_leaf dt call s r b F w0) as [F1 w1]. cbn [fst snd] in *.
            assert (S01 : Step b b (S (fpos w)) w w1) by exact (step_trans S0 S1 (le_n _)).
            assert (Nr1 : forall v, In v (dnl r) -> Nm (ffid F1) v) by (rewrite I1; exact Nr).
            destruct (IH b D F1 w1 G1 Nr1) as (S2 & G2 & I2). split; [|split; [exact G2|congruence]].
            refine (step_trans S01 S2 _). pose proof (proj1 (proj2 S01)). lia. Qed.

    (** a block opened, walked and closed *)
    Lemma open_good : forall F w b lp s, Good F w b -> Good F (open_blk (Some b) lp s w) (fnblk w).
    Proof. intros F w b lp s (B & I & L & L0 & Lf & Wf). split; [eapply below_le; [exact B|cbn; lia]|]. split; [exact I|].
      split; [cbn; lia|]. split; [cbn; lia|]. split; [exact Lf|].
      intros j p H. destruct (Nat.eq_dec j (fnblk w)) as [->|N].
      - unfold blook, alook_ in H. cbn [open_blk fblk find fst snd] in H. rewrite Nat.eqb_refl in H. injection H as <-. exact L.
      - rewrite (@blook_cons w (open_blk (Some b) lp s w) j (fnblk w) _ eq_refl N) in H. exact (Wf j p H). Qed.
    Lemma close_bpar : forall i w j, bpar (blook (close_blk i w) j) = bpar (blook w j).
    Proof. intros i w j. destruct (Nat.eq_dec j i) as [->|N].
      - unfold close_blk. cbv zeta. unfold blook at 1, alook_. cbn [fblk find fst snd]. rewrite Nat.eqb_refl. reflexivity.
      - rewrite (@blook_cons w (close_blk i w) j i _ eq_refl N). reflexivity. Qed.
    (** what a new block, walked from its opening, gives to the enclosing one *)
    Lemma close_step : forall eb b lp w s w2, b < fnblk w -> fpos w <= s -> i0 <= fnblk w ->
      Step (fnblk w) (fnblk w) (S (fpos w)) (open_blk (Some b) lp s w) w2 -> Step eb b (S (fpos w)) w (close_blk (fnblk w) w2).
    Proof. intros eb b lp w s w2 Lb Ls Li0 ((n & E & Fn) & P2 & Nb & Nf & Qp & Wf & (na & Ena & Fa)). cbn [open_blk fH fpos fnblk fnf] in *.
      set (i := fnblk w) in *. set (wo := open_blk (Some b) lp s w) in *.
      assert (Po : bpar (blook w2 i) = Some b).
      { rewrite Qp by lia. unfold wo, i, blook, alook_. cbn [open_blk fblk find fst snd]. rewrite Nat.eqb_refl. reflexivity. }
      assert (Old : forall j, j < i -> bpar (blook w2 j) = bpar (blook w j)).
      { intros j Hj. rewrite Qp by lia. unfold wo. rewrite (@blook_cons w (open_blk (Some b) lp s w) j i _ eq_refl) by lia. reflexivity. }
      assert (Cl : forall j, bpar (blook (close_blk i w2) j) = bpar (blook w2 j)) by (intro; apply close_bpar).
      assert (Fnb : fnblk (close_blk i w2) = fnblk w2) by reflexivity.
      split.
      - exists n. split; [exact E|]. eapply Forall_impl; [|exact Fn]. intros h (H1 & H2 & H3).
        split; [cbn [close_blk fpos]; lia|]. split; [|exact H3].
        assert (H2' : Desc (close_blk i w2) i (hblk h)) by (refine (@desc_mono w2 (close_blk i w2) i (hblk h) (fun k _ => Cl k) _ H2); rewrite Fnb; lia).
        refine (desc_trans H2' _). apply (D1 i b); [rewrite Fnb; lia|rewrite Cl; exact Po|]. apply D0. rewrite Fnb. lia.
      - cbn [close_blk fpos fnblk fnf]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [intros j Hj; change (bpar (blook (close_blk i w2) j) = bpar (blook w j)); rewrite Cl; apply Old, Hj|].
        split; [|exists na; split; [exact Ena|]; eapply Forall_impl; [|exact Fa]; intros r H; destruct r; try exact Logic.I; destruct H as [H1 H2]; (split; [cbn [close_blk fpos]; lia|intros _; exact (H2 Li0)])].
        intros Wfw j p H. change (bpar (blook (close_blk i w2) j) = Some p) in H. rewrite Cl in H.
        assert (Wfo : WFb wo).
        { intros k q Hk. destruct (Nat.eq_dec k i) as [->|N].
          - unfold wo, i, blook, alook_ in Hk. cbn [open_blk fblk find fst snd] in Hk. rewrite Nat.eqb_refl in Hk. injection Hk as <-. exact Lb.
          - unfold wo in Hk. rewrite (@blook_cons w (open_blk (Some b) lp s w) k i _ eq_refl N) in Hk. exact (Wfw k q Hk). }
        exact (Wf Wfo j p H). Qed.

    Definition subR (lp:bool) (l:list stmt) (b:nat) (F:frame) (w:facts) : frame * facts :=
      let i := fnblk w in
      let w1 := open_blk (Some b) lp (S (fpos w)) w in
      let '(F2,w2) := walk_list P dt call (walk_s P dt call) l i [] F w1 in (F2, close_blk i w2).
    Lemma sub_R : forall l, Forall SR l -> forall lp eb b F w, Good F w b -> (forall v, In v (dnl l) -> Nm (ffid F) v) ->
      Res eb b (S (fpos w)) F w (subR lp l b F w).
    Proof. intros l H lp eb b F w G N. unfold subR. cbv zeta.
      pose proof (@list_R l H (fnblk w) [] F _ (open_good lp (S (fpos w)) G) N) as R.
      destruct (walk_list _ _ _ _ l (fnblk w) [] F _) as [F2 w2]. destruct R as (S2 & G2 & I2). cbn [fst snd] in *.
      change (fpos (open_blk (Some b) lp (S (fpos w)) w)) with (fpos w) in S2.
      assert (Qd : Quiet w2 (w2)) by apply qr.
      pose proof (step_trans S2 (q_step (fnblk w) (fnblk w) (S (fpos w)) Qd) (le_n _)) as S3.
      pose proof G as (_ & _ & Lb & _).
      pose proof (@close_step eb b lp w (S (fpos w)) _ Lb ltac:(lia) ltac:(destruct G as (_ & _ & _ & L0 & _); exact L0) S3) as S4.
      split; [exact S4|]. split; [|exact I2]. cbn [fst snd].
      destruct G as (_ & _ & _ & L0 & Lf & Wf). destruct G2 as (B2 & J2 & _ & _ & _ & _).
      destruct S4 as (_ & _ & Nb4 & Nf4 & _ & Wf4 & _).
      split; [eapply below_le; [exact B2|]; destruct Qd as (_ & _ & C & _); cbn [close_blk fnblk]; lia|].
      split; [exact J2|]. split; [lia|]. split; [lia|]. split; [lia|exact (Wf4 Wf)]. Qed.

    Lemma res_alt : forall r eb b lo F w F1 w1, Res eb b lo F w (F1,w1) -> (forall f o a, r <> Ends f o a) -> Res eb b lo F w (F1, with_alt r w1).
    Proof. intros r eb b lo F w F1 w1 (S0 & G1 & I1) Nr. split; [apply step_alt; [exact S0|destruct r; try exact Logic.I; exfalso; eapply Nr; reflexivity]|split; [exact G1|exact I1]]. Qed.
    Lemma stmt_R : forall s, SR s.
    Proof. refine (@WalkCounters.stmt_ind2 SR _ _ _ _ _).
      - intros s C. split; [intros _; apply leaf_R, C|congruence].
      - intros a b Ha Hb. split; [discriminate|]. intros _ eb bb F w G N.
        change (walk_s P dt call (SIf a b) bb F w) with (let '(F1,w1) := subR false a bb F w in
          let '(F2,w2) := subR false b bb F1 w1 in (F2, with_alt (Also (fpos w) (fpos w1)) (with_alt (Goto (pred (fpos w1)) (fpos w2)) w2))).
        rewrite dnums_if in N.
        assert (Na : forall v, In v (dnl a) -> Nm (ffid F) v) by (intros; apply N, in_or_app; auto).
        pose proof (@sub_R a Ha false eb bb F w G Na) as (S1 & G1 & I1). destruct (subR false a bb F w) as [F1 w1]. cbn [fst snd] in *.
        assert (Nb : forall v, In v (dnl b) -> Nm (ffid F1) v) by (rewrite I1; intros; apply N, in_or_app; auto).
        pose proof (@sub_R b Hb false eb bb F1 w1 G1 Nb) as (S2 & G2 & I2). destruct (subR false b bb F1 w1) as [F2 w2]. cbn [fst snd] in *.
        split; [|split; [exact G2|cbn [fst]; congruence]].
        assert (X : Step eb bb (S (fpos w)) w w2) by (refine (step_trans S1 S2 _); pose proof (proj1 (proj2 S1)); lia).
        cbn [snd]. apply step_alt; [apply step_alt; [exact X|exact Logic.I]|exact Logic.I].
      - intros b Hb. split; [discriminate|]. intros _ eb bb F w G N.
        change (walk_s P dt call (SLoop b) bb F w) with (let '(F1,w1) := subR true b bb F w in (F1, with_alt (Also (fpos w) (fpos w1)) w1)). rewrite dnums_loop in N.
        pose proof (@sub_R b Hb true eb bb F w G N) as R. destruct (subR true b bb F w) as [F1 w1]. refine (res_alt R _); intros; discriminate.
      - intros b Hb. split; [discriminate|]. intros _ eb bb F w G N.
        change (walk_s P dt call (SBlk b) bb F w) with (subR false b bb F w). rewrite dnums_blk in N. exact (@sub_R b Hb false eb bb F w G N).
      - intros l b [_ Hb]. split; [discriminate|]. intros _ eb bb F w G N.
        change (walk_s P dt call (SLab l b) bb F w) with
          (let '(F1,w1) := walk_s P dt call (SBlk b) bb F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some l) (fpos w1)) w1)).
        pose proof (Hb eq_refl eb bb F w G N) as R. destruct (walk_s P dt call (SBlk b) bb F w) as [F1 w1].
        refine (res_alt R _); intros; discriminate. Qed.
    Lemma all_R : forall l, Forall SR l.
    Proof. intro l. apply Forall_forall. intros. apply stmt_R. Qed.
  End W.

  (* ---------- the call ---------- *)
  Lemma params_R : forall P g i G w, i < fnblk w -> Below G (fnblk w) -> FI G -> base0 < ffid G ->
    Quiet w (snd (declare_params P g i G w)) /\ Below (fst (declare_params P g i G w)) (fnblk w) /\
    FI (fst (declare_params P g i G w)) /\ ffid (fst (declare_params P g i G w)) = ffid G.
  Proof. intros P g i G w Li Bl I Lt. unfold declare_params.
    set (f := fun (Fw:frame*facts) (p:nat*ty) => _).
    assert (K : forall l x, Quiet w (snd x) -> Below (fst x) (fnblk w) -> FI (fst x) -> ffid (fst x) = ffid G ->
      Quiet w (snd (fold_left f l x)) /\ Below (fst (fold_left f l x)) (fnblk w) /\ FI (fst (fold_left f l x)) /\ ffid (fst (fold_left f l x)) = ffid G).
    { induction l as [|p r IH]; intros x A B C D; [auto|]. cbn [fold_left].
      destruct x as [F u]. cbn [fst snd] in *. unfold f at 2 4 6 8. unfold s5_declare.
      set (sq := bs (blook u i) - 1). set (u1 := if s5_early P F (body g) (fst p) then u else _).
      assert (Q1 : Quiet u u1) by (unfold u1; destruct (s5_early _ _ _ _); [apply qr|apply q_C]).
      apply IH; cbn [fst snd].
      - exact (qtr A Q1).
      - destruct B as (B1 & B2 & B3). split; [|split; assumption]. cbn [fr_def fr_var fvar]. intros v b s. rewrite alook_cons.
        destruct (Nat.eqb (fst p) v); intro H; [injection H as <- <-; exact Li|exact (B1 v b s H)].
      - destruct C as (I1 & I2 & I3). split; [|split; assumption]. cbn [fr_def fr_var fvar ffid]. intros v b s _ _. apply Nmb. lia.
      - exact D. }
    apply (K (params g) (G,w)); [apply qr|exact Bl|exact I|reflexivity]. Qed.

  Theorem call_R : forall P dt d eb F w v g args b, Good F w b -> Res eb b (fpos w) F w (call_u P dt d F w v g args b).
  Proof. intros P dt d. induction d as [d IH] using lt_wf_ind. intros eb F w v g args b G.
    pose proof G as (Bl & I & Lb & L0 & Lf & Wf).
    assert (Triv : Res eb b (fpos w) F w (F, with_bad w)) by (apply res_of; [exact G|apply q_step, q_bad|apply freq_refl]).
    assert (Dn : forall F' w', Res eb b (fpos w) F w (F',w') -> forall t ds,
      Res eb b (fpos w) F w (let w7 := tickw w' in let w8 := with_C (mkC (HRes (ffid F) (fcall F)) t (inr (Some (fpos w7))) None) w7 in
        fold_left (recv_one (HRes (ffid F) (fcall F))) ds (fr_call F', w8))).
    { intros F' w' (S1 & G1 & I1) t ds. cbn [fst snd] in *. cbv zeta.
      set (w8 := with_C _ (tickw w')).
      assert (S8 : Step eb b (fpos w) w w8).
      { refine (step_trans (lo' := fpos w') S1 _ (proj1 (proj2 S1))).
        split; [exists []; rewrite app_nil_r; split; [reflexivity|constructor]|]. cbn [w8 with_C tickw fpos fnblk fnf].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|split; [auto|apply ea_refl; reflexivity]]. }
      assert (E1 : FrEq F' (fr_call F')) by (repeat split).
      assert (G8 : Good F' w8 b).
      { destruct G1 as (B1 & J1 & _). split; [eapply below_le; [exact B1|cbn; lia]|]. split; [exact J1|].
        destruct S8 as (_ & _ & Nb & Nf & _ & W8 & _). split; [lia|]. split; [lia|]. split; [lia|exact (W8 Wf)]. }
      assert (Go : forall l F0 w0, FrEq F' F0 -> Good F0 w0 b -> Step eb b (fpos w) w w0 -> Res eb b (fpos w) F w (fold_left (recv_one (HRes (ffid F) (fcall F))) l (F0, w0))).
      { induction l as [|x r IHl]; intros F0 w0 Ef Gf Sf.
        - cbn [fold_left]. split; [exact Sf|]. cbn [fst snd]. split; [exact Gf|]. rewrite (proj2 (proj2 (proj2 Ef))). exact I1.
        - cbn [fold_left]. unfold recv_one at 2.
          destruct (freq_define F0 w0 x) as [E Qd]. destruct (s1_define F0 w0 x) as [F1 w9]. cbn [fst snd] in E, Qd.
          assert (Q9 : Quiet w0 (with_E (of_value (vtype F1 x) (s3_copy (Rule.nodes (HRes (ffid F) (fcall F))) (vnodes F1 x))) w9)) by (eapply qtr; [exact Qd|apply q_E]).
          apply IHl; [exact (freq_trans Ef E)|exact (good_step (w := w0) Gf (q_step eb b (fpos w0) Q9) E)|].
          exact (step_trans (lo' := fpos w) Sf (q_step eb b (fpos w) Q9) (le_n _)). }
      apply Go; [exact E1| |exact S8]. destruct G8 as (B8 & J8 & R). split; [exact (freq_below E1 B8)|]. split; [exact (freq_FI E1 J8)|exact R]. }
    destruct (find_fn P g) as [h|] eqn:Eh.
    2:{ assert (E : call_u P dt d F w v g args b = (F, with_bad w)) by (destruct d; cbn [call_s]; rewrite Eh; reflexivity).
        rewrite E. exact Triv. }
    set (xs := map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) (combine (params h) args))).
    set (w1 := if nodup_b xs then w else with_bad w).
    assert (Q1 : Quiet w w1) by (unfold w1; destruct (nodup_b xs); [apply qr|apply q_bad]).
    set (pa := combine (params h) args).
    set (fa := fun (w0:facts) (pa0:nat*ty*nat) => let '((p,pt),a) := pa0 in
                 let ha := HArg (ffid F) (fcall F) p in
                 let w0 := s9_moveread F w0 a (Some pt) in
                 let w0 := with_C (mkC ha (fpos w) (inr (Some (fpos w))) None) w0 in
                 s3_put F w0 a (Some pt) (Rule.V ha 0) b).
    set (w2 := fold_left fa pa w1).
    assert (A : forall l u, Step eb b (fpos w) w u -> fpos u = fpos w -> Step eb b (fpos w) w (fold_left fa l u) /\ fpos (fold_left fa l u) = fpos w).
    { induction l as [|[[p pt] a] r IHr]; intros u Su Pu; [split; assumption|]. cbn [fold_left].
      set (u1 := s9_moveread F u a (Some pt)). set (u2 := with_C (mkC (HArg (ffid F) (fcall F) p) (fpos w) (inr (Some (fpos w))) None) u1).
      assert (Qu : Quiet u u2) by (eapply qtr; [apply q_moveread|apply q_C]).
      assert (Gu : Good F u b) by (eapply good_step; [exact G|exact Su|apply freq_refl]).
      assert (Gu2 : Good F u2 b) by (eapply good_step; [exact Gu|apply (q_step eb b (fpos u)), Qu|apply freq_refl]).
      assert (Lb2 : b < fnblk u2) by (destruct Gu2 as (_ & _ & H & _); exact H).
      assert (P2 : fpos u2 = fpos w) by (destruct Qu as (_ & Z & _); congruence).
      set (u3 := s3_put F u2 a (Some pt) (Rule.V (HArg (ffid F) (fcall F) p) 0) b).
      assert (S3 : Step eb b (fpos w) u2 u3) by (apply step_put; [apply qr|lia|exact Lb2|exact I]).
      assert (P3 : fpos u3 = fpos w).
      { unfold u3, s3_put, s1_decay. destruct (vtype F a) as [[| |k s]|]; try exact P2. destruct k; try exact P2;
        (destruct pt as [| |k' s']; try exact P2); destruct k'; exact P2. }
      change (fa u (p,pt,a)) with u3. apply IHr; [|exact P3].
      refine (step_trans (lo' := fpos w) (step_trans (lo' := fpos w) Su (q_step eb b (fpos w) Qu) (le_n _)) S3 (le_n _)). }
    destruct (A pa w1 (q_step eb b (fpos w) Q1) ltac:(destruct Q1 as (_ & Z & _); exact Z)) as [S2 P2]. fold w2 in S2, P2.
    assert (G2 : Good F w2 b) by (eapply good_step; [exact G|exact S2|apply freq_refl]).
    set (R := HRes (ffid F) (fcall F)).
    set (A0 := map (fun pa0 => (fst (fst pa0), HArg (ffid F) (fcall F) (fst (fst pa0)))) (filter (fun pa0 => holder_ (snd (fst pa0))) pa)).
    assert (Fin : forall wX, Step eb b (fpos w) w2 wX -> Res eb b (fpos w) F w
      (let w7 := tickw wX in let w8 := with_C (mkC R (fpos w) (inr (Some (fpos w7))) None) w7 in
        fold_left (recv_one R) v (fr_call F, w8))).
    { intros wX SX. apply (Dn F wX). apply res_of; [exact G| |apply freq_refl]. exact (step_trans (lo' := fpos w) S2 SX (le_n _)). }
    destruct d as [|d']; cbn [call_s]; rewrite Eh; cbv zeta.
    { match goal with |- context [tickw ?X] => apply (Fin X) end. exact (q_step eb b (fpos w) (q_E w2 _)). }
    change (st_never g (fstack F)) with false. cbv iota.
    change (fold_left _ pa (if nodup_b _ then w else with_bad w)) with w2.
    match goal with |- context [tickw ?X] => apply (Fin X) end.
    set (w3 := new_frame w2). set (i := fnblk w3). set (w4 := open_blk (Some b) false (fpos w3) w3).
    set (G0 := new_fr P h (fnf w4) (Some R) (g :: fstack F) (i, pred (fpos w4))).
    assert (S23 : Step eb b (fpos w) w2 w3).
    { split; [exists []; rewrite app_nil_r; split; [reflexivity|constructor]|]. cbn [w3 new_frame fpos fnblk fnf].
      split; [lia|]. split; [lia|]. split; [lia|]. split; [reflexivity|split; [auto|apply ea_refl; reflexivity]]. }
    assert (G3 : Good F w3 b) by (eapply good_step; [exact G2|exact S23|apply freq_refl]).
    assert (Lb3 : b < fnblk w3) by (destruct G3 as (_ & _ & H & _); exact H).
    assert (G4 : Good F w4 i) by (apply open_good; exact G3).
    assert (Id : ffid G0 = S (fnf w2)) by reflexivity.
    assert (Lt0 : base0 < ffid G0) by (rewrite Id; destruct G2 as (_ & _ & _ & _ & Z & _); lia).
    assert (B0 : Below G0 (fnblk w4)).
    { split; [intros ? ? ? H; discriminate H|]. split; [intros ? ? ? H; discriminate H|]. cbn. unfold i. lia. }
    assert (J0 : FI G0).
    { split; [intros ? ? ? H; discriminate H|]. split; [intros ? ? ? H; discriminate H|]. intros _ v0. apply Nmb, Lt0. }
    assert (Li4 : i < fnblk w4) by (cbn; unfold i; lia).
    destruct (@params_R P h i G0 w4 Li4 B0 J0 Lt0) as (Q45 & B5 & J5 & Id5).
    match goal with |- context [declare_params ?a ?b0 ?c ?d0 ?e] => change (declare_params a b0 c d0 e) with (declare_params P h i G0 w4) end.
    destruct (declare_params P h i G0 w4) as [G5 w5]. cbn [fst snd] in *.
    set (fc := fun (w0:facts) (p:nat*ty) => match alook_ A0 (fst p) with Some ha => with_E (s3_copy (Rule.nodes ha) (vnodes G5 (fst p))) w0 | None => w0 end). set (w6 := fold_left fc (params h) w5).
    assert (Q56 : Quiet w5 w6).
    { apply q_fold. intros u p. unfold fc. destruct (alook_ A0 (fst p)); [apply q_E|apply qr]. }
    assert (Q46 : Quiet w4 w6) by exact (qtr Q45 Q56).
    assert (G6 : Good G5 w6 i).
    { destruct G4 as (_ & _ & _ & L4 & Lf4 & W4). pose proof Q46 as (Z1 & Z2 & Z3 & Z4 & Z5).
      split; [rewrite Z3; exact B5|]. split; [exact J5|]. split; [lia|]. split; [lia|]. split; [lia|].
      exact (@q_wfb w4 w6 Q46 W4). }
    assert (Nb : forall v0, In v0 (dnl (body h)) -> Nm (ffid G5) v0) by (intros v0 _; apply Nmb; rewrite Id5; exact Lt0).
    assert (CO : forall ea Fa wa va ga aa ba, Good Fa wa ba -> Res ea ba (fpos wa) Fa wa (call_s P dt st_never d' Fa wa va ga aa ba)).
    { intros ea Fa wa va ga aa ba. apply (IH d'). lia. }
    pose proof (list_R (@all_R P dt (call_u P dt d') CO (body h)) (map fst (params h)) G6 Nb) as Rb.
    match goal with |- context [walk_body ?a ?b0 ?c ?d0 ?e ?f ?g0 ?k] => change (walk_body a b0 c d0 e f g0 k) with (walk_list P dt (call_u P dt d') (walk_s P dt (call_u P dt d')) (body h) i (map fst (params h)) G5 w6) end.
    destruct (walk_list P dt (call_u P dt d') (walk_s P dt (call_u P dt d')) (body h) i (map fst (params h)) G5 w6) as [G7 w7]. destruct Rb as (S67 & _ & _). cbn [fst snd] in *.
    assert (S47 : Step i i (S (fpos w3)) w4 (w7)).
    { assert (Z : fpos w6 = fpos w3) by (destruct Q46 as (_ & Z & _); exact Z). rewrite Z in S67.
      refine (step_trans (lo' := S (fpos w3)) (q_step i i (S (fpos w3)) Q46) _ (le_n _)).
      refine (step_trans (lo' := S (fpos w3)) S67 (q_step i i (S (fpos w3)) _) (le_n _)). apply qr. }
    pose proof (@close_step eb b false w3 (fpos w3) _ Lb3 (le_n _) ltac:(destruct G3 as (_ & _ & _ & Z & _); exact Z) S47) as S37.
    change (fpos w3) with (fpos w2) in S37.
    assert (P23 : fpos w3 = fpos w) by (change (fpos w3) with (fpos w2); exact P2).
    refine (step_trans (lo' := S (fpos w2)) S23 (step_alt _ S37 _) _); [exact Logic.I|lia]. Qed.
End H.
End WithTable.

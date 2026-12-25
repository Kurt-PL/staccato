(** RecordPlaces.v -- bridge A, the lemma on places: the locus that the run computes for a place ([TraceSem.tres]) is the locus of the walk
    ([Rule.s4_resolve]) under the naming of cells, wherever it starts at an object or at the cell of a name ([rooted]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Trace TraceSem RecordDefs.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma nl_eqb_eq : forall a b, nl_eqb a b = true <-> a = b.
Proof. induction a as [|x a IH]; destruct b; cbn; try (split; congruence). rewrite andb_true_iff, Nat.eqb_eq, IH.
  split; [intros [-> ->]; reflexivity|intro H; injection H; auto]. Qed.
Lemma tstep_fields : forall p, map tstep (fields p) = map pstep p.
Proof. intro p. unfold fields. rewrite map_map. apply map_ext. reflexivity. Qed.

(** the element choices change no static path *)
Lemma elems_pstep : forall p s q s1, elems p s = (Some q, s1) -> map pstep q = map pstep p.
Proof. induction p as [|f r IH]; intros s q s1 H; cbn [elems] in H.
  - unfold mret in H. injection H as <- <-. reflexivity.
  - destruct (Nat.eqb_spec f fE) as [->|N].
    + unfold mbind in H. destruct (choose_any s) as [[i|] s2] eqn:Ec; [|discriminate]. destruct (elems r s2) as [[r'|] s3] eqn:Er; [|discriminate].
      unfold mret in H. injection H as <- <-. cbn [map]. rewrite (IH _ _ _ Er). f_equal.
      unfold pstep. rewrite (is_elf_elf i), is_elf_fE. reflexivity.
    + unfold mbind in H. destruct (elems r s) as [[r'|] s2] eqn:Er; [|discriminate]. unfold mret in H. injection H as <- <-.
      cbn [map]. rewrite (IH _ _ _ Er). reflexivity. Qed.
Fixpoint pl_objs (pl:Syntax.place) : list nat := match pl with PObj o _ => [o] | PThru _ _ => [] | PCell c _ => pl_objs c end.
Lemma elems_resolve : forall F w pl s q s1, elems_pl pl s = (Some q, s1) ->
  rbase (s4_resolve F w q) = rbase (s4_resolve F w pl) /\ rpath (s4_resolve F w q) = rpath (s4_resolve F w pl)
  /\ pl_objs q = pl_objs pl /\ pl_vars q = pl_vars pl.
Proof. intros F w. induction pl as [o p|v p|c IH p]; intros s q s1 H; cbn [elems_pl] in H; unfold mbind at 1 in H.
  - destruct (elems p s) as [[p'|] s2] eqn:E; [|discriminate]. unfold mret in H. injection H as <- <-. cbn [s4_resolve pl_objs pl_vars].
    rewrite (elems_pstep _ _ E). destruct (isstatn o); repeat split.
  - destruct (elems p s) as [[p'|] s2] eqn:E; [|discriminate]. unfold mret in H. injection H as <- <-. cbn [s4_resolve pl_objs pl_vars rbase rpath].
    rewrite (elems_pstep _ _ E). repeat split.
  - destruct (elems_pl c s) as [[c'|] s2] eqn:E; [|discriminate]. unfold mbind in H. destruct (elems p s2) as [[p'|] s3] eqn:E2; [|discriminate].
    unfold mret in H. injection H as <- <-. destruct (IH _ _ _ E) as (A & B & C & D). cbn [s4_resolve pl_objs pl_vars rbase rpath].
    rewrite A, B, C, D, (elems_pstep _ _ E2). repeat split. Qed.

(** what a way does to the ghost: the maps of names stay, the next cell only grows *)
Definition gmono (g g':ghost) : Prop := vm g' = vm g /\ nv g <= nv g' /\ rslot g' = rslot g /\ stk (bks g') = stk (bks g).
Lemma gmono_refl : forall g, gmono g g. Proof. intro. repeat split; apply le_n. Qed.
Lemma gmono_trans : forall a b c, gmono a b -> gmono b c -> gmono a c.
Proof. intros a b c (A & B & C & D) (A' & B' & C' & D'). repeat split; try congruence. lia. Qed.
Lemma stk_book : forall b e, stk (book b e) = stk b. Proof. intros b []; reflexivity. Qed.
Lemma stk_books : forall l b, stk (fold_left book l b) = stk b.
Proof. induction l as [|e r IH]; intro b; [reflexivity|]. cbn [fold_left]. rewrite IH. apply stk_book. Qed.
Lemma gmono_emit : forall g l, gmono g (emit g l). Proof. intros. repeat split; [apply le_n|apply stk_books]. Qed.
(** every cell of a name in [vms] is older than the next one *)
Definition below (n:nat) (vms:list (list (nat*nat))) : Prop := forall m v c, In m vms -> In (v,c) m -> c < n.
Lemma fresh_unrooted : forall vms n c sp, below n vms -> n <= c -> rooted vms (vobj c, sp) = false.
Proof. intros vms n c sp B L. unfold rooted. cbn [fst]. apply orb_false_iff. split.
  - unfold vobj. replace (2*c+1) with (1 + 2*c) by lia. rewrite Nat.even_add_mul_2. reflexivity.
  - apply not_true_iff_false. intro H. apply existsb_exists in H as (m & Im & H). apply existsb_exists in H as ((v,c') & Iv & E).
    apply Nat.eqb_eq in E. unfold vobj in E. cbn [snd] in E. specialize (B m v c' Im Iv). lia. Qed.

(** the load: it goes on by the same locus, or by a fresh cell *)
Lemma tload_spec : forall g lc g2 lc2, tload g lc = (g2, lc2) -> gmono g g2 /\ (lc2 = lc \/ exists c, nv g <= c /\ lc2 = own_l c).
Proof. intros g lc g2 lc2 H. unfold tload in H. destruct (evl (tst (bks g)) lc) as [[q ?]|]; [|injection H as <- <-; split; [apply gmono_refl|auto]].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection H as <- <-; split; [apply gmono_refl|auto]].
  match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; split; [apply gmono_refl|auto]|].
  cbv zeta in H. match type of H with (if ?c then _ else _) = _ => destruct c end.
  - injection H as <- <-. split; [apply gmono_emit|auto].
  - cbn [gfresh] in H. injection H as <- <-. split.
    + unfold adopt. eapply gmono_trans; [|apply gmono_emit]. eapply gmono_trans; [|apply gmono_emit].
      repeat split. cbn. lia.
    + right. exists (nv g). split; [lia|reflexivity]. Qed.

Lemma tres_gmono : forall e pl g sg g1 lc r s1, tres e g pl sg = (g1, lc, r, s1) -> gmono g g1.
Proof. intros e. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 H; cbn [tres] in H.
  - injection H as <- <- <- <-. apply gmono_refl.
  - injection H as <- <- <- <-. apply gmono_refl.
  - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:E. specialize (IH _ _ _ _ _ _ E).
    destruct r0 as [[l orig]|]; [|injection H as <- <- <- <-; exact IH].
    destruct (cellv s0 l) as [[|[] [o0 p0] lam f]|]; try (injection H as <- <- <- <-; exact IH);
      (destruct (tload g0' lc0) as [g2 lc2] eqn:T; injection H as <- <- <- <-; exact (gmono_trans IH (proj1 (tload_spec _ _ T)))). Qed.

Section Place.
  Variables (F:Rule.frame) (w:facts) (sn:nat) (e:env) (fsK:list (nat*env)) (vmsK:list (list (nat*nat))).
  (** what is asked of the names of the place: a static name is bound to nothing and is one of the counted ones; a name that is read through has
      a cell *)
  Definition pl_ok (g:ghost) (pl:Syntax.place) : Prop :=
    (forall o, In o (pl_objs pl) -> isstatn o = true -> in_force e o = false /\ statk o < sn) /\
    (forall v, In v (pl_vars pl) -> exists c, alook (vm g) v = Some c).

  Theorem place_loc : forall pl g sg g1 lc r s1,
    pl_ok g pl -> below (nv g) (vm g :: vmsK) -> tres e g pl sg = (g1, lc, Some r, s1) -> rooted (vm g :: vmsK) lc = true ->
    loc_is sn ((ffid F, e) :: fsK) (vm g :: vmsK) lc (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) = true.
  Proof.
    induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 [So Vv] Bl H Ro; cbn [tres] in H.
    - injection H as _ <- H _. cbn [s4_resolve]. unfold loc_is. cbn [fst snd]. destruct (isstatn o) eqn:St.
      + destruct (So o (or_introl eq_refl) St) as [Nf Lt]. rewrite Nf. cbn [rbase rpath]. apply andb_true_iff. split.
        { apply nl_eqb_eq, tstep_fields. }
        apply andb_true_iff. split.
        { unfold oobj. rewrite Nat.even_mul. reflexivity. }
        apply Nat.leb_le. match goal with |- context [if ?c then _ else _] => destruct c end; unfold oobj, stid; lia.
      + cbn [rbase rpath]. apply andb_true_iff. split; [apply nl_eqb_eq, tstep_fields|].
        cbn [existsb fst snd]. rewrite Nat.eqb_refl. cbn [andb]. destruct (in_force e o) eqn:Nf.
        * destruct (alook (eo e) o) as [i|] eqn:Eo; [|discriminate H]. rewrite Nat.eqb_refl. reflexivity.
        * cbn [andb] in H. discriminate H.
    - injection H as _ <- Hr _. cbn [s4_resolve rbase rpath]. unfold loc_is. cbn [fst snd].
      destruct (Vv v (or_introl eq_refl)) as [c Hc]. unfold vc. rewrite Hc.
      destruct (alook (ev e) v) as [[|[] [o0 p0] lam f]|]; try discriminate Hr;
        (apply andb_true_iff; split;
          [apply nl_eqb_eq; cbn [map tstep]; rewrite tstep_fields; reflexivity
          |cbn [combine existsb fst snd]; rewrite Nat.eqb_refl, Hc, Nat.eqb_refl; reflexivity]).
    - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:E.
      destruct r0 as [[l orig]|]; [|discriminate H].
      pose proof (tres_gmono _ _ _ _ E) as M.
      assert (K : exists g2 lc2, tload g0' lc0 = (g2, lc2) /\ lc = (fst lc2, snd lc2 ++ Dr :: fields p)).
      { destruct (cellv s0 l) as [[|[] [o0 p0] lam f]|]; try discriminate H;
          (destruct (tload g0' lc0) as [g2 lc2]; injection H as _ <- _ _; exists g2, lc2; split; reflexivity). }
      destruct K as (g2 & lc2 & T & ->).
      destruct (tload_spec _ _ T) as [_ [->|(t & Lt & ->)]].
      2:{ exfalso. cbn [own_l fst] in Ro. rewrite (@fresh_unrooted (vm g :: vmsK) (nv g)) in Ro; [discriminate|exact Bl|].
          destruct M as (_ & M & _). lia. }
      assert (Ok : pl_ok g c) by (split; [exact So|exact Vv]).
      specialize (IH g sg g0' lc0 (l,orig) s0 Ok Bl E).
      assert (Ro0 : rooted (vm g :: vmsK) lc0 = true) by exact Ro.
      specialize (IH Ro0). cbn [s4_resolve rbase rpath]. unfold loc_is in *. cbn [fst snd].
      apply andb_prop in IH as [P B]. apply nl_eqb_eq in P. apply andb_true_iff. split; [|exact B].
      apply nl_eqb_eq. rewrite map_app, P. cbn [map tstep]. rewrite tstep_fields. reflexivity.
  Qed.
End Place.
End WithTable.

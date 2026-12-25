(** WritesLogged.v -- [H_tail]: every event that writes is before some entry of the log. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceSem LoggedRun LifetimeCover RecordStatement.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition noisy (e:event) : bool := existsb (fun a => writes (snd a)) (accs_e e).
Definition Tl (g:ghost) (L:ulog) : Prop :=
  forall l1 e l2, evs g = l1 ++ e :: l2 -> noisy e = true -> exists x, In x L /\ length l2 < en x.

Lemma tl_evs : forall g g' L, evs g' = evs g -> Tl g L -> Tl g' L.
Proof. intros g g' L E H l1 e l2 Q N. rewrite E in Q. exact (H l1 e l2 Q N). Qed.
Lemma tl_note : forall g g' p lap fs L, evs g' = evs g -> Tl g' (note g p lap fs L).
Proof. intros g g' p lap fs L E l1 e l2 Q _. rewrite E in Q. eexists. split; [left; reflexivity|]. cbn [en]. rewrite Q, length_app. cbn [length]. lia. Qed.
Lemma split_app : forall (a b l1 l2:list event) e, a ++ b = l1 ++ e :: l2 -> In e a \/ exists m, b = m ++ e :: l2.
Proof. induction a as [|y a IH]; intros b l1 l2 e H; [right; exists l1; exact H|]. destruct l1 as [|z l1]; cbn [app] in H.
  - injection H as -> _. left. left. reflexivity.
  - injection H as _ H. destruct (@IH _ _ _ _ H) as [I|M]; [left; right; exact I|right; exact M]. Qed.
Lemma tl_emit : forall g l L, (forall e, In e l -> noisy e = false) -> Tl g L -> Tl (emit g l) L.
Proof. intros g l L Q H l1 e l2 E N. cbn [emit evs] in E. destruct (@split_app _ _ _ _ _ E) as [I|(m & M)].
  - apply in_rev in I. rewrite (Q _ I) in N. discriminate N.
  - exact (H _ _ _ M N). Qed.

Lemma silent_q : forall e, silent e -> noisy e = false.
Proof. intros e [S _]. unfold noisy. apply not_true_is_false. intro H. apply existsb_exists in H as (a & I & W). rewrite (S a I) in W. discriminate W. Qed.
Lemma tl_quiet : forall g g' L, quietly g g' -> Tl g L -> Tl g' L.
Proof. intros g g' L (l & E & F) H l1 e l2 Q N. rewrite E in Q. destruct (@split_app _ _ _ _ _ Q) as [I|(m & M)].
  - apply in_rev in I. rewrite Forall_forall in F. rewrite (silent_q (F _ I)) in N. discriminate N.
  - exact (H _ _ _ M N). Qed.

Lemma tl_gtemps : forall n g L, Tl g L -> Tl (gtemps n g) L.
Proof. intros n g L H. unfold gtemps. apply tl_emit; [|exact H]. intros e I. apply in_map_iff in I as (c & <- & _). reflexivity. Qed.
Lemma tl_tstuck : forall s e g sg L, Tl g L -> Tl (tstuck s e g sg) L.
Proof. intros s e g sg L H. unfold tstuck. destruct (stuck_loci s e g sg) as [g1 l] eqn:E.
  apply tl_emit. { intros x I. apply in_map_iff in I as (c & <- & _). apply silent_q. apply reads_silent. }
  assert (Qg : quietly g g1).
  { unfold stuck_loci in E. destruct s;
      try (injection E as <- _; apply quietly_refl);
      (match type of E with context [tplace e g ?pl sg] => destruct (tplace e g pl sg) as [[[g2 lc] r] s1] eqn:T end;
       injection E as <- _; unfold tplace in T; exact (tres_quiet _ _ _ _ T)). }
  exact (tl_quiet Qg H). Qed.

Lemma tl_gkill : forall e n0 g L, Tl g L -> Tl (gkill e n0 g) L.
Proof. intros e n0 g L. unfold gkill. generalize (rev (skipn n0 (decl e))). intro l. revert e g.
  induction l as [|d l IH]; intros e g H; cbn [fold_left snd]; [exact H|]. apply IH.
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  assert (H2 : Tl g2 L). { unfold g2. destruct (alook (eo e) (dn d)); [|exact H]. apply tl_emit; [|exact H]. intros x [<-|[]]. reflexivity. }
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (H3 : Tl g3 L). { unfold g3. destruct (alook (vm g2) (dn d)); [|exact H2]. apply tl_emit; [|exact H2]. intros x [<-|[]]. reflexivity. }
  unfold gunbind. destruct (rev (vstack g3)); exact H3. Qed.

Section U.
  Variable Q : prog.
  Definition SOK (fu:nat) : Prop := forall s p fr base d K e g sg L, Tl g L ->
    Tl (snd (fst (uexec Q fu p fr base d K s e g sg L))) (snd (uexec Q fu p fr base d K s e g sg L)).
  Definition LOK (f:nat) : Prop := forall l p fr base d K e g sg L, Tl g L ->
    Tl (snd (fst (ugo Q f fr d K l p base e g sg L))) (snd (ugo Q f fr d K l p base e g sg L)).
  Lemma list_of : forall f, SOK f -> LOK f.
  Proof. intros f IH l. induction l as [|s r IHr]; intros p fr base d K e g sg L H; cbn [ugo]; [exact H|].
    pose proof (IH s p fr base d K e g sg L H) as X.
    destruct (uexec Q f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *; [|exact X].
    destruct (retstop s e1); [exact X|]. apply IHr, X. Qed.
  Definition BOK (fu:nat) : Prop := forall b p fr base d K e g sg L, Tl g L ->
    Tl (snd (fst (uexec Q fu p fr base d K (SBlk b) e g sg L))) (snd (uexec Q fu p fr base d K (SBlk b) e g sg L)).
  Lemma scope_end : forall e1 n0 sg1 g1 L1 q fr K, Tl g1 L1 ->
    let r := kill_decl e1 n0 sg1 in
    let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
    Tl g2 (match r with (Some e2, _) => note g2 q None ((fr,e2)::K) L1 | _ => L1 end).
  Proof. intros e1 n0 sg1 g1 L1 q fr K H. cbv zeta. destruct (kill_decl e1 n0 sg1) as [[e2|] sg2]; [apply tl_note; reflexivity|apply tl_gkill, H]. Qed.
  Lemma blk_of : forall f, LOK f -> BOK (S f).
  Proof. intros f LO b p fr base d K e g sg L H. cbn [uexec].
    pose proof (LO b p fr base d K e g sg L H) as X.
    change ((fix go (l : list stmt) (p0 base0 : nat) (e0 : env) (g1 : ghost) (sg0 : Sem.st) (L0 : ulog) {struct l} : res_ :=
               match l with
               | [] => (Some e0, sg0, g1, L0)
               | s :: r => match uexec Q f p0 fr base0 d K s e0 g1 sg0 L0 with
                           | (Some e1, sg1, g2, L1) => if retstop s e1 then (Some e1, sg1, g2, L1)
                                                       else go r (p0 + TokenGhost.npos Q d s) (base0 + TokenGhost.nframes Q d s) e1 g2 sg1 L1
                           | (None, sg1, g2, L1) => (None, sg1, g2, L1) end
               end) b p base e g sg L) with (ugo Q f fr d K b p base e g sg L).
    destruct (ugo Q f fr d K b p base e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *; [|exact X].
    exact (@scope_end e1 (length (decl e)) sg1 g1 L1 (p + pl_ Q d b + 1) fr K X). Qed.
  Theorem stmt_tl : forall fu, SOK fu /\ BOK fu.
  Proof.
    induction fu as [|f [IH IHb]]; [split; intros ? ? ? ? ? ? ? ? ? ? H; exact H|].
    pose proof (list_of IH) as LO. split; [|exact (blk_of LO)].
    intros s p fr base d K e g sg L H.
    assert (Leaf : let L0 := note g (S p) None ((fr,e)::K) L in
      let r := match exec_s Q (S f) s e sg with
        | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 (S p) None ((fr,e1)::K) L0)
        | (None, sg1) => ((None, sg1), tstuck s e g sg, L0) end in
      Tl (snd (fst r)) (snd r)).
    { cbv zeta. destruct (exec_s Q (S f) s e sg) as [[e1|] sg1]; cbn [fst snd].
      - apply tl_note. reflexivity.
      - apply tl_tstuck, tl_note. reflexivity. }
    destruct s; try (cbn [uexec]; exact Leaf).
    - (* SIf *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SIf ?x0 ?x1)] => rename x0 into a, x1 into b end. clear Leaf. cbn [uexec].
      destruct (choose 2 sg) as [[c|] sg0]; [|exact H].
      assert (Br : forall l p0 b0,
        let r := (match ugo Q f fr d K l p0 b0 e g sg0 L with
          | ((Some e1, sg1), g1, L1) => let r := kill_decl e1 (length (decl e)) sg1 in
              let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end in
              (r, g2, match r with
                      | (Some e2, _) => note g2 (if Nat.eqb c 0 then p + pl_ Q d a + 1 else p + pl_ Q d a + 1 + pl_ Q d b + 1) None ((fr,e2)::K) L1
                      | _ => L1 end)
          | bad => bad end) in Tl (snd (fst r)) (snd r)).
      { intros l p0 b0. cbv zeta. pose proof (LO l p0 fr b0 d K e g sg0 L H) as X.
        destruct (ugo Q f fr d K l p0 b0 e g sg0 L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *; [|exact X].
        exact (@scope_end e1 (length (decl e)) sg1 g1 L1 _ fr K X). }
      destruct (Nat.eqb c 0); [exact (Br a p base)|exact (Br b (p + pl_ Q d a + 1) (base + fl_ Q d a))].
    - (* SLoop *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SLoop ?x0)] => rename x0 into b end. clear Leaf. cbn [uexec].
      destruct (choose 2 sg) as [[c|] sg0]; [|exact H]. destruct (Nat.eqb c 1); [|exact H].
      pose proof (IHb b p fr base d K e g sg0 L H) as X.
      destruct (uexec Q f p fr base d K (SBlk b) e g sg0 L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *; [|exact X].
      destruct (retstop (SBlk b) e1); [exact X|]. apply IH. apply tl_note. reflexivity.
    - (* SBlk *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SBlk ?x0)] => rename x0 into b end.
      exact (@blk_of f LO b p fr base d K e g sg L H).
    - (* SCall *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SCall ?x0 ?x1 ?x2)] => rename x0 into v, x1 into f0, x2 into args end. clear Leaf. cbn [uexec].
      destruct (find_fn Q f0) as [callee|]; [|exact H].
      set (L1 := note g (S p) None ((fr,e)::K) L).
      destruct (targs args (params callee) e g sg []) as [g1 pm].
      match goal with |- context [match ?m sg with _ => _ end] => destruct (m sg) as [[ae|] sg1] end.
      2:{ cbn [fst snd]. apply tl_tstuck. apply tl_note. reflexivity. }
      unfold gfreshn. cbv beta iota zeta.
      match goal with |- context [note ?gg (S p) None ?fs L1] => set (gin := gg); set (L2 := note gin (S p) None fs L1) end.
      assert (H2 : Tl gin L2) by (apply tl_note; reflexivity).
      match goal with |- context [?goc (body callee) (S p) (S base) ?ne0 gin sg1 L2] =>
        change (goc (body callee) (S p) (S base) ne0 gin sg1 L2) with (ugo Q f (S base) (pred d) ((fr, snd ae)::K) (body callee) (S p) (S base) ne0 gin sg1 L2) end.
      match goal with |- context [ugo Q f ?a ?b ?c (body callee) ?pp ?bb ?ne0 gin sg1 L2] =>
        pose proof (LO (body callee) pp a bb b c ne0 gin sg1 L2 H2) as X;
        destruct (ugo Q f a b c (body callee) pp bb ne0 gin sg1 L2) as [[[[ne|] sg2] g3] L3] end; cbn [fst snd] in X.
      2:{ cbn [fst snd]. exact (@tl_evs g3 _ L3 eq_refl X). }
      match goal with |- context [emit g3 ?l] => set (g4 := emit g3 l) end.
      assert (H4 : Tl g4 L3).
      { subst g4. apply tl_emit; [|exact X]. intros x I. apply in_app_or in I as [I|I]; apply in_map_iff in I as (c & <- & _); reflexivity. }
      match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] end; cbn [fst snd].
      + apply tl_note. reflexivity.
      + exact (@tl_evs g4 _ L3 eq_refl H4).
    - (* SDecl *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SDecl ?x0 ?x1)] => rename x0 into v, x1 into t end. clear Leaf. cbn [uexec].
      destruct (exec_s Q (S f) (SDecl v t) e sg) as [[e1|] sg1]; cbn [fst snd]; [|apply tl_tstuck, H].
      refine (@tl_evs (gtemps (nv g) (atom (SDecl v t) e g sg e1 sg1)) _ L eq_refl _). apply tl_gtemps.
      exact (@tl_evs g _ L eq_refl H).
    - (* SLab *)
      clear Leaf. cbn [uexec]. match goal with |- context [uexec Q f p fr base d K (SBlk ?x0) e g sg L] => pose proof (IH (SBlk x0) p fr base d K e g sg L H) as X;
        destruct (uexec Q f p fr base d K (SBlk x0) e g sg L) as [[[[e1|] sg1] g1] L1]; exact X end. Qed.
End U.

Theorem run_tl : forall P entry fuel chs, Tl (snd (fst (urun P entry fuel chs))) (snd (urun P entry fuel chs)).
Proof. intros P entry fuel chs. unfold urun. destruct (find_fn P entry) as [m|].
  - apply (proj1 (@stmt_tl P fuel)). intros l1 e l2 E. destruct l1; discriminate E.
  - cbn [fst snd]. intros l1 e l2 E. destruct l1; discriminate E. Qed.

(** [H_tail] *)
Theorem tail_of : forall P entry fuel chs i l k, In (l,k) (accs (rev (evs (snd (fst (urun P entry fuel chs))))) i) -> writes k = true ->
  exists x, In x (log_of P entry fuel chs) /\ i < en x.
Proof. intros P entry fuel chs i l k I W. unfold accs in I.
  destruct (nth_error (rev (evs (snd (fst (urun P entry fuel chs))))) i) as [e|] eqn:E; [|destruct I].
  apply nth_error_split in E as (a & b & E & Ln).
  assert (R : evs (snd (fst (urun P entry fuel chs))) = rev b ++ e :: rev a).
  { apply (f_equal (@rev event)) in E. rewrite rev_involutive, rev_app_distr in E. cbn [rev] in E. rewrite <- app_assoc in E. exact E. }
  assert (N : noisy e = true). { unfold noisy. apply existsb_exists. exists (l,k). split; [exact I|exact W]. }
  destruct (@run_tl P entry fuel chs _ _ _ R N) as (x & Ix & L). exists x. split; [unfold log_of; apply -> in_rev; exact Ix|].
  rewrite length_rev, Ln in L. exact L. Qed.
End WithTable.

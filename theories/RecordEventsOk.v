(** RecordEventsOk.v -- every event of a run is [ScopeInv.ev_ok] at its state ([run_ok]); a part of bridge A. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceSem PlaceLemma LoggedRun ScopeInv.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Fixpoint okl (i:nat) (l:list event) (s:state) : Prop :=
  match l with [] => True | e :: r => ev_ok s e /\ okl (S i) r (exec1 i e s) end.
Lemma okl_app : forall a i b s, okl i (a ++ b) s <-> okl i a s /\ okl (i + length a) b (run_from i a s).
Proof. induction a as [|e a IH]; intros i b s; cbn [app okl length run_from].
  - rewrite Nat.add_0_r. tauto.
  - rewrite IH. replace (S i + length a) with (i + S (length a)) by lia. tauto. Qed.
Lemma run_app : forall a i b s, run_from i (a ++ b) s = run_from (i + length a) b (run_from i a s).
Proof. induction a as [|e a IH]; intros i b s; cbn [app length run_from].
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. f_equal. lia. Qed.
Lemma okl_even : forall l i s, okl i l s -> evenrefs s -> evenrefs (run_from i l s).
Proof. induction l as [|e l IH]; intros i s O E; cbn [run_from]; [exact E|]. destruct O as [A B]. apply IH; [exact B|]. apply evenrefs_step; assumption. Qed.

End WithTable.
Abbreviation GT g := (tst (bks g)).
Section WithTable.
Context {TB:Table}.
End WithTable.
Abbreviation GN g := (tn (bks g)).
Section WithTable.
Context {TB:Table}.
(** an exclusive reference by which a way goes on from an object of its own is the third event of a load, never one of the first two of a stretch *)
Definition own_new (e:event) : bool := match e with EAdopt q x _ via => tx x && own_cell q via | _ => false end.
Definition fmt (l:list event) : Prop := forall i e, nth_error l i = Some e -> own_new e = true -> 2 <= i.
Lemma fmt_nil : fmt []. Proof. intros [|i] e H; discriminate H. Qed.
Lemma fmt_app : forall a b, fmt a -> fmt b -> fmt (a ++ b).
Proof. intros a b A B i e H O. destruct (Nat.lt_ge_cases i (length a)) as [L|L].
  - rewrite nth_error_app1 in H by exact L. exact (A i e H O).
  - rewrite nth_error_app2 in H by exact L. pose proof (B _ e H O). lia. Qed.
Lemma fmt_none : forall l, Forall (fun e => own_new e = false) l -> fmt l.
Proof. intros l F i e H O. rewrite Forall_forall in F. rewrite (F e (nth_error_In _ _ H)) in O. discriminate O. Qed.
Definition Reach (g g':ghost) : Prop :=
  exists l, evs g' = rev l ++ evs g /\ GT g' = run_from (GN g) l (GT g) /\ (GN g' = GN g + length l /\ fmt l) /\ okl (GN g) l (GT g).
Lemma reach_same : forall g g', evs g' = evs g -> GT g' = GT g -> GN g' = GN g -> Reach g g'.
Proof. intros g g' A B C. exists []. cbn. rewrite Nat.add_0_r. pose proof fmt_nil. auto. Qed.
Lemma reach_refl : forall g, Reach g g. Proof. intro. apply reach_same; reflexivity. Qed.
Lemma reach_trans : forall a b c, Reach a b -> Reach b c -> Reach a c.
Proof. intros a b c (l & A & B & [C C2] & D) (m & E & F & [G G2] & H). exists (l ++ m).
  rewrite E, A, rev_app_distr, app_assoc. split; [reflexivity|]. rewrite F, B, C, run_app. split; [reflexivity|].
  rewrite G, C, length_app. split; [split; [lia|apply fmt_app; assumption]|]. apply okl_app. split; [exact D|]. rewrite C, B in H. exact H. Qed.
Lemma reach_even : forall g g', Reach g g' -> evenrefs (GT g) -> evenrefs (GT g').
Proof. intros g g' (l & _ & B & _ & D) E. rewrite B. apply okl_even; assumption. Qed.
Lemma book_st : forall b e, tst (book b e) = exec1 (tn b) e (tst b) /\ tn (book b e) = S (tn b).
Proof. intros b []; split; reflexivity. Qed.
Lemma reach_emit : forall g l, okl (GN g) l (GT g) -> fmt l -> Reach g (emit g l).
Proof. intros g l O Fm. exists l. split; [reflexivity|].
  assert (X : GT (emit g l) = run_from (GN g) l (GT g) /\ GN (emit g l) = GN g + length l /\ okl (GN g) l (GT g)); [clear Fm|destruct X as (X1 & X2 & X3); auto]. unfold emit. cbn [bks]. clear -O. revert O. generalize (bks g).
  induction l as [|e l IH]; intros b O; cbn [fold_left run_from length okl] in *; [rewrite Nat.add_0_r; auto|].
  destruct O as [A B]. destruct (book_st b e) as [S1 N1]. rewrite <- S1, <- N1 in B. destruct (IH _ B) as (I1 & I2 & I3).
  rewrite I1, I2, S1, N1. split; [reflexivity|]. split; [lia|]. rewrite <- S1, <- N1. split; assumption. Qed.
(** events whose condition holds at every state *)
Definition always (e:event) : Prop := forall s, ev_ok s e.
Lemma okl_always : forall l i s, Forall always l -> okl i l s.
Proof. induction l as [|e l IH]; intros i s F; [exact I|]. inversion F as [|? ? A B]; subst. split; [apply A|apply IH, B]. Qed.
Lemma reach_always : forall g l, Forall always l -> Reach g (emit g l).
Proof. intros g l F. apply reach_emit; [apply okl_always; assumption|]. apply fmt_none. eapply Forall_impl; [|exact F]. intros e A.
  destruct e; try reflexivity. cbn [own_new]. specialize (A (mkS [] (fun _ => (0,[])))). cbn [ev_ok sm] in A. destruct A as (_ & _ & A).
  destruct (own_cell q via); [|apply andb_false_r]. exfalso. exact (A eq_refl eq_refl). Qed.

(** a source that is an object, or is reached through a dereference *)
Definition good_src (l:locus) : Prop := Nat.even (fst l) = true \/ negb (names (snd l)) = true.
Lemma names_dr : forall a b, negb (names (a ++ Dr :: b)) = true.
Proof. intros. unfold names. rewrite negb_involutive, existsb_app. cbn [existsb is_dr orb]. apply orb_true_r. Qed.
Lemma even_oobj : forall o, Nat.even (oobj o) = true.
Proof. intro. unfold oobj. rewrite Nat.even_mul. reflexivity. Qed.
Lemma always_move : forall src dst k tk, Forall always (move_ev src dst k tk).
Proof. intros. unfold move_ev.
  assert (M : forall b, always (EMake dst (fst src, snd src ++ [Dr]) b)).
  { intros b s. right. cbn [fst snd]. apply names_dr. }
  destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k; repeat (apply Forall_cons); try apply Forall_nil; try apply M; intro; exact I. Qed.
Lemma always_mv : forall e g w dst tk, Forall always (mv_var e g w dst tk).
Proof. intros. unfold mv_var. destruct (vkd e w); [apply always_move|constructor]. Qed.
Lemma always_ends : forall (A:Type) (f:A -> nat) l, Forall always (map (fun c => EEnd (f c)) l).
Proof. intros. apply Forall_forall. intros x I0. apply in_map_iff in I0 as (c & <- & _). intro. exact I. Qed.

Lemma look_In : forall m q t, look m q = Some t -> exists p, In (p,t) m /\ fst p = fst q.
Proof. induction m as [|[p u] m IH]; intros q t H; cbn [look] in H; [discriminate|]. destruct (pleqb p q) eqn:E.
  - injection H as ->. exists p. split; [left; reflexivity|]. unfold pleqb in E. apply andb_prop in E as [E _]. apply Nat.eqb_eq. exact E.
  - destruct (IH _ _ H) as (p' & I0 & F). exists p'. split; [right; exact I0|exact F]. Qed.

(** a source leads to a place of an object *)
Lemma src_even : forall s lc q ds, evenrefs s -> good_src lc -> evl s lc = Some (q,ds) -> Nat.even (fst q) = true.
Proof. intros s lc q ds E G Ev. pose proof (@plc_even s lc E G) as P. unfold plc in P. rewrite Ev in P. exact P. Qed.
Lemma reach_tload : forall g lc g2 lc2, tload g lc = (g2, lc2) -> evenrefs (GT g) -> good_src lc -> Reach g g2.
Proof. intros g lc g2 lc2 H E Gs. unfold tload in H.
  destruct (evl (GT g) lc) as [[q ds0]|] eqn:Evq; [|injection H as <- <-; apply reach_refl]. pose proof (src_even E Gs Evq) as Ev.
  destruct (look (sm (GT g)) q) as [y|] eqn:Lk; [|injection H as <- <-; apply reach_refl].
  match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; apply reach_refl|].
  cbv zeta in H. match type of H with (if ?c then _ else _) = _ => destruct c eqn:Tx end.
  - injection H as <- <-.
    assert (No : own_cell q lc = false) by (unfold own_cell; destruct (Nat.eqb_spec (fst lc) (fst q)) as [Q|_]; [rewrite Q, <- Nat.negb_even, Ev; reflexivity|rewrite andb_false_r; reflexivity]).
    apply reach_emit; [|apply fmt_none; constructor; [cbn [own_new]; rewrite No; apply andb_false_r|constructor]].
    split; [|exact I]. split; [apply E|]. split; [intros _; exact Ev|rewrite No; discriminate].
  - assert (No : own_cell q lc = false) by (unfold own_cell; destruct (Nat.eqb_spec (fst lc) (fst q)) as [Q|_]; [rewrite Q, <- Nat.negb_even, Ev; reflexivity|rewrite andb_false_r; reflexivity]).
    cbn [gfresh] in H. injection H as <- <-. unfold adopt.
    match goal with |- Reach g (emit (emit ?g1 ?l) ?m) => assert (Q : emit (emit g1 l) m = emit g1 (l ++ m));
      [unfold emit; cbn [evs vm vstack nv rslot bks]; rewrite rev_app_distr, <- app_assoc, fold_left_app; reflexivity|rewrite Q; clear Q; apply (@reach_trans g g1)] end;
      [apply reach_same; reflexivity|].
    assert (Ne : sm (GT g) <> []) by (intro Z; rewrite Z in Lk; discriminate Lk).
    apply reach_emit.
    + apply okl_app.
      match goal with |- ?A /\ _ => assert (O1 : A) end.
      { unfold cut_evs. match goal with |- context [tx ?x] => destruct (tx x) end; [|split; exact I].
        split; [exact I|]. split; [|exact I]. split; [apply E|]. split; [intros _; exact Ev|rewrite No; discriminate]. }
      split; [exact O1|].
      * split; [|exact I]. split; [apply E|]. split.
        -- match goal with |- context [tx ?x] => destruct (tx x) end; [|discriminate]. unfold own_cell. cbn [own_l own_p fst snd andb].
           rewrite Nat.eqb_refl. match goal with |- context [Nat.odd (vobj ?c)] => assert (Od : Nat.odd (vobj c) = true) by (apply Nat.odd_spec; exists c; reflexivity) end.
           rewrite Od. discriminate.
        -- intros _. unfold cut_evs. match goal with |- context [tx ?x] => destruct (tx x) end; cbn [run_from exec1 sm put]; [discriminate|exact Ne].
    + unfold cut_evs. match goal with |- context [tx ?x] => destruct (tx x) eqn:Tx0 end; intros [|[|[|n]]] e0 N0 O0; cbn in N0; try discriminate N0; try lia;
        injection N0 as <-; cbn [own_new] in O0; rewrite ?Tx0, ?No, ?andb_false_r in O0; discriminate O0. Qed.
Lemma tres_reach : forall e pl g sg g1 lc r s1, tres e g pl sg = (g1, lc, r, s1) -> evenrefs (GT g) ->
  Reach g g1 /\ (r <> None -> good_src lc).
Proof. intros e. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 H E; cbn [tres] in H.
  - injection H as <- <- _ _. split; [apply reach_refl|]. intros _. left. apply even_oobj.
  - injection H as <- <- <- _. split; [apply reach_refl|]. intro N. right. cbn [snd].
    revert N. destruct (alook (ev e) v) as [[|[] [o0 p0] lam fm]|]; cbn [fst snd]; intro N; try (exfalso; apply N; reflexivity);
      apply (names_dr [] (fields p)).
  - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:T0. destruct (IH _ _ _ _ _ _ T0 E) as [R0 G0].
    destruct r0 as [[l orig]|]; [|injection H as <- <- <- <-; split; [exact R0|congruence]].
    destruct (cellv s0 l) as [[|[] [o0 p0] lam f]|]; try (injection H as <- <- <- <-; split; [exact R0|congruence]);
      (destruct (tload g0' lc0) as [g2 lc2] eqn:Tl; injection H as <- <- <- <-;
       split; [exact (reach_trans R0 (@reach_tload _ _ _ _ Tl (reach_even R0 E) (G0 ltac:(discriminate))))|intros _; right; cbn [snd]; apply names_dr]). Qed.
(** the way that finds a place is a source *)
Lemma tres_src : forall e pl g sg g1 lc l s1, tres e g pl sg = (g1, lc, Some l, s1) -> good_src lc.
Proof. intros e pl g sg g1 lc l s1 H. destruct pl as [o q|u q|c q]; cbn [tres] in H.
  - injection H as _ <- _ _. left. apply even_oobj.
  - injection H as _ <- N _. right. rewrite N. apply (names_dr [] (fields q)).
  - destruct (tres e g c sg) as [[[g0' lc0] r0] s0]. destruct r0 as [[l0 orig]|]; [|discriminate H].
    destruct (cellv s0 l0) as [[|[] [o0 p0] lam f0]|]; try discriminate H;
      (destruct (tload g0' lc0) as [g2 lc2]; injection H as _ <- _ _; right; cbn [snd]; apply names_dr). Qed.
Lemma tplace_reach : forall e pl g sg g1 lc r s1, tplace e g pl sg = (g1, lc, r, s1) -> evenrefs (GT g) ->
  Reach g g1 /\ (r <> None -> good_src lc).
Proof. intros. unfold tplace in H. eapply tres_reach; eassumption. Qed.
(** a way that [Sem] takes is complete *)
Lemma res_way : forall e pl g sg le s', res e pl sg = (Some le, s') ->
  forall g1 lc r s1, tplace e g pl sg = (g1, lc, r, s1) -> r <> None.
Proof. intros e pl g sg le s' H g1 lc r s1 T. unfold res, mbind in H. unfold tplace, chosen in T.
  destruct (elems_pl pl sg) as [[p'|] s0] eqn:El; [|discriminate H].
  assert (M : same_mem s0 s0) by (repeat split).
  destruct (@tres_res e p' s0 le s' H g s0 M) as (g2 & lc2 & T2). rewrite T2 in T. injection T as _ _ <- _. discriminate. Qed.

Lemma reach_def_new : forall g v k tk mk0, (forall c, Forall always (mk0 (vloc_ c))) -> Reach g (def_new g v k tk mk0).
Proof. intros g v k tk mk0 A. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try (apply reach_always, A).
  cbn [gfresh]. match goal with |- Reach g (emit ?g1 _) => apply (@reach_trans g g1) end; [apply reach_same; reflexivity|].
  apply reach_always. apply Forall_app. split; [apply A|apply always_move]. Qed.
Lemma reach_load : forall g lc v k tk, Reach g (load_ev g lc v k tk).
Proof. intros. unfold load_ev. destruct k; try (apply reach_always, always_move). destruct tk as [[]|]; try (apply reach_always, always_move).
  cbn [gfresh]. match goal with |- Reach g (emit ?g1 _) => apply (@reach_trans g g1) end; [apply reach_same; reflexivity|].
  apply reach_always. constructor; [intro; exact I|apply always_move]. Qed.
Lemma reach_addw : forall g g', Reach g g' -> Reach g (add_w g').
Proof. intros. eapply reach_trans; [exact H|]. apply reach_same; reflexivity. Qed.
Lemma reach_one : forall g g1 l, Reach g g1 -> Forall always l -> Reach g (emit g1 l).
Proof. intros. eapply reach_trans; [eassumption|apply reach_always; assumption]. Qed.

Lemma reach_recvs : forall g0 e1 rs xs i vals back, Reach g0 back -> Reach g0 (recv_evs back e1 rs i xs vals).
Proof. intros g0 e1 rs. induction xs as [|x r IH]; intros i vals back R; [exact R|]. destruct vals as [|y rr]; [exact R|]. cbn [recv_evs]. apply IH.
  destruct y as [|k cl lam cf]; [exact R|]. exact (reach_one R (always_move _ _ _ _)). Qed.
Lemma reach_rets : forall vs e g i sg, Reach g (ret_evs e g i vs sg).
Proof. induction vs as [|v r IH]; intros e g i sg; cbn [ret_evs]; [apply reach_refl|]. cbv zeta.
  match goal with |- context [emit g ?l] => assert (R : Reach g (emit g l)) by (apply reach_always, always_mv) end.
  destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] sg1]; [exact (reach_trans R (IH _ _ _ _))|exact R]. Qed.
Lemma atom_reach : forall P f s e g sg e1 sg1, exec_s P f s e sg = (Some e1, sg1) -> evenrefs (GT g) -> Reach g (atom s e g sg e1 sg1).
Proof. intros P f s e g sg e1 sg1 X E.
  assert (Al : forall x, (forall s0, ev_ok s0 x) -> Forall always [x]) by (intros; constructor; [assumption|constructor]).
  destruct s; cbn [atom]; try (apply reach_refl); try (apply reach_same; reflexivity).
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T. destruct (tplace_reach _ _ _ _ T E) as [R _].
    apply reach_addw, reach_one; [exact R|apply Al; intro; exact I].
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T. destruct (tplace_reach _ _ _ _ T E) as [R _].
    apply reach_one; [exact R|apply Al; intro; exact I].
  - (* SRef: the way is complete *)
    destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T. destruct (tplace_reach _ _ _ _ T E) as [R G].
    destruct f as [|f']; [discriminate X|]. cbn [exec_s] in X. unfold mbind at 1 in X.
    destruct (res e p sg) as [[le|] s'] eqn:Rs; [|discriminate X].
    assert (Gs : good_src lc) by (apply G; eapply res_way; eassumption).
    assert (Mk : forall b c, Forall always [EMake (vloc_ c) lc b]) by (intros; apply Al; intro; exact Gs).
    destruct k.
    + eapply reach_trans; [exact R|]. eapply reach_trans; [|apply reach_def_new; intro; apply Mk]. apply reach_same; reflexivity.
    + eapply reach_trans; [exact R|]. apply reach_def_new; intro; apply Mk.
    + eapply reach_trans; [exact R|]. apply reach_def_new; intro; apply Mk.
    + apply reach_one; [exact R|]. repeat constructor.
    + eapply reach_trans; [exact R|]. eapply reach_trans; [|apply reach_def_new; intro; apply Mk]. apply reach_same; reflexivity.
  - apply reach_always, always_mv.
  - destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T. destruct (tplace_reach _ _ _ _ T E) as [R G].
    destruct r as [[l orig]|]; [|exact R]. destruct (tload g1 lc) as [g2 lc2] eqn:Tl.
    pose proof (reach_trans R (@reach_tload _ _ _ _ Tl (reach_even R E) (G ltac:(discriminate)))) as R2.
    destruct (cellv s1 l) as [[|k cl lam cf]|]; try exact R2.
    pose proof (reach_trans R2 (reach_load g2 lc2 v k (vtk e v))) as R3.
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply reach_addw|]; exact R3.
  - destruct (rdt e w (ptk e p) sg) as [[xe|] s2]; [|apply reach_refl].
    destruct (tplace (snd xe) g p s2) as [[[g1 lc] r] s1] eqn:T. destruct (tplace_reach _ _ _ _ T E) as [R _].
    apply reach_addw, reach_one; [exact R|apply always_mv].
  - apply reach_addw, reach_always, always_mv.
  - destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. pose proof (@reach_tload _ _ _ _ Tl E (or_introl (even_oobj _))) as R.
    destruct (cellv sg (gid sg, [])) as [[|k cl lam cf]|]; try exact R. exact (reach_trans R (reach_load g2 lc2 v k (vtk e v))).
  - apply reach_def_new. intro. apply Al. intro. left. apply even_oobj.
  - apply reach_always. constructor; [intro; exact I|]. constructor; [intro; exact I|constructor].
  - apply reach_always, Al. intro; exact I.
  - destruct (alook (ev e) r) as [[|k0 l lam fm]|]; try apply reach_refl.
    assert (Mk : forall b c, Forall always [EWild (vloc_ c) b (eloc l)]) by (intros; apply Al; intro; apply even_oobj).
    destruct k.
    + eapply reach_trans; [|apply reach_def_new; intro; apply Mk]. apply reach_same; reflexivity.
    + apply reach_def_new; intro; apply Mk.
    + apply reach_def_new; intro; apply Mk.
    + apply reach_always, Al. intro; exact I.
    + eapply reach_trans; [|apply reach_def_new; intro; apply Mk]. apply reach_same; reflexivity.
  - (* SAcc *) match goal with |- context [tplace e g ?q sg] => destruct (tplace e g q sg) as [[[g1 lc] r] s1] eqn:T end. destruct (tplace_reach _ _ _ _ T E) as [R _].
    match goal with |- context [match ?m with AR => _ | _ => _ end] => destruct m end; [|apply reach_addw|apply reach_addw]; (apply reach_one; [exact R|apply Al; intro; exact I]).
  - apply reach_rets.
  - (* SRPut *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|apply reach_refl].
    match goal with |- context [rdt ?a ?b ?c s1] => destruct (rdt a b c s1) as [[xe|] s2] end; [|apply reach_refl].
    destruct (fst xe) as [|k l lam fm]; [apply reach_refl|].
    assert (Rp : forall x, Reach g (emit (emit g [ERead (vloc_ (vc g w))]) [EPut (eloc cl) x (eloc l)]))
      by (intro; eapply reach_one; [apply reach_always, Al; intro; exact I|apply Al; intro; split; apply even_oobj]).
    match goal with |- context [if ?c then _ else _] => destruct c end;
      destruct k; try apply Rp; try (eapply reach_one; [apply Rp|apply Al; intro; exact I]); try (apply reach_always, Al; intro; exact I).
  - (* SRTake *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|apply reach_refl].
    destruct (cellv sg cl) as [[|k0 l lam fm]|]; try apply reach_refl.
    assert (Mk : forall b c, Forall always [EWild (vloc_ c) b (eloc l)]) by (intros; apply Al; intro; apply even_oobj).
    match goal with |- context [match ?k with KX => _ | KM => _ | KS => _ | KR => _ | KN => _ end] => destruct k end;
      try (apply reach_def_new; intro; apply Mk); try (apply reach_always, Al; intro; exact I);
      (eapply reach_trans; [|apply reach_def_new; intro; apply Mk]; apply reach_same; reflexivity).
  - destruct (alook (ev e) v) as [[|]|]; try apply reach_refl; apply reach_always, Al; intro; exact I.
Qed.

Lemma reach_gtemps : forall n0 g, Reach g (gtemps n0 g).
Proof. intros. unfold gtemps. apply reach_always, always_ends. Qed.
Lemma reach_gkill : forall e n0 g, Reach g (gkill e n0 g).
Proof. intros e n0 g. unfold gkill. set (ents := rev (skipn n0 (decl e))). clearbody ents.
  assert (K : forall l (a:env*ghost), Reach g (snd a) ->
    Reach g (snd (fold_left (fun (a:env*ghost) d =>
          let '(e1,g1) := a in
          let g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end in
          let g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end in
          (unbind e1 d, gunbind g3 (dn d))) l a))).
  { induction l as [|d l IH]; intros [e1 g1] R; [exact R|]. cbn [fold_left]. apply IH. cbn [snd] in *.
    assert (En : forall g0 o, Reach g0 (emit g0 [EEnd o])) by (intros; apply reach_always; repeat constructor).
    set (g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end).
    assert (R2 : Reach g g2). { unfold g2. destruct (alook (eo e1) (dn d)); [exact (reach_trans R (En _ _))|exact R]. }
    set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
    assert (R3 : Reach g g3). { unfold g3. destruct (alook (vm g2) (dn d)); [exact (reach_trans R2 (En _ _))|exact R2]. }
    eapply reach_trans; [exact R3|]. unfold gunbind. destruct (rev (vstack g3)); apply reach_same; reflexivity. }
  apply K, reach_refl. Qed.
Lemma reach_tstuck : forall s e g sg, evenrefs (GT g) -> Reach g (tstuck s e g sg).
Proof. intros s e g sg E. unfold tstuck.
  assert (St : Reach g (fst (stuck_loci s e g sg))).
  { unfold stuck_loci. destruct s; try apply reach_refl;
      (destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T; exact (proj1 (tplace_reach _ _ _ _ T E))). }
  destruct (stuck_loci s e g sg) as [g1 l]. apply reach_one; [exact St|].
  apply Forall_forall. intros x I0. apply in_map_iff in I0 as (y & <- & _). intro. exact I. Qed.
Lemma reach_targs : forall args ps e g sg acc, Reach g (fst (targs args ps e g sg acc)).
Proof. induction args as [|a r IH]; intros ps e g sg acc; cbn [targs]; [apply reach_refl|]. destruct ps as [|p q]; [apply reach_refl|].
  cbn [gfresh].
  match goal with |- context [emit ?g1 (mv_var e g a ?c ?t)] => assert (R : Reach g (emit g1 (mv_var e g a c t))) end.
  { match goal with |- Reach g (emit ?g1 _) => apply (@reach_trans g g1) end; [apply reach_same; reflexivity|apply reach_always, always_mv]. }
  destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] s1]; [|exact R]. eapply reach_trans; [exact R|apply IH]. Qed.
Lemma reach_snap : forall e sg g g', Reach g g' -> Reach g (snapshot e sg g').
Proof. intros. eapply reach_trans; [exact H|apply reach_same; reflexivity]. Qed.

Theorem texec_reach : forall P fu s e g sg, evenrefs (GT g) -> Reach g (snd (texec P fu s e g sg)).
Proof.
  intros P. induction fu as [|f IH]; intros s e g sg E; [apply reach_refl|].
  assert (Go : forall l e g sg, evenrefs (GT g) ->
    Reach g (snd ((fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
      match l with
      | [] => ((Some e, sg), g)
      | s :: r => match texec P f s e g sg with
                  | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                  | bad => bad end
      end) l e g sg))).
  { induction l as [|a r IHr]; intros e0 g0' sg0 E0; [apply reach_refl|].
    pose proof (IH a e0 g0' sg0 E0) as R. destruct (texec P f a e0 g0' sg0) as [[[e1|] sg1] g1]; cbn [snd] in R; [|exact R].
    destruct (retstop a e1); [exact R|]. eapply reach_trans; [exact R|]. apply IHr. exact (reach_even R E0). }
  destruct s; try (match goal with |- Reach g (snd (texec P (S f) ?s0 e g sg)) =>
      cbn [texec]; destruct (exec_s P (S f) s0 e sg) as [[e1|] sg1] eqn:X; cbn [snd];
      [apply reach_snap; eapply reach_trans; [exact (@atom_reach _ _ _ _ g _ _ _ X E)|apply reach_gtemps]|apply reach_tstuck; exact E] end).
  - cbn [texec]. destruct (choose 2 sg) as [[c|] sg0]; [|apply reach_refl]. destruct (Nat.eqb c 0);
      (match goal with |- context [match ?x with _ => _ end] => idtac end);
      [pose proof (Go a e g sg0 E) as R|pose proof (Go b e g sg0 E) as R];
      (match goal with |- Reach g (snd (match ?x with _ => _ end)) => destruct x as [[[e1|] sg1] g1] end; cbn [snd] in *; [|exact R];
       destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; [apply reach_snap|]; eapply reach_trans; [exact R|apply reach_gkill| exact R|apply reach_gkill]).
  - cbn [texec]. destruct (choose 2 sg) as [[c|] sg0]; [|apply reach_refl]. destruct (Nat.eqb c 1); [|apply reach_refl].
    pose proof (IH (SBlk b) e g sg0 E) as R. destruct (texec P f (SBlk b) e g sg0) as [[[e1|] sg1] g1]; cbn [snd] in *; [|exact R].
    destruct (retstop (SBlk b) e1); [exact R|]. eapply reach_trans; [exact R|]. apply IH. exact (reach_even R E).
  - cbn [texec]. pose proof (Go b e g sg E) as R.
    match goal with |- Reach g (snd (match ?x with _ => _ end)) => destruct x as [[[e1|] sg1] g1] end; cbn [snd] in *; [|exact R].
    destruct (kill_decl e1 (length (decl e)) sg1) as [[e2|] sg2]; [apply reach_snap|]; (eapply reach_trans; [exact R|apply reach_gkill]).
  - cbn [texec]. destruct (find_fn P f0) as [callee|]; [|apply reach_refl].
    pose proof (reach_targs args (params callee) e g sg []) as R1. destruct (targs args (params callee) e g sg []) as [g1 pm]. cbn [fst] in R1.
    match goal with |- context [match ?m sg with _ => _ end] => destruct (m sg) as [[ae|] sg1] end; [|cbn [snd]; apply reach_tstuck; exact E].
    unfold gfreshn. cbv beta iota zeta.
    match goal with |- context [set_stk ?a ?k] => set (gin := set_stk a k) end.
    assert (R2 : Reach g gin) by (eapply reach_trans; [exact R1|apply reach_same; reflexivity]).
    pose proof (Go (body callee) (mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti P callee) (ret callee)) gin sg1 (reach_even R2 E)) as R3.
    match goal with |- Reach g (snd (match ?x with _ => _ end)) => destruct x as [[[ne|] sg2] g3] end; cbn [snd] in *.
    2:{ eapply reach_trans; [exact R2|]. eapply reach_trans; [exact R3|apply reach_same; reflexivity]. }
    match goal with |- context [set_stk (mkG (evs ?a) (vm g) _ _ _ _) _] => assert (R4 : Reach g a) end.
    { apply reach_one; [exact (reach_trans R2 R3)|]. apply Forall_app. split; apply always_ends. }
    match goal with |- context [set_stk ?a (stk (bks g))] => set (back := set_stk a (stk (bks g))) end.
    assert (R5 : Reach g back) by (eapply reach_trans; [exact R4|apply reach_same; reflexivity]).
    match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] end; cbn [snd]; [|exact R5].
    apply reach_snap, reach_one; [|apply always_ends].
    destruct (eret ne) as [vals|]; [|exact R5]. apply reach_recvs. exact R5.
  - cbn [texec]. pose proof (IH (SBlk b) e g sg E) as R. destruct (texec P f (SBlk b) e g sg) as [[[e1|] sg1] g1]; exact R.
Qed.

(** the run *)
Theorem run_ok : forall P0 entry fuel chs,
  let tr := rev (evs (snd (fst (urun P0 entry fuel chs)))) in
  okl 0 tr s0.
Proof. intros. subst tr. unfold urun. destruct (find_fn P0 entry) as [m|]; [|exact I].
  pose proof (uexec_texec P0 fuel 1 0 0 fuel [] (SBlk (body m)) (env_for P0 m) (groot m) (init_stn (snum_prog P0) chs) []) as Q.
  destruct (uexec P0 fuel 1 0 0 fuel [] (SBlk (body m)) (env_for P0 m) (groot m) (init_stn (snum_prog P0) chs) []) as [[r g] L]. cbn [fst snd] in *.
  assert (E0 : evenrefs (GT g0)) by (intro u; reflexivity).
  pose proof (@texec_reach P0 fuel (SBlk (body m)) (env_for P0 m) (groot m) (init_stn (snum_prog P0) chs) E0) as (l & A0 & _ & _ & D).
  rewrite <- Q in A0. cbn [snd] in A0. change (evs g0) with (@nil event) in A0. rewrite app_nil_r in A0.
  rewrite A0, rev_involutive. exact D. Qed.
(** at every index of the trace: the event is [ev_ok] at its state, and every referent there is an object *)
Lemma okl_at : forall tr i e, okl 0 tr s0 -> nth_error tr i = Some e -> ev_ok (st tr i) e /\ evenrefs (st tr i).
Proof. intros tr i e O N. destruct (nth_error_split _ _ N) as (a & b & -> & <-). apply okl_app in O as [O1 [O2 _]].
  unfold st. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. split; [exact O2|].
  apply okl_even; [exact O1|intro u; reflexivity]. Qed.

(** for (2): a variable cell that is filled after a segment was filled before it and not ended in it, or was filled in it by a bare
    destination and not ended after that *)
Lemma fill_run : forall l i s o, okl i l s -> evenrefs s -> Nat.odd o = true -> filled (run_from i l s) o ->
  (filled s o /\ ~ In (EEnd o) l) \/ (exists a e b, l = a ++ e :: b /\ In o (bare_dst e) /\ ~ In (EEnd o) b).
Proof. induction l as [|e l IH]; intros i s o O E Od F; [left; split; [exact F|intros []]|].
  cbn [run_from] in F. destruct O as [Ok O]. destruct (IH _ _ _ O (@evenrefs_step i e s E Ok) Od F) as [[F1 N]|(a & x & b & -> & B & N)].
  - destruct (@fill_step i e s o E Ok Od F1) as [[F0|B] Ne].
    + left. split; [exact F0|]. intros [Q|Q]; [exact (Ne Q)|exact (N Q)].
    + right. exists [], e, l. auto.
  - right. exists (e :: a), x, b. auto. Qed.
Lemma own_run : forall l i s o t, okl i l s -> evenrefs s -> Nat.odd o = true -> In ((o,[0]),t) (sm (run_from i l s)) ->
  (In ((o,[0]),t) (sm s) /\ ~ In (EEnd o) l) \/ (exists x, In x l /\ In o (own_of x)).
Proof. induction l as [|e l IH]; intros i s o t O E Od F; [left; split; [exact F|intros []]|].
  cbn [run_from] in F. destruct O as [Ok O]. destruct (IH _ _ _ _ O (@evenrefs_step i e s E Ok) Od F) as [[F1 N]|(x & I & B)].
  - destruct (@own_step i e s o t E Ok Od F1) as [[F0|B] Ne].
    + left. split; [exact F0|]. intros [Q|Q]; [exact (Ne Q)|exact (N Q)].
    + right. exists e. split; [left; reflexivity|exact B].
  - right. exists x. split; [right; exact I|exact B]. Qed.
End WithTable.

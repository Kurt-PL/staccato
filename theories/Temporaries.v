(** Temporaries.v -- temporaries live within one statement.  [ec V n0 n1 e]: every cell that the event [e] makes a reference from, or writes
    other than by a bare store, is the cell of a name ([V]) or one numbered in [n0, n1); [NM V l]: in [l] no such write of a cell follows a making
    from it, unless the cell is a name's.  Then the events of the statements without sub-statement ([atom_temp]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Wf Resolve Trace TraceSem RunKinds RecordEventsOk RecordDefs LifetimeCoverRun.

Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition hotc (e:event) (c:nat) : Prop := exists a, In a (accs_e e) /\ writes (snd a) = true /\ bare_write (fst a) (snd a) = false /\ fst (fst a) = vobj c.
Definition mkc (e:event) (c:nat) : Prop := exists d s b, e = EMake d s b /\ fst s = vobj c.
Definition ec (V:list nat) (n0 n1:nat) (e:event) : Prop := forall c, hotc e c \/ mkc e c -> c < n1 /\ (In c V \/ n0 <= c).
Definition NM (V:list nat) (l:list event) : Prop :=
  forall l1 e1 l2 e2 l3 c, l = l1 ++ e1 :: l2 ++ e2 :: l3 -> mkc e1 c -> hotc e2 c -> In c V.
Definition mkless (l:list event) : Prop := forall e c, In e l -> ~ mkc e c.
Definition good (V:list nat) (n0 n1:nat) (l:list event) : Prop := Forall (ec V n0 n1) l /\ NM V l.

Definition lcok (V:list nat) (n0 n1:nat) (l:locus) : Prop := forall c, fst l = vobj c -> c < n1 /\ (In c V \/ n0 <= c).
Lemma lcok_even : forall V n0 n1 o p, lcok V n0 n1 (oobj o, p).
Proof. intros V n0 n1 o p c H. cbn [fst] in H. unfold oobj, vobj in H. lia. Qed.

Lemma ec_mono : forall V a b a' b' e, a' <= a -> b <= b' -> ec V a b e -> ec V a' b' e.
Proof. intros V a b a' b' e A B H c X. destruct (H c X) as [L [I|G]]; (split; [lia|]); [left; exact I|right; lia]. Qed.
Lemma good_nil : forall V a b, good V a b [].
Proof. intros. split; [constructor|]. intros l1 e1 l2 e2 l3 c E. destruct l1; discriminate E. Qed.
Lemma NM_app : forall V a b, mkless a -> NM V b -> NM V (a ++ b).
Proof. intros V a b Ma Nb. induction a as [|x a IH]; intros l1 e1 l2 e2 l3 c E M H; [exact (Nb _ _ _ _ _ _ E M H)|].
  destruct l1 as [|y l1]; cbn [app] in E.
  - injection E as -> _. exfalso. exact (Ma e1 c (or_introl eq_refl) M).
  - injection E as _ E. assert (Ma' : mkless a) by (intros e c0 I; apply Ma; right; exact I). exact (IH Ma' _ _ _ _ _ _ E M H). Qed.
Lemma good_app : forall V a0 a1 b0 b1 x y n0 n1, mkless x -> good V a0 a1 x -> good V b0 b1 y -> n0 <= a0 -> a1 <= n1 -> n0 <= b0 -> b1 <= n1 ->
  good V n0 n1 (x ++ y).
Proof. intros V a0 a1 b0 b1 x y n0 n1 M [Fx _] [Fy Ny] A B C D. split; [|apply NM_app; assumption].
  apply Forall_app. split; [eapply Forall_impl; [|exact Fx]|eapply Forall_impl; [|exact Fy]]; intros e; apply ec_mono; assumption. Qed.
Lemma NM_two : forall V a b, (forall e c, In e a -> mkc e c -> In c V) -> NM V b -> NM V (a ++ b).
Proof. intros V a b Ma Nb. induction a as [|x a IH]; intros l1 e1 l2 e2 l3 c E M H; [exact (Nb _ _ _ _ _ _ E M H)|].
  destruct l1 as [|y l1]; cbn [app] in E.
  - injection E as -> _. exact (Ma e1 c (or_introl eq_refl) M).
  - injection E as _ E. exact (IH (fun e0 c0 I0 => Ma e0 c0 (or_intror I0)) _ _ _ _ _ _ E M H). Qed.
Lemma good_one : forall V a b e, ec V a b e -> good V a b [e].
Proof. intros V a b e H. split; [constructor; [exact H|constructor]|]. intros l1 e1 l2 e2 l3 c E. destruct l1 as [|z l1]; cbn [app] in E.
  - injection E as _ E. destruct l2; discriminate E.
  - injection E as _ E. destruct l1; discriminate E. Qed.

(** what the main accesses of an event must satisfy *)
Definition mok (V:list nat) (n0 n1:nat) (e:event) : Prop :=
  (forall a, In a (main_accs e) -> writes (snd a) = true -> bare_write (fst a) (snd a) = false -> lcok V n0 n1 (fst a)) /\
  (forall d s b, e = EMake d s b -> lcok V n0 n1 s).
Lemma ec_mok : forall V a b e, mok V a b e -> ec V a b e.
Proof. intros V n0 n1 e [H M] c [(x & I & W & B & F)|(d & s & bb & -> & F)].
  - unfold accs_e in I. apply in_flat_map in I as (y & Iy & Ix). destruct Ix as [<-|Ix].
    + exact (H y Iy W B c F).
    + apply in_map_iff in Ix as (p & <- & _). cbn [snd writes] in W. discriminate W.
  - exact (M d s bb eq_refl c F). Qed.
(** events that neither make nor write (other than bare) *)
Definition quiet (e:event) : Prop := (forall a, In a (main_accs e) -> writes (snd a) = true -> bare_write (fst a) (snd a) = true) /\ (forall d s b, e <> EMake d s b).
Lemma quiet_mok : forall V a b e, quiet e -> mok V a b e.
Proof. intros V a b e [H M]. split.
  - intros x I W B. rewrite (H x I W) in B. discriminate B.
  - intros d s bb E. exfalso. exact (M d s bb E). Qed.
Lemma quiet_good : forall V a b l, Forall quiet l -> good V a b l /\ mkless l.
Proof. intros V a b l F. rewrite Forall_forall in F. assert (M : mkless l).
  { intros e c I (d & s & bb & E & _). exact (proj2 (F e I) d s bb E). }
  split; [|exact M]. split; [apply Forall_forall; intros e I; apply ec_mok, quiet_mok, F, I|].
  intros l1 e1 l2 e2 l3 c E Mk _. exfalso. apply (M e1 c); [rewrite E; apply in_or_app; right; left; reflexivity|exact Mk]. Qed.
Lemma q_read : forall l, quiet (ERead l).
Proof. intro l. split; [intros a [<-|[]] W; discriminate W|discriminate]. Qed.
Lemma q_adopt : forall q x p v, quiet (EAdopt q x p v).
Proof. intros. split; [intros a []|discriminate]. Qed.
Lemma q_put : forall q x p, quiet (EPut q x p).
Proof. intros. split; [intros a []|discriminate]. Qed.
Lemma odd_vobj : forall c, Nat.odd (vobj c) = true.
Proof. intro c. unfold vobj. rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul. reflexivity. Qed.
Lemma bare_vloc : forall c, bare_write (vloc_ c) KWrite = true.
Proof. intro c. unfold bare_write, vloc_. cbn [snd fst]. apply odd_vobj. Qed.
Lemma q_write : forall c, quiet (EWrite (vloc_ c)).
Proof. intro c. split; [intros a [<-|[]] _; apply bare_vloc|discriminate]. Qed.
Lemma q_copy : forall src c, quiet (ECopy src (vloc_ c)).
Proof. intros src c. split; [|discriminate]. intros a [<-|[<-|[]]] W; [discriminate W|apply bare_vloc]. Qed.
Lemma q_wild : forall c b p, quiet (EWild (vloc_ c) b p).
Proof. intros. split; [intros a [<-|[]] _; apply bare_vloc|discriminate]. Qed.

(** a destination: a cell's bare name, or a locus that satisfies [lcok] *)
Definition dstok (V:list nat) (n0 n1:nat) (l:locus) : Prop := (exists c, l = vloc_ c) \/ lcok V n0 n1 l.
Lemma dst_mok : forall V a b dst, dstok V a b dst -> writes KWrite = true -> bare_write dst KWrite = false -> lcok V a b dst.
Proof. intros V a b dst [(c & ->)|H] _ B; [rewrite bare_vloc in B; discriminate B|exact H]. Qed.
Lemma move_good : forall V a b src dst k tk, lcok V a b src -> dstok V a b dst -> good V a b (move_ev src dst k tk).
Proof. intros V a b src dst k tk S D.
  assert (Dw : forall x, In x [(dst, KWrite)] -> writes (snd x) = true -> bare_write (fst x) (snd x) = false -> lcok V a b (fst x)).
  { intros x [<-|[]] W B. exact (dst_mok D W B). }
  assert (RW : good V a b [ERead src; EWrite dst]).
  { split.
    - constructor; [apply ec_mok, quiet_mok, q_read|constructor; [|constructor]]. apply ec_mok. split; [exact Dw|discriminate].
    - intros l1 e1 l2 e2 l3 c E (d0 & s0 & b0 & Q0 & _) _. exfalso.
      assert (I : In e1 [ERead src; EWrite dst]) by (rewrite E; apply in_or_app; right; left; reflexivity).
      destruct I as [<-|[<-|[]]]; discriminate Q0. }
  assert (One : forall e, mok V a b e -> good V a b [e]) by (intros e H; apply good_one, ec_mok, H).
  assert (Mv : mok V a b (EMove src dst)).
  { split; [|discriminate]. intros x [<-|[<-|[]]] W B; [exact S|exact (dst_mok D W B)]. }
  assert (Cp : mok V a b (ECopy src dst)).
  { split; [|discriminate]. intros x [<-|[<-|[]]] W B; [discriminate W|exact (dst_mok D W B)]. }
  assert (Mk : forall t, mok V a b (EMake dst (fst src, snd src ++ [Dr]) t)).
  { intro t. split.
    - intros x [<-|[<-|[]]] W B; [exact S|exact (dst_mok D W B)].
    - intros d0 s0 b0 E. injection E as _ <- _. exact S. }
  unfold move_ev. destruct tk as [k'|]; [destruct (kd_decays k k'); destruct k'|]; destruct k; first [exact RW|apply One; first [exact Mv|exact Cp|apply Mk]]. Qed.

(* ---------- what a statement adds to the ghost ---------- *)
Definition vmv (g:ghost) : list nat := map snd (vm g).
Definition TG (V:list nat) (n0:nat) (g g1:ghost) : Prop := exists l, evs g1 = rev l ++ evs g /\ nv g <= nv g1 /\ good V n0 (nv g1) l.
Lemma tg_same : forall V n0 g g1, evs g1 = evs g -> nv g <= nv g1 -> TG V n0 g g1.
Proof. intros V n0 g g1 E N. exists []. split; [exact E|]. split; [exact N|apply good_nil]. Qed.
(** quiet, then anything *)
Definition QT (g g1:ghost) : Prop := exists l, evs g1 = rev l ++ evs g /\ nv g <= nv g1 /\ Forall quiet l /\ vm g1 = vm g.
Lemma qt_refl_ : forall g, QT g g. Proof. intro g. exists []. repeat split; auto. Qed.
Lemma qt_then : forall V n0 g g1 g2, QT g g1 -> TG V n0 g1 g2 -> n0 <= nv g -> TG V n0 g g2.
Proof. intros V n0 g g1 g2 (x & Ex & Nx & Fx & _) (y & Ey & Ny & Gy) L. exists (x ++ y).
  split; [rewrite Ey, Ex, rev_app_distr, app_assoc; reflexivity|]. split; [lia|].
  destruct (quiet_good V n0 (nv g2) Fx) as [Gx Mx].
  apply (@good_app V n0 (nv g2) n0 (nv g2) x y n0 (nv g2) Mx Gx Gy); lia. Qed.
Lemma tg_emit : forall V n0 g l, good V n0 (nv g) l -> TG V n0 g (emit g l).
Proof. intros. exists l. split; [reflexivity|]. split; [apply le_n|exact H]. Qed.

(** every variable that holds a reference has a cell, numbered below [nv] *)
Definition Bd (V:list nat) (g:ghost) (e:env) : Prop :=
  (forall v k l lam f, alook (ev e) v = Some (VRef k l lam f) -> In (vc g v) V) /\ (forall c, In c V -> c < nv g).

Lemma tload_temp : forall V n0 g lc g2 lc2, tload g lc = (g2, lc2) -> n0 <= nv g -> (forall c, In c V -> c < nv g) ->
  lcok V n0 (nv g) lc -> QT g g2 /\ lcok V n0 (nv g2) lc2.
Proof. intros V n0 g lc g2 lc2 H L Lv Ok. unfold tload in H.
  assert (Id : QT g g /\ lcok V n0 (nv g) lc) by (split; [apply qt_refl_|exact Ok]).
  destruct (evl (tst (bks g)) lc) as [[q ?]|]; [|injection H as <- <-; exact Id].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection H as <- <-; exact Id]. cbv zeta in H.
  match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; exact Id|].
  match type of H with (if ?c then _ else _) = _ => destruct c end.
  - injection H as <- <-. split; [|exact Ok]. eexists [_]. split; [reflexivity|]. split; [apply le_n|]. split; [constructor; [apply q_adopt|constructor]|reflexivity].
  - unfold gfresh in H. injection H as <- <-. split.
    + eexists (_ ++ [_]). split; [unfold adopt, emit; cbn [evs]; rewrite rev_app_distr, <- app_assoc; reflexivity|]. split; [cbn [adopt emit nv]; lia|].
      split; [|reflexivity]. apply Forall_app. split; [|constructor; [apply q_adopt|constructor]].
      unfold cut_evs. constructor; [apply q_read|]. match goal with |- context [tx ?x] => destruct (tx x) end; [constructor; [apply q_adopt|constructor]|constructor].
    + intros c E. cbn [fst own_l] in E. assert (c = nv g) by (unfold vobj in E; lia). subst c. cbn [adopt emit nv]. split; [lia|right; exact L]. Qed.

Lemma tres_temp : forall V n0 e pl g sg g1 lc r s1, tres e g pl sg = (g1, lc, r, s1) -> n0 <= nv g -> Bd V g e ->
  QT g g1 /\ (r <> None -> lcok V n0 (nv g1) lc).
Proof. intros V n0 e. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r s1 H L B; cbn [tres] in H.
  - injection H as <- <- _ _. split; [apply qt_refl_|intros _; apply lcok_even].
  - injection H as <- <- <- _. split; [apply qt_refl_|]. intros N x E. cbn [fst] in E. assert (x = vc g v) by (unfold vobj in E; lia). subst x.
    destruct (alook (ev e) v) as [[|k l lam fm]|] eqn:Ev; try (exfalso; apply N; reflexivity).
    pose proof (proj1 B _ _ _ _ _ Ev) as I. split; [exact (proj2 B _ I)|left; exact I].
  - destruct (tres e g c sg) as [[[g0' lc0] r0] s0] eqn:T1. destruct (IH _ _ _ _ _ _ T1 L B) as [Q1 O1].
    assert (Stop : (g0', lc0, @None (loc*fam), s0) = (g1, lc, r, s1) -> QT g g1 /\ (r <> None -> lcok V n0 (nv g1) lc)).
    { intro X. injection X as <- <- <- _. split; [exact Q1|intro N; exfalso; apply N; reflexivity]. }
    destruct r0 as [[l orig]|]; [|exact (Stop H)].
    destruct (cellv s0 l) as [[|k [o p0] lam f0]|]; [exact (Stop H)| |exact (Stop H)].
    destruct k; try exact (Stop H);
      (destruct (tload g0' lc0) as [g2 lc2] eqn:Tl; injection H as <- <- <- _;
       destruct Q1 as (x & Ex & Nx & Fx & Vx);
       destruct (@tload_temp V n0 g0' lc0 g2 lc2 Tl ltac:(lia) ltac:(intros c0 I; pose proof (proj2 B _ I); lia) (O1 ltac:(discriminate))) as [(y & Ey & Ny & Fy & Vy) Ok2];
       split;
       [ exists (x ++ y); split; [rewrite Ey, Ex, rev_app_distr, app_assoc; reflexivity|]; split; [lia|]; split; [apply Forall_app; split; assumption|congruence]
       | intros _ c0 E; exact (Ok2 c0 E) ]). Qed.
Lemma tplace_temp : forall V n0 e pl g sg g1 lc r s1, tplace e g pl sg = (g1, lc, r, s1) -> n0 <= nv g -> Bd V g e ->
  QT g g1 /\ (r <> None -> lcok V n0 (nv g1) lc).
Proof. intros. unfold tplace in H. exact (@tres_temp V n0 e _ _ _ _ _ _ _ H H0 H1). Qed.

Lemma def_new_temp : forall V n0 g v k tk mk0 src, n0 <= nv g -> lcok V n0 (nv g) src ->
  (forall c, (exists b, mk0 (vloc_ c) = [EMake (vloc_ c) src b]) \/ (Forall quiet (mk0 (vloc_ c)))) -> TG V n0 g (def_new g v k tk mk0).
Proof. intros V n0 g v k tk mk0 src L S M.
  assert (Mk : forall c n1, nv g <= n1 -> good V n0 n1 (mk0 (vloc_ c))).
  { intros c n1 N. destruct (M c) as [(b & ->)|Q]; [|exact (proj1 (quiet_good V n0 n1 Q))].
    apply good_one, ec_mok. split.
    - intros x [<-|[<-|[]]] W B; [|cbn [fst snd] in B; rewrite bare_vloc in B; discriminate B]. intros y E. destruct (S y E) as [A C]. split; [lia|exact C].
    - intros d0 s0 b0 E. injection E as _ <- _. intros y F. destruct (S y F) as [A C]. split; [lia|exact C]. }
  assert (Plain : TG V n0 g (emit g (mk0 (vloc_ (vc g v))))) by (apply tg_emit, Mk, le_n).
  unfold def_new. destruct tk as [k'|]; [|exact Plain]. destruct (kd_decays k k'); [|exact Plain]. unfold gfresh.
  eexists. split; [reflexivity|]. split; [cbn [emit nv]; lia|]. cbn [emit nv].
  set (c' := nv g). set (mv := move_ev (vloc_ c') (vloc_ (vc g v)) k (Some k')).
  change (good V n0 (Datatypes.S c') (mk0 (vloc_ c') ++ mv)).
  assert (Gm : good V n0 (Datatypes.S c') mv).
  { apply move_good; [|left; eauto]. intros y E. cbn [fst vloc_] in E. assert (y = c') by (unfold vobj in E; lia). subst y. split; [unfold c'; lia|right; exact L]. }
  destruct (M c') as [(b & Eq)|Q].
  - rewrite Eq. cbn [app]. pose proof (Mk c' (Datatypes.S c') ltac:(unfold c'; lia)) as G1. rewrite Eq in G1. destruct G1 as [F1 _]. destruct Gm as [Fm Nm].
    split; [inversion F1; subst; constructor; assumption|].
    intros l1 e1 l2 e2 l3 x E Mx Hx. destruct l1 as [|z l1]; cbn [app] in E.
    + injection E as E1 E. subst e1. destruct Mx as (d0 & s0 & b0 & Q0 & F0). injection Q0 as _ Q0 _. subst s0.
      destruct (S x F0) as [A _].
      (* a later event of the move writes only the fresh cell, or nothing *)
      assert (I2 : In e2 mv) by (rewrite E; apply in_or_app; right; left; reflexivity).
      rewrite Forall_forall in Fm. destruct Hx as (a & Ia & Wa & Ba & Fa).
      assert (x = c').
      { unfold mv, move_ev in I2. destruct (kd_decays k k'); destruct k'; destruct k;
          cbn [In] in I2; repeat (destruct I2 as [I2|I2]); try (match type of I2 with False => destruct I2 end); rewrite <- I2 in Ia; cbn in Ia;
          repeat (destruct Ia as [Ia|Ia]); try (match type of Ia with False => destruct Ia end); rewrite <- Ia in Wa, Ba, Fa; cbn [fst snd writes vloc_] in *; try discriminate Wa;
          try (rewrite bare_vloc in Ba; discriminate Ba); unfold vobj in *; try lia;
          match goal with Ba : bare_write (vobj ?w, []) KWrite = false |- _ => unfold bare_write in Ba; cbn [snd fst] in Ba; rewrite odd_vobj in Ba; discriminate Ba end. }
      unfold c' in *. lia.
    + injection E as _ E. exact (Nm _ _ _ _ _ _ E Mx Hx).
  - destruct (quiet_good V n0 (Datatypes.S c') Q) as [Gq Mq].
    exact (@good_app V n0 (Datatypes.S c') n0 (Datatypes.S c') _ _ n0 (Datatypes.S c') Mq Gq Gm ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). Qed.

(* ---------- the statements without a sub-statement ---------- *)
Lemma mv_good : forall V n0 n1 e g w dst tk, Bd V g e -> n0 <= nv g -> nv g <= n1 -> dstok V n0 n1 dst -> good V n0 n1 (mv_var e g w dst tk).
Proof. intros V n0 n1 e g w dst tk B L L1 D. unfold mv_var, vkd. destruct (alook (ev e) w) as [[|k l lam f]|] eqn:E; try apply good_nil.
  apply move_good; [|exact D]. intros c X. cbn [fst vloc_] in X. assert (c = vc g w) by (unfold vobj in X; lia). subst c.
  pose proof (proj1 B _ _ _ _ _ E) as I. pose proof (proj2 B _ I). split; [lia|left; exact I]. Qed.
Lemma vloc_dst : forall V n0 n1 c, dstok V n0 n1 (vloc_ c).
Proof. intros. left. eauto. Qed.
Lemma load_temp : forall V n0 g lc v k tk, n0 <= nv g -> lcok V n0 (nv g) lc -> TG V n0 g (load_ev g lc v k tk).
Proof. intros V n0 g lc v k tk L Ok.
  assert (Plain : TG V n0 g (emit g (move_ev lc (vloc_ (vc g v)) k tk))) by (apply tg_emit, move_good; [exact Ok|apply vloc_dst]).
  unfold load_ev. destruct k; try exact Plain. destruct tk as [[]|]; try exact Plain. unfold gfresh.
  eexists. split; [reflexivity|]. split; [cbn [emit nv]; lia|]. cbn [emit nv].
  match goal with |- good V n0 ?n (?x :: ?m) => change (good V n0 n ([x] ++ m)) end.
  assert (Q : Forall quiet [ECopy lc (vloc_ (nv g))]) by (constructor; [apply q_copy|constructor]).
  destruct (quiet_good V n0 (Datatypes.S (nv g)) Q) as [Gq Mq].
  refine (@good_app V n0 (Datatypes.S (nv g)) n0 (Datatypes.S (nv g)) _ _ n0 (Datatypes.S (nv g)) Mq Gq _ (le_n _) (le_n _) (le_n _) (le_n _)).
  apply move_good; [|apply vloc_dst]. intros c X. cbn [fst vloc_] in X. assert (c = nv g) by (unfold vobj in X; lia). subst c. split; [lia|right; exact L]. Qed.

Definition mkv (V:list nat) (l:list event) : Prop := forall e c, In e l -> mkc e c -> In c V.
Lemma mkv_NM : forall V l, mkv V l -> NM V l.
Proof. intros V l H l1 e1 l2 e2 l3 c E M _. apply (H e1 c); [rewrite E; apply in_or_app; right; left; reflexivity|exact M]. Qed.
Lemma move_mkv : forall V src dst k tk, (forall c, fst src = vobj c -> In c V) -> mkv V (move_ev src dst k tk).
Proof. intros V src dst k tk H e c I (d & s & b & E & F). subst e. unfold move_ev in I.
  destruct (match tk with Some k' => if kd_decays k k' then k' else k | None => k end); destruct k; cbn [In] in I;
    repeat (destruct I as [I|I]; [try discriminate I; injection I as _ <- _; exact (H c F)|]); destruct I. Qed.

(** the moves of a [return], one leaf after the other *)
Lemma rets_temp : forall V n0 vs e g i sg, Bd V g e -> n0 <= nv g -> TG V n0 g (ret_evs e g i vs sg).
Proof. intros V n0. induction vs as [|w r IH]; intros e g i sg B L; [apply tg_same; [reflexivity|apply le_n]|]. cbn [ret_evs]. cbv zeta.
  set (tk := tkind (ret_ty (ert e) i)). set (x := mv_var e g w (rloc (rslot g) i) tk). set (g2 := emit g x).
  assert (Gx : good V n0 (nv g) x) by (apply (@mv_good V n0 _ e g w _ tk B L); [apply le_n|apply vloc_dst]).
  assert (T1 : TG V n0 g g2) by (apply tg_emit; exact Gx).
  destruct (rdt e w tk sg) as [[xe|] sg1] eqn:R; [|exact T1].
  assert (B2 : Bd V g2 (snd xe)).
  { split.
    - intros v k l lam fm Hv. change (vc g2 v) with (vc g v). apply (proj1 B v k l lam fm). unfold rdt in R. inv R. unfold mret in R. injection R as <- _. cbn [snd] in Hv.
      match type of Hv with context [if ?c then _ else _] => destruct c end; [|exact Hv]. cbn [ev] in Hv. rewrite Resolve.alook_aset in Hv.
      match type of Hv with context [Nat.eqb ?y v] => destruct (Nat.eqb y v) end; [discriminate Hv|exact Hv].
    - exact (proj2 B). }
  pose proof (IH (snd xe) g2 (S i) sg1 B2 L) as T2. destruct T1 as (a & Ea & Na & Ga). destruct T2 as (b & Eb & Nb & Gb).
  assert (Mx : mkv V x).
  { unfold x, mv_var. destruct (vkd e w) as [k|] eqn:Vk; [|intros ? ? []]. apply move_mkv. intros c F. cbn [fst vloc_] in F.
    assert (c = vc g w) by (unfold vobj in F; lia). subst c. unfold vkd in Vk. destruct (alook (ev e) w) as [[|k0 l lam fm]|] eqn:Ea_; try discriminate Vk.
    exact (proj1 B _ _ _ _ _ Ea_). }
  exists (x ++ b). split; [rewrite Eb; unfold g2; cbn [emit evs]; rewrite rev_app_distr, app_assoc; reflexivity|]. split; [exact Nb|].
  destruct Gx as [Fx _]. destruct Gb as [Fb Mb]. change (nv g2) with (nv g) in *. split.
  - apply Forall_app. split; [|exact Fb]. eapply Forall_impl; [|exact Fx]. intros z. apply ec_mono; [apply le_n|exact Nb].
  - exact (@NM_two V x b Mx Mb). Qed.
Lemma atom_temp : forall (Q:prog) I rt f s e g sg e1 sg1, leafp s -> wf_stmt Q I rt s = true -> exec_s Q (Datatypes.S f) s e sg = (Some e1, sg1) ->
  Bd (vmv g) g e -> TG (vmv g) (nv g) g (atom s e g sg e1 sg1).
Proof. intros Q I rt f s e g sg e1 sg1 Pl Wf0 X B. set (V := vmv g) in *. set (n0 := nv g) in *.
  assert (L0 : n0 <= nv g) by apply le_n.
  assert (Low : forall c, In c V -> c < nv g) by exact (proj2 B).
  assert (Ev : forall g1 l, QT g g1 -> good V n0 (nv g1) l -> TG V n0 g (emit g1 l)).
  { intros g1 l Qt G. apply (@qt_then V n0 g g1 _ Qt); [|exact L0]. apply tg_emit, G. }
  assert (Qu : forall g1 l, QT g g1 -> Forall quiet l -> TG V n0 g (emit g1 l)).
  { intros g1 l Qt F. apply Ev; [exact Qt|]. apply (quiet_good V n0 (nv g1) F). }
  assert (Aw : forall g1, TG V n0 g g1 -> TG V n0 g (add_w g1)).
  { intros g1 (l & A & N & G). exists l. split; [exact A|]. split; [exact N|exact G]. }
  assert (Same : TG V n0 g g) by (apply tg_same; [reflexivity|apply le_n]).
  assert (Now : forall g1, QT g g1 -> TG V n0 g g1).
  { intros g1 (l & A & N & F & _). exists l. split; [exact A|]. split; [exact N|]. apply (quiet_good V n0 (nv g1) F). }
  assert (Hop : forall g1 g2, QT g g1 -> TG V n0 g1 g2 -> TG V n0 g g2) by (intros g1 g2 Qt T; exact (qt_then Qt T L0)).
  destruct s; try (exfalso; exact Pl); try discriminate Wf0; cbn [atom].
  - (* SSetk *)
    destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. destruct (@tplace_temp V n0 _ _ _ _ _ _ _ _ T0 L0 B) as [Qt Ok].
    cbn [exec_s] in X. unfold mbind at 1 in X. destruct (res e p sg) as [[le|] s'] eqn:Rs; [|discriminate X].
    specialize (Ok (@res_way _ _ g _ _ _ Rs _ _ _ _ T0)). apply Aw, Ev; [exact Qt|]. apply good_one, ec_mok. split; [|discriminate].
    intros a [<-|[]] _ _. exact Ok.
  - (* SRead *)
    destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. destruct (@tplace_temp V n0 _ _ _ _ _ _ _ _ T0 L0 B) as [Qt _].
    apply Qu; [exact Qt|constructor; [apply q_read|constructor]].
  - (* SRef *)
    destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. destruct (@tplace_temp V n0 _ _ _ _ _ _ _ _ T0 L0 B) as [Qt Ok].
    cbn [exec_s] in X. unfold mbind at 1 in X. destruct (res e p sg) as [[le|] s'] eqn:Rs; [|discriminate X].
    specialize (Ok (@res_way _ _ g _ _ _ Rs _ _ _ _ T0)). pose proof Qt as (lq & _ & Nq & _ & _).
    assert (Dn : forall g2 tk, evs g2 = evs g1 -> nv g2 = nv g1 -> vm g2 = vm g1 -> TG V n0 g (def_new g2 v k tk (fun d => [EMake d lc (tribe_of k)]))).
    { intros g2 tk E2 N2 V2. apply (Hop g2).
      - destruct Qt as (l & A & N & F & Vm). exists l. split; [congruence|]. split; [lia|]. split; [exact F|congruence].
      - apply def_new_temp with (src := lc); [unfold n0; lia|rewrite N2; exact Ok|]. intro c. left. eauto. }
    destruct k.
    + apply Dn; reflexivity.
    + apply Dn; reflexivity.
    + apply Dn; reflexivity.
    + apply Qu; [exact Qt|]. constructor; [apply q_read|constructor; [apply q_write|constructor]].
    + apply Dn; reflexivity.
  - (* SCopy *)
    apply Ev; [apply qt_refl_|]. apply mv_good; [exact B|exact L0|apply le_n|apply vloc_dst].
  - (* SLoad *)
    destruct (tplace e g p sg) as [[[g1 lc] r] s1] eqn:T0. destruct (@tplace_temp V n0 _ _ _ _ _ _ _ _ T0 L0 B) as [Qt Ok].
    destruct r as [[l orig]|]; [|exact (Now _ Qt)]. destruct (tload g1 lc) as [g2 lc2] eqn:Tl.
    pose proof Qt as (lq & Aq & Nq & Fq & Vq).
    destruct (@tload_temp V n0 g1 lc g2 lc2 Tl ltac:(unfold n0; lia) ltac:(intros c J; pose proof (Low _ J); lia) (Ok ltac:(discriminate))) as [Qt2 Ok2].
    assert (Qt12 : QT g g2).
    { destruct Qt2 as (y & Ey & Ny & Fy & Vy). exists (lq ++ y). split; [rewrite Ey, Aq, rev_app_distr, app_assoc; reflexivity|]. split; [lia|].
      split; [apply Forall_app; split; assumption|congruence]. }
    destruct (cellv s1 l) as [[|k cl lam cf]|]; try exact (Now _ Qt12).
    assert (G3 : TG V n0 g (load_ev g2 lc2 v k (vtk e v))).
    { apply (Hop g2); [exact Qt12|]. apply load_temp; [|exact Ok2]. destruct Qt12 as (_ & _ & N & _). unfold n0. exact N. }
    match goal with |- context [if ?c then _ else _] => destruct c end; [apply Aw|]; exact G3.
  - (* SStore *)
    cbn [exec_s] in X. unfold mbind at 1 in X. destruct (rdt e w (ptk e p) sg) as [[xe|] s2] eqn:R; [|discriminate X].
    destruct (tplace (snd xe) g p s2) as [[[g1 lc] r] s1] eqn:T0.
    unfold mbind at 1 in X. destruct (res (snd xe) p s2) as [[le|] s'] eqn:Rs; [|discriminate X].
    (* the environment after the value is read holds no new reference *)
    assert (B' : Bd V g (snd xe)).
    { split; [|exact Low]. intros v k l lam fm H. apply (proj1 B v k l lam fm). unfold rdt in R. inv R. unfold mret in R. injection R as <- _. cbn [snd] in H.
      match type of H with context [if ?c then _ else _] => destruct c end; [|exact H]. cbn [ev] in H. rewrite Resolve.alook_aset in H.
      match type of H with context [Nat.eqb ?a v] => destruct (Nat.eqb a v) end; [discriminate H|exact H]. }
    destruct (@tplace_temp V n0 _ _ _ _ _ _ _ _ T0 L0 B') as [Qt Ok]. specialize (Ok (@res_way _ _ g _ _ _ Rs _ _ _ _ T0)).
    pose proof Qt as (_ & _ & Nq & _ & Vq). apply Aw, Ev; [exact Qt|].
    apply mv_good; [|unfold n0; exact Nq|apply le_n|right; exact Ok].
    split; [|intros c J; pose proof (Low _ J); lia]. intros v k l lam fm H. unfold vc. rewrite Vq. exact (proj1 B v k l lam fm H).
  - (* SGst *)
    apply Aw, Ev; [apply qt_refl_|]. apply mv_good; [exact B|exact L0|apply le_n|right; apply lcok_even].
  - (* SGld *)
    destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl.
    destruct (@tload_temp V n0 g _ g2 lc2 Tl L0 Low (@lcok_even _ _ _ _ _)) as [Qt2 Ok2].
    destruct (cellv sg (gid sg, [])) as [[|k cl lam cf]|]; try exact (Now _ Qt2).
    apply (Hop g2); [exact Qt2|]. apply load_temp; [|exact Ok2]. destruct Qt2 as (_ & _ & N & _). exact N.
  - (* SLit *)
    apply def_new_temp with (src := (oobj (litid sg), [])); [exact L0|apply lcok_even|]. intro c. left. eauto.
  - (* SUnm *)
    apply Qu; [apply qt_refl_|]. constructor; [apply q_read|constructor; [apply q_write|constructor]].
  - (* SRaw *)
    apply Qu; [apply qt_refl_|]. constructor; [apply q_write|constructor].
  - (* SMng *)
    destruct (alook (ev e) r) as [[|k0 l lam fm]|]; try exact Same.
    assert (Dn : forall g2 tk, evs g2 = evs g -> nv g2 = nv g -> vm g2 = vm g -> TG V n0 g (def_new g2 v k tk (fun d => [EWild d (tribe_of k) (eloc l)]))).
    { intros g2 tk E2 N2 V2. apply (Hop g2).
      - exists []. split; [exact E2|]. split; [lia|]. split; [constructor|exact V2].
      - apply def_new_temp with (src := (oobj 0, [])); [unfold n0; lia|apply lcok_even|]. intro c. right. constructor; [apply q_wild|constructor]. }
    destruct k.
    + apply Dn; reflexivity.
    + apply Dn; reflexivity.
    + apply Dn; reflexivity.
    + apply Qu; [apply qt_refl_|]. constructor; [apply q_write|constructor].
    + apply Dn; reflexivity.
  - (* SAcc: the events of [SRead], or of [SSetk] *)
    match goal with |- context [tplace e g ?q sg] => destruct (tplace e g q sg) as [[[g1 lc] r] s1] eqn:T0 end. destruct (@tplace_temp V n0 _ _ _ _ _ _ _ _ T0 L0 B) as [Qt Ok].
    cbn [exec_s] in X. unfold mbind at 1 in X. match type of X with context [res e ?q sg] => destruct (res e q sg) as [[le|] s'] eqn:Rs; [|discriminate X] end.
    specialize (Ok (@res_way _ _ g _ _ _ Rs _ _ _ _ T0)).
    match goal with |- context [match ?x with AR => _ | _ => _ end] => destruct x end.
    { apply Qu; [exact Qt|constructor; [apply q_read|constructor]]. }
    all: apply Aw, Ev; [exact Qt|]; apply good_one, ec_mok; (split; [|discriminate]); intros a [<-|[]] _ _; exact Ok.
  - (* SRet *)
    apply rets_temp; [exact B|exact L0].
  - (* SRSet *) exact Same.
  - (* SRPut *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|exact Same].
    match goal with |- context [rdt ?a ?b ?c s1] => destruct (rdt a b c s1) as [[xe|] s2] end; [|exact Same].
    destruct (fst xe) as [|k l lam fm]; [exact Same|].
    assert (Pt : forall x, QT g (emit (emit g [ERead (vloc_ (vc g w))]) [EPut (eloc cl) x (eloc l)])).
    { intro x. exists [ERead (vloc_ (vc g w)); EPut (eloc cl) x (eloc l)]. split; [reflexivity|]. split; [apply le_n|]. split; [constructor; [apply q_read|constructor; [apply q_put|constructor]]|reflexivity]. }
    match goal with |- context [if ?c then _ else _] => destruct c end; destruct k;
      first [apply Now, Pt|apply Qu; [apply Pt|]; constructor; [apply q_write|constructor]
            |apply Ev; [apply qt_refl_|]; apply good_one, ec_mok; split; [|discriminate]; intros a [<-|[]] _ _; apply lcok_even].
  - (* SRTake *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|exact Same].
    destruct (cellv sg cl) as [[|k0 l lam fm]|]; try exact Same.
    match goal with |- context [def_new _ ?z] => assert (Dn : forall g2 k9 tk, evs g2 = evs g -> nv g2 = nv g -> vm g2 = vm g -> TG V n0 g (def_new g2 z k9 tk (fun d => [EWild d (tribe_of k9) (eloc l)]))) end.
    { intros g2 k9 tk E2 N2 V2. apply (Hop g2).
      - exists []. split; [exact E2|]. split; [lia|]. split; [constructor|exact V2].
      - apply def_new_temp with (src := (oobj 0, [])); [unfold n0; lia|apply lcok_even|]. intro c. right. constructor; [apply q_wild|constructor]. }
    match goal with |- context [tribe_of ?k] => destruct k end.
    + apply Dn; reflexivity.
    + apply Dn; reflexivity.
    + apply Dn; reflexivity.
    + apply Qu; [apply qt_refl_|]. constructor; [apply q_write|constructor].
    + apply Dn; reflexivity.
  - (* SKill *)
    destruct (alook (ev e) v) as [[|]|]; try exact Same; apply Qu; [apply qt_refl_|]; constructor; [apply q_write|constructor].
  - (* SExit *) exact Same.
Qed.

(* ---------- the arguments of a call ---------- *)
Lemma bd_of : forall O I rt sc g e, LifetimeCoverRun.Inv I sc g e -> RunKinds.TyE O I rt e -> Bd (vmv g) g e.
Proof. intros O I rt sc g e V Ty. split.
  - intros v k l lam f H. assert (F : in_force e v = true). { unfold in_force. rewrite H, orb_true_r. reflexivity. }
    assert (No : alook (eo e) v = None).
    { destruct (alook (eo e) v) eqn:Eo; [|reflexivity]. exfalso. pose proof (te_ev Ty v (VRef k l lam f) (alook_In _ _ H)) as K.
      rewrite (iv_objs V v) in K by congruence. destruct K as (s & E & _). discriminate E. }
    destruct (iv_has V _ F No) as (c & Hc). unfold vc, vmv. rewrite Hc. apply in_map_iff. exists (v,c). split; [reflexivity|]. exact (alook_In _ _ Hc).
  - intros c H. apply in_map_iff in H as ((v,c') & E & I0). cbn [snd] in E. subst c'. exact (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) I0)). Qed.

Lemma targs_temp : forall V n0 args ps e g sg acc g1 pm, targs args ps e g sg acc = (g1, pm) -> n0 <= nv g -> Bd V g e ->
  exists l, evs g1 = rev l ++ evs g /\ nv g <= nv g1 /\ Forall (ec V n0 (nv g1)) l /\ mkv V l /\ vm g1 = vm g.
Proof. intros V n0 args. induction args as [|a r IH]; intros ps e g sg acc g1 pm H L B; cbn [targs] in H.
  { injection H as <- <-. exists []. split; [reflexivity|]. split; [apply le_n|]. split; [constructor|]. split; [intros ? ? []|reflexivity]. }
  destruct ps as [|p q].
  { injection H as <- <-. exists []. split; [reflexivity|]. split; [apply le_n|]. split; [constructor|]. split; [intros ? ? []|reflexivity]. }
  unfold gfresh in H. cbv zeta in H.
  set (tk := tkind (Some (snd p))) in H.
  set (ga := mkG (evs g) (vm g) (vstack g) (Datatypes.S (nv g)) (rslot g) (bks g)) in H.
  set (x := mv_var e g a (vloc_ (nv g)) tk) in H. set (g2 := emit ga x) in H.
  assert (N2 : nv g2 = Datatypes.S (nv g)) by reflexivity. assert (V2 : vm g2 = vm g) by reflexivity.
  assert (E2 : evs g2 = rev x ++ evs g) by reflexivity.
  assert (Gx : good V n0 (Datatypes.S (nv g)) x) by (apply (@mv_good V n0 _ e g a _ tk B L); [lia|apply vloc_dst]).
  assert (Mx : mkv V x).
  { unfold x, mv_var. destruct (vkd e a) as [k|] eqn:Vk; [|intros ? ? []]. apply move_mkv. intros c F. cbn [fst vloc_] in F.
    assert (c = vc g a) by (unfold vobj in F; lia). subst c. unfold vkd in Vk. destruct (alook (ev e) a) as [[|k0 l lam f]|] eqn:Ea; try discriminate Vk.
    exact (proj1 B _ _ _ _ _ Ea). }
  destruct (rdt e a tk sg) as [[xe|] sg1] eqn:R.
  2:{ injection H as <- <-. exists x. split; [exact E2|]. split; [lia|]. split; [exact (proj1 Gx)|]. split; [exact Mx|exact V2]. }
  assert (B2 : Bd V g2 (snd xe)).
  { split.
    - intros v k l lam fm Hv. unfold vc. rewrite V2. apply (proj1 B v k l lam fm). unfold rdt in R. inv R. unfold mret in R. injection R as <- _. cbn [snd] in Hv.
      match type of Hv with context [if ?c then _ else _] => destruct c end; [|exact Hv]. cbn [ev] in Hv. rewrite Resolve.alook_aset in Hv.
      match type of Hv with context [Nat.eqb ?y v] => destruct (Nat.eqb y v) end; [discriminate Hv|exact Hv].
    - intros c I0. pose proof (proj2 B _ I0). lia. }
  destruct (IH q (snd xe) g2 sg1 _ g1 pm H ltac:(lia) B2) as (l & El & Nl & Fl & Ml & Vl).
  exists (x ++ l). split; [rewrite El, E2, rev_app_distr, app_assoc; reflexivity|]. split; [lia|].
  split; [apply Forall_app; split; [eapply Forall_impl; [|exact (proj1 Gx)]; intros e0; apply ec_mono; lia|exact Fl]|].
  split; [|congruence]. intros e0 c I0. apply in_app_or in I0 as [I0|I0]; [apply Mx, I0|apply Ml, I0]. Qed.

(* ---------- the conversion of a returned reference ---------- *)
Lemma move_ret : forall V rs c k tk,
  (forall e x, In e (move_ev (vloc_ rs) (vloc_ c) k tk) -> hotc e x \/ mkc e x -> x = rs) /\
  NM V (move_ev (vloc_ rs) (vloc_ c) k tk ++ [EEnd (vobj rs)]).
Proof. intros V rs c k tk. split.
  - intros e x I H.
    assert (G : good [] rs (Datatypes.S rs) (move_ev (vloc_ rs) (vloc_ c) k tk)).
    { apply move_good; [|left; eauto]. intros y E. cbn [fst vloc_] in E. assert (y = rs) by (unfold vobj in E; lia). subst y. split; [lia|right; lia]. }
    destruct G as [G _]. rewrite Forall_forall in G. destruct (G e I x H) as [A [[]|B]]. lia.
  - assert (Cons : forall e r, NM V r -> (forall y e2, mkc e y -> In e2 r -> ~ hotc e2 y) -> NM V (e :: r)).
    { intros e r Nr H l1 e1 l2 e2 l3 y E M Ho. destruct l1 as [|z l1]; cbn [app] in E.
      - injection E as <- E. exfalso. apply (H y e2 M); [rewrite E; apply in_or_app; right; left; reflexivity|exact Ho].
      - injection E as _ E. exact (Nr _ _ _ _ _ _ E M Ho). }
    assert (N0 : NM V []) by (intros l1 e1 l2 e2 l3 y E; destruct l1; discriminate E).
    assert (He : forall y, ~ hotc (EEnd (vobj rs)) y) by (intros y (a & [] & _)).
    assert (One : forall e, NM V [e; EEnd (vobj rs)]).
    { intro e. apply Cons; [apply Cons; [exact N0|intros y e2 _ []]|]. intros y e2 _ [<-|[]]. apply He. }
    assert (Two : NM V [ERead (vloc_ rs); EWrite (vloc_ c); EEnd (vobj rs)]).
    { apply Cons; [apply Cons; [apply Cons; [exact N0|intros y e2 _ []]|intros y e2 (d & s & b & E & _); discriminate E]|].
      intros y e2 (d & s & b & E & _). discriminate E. }
    unfold move_ev. destruct (match tk with Some k' => if kd_decays k k' then k' else k | None => k end); destruct k; cbn [app]; first [exact Two|apply One].
Qed.
End WithTable.

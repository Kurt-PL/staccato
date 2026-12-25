(** RunWalk.v -- the walk of every statement of a well-formed programme, calls and results included, for every outcome: what is recorded is valid,
    T1, and typed; where the run gives a frame, the invariant holds there. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Permutation.
From Staccato Require Import Syntax Sem Wf Trace TraceSem SimInv CoreInv PlaceLemma SimpleStmts TraceExec FrameWalk RunKinds VouchedEvents DanglingTrace TypedPlace TypedStmts.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- the invariant with a result slot ---------- *)
(** the result slot has one object for each leaf of the result, at least one *)
Definition nres (e:env) : nat := Nat.max 1 (length (ret_tys (ert e))).
Definition hret (e:env) (g:ghost) : list holding := match eret e with Some xs => hres (rslot g) 0 xs | None => [] end.
Record Rs (g:ghost) (e:env) (O:list holding) : Prop := {
  rs_lt : rslot g + nres e <= nv g; rs_objs : forall c, rslot g <= c < rslot g + nres e -> ~ In c (objs g);
  rs_rest : forall h c, In h O -> rslot g <= c < rslot g + nres e -> fst h <> vplace c;
  rs_live : forall xs, eret e = Some xs -> Forall (fun x => x <> VDead) xs /\ length xs <= nres e }.
Lemma in_hres : forall xs rs i h, In h (hres rs i xs) -> exists j, i <= j < i + length xs /\ fst h = vplace (rs + j).
Proof. induction xs as [|x r IH]; intros rs i h H; [destruct H|]. cbn [hres] in H. destruct H as [<-|H].
  - exists i. cbn [length fst]. split; [lia|reflexivity].
  - destruct (IH _ _ _ H) as (j & L & Q). exists j. cbn [length]. split; [lia|exact Q]. Qed.
Definition Wr (g:ghost) (tr:trace) (e:env) (sg:Sem.st) (O:list holding) : Prop := Wk g tr e sg (hret e g ++ O) /\ Rs g e O.
(** a declared variable has an object of its own; an identifier is a variable or an object, never both *)
Definition Frc (I:tinfo) (e:env) (g:ghost) : Prop := forall v t, tlookup (vars I) v = Some t -> in_decl e v = true -> In v (map fst (vm g)).
Definition disj (I:tinfo) : Prop := forall v t, tlookup (Syntax.objs I) v = Some t -> tlookup (vars I) v = None.
Definition grow (g g':ghost) : Prop := rslot g' = rslot g /\ nv g <= nv g' /\ (forall c, In c (objs g') -> In c (objs g) \/ nv g <= c).
Definition GE (g:ghost) (tr:trace) (g':ghost) : Prop := GoodExt g tr g' /\ (TY g -> TY g').
Definition Post2 (I:tinfo) (g:ghost) (tr:trace) (e:env) (O:list holding) (g':ghost) (e':env) (sg':Sem.st) : Prop :=
  exists tr' ents olds, Wr g' (tr ++ tr') e' sg' O /\ Ext g e g' e' ents olds /\ grow g g' /\ Frc I e' g'.

Lemma grow_refl : forall g, grow g g. Proof. intros. repeat split; auto. Qed.
Lemma grow_trans : forall a b c, grow a b -> grow b c -> grow a c.
Proof. intros a b c (A1&A2&A3) (B1&B2&B3). split; [congruence|]. split; [lia|]. intros x I. destruct (B3 _ I) as [J|J]; [|right; lia].
  destruct (A3 _ J); auto. Qed.
Lemma ge_self : forall g tr, books g tr -> Good tr -> GE g tr g.
Proof. intros g tr B G. split; [apply ge_refl; assumption|auto]. Qed.
Lemma ge2_trans : forall g tr g1 tr1 g2, (TY g -> TY g1) -> GE g1 (tr ++ tr1) g2 -> GE g tr g2.
Proof. intros g tr g1 tr1 g2 T (G&T2). split; [eapply ge_trans; exact G|auto]. Qed.
Lemma rs_keep : forall g g' e e' O, Rs g e O -> rslot g' = rslot g -> ert e' = ert e -> eret e' = eret e -> nv g <= nv g' ->
  (forall c, In c (objs g') -> In c (objs g) \/ nv g <= c) -> Rs g' e' O.
Proof. intros g g' e e' O [L Ob Rt Lv] Q1 Q2 Q3 Q4 Q5. assert (N : nres e' = nres e) by (unfold nres; rewrite Q2; reflexivity).
  constructor; rewrite ?Q1, ?N, ?Q3.
  - lia.
  - intros c J I. destruct (Q5 _ I) as [I'|I']; [exact (Ob c J I')|lia].
  - exact Rt.
  - exact Lv. Qed.
Lemma wr_books : forall g tr e sg O, Wr g tr e sg O -> books g tr /\ Good tr.
Proof. intros g tr e sg O (W&_). split; [exact (w_books _ _ _ _ _ _ W)|exact (w_good _ _ _ _ _ _ W)]. Qed.
Lemma ge_wr : forall g tr e sg O tr1, Wr g (tr ++ tr1) e sg O -> GoodExt g tr g.
Proof. intros g tr e sg O tr1 (W&_). eapply ge_wk. exact W. Qed.

(* ---------- ghost bookkeeping ---------- *)
Lemma emit_app : forall g a b, emit (emit g a) b = emit g (a ++ b).
Proof. intros. unfold emit. cbn [evs vm vstack nv rslot bks]. rewrite rev_app_distr, app_assoc, fold_left_app. reflexivity. Qed.
(** a load takes a [$] out of its cell only where the place is named *)
Lemma load_by_name : forall P O I rt e v pl s r s1 ob k l lam f, wf_stmt P I rt (SLoad v pl) = true -> TyE O I rt e -> TyH O s ->
  res e pl s = (Some r, s1) -> alook (objt s1) (fst (fst (fst r))) = Some ob -> plook (cells ob) (snd (fst (fst r))) = Some (VRef k l lam f) ->
  is_transfer k (vtk e v) = true -> exists o p, pl = PObj o p.
Proof.
  intros P O I rt e v pl s r s1 ob k l lam f Wx E Hp R Ob Pl Tr. cbn [wf_stmt] in Wx.
  destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. apply wf_place_ty in W.
  apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [As Nt].
  destruct (asg_some _ _ As) as (a & b & Ra & Vv & Ab). injection Ra as <-.
  destruct (res_full E Hp R W) as (K1 & At). pose proof (TyH_hsame K1 Hp) as Hp1.
  assert (Kc : kinded O (Some t) (VRef k l lam f)).
  { destruct (th_cell Hp1 Ob (plook_In _ _ Pl)) as (T & P1 & P2). destruct At as (T' & t' & At1 & At2 & At3).
    assert (T' = T) by congruence. subst T'. rewrite At2 in P2. destruct At3 as [->|[_ Nr]]; [exact P2|].
    destruct P2 as (s0 & Q & _). injection Q as ->. discriminate Nr. }
  destruct Kc as (s0 & Q & _). injection Q as ->.
  assert (Vk : vtk e v = tkind (Some b)) by (unfold vtk; rewrite (te_vars E), Vv; reflexivity). rewrite Vk in Tr.
  unfold no_transfer_through in Nt. rewrite W, Vv in Nt. destruct pl as [o p| |]; [eauto|exfalso|exfalso];
    (destruct k; try discriminate Tr; (destruct b as [|n|kb sb]; [discriminate Ab|discriminate Ab|]); destruct kb; try discriminate;
     cbn in Ab; rewrite ?andb_false_r in Ab; discriminate Ab). Qed.
Lemma rs_tload : forall g lc g2 lc2, tload g lc = (g2,lc2) -> rslot g2 = rslot g.
Proof. intros g lc g2 lc2 E. unfold tload in E. destruct (evl (tst (bks g)) lc) as [[q ?]|]; [|injection E as <- _; reflexivity].
  destruct (look (sm (tst (bks g))) q); [|injection E as <- _; reflexivity].
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc) | None => false end); [injection E as <- _; reflexivity|].
  match type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; reflexivity|].
  unfold gfresh in E. injection E as <- _. reflexivity. Qed.
Lemma rs_tres : forall e pl g sg g' l r s, tres e g pl sg = (g', l, r, s) -> rslot g' = rslot g.
Proof. intros e pl. induction pl as [o p|v p|c IH p]; intros g sg g' l r s E; cbn [tres] in E.
  - injection E as <- _ _ _. reflexivity.
  - injection E as <- _ _ _. reflexivity.
  - destruct (tres e g c sg) as [[[g1 lc1] r1] s1] eqn:T. destruct r1 as [[l1 o1]|]; [|injection E as <- _ _ _; eapply IH; eauto].
    destruct (cellv s1 l1) as [[|k0 [o0 q0] lam0 f0]|]; try (injection E as <- _ _ _; eapply IH; eauto; fail).
    destruct k0; try (injection E as <- _ _ _; eapply IH; eauto; fail);
    (destruct (tload g1 lc1) as [g2 lc2] eqn:Tl; injection E as <- _ _ _; rewrite (rs_tload _ _ _ _ Tl); eapply IH; eauto). Qed.
Lemma rs_defnew : forall g v k tk mk, rslot (def_new g v k tk mk) = rslot g.
Proof. intros. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; reflexivity. Qed.
Lemma rs_rets : forall vs e g i sg, rslot (ret_evs e g i vs sg) = rslot g.
Proof. induction vs as [|v r IH]; intros e g i sg; [reflexivity|]. cbn [ret_evs]. cbv zeta. destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] sg1]; [rewrite IH|]; reflexivity. Qed.
Lemma rs_atom : forall s e g sg e' sg', leaf s = true -> rslot (atom s e g sg e' sg') = rslot g.
Proof.
  intros s e g sg e' sg' Lf.
  assert (Tp : forall ee pl ss g1 lc r s1, tplace ee g pl ss = (g1,lc,r,s1) -> rslot g1 = rslot g) by (intros ee pl ss g1 lc r s1 T; eapply rs_tres; exact T).
  destruct s as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; try discriminate Lf; cbn [atom].
  - reflexivity.
  - destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:T. cbn [add_w with_books emit rslot]. eapply Tp; eauto.
  - destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:T. cbn [emit rslot]. eapply Tp; eauto.
  - destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:T. pose proof (Tp _ _ _ _ _ _ _ T) as Q.
    destruct k; rewrite ?rs_defnew; cbn [emit add_lease with_books rslot]; exact Q.
  - reflexivity.
  - destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:T. pose proof (Tp _ _ _ _ _ _ _ T) as Q. destruct r as [[l o]|]; [|exact Q].
    destruct (tload g1 lc) as [g2 lc2] eqn:Tl. pose proof (rs_tload _ _ _ _ Tl) as Q2.
    destruct (cellv s1 l) as [[|k0 cl lm fc]|]; try congruence. assert (Ql : forall kk tk0, rslot (load_ev g2 lc2 v kk tk0) = rslot g) by (intros kk tk0; rewrite load_ev_eq; unfold ld_g; destruct kk, tk0 as [[]|]; cbn [emit rslot gfresh snd]; congruence).
    match goal with |- context [if ?c then _ else _] => destruct c end; cbn [add_w with_books rslot]; apply Ql.
  - destruct (rdt e w (ptk e pl) sg) as [[xe|] s1]; [|reflexivity]. destruct (tplace (snd xe) g pl s1) as [[[g1 lc] r] s2] eqn:T.
    cbn [add_w with_books emit rslot]. eapply Tp; eauto.
  - reflexivity.
  - destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. pose proof (rs_tload _ _ _ _ Tl) as Q. destruct (cellv sg (gid sg, [])) as [[|k0 cl lm fc]|]; try exact Q. rewrite load_ev_eq; unfold ld_g. destruct k0, (vtk e v) as [[]|]; exact Q.
  - apply rs_defnew.
  - reflexivity.
  - reflexivity.
  - destruct (alook (ev e) r) as [[|k0 l lam fm]|]; try reflexivity. destruct k; rewrite ?rs_defnew; reflexivity.
  - (* SAcc *) destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:T. destruct md; cbn [add_w with_books emit rslot]; eapply Tp; eauto.
  - apply rs_rets.
  - (* SRSet *) reflexivity.
  - (* SRPut *) destruct (raw_loc_ e rpr rpq (raw_base e rpr) sg) as [[c|] s1]; [|reflexivity]. destruct (rdt e rpw (raw_tk e rpr rpq) s1) as [[xe|] s2]; [|reflexivity].
    destruct (fst xe) as [|k l lam fm]; [reflexivity|].
    match goal with |- context [if ?c then _ else _] => destruct c end; destruct k; reflexivity.
  - (* SRTake *) destruct (raw_loc_ e rtr rtq (raw_base e rtr) sg) as [[c|] s1]; [|reflexivity]. destruct (cellv sg c) as [[|k0 l lam fm]|]; try reflexivity.
    destruct rtk; rewrite ?rs_defnew; reflexivity.
  - destruct (alook (ev e) v) as [[|]|]; reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Lemma in_snd_aset : forall (l:list (nat*nat)) k x c, In c (map snd (aset l k x)) -> c = x \/ In c (map snd l).
Proof. induction l as [|[a y] r IH]; intros k x c H; cbn in H.
  - destruct H as [H|[]]; auto.
  - destruct (Nat.eqb a k); cbn in H; destruct H as [H|H]; auto; [right; right; exact H|right; left; exact H|].
    destruct (IH _ _ _ H); auto. right. right. exact H0. Qed.
Lemma leq_objs : forall a b c, NoDup (map fst a) -> leq a b -> In c (map snd a) -> In c (map snd b).
Proof. intros a b c N L I. apply in_map_iff in I. destruct I as ([v x]&Q&I). cbn in Q. subst x.
  assert (A : alook a v = Some c).
  { clear L. induction a as [|[k y] r IH]; [destruct I|]. cbn in N. inversion N as [|? ? Na Nr]; subst. cbn. destruct I as [I|I].
    - injection I as -> ->. rewrite Nat.eqb_refl. reflexivity.
    - destruct (Nat.eqb_spec k v) as [->|_]; [exfalso; apply Na; apply in_map_iff; exists (v,c); auto|auto]. }
  rewrite (L v) in A. apply alook_some_in in A. apply in_map_iff. exists (v,c). auto. Qed.

(* ---------- which targets have an object ---------- *)
Lemma force_in : forall O I rt e g v t, TyE O I rt e -> disj I -> Frc I e g -> (forall u, In u (map fst (ev e)) -> In u (map fst (vm g))) ->
  tlookup (vars I) v = Some t -> in_force e v = true -> In v (map fst (vm g)).
Proof.
  intros O I rt e g v t E D F K Tv Fc. unfold in_force in Fc. apply orb_true_iff in Fc as [Fc|Fc]; [apply orb_true_iff in Fc as [Fc|Fc]|].
  - exact (F _ _ Tv Fc).
  - destruct (alook (ev e) v) as [x|] eqn:A; [|discriminate]. apply K. eapply key_alook; eauto.
  - destruct (alook (eo e) v) as [o|] eqn:A; [|discriminate]. destruct (te_eo E _ _ (alook_In _ _ A)) as (u&Q&_). rewrite (D _ _ Q) in Tv. discriminate.
Qed.
Lemma alook_key_ : forall {A} (l:list (nat*A)) v, In v (map fst l) -> exists x, alook l v = Some x.
Proof. induction l as [|[a c] r IH]; intros v I; [destruct I|]. cbn. destruct (Nat.eqb a v) eqn:E; [eauto|]. destruct I as [I|I]; [cbn in I; subst; rewrite Nat.eqb_refl in E; discriminate|auto]. Qed.
Lemma define_force : forall e v x s e' s', define e v x s = (Some e', s') -> in_force e v = true.
Proof. intros e v x s e' s' H. unfold define in H. destruct (in_force e v); [reflexivity|unfold mabort in H; discriminate]. Qed.
Lemma targets_in : forall P f x O I rt e g sg e' sg' ts, wf_stmt P I rt x = true -> TyE O I rt e -> disj I -> Frc I e g ->
  (forall u, In u (map fst (ev e)) -> In u (map fst (vm g))) -> targets x = Some ts -> exec_s P (S f) x e sg = (Some e', sg') ->
  (forall v, In v ts -> In v (map fst (vm g))) \/ (exists v, x = SKill v /\ alook (ev e) v = None).
Proof.
  intros P f x O I rt e g sg e' sg' ts Wx E D F K T H.
  assert (Tg : forall v t e1 y s1 e2 s2, tlookup (vars I) v = Some t -> define e1 v y s1 = (Some e2, s2) -> (e1 = e \/ exists w, e1 = env_set e w VDead /\ In w (map fst (ev e))) ->
     In v (map fst (vm g))).
  { intros v t e1 y s1 e2 s2 Tv Df Q. apply define_force in Df. assert (in_force e v = true).
    { destruct Q as [->|(w&->&Iw)]; [exact Df|]. destruct (alook_key_ _ _ Iw) as [z A]. rewrite in_force_set_ in Df; [exact Df|]. eapply bound_force; eauto. }
    exact (force_in _ _ _ _ _ _ _ E D F K Tv H0). }
  assert (Src : forall w tk s xe s1, rdt e w tk s = (Some xe, s1) -> In w (map fst (ev e)) /\ (snd xe = e \/ exists u, snd xe = env_set e u VDead /\ In u (map fst (ev e)))).
  { intros w tk s xe s1 R. destruct (rdt_spec _ _ _ _ _ _ R) as (y&A&_&_&Q). pose proof (key_alook _ _ _ A) as Iw. split; [exact Iw|].
    rewrite Q. destruct (xfer tk y); [right; eauto|left; reflexivity]. }
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    cbn [targets] in T; try discriminate T; injection T as <-; cbn [wf_stmt] in Wx; try discriminate Wx; cbn [exec_s] in H; unfold mbind in H.
  - left. intros ? [].
  - left. intros ? [].
  - left. intros u [<-|[]]. destruct (wf_place I pl) as [t|]; [|discriminate]. apply andb_prop in Wx as [As _].
    destruct (asg_some _ _ As) as (a&b&_&Tv&_).
    destruct (res e pl sg) as [[r|] s1]; [|discriminate]. destruct (getobj (fst (fst (fst r))) s1) as [[ob|] s2]; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|].
    match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[lam|] s3]; [|discriminate] end.
    eapply Tg; [exact Tv|exact H|left; reflexivity].
  - left. destruct (asg_some _ _ Wx) as (a&b&_&Tv&_). destruct (rdt e w (vtk e v) sg) as [[xe|] s1] eqn:R; [|discriminate].
    destruct (Src _ _ _ _ _ R) as [Iw Q]. intros u [<-|[<-|[]]]; [|exact (K _ Iw)]. eapply Tg; [exact Tv|exact H|exact Q].
  - left. intros u [<-|[]]. destruct (wf_place I pl) as [t|]; [|discriminate]. apply andb_prop in Wx as [Wx _]. apply andb_prop in Wx as [As _].
    destruct (asg_some _ _ As) as (a&b&_&Tv&_).
    destruct (res e pl sg) as [[r|] s1]; [|discriminate]. destruct (getobj (fst (fst (fst r))) s1) as [[ob|] s2]; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|].
    destruct (plook (cells ob) (snd (fst (fst r)))) as [[|k l lam fm]|]; try (unfold mabort in H; discriminate).
    unfold tick in H. cbv beta iota in H.
    match type of H with context [match ?m ?s3 with _ => _ end] => destruct (m s3) as [[c|] s4]; [|discriminate] end.
    eapply Tg; [exact Tv|exact H|left; reflexivity].
  - left. intros u [<-|[]]. destruct (rdt e w (ptk e pl) sg) as [[xe|] s1] eqn:R; [|discriminate]. exact (K _ (proj1 (Src _ _ _ _ _ R))).
  - left. intros u [<-|[]]. destruct (rdt e w (tkind (Some global_ty)) sg) as [[xe|] s1] eqn:R; [|discriminate]. exact (K _ (proj1 (Src _ _ _ _ _ R))).
  - left. intros u [<-|[]]. destruct (asg_some _ _ Wx) as (a&b&_&Tv&_). unfold mget in H. eapply Tg; [exact Tv|exact H|left; reflexivity].
  - left. destruct (tlookup (vars I) w) as [[| |k0 s0]|] eqn:Tw; try discriminate. destruct (tlookup (vars I) v) as [[| |k1 s1']|] eqn:Tv; try discriminate.
    destruct (rd e w false sg) as [[xe|] s1] eqn:Er; [|discriminate]. made H. unfold freshM in H. cbv beta iota in H. destruct xe as [y e1].
    destruct (rd_spec_ _ _ _ Er) as (A&_&Q&_). cbn [snd fst] in H. subst e1. pose proof (K _ (key_alook _ _ _ A)) as Iw.
    intros u [<-|[<-|[]]]; [|exact Iw]. eapply Tg; [exact Tv|exact H|left; reflexivity].
  - left. intros u [<-|[]]. destruct (tlookup (vars I) v) as [z|] eqn:Tv; [|discriminate]. made H. unfold mkobj in H. cbv beta iota in H.
    eapply Tg; [exact Tv|exact H|left; reflexivity].
  - destruct (tlookup (vars I) r) as [[| |[] s0]|]; try discriminate. destruct (tlookup (vars I) v) as [z|] eqn:Tv; [|discriminate]. left. intros u [<-|[]].
    destruct (alook (ev e) r) as [[|k0 l lam fm]|]; try (unfold mabort in H; discriminate).
    destruct (getobj (fst (vloc (VRef k0 l lam fm))) sg) as [[ob|] s1]; [|discriminate].
    match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[uu|] s2]; [|discriminate] end.
    unfold mget in H. cbv beta iota in H.
    match type of H with context [let (_, _) := ?m s2 in _] => destruct (m s2) as [[uv|] sv]; [|discriminate] end.
    destruct (bump_mng (fst (vloc (VRef k0 l lam fm))) sv) as [[u2|] s3]; [|discriminate]. unfold freshM in H. cbv beta iota in H.
    match type of H with context [match ?m ?s4 with _ => _ end] => destruct (m s4) as [[lam'|] s5]; [|discriminate] end.
    eapply Tg; [exact Tv|exact H|left; reflexivity].
  - (* SAcc *) left. intros ? [].
  - (* SRSet *) left. intros ? [].
  - (* SRPut *) left. intros u [<-|[]]. destruct (raw_loc_ e rpr rpq (raw_base e rpr) sg) as [[lc|] s1]; [|discriminate].
    destruct (rdt e rpw (raw_tk e rpr rpq) s1) as [[xe|] s2] eqn:R; [|discriminate]. exact (K _ (proj1 (Src _ _ _ _ _ R))).
  - (* SRTake *) left. intros u [<-|[]].
    destruct (tlookup (vars I) rtv) as [z|] eqn:Tv; [|destruct (tlookup (vars I) rtr) as [[| |[] s0]|]; discriminate Wx].
    destruct (raw_loc_ e rtr rtq (raw_base e rtr) sg) as [[lc|] s1]; [|discriminate]. destruct (getobj (fst lc) s1) as [[ob|] s2]; [|discriminate].
    destruct (negb (alive ob)); [unfold set_prem, mmod, mabort in H; discriminate|].
    destruct (plook (cells ob) (snd lc)) as [[|k0 cl lam cf]|]; try (unfold mabort in H; discriminate).
    destruct (match k0 with KR => true | _ => false end); [unfold mabort in H; discriminate|].
    destruct (getobj (fst cl) s2) as [[ob2|] s3]; [|discriminate].
    match type of H with context [match ?m s3 with _ => _ end] => destruct (m s3) as [[u9|] s4]; [|discriminate] end.
    unfold mget in H. cbv beta iota in H.
    match type of H with context [let (_, _) := ?m s4 in _] => destruct (m s4) as [[uv|] sv]; [|discriminate] end.
    destruct (bump_mng (fst cl) sv) as [[u2|] s5]; [|discriminate]. unfold freshM in H. cbv beta iota in H.
    eapply Tg; [exact Tv|exact H|left; reflexivity].
  - destruct (alook (ev e) v) as [y|] eqn:A; [left; intros u [<-|[]]; exact (K _ (key_alook _ _ _ A))|right; eauto].
Qed.

(* ---------- ends of objects ---------- *)
Lemma end_list : forall (l:list (nat*nat)) g tr e ds sg sg' O u, Wc g tr e ds sg O ->
  mfold (fun po (_:unit) => kill (snd po)) l tt sg = (Some u, sg') ->
  let ends := map (fun po => EEnd (oobj (snd po))) l in Wc (emit g ends) (tr ++ ends) e ds sg' O.
Proof.
  induction l as [|[a o] l IH]; intros g tr e ds sg sg' O u W H; cbn [mfold] in H.
  - unfold mret in H. injection H as _ <-. cbn [map]. rewrite app_nil_r. destruct W as [Wb Wg Wr_ Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull].
    constructor; auto.
  - unfold mbind in H. cbn [snd] in H. destruct (kill o sg) as [[[]|] s1] eqn:K; [|discriminate]. cbn [map snd].
    pose proof (end_object _ _ _ _ _ _ _ _ W K) as W1. pose proof (IH _ _ _ _ _ _ _ _ W1 H) as W2. cbn zeta in W2.
    rewrite emit_app, <- app_assoc in W2. exact W2.
Qed.
Lemma ty_ends : forall g (l:list (nat*nat)), TY g -> TY (emit g (map (fun po => EEnd (oobj (snd po))) l)).
Proof. intros g l T. apply ty_emit; [exact T|]. intros e I. apply in_map_iff in I as (p&<-&_). reflexivity. Qed.

(* ---------- the cells of ended bindings are emptied ---------- *)
Definition vends (L:list nat) : list event := map (fun c => EEnd (vobj c)) L.
Lemma good_endl : forall l tr, (forall e, In e l -> exists o, e = EEnd o) -> Good tr -> Good (tr ++ l).
Proof. induction l as [|a l IH]; intros tr H G; [rewrite app_nil_r; exact G|]. change (a :: l) with ([a] ++ l). rewrite app_assoc.
  apply IH; [intros e I; apply H; right; exact I|]. destruct (H a (or_introl eq_refl)) as [o ->]. apply good_snoc; [exact G| |discriminate]. cbn. intros x []. Qed.
Lemma rep_vends : forall L tr H, Good tr -> Rep tr H -> (forall h c, In h H -> In c L -> fst (fst h) <> vobj c) -> Good (tr ++ vends L) /\ Rep (tr ++ vends L) H.
Proof. induction L as [|c L IH]; intros tr H G R N; cbn [vends map]; [rewrite app_nil_r; auto|].
  change (EEnd (vobj c) :: map (fun c => EEnd (vobj c)) L) with ([EEnd (vobj c)] ++ vends L). rewrite app_assoc.
  destruct (end_rep tr (vobj c) H H G R) as [G' R']; [intros h I; split; [exact I|apply N; [exact I|left; reflexivity]]|].
  apply IH; auto. intros h c0 I J. apply N; [exact I|right; exact J]. Qed.
Lemma ty_vends : forall g L, TY g -> TY (emit g (vends L)).
Proof. intros g L T. apply ty_emit; [exact T|]. intros e I. apply in_map_iff in I as (c&<-&_). reflexivity. Qed.
Lemma ge_vends : forall g tr g1 L, GE g tr g1 -> GE g tr (emit g1 (vends L)).
Proof. intros g tr g1 L [(t&B&G) T]. split.
  - exists (t ++ vends L). rewrite app_assoc. split; [apply books_emit; exact B|]. apply good_endl; [|exact G].
    intros e I. apply in_map_iff in I as (c&<-&_). eauto.
  - intros Y. apply ty_vends. auto. Qed.
(* ---------- leaving a scope ---------- *)
Lemma gunbind_more : forall g v, rslot (gunbind g v) = rslot g /\ evs (gunbind g v) = evs g.
Proof. intros. unfold gunbind. destruct (rev (vstack g)); auto. Qed.
Lemma ty_gunbind : forall g v, TY g -> TY (gunbind g v).
Proof. intros g v T. unfold gunbind. destruct (rev (vstack g)); [exact T|]. revert T. apply ty_evs; reflexivity. Qed.
Lemma gfold_more : forall ents e g, TY g -> rslot (snd (fold_left gstep ents (e,g))) = rslot g /\ TY (snd (fold_left gstep ents (e,g))).
Proof.
  induction ents as [|d ents IH]; intros e g T; cbn [fold_left snd]; [auto|].
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  change (gstep (e,g) d) with (unbind e d, gunbind g3 (dn d)).
  assert (P : rslot g2 = rslot g /\ TY g2).
  { unfold g2. destruct (alook (eo e) (dn d)); [|auto]. split; [reflexivity|]. apply ty_emit; [exact T|]. intros x [<-|[]]. reflexivity. }
  assert (Q : rslot g3 = rslot g /\ TY g3).
  { destruct P as [P1 P2]. unfold g3. destruct (alook (vm g2) (dn d)); [|auto]. split; [exact P1|]. apply ty_emit; [exact P2|]. intros x [<-|[]]. reflexivity. }
  destruct Q as [Q1 Q2]. destruct (gunbind_more g3 (dn d)) as [U1 U2].
  destruct (IH (unbind e d) (gunbind g3 (dn d)) (ty_gunbind _ _ Q2)) as [A B]. split; [congruence|exact B].
Qed.
Lemma leave2 : forall I g tr e sg O g1 tr1 e1 sg1 ents olds e2 sg2,
  Wr g tr e sg O -> Frc I e g -> Wr g1 (tr ++ tr1) e1 sg1 O -> Ext g e g1 e1 ents olds -> grow g g1 ->
  kill_decl e1 (length (decl e)) sg1 = (Some e2, sg2) -> ert e1 = ert e ->
  Post2 I g tr e O (snapshot e2 sg2 (gkill e1 (length (decl e)) g1)) e2 sg2 /\ (TY g1 -> TY (gkill e1 (length (decl e)) g1)).
Proof.
  intros I g tr e sg O g1 tr1 e1 sg1 ents olds e2 sg2 [W S] F [W1 S1] [D V Lc Vm] Gr K Rt.
  pose proof (ert_kill_decl _ _ _ _ _ K) as Rt2.
  assert (Sk : skipn (length (decl e)) (decl e1) = ents). { rewrite D, skipn_app, Nat.sub_diag, skipn_all. reflexivity. }
  split; [|intros T; rewrite gkill_eq; exact (proj2 (gfold_more _ _ _ T))].
  rewrite kill_decl_eq, Sk in K. destruct (mfold kstep (rev ents) e1 sg1) as [[ef|] sf] eqn:M; [|discriminate]. injection K as <- <-.
  assert (Lb : length (decl e) <= length (vstack g1)). { rewrite V, app_length, (wk_len _ _ _ _ _ W). lia. }
  assert (Pre : firstn (length (decl e)) (vstack g1) = vstack g). { rewrite V, (wk_len _ _ _ _ _ W), firstn_app, Nat.sub_diag, firstn_all. cbn. apply app_nil_r. }
  unfold Wk in W1. rewrite D in W1.
  destruct (scope_exit ents (decl e) olds g1 (tr ++ tr1) e1 sg1 (hret e1 g1 ++ O) ef sf W1 Lb ltac:(rewrite Pre; exact V) ltac:(lia) M) as (g'&tr2&Fo&W2&Vm2&Vs2&Nv2&D2&R2).
  assert (Rg : rslot g' = rslot g1).
  { clear - Fo. revert Fo. generalize (rev ents). intros l. revert e1 g1. induction l as [|d l IH]; intros e1 g1 Fo; cbn [fold_left] in Fo.
    - injection Fo as _ <-. reflexivity.
    - set (g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end) in *.
      set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end) in *.
      change (gstep (e1,g1) d) with (unbind e1 d, gunbind g3 (dn d)) in Fo.
      rewrite (IH _ _ Fo), (proj1 (gunbind_more _ _)). unfold g3. destruct (alook (vm g2) (dn d)); unfold g2; destruct (alook (eo e1) (dn d)); reflexivity. }
  rewrite gkill_eq, Sk, Fo. cbn [snd].
  assert (Q : firstn (length (decl e)) (decl ef) = decl e). { rewrite D2, D, firstn_app, Nat.sub_diag, firstn_all. cbn. apply app_nil_r. }
  assert (Lq : leq (vm g') (vm g)) by (rewrite Vm2; exact Vm).
  assert (Vq : vstack g' = vstack g) by (rewrite Vs2; exact Pre).
  assert (Ob : forall c, In c (objs g') -> In c (objs g)).
  { intros c J. unfold objs in *. rewrite Vq in J. apply in_app_or in J. apply in_or_app. destruct J as [J|J]; [left|right; exact J].
    exact (leq_objs _ _ _ (w_vm _ _ _ _ _ _ W2) Lq J). }
  set (ee := mkEnv7 (ev ef) (eo ef) (firstn (length (decl e)) (decl ef)) (ewhy ef) (eti ef) (ert ef)).
  assert (Hr : hret ee (snapshot ee sf g') = hret e1 g1).
  { unfold hret. change (eret ee) with (eret ef). rewrite R2. change (rslot (snapshot ee sf g')) with (rslot g'). rewrite Rg. reflexivity. }
  destruct Gr as (Gr1&Gr2&Gr3).
  exists (tr1 ++ tr2), [], []. rewrite app_assoc. split.
  { split.
    - rewrite Hr. apply wk_snap. unfold Wk. cbn [decl ee]. rewrite Q. destruct W2 as [Wb Wg Wr_ Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull]. constructor; auto.
    - assert (N : nres ee = nres e) by (cbn [ert] in Rt2; unfold nres; change (ert ee) with (ert ef); rewrite Rt2, Rt; reflexivity). constructor.
      + change (rslot (snapshot ee sf g')) with (rslot g'). change (nv (snapshot ee sf g')) with (nv g'). rewrite Rg, Nv2, N.
        replace (nres e) with (nres e1) by (unfold nres; rewrite Rt; reflexivity). exact (rs_lt _ _ _ S1).
      + change (rslot (snapshot ee sf g')) with (rslot g'). change (objs (snapshot ee sf g')) with (objs g'). rewrite Rg, Gr1, N.
        intros c J I0. exact (rs_objs _ _ _ S c J (Ob _ I0)).
      + change (rslot (snapshot ee sf g')) with (rslot g'). rewrite Rg, Gr1, N. exact (rs_rest _ _ _ S).
      + change (eret ee) with (eret ef). rewrite R2, N. replace (nres e) with (nres e1) by (unfold nres; rewrite Rt; reflexivity). exact (rs_live _ _ _ S1). }
  split. { apply FrameWalk.ext_refl; [cbn [decl ee]; exact Q|exact Vq|exact Lq]. }
  split. { split; [change (rslot (snapshot ee sf g')) with (rslot g'); congruence|]. split; [change (nv (snapshot ee sf g')) with (nv g'); lia|].
    intros c J. left. exact (Ob _ J). }
  intros v t Tv Dc. change (vm (snapshot ee sf g')) with (vm g'). eapply leq_keys; [exact Lq|]. apply (F v t Tv).
  unfold in_decl in *. cbn [decl ee] in Dc. rewrite Q in Dc. exact Dc.
Qed.

(* ---------- the arguments of a call go into the slots of the parameters ---------- *)
Definition bound_to (M:list (nat*val)) (acc:list (nat*nat)) (X:list holding) : Prop :=
  NoDup (map fst M) /\ forall u v, In (u,v) M -> exists c, alook acc u = Some c /\ In (vplace c, v) X.
Definition slots (n0 n1:nat) (acc:list (nat*nat)) : Prop :=
  NoDup (map fst acc) /\ NoDup (map snd acc) /\ forall c, In c (map snd acc) -> n0 <= c < n1.
Lemma nodup_snd_aset : forall (l:list (nat*nat)) k c, NoDup (map snd l) -> ~ In c (map snd l) -> NoDup (map snd (aset l k c)).
Proof. induction l as [|[a y] r IH]; intros k c N F; cbn; [constructor; [intros []|constructor]|]. cbn in N, F. inversion N as [|? ? Na Nr]; subst.
  destruct (Nat.eqb a k); cbn; constructor; auto. intros J. apply in_snd_aset in J. destruct J as [->|J]; auto. Qed.
Lemma slots_add : forall n0 n acc k, slots n0 n acc -> n0 <= n -> slots n0 (S n) (aset acc k n).
Proof. intros n0 n acc k (A&B&C) L. split; [apply nodup_aset; exact A|]. split.
  - apply nodup_snd_aset; [exact B|]. intros J. apply C in J. lia.
  - intros c J. apply in_snd_aset in J. destruct J as [->|J]; [lia|]. apply C in J. lia. Qed.
Lemma bound_add : forall M acc X k v c, bound_to M acc X -> bound_to (aset M k v) (aset acc k c) (X ++ [(vplace c, v)]).
Proof. intros M acc X k v c (N&B). split; [apply nodup_aset; exact N|]. intros u w J.
  destruct (in_aset _ _ _ _ _ N J) as [[-> ->]|[Ne J']].
  - exists c. rewrite alook_aset, Nat.eqb_refl. split; [reflexivity|]. apply in_or_app. right. left. reflexivity.
  - destruct (B _ _ J') as (c'&A&I). exists c'. rewrite alook_aset. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence.
    split; [exact A|]. apply in_or_app. left. exact I. Qed.

Lemma targs_ok : forall args ps e g sg acc r sg1 tr R0 X M n0, length args = length ps ->
  RunKinds.rdargs args ps e sg = (Some r, sg1) -> books g tr -> Good tr -> Rep tr (h_frame e (vm g) ++ X ++ R0) ->
  separate e (vm g) (map fst (vm g)) R0 -> (forall v, In v (map fst (ev e)) -> In v (map fst (vm g))) ->
  (forall v, In v (map fst (vm g)) -> vc_ (vm g) v < n0) -> n0 <= nv g ->
  (forall h, In h X -> exists c, fst h = vplace c /\ n0 <= c < nv g) -> (forall h c, In h R0 -> n0 <= c -> fst h <> vplace c) ->
  slots n0 (nv g) acc -> bound_to M acc X ->
  exists g1 pm X' tr', targs args ps e g sg acc = (g1,pm) /\ books g1 (tr ++ tr') /\ Good (tr ++ tr') /\ (TY g -> TY g1)
    /\ Rep (tr ++ tr') (h_frame (snd r) (vm g) ++ X' ++ R0) /\ separate (snd r) (vm g) (map fst (vm g)) R0
    /\ vm g1 = vm g /\ vstack g1 = vstack g /\ rslot g1 = rslot g /\ nv g <= nv g1
    /\ (forall v, In v (map fst (ev (snd r))) -> In v (map fst (ev e))) /\ decl (snd r) = decl e /\ eret (snd r) = eret e /\ eo (snd r) = eo e
    /\ slots n0 (nv g1) pm /\ bound_to (bind_params (combine ps (fst r)) M) pm X' /\ objt sg1 = objt sg /\ ekeep tr tr'.
Proof.
  induction args as [|a args IH]; intros ps e g sg acc r sg1 tr R0 X M n0 Ln Rd B G R Sp Kv Old Le Xs Rn Sl Bd.
  - destruct ps; [|discriminate]. cbn [RunKinds.rdargs] in Rd. unfold mret in Rd. injection Rd as <- <-. exists g, acc, X, [].
    rewrite app_nil_r. cbn [targs fst snd combine bind_params fold_left]. repeat (split; [first [assumption|reflexivity|solve [auto]]|]). apply ek_nil.
  - destruct ps as [|p ps]; [discriminate|]. cbn [length] in Ln. injection Ln as Ln.
    cbn [RunKinds.rdargs hd_error option_map tl] in Rd. unfold mbind in Rd.
    destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] s1] eqn:Er; [|discriminate].
    destruct (RunKinds.rdargs args ps (snd xe) s1) as [[yr|] s2] eqn:Rr; [|discriminate]. unfold mret in Rd. injection Rd as <- <-.
    destruct (rdt_spec _ _ _ _ _ _ Er) as (x&Ex&Nd&Fx&Sx). pose proof (rdt_mem _ _ _ _ _ _ Er) as (Mo&_).
    destruct x as [|k l lam f]; [congruence|]. set (tk := tkind (Some (snd p))) in *. set (c := nv g) in *.
    assert (E1 : snd xe = env_moved e a k tk) by (rewrite Sx, isX_conv; reflexivity).
    assert (Ia : In a (map fst (vm g))) by (apply Kv; eapply key_alook; exact Ex).
    assert (SpX : separate e (vm g) (map fst (vm g)) (X ++ R0)).
    { destruct Sp as (N&Inj&Dis). split; [exact N|]. split; [exact Inj|]. intros h v I J. apply in_app_or in I. destruct I as [I|I]; [|apply Dis; assumption].
      destruct (Xs _ I) as (c'&Q&L). rewrite Q. unfold vp, vplace, vobj. intros E. injection E as E.
      assert (In v (map fst (vm g))) by (apply in_app_or in J; destruct J as [J|J]; auto). pose proof (Old _ H). lia. }
    assert (Npb : forall v, In v (keys e (map fst (vm g))) -> vp (vm g) v <> vplace c).
    { intros v J E. unfold vp, vplace, vobj in E. injection E as E.
      assert (In v (map fst (vm g))) by (apply in_app_or in J; destruct J as [J|J]; auto). pose proof (Old _ H). unfold c in E. lia. }
    destruct (move_out tr e (vm g) (map fst (vm g)) (X ++ R0) a k l lam f tk (vloc_ c) (vplace c) G R SpX Ia Ex (runs_var _ _) Npb) as [G1 R1].
    set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)).
    set (evs_ := move_ev (vloc_ (vc_ (vm g) a)) (vloc_ c) k tk) in *.
    assert (Mv : mv_var e g a (vloc_ c) tk = evs_) by (unfold mv_var, vkd; rewrite Ex; reflexivity).
    set (g2 := emit g1 evs_).
    assert (B1 : books g1 tr) by exact B.
    assert (B2 : books g2 (tr ++ evs_)) by (apply books_emit; exact B1).
    assert (K1 : forall v, In v (map fst (ev (snd xe))) -> In v (map fst (ev e))).
    { intros v J. rewrite E1 in J. unfold env_moved in J. destruct (is_transfer k tk); [|exact J]. cbn [env_set ev] in J.
      apply keys_aset_in in J. destruct J as [->|J]; [eapply key_alook; exact Ex|exact J]. }
    assert (R2 : Rep (tr ++ evs_) (h_frame (snd xe) (vm g2) ++ (X ++ [(vplace c, conv tk (VRef k l lam f))]) ++ R0)).
    { apply R1. intros h I. change (vm g2) with (vm g) in I. rewrite <- E1. apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]; [apply in_app_or in I; destruct I as [I|I]|]].
      - right. split; [apply in_or_app; left; exact I|]. apply in_frame in I. destruct I as (u&y&J&->). cbn [fst]. apply Npb. apply in_or_app. left.
        apply Kv, K1. apply in_map_iff. exists (u,y). auto.
      - right. split; [apply in_or_app; right; apply in_or_app; left; exact I|]. destruct (Xs _ I) as (c'&Q&L). rewrite Q. unfold vplace, vobj, c. intros E. injection E as E. lia.
      - destruct I as [<-|[]]. left. reflexivity.
      - right. split; [apply in_or_app; right; apply in_or_app; right; exact I|]. apply Rn; [exact I|unfold c; lia]. }
    assert (Sp2 : separate (snd xe) (vm g) (map fst (vm g)) R0).
    { rewrite E1. unfold env_moved. destruct (is_transfer k tk); [apply sep_set; assumption|assumption]. }
    destruct (IH ps (snd xe) g2 s1 (aset acc (fst p) c) yr s2 (tr ++ evs_) R0 (X ++ [(vplace c, conv tk (VRef k l lam f))])
                 (aset M (fst p) (fst xe)) n0 Ln Rr B2 G1) as (g3&pm&X'&tr'&Tg&B3&G3&Ty3&R3&Sp3&V3&Vs3&Rs3&Nv3&K3&D3&Er3&Eo3&Sl3&Bd3&Ob3&Ek3).
    + exact R2.
    + exact Sp2.
    + intros v J. change (vm g2) with (vm g). apply Kv, K1, J.
    + exact Old.
    + change (nv g2) with (S (nv g)). lia.
    + intros h I. change (nv g2) with (S (nv g)). apply in_app_or in I. destruct I as [I|I].
      * destruct (Xs _ I) as (c'&Q&L). exists c'. split; [exact Q|lia].
      * destruct I as [<-|[]]. exists c. split; [reflexivity|]. unfold c. lia.
    + exact Rn.
    + change (nv g2) with (S (nv g)). apply slots_add; assumption.
    + rewrite Fx. apply bound_add. exact Bd.
    + exists g3, pm, X', (evs_ ++ tr'). rewrite app_assoc.
      assert (T : targs (a::args) (p::ps) e g sg acc = targs args ps (snd xe) g2 s1 (aset acc (fst p) c)).
      { cbn [targs]. unfold gfresh. cbv zeta. fold tk. fold c. rewrite Er. fold g1. fold g1 in Mv |- *. rewrite Mv. reflexivity. }
      split; [rewrite T; exact Tg|]. split; [exact B3|]. split; [exact G3|]. split.
      { intros Ty. apply Ty3. unfold g2. rewrite <- Mv.
        apply (ty_mv_var g1 tr e a (vloc_ c) tk (vplace c) [] (h_frame e (vm g) ++ X ++ R0) B1 (ty_evs g g1 eq_refl eq_refl eq_refl eq_refl eq_refl Ty) R); try reflexivity; try apply hd_nil.
        all: try (apply vlw_names; reflexivity). all: try (left; reflexivity). all: try (intros _; reflexivity).
        intros y A N. change (vm g1) with (vm g). apply held_var. exact A. }
      cbn [fst snd]. split; [exact R3|]. split; [exact Sp3|]. split; [exact V3|]. split; [exact Vs3|]. split; [exact Rs3|].
      split; [change (nv g2) with (S (nv g)) in Nv3; lia|]. split; [auto|]. split; [rewrite D3, E1; unfold env_moved; destruct (is_transfer k tk); reflexivity|].
      split; [rewrite Er3, E1; unfold env_moved; destruct (is_transfer k tk); reflexivity|].
      split; [rewrite Eo3, E1; unfold env_moved; destruct (is_transfer k tk); reflexivity|].
      split; [exact Sl3|]. split; [exact Bd3|]. split; [congruence|]. apply ek_app; [|exact Ek3]. unfold evs_. eapply ek_move; [apply runs_var|apply vplace_odd].
Qed.

(* ---------- the walk ---------- *)
Definition facts (P:prog) : Prop := forall n h, find_fn P n = Some h -> disj (infer P h).
(** where the run has got to, ended objects are in order; where it stopped on one, its trace holds the dereference *)
Definition DA (H:list nat) (g':ghost) (r:option env) (sg':Sem.st) : Prop :=
  match r with Some e' => Alv (rev (evs g')) sg' e' H | None => dang sg' = true -> DT (rev (evs g')) end.
Definition Walks (P:prog) (fu:nat) (s:stmt) : Prop :=
  forall Ot I rt e g sg r sg' g' tr O H, texec P fu s e g sg = ((r,sg'),g') -> body_ok P I rt s -> TyE Ot I rt e -> TyH Ot sg -> disj I ->
  Wr g tr e sg O -> Frc I e g -> Alv tr sg e H -> GE g tr g' /\ (forall e', r = Some e' -> Post2 I g tr e O g' e' sg') /\ DA H g' r sg'.
Lemma wr_trace : forall g tr e sg O, Wr g tr e sg O -> rev (evs g) = tr.
Proof. intros g tr e sg O W. destruct (wr_books _ _ _ _ _ W) as [(E&_) _]. exact E. Qed.

Lemma fr_of_wr : forall g tr e sg O, Wr g tr e sg O -> Fr g tr e sg (h_hidden (decl e) (vstack g) ++ hret e g ++ O) (map fst (vm g)).
Proof. intros g tr e sg O (W&_). exact (wc_fr _ _ _ _ _ W). Qed.
Lemma wk_after : forall g tr e sg R g' tr' e' sg', Wk g tr e sg R -> Fr g' (tr ++ tr') e' sg' (h_hidden (decl e) (vstack g) ++ R) (map fst (vm g)) ->
  gsame g g' -> decl e' = decl e -> (forall v, In v (map fst (ev e')) -> In v (map fst (vm g))) -> Wk g' (tr ++ tr') e' sg' R.
Proof.
  intros g tr e sg R g' tr' e' sg' W F (Gv&Gs&Gn) D K. destruct F as [fr_books0 fr_good0 fr_rep0 fr_unused0 fr_sep0 fr_old0 fr_heap0 fr_rest0].
  destruct W as [w_books0 w_good0 w_rep0 w_heap0 w_al0 w_keys0 w_ev0 w_vm0 w_objs0 w_lt0 w_pos0 w_rest0 w_full0]. unfold Wk. rewrite D.
  assert (Ob : objs g' = objs g) by (unfold objs; rewrite Gv, Gs; reflexivity).
  constructor; auto.
  - eapply rep_incl; [exact fr_rep0|]. intros h I. unfold Hall. rewrite Gs in I. rewrite !in_app_iff in *. tauto.
  - rewrite Gs. exact w_al0.
  - intros v I. rewrite Gv. exact (K _ I).
  - exact (proj1 fr_sep0).
  - rewrite Gv. exact w_vm0.
  - rewrite Ob. exact w_objs0.
  - intros c I. rewrite Ob in I. pose proof (w_lt0 c I). lia.
  - lia.
  - intros h I. destruct (w_rest0 _ I) as (c&Q&L&N). exists c. rewrite Ob. split; [exact Q|]. split; [lia|exact N].
Qed.
(** a statement that changes neither the bindings nor the declarations *)
Lemma post_flat : forall I g tr e sg O g' tr' e' sg', Wr g tr e sg O -> Frc I e g ->
  Fr g' (tr ++ tr') e' sg' (h_hidden (decl e) (vstack g) ++ hret e g ++ O) (map fst (vm g)) ->
  gsame g g' -> rslot g' = rslot g -> decl e' = decl e -> eret e' = eret e -> ert e' = ert e -> (forall v, In v (map fst (ev e')) -> In v (map fst (vm g))) ->
  Post2 I g tr e O g' e' sg'.
Proof.
  intros I g tr e sg O g' tr' e' sg' [W S] F Fr_ Gs Rg D Er Rt K. pose proof (wk_after _ _ _ _ _ _ _ _ _ W Fr_ Gs D K) as W'.
  destruct Gs as (Gv&Gst&Gn).
  assert (Ob : objs g' = objs g) by (unfold objs; rewrite Gv, Gst; reflexivity).
  assert (Hr : hret e' g' = hret e g) by (unfold hret; rewrite Er, Rg; reflexivity).
  exists tr', [], []. split.
  { split; [rewrite Hr; exact W'|]. apply (rs_keep g g' e e' O S Rg Rt Er Gn). intros c J. left. rewrite Ob in J. exact J. }
  split. { apply FrameWalk.ext_refl; [exact D|exact Gst|intros v; rewrite Gv; reflexivity]. }
  split. { split; [exact Rg|]. split; [exact Gn|]. intros c J. left. rewrite Ob in J. exact J. }
  intros v t Tv Dc. rewrite Gv. apply (F v t Tv). unfold in_decl in *. rewrite D in Dc. exact Dc.
Qed.
Lemma post_snap : forall I g tr e O g' e' sg' e1 s1, Post2 I g tr e O g' e' sg' -> Post2 I g tr e O (snapshot e1 s1 g') e' sg'.
Proof. intros I g tr e O g' e' sg' e1 s1 (tr'&a&b&[W S]&X&Gr&F). exists tr', a, b. split.
  { split; [apply wk_snap; exact W|]. destruct S. constructor; auto. }
  split; [destruct X; constructor; auto|]. split; [exact Gr|exact F]. Qed.

(** an exit, or the end of a block with a label: what is held stays, or a result is held no more *)
Lemma wr_why : forall g tr e sg O w, (forall vs, w = Some (WRet vs) -> eret e = Some vs) -> Wr g tr e sg O ->
  Wr g tr (mkEnv7 (ev e) (eo e) (decl e) w (eti e) (ert e)) sg O.
Proof. intros g tr e sg O w Hw [W S]. set (e2 := mkEnv7 (ev e) (eo e) (decl e) w (eti e) (ert e)).
  assert (Q : forall ys, eret e2 = Some ys -> eret e = Some ys) by (intros ys E; unfold eret in E; cbn [e2 ewhy] in E; destruct w as [[vs|k]|]; try discriminate E; injection E as ->; auto).
  assert (I : forall h, In h (hret e2 g) -> In h (hret e g)).
  { intros h J. unfold hret in *. destruct (eret e2) as [ys|]; [|destruct J]. rewrite (Q ys eq_refl). exact J. }
  assert (Inc : forall A B h, In h (A ++ B ++ hret e2 g ++ O) -> In h (A ++ B ++ hret e g ++ O)).
  { intros A B h J. rewrite !in_app_iff in *. destruct J as [J|[J|[J|J]]]; auto. }
  split.
  - destruct W as [Wb Wg Wr_ Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull]. constructor; try assumption.
    + eapply rep_incl; [exact Wr_|]. intros h J. rewrite !in_app_iff in *. cbn [e2 decl ev] in J. intuition auto.
    + intros h J. apply Wrest. rewrite in_app_iff in *. intuition auto.
  - destruct S as [L Ob Rt Lv]. constructor; try assumption. intros xs E. exact (Lv xs (Q xs E)). Qed.
Lemma post_why : forall I g tr e O g' e' sg' w, (forall vs, w = Some (WRet vs) -> eret e' = Some vs) -> Post2 I g tr e O g' e' sg' ->
  Post2 I g tr e O g' (mkEnv7 (ev e') (eo e') (decl e') w (eti e') (ert e')) sg'.
Proof. intros I g tr e O g' e' sg' w Hw (tr1&a&b&W&X&Gr&F). exists tr1, a, b. split; [exact (wr_why _ _ _ _ _ _ Hw W)|].
  split; [destruct X; constructor; assumption|]. split; [exact Gr|exact F]. Qed.

Lemma alv_ext : forall tr l s e H, Alv tr s e H -> Alv (tr ++ l) s e H.
Proof. intros tr l s e H [A N]. split; [exact (al_Rl _ l _ _ _ A (Rl_refl s))|exact N]. Qed.
Lemma da_vends : forall H g1 L e1 s1, DA H g1 (Some e1) s1 -> DA H (emit g1 (vends L)) (Some e1) s1.
Proof. intros H g1 L e1 s1 D. cbn [DA] in D |- *. cbn [emit evs]. rewrite rev_app_distr, rev_involutive. apply alv_ext. exact D. Qed.
Lemma post_vends : forall I g tr e O g1 e1 s1 L, Post2 I g tr e O g1 e1 s1 ->
  (forall c, In c L -> ~ In c (objs g1) /\ (forall h, In h (hret e1 g1 ++ O) -> fst h <> vplace c)) ->
  Post2 I g tr e O (emit g1 (vends L)) e1 s1.
Proof.
  intros I g tr e O g1 e1 s1 L (tr'&a&b&[W S]&X&Gr&F) N. exists (tr' ++ vends L), a, b. split.
  { split.
    - rewrite app_assoc. change (hret e1 (emit g1 (vends L))) with (hret e1 g1). exact (var_ends _ _ _ _ _ _ _ W N).
    - destruct S. constructor; assumption. }
  split; [destruct X; constructor; auto|]. split; [exact Gr|exact F].
Qed.

Lemma walk_leaf : forall P, prog_ok P -> forall f x, leaf x = true -> Walks P (S f) x.
Proof.
  intros P Po f x Lf Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av.
  destruct (Bo x (st_self x)) as (Wx&Dx).
  assert (A : texec P (S f) x e g sg = match exec_s P (S f) x e sg with
                  | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom x e g sg e1 sg1)))
                  | (None, sg1) => ((None, sg1), tstuck x e g sg) end) by (destruct x; try discriminate Lf; reflexivity).
  rewrite A in H. clear A. destruct (wr_books _ _ _ _ _ Wr0) as [B G]. pose proof (fr_of_wr _ _ _ _ _ Wr0) as Fr0.
  pose proof Wr0 as [W0 S0].
  assert (Lv : lives e sg).
  { pose proof (proj1 Av) as A_. unfold lives, aliveat. split; [|split].
    - intros v0 o0 E0 ob A0. destruct (alive ob) eqn:Al_; [reflexivity|]. exfalso. destruct (al_dead _ _ _ A_ _ _ A0 Al_) as (_ & Ni & _). apply Ni.
      apply in_or_app. left. unfold eids. apply in_or_app. left. apply in_map_iff. exists (v0,o0). split; [reflexivity|apply alook_some_in; exact E0].
    - intros o0 Lt ob A0. destruct (alive ob) eqn:Al_; [reflexivity|]. exfalso. destruct (al_dead _ _ _ A_ _ _ A0 Al_) as (_ & _ & Gt). lia.
    - intros ob A0. destruct (alive ob) eqn:Al_; [reflexivity|]. exfalso. destruct (al_dead _ _ _ A_ _ _ A0 Al_) as (_ & _ & Gt). pose proof (al_gid _ _ _ A_). lia. }
  assert (Hn : forall o ob, In (o,ob) (objt sg) -> o <= nid sg).
  { intros o ob J. destruct (alook_key_ (objt sg) o (in_map fst _ _ J)) as (ob' & A'). exact (al_heap _ _ _ (proj1 Av) _ _ A'). }
  destruct (exec_s P (S f) x e sg) as [[e1|] s1] eqn:X; injection H as <- <- <-.
  2:{ split; [|split; [discriminate|cbn [DA]; intros D1; rewrite <- (wr_trace _ _ _ _ _ Wr0) in Av;
        exact (stuck_dt P f x Ot I rt e g sg s1 (rev (evs g)) _ _ (eids e (decl e) ++ Hh) Lf Wx E ltac:(rewrite (wr_trace _ _ _ _ _ Wr0); exact Fr0) (proj1 Av)
          ltac:(intros v0 o0 A0; apply in_or_app; left; unfold eids; apply in_or_app; left; apply in_map_iff; exists (v0,o0); split; [reflexivity|apply alook_some_in; exact A0]) X D1)]].
      split; [apply good_tstuck; assumption|]. intros Ty.
      apply (tstuck_typed P x Ot I rt e g sg tr _ Wx E Hp (fr_books _ _ _ _ _ _ Fr0) (fr_good _ _ _ _ _ _ Fr0) (fr_rep _ _ _ _ _ _ Fr0)
        (fr_unused _ _ _ _ _ _ Fr0) (fr_vars _ _ _ _ _ _ Fr0) (fr_cells g e sg sg _ eq_refl) Ty). }
  assert (Post : Post2 I g tr e O (atom x e g sg e1 s1) e1 s1).
  { assert (Flat : forall ts, targets x = Some ts -> Post2 I g tr e O (atom x e g sg e1 s1) e1 s1).
    { intros ts T.
      destruct (targets_in P f x Ot I rt e g sg e1 s1 ts Wx E Dj F (w_keys _ _ _ _ _ _ W0) T X) as [Sub|(v&->&N)].
      - destruct (atom_step P f x ts e e1 g sg s1 tr _ _ T Sub Fr0 X Hn Lv ltac:(intros v pl r9 s9 ob k l lam f9 -> Rs Ob Pl Tr; exact (load_by_name P Ot I rt e v pl sg r9 s9 ob k l lam f9 Wx E Hp Rs Ob Pl Tr))) as (tr'&Fr1).
        destruct (exec_env _ _ _ _ _ _ _ _ T X) as (D&Re&K).
        apply (post_flat I g tr e sg O _ tr' e1 s1 Wr0 F Fr1 (gs_atom _ _ _ _ _ _ _ T) (rs_atom _ _ _ _ _ _ Lf) D Re (ert_exec _ _ _ _ _ _ _ X)).
        intros v J. destruct (K _ J) as [J'|J']; [exact (Sub _ J')|exact (w_keys _ _ _ _ _ _ W0 _ J')].
      - cbn [exec_s] in X. rewrite N in X. unfold mret in X. injection X as <- <-. cbn [atom]. rewrite N.
        apply (post_flat I g tr e sg O g [] e sg Wr0 F); try reflexivity; [rewrite app_nil_r; exact Fr0|apply gs_refl|].
        exact (w_keys _ _ _ _ _ _ W0). }
    destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k rr|md pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
      try discriminate Lf; cbn [wf_stmt] in Wx; try discriminate Wx; try (eapply Flat; reflexivity).
    - (* SObj *)
      cbn [exec_s] in X. unfold mbind in X. destruct (mkobj true t sg) as [[i|] s2] eqn:M; [|discriminate]. unfold mret in X. injection X as <- <-.
      destruct (walk_SObj g tr e sg s2 (hret e g ++ O) v t i W0 M Hn) as (W'&Nv&Vm&Vs).
      exists [], [hidden_of e v], [alook (vm g) v]. rewrite app_nil_r.
      assert (Ob : forall c, In c (objs (atom (SObj v t) e g sg (decl_obj e v i t) s2)) -> In c (objs g)).
      { intros c J. unfold objs in *. rewrite Vm, Vs, somes_app in J. rewrite !in_app_iff in *. destruct J as [J|[J|J]].
        - left. apply in_map_iff in J. destruct J as ([u y]&Q&J). cbn in Q. subst y. apply In_adel in J. apply in_map_iff. exists (u,c). auto.
        - right. exact J.
        - destruct (alook (vm g) v) as [c0|] eqn:A0; [|destruct J]. cbn in J. destruct J as [<-|[]]. left.
          apply alook_some_in in A0. apply in_map_iff. exists (v,c0). auto. }
      split.
      { split; [exact W'|]. apply (rs_keep g _ e (decl_obj e v i t) O S0 (rs_atom (SObj v t) e g sg (decl_obj e v i t) s2 Lf) eq_refl eq_refl Nv). intros c J. left. exact (Ob _ J). }
      split.
      { constructor; [reflexivity|exact Vs|reflexivity|]. intros u. cbn [undo combine fold_right fst snd hidden_of dn].
        match goal with |- alook (restore ?m _ _) _ = _ => replace m with (adel (vm g) v) by (symmetry; exact Vm) end.
        pose proof (w_vm _ _ _ _ _ _ W0) as N. destruct (alook (vm g) v) as [c|] eqn:A0; cbn [restore].
        - rewrite alook_aset, alook_adel by exact N. destruct (Nat.eqb v u) eqn:Q; [apply Nat.eqb_eq in Q; subst; congruence|reflexivity].
        - rewrite alook_adel by (apply nodup_adel; exact N). rewrite alook_adel by exact N. destruct (Nat.eqb v u) eqn:Q; [apply Nat.eqb_eq in Q; subst; congruence|reflexivity]. }
      split. { split; [reflexivity|]. split; [exact Nv|]. intros c J. left. exact (Ob _ J). }
      intros u tu Tu Dc. rewrite Vm. unfold in_decl in Dc. cbn [decl_obj decl] in Dc. rewrite existsb_app in Dc. cbn in Dc. rewrite orb_false_r in Dc.
      assert (Ne : u <> v). { intros ->. cbn [decl_ok] in Dx. destruct Dx as (_&_&Q). congruence. }
      apply orb_true_iff in Dc as [Dc|Dc]; [|apply Nat.eqb_eq in Dc; congruence].
      destruct (alook_key _ _ (F _ _ Tu Dc)) as [c A0]. eapply key_alook. rewrite alook_adel by exact (w_vm _ _ _ _ _ _ W0).
      rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. exact A0.
    - (* SGld *)
      destruct (asg_some _ _ Wx) as (a&b&Qa&Tv&_). injection Qa as <-.
      assert (NX : forall k l lam fm, kx k = true -> cellv sg (gid sg, []) <> Some (VRef k l lam fm)).
      { intros k l lam fm Kx C. assert (At : at_ty Ot (gid sg, []) global_ty).
        { exists global_ty, global_ty. split; [exact (th_gid Hp)|]. split; [reflexivity|left; reflexivity]. }
        destruct (cell_typed Ot sg (gid sg, []) k l lam fm sN KM Hp At C) as [Q _]. subst k. discriminate Kx. }
      pose proof X as X'. cbn [exec_s] in X'. unfold mbind, mget, getobj in X'.
      destruct (alook (objt sg) (gid sg)) as [ob|] eqn:Ob_; [|discriminate]. destruct (negb (alive ob)); [unfold deadderef in X'; discriminate|].
      destruct (plook (cells ob) []) as [[|k l lam fm]|] eqn:Pl; try (unfold mabort in X'; discriminate).
      destruct (define_spec _ _ _ _ _ _ X') as [Qe Qs]. pose proof (define_force _ _ _ _ _ _ X') as Fc.
      assert (Iv : In v (map fst (vm g))) by (exact (force_in _ _ _ _ _ _ _ E Dj F (w_keys _ _ _ _ _ _ W0) Tv Fc)).
      destruct (step_SGld P f v e e1 g sg s1 tr _ _ Fr0 Iv NX X) as (tr'&Fr1).
      assert (Gs : gsame g (atom (SGld v) e g sg e1 s1)).
      { cbn [atom]. destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. pose proof (gs_tload _ _ _ _ Tl) as G1.
        destruct (cellv sg (gid sg, [])) as [[|]|]; first [exact G1|eapply gs_trans; [exact G1|apply gs_ld]]. }
      apply (post_flat I g tr e sg O _ tr' e1 s1 Wr0 F Fr1 Gs (rs_atom _ _ _ _ _ _ Lf)); [rewrite Qe; reflexivity|rewrite Qe; reflexivity|rewrite Qe; reflexivity|].
      intros u J. rewrite Qe in J. cbn [env_set ev] in J. apply keys_aset_in in J. destruct J as [->|J]; [exact Iv|exact (w_keys _ _ _ _ _ _ W0 _ J)].
    - (* SRet *)
      cbn [exec_s] in X. unfold mbind at 1 in X. destruct (rdrets e 0 vs sg) as [[ye|] s2] eqn:Er; [|discriminate].
      unfold mret in X. injection X as <- <-. destruct ye as [xs en]. cbn [atom fst snd].
      apply andb_prop in Wx as [Ln _]. apply Nat.eqb_eq in Ln.
      assert (Nr : length vs <= nres e) by (unfold nres; rewrite (te_ert E); lia).
      set (Y := h_cells sg ++ h_hidden (decl e) (vstack g) ++ O).
      assert (Sp : separate e (vm g) (map fst (vm g)) Y).
      { destruct (sep_cells _ _ _ _ sg (fr_sep _ _ _ _ _ _ Fr0)) as (N&Inj&Dis). split; [exact N|]. split; [exact Inj|]. intros h v J J2. apply (Dis h v); [|exact J2].
        unfold Y in J. rewrite !in_app_iff in *. tauto. }
      assert (Slots : forall j, j < length vs -> rslot g <= rslot g + j < rslot g + nres e) by (intros j L; lia).
      destruct (@rets_walk _ (map fst (vm g)) (rslot g) vs 0 e g sg tr Y en xs s2) as (l & Ev & G1 & R1 & _ & Sp1 & D1 & Eo1 & K1 & Nd1 & Ek1 & Ob1 & Ln1); try assumption; try reflexivity.
      { eapply rep_incl; [exact (fr_rep _ _ _ _ _ _ Fr0)|]. intros h J. unfold Hall, Y in *. rewrite !in_app_iff in *. tauto. }
      { exact (w_keys _ _ _ _ _ _ W0). }
      { intros h j J Lj. unfold Y in J. apply in_app_or in J. destruct J as [J|J]; [|apply in_app_or in J; destruct J as [J|J]].
        - apply in_cells in J. destruct J as (o&ob&ky&y&_&_&_&->). cbn [fst]. intros Q. symmetry in Q. exact (var_cell (vm g) 0 (o,ky) ltac:(exfalso; unfold rplace, vplace, eloc, oobj, vobj in Q; injection Q as Q _; lia)).
        - destruct (in_hidden _ _ _ (w_al _ _ _ _ _ _ W0) J) as (d&c&y&_&Sc&_&->). cbn [fst]. intros Q. unfold rplace, vplace, vobj in Q. injection Q as Q.
          apply (rs_objs _ _ _ S0 c ltac:(pose proof (Slots j (proj2 Lj)); lia)). unfold objs. apply in_or_app. right. apply in_somes. exact Sc.
        - exact (rs_rest _ _ _ S0 _ _ J (Slots j (proj2 Lj))). }
      { intros v j Iv Lj Q. apply (rs_objs _ _ _ S0 _ (Slots j (proj2 Lj))). unfold objs. apply in_or_app. left. rewrite <- Q. apply vc_in, Iv. }
      rewrite Ev. set (e2 := mkEnv7 (ev en) (eo en) (decl en) (Some (WRet xs)) (eti en) (ert en)). set (g2 := emit g l).
      pose proof (ert_rdrets _ _ _ _ _ _ Er) as Rte. cbn [snd] in Rte.
      assert (Hr : hret e2 g2 = hres (rslot g) 0 xs) by reflexivity.
      assert (Slx : forall j, j < length xs -> rslot g <= rslot g + j < rslot g + nres e) by (intros j L; apply Slots; lia).
      assert (W2 : Wk g2 (tr ++ l) e2 s2 (hret e2 g2 ++ O)).
      { rewrite Hr. unfold Wk. cbn [decl e2]. rewrite D1.
        pose proof W0 as [Wb Wg Wr_ Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull]. constructor; try assumption.
        - apply books_emit. exact Wb.
        - eapply rep_incl; [exact R1|]. intros h J. unfold Y. cbn [emit vm vstack g2] in J. rewrite (cells_same _ _ Ob1) in J. rewrite !in_app_iff in *. tauto.
        - eapply heap_same; eauto.
        - exact (proj1 Sp1).
        - intros h J. apply in_app_or in J. destruct J as [J|J]; [|apply Wrest; apply in_or_app; right; exact J].
          apply in_hres in J. destruct J as (j & Lj & Q). exists (rslot g + j). split; [exact Q|]. pose proof (Slx j (proj2 Lj)) as S3. split.
          + pose proof (rs_lt _ _ _ S0). change (nv g2) with (nv g). lia.
          + exact (rs_objs _ _ _ S0 _ S3).
        - apply fc_same with sg; [exact Wfull|exact Ek1|exact Ob1]. }
      exists l, [], []. split.
      { split; [exact W2|]. assert (N2 : nres e2 = nres e) by (unfold nres; cbn [ert e2]; rewrite Rte; reflexivity). constructor; rewrite ?N2.
        - exact (rs_lt _ _ _ S0).
        - exact (rs_objs _ _ _ S0).
        - exact (rs_rest _ _ _ S0).
        - cbn [eret ewhy e2]. intros ys J. injection J as <-. split; [exact Nd1|lia]. }
      split. { apply FrameWalk.ext_refl; [cbn [decl e2]; exact D1|reflexivity|intros u; reflexivity]. }
      split. { split; [reflexivity|]. split; [apply Nat.le_refl|]. intros c J. left. exact J. }
      intros u tu Tu Dc. apply (F u tu Tu). unfold in_decl in *. cbn [decl e2] in Dc. rewrite D1 in Dc. exact Dc.
    - (* SDecl *)
      cbn [exec_s] in X. unfold mret in X. injection X as <- <-.
      destruct (walk_SDecl g tr e sg (hret e g ++ O) v t W0) as (W'&Nv&Vm&Vs).
      exists [], [hidden_of e v], [alook (vm g) v]. rewrite app_nil_r.
      assert (Ob : forall c, In c (objs (atom (SDecl v t) e g sg (decl_var e v t) sg)) -> In c (objs g) \/ c = nv g).
      { intros c J. unfold objs in *. rewrite Vm, Vs, somes_app in J. rewrite !in_app_iff in *. destruct J as [J|[J|J]].
        - apply in_snd_aset in J. destruct J as [->|J]; auto.
        - left. right. exact J.
        - destruct (alook (vm g) v) as [c0|] eqn:A0; [|destruct J]. cbn in J. destruct J as [<-|[]]. left. left.
          apply alook_some_in in A0. apply in_map_iff. exists (v,c0). auto. }
      split.
      { split; [exact W'|]. apply (rs_keep g _ e (decl_var e v t) O S0 (rs_atom (SDecl v t) e g sg (decl_var e v t) sg Lf) eq_refl eq_refl Nv).
        intros c J. destruct (Ob _ J) as [J'|J']; [left; exact J'|right; lia]. }
      split.
      { constructor; [reflexivity|exact Vs|reflexivity|]. intros u. cbn [undo combine fold_right fst snd hidden_of dn].
        match goal with |- alook (restore ?m _ _) _ = _ => replace m with (aset (vm g) v (nv g)) by (symmetry; exact Vm) end.
        pose proof (w_vm _ _ _ _ _ _ W0) as N. destruct (alook (vm g) v) as [c|] eqn:A0; cbn [restore].
        - rewrite !alook_aset. destruct (Nat.eqb v u) eqn:Q; [apply Nat.eqb_eq in Q; subst; congruence|reflexivity].
        - rewrite alook_adel by (apply nodup_aset; exact N). rewrite alook_aset. destruct (Nat.eqb v u) eqn:Q; [apply Nat.eqb_eq in Q; subst; congruence|reflexivity]. }
      split. { split; [reflexivity|]. split; [exact Nv|]. intros c J. destruct (Ob _ J) as [J'|J']; [left; exact J'|right; lia]. }
      intros u tu Tu Dc. rewrite Vm. apply keys_aset_in. unfold in_decl in Dc. cbn [decl_var decl] in Dc. rewrite existsb_app in Dc. cbn in Dc. rewrite orb_false_r in Dc.
      apply orb_true_iff in Dc as [Dc|Dc]; [right; exact (F _ _ Tu Dc)|apply Nat.eqb_eq in Dc; left; congruence].
    - (* SExit *)
      cbn [exec_s] in X. destruct (Nat.eqb _ never_lab); [discriminate X|]. unfold mret in X. injection X as <- <-. cbn [atom].
      apply post_why; [discriminate|]. exists [], [], []. rewrite app_nil_r. split; [exact Wr0|].
      split; [apply FrameWalk.ext_refl; try reflexivity; intros v; reflexivity|]. split; [apply grow_refl|exact F]. }
  set (g1 := atom x e g sg e1 s1) in *.
  assert (DAa : DA Hh g1 (Some e1) s1).
  { cbn [DA]. destruct Post as (t'&?&?&Wq&_). change (rev (evs (snapshot e1 s1 (atom x e g sg e1 s1)))) with (rev (evs (atom x e g sg e1 s1))).
      rewrite (wr_trace _ _ _ _ _ Wq).
      pose proof (leaf_Rl P f x e sg e1 s1 Lf X) as Rl1. destruct Av as [A N].
      pose proof (al_Rl _ t' _ _ _ A Rl1) as A1.
      destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k rr|md pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
        try discriminate Lf; cbn [wf_stmt] in Wx; try discriminate Wx;
        try (match type of X with exec_s _ _ ?x0 _ _ = _ =>
             destruct (leaf_env P f x0 Ot I rt e sg e1 s1 Lf ltac:(exact (proj1 (Bo _ (st_self _)))) ltac:(intros; discriminate) ltac:(intros; discriminate) E X) as [Eo Dc] end;
             split; [unfold eids; rewrite Eo, Dc; exact A1|rewrite Eo; exact N]).
      - (* SObj *)
        cbn [exec_s] in X. unfold mbind in X. destruct (mkobj true t sg) as [[i|] s2] eqn:M; [|discriminate]. unfold mret in X. injection X as <- <-.
        assert (Qi : i = S (nid sg) /\ nid s2 = S (nid sg) /\ litid s2 = litid sg /\ objt s2 = aset (objt sg) (S (nid sg)) (mkObj true [] 0 true [])).
        { unfold mkobj in M. injection M as <- <-. auto. }
        destruct Qi as (Qi&Qn&Ql&Qo). split; [|cbn [decl_obj eo]; apply nodup_aset; exact N].
        assert (Lt : litid s2 < i <= nid s2) by (pose proof (al_lit _ _ _ A); lia).
        assert (Ni : ~ In i (eids e (decl e) ++ Hh)) by (intros J; apply (al_ids _ _ _ A) in J; lia).
        assert (Ai : forall ob, alook (objt s2) i = Some ob -> alive ob = true).
        { intros ob Q. rewrite Qo, Qi, alook_aset, Nat.eqb_refl in Q. injection Q as <-. reflexivity. }
        apply (al_perm _ _ _ _ (al_new _ _ _ _ A1 Lt Ni Ai)).
        change (i :: eids e (decl e) ++ Hh) with ((i :: eids e (decl e)) ++ Hh). apply Permutation_app_tail.
        unfold eids. cbn [decl_obj eo decl]. rewrite map_app. cbn [map hidden_of dso]. rewrite somes_app, app_assoc.
        apply Permutation_sym.
        change (i :: map snd (eo e) ++ somes (map dso (decl e))) with ((i :: map snd (eo e)) ++ somes (map dso (decl e))).
        eapply perm_trans; [|apply Permutation_app_tail; apply perm_set; exact N].
        rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
      - (* SDecl *)
        cbn [exec_s] in X. unfold mret in X. injection X as <- <-. split; [|cbn [decl_var eo]; apply nodup_adel; exact N].
        apply (al_perm _ _ _ _ A1). apply Permutation_app_tail. unfold eids. cbn [decl_var eo decl]. rewrite map_app. cbn [map hidden_of dso]. rewrite somes_app.
        eapply perm_trans; [|apply Permutation_app_head; apply Permutation_app_comm]. rewrite app_assoc. apply Permutation_app_tail.
        apply Permutation_sym. cbn [somes flat_map app]. rewrite app_nil_r. destruct (alook (eo e) v) as [c|] eqn:Q.
        + eapply perm_trans; [apply Permutation_app_comm|]. cbn [app]. apply perm_take; assumption.
        + rewrite app_nil_r, (adel_none _ _ Q). reflexivity.  }
  set (L := filter (fun c => negb (existsb (Nat.eqb c) (frame_cells g1))) (seq (nv g) (nv g1 - nv g))).
  change (gtemps (nv g) g1) with (emit g1 (vends L)).
  assert (PostT : Post2 I g tr e O (emit g1 (vends L)) e1 s1).
  { apply post_vends; [exact Post|]. intros c J. unfold L in J. apply filter_In in J as [J N]. apply in_seq in J. split.
    - intros Z. apply negb_true_iff in N. assert (existsb (Nat.eqb c) (frame_cells g1) = true) by (apply existsb_exists; exists c; split; [exact Z|apply Nat.eqb_refl]). congruence.
    - intros h0 Jh Q. destruct Post as (t'&?&?&[_ Sp_]&_&(Gr1&_&_)&_). apply in_app_or in Jh. destruct Jh as [Jh|Jh].
      + unfold hret in Jh. destruct (eret e1) as [xs1|] eqn:E1_; [|destruct Jh]. destruct (rs_live _ _ _ Sp_ _ E1_) as [_ Ll]. apply in_hres in Jh. destruct Jh as (j&Lj&Qj).
        rewrite Qj, Gr1 in Q. unfold vplace, vobj in Q. injection Q as Q. pose proof (rs_lt _ _ _ S0). pose proof (ert_exec _ _ _ _ _ _ _ X) as Rt_. unfold nres in *. rewrite Rt_ in Ll. lia.
      + destruct (w_rest _ _ _ _ _ _ W0 h0) as (c'&Qc&Lt&_); [apply in_or_app; right; exact Jh|]. rewrite Qc in Q. unfold vplace, vobj in Q. injection Q as Q. lia. }
  split; [|split].
  - split.
    + destruct PostT as (t'&?&?&[Wq _]&_). exact (ge_wk _ _ _ _ _ _ Wq).
    + intros Ty. apply (ty_evs (emit g1 (vends L)) (snapshot e1 s1 (emit g1 (vends L))) eq_refl eq_refl eq_refl eq_refl eq_refl).
      apply ty_vends. refine (atom_typed P f x Ot I rt e g sg e1 s1 tr _ _ Lf Wx E Hp Fr0 X Ty _).
      unfold Rslots. destruct x; try exact Logic.I. cbn [wf_stmt] in Wx. apply andb_prop in Wx as [Ln _]. apply Nat.eqb_eq in Ln.
      exists (h_hidden (decl e) (vstack g) ++ O). split; [intros h J; apply in_app_or in J; apply in_or_app; destruct J as [J|J]; [left; exact J|right; apply in_or_app; right; exact J]|].
      intros j Lj. assert (Sl : rslot g <= rslot g + j < rslot g + nres e) by (unfold nres; rewrite (te_ert E); lia). split.
      * intros h J Q. apply in_app_or in J. destruct J as [J|J]; [|apply in_app_or in J; destruct J as [J|J]].
        -- apply in_cells in J. destruct J as (o&ob&ky&y&_&_&_&->). cbn [fst] in Q. unfold rplace, vplace, eloc, oobj, vobj in Q. injection Q as Q _. lia.
        -- destruct (in_hidden _ _ _ (w_al _ _ _ _ _ _ W0) J) as (d&c&y&_&Sc_&_&->). cbn [fst] in Q. unfold rplace, vplace, vobj in Q. injection Q as Q.
           apply (rs_objs _ _ _ S0 c ltac:(lia)). unfold objs. apply in_or_app. right. apply in_somes. exact Sc_.
        -- exact (rs_rest _ _ _ S0 _ _ J Sl Q).
      * intros v J Q. apply (rs_objs _ _ _ S0 _ Sl). unfold objs. apply in_or_app. left. rewrite <- Q. apply vc_in.
        apply in_app_or in J. destruct J as [J|J]; [exact J|exact (w_keys _ _ _ _ _ _ W0 _ J)].
  - intros e2 Z. injection Z as <-. apply post_snap. exact PostT.
  - cbn [DA]. change (rev (evs (snapshot e1 s1 (emit g1 (vends L))))) with (rev (evs (emit g1 (vends L)))). exact (da_vends _ _ L _ _ DAa).
Qed.

(* ---------- lists ---------- *)
Definition tgo (P:prog) (f:nat) :=
  fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
    match l with
    | [] => ((Some e, sg), g)
    | s :: r => match texec P f s e g sg with
                | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                | bad => bad end
    end.
Lemma ert_tgo : forall P f l e g sg e1 s1 g1, tgo P f l e g sg = ((Some e1, s1), g1) -> ert e1 = ert e.
Proof. intros P f. induction l as [|a r IH]; intros e g sg e1 s1 g1 H; cbn [tgo] in H; [injection H as <- _ _; reflexivity|].
  pose proof (texec_exec P f a e g sg) as X. destruct (texec P f a e g sg) as [[[e2|] s2] g2]; [|discriminate H]. cbn [fst] in X. symmetry in X. apply ert_exec in X.
  destruct (retstop a e2); [injection H as <- _ _; exact X|]. rewrite (IH _ _ _ _ _ _ H). exact X. Qed.
Lemma walk_list : forall P, prog_ok P -> forall f, (forall x, Walks P f x) -> forall l Ot I rt e g sg r sg' g' tr O Hh,
  tgo P f l e g sg = ((r,sg'),g') -> Forall (body_ok P I rt) l -> TyE Ot I rt e -> TyH Ot sg -> disj I ->
  Wr g tr e sg O -> Frc I e g -> Alv tr sg e Hh -> GE g tr g' /\ (forall e', r = Some e' -> Post2 I g tr e O g' e' sg') /\ DA Hh g' r sg'.
Proof.
  intros P Po f K. induction l as [|x l IH]; intros Ot I rt e g sg r sg' g' tr O Hh H Fa E Hp Dj Wr0 F Av; cbn [tgo] in H.
  - injection H as <- <- <-. destruct (wr_books _ _ _ _ _ Wr0) as [B G]. split; [apply ge_self; assumption|].
    split; [|cbn [DA]; rewrite (wr_trace _ _ _ _ _ Wr0); exact Av]. intros e2 Q. injection Q as <-.
    exists [], [], []. rewrite app_nil_r. split; [exact Wr0|]. split; [apply FrameWalk.ext_refl; try reflexivity; intros v; reflexivity|].
    split; [apply grow_refl|exact F].
  - inversion Fa as [|? ? Bx Fl]; subst. pose proof (texec_exec P f x e g sg) as Ex.
    destruct (texec P f x e g sg) as [[[e1|] s1] g1] eqn:Tx; cbn [fst] in Ex.
    + destruct (K x Ot I rt e g sg _ _ _ tr O Hh Tx Bx E Hp Dj Wr0 F Av) as [[Gx Ty1] [P1 Av1]].
      destruct (P1 e1 eq_refl) as (tr1&a&oa&W1&X1&Gr1&F1). symmetry in Ex. cbn [DA] in Av1. rewrite (wr_trace _ _ _ _ _ W1) in Av1.
      destruct (@kinds_exec _ P Po f x Ot I rt e sg e1 s1 Bx E Hp Ex) as (O1&_&E1&Hp1).
      destruct (retstop x e1).
      * injection H as <- <- <-. split; [split; assumption|]. split; [|cbn [DA]; rewrite (wr_trace _ _ _ _ _ W1); exact Av1].
        intros e2 Q. injection Q as <-. exists tr1, a, oa. auto.
      * destruct (IH O1 I rt e1 g1 s1 r sg' g' (tr ++ tr1) O Hh H Fl E1 Hp1 Dj W1 F1 Av1) as [G2 [P2 D2]]. split; [eapply ge2_trans; eauto|].
        split; [|exact D2]. intros e2 Q. destruct (P2 _ Q) as (tr2&b&ob&W2&X2&Gr2&F2). exists (tr1 ++ tr2), (a ++ b), (oa ++ ob). rewrite app_assoc.
        split; [exact W2|]. split; [|split; [eapply grow_trans; eauto|exact F2]].
        eapply FrameWalk.ext_trans; [exact X1|exact X2|exact (w_vm _ _ _ _ _ _ (proj1 W1))|exact (w_vm _ _ _ _ _ _ (proj1 W2))].
    + injection H as <- <- <-. destruct (K x Ot I rt e g sg _ _ _ tr O Hh Tx Bx E Hp Dj Wr0 F Av) as [Gx [_ Dx_]].
      split; [exact Gx|]. split; [discriminate|exact Dx_].
Qed.

Lemma wr_heap : forall g tr e sg sg' O, objt sg' = objt sg -> Wr g tr e sg O -> Wr g tr e sg' O.
Proof. intros g tr e sg sg' O Q [W S]. split; [exact (wk_heap _ _ _ _ _ _ Q W)|exact S]. Qed.
Lemma choose_same : forall n s c s0, choose n s = (c,s0) -> objt s0 = objt s /\ hsame s s0.
Proof. intros n s c s0 H. unfold choose in H. destruct (Sem.ch s); injection H as _ <-; repeat split. Qed.

(** the end of a scope, after the statements of its body *)
Lemma scope_end : forall I g tr e sg O Hh g1 e1 s1 r sg' g',
  Wr g tr e sg O -> Frc I e g -> GE g tr g1 -> Post2 I g tr e O g1 e1 s1 -> Alv (rev (evs g1)) s1 e1 Hh ->
  (let r0 := kill_decl e1 (length (decl e)) s1 in
   (r0, match r0 with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end)) = ((r,sg'),g') ->
  ert e1 = ert e -> GE g tr g' /\ (forall e', r = Some e' -> Post2 I g tr e O g' e' sg') /\ DA Hh g' r sg'.
Proof.
  intros I g tr e sg O Hh g1 e1 s1 r sg' g' Wr0 F [_ Ty1] (tr1&a&oa&W1&X1&Gr1&F1) Av H Rt. cbv zeta in H.
  rewrite (wr_trace _ _ _ _ _ W1) in Av.
  destruct (kill_decl e1 (length (decl e)) s1) as [[e2|] s2] eqn:K; injection H as <- <- <-.
  - destruct (leave2 I g tr e sg O g1 tr1 e1 s1 a oa e2 s2 Wr0 F W1 X1 Gr1 K Rt) as [Q T].
    split; [|split; [intros e3 Z; injection Z as <-; exact Q|]]. split.
    3:{ cbn [DA]. change (rev (evs (snapshot e2 s2 (gkill e1 (length (decl e)) g1)))) with (rev (evs (gkill e1 (length (decl e)) g1))).
        apply (alv_leave g1 (tr ++ tr1) e1 s1 Hh (length (decl e)) e2 s2 (proj1 (wr_books _ _ _ _ _ W1)) Av); [|exact K].
        rewrite (x_decl _ _ _ _ _ _ X1), app_length. lia. }
    + destruct Q as (t&?&?&Wq&_). exact (ge_wr _ _ _ _ _ _ Wq).
    + intros Ty. apply (ty_evs (gkill e1 (length (decl e)) g1) (snapshot e2 s2 (gkill e1 (length (decl e)) g1)) eq_refl eq_refl eq_refl eq_refl eq_refl). exact (T (Ty1 Ty)).
  - split; [|split; [discriminate|cbn [DA]; intros D1; exfalso; pose proof (kill_decl_dang _ _ _ _ K); pose proof (al_dang _ _ _ (proj1 Av)); congruence]].
    destruct (wr_books _ _ _ _ _ W1) as [B1 G1]. split.
    + destruct (good_gkill e1 (length (decl e)) g1 (tr ++ tr1) B1 G1) as (t2&B2&G2). exists (tr1 ++ t2). rewrite app_assoc. auto.
    + intros Ty. rewrite gkill_eq. exact (proj2 (gfold_more _ _ _ (Ty1 Ty))).
Qed.

Lemma walk_if : forall P, prog_ok P -> forall f, (forall x, Walks P f x) -> forall a b, Walks P (S f) (SIf a b).
Proof.
  intros P Po f K a b Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av.
  destruct (body_ok_if Bo) as (Fa&Fb). cbn [texec] in H. fold (tgo P f) in H.
  destruct (wr_books _ _ _ _ _ Wr0) as [B G].
  assert (Av0 : forall o s0, choose 2 sg = (o,s0) -> Alv tr s0 e Hh /\ dang s0 = false).
  { intros o s0 Q. assert (Rc : Rl sg s0).
    { unfold choose in Q. destruct (Sem.ch sg); injection Q as _ <-; apply Rl_same; reflexivity. }
    destruct Av as [A N]. pose proof (al_Rl _ [] _ _ _ A Rc) as A0. rewrite app_nil_r in A0. split; [split; assumption|exact (al_dang _ _ _ A0)]. }
  destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|injection H as <- <- <-; split; [apply ge_self; assumption|split; [discriminate|cbn [DA]; destruct (Av0 _ _ eq_refl) as [_ D0]; congruence]]].
  destruct (choose_same _ _ _ _ Ch) as [M0 K0]. destruct (Av0 _ _ eq_refl) as [Av1 _]. clear Av0.
  pose proof (wr_heap _ _ _ _ _ _ M0 Wr0) as W0. pose proof (TyH_hsame K0 Hp) as Hp0.
  assert (Br : forall l, Forall (body_ok P I rt) l -> forall e1 s1 g1, tgo P f l e g sg0 = ((Some e1, s1), g1) ->
     (kill_decl e1 (length (decl e)) s1,
      match kill_decl e1 (length (decl e)) s1 with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end)
       = ((r,sg'),g') -> GE g tr g' /\ (forall e', r = Some e' -> Post2 I g tr e O g' e' sg') /\ DA Hh g' r sg').
  { intros l Fl e1 s1 g1 T Q.
    destruct (walk_list P Po f K l Ot I rt e g sg0 _ _ _ tr O Hh T Fl E Hp0 Dj W0 F Av1) as [Gg [Pp Dp]].
    exact (scope_end I g tr e sg0 O Hh g1 e1 s1 r sg' g' W0 F Gg (Pp _ eq_refl) Dp Q (ert_tgo _ _ _ _ _ _ _ _ _ T)). }
  assert (Bn : forall l, Forall (body_ok P I rt) l -> forall s1 g1, tgo P f l e g sg0 = ((None, s1), g1) ->
     ((None:option env, s1), g1) = ((r,sg'),g') -> GE g tr g' /\ (forall e', r = Some e' -> Post2 I g tr e O g' e' sg') /\ DA Hh g' r sg').
  { intros l Fl s1 g1 T Q. injection Q as <- <- <-. destruct (walk_list P Po f K l Ot I rt e g sg0 _ _ _ tr O Hh T Fl E Hp0 Dj W0 F Av1) as [Gg [_ Dp]].
    split; [exact Gg|]. split; [discriminate|exact Dp]. }
  destruct (Nat.eqb c 0).
  - destruct (tgo P f a e g sg0) as [[[e1|] s1] g1] eqn:T; [exact (Br a Fa _ _ _ T H)|exact (Bn a Fa _ _ T H)].
  - destruct (tgo P f b e g sg0) as [[[e1|] s1] g1] eqn:T; [exact (Br b Fb _ _ _ T H)|exact (Bn b Fb _ _ T H)].
Qed.
Lemma walk_blk : forall P, prog_ok P -> forall f, (forall x, Walks P f x) -> forall b, Walks P (S f) (SBlk b).
Proof.
  intros P Po f K b Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av.
  pose proof (body_ok_blk Bo) as Fb. cbn [texec] in H. fold (tgo P f) in H.
  destruct (tgo P f b e g sg) as [[[e1|] s1] g1] eqn:T.
  - destruct (walk_list P Po f K b Ot I rt e g sg _ _ _ tr O Hh T Fb E Hp Dj Wr0 F Av) as [Gg [Pp Dp]].
    exact (scope_end I g tr e sg O Hh g1 e1 s1 r sg' g' Wr0 F Gg (Pp _ eq_refl) Dp H (ert_tgo _ _ _ _ _ _ _ _ _ T)).
  - injection H as <- <- <-. destruct (walk_list P Po f K b Ot I rt e g sg _ _ _ tr O Hh T Fb E Hp Dj Wr0 F Av) as [Gg [_ Dp]].
    split; [exact Gg|]. split; [discriminate|exact Dp].
Qed.
Lemma walk_loop : forall P, prog_ok P -> forall f, (forall x, Walks P f x) -> forall b, Walks P (S f) (SLoop b).
Proof.
  intros P Po f K b Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av.
  destruct (body_ok_loop Bo) as (_&Bb). cbn [texec] in H. destruct (wr_books _ _ _ _ _ Wr0) as [B G].
  assert (Av0 : forall o s0, choose 2 sg = (o,s0) -> Alv tr s0 e Hh /\ dang s0 = false).
  { intros o s0 Q. assert (Rc : Rl sg s0).
    { unfold choose in Q. destruct (Sem.ch sg); injection Q as _ <-; apply Rl_same; reflexivity. }
    destruct Av as [A N]. pose proof (al_Rl _ [] _ _ _ A Rc) as A0. rewrite app_nil_r in A0. split; [split; assumption|exact (al_dang _ _ _ A0)]. }
  destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|injection H as <- <- <-; split; [apply ge_self; assumption|split; [discriminate|cbn [DA]; destruct (Av0 _ _ eq_refl) as [_ D0]; congruence]]].
  destruct (choose_same _ _ _ _ Ch) as [M0 K0]. destruct (Av0 _ _ eq_refl) as [Av1 _]. clear Av0.
  pose proof (wr_heap _ _ _ _ _ _ M0 Wr0) as W0. pose proof (TyH_hsame K0 Hp) as Hp0.
  destruct (Nat.eqb c 1).
  - pose proof (texec_exec P f (SBlk b) e g sg0) as Ex.
    destruct (texec P f (SBlk b) e g sg0) as [[[e1|] s1] g1] eqn:T1; cbn [fst] in Ex.
    + destruct (K (SBlk b) Ot I rt e g sg0 _ _ _ tr O Hh T1 Bb E Hp0 Dj W0 F Av1) as [[G1 Ty1] [P1 D1]].
      destruct (P1 e1 eq_refl) as (tr1&a&oa&W1&X1&Gr1&F1). cbn [DA] in D1. rewrite (wr_trace _ _ _ _ _ W1) in D1.
      destruct (retstop (SBlk b) e1).
      * injection H as <- <- <-. split; [split; assumption|]. split; [|cbn [DA]; rewrite (wr_trace _ _ _ _ _ W1); exact D1].
        intros e2 Q. injection Q as <-. exists tr1, a, oa. auto.
      * symmetry in Ex. destruct (@kinds_exec _ P Po f (SBlk b) Ot I rt e sg0 e1 s1 Bb E Hp0 Ex) as (O1&_&E1&Hp1).
        destruct (K (SLoop b) O1 I rt e1 g1 s1 _ _ _ (tr ++ tr1) O Hh H Bo E1 Hp1 Dj W1 F1 D1) as [G2 [P2 D2]].
        split; [eapply ge2_trans; eauto|]. split; [|exact D2]. intros e2 Q. destruct (P2 _ Q) as (tr2&bb&ob&W2&X2&Gr2&F2).
        exists (tr1 ++ tr2), (a ++ bb), (oa ++ ob). rewrite app_assoc. split; [exact W2|]. split; [|split; [eapply grow_trans; eauto|exact F2]].
        eapply FrameWalk.ext_trans; [exact X1|exact X2|exact (w_vm _ _ _ _ _ _ (proj1 W1))|exact (w_vm _ _ _ _ _ _ (proj1 W2))].
    + injection H as <- <- <-. destruct (K (SBlk b) Ot I rt e g sg0 _ _ _ tr O Hh T1 Bb E Hp0 Dj W0 F Av1) as [Gg [_ Dp]].
      split; [exact Gg|]. split; [discriminate|exact Dp].
  - injection H as <- <- <-. split; [apply ge_self; assumption|]. split; [|cbn [DA]; rewrite (wr_trace _ _ _ _ _ W0); exact Av1]. intros e2 Q. injection Q as <-.
    exists [], [], []. rewrite app_nil_r. split; [exact W0|]. split; [apply FrameWalk.ext_refl; try reflexivity; intros v; reflexivity|].
    split; [apply grow_refl|exact F].
Qed.

Lemma walk_lab : forall P f, (forall x, Walks P f x) -> forall l b, Walks P (S f) (SLab l b).
Proof.
  intros P f K l b Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av. cbn [texec] in H.
  destruct (texec P f (SBlk b) e g sg) as [[r1 s1] g1] eqn:T1.
  destruct (K (SBlk b) Ot I rt e g sg _ _ _ tr O Hh T1 (body_ok_lab Bo) E Hp Dj Wr0 F Av) as [Gg [Pp Dp]].
  destruct r1 as [e1|]; injection H as <- <- <-; (split; [exact Gg|]).
  - split; [|exact Dp]. intros e2 Q. injection Q as <-. apply post_why; [apply caught_ret|exact (Pp e1 eq_refl)].
  - split; [discriminate|exact Dp].
Qed.

(* ---------- the call ---------- *)
Lemma recvs_dang : forall xs rs e s o s', recvs e xs rs s = (o, s') -> dang s' = dang s.
Proof. induction xs as [|x r IH]; intros rs e s o s' H; [cbn [recvs] in H; unfold mret in H; injection H as _ <-; reflexivity|].
  destruct rs as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as _ <-; reflexivity|].
  unfold mbind in H. unfold define at 1 in H. destruct (in_force e x); unfold mret, mabort in H; [exact (IH _ _ _ _ _ H)|injection H as _ <-; reflexivity]. Qed.
Lemma rdargs_Rl : forall args ps e s r s', RunKinds.rdargs args ps e s = (Some r, s') -> Rl s s'.
Proof. induction args as [|a args IH]; intros ps e s r s' Q; cbn [RunKinds.rdargs] in Q.
  - unfold mret in Q. injection Q as _ <-. apply Rl_refl.
  - unfold mbind in Q. destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] sx] eqn:Er; [|discriminate Q].
    destruct (RunKinds.rdargs args (tl ps) (snd xe) sx) as [[yr|] sy] eqn:Ry; [|discriminate Q]. unfold mret in Q. injection Q as _ <-.
    exact (Rl_trans _ _ _ (pres_rdt _ _ _ _ _ _ Er) (IH _ _ _ _ _ Ry)). Qed.
#[global] Arguments rdargs_Rl args ps e s [r s'] _.
(** entering a callee: what the walk of its body starts from, after the arguments are moved ([tr1]) *)
Lemma callee_walk : forall P, prog_ok P -> facts P ->
  forall gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm,
  find_fn P gn = Some h -> length args = length (params h) ->
  forallb (fun p => asg (tlookup (vars I) (fst p)) (Some (snd (snd p)))) (combine args (params h)) = true ->
  Wr g tr e sg O -> Alv tr sg e Hh -> TyE Ot I rt e -> TyH Ot sg ->
  RunKinds.rdargs args (params h) e sg = (Some ae, s1) -> targs args (params h) e g sg [] = (g1, pm) ->
  let e1 := snd ae in
  let nn := Nat.max 1 (length (ret_tys (ret h))) in
  let gin := set_stk (mkG (evs g1) pm [] (nn + nv g1) (nv g1) (bks g1)) ((e1, frame_of g) :: stk (bks g)) in
  let en := mkEnv (bind_params (combine (params h) (fst ae)) []) [] [] None (frame_ti P h) (ret h) in
  let Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O in
  exists tr1, books g1 (tr ++ tr1) /\ Wr gin (tr ++ tr1) en s1 Oc /\ Frc (infer P h) en gin /\ (TY g -> TY gin) /\
    Alv (tr ++ tr1) s1 en (eids e (decl e) ++ Hh) /\ Forall (body_ok P (infer P h) (ret h)) (body h) /\
    TyE Ot (infer P h) (ret h) en /\ TyH Ot s1 /\ disj (infer P h) /\
    objs gin = map snd pm /\ (forall c, In c (map snd pm) -> nv g <= c) /\ nv g <= nv g1 /\
    separate e1 (vm g) (map fst (vm g)) (h_cells sg ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O) /\
    TyE Ot I rt e1 /\ (forall v, In v (map fst (ev e1)) -> In v (map fst (ev e))) /\ decl e1 = decl e /\ eret e1 = eret e /\ eo e1 = eo e /\
    (forall h0, In h0 Oc -> exists c, fst h0 = vplace c /\ c < nv g).
Proof.
  intros P Po Fx gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm Fg Ln Wa Wr0 Av E Hp Rd Tg. cbv zeta.
  destruct Av as [Av Nav]. destruct (wr_books _ _ _ _ _ Wr0) as [B G].
  pose proof Wr0 as [W0 S0]. pose proof (fr_of_wr _ _ _ _ _ Wr0) as Fr0.
  set (R0 := h_cells sg ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O).
  assert (Sp0 : separate e (vm g) (map fst (vm g)) R0) by (apply sep_cells; exact (fr_sep _ _ _ _ _ _ Fr0)).
  assert (Old0 : forall u, In u (map fst (vm g)) -> vc_ (vm g) u < nv g).
  { intros u J. apply (w_lt _ _ _ _ _ _ W0). unfold objs. apply in_or_app. left. apply vc_in. exact J. }
  assert (Low : forall h0, In h0 R0 -> (exists c, fst h0 = vplace c /\ c < nv g) \/ (exists l, fst h0 = eloc l)).
  { intros h0 J. unfold R0 in J. apply in_app_or in J. destruct J as [J|J].
    - right. apply in_cells in J. destruct J as (o&ob&ky&y&_&_&_&->). exists (o,ky). reflexivity.
    - left. apply in_app_or in J. destruct J as [J|J].
      + destruct (in_hidden _ _ _ (w_al _ _ _ _ _ _ W0) J) as (d&c&y&_&Sc&_&->). exists c. split; [reflexivity|].
        apply (w_lt _ _ _ _ _ _ W0). unfold objs. apply in_or_app. right. apply in_somes. exact Sc.
      + destruct (w_rest _ _ _ _ _ _ W0 h0) as (c&Q&L&_); [exact J|]. eauto. }
  assert (Rn0 : forall h0 c, In h0 R0 -> nv g <= c -> fst h0 <> vplace c).
  { intros h0 c J L Q. destruct (Low _ J) as [(c'&Q'&L')|(l&Q')]; rewrite Q' in Q.
    - unfold vplace, vobj in Q. injection Q as Q. lia.
    - symmetry in Q. exact (var_not_cell _ _ Q). }
  assert (Rep0 : Rep tr (h_frame e (vm g) ++ [] ++ R0)).
  { cbn [app]. eapply rep_incl; [exact (fr_rep _ _ _ _ _ _ Fr0)|]. intros h0 J. unfold Hall, R0 in *. rewrite !in_app_iff in *. tauto. }
  destruct (targs_ok args (params h) e g sg [] ae s1 tr R0 [] [] (nv g) Ln Rd B G Rep0 Sp0 (w_keys _ _ _ _ _ _ W0) Old0 (le_n _)
    ltac:(intros ? []) Rn0 ltac:(split; [constructor|split; [constructor|intros ? []]]) ltac:(split; [constructor|intros ? ? []]))
    as (g1'&pm'&X'&tr1&Tg'&B1&G1&Ty1&R1&Sp1&V1&Vs1&Rs1&Nv1&K1&D1&Er1&Eo1&Sl1&Bd1&Ob1&Ek1).
  rewrite Tg in Tg'. injection Tg' as <- <-.
  destruct (rdargs_typed Ln Wa E Hp Rd) as (E1&Hs1&Vals).
  pose proof (Po _ _ Fg) as Fo. pose proof (callee_typed Fo Fg Vals) as En. pose proof (TyH_hsame Hs1 Hp) as Hp1.
  pose proof (Fx _ _ Fg) as Djc.
  assert (Fb : Forall (body_ok P (infer P h) (ret h)) (body h)) by (apply Forall_forall; exact (fo_body Fo)).
  set (e1 := snd ae) in *. set (nv0 := bind_params (combine (params h) (fst ae)) []) in *.
  set (rs := nv g1) in *. set (nn := Nat.max 1 (length (ret_tys (ret h)))) in *.
  set (gin := set_stk (mkG (evs g1) pm [] (nn + nv g1) rs (bks g1)) ((e1, frame_of g) :: stk (bks g))) in *.
  set (en := mkEnv nv0 [] [] None (frame_ti P h) (ret h)) in *.
  set (Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O).
  assert (Cc : forall h0, In h0 Oc -> exists c, fst h0 = vplace c /\ c < nv g).
  { intros h0 J. unfold Oc in J. apply in_app_or in J. destruct J as [J|J].
    - apply in_frame in J. destruct J as (u&y&J&->). exists (vc_ (vm g) u). split; [reflexivity|]. apply Old0, (w_keys _ _ _ _ _ _ W0), K1.
      apply in_map_iff. exists (u,y). auto.
    - assert (J0 : In h0 R0) by (unfold R0; apply in_or_app; right; exact J). destruct (Low _ J0) as [Q|(l&Q)]; [exact Q|].
      exfalso. apply in_app_or in J. destruct J as [J|J].
      + destruct (in_hidden _ _ _ (w_al _ _ _ _ _ _ W0) J) as (d&c&y&_&_&_&->). exact (var_not_cell _ _ Q).
      + destruct (w_rest _ _ _ _ _ _ W0 h0) as (c&Q'&_); [exact J|]. rewrite Q' in Q. exact (var_not_cell _ _ Q). }
  destruct Sl1 as (Pk&Pv&Pr). destruct Bd1 as (Mk_&Mv_).
  assert (Bin : books gin (tr ++ tr1)) by exact B1.
  assert (Obin : objs gin = map snd pm) by (unfold objs; cbn [gin set_stk with_books vm vstack somes flat_map]; apply app_nil_r).
  assert (Wcin : Wr gin (tr ++ tr1) en s1 Oc).
  { assert (Hr0 : hret en gin = []) by reflexivity. split.
    - rewrite Hr0. cbn [app]. unfold Wk. cbn [en decl]. constructor.
      + exact Bin.
      + exact G1.
      + eapply rep_incl; [exact R1|]. intros h0 J. cbn [gin set_stk with_books vm vstack] in J. cbn [h_hidden app] in J.
        apply in_app_or in J. destruct J as [J|J]; [|apply in_app_or in J; destruct J as [J|J]].
        * apply in_frame in J. destruct J as (u&y&J&->). cbn [en ev] in J. apply in_or_app. right. apply in_or_app. left.
          destruct (Mv_ _ _ J) as (c&A&I0). unfold vp, vc_. rewrite A. exact I0.
        * apply in_or_app. right. apply in_or_app. right. unfold R0. apply in_or_app. left. rewrite (cells_same _ _ Ob1) in J. exact J.
        * unfold Oc in J. unfold R0. apply in_app_or in J. destruct J as [J|J]; [apply in_or_app; left; exact J|].
          apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact J.
      + eapply heap_same; [exact Ob1|exact (w_heap _ _ _ _ _ _ W0)].
      + constructor.
      + intros u J. cbn [en ev] in J. cbn [gin set_stk with_books vm]. apply in_map_iff in J. destruct J as ([a c]&Q&J). cbn in Q. subst a.
        destruct (Mv_ _ _ J) as (c'&A&_). eapply key_alook. exact A.
      + exact Mk_.
      + exact Pk.
      + rewrite Obin. exact Pv.
      + intros c J. rewrite Obin in J. change (nv gin) with (nn + nv g1). pose proof (Pr _ J). lia.
      + change (nv gin) with (nn + nv g1). lia.
      + intros h0 J. destruct (Cc _ J) as (c&Q&L). exists c. split; [exact Q|]. rewrite Obin. change (nv gin) with (nn + nv g1).
        split; [lia|]. intros J'. pose proof (Pr _ J'). lia.
      + apply fc_same with sg; [exact (w_full _ _ _ _ _ _ W0)|exact Ek1|exact Ob1].
    - constructor.
      + change (rslot gin) with (nv g1). change (nv gin) with (nn + nv g1). change (nres en) with nn. lia.
      + intros c Jc J. change (rslot gin) with (nv g1) in Jc. rewrite Obin in J. pose proof (Pr _ J). lia.
      + intros h0 c J Jc Q. change (rslot gin) with (nv g1) in Jc. destruct (Cc _ J) as (c'&Q'&L). rewrite Q' in Q. unfold vplace, vobj in Q. injection Q as Q. lia.
      + intros y J. discriminate J. }
  assert (Fin : Frc (infer P h) en gin) by (intros u tu _ Dc; discriminate Dc).
  assert (Tyin : TY g -> TY gin) by (intros T; exact (ty_evs g1 gin eq_refl eq_refl eq_refl eq_refl eq_refl (Ty1 T))).
  assert (Avc : Alv (tr ++ tr1) s1 en (eids e (decl e) ++ Hh)).
  { split; [|constructor]. exact (al_Rl _ tr1 _ _ _ Av (rdargs_Rl _ _ _ _ Rd)). }
  assert (Pmk : forall c, In c (map snd pm) -> nv g <= c).
  { intros c J. pose proof (Pr _ J). lia. }
  exists tr1. repeat (split; [assumption|]). assumption. Qed.

Lemma walk_call : forall P, prog_ok P -> facts P -> forall f, (forall x, Walks P f x) -> forall v gn args, Walks P (S f) (SCall v gn args).
Proof.
  intros P Po Fx f K v gn args Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av.
  destruct Av as [Av Nav].
  destruct (Bo _ (st_self _)) as (Wx&_). cbn [wf_stmt] in Wx. cbn [texec] in H. fold (tgo P f) RunKinds.rdargs in H.
  destruct (wr_books _ _ _ _ _ Wr0) as [B G].
  destruct (find_fn P gn) as [h|] eqn:Fg; [|discriminate].
  apply andb_prop in Wx as [NdR Wx]. apply andb_prop in Wx as [Wx Wr_]. apply andb_prop in Wx as [Wx Ld]. apply andb_prop in Wx as [Ln Wa]. apply Nat.eqb_eq in Ln.
  pose proof Wr0 as [W0 S0]. pose proof (fr_of_wr _ _ _ _ _ Wr0) as Fr0.
  set (R0 := h_cells sg ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O).
  destruct (targs args (params h) e g sg []) as [g1 pm] eqn:Tg.
  assert (Qr : forall l ps e0 s0 r0 s9, RunKinds.rdargs l ps e0 s0 = (r0,s9) -> dang s9 = dang s0 /\ (r0 <> None -> Rl s0 s9)).
  { induction l as [|a l IHl]; intros ps e0 s0 r0 s9 Q; cbn [RunKinds.rdargs] in Q.
    - unfold mret in Q. injection Q as <- <-. split; [reflexivity|intros _; apply Rl_refl].
    - unfold mbind in Q. destruct (rdt e0 a (tkind (option_map snd (hd_error ps))) s0) as [[xe|] sx] eqn:Er.
      2:{ injection Q as <- <-. split; [|congruence]. unfold rdt in Er. destruct (alook (ev e0) a) as [[|]|]; unfold mbind, mabort, tick, add_use, mmod, mret in Er; cbv beta iota in Er; injection Er; intros; subst; reflexivity. }
      pose proof (pres_rdt _ _ _ _ _ _ Er) as R1. destruct (RunKinds.rdargs l (tl ps) (snd xe) sx) as [[yr|] sy] eqn:Ry;
        destruct (IHl _ _ _ _ _ Ry) as [U1 U2]; unfold mret in Q; injection Q as <- <-; (split; [destruct R1 as (R1&_); congruence|]).
      + intros _. exact (Rl_trans _ _ _ R1 (U2 ltac:(discriminate))).
      + congruence. }
  destruct (RunKinds.rdargs args (params h) e sg) as [[ae|] s1] eqn:Rd.
  2:{ injection H as <- <- <-. split; [|split; [discriminate|cbn [DA]; intros Dq; destruct (Qr _ _ _ _ _ _ Rd) as [Z _]; pose proof (al_dang _ _ _ Av); congruence]].
      split; [apply good_tstuck; assumption|]. intros Ty.
      assert (Wx2 : wf_stmt P I rt (SCall v gn args) = true) by (exact (proj1 (Bo _ (st_self _)))).
      exact (tstuck_typed P _ Ot I rt e g sg tr _ Wx2 E Hp B G (fr_rep _ _ _ _ _ _ Fr0) (fr_unused _ _ _ _ _ _ Fr0)
        (fr_vars _ _ _ _ _ _ Fr0) (fr_cells g e sg sg _ eq_refl) Ty). }
  destruct (@callee_walk P Po Fx gn h args g tr e sg O Hh Ot I rt ae s1 g1 pm Fg Ln Wa Wr0 (conj Av Nav) E Hp Rd Tg)
    as (tr1 & B1 & Wcin & Fin & Tyin & Avc & Fb & En & Hp1 & Djc & Obin & Pmk & Nv1 & Sp1 & E1 & K1 & D1 & Er1 & Eo1 & Cc).
  set (e1 := snd ae) in *. set (nv0 := bind_params (combine (params h) (fst ae)) []) in *.
  unfold gfreshn in H. cbv beta iota zeta in H. cbn [evs nv bks vm vstack rslot] in H. set (rs := nv g1) in *. set (nn := Nat.max 1 (length (ret_tys (ret h)))) in *.
  set (gin := set_stk (mkG (evs g1) pm [] (nn + rs) rs (bks g1)) ((e1, frame_of g) :: stk (bks g))) in *.
  set (en := mkEnv nv0 [] [] None (frame_ti P h) (ret h)) in *.
  set (Oc := h_frame e1 (vm g) ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O) in *.
  assert (Old0 : forall u, In u (map fst (vm g)) -> vc_ (vm g) u < nv g).
  { intros u J. apply (w_lt _ _ _ _ _ _ W0). unfold objs. apply in_or_app. left. apply vc_in. exact J. }
  match type of H with context [tgo P f (body h) en ?x s1] => change x with gin in H end.
  set (H' := eids e (decl e) ++ Hh).
  destruct (tgo P f (body h) en gin s1) as [[[ne|] s2] g3] eqn:Tb.
  2:{ injection H as <- <- <-.
      destruct (walk_list P Po f K (body h) Ot (infer P h) (ret h) en gin s1 _ _ _ (tr ++ tr1) Oc H' Tb Fb En Hp1 Djc Wcin Fin Avc) as [[(t3&B3&G3) Ty3] [_ Dp]].
      split; [|split; [discriminate|exact Dp]].
      split; [exists (tr1 ++ t3); rewrite app_assoc; split; [exact B3|exact G3]|]. intros T. refine (ty_evs g3 _ eq_refl eq_refl eq_refl eq_refl eq_refl (Ty3 (Tyin T))). }
  destruct (walk_list P Po f K (body h) Ot (infer P h) (ret h) en gin s1 _ _ _ (tr ++ tr1) Oc H' Tb Fb En Hp1 Djc Wcin Fin Avc) as [[_ Ty3] [P3 Dp]].
  cbn [DA] in Dp.
  destruct (P3 _ eq_refl) as (tr3&a3&oa3&[W3 S3]&_&(Gr1&Gr2&_)&_).
  change (rslot gin) with (nv g1) in Gr1. change (nv gin) with (nn + nv g1) in Gr2.
  set (ends0 := map (fun po : nat*nat => EEnd (oobj (snd po))) (eo ne)) in *.
  change (map (fun c => EEnd (vobj c)) (frame_cells g3)) with (vends (frame_cells g3)) in H.
  set (ends := ends0 ++ vends (frame_cells g3)) in *.
  set (g4 := emit g3 ends) in *.
  set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))) in *.
  destruct (wr_books _ _ _ _ _ (conj W3 S3)) as [B3 G3]. rewrite (wr_trace _ _ _ _ _ (conj W3 S3)) in Dp. destruct Dp as [Ane _].
  assert (B4 : books g4 (((tr ++ tr1) ++ tr3) ++ ends)) by (apply books_emit; exact B3).
  assert (G4 : Good (((tr ++ tr1) ++ tr3) ++ ends)).
  { apply good_endl; [|exact G3]. intros x J. apply in_app_or in J. destruct J as [J|J]; apply in_map_iff in J as (y&<-&_); eauto. }
  assert (Bk : books back (((tr ++ tr1) ++ tr3) ++ ends)) by exact B4.
  assert (Tyb : TY g -> TY back). { intros T. apply (ty_evs g4 back eq_refl eq_refl eq_refl eq_refl eq_refl). unfold g4, ends. rewrite <- emit_app.
    apply ty_vends. apply ty_ends. exact (Ty3 (Tyin T)). }
  assert (GEb : GE g tr back).
  { split; [|exact Tyb]. exists ((tr1 ++ tr3) ++ ends). rewrite !app_assoc. split; [exact Bk|exact G4]. }
  match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[e3|] s3] eqn:M end.
  2:{ injection H as <- <- <-. split; [exact GEb|]. split; [discriminate|]. cbn [DA]. intros Dq. exfalso.
      assert (Z : dang s3 = dang s2).
      { unfold mbind at 1 in M. destruct (mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt s2) as [[u|] s3'] eqn:Kl.
        - pose proof (kill_all_dang _ _ _ _ Kl) as Z1. rewrite <- Z1. destruct v as [|v0 vr]; [unfold mret in M; discriminate M|].
          destruct (eret ne); [|unfold mabort in M; injection M as <-; reflexivity]. exact (recvs_dang _ _ _ _ _ _ M).
        - injection M as <-. exact (kill_all_dang _ _ _ _ Kl). }
      pose proof (al_dang _ _ _ Ane). congruence. }
  unfold mbind at 1 in M. destruct (mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt s2) as [[u|] s3'] eqn:Kl; [|discriminate].
  pose proof (end_list (eo ne) g3 _ _ _ _ _ _ _ W3 Kl) as W4. cbn zeta in W4. fold ends0 in W4.
  assert (A4 : Al (((tr ++ tr1) ++ tr3) ++ ends) s3' H').
  { unfold ends. rewrite (app_assoc ((tr ++ tr1) ++ tr3)). apply (al_Rl _ (vends (frame_cells g3)) s3' s3'); [|apply Rl_refl].
    unfold eids in Ane. rewrite <- (app_assoc (map snd (eo ne))) in Ane. exact (al_drop _ _ _ _ (al_kill_all _ _ _ _ _ _ Ane Kl)). }
  assert (DAf : forall g9 t9 e4 s4, books g9 ((((tr ++ tr1) ++ tr3) ++ ends) ++ t9) -> Rl s3' s4 -> eo e4 = eo e -> decl e4 = decl e -> DA Hh (snapshot e4 s4 g9) (Some e4) s4).
  { intros g9 t9 e4 s4 (B9&_) R9 Eo4 D4. cbn [DA]. change (rev (evs (snapshot e4 s4 g9))) with (rev (evs g9)). rewrite B9.
    split; [unfold eids; rewrite Eo4, D4; exact (al_Rl _ t9 _ _ _ A4 R9)|rewrite Eo4; exact Nav]. }
  assert (Ib : forall u0, In u0 (map fst (ev e1)) -> In u0 (map fst (vm g))) by (intros u0 J; apply (w_keys _ _ _ _ _ _ W0), K1, J).
  assert (Ne1 : NoDup (map fst (ev e1))) by exact (proj1 Sp1).
  assert (Fr1 : Frc I e1 g) by (intros u0 tu Tu Dc; apply (F u0 tu Tu); unfold in_decl in *; rewrite D1 in Dc; exact Dc).
  (* the state after the call, when the value of the result has gone to its place *)
  assert (Finish : forall g5 tr5 e4, vm g5 = vm g -> vstack g5 = vstack g -> rslot g5 = rslot g -> nv g <= nv g5 ->
     books g5 ((((tr ++ tr1) ++ tr3) ++ ends) ++ tr5) -> Good ((((tr ++ tr1) ++ tr3) ++ ends) ++ tr5) ->
     Rep ((((tr ++ tr1) ++ tr3) ++ ends) ++ tr5) (h_frame e4 (vm g) ++ h_hidden (decl e) (vstack g) ++ h_cells s3 ++ hret e g ++ O) ->
     heap_ok s3 -> decl e4 = decl e -> eret e4 = eret e -> ert e4 = ert e -> NoDup (map fst (ev e4)) -> (forall u0, In u0 (map fst (ev e4)) -> In u0 (map fst (vm g))) ->
     FullC ((((tr ++ tr1) ++ tr3) ++ ends) ++ tr5) s3 -> Post2 I g tr e O g5 e4 s3).
  { intros g5 tr5 e4 Vm5 Vs5 Rs5 Nv5 B5 G5 R5 Ho D4 Er4 Rt4 Nd4 Kv4 Fc5.
    assert (Ob5 : objs g5 = objs g) by (unfold objs; rewrite Vm5, Vs5; reflexivity).
    assert (Hr : hret e4 g5 = hret e g) by (unfold hret; rewrite Er4, Rs5; reflexivity).
    exists (((tr1 ++ tr3) ++ ends) ++ tr5), [], []. rewrite !app_assoc.
    split.
    { split; [|apply (rs_keep g g5 e e4 O S0 Rs5 Rt4 Er4 Nv5); intros c J; left; rewrite Ob5 in J; exact J].
      - rewrite Hr. unfold Wk. rewrite D4. constructor.
        + exact B5.
        + exact G5.
        + rewrite Vm5, Vs5. exact R5.
        + exact Ho.
        + rewrite Vs5. exact (w_al _ _ _ _ _ _ W0).
        + rewrite Vm5. exact Kv4.
        + exact Nd4.
        + rewrite Vm5. exact (w_vm _ _ _ _ _ _ W0).
        + rewrite Ob5. exact (w_objs _ _ _ _ _ _ W0).
        + intros c J. rewrite Ob5 in J. pose proof (w_lt _ _ _ _ _ _ W0 c J). lia.
        + pose proof (w_pos _ _ _ _ _ _ W0). lia.
        + intros h0 J. destruct (w_rest _ _ _ _ _ _ W0 h0 J) as (c&Q&L&N). exists c. rewrite Ob5. split; [exact Q|]. split; [lia|exact N].
        + exact Fc5.
    }
    split. { apply FrameWalk.ext_refl; [exact D4|exact Vs5|intros u0; rewrite Vm5; reflexivity]. }
    split. { split; [exact Rs5|]. split; [exact Nv5|]. intros c J. left. rewrite Ob5 in J. exact J. }
    intros u0 tu Tu Dc. rewrite Vm5. apply (F u0 tu Tu). unfold in_decl in *. rewrite D4 in Dc. exact Dc. }
  assert (Vm4 : vm g4 = vm g3) by reflexivity.
  assert (Rn4 : nv g <= nv g4) by (change (nv g4) with (nv g3); lia).
  pose proof (w_heap _ _ _ _ _ _ W4) as Ho3.
  assert (R4 : Rep (((tr ++ tr1) ++ tr3) ++ ends) (h_cells s3' ++ hret ne g4 ++ Oc)).
  { assert (R40 : Rep (((tr ++ tr1) ++ tr3) ++ ends0) (h_cells s3' ++ hret ne g3 ++ Oc)).
    { eapply rep_incl; [exact (w_rep _ _ _ _ _ _ W4)|]. intros h0 J. change (hret ne (emit g3 ends0)) with (hret ne g3). rewrite !in_app_iff in *. tauto. }
    unfold ends. rewrite (app_assoc ((tr ++ tr1) ++ tr3)). change (hret ne g4) with (hret ne g3).
    apply (rep_vends (frame_cells g3) _ _ (w_good _ _ _ _ _ _ W4) R40). intros h0 c J Jc Q.
    apply in_app_or in J. destruct J as [J|J].
    - apply in_cells in J. destruct J as (o&ob&ky&y&_&_&_&->). cbn [fst eloc] in Q. unfold oobj, vobj in Q. lia.
    - destruct (w_rest _ _ _ _ _ _ W3 h0 J) as (c'&Qc&_&N'). rewrite Qc in Q. unfold vplace, vobj in Q. cbn [fst] in Q.
      assert (c' = c) by lia. subst c'. exact (N' Jc). }
  assert (Fc4 : FullC (((tr ++ tr1) ++ tr3) ++ ends) s3').
  { unfold ends. rewrite (app_assoc ((tr ++ tr1) ++ tr3)). apply fc_keep with s3'; [exact (w_full _ _ _ _ _ _ W4)| |auto].
    apply ek_ends. intros x J. apply in_map_iff in J as (y&<-&_); eauto. }
  assert (Rt1 : ert e1 = ert e) by (rewrite (te_ert E1), (te_ert E); reflexivity).
  assert (Plain : mret e1 s3' = (Some e3, s3) -> Post2 I g tr e O back e3 s3).
  { intros Q. unfold mret in Q. injection Q as <- <-.
    apply (Finish back [] e1); try reflexivity; try (rewrite app_nil_r; assumption); try assumption; try exact Rn4.
    rewrite app_nil_r. eapply rep_incl; [exact R4|]. intros h0 J. unfold Oc. rewrite !in_app_iff in *. tauto. }
  assert (Done : forall g5 e4 s4, ((Some e4, s4), snapshot e4 s4 (emit g5 (vends (seq rs nn)))) = ((r,sg'),g') -> GE g tr g5 -> Post2 I g tr e O g5 e4 s4 ->
     DA Hh g5 (Some e4) s4 -> objs g5 = objs g -> ert e4 = ert e -> GE g tr g' /\ (forall e', r = Some e' -> Post2 I g tr e O g' e' sg') /\ DA Hh g' r sg').
  { intros g5 e4 s4 Q Gg Pp Da Ob5 Rt4. injection Q as <- <- <-.
    assert (Pp2 : Post2 I g tr e O (emit g5 (vends (seq rs nn))) e4 s4).
    { apply post_vends; [exact Pp|]. intros c Ic. apply in_seq in Ic. split.
      - rewrite Ob5. intros J. pose proof (w_lt _ _ _ _ _ _ W0 _ J). unfold rs in *. lia.
      - intros h0 Jh Q. destruct Pp as (t'&?&?&[_ Sp_]&_&(Grw&_&_)&_). apply in_app_or in Jh. destruct Jh as [Jh|Jh].
        + unfold hret in Jh. destruct (eret e4) as [xs4|] eqn:E4_; [|destruct Jh]. destruct (rs_live _ _ _ Sp_ _ E4_) as [_ Ll]. apply in_hres in Jh.
          destruct Jh as (j&Lj&Qj). rewrite Qj, Grw in Q. unfold vplace, vobj in Q. injection Q as Q. pose proof (rs_lt _ _ _ S0).
          unfold nres in *. rewrite Rt4 in Ll. unfold rs in *. lia.
        + destruct (w_rest _ _ _ _ _ _ W0 h0) as (c'&Qc&Lt&_); [apply in_or_app; right; exact Jh|]. rewrite Qc in Q. unfold vplace, vobj in Q. injection Q as Q. unfold rs in *. lia. }
    destruct (ge_vends _ _ _ (seq rs nn) Gg) as [Gdv Tgv]. split; [|split].
    - split; [exact Gdv|]. intros T. exact (ty_evs _ (snapshot e4 s4 (emit g5 (vends (seq rs nn)))) eq_refl eq_refl eq_refl eq_refl eq_refl (Tgv T)).
    - intros e' Z. injection Z as <-. apply post_snap. exact Pp2.
    - exact (da_vends _ _ (seq rs nn) _ _ Da). }
  change (map (fun c : nat => EEnd (vobj c)) (seq rs nn)) with (vends (seq rs nn)) in H.
  assert (PlainA : mret e1 s3' = (Some e3, s3) -> DA Hh back (Some e3) s3).
  { intros Q. unfold mret in Q. injection Q as <- <-. apply (DAf back [] e1 s3'); [rewrite app_nil_r; exact Bk|apply Rl_refl|exact Eo1|exact D1]. }
  destruct v as [|v0 vr].
  { assert (H0 : ((Some e3, s3), snapshot e3 s3 (emit back (vends (seq rs nn)))) = ((r,sg'),g')).
    { rewrite <- H. destruct (eret ne) as [rv|]; [destruct rv|]; reflexivity. }
    apply (Done back e3 s3 H0 GEb (Plain M) (PlainA M) eq_refl). unfold mret in M. injection M as <- _. exact Rt1. }
  clear Plain PlainA.
  destruct (eret ne) as [rv|] eqn:Ern; [|unfold mabort in M; discriminate].
  destruct (rs_live _ _ _ S3 _ Ern) as [Lv Ll].
  assert (Kf : forall x, In x (v0 :: vr) -> in_force e1 x = true -> In x (map fst (vm g))).
  { intros x Ix Fc. destruct (In_nth_error _ _ Ix) as [j Hj]. apply Nat.leb_le in Ld.
    destruct (@forallb_nth (fun p => asg (Some (snd p)) (tlookup (vars I) (fst p))) (v0 :: vr) (ret_tys (ret h)) j x Ld Wr_ Hj) as (t0 & _ & As).
    cbn [fst snd] in As. destruct (asg_some _ _ As) as (a0&b0&_&Tvx&_). exact (force_in _ _ _ _ _ _ _ E1 Dj Fr1 Ib Tvx Fc). }
  set (Y := h_cells s3' ++ h_hidden (decl e) (vstack g) ++ hret e g ++ O) in *.
  assert (SpY : separate e1 (vm g) (map fst (vm g)) Y).
  { unfold Y. apply sep_cells. destruct Sp1 as (N&Inj&Dis). split; [exact N|]. split; [exact Inj|]. intros h0 u0 J. apply Dis. unfold R0. apply in_or_app. right. exact J. }
  assert (Yc : forall h0, In h0 Y -> (exists c, fst h0 = vplace c /\ c < nv g) \/ (exists l, fst h0 = eloc l)).
  { intros h0 J. unfold Y in J. apply in_app_or in J. destruct J as [J|J].
    - right. apply in_cells in J. destruct J as (o&ob&ky&y&_&_&_&->). exists (o,ky). reflexivity.
    - left. apply Cc. unfold Oc. apply in_or_app. right. exact J. }
  assert (R40 : Rep (((tr ++ tr1) ++ tr3) ++ ends) (h_frame e1 (vm g) ++ hres rs 0 rv ++ Y)).
  { eapply rep_incl; [exact R4|]. intros h0 J. unfold hret. rewrite Ern. change (rslot g4) with (rslot g3). rewrite Gr1. unfold Y, Oc in *. rewrite !in_app_iff in *. tauto. }
  destruct (@recvs_walk (map fst (vm g)) rs (vm g) (v0 :: vr) rv 0 e1 back _ Y e1 s3' e3 s3 Bk G4 eq_refl R40 SpY Ib Kf Lv)
    as (l & Ev & G5 & R5 & Ty5 & Sp5 & Ek5 & D5 & Eo5 & Er5 & K5 & ->); try assumption; try reflexivity.
  { intros h0 j J Lj Q. destruct (Yc _ J) as [(c&Qc&Lt)|(lc&Qc)]; rewrite Qc in Q; unfold rplace, vplace, eloc, oobj, vobj in Q.
    - injection Q as Q. unfold rs in Q. lia.
    - injection Q as Q _. lia. }
  { intros u0 j Iu Lj Q. pose proof (Old0 _ Iu). unfold rs in Q. lia. }
  rewrite Ev in H.
  assert (B5 : books (emit back l) ((((tr ++ tr1) ++ tr3) ++ ends) ++ l)) by exact (books_emit back l _ Bk).
  assert (Ge5 : GE g tr (emit back l)).
  { split.
    - exists (((tr1 ++ tr3) ++ ends) ++ l). rewrite !app_assoc. split; [exact B5|exact G5].
    - intros T. exact (Ty5 (Tyb T)). }
  assert (D3 : decl e3 = decl e) by (rewrite D5; exact D1).
  assert (Rt3 : ert e3 = ert e) by (rewrite (ert_recvs _ _ _ _ _ _ M); exact Rt1).
  assert (Eo3 : eo e3 = eo e) by (rewrite Eo5; exact Eo1).
  assert (Da5 : DA Hh (emit back l) (Some e3) s3').
  { apply (DAf (emit back l) l); [exact B5|apply Rl_refl|exact Eo3|exact D3]. }
  apply (Done (emit back l) _ _ H Ge5); [|exact Da5|reflexivity|exact Rt3].
  apply (Finish (emit back l) l e3); try reflexivity; try assumption.
  - eapply rep_incl; [exact R5|]. intros h0 J. unfold Y. rewrite !in_app_iff in *. tauto.
  - rewrite Er5. exact Er1.
  - exact (proj1 Sp5).
  - apply fc_keep with s3'; [exact Fc4|exact Ek5|auto].
Qed.

Theorem walk2 : forall P, prog_ok P -> facts P -> forall fu s, Walks P fu s.
Proof.
  intros P Po Fx. induction fu as [|f IH]; intros s.
  - intros Ot I rt e g sg r sg' g' tr O Hh H Bo E Hp Dj Wr0 F Av. cbn in H. injection H as <- <- <-.
    destruct (wr_books _ _ _ _ _ Wr0) as [B G]. split; [apply ge_self; assumption|]. split; [discriminate|].
    cbn [DA]. intros D1. pose proof (al_dang _ _ _ (proj1 Av)). congruence.
  - destruct (leaf s) eqn:L; [exact (walk_leaf P Po f s L)|].
    destruct s; try discriminate L.
    + apply walk_if; assumption.
    + apply walk_loop; assumption.
    + apply walk_blk; assumption.
    + apply walk_call; assumption.
    + apply walk_lab; assumption.
Qed.
End WithTable.

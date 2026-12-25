(** CellNames.v -- [H_name]: for the whole run a cell is the variable of one (frame, name), and an object is the object of one (frame, name), since
    cells and objects are numbered freshly.  A map [G] from the numbers of loci to (frame, name) that is only extended. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Finite.
From Staccato Require Import Syntax Sem Wf Trace TraceSem LifetimeCover LoggedRun Resolve RunKinds DanglingTrace LifetimeCoverRun.
From Staccato Require Import Rule RecordDefs.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition gmap := list (nat * (nat*nat)).
Definition Bnd (G:gmap) (fr:nat) (e:env) (m:list (nat*nat)) : Prop :=
  (forall v c, In (v,c) m -> In (vobj c, (fr,v)) G) /\ (forall v i, In (v,i) (eo e) -> In (oobj i, (fr,v)) G).
(** a hidden name and the declaration that hides it *)
Definition Ent (G:gmap) (fr:nat) (o:option nat) (d:dent) : Prop :=
  (forall c, o = Some c -> In (vobj c, (fr, dn d)) G) /\ (forall i, dso d = Some i -> In (oobj i, (fr, dn d)) G).
Definition Frm (G:gmap) (fr:nat) (e:env) (m:list (nat*nat)) (st:list (option nat)) : Prop := Bnd G fr e m /\ Forall2 (Ent G fr) st (decl e).
Definition Sus (G:gmap) (K:list (nat*env)) (S:list (env * TraceSem.frame)) : Prop :=
  Forall2 (fun k s => snd k = fst s /\ Bnd G (fst k) (snd k) (f_vm (snd s))) K S.
Definition LogB (G:gmap) (L:ulog) : Prop :=
  Forall (fun x => length (efr x) = length (evms x) /\ Forall (fun p => Bnd G (fst (fst p)) (snd (fst p)) (snd p)) (combine (efr x) (evms x))) L.

Lemma bnd_incl : forall G G' fr e m, incl G G' -> Bnd G fr e m -> Bnd G' fr e m.
Proof. intros G G' fr e m I [A B]. split; intros; apply I; eauto. Qed.
Lemma ent_incl : forall G G' fr o d, incl G G' -> Ent G fr o d -> Ent G' fr o d.
Proof. intros G G' fr o d I [A B]. split; intros; apply I; eauto. Qed.
Lemma frm_incl : forall G G' fr e m st, incl G G' -> Frm G fr e m st -> Frm G' fr e m st.
Proof. intros G G' fr e m st I [A B]. split; [eapply bnd_incl; eauto|]. induction B; constructor; [eapply ent_incl; eauto|assumption]. Qed.
Lemma sus_incl : forall G G' K S, incl G G' -> Sus G K S -> Sus G' K S.
Proof. intros G G' K S I H. induction H as [|k s K S (A & B) H IH]; constructor; [|exact IH]. split; [exact A|eapply bnd_incl; eauto]. Qed.
Lemma logb_incl : forall G G' L, incl G G' -> LogB G L -> LogB G' L.
Proof. intros G G' L I H. eapply Forall_impl; [|exact H]. intros x (A & B). split; [exact A|]. eapply Forall_impl; [|exact B].
  intros p. apply bnd_incl, I. Qed.

Lemma log_note_ : forall G K fr e g p lap L, Bnd G fr e (vm g) -> Sus G K (stk (bks g)) -> LogB G L -> LogB G (note g p lap ((fr,e)::K) L).
Proof. intros G K fr e g p lap L B S H. constructor; [|exact H]. cbn [efr evms]. split.
  - cbn [length]. f_equal. rewrite length_map. induction S; cbn [length]; [reflexivity|f_equal; assumption].
  - cbn [combine]. constructor; [exact B|]. induction S as [|k s K0 S0 (A & C) S IH]; [constructor|]. cbn [map combine]. constructor; [exact C|exact IH]. Qed.

(* ---------- leaving a scope ---------- *)
Definition pop1 (a:env*ghost) (d:dent) : env*ghost :=
  let '(e1,g1) := a in
  let g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end in
  let g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end in
  (unbind e1 d, gunbind g3 (dn d)).
Lemma gkill_pop : forall e n0 g, gkill e n0 g = snd (fold_left pop1 (rev (skipn n0 (decl e))) (e,g)).
Proof. reflexivity. Qed.

Lemma in_adel : forall (A:Type) (l:list (nat*A)) k x, In x (adel l k) -> In x l.
Proof. induction l as [|[a z] r IH]; intros k x H; cbn [adel] in H; [destruct H|]. destruct (Nat.eqb a k).
  - right. exact H.
  - destruct H as [<-|H]; [left; reflexivity|right; exact (IH _ _ H)]. Qed.
Lemma in_aset : forall (A:Type) (l:list (nat*A)) k y x, In x (aset l k y) -> x = (k,y) \/ In x l.
Proof. induction l as [|[a z] r IH]; intros k y x H; cbn [aset] in H.
  - destruct H as [<-|[]]; auto.
  - destruct (Nat.eqb_spec a k) as [->|N].
    + destruct H as [<-|H]; [left; reflexivity|right; right; exact H].
    + destruct H as [<-|H]; [right; left; reflexivity|]. destruct (@IH _ _ _ H) as [->|H']; [left; reflexivity|right; right; exact H']. Qed.
Lemma in_restore : forall (A:Type) (l:list (nat*A)) k o v x, In (v,x) (restore l k o) -> (v = k /\ o = Some x) \/ In (v,x) l.
Proof. intros A l k o v x H. destruct o as [y|]; cbn [restore] in H.
  - apply in_aset in H as [H|H]; [injection H as -> ->; left; auto|right; exact H].
  - right. exact (in_adel _ _ _ H). Qed.

Definition same_ (g g1:ghost) : Prop := vm g1 = vm g /\ vstack g1 = vstack g /\ nv g1 = nv g /\ stk (bks g1) = stk (bks g).
Lemma emit_same : forall g l, same_ g (emit g l).
Proof. intros. repeat split. apply LifetimeCoverRun.stk_emit. Qed.
Lemma pop_step : forall G fr e g ds d, Bnd G fr e (vm g) -> Forall2 (Ent G fr) (vstack g) (ds ++ [d]) ->
  let a := pop1 (e,g) d in
  Bnd G fr (fst a) (vm (snd a)) /\ Forall2 (Ent G fr) (vstack (snd a)) ds /\ nv (snd a) = nv g /\ stk (bks (snd a)) = stk (bks g)
  /\ decl (fst a) = decl e.
Proof. intros G fr e g ds d B F. unfold pop1. cbv zeta.
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (S2 : same_ g g2) by (unfold g2; destruct (alook (eo e) (dn d)); [apply emit_same|repeat split]).
  assert (S3 : same_ g2 g3) by (unfold g3; destruct (alook (vm g2) (dn d)); [apply emit_same|repeat split]).
  destruct S2 as (V2 & T2 & N2 & K2). destruct S3 as (V3 & T3 & N3 & K3). cbn [fst snd].
  apply Forall2_app_inv_r in F as (st1 & st2 & F1 & F2 & E). inversion F2 as [|o d0 r1 r2 En Fn Q1 Q2]; subst. inversion Fn; subst.
  assert (T : vstack g3 = st1 ++ [o]) by congruence.
  unfold gunbind. rewrite T, rev_app_distr. cbn [rev app]. rewrite rev_involutive. cbn [gset vm vstack nv bks].
  split; [|split; [exact F1|split; [congruence|split; [congruence|reflexivity]]]].
  destruct B as [Bm Bo]. destruct En as [Ec Ei]. split.
  - intros v c H. rewrite V3, V2 in H. apply in_restore in H as [(-> & Q)|H]; [exact (Ec c Q)|exact (Bm v c H)].
  - intros v i H. cbn [unbind eo] in H. apply in_restore in H as [(-> & Q)|H]; [exact (Ei i Q)|exact (Bo v i H)]. Qed.
Lemma pop_all : forall G fr n l ds e g, Bnd G fr e (vm g) -> Forall2 (Ent G fr) (vstack g) (ds ++ l) -> length ds = n ->
  let a := fold_left pop1 (rev l) (e,g) in
  Bnd G fr (fst a) (vm (snd a)) /\ Forall2 (Ent G fr) (vstack (snd a)) ds /\ nv (snd a) = nv g /\ stk (bks (snd a)) = stk (bks g).
Proof. intros G fr n. induction l as [|d l IH] using rev_ind; intros ds e g B F Ln; cbv zeta.
  - cbn [rev fold_left fst snd]. rewrite app_nil_r in F. auto.
  - rewrite rev_app_distr. cbn [rev app fold_left]. rewrite app_assoc in F.
    destruct (@pop_step G fr e g (ds ++ l) d B F) as (B1 & F1 & N1 & K1 & _).
    destruct (pop1 (e,g) d) as [e1 g1] eqn:P. cbn [fst snd] in *.
    destruct (IH ds e1 g1 B1 F1 Ln) as (B2 & F2 & N2 & K2). split; [exact B2|]. split; [exact F2|]. split; congruence. Qed.

(** the environment after [kill_decl] is the one [gkill] walks through *)
Lemma kill_env : forall l e sg e' sg', mfold (fun d e => match alook (eo e) (dn d) with
          | Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) l e sg = (Some e', sg') ->
  (forall g, fst (fold_left pop1 l (e,g)) = e') /\ nid sg' = nid sg /\ decl e' = decl e.
Proof. induction l as [|d l IH]; intros e sg e' sg' H.
  - unfold mfold, mret in H. injection H as <- <-. auto.
  - cbn [mfold] in H. unfold mbind at 1 in H.
    assert (X : exists s1, (match alook (eo e) (dn d) with Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) sg = (Some (unbind e d), s1)
                  /\ nid s1 = nid sg /\ mfold (fun d e => match alook (eo e) (dn d) with
          | Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end) l (unbind e d) s1 = (Some e', sg')).
    { destruct (alook (eo e) (dn d)) as [oid|].
      - unfold mbind at 1 in H. unfold mbind at 1. destruct (kill oid sg) as [[u|] s1] eqn:K; [|discriminate H]. exists s1. split; [reflexivity|].
        split; [exact (proj1 (proj2 (@kill_spec _ _ _ _ K)))|exact H].
      - exists sg. split; [reflexivity|]. split; [reflexivity|exact H]. }
    destruct X as (s1 & _ & Ni & H2). destruct (IH _ _ _ _ H2) as (A & B & C). split; [|split; [congruence|rewrite C; reflexivity]].
    intro g. cbn [fold_left]. unfold pop1 at 2. apply A. Qed.
Lemma kill_scope : forall G fr e n0 sg e2 sg2 g, Frm G fr e (vm g) (vstack g) -> n0 <= length (decl e) -> kill_decl e n0 sg = (Some e2, sg2) ->
  Frm G fr e2 (vm (gkill e n0 g)) (vstack (gkill e n0 g)) /\ nv (gkill e n0 g) = nv g /\ stk (bks (gkill e n0 g)) = stk (bks g) /\ nid sg2 = nid sg.
Proof. intros G fr e n0 sg e2 sg2 g [B F] Ln H. unfold kill_decl in H. unfold mbind at 1 in H.
  match type of H with context [mfold ?f ?l e sg] => destruct (mfold f l e sg) as [[e'|] s1] eqn:M; [|discriminate H] end.
  unfold mret in H. injection H as <- <-. destruct (@kill_env _ _ _ _ _ M) as (A & Ni & D).
  rewrite <- (firstn_skipn n0 (decl e)) in F.
  destruct (@pop_all G fr n0 (skipn n0 (decl e)) (firstn n0 (decl e)) e g B F ltac:(rewrite length_firstn; lia)) as (B2 & F2 & N2 & K2).
  rewrite gkill_pop. rewrite A in B2. split; [|split; [exact N2|split; [exact K2|exact Ni]]].
  split; [exact B2|]. cbn [decl]. rewrite D. exact F2. Qed.

(* ---------- the statements that run without a sub-statement ---------- *)
Lemma env_leaf : forall (Q:prog) I rt f s e sg e1 sg1, leafp s -> wf_stmt Q I rt s = true ->
  exec_s Q (S f) s e sg = (Some e1, sg1) -> eo e1 = eo e /\ decl e1 = decl e /\ nid sg <= nid sg1.
Proof. intros Q I rt f s e sg e1 sg1 Pl Wf0 H.
  assert (Nd : nid sg <= nid sg1).
  { refine (proj1 (proj2 (@leaf_Rl _ Q f s e sg e1 sg1 _ H))).
    destruct s; try (exfalso; exact Pl); try discriminate Wf0; reflexivity. }
  assert (A : eo e1 = eo e /\ decl e1 = decl e); [|destruct A; auto].
  assert (Df : forall e0 v x s0 e' s', define e0 v x s0 = (Some e', s') -> eo e0 = eo e /\ decl e0 = decl e -> eo e' = eo e /\ decl e' = decl e).
  { intros e0 v x s0 e' s' D M. unfold define in D. destruct (in_force e0 v); [|discriminate D]. unfold mret in D. injection D as <- _. exact M. }
  assert (Rd : forall (a:nat) b s0 x s', rd e a b s0 = (Some x, s') -> eo (snd x) = eo e /\ decl (snd x) = decl e).
  { intros a b s0 x s' R. unfold rd in R. inv R. unfold mret in R. injection R as <- _. cbn [snd]. match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity. }
  assert (Rt : forall (a:nat) b s0 x s', rdt e a b s0 = (Some x, s') -> eo (snd x) = eo e /\ decl (snd x) = decl e).
  { intros a b s0 x s' R. unfold rdt in R. inv R. unfold mret in R. injection R as <- _. cbn [snd]. match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity. }
  assert (R0 : eo e = eo e /\ decl e = decl e) by auto.
  assert (Rs : forall vs i e0 s0 ys s1, rdrets e0 i vs s0 = (Some ys, s1) -> eo (snd ys) = eo e0 /\ decl (snd ys) = decl e0).
  { induction vs as [|w r IH]; intros i e0 s0 ys s1 R; cbn [rdrets] in R; [unfold mret in R; injection R as <- _; split; reflexivity|].
    unfold mbind at 1 in R. destruct (rdt e0 w (tkind (ret_ty (ert e0) i)) s0) as [[xe|] s2] eqn:R1; [|discriminate R].
    unfold mbind at 1 in R. destruct (rdrets (snd xe) (S i) r s2) as [[yr|] s3] eqn:R2; [|discriminate R]. unfold mret in R. injection R as <- _. cbn [snd].
    destruct (IH _ _ _ _ _ R2) as [A B]. unfold rdt in R1. inv R1. unfold mret in R1. injection R1 as <- _. cbn [snd] in A, B. rewrite A, B.
    match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity. }
  destruct s; try (exfalso; exact Pl); try discriminate Wf0; cbn [exec_s] in H.
  all: try (match type of H with context [rdrets ?e9 0 ?vs0] => unfold mbind in H; destruct (rdrets e9 0 vs0 sg) as [[ye|] s9] eqn:Rq; [|discriminate H]; apply Rs in Rq; unfold mret in H; injection H as <- _; exact Rq end).
  all: try (inv H; first [ exact (Df _ _ _ _ _ _ H R0) | (unfold mret in H; injection H as <- _; exact R0) ]; fail).
  all: unfold mbind at 1 in H.
  all: try (match type of H with context [rdt ?e0 ?a ?b ?s0] => destruct (rdt e0 a b s0) as [[xe|] s1] eqn:R; [|discriminate H]; apply Rt in R end).
  all: try (match type of H with context [rd ?e0 ?a ?b ?s0] => destruct (rd e0 a b s0) as [[xe|] s1] eqn:R; [|discriminate H]; apply Rd in R end).
  all: try (exact (Df _ _ _ _ _ _ H R)).
  all: try (inv H; first [ exact (Df _ _ _ _ _ _ H R) | (unfold mret in H; injection H as <- _; exact R) ]; fail).
  all: try (unfold mret in H; injection H as <- _; exact R).
  all: try (destruct (alook (ev e) _); unfold mret in H; injection H as <- _; exact R0).
  (* loads and stores through [%] *)
  all: repeat (match type of H with
    | mbind (rdt ?e0 ?a ?b) _ ?s0 = _ => unfold mbind at 1 in H; destruct (rdt e0 a b s0) as [[xe|] s1'] eqn:R9; [apply Rt in R9|discriminate H]
    | mbind ?m ?k ?st = _ => unfold mbind at 1 in H; destruct (m st) as [[?x|] ?s'] ; [|discriminate H]
    | (if ?c then _ else _) ?st = _ => destruct c
    | mabort _ = _ => discriminate H
    | (let (_, _) := ?m9 in _) = _ => destruct m9 as [[?x|] ?s']
    | (None, _) = (Some _, _) => discriminate H
    | (match ?y with _ => _ end) ?st = _ => destruct y
    | match ?y with _ => _ end = _ => destruct y; [|discriminate H]
    end).
  all: try (first [ exact (Df _ _ _ _ _ _ H R0) | (unfold mret in H; injection H as <- _; first [exact R0|exact R9]) ]).
Qed.

(* ---------- the fresh numbers ---------- *)
Section Run.
  Variables (Q:prog) (lo:nat).
  Hypothesis Po : prog_ok Q.
  Hypothesis Qst : forall n h, find_fn Q n = Some h -> Stat h.

  Definition Shp (G:gmap) : Prop := forall k x, In (k,x) G -> (exists c, k = vobj c) \/ (exists j, k = oobj j /\ lo < j).
  Definition Lim (G:gmap) (n i:nat) : Prop := forall k x, In (k,x) G -> (exists c, k = vobj c /\ c < n) \/ (exists j, k = oobj j /\ lo < j /\ j <= i).
  Definition OK (G:gmap) (K:list (nat*env)) (g:ghost) (i:nat) : Prop :=
    NoDup (map fst G) /\ Lim G (nv g) i /\ lo <= i /\ Sus G K (stk (bks g)).
  Lemma lim_mono : forall G n i n' i', Lim G n i -> n <= n' -> i <= i' -> Lim G n' i'.
  Proof. intros G n i n' i' H A B k x I. destruct (H k x I) as [(c & E & L)|(j & E & L & M)]; [left; exists c; split; [exact E|lia]|right; exists j; repeat split; auto; lia]. Qed.
  Lemma lim_shp : forall G n i, Lim G n i -> Shp G.
  Proof. intros G n i H k x I. destruct (H k x I) as [(c & E & _)|(j & E & L & _)]; [left; eauto|right; eauto]. Qed.
  Lemma ok_mono : forall G K g i g' i', OK G K g i -> nv g <= nv g' -> i <= i' -> stk (bks g') = stk (bks g) -> OK G K g' i'.
  Proof. intros G K g i g' i' (N & L & I & S) A B C. split; [exact N|]. split; [eapply lim_mono; eauto|]. split; [lia|]. rewrite C. exact S. Qed.

  Definition Post (G:gmap) (K:list (nat*env)) (fr:nat) (e:env) (g:ghost) (sg:Sem.st) (r:res_) : Prop :=
    exists G', incl G G' /\ NoDup (map fst G') /\ Shp G' /\ LogB G' (snd r) /\
      forall e1, fst (fst (fst r)) = Some e1 ->
        let sg1 := snd (fst (fst r)) in let g1 := snd (fst r) in
        OK G' K g1 (nid sg1) /\ Frm G' fr e1 (vm g1) (vstack g1) /\ nv g <= nv g1 /\ nid sg <= nid sg1 /\ stk (bks g1) = stk (bks g)
        /\ length (decl e) <= length (decl e1).
  Lemma post_fail : forall G K fr e g sg sg' g' L i, OK G K g i -> LogB G L -> Post G K fr e g sg ((None, sg'), g', L).
  Proof. intros G K fr e g sg sg' g' L i (N & Lm & _) Lg. exists G. split; [apply incl_refl|]. split; [exact N|]. split; [eapply lim_shp; eauto|].
    split; [exact Lg|]. intros e1 E. discriminate E. Qed.

  Definition SOK (fu:nat) : Prop := forall s fr p base d K I rt e g sg L G,
    body_ok Q I rt s -> nolet s -> OK G K g (nid sg) -> Frm G fr e (vm g) (vstack g) -> LogB G L ->
    Post G K fr e g sg (uexec Q fu p fr base d K s e g sg L).
  Definition LOK (f:nat) : Prop := forall l fr p base d K I rt e g sg L G,
    Forall (body_ok Q I rt) l -> nolet_l l -> OK G K g (nid sg) -> Frm G fr e (vm g) (vstack g) -> LogB G L ->
    Post G K fr e g sg (ugo Q f fr d K l p base e g sg L).

  Lemma list_of : forall f, SOK f -> LOK f.
  Proof. intros f IH. intro l. induction l as [|s r IHr]; intros fr p base d K I rt e g sg L G Bo Nl O F Lg.
    - cbn [ugo]. exists G. destruct O as (N & Lm & Li & S). split; [apply incl_refl|]. split; [exact N|]. split; [eapply lim_shp; eauto|].
      split; [exact Lg|]. intros e1 E. cbn [fst snd] in *. injection E as <-. repeat split; auto; apply F.
    - inversion Bo as [|? ? Bs Br]; subst. inversion Nl as [|? ? Ns Nr]; subst. cbn [ugo].
      pose proof (IH s fr p base d K I rt e g sg L G Bs Ns O F Lg) as (G1 & I1 & N1 & S1 & Lg1 & P1).
      destruct (uexec Q f p fr base d K s e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *.
      2:{ exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e2 E. discriminate E. }
      destruct (P1 e1 eq_refl) as (O1 & F1 & Nv1 & Ni1 & K1 & D1).
      destruct (retstop s e1).
      { exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e2 E. cbn [fst snd] in *. injection E as <-. auto 10. }
      pose proof (IHr fr (p + TokenGhost.npos Q d s) (base + TokenGhost.nframes Q d s) d K I rt e1 g1 sg1 L1 G1 Br Nr O1 F1 Lg1) as (G2 & I2 & N2 & S2 & Lg2 & P2).
      exists G2. split; [eapply incl_tran; eassumption|]. split; [exact N2|]. split; [exact S2|]. split; [exact Lg2|]. intros e2 E.
      destruct (P2 e2 E) as (O2 & F2 & Nv2 & Ni2 & K2 & D2). split; [exact O2|]. split; [exact F2|]. split; [lia|]. split; [lia|]. split; [congruence|lia]. Qed.

  (* a compound statement ends: the names of its block go *)
  Lemma scope_end : forall G K fr e g sg (q:nat) e1 sg1 g1 L1 G1,
    incl G G1 -> NoDup (map fst G1) -> Shp G1 -> LogB G1 L1 -> OK G1 K g1 (nid sg1) -> Frm G1 fr e1 (vm g1) (vstack g1) ->
    nv g <= nv g1 -> nid sg <= nid sg1 -> stk (bks g1) = stk (bks g) -> length (decl e) <= length (decl e1) ->
    let n0 := length (decl e) in
    let r := kill_decl e1 n0 sg1 in
    let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end in
    Post G K fr e g sg (r, g2, match r with (Some e2, _) => note g2 q None ((fr,e2)::K) L1 | _ => L1 end).
  Proof. intros G K fr e g sg q e1 sg1 g1 L1 G1 I1 N1 S1 Lg1 O1 F1 Nv Ni Kk Dl n0 r g2. subst g2. destruct r as [[e2|] sg2] eqn:R; subst r.
    2:{ exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e3 E. discriminate E. }
    destruct (@kill_scope G1 fr e1 n0 sg1 e2 sg2 g1 F1 Dl R) as (F2 & Nv2 & K2 & Ni2).
    assert (D2 : length (decl e2) = n0).
    { unfold kill_decl in R. unfold mbind at 1 in R. match type of R with context [mfold ?f ?l e1 sg1] => destruct (mfold f l e1 sg1) as [[e'|] s1] eqn:M; [|discriminate R] end.
      unfold mret in R. injection R as <- _. cbn [decl]. destruct (@kill_env _ _ _ _ _ M) as (_ & _ & D). rewrite D, length_firstn. unfold n0. lia. }
    destruct O1 as (Nd & Lm & Li & Su).
    exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. cbn [fst snd].
    split.
    { eapply log_note_; [exact (proj1 F2)| |exact Lg1]. change (stk (bks (snapshot e2 sg2 (gkill e1 n0 g1)))) with (stk (bks (gkill e1 n0 g1))). rewrite K2. exact Su. }
    intros e3 E. injection E as <-.
    change (vm (snapshot e2 sg2 (gkill e1 n0 g1))) with (vm (gkill e1 n0 g1)). change (vstack (snapshot e2 sg2 (gkill e1 n0 g1))) with (vstack (gkill e1 n0 g1)).
    change (nv (snapshot e2 sg2 (gkill e1 n0 g1))) with (nv (gkill e1 n0 g1)). change (stk (bks (snapshot e2 sg2 (gkill e1 n0 g1)))) with (stk (bks (gkill e1 n0 g1))).
    split.
    { split; [exact Nd|]. split; [change (nv (snapshot e2 sg2 (gkill e1 n0 g1))) with (nv (gkill e1 n0 g1)); rewrite Nv2, Ni2; exact Lm|].
      split; [lia|]. change (stk (bks (snapshot e2 sg2 (gkill e1 n0 g1)))) with (stk (bks (gkill e1 n0 g1))). rewrite K2. exact Su. }
    split; [exact F2|]. split; [lia|]. split; [lia|]. split; [congruence|]. unfold n0 in D2. lia. Qed.

  (* ---------- the arguments ---------- *)
  Lemma in_snd_aset : forall (l:list (nat*nat)) k c, NoDup (map snd l) -> ~ In c (map snd l) -> NoDup (map snd (aset l k c)).
  Proof. induction l as [|[a z] r IH]; intros k c N Nc; cbn [aset map snd].
    - constructor; [intros []|constructor].
    - cbn [map snd] in N, Nc. inversion N as [|? ? Nz Nr]; subst. destruct (Nat.eqb a k); cbn [map snd].
      + constructor; [intro H; apply Nc; right; exact H|exact Nr].
      + constructor; [|apply IH; [exact Nr|intro H; apply Nc; right; exact H]]. intro H. apply in_map_iff in H as ([x y] & E & H). cbn [snd] in E. subst y.
        apply in_aset in H as [H|H]; [injection H as -> ->; apply Nc; left; reflexivity|]. apply Nz. apply in_map_iff. exists (x,z). auto. Qed.
  Lemma targs_fresh : forall args ps e g sg acc g1 pm, targs args ps e g sg acc = (g1,pm) ->
    NoDup (map snd acc) -> (forall p c, In (p,c) acc -> c < nv g) ->
    vm g1 = vm g /\ stk (bks g1) = stk (bks g) /\ nv g <= nv g1 /\ NoDup (map snd pm) /\
    (forall p c, In (p,c) pm -> c < nv g1 /\ (In (p,c) acc \/ nv g <= c)).
  Proof. induction args as [|a r IH]; intros ps e g sg acc g1 pm H N B; cbn [targs] in H.
    { injection H as <- <-. split; [reflexivity|]. split; [reflexivity|]. split; [apply le_n|]. split; [exact N|]. intros p c I. split; [exact (B p c I)|left; exact I]. }
    destruct ps as [|p0 q].
    { injection H as <- <-. split; [reflexivity|]. split; [reflexivity|]. split; [apply le_n|]. split; [exact N|]. intros p c I. split; [exact (B p c I)|left; exact I]. }
    unfold gfresh in H. cbv zeta in H.
    match type of H with context [emit ?gg (mv_var e g a ?l ?tk)] => set (g2 := emit gg (mv_var e g a l tk)) in H end.
    assert (V2 : vm g2 = vm g) by reflexivity. assert (N2 : nv g2 = S (nv g)) by reflexivity.
    assert (K2 : stk (bks g2) = stk (bks g)) by (unfold g2; rewrite LifetimeCoverRun.stk_emit; reflexivity).
    destruct (rdt e a (tkind (Some (snd p0))) sg) as [[xe|] sg1].
    2:{ injection H as <- <-. split; [exact V2|]. split; [exact K2|]. split; [lia|]. split; [exact N|]. intros p c I. split; [rewrite N2; specialize (B p c I); lia|left; exact I]. }
    assert (Nc : ~ In (nv g) (map snd acc)).
    { intro I. apply in_map_iff in I as ([p c] & E & I). cbn [snd] in E. subst c. specialize (B p _ I). lia. }
    destruct (IH q (snd xe) g2 sg1 (aset acc (fst p0) (nv g)) g1 pm H (@in_snd_aset _ _ _ N Nc)) as (V & Kk & L & Nd & C).
    { intros p c I. rewrite N2. apply in_aset in I as [I|I]; [injection I as _ ->; lia|]. specialize (B p c I). lia. }
    split; [congruence|]. split; [congruence|]. split; [lia|]. split; [exact Nd|]. intros p c I. destruct (C p c I) as [A D]. split; [exact A|].
    destruct D as [D|D]; [|right; lia]. apply in_aset in D as [D|D]; [injection D as _ ->; right; apply le_n|left; exact D]. Qed.

  Lemma rdt_keep : forall e a tk s x s', rdt e a tk s = (Some x, s') -> eo (snd x) = eo e /\ decl (snd x) = decl e /\ nid s <= nid s'.
  Proof. intros e a tk s x s' R. pose proof (proj1 (proj2 (@pres_rdt e a tk s x s' R))) as Ni. unfold rdt in R. inv R. unfold mret in R. injection R as <- _. cbn [snd].
    match goal with |- context [if ?c then _ else _] => destruct c end; repeat split; auto. Qed.

  Lemma rdargs_keep : forall args ps e s r s', RunKinds.rdargs args ps e s = (Some r, s') -> eo (snd r) = eo e /\ decl (snd r) = decl e /\ nid s <= nid s'.
  Proof. induction args as [|a l IH]; intros ps e s r s' H.
    - unfold RunKinds.rdargs, mret in H. injection H as <- <-. auto.
    - cbn [RunKinds.rdargs] in H. unfold mbind at 1 in H.
      destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] s1] eqn:R; [|discriminate H].
      destruct (rdt_keep _ _ _ _ R) as (A & B & C). unfold mbind in H.
      match type of H with context [?f s1] => destruct (f s1) as [[yr|] s2] eqn:R2; [|discriminate H] end.
      unfold mret in H. injection H as <- <-. cbn [snd]. destruct (IH (tl ps) (snd xe) s1 yr s2 R2) as (D & E & F). repeat split; [congruence|congruence|lia]. Qed.

  Lemma recvs_keep : forall xs rs e s e3 s', recvs e xs rs s = (Some e3, s') -> eo e3 = eo e /\ decl e3 = decl e /\ s' = s.
  Proof. induction xs as [|x r IH]; intros rs e s e3 s' H; [cbn [recvs] in H; unfold mret in H; injection H as <- <-; auto|].
    destruct rs as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as <- <-; auto|].
    unfold mbind in H. unfold define at 1 in H. destruct (in_force e x); unfold mret, mabort in H; [|discriminate H].
    destruct (IH _ _ _ _ _ H) as (A & B & C). auto. Qed.
  Lemma ret_keep : forall (dsts:list nat) (ne e1:env) s e3 s',
    (_ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
     match dsts with
     | [] => mret e1
     | _ :: _ => match eret ne with None => mabort | Some rs => recvs e1 dsts rs end end) s = (Some e3, s') -> eo e3 = eo e1 /\ decl e3 = decl e1 /\ nid s <= nid s'.
  Proof. intros dsts ne e1 s e3 s' H. unfold mbind at 1 in H.
    assert (Kl : forall (l:list (nat*nat)) s0 u s1, mfold (fun po (_:unit) => kill (snd po)) l tt s0 = (Some u, s1) -> nid s1 = nid s0).
    { induction l as [|po l IH]; intros s0 u s1 M.
      - unfold mfold, mret in M. injection M as _ <-. reflexivity.
      - cbn [mfold] in M. unfold mbind at 1 in M. destruct (kill (snd po) s0) as [[[]|] s2] eqn:K; [|discriminate M].
        rewrite (IH _ _ _ M). exact (proj1 (proj2 (@kill_spec _ _ _ _ K))). }
    destruct (mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt s) as [[u|] s1] eqn:M; [|discriminate H]. apply Kl in M.
    destruct dsts as [|d0 dr].
    - unfold mret in H. injection H as <- <-. repeat split. lia.
    - destruct (eret ne) as [rs|]; [|unfold mabort in H; discriminate H]. pose proof (recvs_keep (d0 :: dr) rs e1) as Q9. destruct (Q9 _ _ _ H) as (A & B & C). subst s'. repeat split; auto. lia. Qed.

  Definition BOK (fu:nat) : Prop := forall b fr p base d K I rt e g sg L G,
    Forall (body_ok Q I rt) b -> nolet_l b -> OK G K g (nid sg) -> Frm G fr e (vm g) (vstack g) -> LogB G L ->
    Post G K fr e g sg (uexec Q fu p fr base d K (SBlk b) e g sg L).
  Lemma blk_of : forall f, LOK f -> BOK (S f).
  Proof. intros f LO b fr p base d K I rt e g sg L G Bb Nlb O F Lg. cbn [uexec].
    pose proof (LO b fr p base d K I rt e g sg L G Bb Nlb O F Lg) as (G1 & I1 & N1 & S1 & Lg1 & P1).
    change ((fix go (l : list stmt) (p0 base0 : nat) (e0 : env) (g1 : ghost) (sg0 : Sem.st) (L0 : ulog) {struct l} : res_ :=
               match l with
               | [] => (Some e0, sg0, g1, L0)
               | s :: r => match uexec Q f p0 fr base0 d K s e0 g1 sg0 L0 with
                           | (Some e1, sg1, g2, L1) => if retstop s e1 then (Some e1, sg1, g2, L1)
                                                       else go r (p0 + TokenGhost.npos Q d s) (base0 + TokenGhost.nframes Q d s) e1 g2 sg1 L1
                           | (None, sg1, g2, L1) => (None, sg1, g2, L1) end
               end) b p base e g sg L) with (ugo Q f fr d K b p base e g sg L).
    destruct (ugo Q f fr d K b p base e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *.
    2:{ exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e2 E. discriminate E. }
    destruct (P1 e1 eq_refl) as (O1 & F1 & Nv1 & Ni1 & K1 & D1).
    exact (@scope_end G K fr e g sg (p + pl_ Q d b + 1) e1 sg1 g1 L1 G1 I1 N1 S1 Lg1 O1 F1 Nv1 Ni1 K1 D1). Qed.

  Theorem stmt_names : forall fu, SOK fu /\ BOK fu.
  Proof.
    induction fu as [|f [IH IHb]].
    { split; [intros s fr p base d K I rt e g sg L G Bo Nl O F Lg|intros b fr p base d K I rt e g sg L G Bo Nl O F Lg]; (eapply post_fail; [exact O|exact Lg]). }
    pose proof (list_of IH) as LO. split; [|exact (blk_of LO)].
    intros s fr p base d K I rt e g sg L G Bo Nl O F Lg.
    assert (Leafp : leafp s \/ (exists v t, s = SObj v t) -> forall sg1 g1 e1,
      exec_s Q (S f) s e sg = (Some e1, sg1) -> g1 = snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) ->
      exists G', incl G G' /\ NoDup (map fst G') /\ Shp G' /\ OK G' K g1 (nid sg1) /\ Frm G' fr e1 (vm g1) (vstack g1) /\ nv g <= nv g1 /\ nid sg <= nid sg1 /\
        stk (bks g1) = stk (bks g) /\ length (decl e) <= length (decl e1)).
    { intros Lp sg1 g1 e1 X ->. assert (Wf0 : wf_stmt Q I rt s = true).
      { refine (proj1 (Bo s _)). destruct s; cbn; auto. }
      set (a := atom s e g sg e1 sg1).
      change (vm (snapshot e1 sg1 (gtemps (nv g) a))) with (vm a). change (vstack (snapshot e1 sg1 (gtemps (nv g) a))) with (vstack a).
      change (nv (snapshot e1 sg1 (gtemps (nv g) a))) with (nv a).
      assert (Kk : stk (bks (snapshot e1 sg1 (gtemps (nv g) a))) = stk (bks a)).
      { unfold gtemps. cbn [snapshot with_books bks stk]. apply LifetimeCoverRun.stk_emit. }
      unfold OK. rewrite Kk. change (nv (snapshot e1 sg1 (gtemps (nv g) a))) with (nv a).
      destruct O as (Nd & Lm & Li & Su). destruct Lp as [Lp|(v & t & ->)].
      - destruct (@atom_grow _ Q I rt f s e g sg e1 sg1 Lp Wf0 X) as [Gv Gs _ Gk Gn _]. fold a in Gv, Gs, Gk, Gn.
        destruct (@env_leaf Q I rt f s e sg e1 sg1 Lp Wf0 X) as (Eo & De & Ni).
        exists G. split; [apply incl_refl|]. split; [exact Nd|]. split; [eapply lim_shp; eauto|].
        split; [split; [exact Nd|]; split; [eapply lim_mono; eauto|]; split; [lia|rewrite Gk; exact Su]|].
        split. { rewrite Gv, Gs. destruct F as [[Bm Bo_] Fh]. split; [split; [exact Bm|rewrite Eo; exact Bo_]|rewrite De; exact Fh]. }
        rewrite De. repeat split; auto.
      - cbn [exec_s] in X. unfold mbind, mkobj, mret in X. injection X as <- <-. cbn [nid].
        set (i := S (nid sg)). set (G' := (oobj i, (fr,v)) :: G).
        assert (Inc : incl G G') by (intros y Iy; right; exact Iy).
        assert (Nd' : NoDup (map fst G')).
        { cbn [G' map fst]. constructor; [|exact Nd]. intro H. apply in_map_iff in H as ([k x] & E & H). cbn [fst] in E. subst k.
          destruct (Lm _ _ H) as [(c & E & _)|(j & E & _ & M)]; unfold oobj, vobj, i in E; lia. }
        assert (Lm' : Lim G' (nv g) i).
        { intros k x [H|H]; [injection H as <- <-; right; exists i; repeat split; unfold i; lia|].
          destruct (Lm k x H) as [A|(j & E & A & B)]; [left; exact A|right; exists j; repeat split; auto; unfold i; lia]. }
        assert (A1 : vm a = adel (vm g) v) by reflexivity. assert (A2 : vstack a = vstack g ++ [alook (vm g) v]) by reflexivity.
        assert (A3 : nv a = nv g) by reflexivity. assert (A4 : stk (bks a) = stk (bks g)) by reflexivity.
        exists G'. split; [exact Inc|]. split; [exact Nd'|]. split; [eapply lim_shp; eauto|]. rewrite A1, A2, A3, A4.
        split; [split; [exact Nd'|]; split; [exact Lm'|]; split; [unfold i; lia|eapply sus_incl; eauto]|].
        pose proof (frm_incl Inc F) as [[Bm Bo_] Fh]. split.
        { split; [split|].
          - intros u c H. apply in_adel in H. exact (Bm u c H).
          - intros u j H. cbn [decl_obj eo] in H. apply in_aset in H as [H|H]; [injection H as -> ->; left; reflexivity|exact (Bo_ u j H)].
          - cbn [decl_obj decl]. apply Forall2_app; [exact Fh|constructor; [|constructor]]. split; cbn [hidden_of dn dso].
            + intros c E. apply Bm. apply alook_In. exact E.
            + intros j E. apply Bo_. apply alook_In. exact E. }
        cbn [decl_obj decl]. rewrite length_app. unfold i. repeat split; auto; lia. }
    (* the statements that are one entry before and one after *)
    assert (Leaf : leafp s \/ (exists v t, s = SObj v t) ->
      Post G K fr e g sg (let q := S p in let L0 := note g q None ((fr,e)::K) L in
        match exec_s Q (S f) s e sg with
        | (Some e1, sg1) => let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in ((Some e1, sg1), g1, note g1 q None ((fr,e1)::K) L0)
        | (None, sg1) => ((None, sg1), tstuck s e g sg, L0) end)).
    { intro Lp. cbv zeta.
      assert (Lg0 : LogB G (note g (S p) None ((fr,e)::K) L)) by (eapply log_note_; [exact (proj1 F)|exact (proj2 (proj2 (proj2 O)))|exact Lg]).
      destruct (exec_s Q (S f) s e sg) as [[e1|] sg1] eqn:X; [|(eapply post_fail; [exact O|exact Lg0])].
      destruct (Leafp Lp _ _ _ eq_refl eq_refl) as (G' & Inc & Nd & Sh & O' & F' & Nv & Ni & Kk & Dl).
      exists G'. split; [exact Inc|]. split; [exact Nd|]. split; [exact Sh|]. cbn [fst snd]. split.
      { eapply log_note_; [exact (proj1 F')|exact (proj2 (proj2 (proj2 O')))|eapply logb_incl; eauto]. }
      intros e2 E. injection E as <-. auto 10. }
    destruct s; try (cbn [uexec]; apply Leaf; first [left; exact Logic.I | right; eauto]; fail).
    - (* SIf *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SIf ?x0 ?x1)] => rename x0 into a, x1 into b end.
      cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|(eapply post_fail; [exact O|exact Lg])].
      assert (N0 : nid sg <= nid sg0) by exact (proj1 (proj2 (@pres_choose 2 sg c sg0 Ch))).
      assert (O0 : OK G K g (nid sg0)) by (eapply ok_mono; [exact O|apply le_n|exact N0|reflexivity]).
      destruct (body_ok_if Bo) as (Fa & Fb). assert (Nl2 : nolet_l a /\ nolet_l b) by (cbn [nolet] in Nl; split; apply nolet_go; apply Nl).
      assert (Br : forall l p0 b0, Forall (body_ok Q I rt) l -> nolet_l l ->
        Post G K fr e g sg (match ugo Q f fr d K l p0 b0 e g sg0 L with
          | ((Some e1, sg1), g1, L1) => let r := kill_decl e1 (length (decl e)) sg1 in
              let g2 := match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end in
              (r, g2, match r with
                      | (Some e2, _) => note g2 (if Nat.eqb c 0 then p + pl_ Q d a + 1 else p + pl_ Q d a + 1 + pl_ Q d b + 1) None ((fr,e2)::K) L1
                      | _ => L1 end)
          | bad => bad end)).
      { intros l p0 b0 Bl Nll. pose proof (LO l fr p0 b0 d K I rt e g sg0 L G Bl Nll O0 F Lg) as (G1 & I1 & N1 & S1 & Lg1 & P1).
        destruct (ugo Q f fr d K l p0 b0 e g sg0 L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *.
        2:{ exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e2 E. discriminate E. }
        destruct (P1 e1 eq_refl) as (O1 & F1 & Nv1 & Ni1 & K1 & D1). cbv zeta.
        refine (@scope_end G K fr e g sg _ e1 sg1 g1 L1 G1 I1 N1 S1 Lg1 O1 F1 Nv1 _ K1 D1). lia. }
      destruct (Nat.eqb c 0).
      + exact (Br a p base Fa (proj1 Nl2)).
      + exact (Br b (p + pl_ Q d a + 1) (base + fl_ Q d a) Fb (proj2 Nl2)).
    - (* SLoop *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SLoop ?x0)] => rename x0 into b end.
      cbn [uexec]. destruct (choose 2 sg) as [[c|] sg0] eqn:Ch; [|(eapply post_fail; [exact O|exact Lg])].
      assert (N0 : nid sg <= nid sg0) by exact (proj1 (proj2 (@pres_choose 2 sg c sg0 Ch))).
      assert (O0 : OK G K g (nid sg0)) by (eapply ok_mono; [exact O|apply le_n|exact N0|reflexivity]).
      destruct (Nat.eqb c 1).
      2:{ destruct O0 as (Nd & Lm & Li & Su). exists G. split; [apply incl_refl|]. split; [exact Nd|]. split; [eapply lim_shp; eauto|]. split; [exact Lg|].
          intros e1 E. cbn [fst snd] in *. injection E as <-. split; [split; [exact Nd|]; split; [exact Lm|]; split; assumption|]. split; [exact F|].
          repeat split; auto. }
      assert (Bk : Forall (body_ok Q I rt) b).
      { exact (proj1 (body_ok_loop Bo)). }
      assert (Nk : nolet_l b) by (apply nolet_go; exact Nl).
      pose proof (IHb b fr p base d K I rt e g sg0 L G Bk Nk O0 F Lg) as (G1 & I1 & N1 & S1 & Lg1 & P1).
      destruct (uexec Q f p fr base d K (SBlk b) e g sg0 L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *.
      2:{ exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e2 E. discriminate E. }
      destruct (P1 e1 eq_refl) as (O1 & F1 & Nv1 & Ni1 & K1 & D1).
      destruct (retstop (SBlk b) e1).
      { exists G1. split; [exact I1|]. split; [exact N1|]. split; [exact S1|]. split; [exact Lg1|]. intros e2 E. cbn [fst snd] in *. injection E as <-.
        split; [exact O1|]. split; [exact F1|]. repeat split; auto; lia. }
      assert (Lg2 : LogB G1 (note g1 (S p) (Some (S p, p + pl_ Q d b)) ((fr,e1)::K) L1)).
      { eapply log_note_; [exact (proj1 F1)|exact (proj2 (proj2 (proj2 O1)))|exact Lg1]. }
      pose proof (IH (SLoop b) fr p base d K I rt e1 g1 sg1 _ G1 Bo Nl O1 F1 Lg2) as (G2 & I2 & N2 & S2 & Lg3 & P2).
      exists G2. split; [eapply incl_tran; eassumption|]. split; [exact N2|]. split; [exact S2|]. split; [exact Lg3|]. intros e2 E.
      destruct (P2 e2 E) as (O2 & F2 & Nv2 & Ni2 & K2 & D2). split; [exact O2|]. split; [exact F2|]. split; [lia|]. split; [lia|]. split; [congruence|lia].
    - (* SBlk *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SBlk ?x0)] => rename x0 into b end.
      apply (@blk_of f LO b fr p base d K I rt e g sg L G); [exact (body_ok_blk Bo)|apply nolet_go; exact Nl|exact O|exact F|exact Lg].
    - (* SCall *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SCall ?x0 ?x1 ?x2)] => rename x0 into dsts, x1 into f0, x2 into args end.
      cbn [uexec]. destruct (find_fn Q f0) as [callee|] eqn:Fc; [|(eapply post_fail; [exact O|exact Lg])].
      set (L1 := note g (S p) None ((fr,e)::K) L).
      assert (Lg1 : LogB G L1) by (eapply log_note_; [exact (proj1 F)|exact (proj2 (proj2 (proj2 O)))|exact Lg]).
      destruct (targs args (params callee) e g sg []) as [g1 pm] eqn:Ta.
      change ((fix rdargs (l : list nat) (ps : list (nat * ty)) (e0 : env) {struct l} : M (list val * env) :=
                 match l with
                 | [] => mret ([], e0)
                 | a :: r => mbind (rdt e0 a (tkind (option_map snd (hd_error ps)))) (fun xe => mbind (rdargs r (tl ps) (snd xe)) (fun yr => mret (fst xe :: fst yr, snd yr)))
                 end) args (params callee) e sg) with (RunKinds.rdargs args (params callee) e sg).
      destruct (RunKinds.rdargs args (params callee) e sg) as [[ae|] sg1] eqn:Ra; [|(eapply post_fail; [exact O|exact Lg1])].
      destruct (rdargs_keep _ _ _ _ Ra) as (Eo1 & De1 & Ni1). unfold gfreshn. cbv beta iota zeta. cbn [evs vm vstack nv rslot bks].
      set (nn := Nat.max 1 (length (ret_tys (ret callee)))). assert (Nn : 1 <= nn) by (unfold nn; lia).
      destruct (@targs_fresh _ _ _ _ _ _ _ _ Ta (NoDup_nil nat) ltac:(intros ? ? [])) as (Tv & Tk & Tn & Tnd & Tc).
      set (fr' := S base). set (d' := pred d). set (e1 := snd ae) in *.
      set (nv0 := bind_params (combine (params callee) (fst ae)) []).
      set (ne0 := mkEnv7 nv0 [] [] None (frame_ti Q callee) (ret callee)).
      set (gin := set_stk _ _).
      set (G1 := map (fun pc => (vobj (snd pc), (fr', fst pc))) pm ++ G).
      destruct O as (Nd & Lm & Li & Su).
      assert (Inc : incl G G1) by (intros y Iy; apply in_or_app; right; exact Iy).
      assert (Nd1 : NoDup (map fst G1)).
      { unfold G1. rewrite map_app, map_map. cbn [fst].
        assert (A : NoDup (map (fun x:nat*nat => vobj (snd x)) pm)).
        { rewrite <- (map_map snd vobj). apply Finite.Injective_map_NoDup; [|exact Tnd]. intros x y E. unfold vobj in E. lia. }
        assert (B : forall k, In k (map (fun x:nat*nat => vobj (snd x)) pm) -> ~ In k (map fst G)).
        { intros k H H'. apply in_map_iff in H as ([u c] & <- & H). cbn [snd] in H'. apply in_map_iff in H' as ([k x] & E & H'). cbn [fst] in E. subst k.
          destruct (Tc _ _ H) as [_ [[]|Ge]]. destruct (Lm _ _ H') as [(c' & E & Lt)|(j & E & _ & _)]; unfold vobj, oobj in E; lia. }
        clear - A B Nd. induction (map (fun x:nat*nat => vobj (snd x)) pm) as [|k l IHl]; [exact Nd|]. cbn [app]. inversion A; subst. constructor.
        - intro H. apply in_app_or in H as [H|H]; [contradiction|]. exact (B k (or_introl eq_refl) H).
        - apply IHl; [assumption|]. intros k' H'. apply B. right. exact H'. }
      assert (Lm1 : Lim G1 (nn + nv g1) (nid sg1)).
      { intros k x H. apply in_app_or in H as [H|H].
        - apply in_map_iff in H as ([u c] & E & H). injection E as <- <-. left. exists c. split; [reflexivity|]. destruct (Tc _ _ H) as [A _]. lia.
        - destruct (Lm k x H) as [(c & E & A)|(j & E & A & B)]; [left; exists c; split; [exact E|lia]|right; exists j; repeat split; auto; lia]. }
      assert (Su1 : Sus G1 ((fr,e1)::K) (stk (bks gin))).
      { change (stk (bks gin)) with ((e1, frame_of g) :: stk (bks g)). constructor; [|eapply sus_incl; eauto]. split; [reflexivity|].
        cbn [fst snd frame_of f_vm]. pose proof (bnd_incl Inc (proj1 F)) as [Bm Bo_]. split; [exact Bm|]. rewrite Eo1. exact Bo_. }
      assert (O1 : OK G1 ((fr,e1)::K) gin (nid sg1)).
      { split; [exact Nd1|]. split; [exact Lm1|]. split; [lia|exact Su1]. }
      assert (F1 : Frm G1 fr' ne0 (vm gin) (vstack gin)).
      { change (vm gin) with pm. change (vstack gin) with (@nil (option nat)). split; [split|constructor].
        - intros u c H. apply in_or_app. left. apply in_map_iff. exists (u,c). split; [reflexivity|exact H].
        - intros u j []. }
      assert (Lg2 : LogB G1 (note gin (S p) None ((fr',ne0)::(fr,e1)::K) L1)).
      { eapply log_note_; [exact (proj1 F1)|exact Su1|eapply logb_incl; eauto]. }
      pose proof (@Po _ _ Fc) as Fk. pose proof (@Qst _ _ Fc) as Sk.
      assert (Bc : Forall (body_ok Q (infer Q callee) (ret callee)) (body callee)).
      { apply Forall_forall. intros x Hx. exact (fo_body Fk x Hx). }
      match goal with |- context [?goc (body callee) (S p) fr' ne0 gin sg1 ?L2] =>
        change (goc (body callee) (S p) fr' ne0 gin sg1 L2) with (ugo Q f fr' d' ((fr,e1)::K) (body callee) (S p) fr' ne0 gin sg1 L2) end.
      pose proof (LO (body callee) fr' (S p) fr' d' ((fr,e1)::K) _ _ ne0 gin sg1 _ G1 Bc (st_nolet Sk) O1 F1 Lg2) as (G3 & I3 & N3 & S3 & Lg3 & P3).
      destruct (ugo Q f fr' d' ((fr,e1)::K) (body callee) (S p) fr' ne0 gin sg1 (note gin (S p) None ((fr',ne0)::(fr,e1)::K) L1)) as [[[[ne|] sg2] g3] L3]; cbn [fst snd] in P3, Lg3.
      2:{ exists G3. split; [eapply incl_tran; eassumption|]. split; [exact N3|]. split; [exact S3|]. split; [exact Lg3|]. intros e2 E. discriminate E. }
      destruct (P3 ne eq_refl) as (O3 & F3 & Nv3 & Ni3 & K3 & D3). cbn [fst snd] in O3, F3, Nv3, Ni3, K3.
      match goal with |- context [emit g3 ?l] => set (g4 := emit g3 l) end.
      set (back := set_stk _ (stk (bks g))).
      match goal with |- context [match ?m sg2 with _ => _ end] => destruct (m sg2) as [[e3|] sg3] eqn:Rk end.
      2:{ exists G3. split; [eapply incl_tran; eassumption|]. split; [exact N3|]. split; [exact S3|]. split; [exact Lg3|]. intros e2 E. discriminate E. }
      pose proof (ret_keep dsts ne e1) as Q9. destruct (Q9 _ _ _ Rk) as (Eo3 & De3 & Ni4). clear Q9.
      match goal with |- context [snapshot e3 sg3 ?gg] => set (g6 := gg) end.
      assert (V6 : vm g6 = vm g /\ vstack g6 = vstack g /\ nv g6 = nv g3 /\ stk (bks g6) = stk (bks g)).
      { subst g6. rewrite LifetimeCoverRun.stk_emit.
        match goal with |- context [vm (emit ?gg ?l)] => set (g5 := gg) end.
        match goal with |- context [emit g5 ?l] => change (vm (emit g5 l)) with (vm g5); change (vstack (emit g5 l)) with (vstack g5); change (nv (emit g5 l)) with (nv g5) end.
        assert (Bk : vm back = vm g /\ vstack back = vstack g /\ nv back = nv g3 /\ stk (bks back) = stk (bks g)) by (repeat split).
        assert (Rv : forall xs vals i h rs0 e0, vm h = vm g /\ vstack h = vstack g /\ nv h = nv g3 /\ stk (bks h) = stk (bks g) ->
                  let h' := recv_evs h e0 rs0 i xs vals in vm h' = vm g /\ vstack h' = vstack g /\ nv h' = nv g3 /\ stk (bks h') = stk (bks g)).
        { induction xs as [|x xr IHx]; intros vals i h rs0 e0 Q0; [exact Q0|]. destruct vals as [|y yr]; [exact Q0|]. cbv zeta. cbn [recv_evs]. apply IHx.
          destruct y; [exact Q0|]. destruct Q0 as (A & B & C & D). cbn [emit vm vstack nv]. rewrite LifetimeCoverRun.stk_emit. auto. }
        subst g5. destruct (eret ne) as [vals|]; [|exact Bk]. apply Rv. exact Bk. }
      destruct V6 as (V6 & T6 & N6 & K6).
      assert (O6 : OK G3 K (snapshot e3 sg3 g6) (nid sg3)).
      { destruct O3 as (_ & Lm3 & _ & _). split; [exact N3|].
        change (nv (snapshot e3 sg3 g6)) with (nv g6). change (stk (bks (snapshot e3 sg3 g6))) with (stk (bks g6)). rewrite N6, K6.
        split; [eapply lim_mono; [exact Lm3|apply le_n|exact Ni4]|]. split; [lia|]. eapply sus_incl; [|exact Su]. eapply incl_tran; eassumption. }
      assert (F6 : Frm G3 fr e3 (vm g6) (vstack g6)).
      { rewrite V6, T6. pose proof (@frm_incl G G3 fr e (vm g) (vstack g) (incl_tran Inc I3) F) as [[Bm Bo_] Fh].
        split; [split; [exact Bm|rewrite Eo3, Eo1; exact Bo_]|rewrite De3, De1; exact Fh]. }
      exists G3. split; [eapply incl_tran; eassumption|]. split; [exact N3|]. split; [exact S3|]. cbn [fst snd]. split.
      { eapply log_note_; [exact (proj1 F6)|exact (proj2 (proj2 (proj2 O6)))|exact Lg3]. }
      intros e2 E. injection E as <-. split; [exact O6|]. split; [exact F6|].
      change (nv (snapshot e3 sg3 g6)) with (nv g6). change (stk (bks (snapshot e3 sg3 g6))) with (stk (bks g6)). rewrite N6, K6.
      change (nv gin) with (nn + nv g1) in Nv3. rewrite De3, De1. repeat split; auto; lia.
    - (* SDecl *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SDecl ?x0 ?x1)] => rename x0 into v, x1 into t end.
      cbn [uexec]. destruct (exec_s Q (S f) (SDecl v t) e sg) as [[e1|] sg1] eqn:X; [|(eapply post_fail; [exact O|exact Lg])].
      cbn [exec_s] in X. unfold mret in X. injection X as <- <-.
      set (G' := (vobj (nv g), (fr,v)) :: G). destruct O as (Nd & Lm & Li & Su).
      assert (Inc : incl G G') by (intros y Iy; right; exact Iy).
      assert (Nd' : NoDup (map fst G')).
      { cbn [G' map fst]. constructor; [|exact Nd]. intro H. apply in_map_iff in H as ([k x] & E & H). cbn [fst] in E. subst k.
        destruct (Lm _ _ H) as [(c & E & M)|(j & E & _ & _)]; unfold oobj, vobj in E; lia. }
      assert (Lm' : Lim G' (S (nv g)) (nid sg)).
      { intros k x [H|H]; [injection H as <- <-; left; exists (nv g); split; [reflexivity|lia]|].
        destruct (Lm k x H) as [(c & E & A)|A]; [left; exists c; split; [exact E|lia]|right; exact A]. }
      exists G'. split; [exact Inc|]. split; [exact Nd'|]. split; [eapply lim_shp; eauto|]. cbn [fst snd]. split; [eapply logb_incl; eauto|].
      intros e2 E. injection E as <-.
      match goal with |- context [snapshot ?en ?s0 (gtemps ?n ?a)] => set (at_ := a) end.
      change (vm (snapshot (decl_var e v t) sg (gtemps (nv g) at_))) with (vm at_).
      change (vstack (snapshot (decl_var e v t) sg (gtemps (nv g) at_))) with (vstack at_).
      change (nv (snapshot (decl_var e v t) sg (gtemps (nv g) at_))) with (nv at_).
      assert (Kk : stk (bks (snapshot (decl_var e v t) sg (gtemps (nv g) at_))) = stk (bks at_)).
      { unfold gtemps. cbn [snapshot with_books bks stk]. apply LifetimeCoverRun.stk_emit. }
      unfold OK. rewrite Kk. change (nv (snapshot (decl_var e v t) sg (gtemps (nv g) at_))) with (nv at_).
      assert (A1 : vm at_ = aset (vm g) v (nv g)) by reflexivity. assert (A2 : vstack at_ = vstack g ++ [alook (vm g) v]) by reflexivity.
      assert (A3 : nv at_ = S (nv g)) by reflexivity. assert (A4 : stk (bks at_) = stk (bks g)) by reflexivity.
      rewrite A1, A2, A3, A4.
      split; [split; [exact Nd'|]; split; [exact Lm'|]; split; [exact Li|eapply sus_incl; eauto]|].
      pose proof (frm_incl Inc F) as [[Bm Bo_] Fh]. split.
      { split; [split|].
        - intros u c H. apply in_aset in H as [H|H]; [injection H as -> ->; left; reflexivity|exact (Bm u c H)].
        - intros u j H. cbn [decl_var eo] in H. apply in_adel in H. exact (Bo_ u j H).
        - cbn [decl_var decl]. apply Forall2_app; [exact Fh|constructor; [|constructor]]. split; cbn [hidden_of dn dso].
          + intros c E. apply Bm. apply alook_In. exact E.
          + intros j E. apply Bo_. apply alook_In. exact E. }
      cbn [decl_var decl]. rewrite length_app. repeat split; auto; lia.
    - (* SLab *)
      match goal with |- context [uexec _ _ _ _ _ _ _ (SLab ?x0 ?x1)] => rename x0 into l, x1 into b end. cbn [uexec].
      pose proof (IHb b fr p base d K I rt e g sg L G (body_ok_blk (body_ok_lab Bo)) (proj1 (nolet_go _) Nl) O F Lg) as (G1 & I1 & N1 & S1 & Lg1 & P1).
      destruct (uexec Q f p fr base d K (SBlk b) e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst snd] in *; exists G1;
        (split; [exact I1|]; split; [exact N1|]; split; [exact S1|]; split; [exact Lg1|]); intros e2 E; [|discriminate E]. cbn [fst snd] in *. injection E as <-.
      exact (P1 e1 eq_refl).
  Qed.
End Run.

(* ---------- one name per cell ---------- *)
Lemma nodup_fun : forall (G:gmap) k a b, NoDup (map fst G) -> In (k,a) G -> In (k,b) G -> a = b.
Proof. induction G as [|[k0 x] r IH]; intros k a b N A B; [destruct A|]. cbn [map fst] in N. inversion N; subst.
  destruct A as [A|A]; destruct B as [B|B].
  - congruence.
  - injection A as -> ->. exfalso. apply H1. apply in_map_iff. exists (k,b). auto.
  - injection B as -> ->. exfalso. apply H1. apply in_map_iff. exists (k,a). auto.
  - exact (IH k a b H2 A B). Qed.

Theorem run_names : forall P entry m fuel chs, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  exists G, NoDup (map fst G) /\ Shp (2 + snum_prog (res_prog P)) G /\ LogB G (log_of (res_prog P) entry fuel chs).
Proof. intros P entry m fuel chs W Fm. set (Q := res_prog P). set (lo := 2 + snum_prog Q).
  assert (Fm' : find_fn (map resolve_fn P) entry = Some m) by exact Fm.
  pose proof (@wf_prog_ok _ P entry W) as Po. change (map resolve_fn P) with Q in Po.
  assert (Qst : forall n h, find_fn Q n = Some h -> Stat h) by (intros n h; apply (@find_resolved P)).
  destruct (@root_typed _ P entry m W Fm') as (_ & Bo & Pm). change (map resolve_fn P) with Q in Bo.
  unfold log_of, urun. change (find_fn Q entry) with (find_fn (res_prog P) entry). rewrite Fm.
  assert (En : env_for Q m = mkEnv [] [] [] None (frame_ti Q m) (ret m)) by (unfold env_for; rewrite Pm; reflexivity). rewrite En.
  assert (O : OK lo [] [] (groot m) (nid (init_stn (snum_prog Q) chs))).
  { split; [constructor|]. split; [intros k x []|]. split; [apply le_n|constructor]. }
  assert (F : Frm [] 0 (mkEnv [] [] [] None (frame_ti Q m) (ret m)) (vm (groot m)) (vstack (groot m))).
  { split; [split; [intros ? ? []|intros ? ? []]|constructor]. }
  assert (Bb : Forall (body_ok Q (infer Q m) (ret m)) (body m)).
  { apply body_ok_blk. exact Bo. }
  assert (Nl : nolet_l (body m)) by exact (st_nolet (Qst _ _ Fm)).
  destruct (proj2 (@stmt_names Q lo Po Qst fuel) (body m) 0 1 0 fuel [] _ _ _ (groot m) (init_stn (snum_prog Q) chs) [] [] Bb Nl O F (Forall_nil _))
    as (G & _ & N & S & Lg & _).
  exists G. split; [exact N|]. split; [exact S|]. apply Forall_rev. exact Lg. Qed.

(** [H_name]: two loci of the log with one cell have one static base *)
Theorem name_of : forall P entry m fuel chs, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  forall x1 x2 l1 l2 b1 b2 p1 p2, In x1 (log_of (res_prog P) entry fuel chs) -> In x2 (log_of (res_prog P) entry fuel chs) ->
  loc_is (snum_prog (res_prog P)) (efr x1) (evms x1) l1 b1 p1 = true ->
  loc_is (snum_prog (res_prog P)) (efr x2) (evms x2) l2 b2 p2 = true -> fst l1 = fst l2 -> b1 = b2.
Proof.
  intros P entry m fuel chs W Fm x1 x2 l1 l2 b1 b2 p1 p2 I1 I2 H1 H2 E.
  destruct (@run_names P entry m fuel chs W Fm) as (G & Nd & Sh & Lg).
  set (sn := snum_prog (res_prog P)) in *.
  assert (Cls : forall x l b p, In x (log_of (res_prog P) entry fuel chs) -> loc_is sn (efr x) (evms x) l b p = true ->
            (b = BStat /\ Nat.even (fst l) = true /\ fst l <= 2 * (2 + sn)) \/
            (exists f v c, b = BVar f v /\ fst l = vobj c /\ In (fst l, (f,v)) G) \/
            (exists f o i, b = BObj f o /\ fst l = oobj i /\ 2 + sn < i /\ In (fst l, (f,o)) G)).
  { intros x l b p Ix H. unfold loc_is in H. apply andb_prop in H as [_ H].
    unfold LogB in Lg. rewrite Forall_forall in Lg. destruct (Lg x Ix) as [Len Fb]. rewrite Forall_forall in Fb.
    destruct b as [|f v|f o].
    - left. apply andb_prop in H as [A B]. apply Nat.leb_le in B. auto.
    - right. left. apply existsb_exists in H as ([[fr e] vm_] & I & H). cbn [fst snd] in H. apply andb_prop in H as [A B].
      apply Nat.eqb_eq in A. subst fr. destruct (alook vm_ v) as [c|] eqn:C; [|discriminate B]. apply Nat.eqb_eq in B.
      destruct (Fb _ I) as [Bm _]. cbn [fst snd] in Bm. exists f, v, c. split; [reflexivity|]. split; [exact B|]. rewrite B. exact (Bm v c (alook_In _ _ C)).
    - right. right. apply existsb_exists in H as ([fr e] & I & H). cbn [fst snd] in H. apply andb_prop in H as [A B].
      apply Nat.eqb_eq in A. subst fr. destruct (alook (eo e) o) as [i|] eqn:C; [|discriminate B]. apply Nat.eqb_eq in B.
      assert (Ip : exists vm_, In ((f,e),vm_) (combine (efr x) (evms x))).
      { clear - I Len. revert I Len. generalize (evms x). induction (efr x) as [|a r IH]; intros l I Len; [destruct I|].
        destruct l as [|y l]; [discriminate Len|]. destruct I as [->|I]; [exists y; left; reflexivity|].
        destruct (IH l I ltac:(cbn in Len; lia)) as (v & H). exists v. right. exact H. }
      destruct Ip as (vm_ & Ip). destruct (Fb _ Ip) as [_ Bo]. cbn [fst snd] in Bo.
      pose proof (Bo o i (alook_In _ _ C)) as K.
      exists f, o, i. split; [reflexivity|]. split; [exact B|]. split; [|rewrite B; exact K].
      destruct (Sh _ _ K) as [(c & Q)|(j & Q & L)]; [unfold oobj, vobj in Q; lia|unfold oobj in Q; lia]. }
  destruct (Cls _ _ _ _ I1 H1) as [(-> & Ev1 & Le1)|[(f1 & v1 & c1 & -> & Q1 & K1)|(f1 & o1 & i1 & -> & Q1 & L1 & K1)]];
  destruct (Cls _ _ _ _ I2 H2) as [(-> & Ev2 & Le2)|[(f2 & v2 & c2 & -> & Q2 & K2)|(f2 & o2 & i2 & -> & Q2 & L2 & K2)]]; try reflexivity.
  - exfalso. rewrite E, Q2 in Ev1. unfold vobj in Ev1. rewrite Nat.add_1_r, Nat.even_succ, Nat.odd_mul in Ev1. discriminate Ev1.
  - exfalso. unfold oobj in Q2. lia.
  - exfalso. rewrite <- E, Q1 in Ev2. unfold vobj in Ev2. rewrite Nat.add_1_r, Nat.even_succ, Nat.odd_mul in Ev2. discriminate Ev2.
  - rewrite E in K1. pose proof (@nodup_fun _ _ _ _ Nd K1 K2) as X. congruence.
  - exfalso. rewrite E, Q2 in Q1. unfold oobj, vobj in Q1. lia.
  - exfalso. unfold oobj in Q1. lia.
  - exfalso. rewrite E, Q2 in Q1. unfold oobj, vobj in Q1. lia.
  - rewrite E in K1. pose proof (@nodup_fun _ _ _ _ Nd K1 K2) as X. congruence.
Qed.
End WithTable.

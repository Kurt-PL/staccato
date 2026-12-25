(** RunEdgesInFacts.v -- the edges that the steps of a run ask for ([RunEdges.needsT], calls unfolded) are among those of [UnfoldedFacts.facts_u]:
    [needsT_in_facts].  The walk of [Rule] only adds edges; its numbers are those of [WalkCounters.v]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract UnfoldedFacts OriginGhost OriginInvEdges OriginInv OriginInvPlaces OriginInvSteps RunKinds RunEdges.
From Staccato Require TokenGhost WalkCounters.
From Staccato Require Resolve.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition mono (w w':facts) : Prop := incl (fE_ w) (fE_ w').
Lemma mono_refl : forall w, mono w w. Proof. intros w x H. exact H. Qed.
Lemma mono_trans : forall a b c, mono a b -> mono b c -> mono a c. Proof. intros a b c H K x X. apply K, H, X. Qed.
Lemma mono_eq : forall w w', fE_ w' = fE_ w -> mono w w'. Proof. intros w w' H x X. rewrite H. exact X. Qed.
Lemma with_E_mono : forall e w, mono w (with_E e w) /\ incl e (fE_ (with_E e w)).
Proof. intros e w. split; intros x X; cbn [with_E fE_]; apply in_or_app; auto. Qed.
Lemma s1_define_E : forall F w v F' w', s1_define F w v = (F', w') -> ffid F' = ffid F /\ fty F' = fty F /\ fE_ w' = fE_ w /\ fret F' = fret F /\ fR F' = fR F.
Proof. intros F w v F' w' H. unfold s1_define in H. destruct (smem_ v (fdefd F)); injection H as <- <-; repeat split. Qed.
Lemma recvs_E : forall R l F0 w0, let '(F1, x1) := fold_left (recv_one R) l (F0, w0) in
  ffid F1 = ffid F0 /\ fty F1 = fty F0 /\ fret F1 = fret F0 /\ fR F1 = fR F0 /\ incl (fE_ w0) (fE_ x1)
  /\ (forall vv, In vv l -> incl (of_value (vtype F0 vv) (s3_copy (nodes R) (vnodes F0 vv))) (fE_ x1)).
Proof. intros R. induction l as [|x r IH]; intros F0 w0.
  - cbn [fold_left]. repeat split; [apply incl_refl|intros vv []].
  - cbn [fold_left]. unfold recv_one at 2. destruct (s1_define F0 w0 x) as [F2 w2] eqn:D. apply s1_define_E in D as (D1 & D2 & D3 & D4 & D5).
    set (w3 := with_E _ w2). pose proof (IH F2 w3) as Q. destruct (fold_left (recv_one R) r (F2, w3)) as [F1 x1].
    destruct Q as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    assert (I3 : incl (fE_ w0) (fE_ w3)) by (intros z Z; unfold w3; cbn [with_E fE_]; apply in_or_app; left; rewrite D3; exact Z).
    split; [exact (incl_tran I3 Q5)|]. intros vv [<-|Iv].
    + intros z Z. apply Q5. unfold w3. cbn [with_E fE_]. apply in_or_app. right.
      replace (vtype F2 x) with (vtype F0 x) by (unfold vtype; rewrite D2; reflexivity).
      replace (vnodes F2 x) with (vnodes F0 x) by (unfold vnodes, vhid; rewrite D1; reflexivity). exact Z.
    + intros z Z. apply (Q6 vv Iv).
      replace (vtype F2 vv) with (vtype F0 vv) by (unfold vtype; rewrite D2; reflexivity).
      replace (vnodes F2 vv) with (vnodes F0 vv) by (unfold vnodes, vhid; rewrite D1; reflexivity). exact Z. Qed.
Lemma s1_decay_E : forall F w v d n b, fE_ (s1_decay F w v d n b) = fE_ w.
Proof. intros. unfold s1_decay. destruct (vtype F v) as [[| |[] ?]|]; try reflexivity; destruct d as [[| |[] ?]|]; reflexivity. Qed.
Lemma s3_put_E : forall F w u d c b, fE_ (s3_put F w u d c b) = fE_ w ++ of_value d (put_edges (vnodes F u) c).
Proof. intros. unfold s3_put. rewrite s1_decay_E. reflexivity. Qed.
Lemma reads_E : forall b l w, fE_ (fold_left (fun w q => acc w b q MR) l w) = fE_ w.
Proof. intros b. induction l as [|q r IH]; intro w; [reflexivity|]. cbn [fold_left]. rewrite IH. reflexivity. Qed.

Lemma resolve_nodes : forall fr F w pl, ffid F = fr -> rcont (s4_resolve F w pl) = rcont_of fr pl /\ rthru (s4_resolve F w pl) = rthru_of fr pl.
Proof. intros fr F w pl Fz. induction pl as [o p|v p|c IH p]; cbn [s4_resolve rcont_of rthru_of].
  - destruct (isstatn o); cbn [rcont rthru]; rewrite ?Fz; auto.
  - cbn [rcont rthru]. unfold vhid. rewrite Fz. auto.
  - destruct IH as (A & B). cbn [rcont rthru]. rewrite A, B. auto. Qed.

Definition FrOk (T:tinfo) (rt:option ty) (fr:nat) (Rh:hid) (F:frame) : Prop := ffid F = fr /\ fty F = T /\ fret F = rt /\ fR F = Some Rh.

Lemma leaf_good : forall dt call st rest b T rt fr Rh F w F' w', FrOk T rt fr Rh F -> leaf st = true ->
  s_leaf dt call st rest b F w = (F', w') -> FrOk T rt fr Rh F' /\ mono w w' /\ incl (needsO fr (Rule.V Rh 0) T rt st) (fE_ w').
Proof.
  intros dt call st rest b T rt fr Rh F w F' w' Fo L H. pose proof Fo as (Fz & Ty & Rt0 & Rr). set (Rn := Rule.V Rh 0).
  assert (Same : forall x, fE_ x = fE_ w -> needsO fr Rn T rt st = [] -> FrOk T rt fr Rh F /\ mono w x /\ incl (needsO fr Rn T rt st) (fE_ x)).
  { intros x Q N. rewrite N. split; [exact Fo|]. split; [apply mono_eq, Q|intros y []]. }
  assert (Def : forall x v, fE_ x = fE_ w -> needsO fr Rn T rt st = [] -> s1_define F x v = (F', w') ->
     FrOk T rt fr Rh F' /\ mono w w' /\ incl (needsO fr Rn T rt st) (fE_ w')).
  { intros x v Q N D. apply s1_define_E in D as (D1 & D2 & D3 & D4 & D5). rewrite N. split; [repeat split; congruence|].
    split; [apply mono_eq; congruence|intros y []]. }
  destruct st; try discriminate L; cbn [s_leaf] in H.
  - (* SObj *) injection H as <- <-. split; [exact Fo|]. split; [|intros y []]. apply mono_eq. apply (note_obj_inv (fun x => fE_ x = fE_ w)); auto.
  - (* SSetk *) injection H as <- <-. apply Same; reflexivity.
  - (* SRead *) injection H as <- <-. apply Same; reflexivity.
  - (* SRef *)
    destruct (@resolve_nodes fr F w p Fz) as (Rc & Rtt).
    destruct k.
    4: { eapply Def; [|reflexivity|exact H]. unfold s7_read_through. apply reads_E. }
    all: cbv zeta in H;
      match type of H with context [s1_define ?FF ?x ?vv] => destruct (s1_define FF x vv) as [F1 x1] eqn:D;
        assert (Ex : fE_ x = fE_ w) by (repeat match goal with |- context [match ?m with _ => _ end] => destruct m end; reflexivity) end;
      apply s1_define_E in D as (D1 & D2 & D3 & D4 & D5); injection H as <- <-;
      (split; [repeat split; congruence|]);
      unfold needsO, mono; cbn [s4_hold with_H with_E fE_]; unfold vhid; rewrite D1, Fz, Rc, Rtt, D3, Ex;
      (split; [intros y Y; rewrite <- !app_assoc; apply in_or_app; left; exact Y
              |intros y Y; apply in_app_or in Y as [Y|Y]; apply in_or_app; left; apply in_or_app; [left; apply in_or_app; right; exact Y|right; exact Y]]).
  - (* SCopy *)
    destruct (s1_define F (s9_moveread F w w0 (vtype F v)) v) as [F1 x1] eqn:D. apply s1_define_E in D as (D1 & D2 & D3 & D4 & D5).
    injection H as <- <-. split; [repeat split; congruence|].
    assert (Q : fE_ (s3_put F1 x1 w0 (vtype F1 v) (Rule.V (vhid F1 v) 0) b) = fE_ w ++ needsO fr Rn T rt (SCopy v w0)).
    { rewrite s3_put_E, D3. unfold needsO, of_value, vtype. rewrite D2, Ty. unfold put_edges, vnodes, vhid. cbn [nd V Nat.eqb]. rewrite D1, Fz.
      destruct (carries (tlookup (vars T) v)); reflexivity. }
    unfold mono. rewrite Q. split; intros y Y; apply in_or_app; auto.
  - (* SLoad *)
    destruct (@resolve_nodes fr F w p Fz) as (Rc & Rtt). cbv zeta in H.
    match type of H with context [s1_define ?FF ?x ?vv] => destruct (s1_define FF x vv) as [F1 x1] eqn:D; assert (Ex : fE_ x = fE_ w) by (repeat match goal with |- context [if ?c then with_bad w else w] => destruct c end; reflexivity) end.
    apply s1_define_E in D as (D1 & D2 & D3 & D4 & D5). rewrite Ex in D3.
    set (cpy := if carries (tlookup (vars T) v) then s3_copy (view (rcont_of fr p)) (view (Rule.V (HVar fr v) 0)) else []).
    assert (Q : fE_ (with_E (of_value (vtype F v) (s3_copy (view (rcont (s4_resolve F w p))) (vnodes F1 v))) x1) = fE_ w ++ cpy).
    { cbn [with_E fE_]. rewrite D3, Rc. unfold cpy, of_value, vtype, vnodes, vhid. rewrite Ty, D1, Fz. destruct (carries (tlookup (vars T) v)); reflexivity. }
    assert (N : needsO fr Rn T rt (SLoad v p) = cpy ++ if decays_ty (place_ty T p) (tlookup (vars T) v) then s3_through (rthru_of fr p) (Rule.V (HVar fr v) 0) else []) by reflexivity.
    set (W1 := with_E (of_value (vtype F v) (s3_copy (view (rcont (s4_resolve F w p))) (vnodes F1 v))) x1) in *.
    assert (Dv : vtype F v = tlookup (vars T) v) by (unfold vtype; rewrite Ty; reflexivity).
    rewrite Ty, Dv in H.
    destruct (decays_ty (place_ty T p) (tlookup (vars T) v)) eqn:Dc.
    + assert (N2 : needsO fr Rn T rt (SLoad v p) = cpy ++ s3_through (rthru_of fr p) (Rule.V (HVar fr v) 0)).
      { exact N. }
      assert (E1 : F' = F1 /\ fE_ w' = fE_ W1 ++ s3_through (rthru (s4_resolve F w p)) (Rule.V (vhid F1 v) 0)).
      { injection H as <- <-. split; reflexivity. }
      destruct E1 as (-> & E1). split; [repeat split; congruence|]. unfold mono. rewrite E1, Q, Rtt. unfold vhid. rewrite D1, Fz, <- app_assoc, N2.
      split; intros y Y; apply in_or_app; auto.
    + assert (N2 : needsO fr Rn T rt (SLoad v p) = cpy).
      { rewrite N. apply app_nil_r. }
      assert (E1 : F' = F1 /\ w' = W1).
      { injection H as <- <-. split; reflexivity. }
      destruct E1 as (-> & ->). split; [repeat split; congruence|]. unfold mono. rewrite Q, N2.
      split; intros y Y; apply in_or_app; auto.
  - (* SStore *)
    injection H as <- <-. split; [exact Fo|].
    match goal with |- context [s3_put F ?x ?u ?d ?c b] => assert (Q : fE_ (s3_put F x u d c b) = fE_ w ++ needsO fr Rn T rt (SStore p w0)) end.
    { rewrite s3_put_E. cbn [s9_moveread acc with_A fE_].
      match goal with |- context [rcont (s4_resolve F ?x p)] => destruct (@resolve_nodes fr F x p Fz) as (Rc & _); rewrite Rc end.
      rewrite Ty. unfold needsO, of_value, vnodes, vhid. rewrite Fz.
      destruct (carries (place_ty T p)); reflexivity. }
    unfold mono. rewrite Q. split; intros y Y; apply in_or_app; auto.
  - (* SGst *)
    injection H as <- <-. split; [exact Fo|].
    match goal with |- context [s3_put F ?x ?u ?d ?c b] => assert (Q : fE_ (s3_put F x u d c b) = fE_ w ++ needsO fr Rn T rt (SGst w0)) end.
    { rewrite s3_put_E. cbn [s9_moveread acc with_A fE_]. unfold needsO, of_value, vnodes, vhid. rewrite Fz. reflexivity. }
    unfold mono. rewrite Q. split; intros y Y; apply in_or_app; auto.
  - (* SGld *)
    destruct (s1_define F (acc w Rule.BStat [] MR) v) as [F1 x1] eqn:D. apply s1_define_E in D as (D1 & D2 & D3 & D4 & D5). injection H as <- <-.
    split; [repeat split; congruence|].
    assert (Q : fE_ (with_E (s3_copy STAT (vnodes F1 v)) x1) = fE_ w ++ needsO fr Rn T rt (SGld v)).
    { cbn [with_E fE_]. rewrite D3. unfold needsO, vnodes, vhid. rewrite D1, Fz. reflexivity. }
    unfold mono. rewrite Q. split; intros y Y; apply in_or_app; auto.
  - (* SLit *) eapply Def; [|reflexivity|exact H]. reflexivity.
  - (* SUnm *) eapply Def; [|reflexivity|exact H]. reflexivity.
  - (* SRaw *) eapply Def; [|reflexivity|exact H]. reflexivity.
  - (* SMng *) eapply Def; [|reflexivity|exact H]. reflexivity.
  - (* SAcc *) injection H as <- <-. apply Same; [match goal with x : Syntax.amode |- _ => destruct x end; try reflexivity; match goal with |- context [if ?c then with_bad w else w] => destruct c end; reflexivity|reflexivity].
  - (* SRet *) injection H as <- <-. split; [exact Fo|]. cbn [with_alt fE_].
    assert (Q : forall l w0, fE_ (fold_left (ret_one F b) l w0)
              = fE_ w0 ++ flat_map (fun iw => if carries (ret_ty rt (fst iw)) then s3_copy (view (V (HVar fr (snd iw)) 0)) (view Rn) else []) l).
    { induction l as [|iv r IH]; intro w0; [cbn; rewrite app_nil_r; reflexivity|]. cbn [fold_left flat_map]. rewrite IH.
      assert (Q1 : fE_ (ret_one F b w0 iv) = fE_ w0 ++ (if carries (ret_ty rt (fst iv)) then s3_copy (view (V (HVar fr (snd iv)) 0)) (view Rn) else [])).
      { unfold ret_one. cbv zeta. rewrite Rr, s3_put_E. cbn [s9_moveread acc with_A fE_]. unfold of_value, vnodes, vhid. rewrite Fz.
        replace (fret F) with rt by (symmetry; first [exact Rt0|assumption]). destruct (carries (ret_ty rt (fst iv))); reflexivity. }
      rewrite Q1, <- app_assoc. reflexivity. }
    unfold mono. cbn [snd with_alt fE_]. rewrite (Q (enum vs) w). split; intros y Y; apply in_or_app; auto.
  - (* SRSet *) injection H as <- <-. apply Same; [reflexivity|reflexivity].
  - (* SRPut *) injection H as <- <-. apply Same; [reflexivity|reflexivity].
  - (* SRTake *) eapply Def; [|reflexivity|exact H]. reflexivity.
  - (* SKill *) injection H as <- <-. apply Same; [|reflexivity]. apply (end_obj_inv (fun x => fE_ x = fE_ w)); auto.
  - (* SDecl *) injection H as <- <-. apply Same; reflexivity.
  - (* SExit *) injection H as <- <-. apply Same; reflexivity.
Qed.

Lemma s5_ended_E : forall P F w b st rest decls, fE_ (s5_ended P F w b st rest decls) = fE_ w.
Proof. intros P F w b st rest decls. unfold s5_ended. revert w. induction decls as [|v r IH]; intro w; [reflexivity|].
  cbn [fold_left]. rewrite IH. destruct (ends_here P F st rest v); reflexivity. Qed.
Section W.
  Variable P : prog.
  Variable dt : nat -> bool.
  Variable d : nat.
  Variable call : caller.
  Hypothesis Cok : WalkCounters.call_ok P d call.
  (** what a call adds *)
  Hypothesis Call : forall F w v g args b F' w' T rt fr Rh, FrOk T rt fr Rh F -> call F w v g args b = (F', w') ->
    FrOk T rt fr Rh F' /\ mono w w' /\ incl (needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) (SCall v g args)) (fE_ w').

  Definition Good (T:tinfo) (rt:option ty) (fr:nat) (Rh:hid) (F F':frame) (w w':facts) (n m:nat) (es:list edge) : Prop :=
    FrOk T rt fr Rh F' /\ mono w w' /\ incl es (fE_ w') /\ fnf w' = fnf w + n /\ fcall F' = fcall F + m.
  Definition Ws (x:stmt) : Prop := forall b F w F' w' T rt fr Rh, FrOk T rt fr Rh F -> compound x = true ->
    walk_s P dt call x b F w = (F', w') ->
    Good T rt fr Rh F F' w w' (TokenGhost.nframes P d x) (TokenGhost.ncalls P x) (needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) x).

  Lemma nframes_decl : forall v t, TokenGhost.nframes P d (SDecl v t) = 0. Proof. intros. destruct d; reflexivity. Qed.
  Lemma list_good : forall l, Forall Ws l -> forall b decls F w F' w' T rt fr Rh, FrOk T rt fr Rh F ->
    walk_list P dt call (walk_s P dt call) l b decls F w = (F', w') ->
    Good T rt fr Rh F F' w w' (WalkCounters.nframesl P d l) (WalkCounters.ncallsl P l) (needsL P d fr (Rule.V Rh 0) T rt l (fnf w) (fcall F)).
  Proof. intros l Fa. induction Fa as [|x r Hx Hr IH]; intros b decls F w F' w' T rt fr Rh Fo H.
    - cbn [walk_list] in H. injection H as <- <-. split; [exact Fo|]. split; [apply mono_refl|]. split; [intros z []|]. cbn. lia.
    - assert (Join : forall F1 w1, Good T rt fr Rh F F1 w w1 (TokenGhost.nframes P d x) (TokenGhost.ncalls P x) (needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) x) ->
                Good T rt fr Rh F1 F' w1 w' (WalkCounters.nframesl P d r) (WalkCounters.ncallsl P r) (needsL P d fr (Rule.V Rh 0) T rt r (fnf w1) (fcall F1)) ->
                Good T rt fr Rh F F' w w' (WalkCounters.nframesl P d (x::r)) (WalkCounters.ncallsl P (x::r)) (needsL P d fr (Rule.V Rh 0) T rt (x::r) (fnf w) (fcall F))).
      { intros F1 w1 (A1 & B1 & C1 & D1 & E1) (A2 & B2 & C2 & D2 & E2). split; [exact A2|]. split; [exact (mono_trans B1 B2)|]. split.
        - intros z Z. cbn [needsL] in Z. apply in_app_or in Z as [Z|Z]; [apply B2, C1, Z|]. apply C2. rewrite D1, E1. exact Z.
        - unfold WalkCounters.nframesl, WalkCounters.ncallsl in *. cbn [fold_right]. lia. }
      destruct (match x with SDecl _ _ => true | _ => false end) eqn:Sd.
      { destruct x; try discriminate Sd. cbn [walk_list] in H.
        destruct (s5_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as [F1 w1] eqn:D.
        assert (Q : FrOk T rt fr Rh F1 /\ fE_ w1 = fE_ w /\ fnf w1 = fnf w /\ fcall F1 = fcall F).
        { unfold s5_declare in D. injection D as <- <-. split; [exact Fo|]. destruct (s5_early P F r v); repeat split. }
        destruct Q as (Q1 & Q3 & Q4 & Q5). apply (Join F1 w1); [|exact (IH _ _ _ _ _ _ _ _ _ _ Q1 H)].
        split; [exact Q1|]. split; [apply mono_eq, Q3|]. split; [destruct d; intros z []|]. rewrite nframes_decl. cbn [TokenGhost.ncalls]. lia. }
      destruct (compound x) eqn:Co.
      + assert (Eq : walk_list P dt call (walk_s P dt call) (x::r) b decls F w =
                   (let '(F1,w1) := walk_s P dt call x b F w in walk_list P dt call (walk_s P dt call) r b decls F1 (s5_ended P F1 w1 b x r decls)))
          by (destruct x; try discriminate Co; reflexivity).
        rewrite Eq in H. destruct (walk_s P dt call x b F w) as [F1 w1] eqn:X. pose proof (Hx _ _ _ _ _ _ _ _ _ Fo Co X) as G1.
        pose proof (IH _ _ _ _ _ _ _ _ _ _ (proj1 G1) H) as G2.
        set (w2 := s5_ended P F1 w1 b x r decls) in *.
        assert (S2 : fE_ w2 = fE_ w1) by apply s5_ended_E.
        assert (N2 : fnf w2 = fnf w1). { pose proof (WalkCounters.e_ended P F1 w1 b x r decls) as X0. pose proof (WalkCounters.ext_nf X0). unfold w2. lia. }
        apply (Join F1 w2); [|exact G2]. destruct G1 as (A1 & B1 & C1 & D1 & E1). split; [exact A1|].
        split; [exact (mono_trans B1 (mono_eq _ _ S2))|]. split; [rewrite S2; exact C1|]. split; [congruence|exact E1].
      + assert (L : (leaf x = true \/ exists v g args, x = SCall v g args)).
        { destruct x; try discriminate Co; try (left; reflexivity). right. eauto. }
        assert (Eq : walk_list P dt call (walk_s P dt call) (x::r) b decls F w =
                   (let '(F1,w1) := s_leaf dt call x r b F (s5_ended P F (tickw w) b x r decls) in walk_list P dt call (walk_s P dt call) r b decls F1 w1))
          by (destruct x; try discriminate Sd; try discriminate Co; reflexivity).
        rewrite Eq in H. set (w0 := s5_ended P F (tickw w) b x r decls) in *.
        assert (W0 : fE_ w0 = fE_ w) by (unfold w0; rewrite s5_ended_E; reflexivity).
        assert (N0 : fnf w0 = fnf w).
        { pose proof (WalkCounters.ext_nf (WalkCounters.e_ended P F (tickw w) b x r decls)) as X0. unfold w0. cbn [tickw fnf] in X0. lia. }
        pose proof (proj1 (WalkCounters.walk_all dt Cok x) Co r b F w0 Co) as Nm.
        destruct (s_leaf dt call x r b F w0) as [F1 w1] eqn:X.
        assert (Nm' : fnf w1 = fnf w0 + TokenGhost.nframes P d x /\ fcall F1 = fcall F + TokenGhost.ncalls P x).
        { destruct x; try discriminate Sd; destruct Nm as ((_ & Nc) & Ne); pose proof (WalkCounters.ext_nf Ne) as Nn; cbn [fst snd] in Nc, Nn; split; assumption. }
        pose proof (IH b decls F1 w1 F' w' T rt fr Rh) as G2.
        assert (G1 : FrOk T rt fr Rh F1 /\ mono w0 w1 /\ incl (needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) x) (fE_ w1)).
        { destruct L as [L|(v & g & args & ->)].
          - destruct (@leaf_good _ _ _ _ _ T rt fr Rh _ _ _ _ Fo L X) as (A & B & C). split; [exact A|]. split; [exact B|].
            rewrite needsT_leaf; [exact C|]. destruct x; try exact Logic.I; discriminate L || discriminate Sd.
          - cbn [s_leaf] in X. rewrite <- N0. eapply Call; eassumption. }
        destruct G1 as (A1 & B1 & C1).
        apply (Join F1 w1); [|exact (G2 A1 H)]. split; [exact A1|]. split; [intros z Z; apply B1; rewrite W0; exact Z|]. split; [exact C1|].
        destruct Nm'. split; [congruence|assumption]. Qed.

  Definition subw (b:nat) (lp:bool) (l:list stmt) (F:frame) (w:facts) : frame * facts :=
    let i := fnblk w in let w0 := open_blk (Some b) lp (S (fpos w)) w in
    let '(F1, w1) := walk_list P dt call (walk_s P dt call) l i [] F w0 in (F1, close_blk i w1).
  Theorem walk_good : forall x, Ws x.
  Proof.
    assert (Sub : forall l, Forall Ws l -> forall lp b F w F' w' T rt fr Rh, FrOk T rt fr Rh F -> subw b lp l F w = (F', w') ->
      Good T rt fr Rh F F' w w' (WalkCounters.nframesl P d l) (WalkCounters.ncallsl P l) (needsL P d fr (Rule.V Rh 0) T rt l (fnf w) (fcall F))).
    { intros l Fa lp b F w F' w' T rt fr Rh Fo H. unfold subw in H. cbv zeta in H.
      match type of H with context [walk_list ?a ?b0 ?c ?d0 ?e ?f ?g ?h ?w0] => destruct (walk_list a b0 c d0 e f g h w0) as [F1 w1] eqn:X end.
      injection H as <- <-. eapply list_good in X; [|exact Fa|exact Fo]. destruct X as (A & C1 & D & N1 & M1).
      assert (M : mono w1 (close_blk (fnblk w) w1)) by (apply mono_eq; reflexivity).
      split; [exact A|]. split; [intros y Y; apply M, C1; exact Y|]. split; [intros z Z; apply M, D; exact Z|]. split; [|exact M1].
      cbn [close_blk fnf]. cbn [open_blk fnf] in N1. lia. }
    refine (Resolve.stmt_ind2 Ws _ _ _ _ _).
    - intros a c Ha Hc b F w F' w' T rt fr Rh Fo _ H.
      assert (Q : walk_s P dt call (SIf a c) b F w = (let '(F1, w1) := subw b false a F w in
                  let '(F2, w2) := subw b false c F1 w1 in (F2, with_alt (Also (fpos w) (fpos w1)) (with_alt (Goto (pred (fpos w1)) (fpos w2)) w2)))).
      { cbn [walk_s]. cbv zeta. unfold subw. cbv zeta.
        destruct (walk_list P dt call (walk_s P dt call) a (fnblk w) [] F _) as [G1 v1].
        destruct (walk_list P dt call (walk_s P dt call) c _ [] _ _) as [G2 v2]. reflexivity. }
      rewrite Q in H. destruct (subw b false a F w) as [F1 w1] eqn:X1.
      destruct (subw b false c F1 w1) as [F2 w2] eqn:X2. injection H as <- <-. do 2 WalkCounters.drop_alt. rename X2 into H.
      destruct (Sub a Ha false b F w F1 w1 T rt fr Rh Fo X1) as (A1 & C1 & D1 & N1 & M1).
      destruct (Sub c Hc false b F1 w1 F2 w2 T rt fr Rh A1 H) as (A2 & C2 & D2 & N2 & M2).
      assert (Na : TokenGhost.nframes P d (SIf a c) = WalkCounters.nframesl P d a + WalkCounters.nframesl P d c) by apply WalkCounters.nframes_sif.
      assert (Nc : TokenGhost.ncalls P (SIf a c) = WalkCounters.ncallsl P a + WalkCounters.ncallsl P c) by (rewrite <- !WalkCounters.ncalls_go; reflexivity).
      split; [exact A2|]. split; [exact (mono_trans C1 C2)|]. split; [|rewrite Na, Nc; lia].
      rewrite needsT_if. intros z Z. apply in_app_or in Z as [Z|Z]; [apply C2, D1, Z|]. apply D2. rewrite N1, M1.
      assert (Tf : forall l, (fix tf (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.nframes P d y + tf r end) l = WalkCounters.nframesl P d l).
      { induction l as [|y r IHl]; [reflexivity|]. unfold WalkCounters.nframesl in *. cbn [fold_right]. rewrite IHl. reflexivity. }
      assert (Tc : forall l, (fix tc (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.ncalls P y + tc r end) l = WalkCounters.ncallsl P l).
      { induction l as [|y r IHl]; [reflexivity|]. unfold WalkCounters.ncallsl in *. cbn [fold_right]. rewrite IHl. reflexivity. }
      rewrite Tf, Tc in Z. exact Z.
    - intros c Hc b F w F' w' T rt fr Rh Fo _ H. rewrite needsT_loop.
      assert (Na : TokenGhost.nframes P d (SLoop c) = WalkCounters.nframesl P d c) by apply WalkCounters.nframes_sloop.
      assert (Nc : TokenGhost.ncalls P (SLoop c) = WalkCounters.ncallsl P c) by (rewrite <- !WalkCounters.ncalls_go; reflexivity).
      rewrite Na, Nc. change (walk_s P dt call (SLoop c) b F w) with (let '(G,u) := subw b true c F w in (G, with_alt (Also (fpos w) (fpos u)) u)) in H.
      destruct (subw b true c F w) as [G u] eqn:X. injection H as <- <-. exact (Sub c Hc true b F w G u T rt fr Rh Fo X).
    - intros c Hc b F w F' w' T rt fr Rh Fo _ H. rewrite needsT_blk.
      assert (Na : TokenGhost.nframes P d (SBlk c) = WalkCounters.nframesl P d c) by apply WalkCounters.nframes_sblk.
      assert (Nc : TokenGhost.ncalls P (SBlk c) = WalkCounters.ncallsl P c) by (rewrite <- !WalkCounters.ncalls_go; reflexivity).
      rewrite Na, Nc. exact (Sub c Hc false b F w F' w' T rt fr Rh Fo H).
    - intros x Hx b F w F' w' T rt fr Rh _ Co _. destruct x; try contradiction; discriminate Co.
    - intros l c Hc b F w F' w' T rt fr Rh Fo _ H.
      change (walk_s P dt call (SLab l c) b F w) with
        (let '(G,u) := walk_s P dt call (SBlk c) b F w in (G, with_alt (Catch (fnblk w) (ffid G) (Some l) (fpos u)) u)) in H.
      destruct (walk_s P dt call (SBlk c) b F w) as [G u] eqn:X.
      injection H as <- <-.
      pose proof (Hc b F w G u T rt fr Rh Fo eq_refl X) as (K1 & K2 & K3 & K4 & K5).
      assert (Nf : TokenGhost.nframes P d (SLab l c) = TokenGhost.nframes P d (SBlk c)) by (destruct d; reflexivity).
      assert (Nc : TokenGhost.ncalls P (SLab l c) = TokenGhost.ncalls P (SBlk c)) by reflexivity.
      assert (Ne : needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) (SLab l c) = needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) (SBlk c)) by (destruct d; reflexivity).
      split; [exact K1|]. split; [exact K2|]. rewrite Nf, Nc, Ne. repeat split; assumption. Qed.
End W.

(** the parameters and their edges do not touch the frame's number, typing and result *)
Lemma declare_params_frame : forall P g b F w F' w', declare_params P g b F w = (F', w') -> ffid F' = ffid F /\ fty F' = fty F /\ fret F' = fret F /\ fR F' = fR F.
Proof. intros P g b F w F' w' H. unfold declare_params in H. revert F w H. induction (params g) as [|p r IH]; intros F w H; cbn [fold_left] in H.
  - injection H as <- <-. auto.
  - match type of H with fold_left _ _ ?X = _ => destruct X as [F1 w1] eqn:E end. destruct (IH _ _ H) as (A & B & C & D).
    unfold s5_declare in E. injection E as <- <-. cbn [fr_def fr_var ffid fty fret fR] in A, B, C, D. auto. Qed.

(* ---------- the call unfolded ---------- *)
Lemma alook_args : forall (fr n:nat) (l:list (nat*ty*nat)) p, (exists pa, In pa l /\ fst (fst pa) = p) ->
  alook_ (map (fun pa => (fst (fst pa), HArg fr n (fst (fst pa)))) l) p = Some (HArg fr n p).
Proof. intros fr n l p. unfold alook_. induction l as [|x r IH]; intros (pa & I & Q); [destruct I|]. cbn [map find fst].
  destruct (Nat.eqb_spec (fst (fst x)) p) as [->|N]; [reflexivity|]. apply IH. destruct I as [<-|I]; [contradiction|eauto]. Qed.
Lemma args_fold : forall F (n t b:nat) (l:list (nat*ty*nat)) w,
  let f := fun w (pa:nat*ty*nat) => let '((p,pt),a) := pa in let ha := HArg (ffid F) n p in
             let w := s9_moveread F w a (Some pt) in let w := with_C (mkC ha t (inr (Some t)) None) w in
             s3_put F w a (Some pt) (Rule.V ha 0) b in
  mono w (fold_left f l w) /\ fnf (fold_left f l w) = fnf w /\
  forall pa, In pa l -> carries (Some (snd (fst pa))) = true ->
    incl (s3_copy (view (Rule.V (HVar (ffid F) (snd pa)) 0)) (view (Rule.V (HArg (ffid F) n (fst (fst pa))) 0))) (fE_ (fold_left f l w)).
Proof. intros F n t b l w f. revert w. induction l as [|x r IH]; intro w; cbn [fold_left].
  - split; [apply mono_refl|]. split; [reflexivity|intros pa []].
  - destruct x as [[p pt] a].
    assert (S : fE_ (f w ((p,pt),a)) = fE_ w ++ of_value (Some pt) (s3_copy (view (Rule.V (HVar (ffid F) a) 0)) (view (Rule.V (HArg (ffid F) n p) 0)))
                /\ fnf (f w ((p,pt),a)) = fnf w).
    { unfold f. cbv zeta. split; [rewrite s3_put_E; reflexivity|].
      pose proof (WalkCounters.ext_nf (WalkCounters.e_put F (with_C (mkC (HArg (ffid F) n p) t (inr (Some t)) None) (s9_moveread F w a (Some pt))) a (Some pt) (Rule.V (HArg (ffid F) n p) 0) b)) as X.
      rewrite X. cbn [with_C fnf s9_moveread acc with_A]. lia. }
    destruct S as (S1 & S2). destruct (IH (f w ((p,pt),a))) as (A & B & C). split.
    + intros z Z. apply A. rewrite S1. apply in_or_app. left. exact Z.
    + split; [congruence|]. intros pa [<-|I] Cr; [|exact (C pa I Cr)]. cbn [fst snd] in *. intros z Z. apply A. rewrite S1. apply in_or_app. right.
      unfold of_value. rewrite Cr. exact Z. Qed.
Lemma copy_fold : forall (A:list (nat*hid)) (G:frame) (l:list (nat*ty)) w,
  let f := fun w (p:nat*ty) => match alook_ A (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end in
  mono w (fold_left f l w) /\ fnf (fold_left f l w) = fnf w /\
  forall p ha, In p l -> alook_ A (fst p) = Some ha -> incl (s3_copy (nodes ha) (vnodes G (fst p))) (fE_ (fold_left f l w)).
Proof. intros A G l w f. revert w. induction l as [|x r IH]; intro w; cbn [fold_left].
  - split; [apply mono_refl|]. split; [reflexivity|intros p ha []].
  - assert (S : mono w (f w x) /\ fnf (f w x) = fnf w).
    { unfold f. destruct (alook_ A (fst x)); [split; [apply with_E_mono|reflexivity]|split; [apply mono_refl|reflexivity]]. }
    destruct S as (S1 & S2). destruct (IH (f w x)) as (M & N & C). split; [exact (mono_trans S1 M)|]. split; [congruence|].
    intros p ha [<-|I] Q; [|exact (C p ha I Q)]. intros z Z. apply M. unfold f. rewrite Q. apply with_E_mono, Z. Qed.

Theorem call_good : forall P dt d F w v g args b F' w' T rt fr Rh, FrOk T rt fr Rh F -> call_u P dt d F w v g args b = (F', w') ->
  FrOk T rt fr Rh F' /\ mono w w' /\ incl (needsT P d fr (Rule.V Rh 0) T rt (fnf w) (fcall F) (SCall v g args)) (fE_ w').
Proof.
  intros P dt. induction d as [|d IH]; intros F w v g args b F' w' T rt fr Rh Fo H; pose proof (WalkCounters.call_u_ok P dt) as Cok.
  - (* not unfolded: nothing is asked *)
    assert (Nd : needsT P 0 fr (Rule.V Rh 0) T rt (fnf w) (fcall F) (SCall v g args) = []) by apply needs_depth0.
    rewrite Nd. specialize (Cok 0 F w v g args b). cbn beta in Cok. rewrite H in Cok. destruct Cok as (_ & Ex). cbn [snd] in Ex.
    split; [|split; [intros z Z; destruct (WalkCounters.ext_E Ex) as (y & ->); apply in_or_app; left; exact Z|intros z []]].
    cbn [call_u] in H. destruct (find_fn P g) as [h|]; [|injection H as <- <-; exact Fo]. cbv zeta in H.
    match type of H with fold_left (recv_one ?R0) ?l (?F0, ?w0) = _ => pose proof (@recvs_E R0 l F0 w0) as Q; rewrite H in Q end.
    destruct Q as (Q1 & Q2 & Q3 & Q4 & _ & _). destruct Fo as (A & B & C & E0). repeat split; cbn [fr_call ffid fty fret fR] in *; congruence.
  - cbn [call_s] in H. destruct (find_fn P g) as [h|] eqn:Fg.
    2: { injection H as <- <-. split; [exact Fo|]. split; [apply mono_eq; reflexivity|]. cbn [needsT]. rewrite Fg. intros z []. }
    cbv zeta in H. change (st_never g (fstack F)) with false in H. cbv iota in H. erewrite needsT_call by exact Fg. pose proof Fo as (Fz & Ty & Rt0 & Rr).
    set (pa := combine (params h) args) in *. set (n := fcall F) in *.
    match type of H with context [new_frame ?x] => set (wa := x) in * end.
    assert (Wa : mono w wa /\ fnf wa = fnf w /\ forall q, In q pa -> carries (Some (snd (fst q))) = true ->
              incl (s3_copy (view (Rule.V (HVar fr (snd q)) 0)) (view (Rule.V (HArg fr n (fst (fst q))) 0))) (fE_ wa)).
    { unfold wa. match goal with |- context [fold_left _ pa ?x] => set (wx := x) end.
      assert (Wx : fE_ wx = fE_ w /\ fnf wx = fnf w) by (unfold wx; match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity).
      destruct (@args_fold F n (fpos w) b pa wx) as (A & B & C). split; [|split].
      - intros z Z. apply A. rewrite (proj1 Wx). exact Z.
      - exact (eq_trans B (proj2 Wx)).
      - intros q I Cr. rewrite <- Fz. exact (C q I Cr). }
    destruct Wa as (Wm & Wn & Wc).
    match type of H with context [declare_params P h ?i ?G ?x] => set (G0 := G) in *; set (wc := x) in *; set (bi := i) in * end.
    destruct (declare_params P h bi G0 wc) as [G1 wd] eqn:Dp.
    pose proof (declare_params_frame _ _ _ _ _ Dp) as (Df & Dt & Dr & DR).
    pose proof (WalkCounters.e_params P h bi G0 wc) as Ep. rewrite Dp in Ep. destruct Ep as ((_ & Dc) & De). cbn [fst snd] in Dc, De.
    assert (G1o : FrOk (infer P h) (ret h) (S (fnf w)) (HRes fr n) G1).
    { split; [rewrite Df; unfold G0, new_fr; cbn [ffid]; unfold wc; cbn [open_blk new_frame fnf]; f_equal; exact Wn|]. split; [rewrite Dt; reflexivity|]. split; [rewrite Dr; reflexivity|].
      rewrite DR. unfold G0, new_fr. cbn [fR]. rewrite Fz. reflexivity. }
    assert (Gc : fcall G1 = 1) by (rewrite Dc; unfold G0, new_fr; cbn [fcall]; lia).
    assert (Ncd : fnf wd = S (fnf w)). { rewrite (WalkCounters.ext_nf De). unfold wc. cbn [open_blk new_frame fnf]. rewrite Wn. lia. }
    assert (Ecd : mono wa wd). { intros z Z. destruct (WalkCounters.ext_E De) as (y & ->). apply in_or_app. left. exact Z. }
    match type of H with context [walk_body P dt ?cl (body h) bi ?ds G1 ?x] => set (we := x) in *; set (ds0 := ds) in * end.
    set (A0 := map (fun pa0 => (fst (fst pa0), HArg (ffid F) n (fst (fst pa0)))) (filter (fun pa0 => holder_ (snd (fst pa0))) pa)) in *.
    assert (We : mono wd we /\ fnf we = fnf wd /\ forall p ha, In p (params h) -> alook_ A0 (fst p) = Some ha ->
              incl (s3_copy (nodes ha) (vnodes G1 (fst p))) (fE_ we)).
    { unfold we. exact (copy_fold A0 G1 (params h) wd). }
    destruct We as (Em & En & Ec).
    assert (Fa : Forall (Ws P dt d (call_u P dt d) ) (body h)).
    { apply Forall_forall. intros x _. apply walk_good; [apply WalkCounters.call_u_ok|]. intros. eapply IH; eassumption. }
    unfold walk_body in H. destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) (body h) bi ds0 G1 we) as [G2 wf0] eqn:X.
    pose proof (@list_good P dt d (call_u P dt d) (WalkCounters.call_u_ok P dt d) ltac:(intros; eapply IH; eassumption) (body h) Fa _ _ _ _ _ _ _ _ _ _ G1o X) as (_ & Bm & Bi & _ & _).
    set (wg := with_alt _ (close_blk bi wf0)) in *.
    assert (Gm : mono wf0 wg) by (apply mono_eq; unfold wg; reflexivity).
    match type of H with context [with_C ?c (tickw wg)] => set (wi := with_C c (tickw wg)) in * end.
    assert (Im : mono wg wi) by (apply mono_eq; reflexivity).
    assert (Total : mono wa wi).
    { exact (mono_trans Ecd (mono_trans Em (mono_trans Bm (mono_trans Gm Im)))). }
    assert (Args : incl (argE fr n (S (fnf w)) pa) (fE_ wi)).
    { intros z Z. unfold argE in Z. apply in_flat_map in Z as (q & Iq & Z). destruct (carries (Some (snd (fst q)))) eqn:Cr; [|destruct Z].
      apply in_app_or in Z as [Z|Z]; [apply Total, (Wc q Iq Cr), Z|].
      assert (Ip : In (fst q) (params h)). { unfold pa in Iq. destruct q as [q1 q2]. exact (in_combine_l _ _ _ _ Iq). }
      assert (Al : alook_ A0 (fst (fst q)) = Some (HArg fr n (fst (fst q)))).
      { unfold A0. rewrite Fz. apply alook_args. exists q. split; [apply filter_In; split; [assumption|reflexivity]|reflexivity]. }
      apply Im, Gm, Bm. apply (Ec (fst q) _ Ip Al). unfold vnodes, vhid. rewrite (proj1 G1o). exact Z. }
    assert (Body : incl (needsL P d (S (fnf w)) (Rule.V (HRes fr n) 0) (infer P h) (ret h) (body h) (S (fnf w)) 1) (fE_ wi)).
    { intros z Z. apply Im, Gm, Bi. rewrite En, Ncd, Gc. exact Z. }
    pose proof (@recvs_E (HRes (ffid F) n) v (fr_call F) wi) as Q. destruct (fold_left (recv_one (HRes (ffid F) n)) v (fr_call F, wi)) as [F1 x1] eqn:D.
    injection H as <- <-. destruct Q as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6). cbn [fr_call ffid fty fret fR] in Q1, Q2, Q3, Q4.
    assert (Fo1 : FrOk T rt fr Rh F1) by (destruct Fo as (A & B & C & E0); repeat split; congruence). split; [exact Fo1|].
    assert (M1 : mono wi x1) by exact Q5.
    split; [exact (mono_trans Wm (mono_trans Total M1))|].
    intros z Z. apply in_app_or in Z as [Z|Z]; [apply M1, Args, Z|]. apply in_app_or in Z as [Z|Z]; [apply M1, Body, Z|].
    unfold resE in Z. destruct (ret h) as [t0|] eqn:Rh0; [|destruct Z]. apply in_flat_map in Z as (vv & Iv & Z).
    destruct (carries (tlookup (vars T) vv)) eqn:Cr; [|destruct Z].
    apply (Q6 vv Iv). unfold of_value, vtype. change (fty (fr_call F)) with (fty F). rewrite (proj1 (proj2 Fo)), Cr. unfold vnodes, vhid. cbn [fr_call ffid]. rewrite ?(proj1 Fo), ?Fz. exact Z. Qed.

(** the edges: what the run asks for of the evaluation root, calls unfolded [D] deep, is in the facts unfolded [D] deep *)
Theorem needsT_in_facts : forall P D m, params m = [] ->
  incl (needsT P D 0 (Rule.V Rule.HRet 0) (infer P m) (ret m) 0 1 (SBlk (body m))) (fE_ (facts_u P (fun _ => false) D m)).
Proof.
  intros P D m Pn. rewrite needsT_blk. unfold facts_u. cbv zeta.
  match goal with |- context [declare_params ?a ?b ?c ?d0 ?e] => set (w00 := e); destruct (declare_params a b c d0 w00) as [F w] eqn:Dp end.
  pose proof (declare_params_frame _ _ _ _ _ Dp) as (Fz & Ty & Fre & Frr).
  pose proof (WalkCounters.e_params P m 0 (new_fr P m 0 (Some Rule.HRet) [fname m] (0,0)) w00) as Ep. rewrite Dp in Ep. destruct Ep as ((_ & Dc) & De). cbn [fst snd] in Dc, De.
  cbn [new_fr ffid fty fret fR fcall] in Fz, Ty, Fre, Frr, Dc.
  assert (Fo : FrOk (infer P m) (ret m) 0 Rule.HRet F) by (repeat split; assumption).
  assert (Nw : fnf w = 0). { rewrite (WalkCounters.ext_nf De). reflexivity. }
  rewrite Pn. cbn [filter map fold_left].
  match goal with |- context [walk_body ?a ?b ?c ?d0 ?e ?f ?g ?w0] => destruct (walk_body a b c d0 e f g w0) as [F1 w1] eqn:X end.
  unfold walk_body in X.
  assert (Fa : Forall (Ws P (fun _ => false) D (call_u P (fun _ => false) D)) (body m)).
  { apply Forall_forall. intros x _. apply walk_good; [apply WalkCounters.call_u_ok|]. intros. eapply call_good; eassumption. }
  pose proof (@list_good P (fun _ => false) D (call_u P (fun _ => false) D) (WalkCounters.call_u_ok P (fun _ => false) D)
    ltac:(intros; eapply call_good; eassumption) (body m) Fa _ _ _ _ _ _ _ _ _ _ Fo X) as (_ & _ & Bi & _ & _).
  intros z Z. cbn [close_blk fE_]. apply Bi. rewrite Nw, Dc. exact Z.
Qed.
End WithTable.

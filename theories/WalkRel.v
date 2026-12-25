(** WalkRel.v -- a relation between the facts before and after that every step of the walk keeps: it is enough to show it of the basic operations
    ([preserved]), then it holds of every statement, body and call ([pr_leaf], [body_pr], [call_pr]).  Instances: [WalkRecords.Fx],
    [AccessOrder.Sx]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule CallContract UnfoldedFacts WalkCounters.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Record preserved (R:facts -> facts -> Prop) : Prop := {
  p_refl : forall w, R w w;
  p_trans : forall a b c, R a b -> R b c -> R a c;
  p_E : forall w e, R w (with_E e w);
  p_C : forall w c, R w (with_C c w);
  p_bad : forall w, R w (with_bad w);
  p_tick : forall w, R w (tickw w);
  p_frame : forall w, R w (new_frame w);
  p_open : forall w a b c, R w (open_blk a b c w);
  p_close : forall w i, R w (close_blk i w);
  p_acc : forall w b p m, R w (acc w b p m);
  p_hold : forall w r p t n b bo own, R w (s4_hold w r p t n b bo own);
  p_alt : forall w ij, (match ij with Ends _ _ _ => False | _ => True end) -> R w (with_alt ij w);
  p_end : forall w f o c, R w (with_alt (Ends f o (fpos w)) (with_C c (acc w (BObj f o) [] MV))) }.

Section Kept.
Variable R : facts -> facts -> Prop.
Hypothesis Pr : preserved R.

Lemma pr_fold : forall (A:Type) (f:facts -> A -> facts), (forall w x, R w (f w x)) -> forall l w, R w (fold_left f l w).
Proof. intros A f H. induction l as [|x l IH]; intro w; [apply (p_refl Pr)|]. cbn [fold_left]. eapply (p_trans Pr _ _ _); [apply H|apply IH]. Qed.
Lemma pr_foldF : forall (A:Type) (f:Rule.frame*facts -> A -> Rule.frame*facts), (forall u x, R (snd u) (snd (f u x))) ->
  forall l u, R (snd u) (snd (fold_left f l u)).
Proof. intros A f H. induction l as [|x l IH]; intro u; [apply (p_refl Pr)|]. cbn [fold_left]. eapply (p_trans Pr _ _ _); [apply H|apply IH]. Qed.
Lemma pr_moveread : forall F w v d, R w (s9_moveread F w v d). Proof. intros. apply (p_acc Pr). Qed.
Lemma pr_define : forall F w v, R w (snd (s1_define F w v)).
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); [apply (p_acc Pr)|apply (p_refl Pr)]. Qed.
Lemma pr_decay : forall F w v d n b, R w (s1_decay F w v d n b).
Proof. intros. unfold s1_decay. destruct (vtype F v) as [[| |[] ?]|]; try apply (p_refl Pr); destruct d as [[| |[] ?]|]; try apply (p_refl Pr);
  (eapply (p_trans Pr _ _ _); [apply (p_acc Pr)|apply (p_hold Pr)]). Qed.
Lemma pr_put : forall F w u d c b, R w (s3_put F w u d c b).
Proof. intros. unfold s3_put. eapply (p_trans Pr _ _ _); [apply (p_E Pr)|apply pr_decay]. Qed.
Lemma pr_read : forall F w pl, R w (s7_read_through F w pl).
Proof. intros. unfold s7_read_through. cbv zeta. apply pr_fold. intros. apply (p_acc Pr). Qed.
Lemma pr_ended : forall P F w b st rest D, R w (s5_ended P F w b st rest D).
Proof. intros. unfold s5_ended. apply pr_fold. intros w0 v. destruct (ends_here P F st rest v); [apply (p_C Pr)|apply (p_refl Pr)]. Qed.
Lemma pr_declare : forall F w b q v early, R w (snd (s5_declare F w b q v early)).
Proof. intros. unfold s5_declare. cbn [snd]. destruct early; [apply (p_refl Pr)|apply (p_C Pr)]. Qed.

Definition caller_pr (c:caller) : Prop := forall F w v g a b, R w (snd (c F w v g a b)).

Lemma pr_leaf : forall c, caller_pr c -> forall st rest b F w, R w (snd (s_leaf no_dtor c st rest b F w)).
Proof. intros c Hc st rest b F w.
  assert (D : forall w0 v, R w w0 -> R w (snd (s1_define F w0 v))) by (intros w0 v H; exact ((p_trans Pr _ _ _) H (pr_define F w0 v))).
  destruct st; cbn [s_leaf]; try (cbn [snd]; apply (p_bad Pr)); try apply (p_refl Pr); try (cbn [snd]; apply (p_C Pr)).
  - (* SObj *) cbn [snd]. apply (note_obj_inv (R w)); [| | |apply (p_refl Pr)]; intros; (eapply (p_trans Pr _ _ _); [eassumption|]); [apply (p_C Pr)|(apply (p_alt Pr); exact I)|(apply (p_alt Pr); exact I)].
  - apply (p_acc Pr).
  - apply (p_acc Pr).
  - assert (G : forall k0, k0 <> KR -> R w (snd (
      let r := s4_resolve F w p in let ex := kx k0 in
      let w0 := if ex && base_eqb (rbase r) BStat then with_bad w else w in let own := nacc w0 in
      let w1 := acc w0 (rbase r) (rpath r) (md_of k0) in
      let w2 := w1 in
      let '(F0, w3) := s1_define F w2 v in
      let w4 := with_E (s3_through (rthru r) (Rule.V (vhid F0 v) 0)) w3 in
      let w5 := with_E (s3_copy (Rule.behind p (rcont r)) [Rule.V (vhid F0 v) 1; Rule.V (vhid F0 v) 2; Rule.V (vhid F0 v) 2]) w4 in let w5 := with_E (Rule.at_static p (Rule.vnodes F0 v)) w5 in
      (F0, s4_hold w5 (rbase r) (rpath r) k0 (Rule.V (vhid F0 v) 0) b (rborn r) own)))).
    { intros k0 _. cbv zeta. set (r := s4_resolve F w p).
      set (w0 := if kx k0 && base_eqb (rbase r) BStat then with_bad w else w).
      assert (A0 : R w w0) by (unfold w0; destruct (_ && _); [apply (p_bad Pr)|apply (p_refl Pr)]).
      set (w1 := acc w0 (rbase r) (rpath r) (md_of k0)).
      assert (A1 : R w w1) by exact ((p_trans Pr _ _ _) A0 ((p_acc Pr) _ _ _ _)).
      match goal with |- context [s1_define F ?x v] => assert (A2 : x = w1) end.
      { reflexivity. }
      clear A2. pose proof (D w1 v A1) as A3. destruct (s1_define F w1 v) as [F0 w3]. cbn [snd] in *.
      eapply (p_trans Pr _ _ _); [exact A3|]. eapply (p_trans Pr _ _ _); [apply (p_E Pr)|]. eapply (p_trans Pr _ _ _); [apply (p_E Pr)|]. eapply (p_trans Pr _ _ _); [apply (p_E Pr)|apply (p_hold Pr)]. }
    destruct k; [exact (G KX ltac:(discriminate))|exact (G KM ltac:(discriminate))|exact (G KS ltac:(discriminate))| |exact (G KN ltac:(discriminate))].
    apply D, pr_read.
  - pose proof (D (s9_moveread F w w0 (vtype F v)) v (pr_moveread _ _ _ _)) as A0.
    destruct (s1_define F _ v) as [F0 w1]. cbn [snd] in *. exact ((p_trans Pr _ _ _) A0 (pr_put _ _ _ _ _ _)).
  - cbv zeta. set (r := s4_resolve F w p).
    match goal with |- context [if ?c then with_bad w else w] => set (wl := if c then with_bad w else w); assert (Al : R w wl) by (unfold wl; destruct c; [apply (p_bad Pr)|apply (p_refl Pr)]) end.
    match goal with |- context [s1_define F (acc wl ?bb ?pp ?m) v] => pose proof (D (acc wl bb pp m) v ((p_trans Pr _ _ _) Al ((p_acc Pr) _ _ _ _))) as A0;
      destruct (s1_define F (acc wl bb pp m) v) as [F0 w1] end. cbn [snd] in A0.
    match goal with |- context [if ?c0 then _ else _] => destruct c0 end; cbn [snd].
    + eapply (p_trans Pr _ _ _); [exact A0|]. eapply (p_trans Pr _ _ _); [apply (p_E Pr)|]. eapply (p_trans Pr _ _ _); [apply (p_E Pr)|]. eapply (p_trans Pr _ _ _); [apply (p_acc Pr)|apply (p_hold Pr)].
    + eapply (p_trans Pr _ _ _); [exact A0|apply (p_E Pr)].
  - cbv zeta. eapply (p_trans Pr _ _ _); [apply pr_moveread|]. eapply (p_trans Pr _ _ _); [apply (p_acc Pr)|apply pr_put].
  - cbv zeta. eapply (p_trans Pr _ _ _); [apply pr_moveread|]. eapply (p_trans Pr _ _ _); [apply (p_acc Pr)|apply pr_put].
  - pose proof (D (acc w BStat [] MR) v ((p_acc Pr) _ _ _ _)) as A0. destruct (s1_define F _ v) as [F0 w1]. cbn [snd] in *.
    exact ((p_trans Pr _ _ _) A0 ((p_E Pr) _ _)).
  - apply D, (p_refl Pr).
  - apply D, (p_acc Pr).
  - apply D, (p_refl Pr).
  - apply D, (p_refl Pr).
  - (* SAcc *) cbv zeta. cbn [snd].
    match goal with |- R w (acc ?wl ?bb ?pp ?m) => assert (Al : R w wl); [|exact ((p_trans Pr _ _ _) Al ((p_acc Pr) _ _ _ _))] end.
    destruct m; try apply (p_refl Pr). destruct (base_eqb _ BStat); [apply (p_bad Pr)|apply (p_refl Pr)].
  - cbn [snd]. eapply (p_trans Pr _ _ _); [|(apply (p_alt Pr); exact I)]. apply (rets_inv (R w) F b); [|apply (p_refl Pr)]. intros w0 iv H0. unfold ret_one. cbv zeta.
    destruct (fR F); [eapply (p_trans Pr _ _ _); [exact H0|eapply (p_trans Pr _ _ _); [apply pr_moveread|apply pr_put]]|eapply (p_trans Pr _ _ _); [exact H0|apply pr_moveread]].
  - apply Hc.
  - (* SRPut *) apply pr_moveread.
  - (* SRTake *) apply D, (p_refl Pr).
  - (* SKill *) cbn [snd]. unfold end_obj. destruct (alook_ (fobj F) v) as [[bo so]|]; [|apply (p_refl Pr)]. destruct (Nat.eqb bo b); [|apply (p_bad Pr)]. cbv zeta.
    destruct (existsb _ rest); [eapply (p_trans Pr _ _ _); [apply (p_end Pr)|apply (p_bad Pr)]|apply (p_end Pr)].
  - (* SExit *) apply (p_alt Pr). destruct (Nat.eqb l never_lab); exact I.
Qed.

Section Body.
  Variable P : prog.
  Variable c : caller.
  Hypothesis Hc : caller_pr c.
  Definition lpr (l:list stmt) : Prop := forall b D F w, R w (snd (walk_list P no_dtor c (walk_s P no_dtor c) l b D F w)).
  Definition wpr (s:stmt) : Prop := compound s = true -> forall b F w, R w (snd (walk_s P no_dtor c s b F w)).
  Lemma list_pr : forall l, Forall wpr l -> lpr l.
  Proof. intros l H. induction H as [|s r Hs _ IH]; intros b D F w; [apply (p_refl Pr)|].
    assert (Dec : forall v t, s = SDecl v t -> R w (snd (walk_list P no_dtor c (walk_s P no_dtor c) (s :: r) b D F w))).
    { intros v t ->. cbn [walk_list]. pose proof (pr_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as A0.
      destruct (s5_declare _ _ _ _ _ _) as [F1 w1]. cbn [snd] in A0. exact ((p_trans Pr _ _ _) A0 (IH _ _ _ _)). }
    destruct (compound s) eqn:C.
    - assert (E : walk_list P no_dtor c (walk_s P no_dtor c) (s :: r) b D F w =
        let '(F1,w1) := walk_s P no_dtor c s b F w in walk_list P no_dtor c (walk_s P no_dtor c) r b D F1 (s5_ended P F1 w1 b s r D))
        by (destruct s; try discriminate C; reflexivity).
      rewrite E. pose proof (Hs C b F w) as A0. destruct (walk_s P no_dtor c s b F w) as [F1 w1]. cbn [snd] in A0.
      eapply (p_trans Pr _ _ _); [exact A0|]. eapply (p_trans Pr _ _ _); [apply pr_ended|apply IH].
    - destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
      + destruct s; try discriminate Ds. exact (Dec _ _ eq_refl).
      + assert (E : walk_list P no_dtor c (walk_s P no_dtor c) (s :: r) b D F w =
          let '(F1,w1) := s_leaf no_dtor c s r b F (s5_ended P F (tickw w) b s r D) in walk_list P no_dtor c (walk_s P no_dtor c) r b D F1 w1)
          by (destruct s; try discriminate C; try discriminate Ds; reflexivity).
        rewrite E. pose proof (@pr_leaf c Hc s r b F (s5_ended P F (tickw w) b s r D)) as A0.
        destruct (s_leaf _ _ _ _ _ _ _) as [F1 w1]. cbn [snd] in A0.
        eapply (p_trans Pr _ _ _); [apply (p_tick Pr)|]. eapply (p_trans Pr _ _ _); [apply pr_ended|]. eapply (p_trans Pr _ _ _); [exact A0|apply IH]. Qed.
  Lemma all_wpr : forall s, wpr s.
  Proof. apply (@stmt_ind2 wpr).
    - intros s C Q. congruence.
    - intros a b Ha Hb _ bb F w. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list P no_dtor c ?ws a ?i [] F ?x] =>
        pose proof (list_pr Ha i [] F x) as H1; destruct (walk_list P no_dtor c ws a i [] F x) as [F1 w1] end. cbn [snd] in H1.
      match goal with |- context [walk_list P no_dtor c ?ws b ?i [] ?G ?x] =>
        pose proof (list_pr Hb i [] G x) as H2; destruct (walk_list P no_dtor c ws b i [] G x) as [F2 w2] end. cbn [snd] in *.
      eapply (p_trans Pr _ _ _); [eapply (p_trans Pr _ _ _); [apply (p_open Pr)|exact H1]|]. eapply (p_trans Pr _ _ _); [apply (p_close Pr)|].
      eapply (p_trans Pr _ _ _); [apply (p_open Pr)|]. eapply (p_trans Pr _ _ _); [exact H2|]. eapply (p_trans Pr _ _ _); [apply (p_close Pr)|]. eapply (p_trans Pr _ _ _); [apply (p_alt Pr)|apply (p_alt Pr)]; exact I.
    - intros b Hb _ bb F w. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list P no_dtor c ?ws b ?i [] F ?x] =>
        pose proof (list_pr Hb i [] F x) as H1; destruct (walk_list P no_dtor c ws b i [] F x) as [F1 w1] end. cbn [snd] in *.
      eapply (p_trans Pr _ _ _); [eapply (p_trans Pr _ _ _); [apply (p_open Pr)|exact H1]|]. eapply (p_trans Pr _ _ _); [apply (p_close Pr)|(apply (p_alt Pr); exact I)].
    - intros b Hb _ bb F w. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list P no_dtor c ?ws b ?i [] F ?x] =>
        pose proof (list_pr Hb i [] F x) as H1; destruct (walk_list P no_dtor c ws b i [] F x) as [F1 w1] end. cbn [snd] in *.
      eapply (p_trans Pr _ _ _); [eapply (p_trans Pr _ _ _); [apply (p_open Pr)|exact H1]|]. apply (p_close Pr).
    - intros l b Hb _ bb F w. pose proof (Hb eq_refl bb F w) as H1.
      change (walk_s P no_dtor c (SLab l b) bb F w) with (let '(G,u) := walk_s P no_dtor c (SBlk b) bb F w in (G, with_alt (Catch (fnblk w) (ffid G) (Some l) (fpos u)) u)).
      destruct (walk_s P no_dtor c (SBlk b) bb F w) as [G u]. cbn [snd] in H1. cbn [snd].
      apply (p_trans Pr _ _ _ H1). apply (p_alt Pr). exact I.
  Qed.
  Lemma body_pr : forall l, lpr l.
  Proof. intro l. apply list_pr, Forall_forall. intros s _. apply all_wpr. Qed.
End Body.

Lemma pr_params : forall P h i G w, R w (snd (declare_params P h i G w)).
Proof. intros. unfold declare_params.
  assert (H : forall (f:Rule.frame*facts -> nat*ty -> Rule.frame*facts), (forall u x, R (snd u) (snd (f u x))) ->
            forall l u, R (snd u) (snd (fold_left f l u))) by (intros f Hf; exact (@pr_foldF _ f Hf)).
  match goal with |- R w (snd (fold_left ?f ?l (G,w))) => apply (H f) with (u := (G,w)) end.
  intros [G0 u0] p0. cbn [snd].
  match goal with |- context [s5_declare ?a ?b0 ?cc ?dd ?ee ?ff] => pose proof (pr_declare a b0 cc dd ee ff) as Z; destruct (s5_declare a b0 cc dd ee ff) end.
  exact Z. Qed.

Lemma call_pr : forall P stop d, caller_pr (call_s P no_dtor stop d).
Proof. intros P stop. induction d as [|d IH]; intros F w v g rgs b; cbn [call_s]; destruct (find_fn P g) as [h|]; try apply (p_bad Pr); cbv zeta.
  all: match goal with |- context [fold_left ?f (combine ?pl ?al) ?x] =>
         assert (A0 : R w (fold_left f (combine pl al) x)) end.
  1,3: match goal with |- R ?w9 (fold_left _ _ ?x) => apply (p_trans Pr w9 x _); [destruct (nodup_b _); [apply (p_refl Pr)|apply (p_bad Pr)]|] end;
       apply pr_fold; intros w0 [[p pt] a]; (eapply (p_trans Pr _ _ _); [apply pr_moveread|]); (eapply (p_trans Pr _ _ _); [apply (p_C Pr)|apply pr_put]).
  all: match goal with H : R _ ?y |- _ => set (w1 := y) in * end.
  - match goal with |- context [with_E ?e w1] => set (w2 := with_E e w1) end.
    assert (A2 : R w w2) by exact ((p_trans Pr _ _ _) A0 ((p_E Pr) _ _)).
    match goal with |- context [with_C ?cc (tickw w2)] => set (w3 := with_C cc (tickw w2)) end.
    assert (A3 : R w w3) by (eapply (p_trans Pr _ _ _); [exact A2|eapply (p_trans Pr _ _ _); [apply (p_tick Pr)|apply (p_C Pr)]]).
    apply (recvs_inv (fun Fw => R w (snd Fw))); [|exact A3]. intros [F0 u0] x H0. cbn [snd] in H0. unfold recv_one.
    pose proof (pr_define F0 u0 x) as A4. destruct (s1_define F0 u0 x) as [F' u]. cbn [snd] in *.
    exact ((p_trans Pr _ _ _) H0 ((p_trans Pr _ _ _) A4 ((p_E Pr) _ _))).
  - match goal with |- context [tickw ?y] => set (w2 := y) end.
    assert (A2 : R w w2).
    { unfold w2. destruct (stop g (fstack F)); [exact ((p_trans Pr _ _ _) A0 ((p_E Pr) _ _))|].
      match goal with |- context [declare_params P h ?i ?G ?ww] =>
        assert (B0 : R w ww) by (eapply (p_trans Pr _ _ _); [exact A0|eapply (p_trans Pr _ _ _); [apply (p_frame Pr)|apply (p_open Pr)]]);
        pose proof (pr_params P h i G ww) as B1;
        destruct (declare_params P h i G ww) as [G1 w4] end.
      cbn [snd] in B1.
      match goal with |- context [fold_left ?f (params h) w4] => assert (B2 : R w4 (fold_left f (params h) w4)) end.
      { apply pr_fold. intros w0 p0. destruct (alook_ _ _); [apply (p_E Pr)|apply (p_refl Pr)]. }
      match goal with |- context [walk_body P no_dtor ?cc (body h) ?i ?D G1 ?ww] =>
        pose proof (@body_pr P cc IH (body h) i D G1 ww) as B3; unfold walk_body in *;
        destruct (walk_list P no_dtor cc (walk_s P no_dtor cc) (body h) i D G1 ww) as [G2 w5] end.
      cbn [snd] in B3.
      eapply (p_trans Pr _ _ _); [exact B0|]. eapply (p_trans Pr _ _ _); [exact B1|]. eapply (p_trans Pr _ _ _); [exact B2|]. eapply (p_trans Pr _ _ _); [exact B3|].
      eapply (p_trans Pr _ _ _); [apply (p_close Pr)|(apply (p_alt Pr); exact I)]. }
    match goal with |- context [with_C ?cc (tickw w2)] => set (w3 := with_C cc (tickw w2)) end.
    assert (A3 : R w w3) by (eapply (p_trans Pr _ _ _); [exact A2|eapply (p_trans Pr _ _ _); [apply (p_tick Pr)|apply (p_C Pr)]]).
    apply (recvs_inv (fun Fw => R w (snd Fw))); [|exact A3]. intros [F0 u0] x H0. cbn [snd] in H0. unfold recv_one.
    pose proof (pr_define F0 u0 x) as A4. destruct (s1_define F0 u0 x) as [F' u]. cbn [snd] in *.
    exact ((p_trans Pr _ _ _) H0 ((p_trans Pr _ _ _) A4 ((p_E Pr) _ _))).
Qed.
End Kept.
End WithTable.

(** FrameNames.v -- what a frame of the walk keeps: the walk of a statement binds only the names that the statement declares ([Fex]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule CallContract Resolve UnfoldedFacts WalkCounters.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================================================================================================================================
   what the walk leaves of the frame: it adds names of declarations of the statement, and nothing else
   ==================================================================================================================================== *)
Definition Fex (N:list nat) (F F':Rule.frame) : Prop :=
  ffid F' = ffid F /\ fty F' = fty F /\ fret F' = fret F /\ fR F' = fR F /\ fdflt F' = fdflt F /\
  forall v, ~ In v N -> alook_ (fvar F') v = alook_ (fvar F) v /\ alook_ (fobj F') v = alook_ (fobj F) v.
Lemma fex_refl : forall N F, Fex N F F. Proof. intros. repeat split. Qed.
Lemma fex_trans : forall N a b c, Fex N a b -> Fex N b c -> Fex N a c.
Proof. intros N a b c (A1 & A2 & A3 & A4 & A5 & A6) (B1 & B2 & B3 & B4 & B5 & B6). repeat (split; [congruence|]).
  intros v H. destruct (A6 v H), (B6 v H). split; congruence. Qed.
Lemma fex_sub : forall N M F F', Fex N F F' -> (forall v, In v N -> In v M) -> Fex M F F'.
Proof. intros N M F F' (A1 & A2 & A3 & A4 & A5 & A6) S. repeat (split; [assumption|]). intros v H. apply A6. intro. apply H, S. assumption. Qed.
Lemma fex_define : forall N F w v, Fex N F (fst (s1_define F w v)).
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); repeat split. Qed.
Lemma alook_cons_ne : forall (A:Type) (l:list (nat*A)) k x j, k <> j -> alook_ ((k,x) :: l) j = alook_ l j.
Proof. intros. unfold alook_. cbn [find fst]. destruct (Nat.eqb_spec k j); [contradiction|reflexivity]. Qed.
Lemma fex_var : forall F v x, Fex [v] F (fr_var F v x).
Proof. intros. repeat (split; [reflexivity|]). intros u H. cbn [fvar fobj fr_var]. split; [|reflexivity].
  apply alook_cons_ne. intro E. apply H. left. exact E. Qed.
Lemma fex_obj : forall F v x, Fex [v] F (fr_obj F v x).
Proof. intros F v x. do 5 (split; [reflexivity|]). intros u Hu. cbn [fvar fobj fr_obj]. split; [reflexivity|].
  apply alook_cons_ne. intro E. apply Hu. left. exact E. Qed.
Lemma fex_call : forall N F, Fex N F (fr_call F). Proof. intros. repeat split. Qed.

Section Fexs.
  Variable Q : prog.
  Definition fWL (d:nat) := walk_list Q no_dtor (call_u Q no_dtor d) (walk_s Q no_dtor (call_u Q no_dtor d)).
  Definition fWS (d:nat) := walk_s Q no_dtor (call_u Q no_dtor d).
  Lemma fWL_decl : forall d v t r b D F w, fWL d (SDecl v t :: r) b D F w =
    let '(F1,w1) := s5_declare F w b (decl_seq w b r v) v (s5_early Q F r v) in fWL d r b (v :: D) F1 w1.
  Proof. reflexivity. Qed.
  Lemma fWL_comp : forall d s r b D F w, compound s = true -> fWL d (s :: r) b D F w =
    let '(F1,w1) := fWS d s b F w in fWL d r b D F1 (s5_ended Q F1 w1 b s r D).
  Proof. intros d s r b D F w C. destruct s; try discriminate C; reflexivity. Qed.
  Lemma fWL_leaf : forall d s r b D F w, compound s = false -> (forall v t, s <> SDecl v t) -> fWL d (s :: r) b D F w =
    let '(F1,w1) := s_leaf no_dtor (call_u Q no_dtor d) s r b F (s5_ended Q F (tickw w) b s r D) in fWL d r b D F1 w1.
  Proof. intros d s r b D F w C N. destruct s; try discriminate C; try reflexivity. exfalso. eapply N. reflexivity. Qed.
  Lemma fex_calls : forall d N F w v g a b, Fex N F (fst (call_u Q no_dtor d F w v g a b)).
  Proof. intros d N F w v g a b.
    assert (Rv : forall R l Fw, Fex N F (fst Fw) -> Fex N F (fst (fold_left (recv_one R) l Fw))).
    { intros R l Fw H. apply (recvs_inv (fun Y => Fex N F (fst Y)) R); [|exact H]. intros [F0 u0] x K. unfold recv_one.
      pose proof (@fex_define N F0 u0 x) as D. destruct (s1_define F0 u0 x) as [F1 w1]. cbn [fst] in *. exact (fex_trans K D). }
    change (call_u Q no_dtor d) with (call_s Q no_dtor st_never d).
    destruct d as [|d']; cbn [call_s]; destruct (find_fn Q g) as [h|]; try apply fex_refl; cbv zeta; apply Rv; apply fex_call. Qed.
  Definition fexs (d:nat) (s:stmt) : Prop :=
    (compound s = false -> (forall v t, s <> SDecl v t) -> forall rest b F w, Fex (dnums s) F (fst (s_leaf no_dtor (call_u Q no_dtor d) s rest b F w))) /\
    (compound s = true -> forall b F w, Fex (dnums s) F (fst (fWS d s b F w))).
  Lemma fex_list : forall d l, Forall (fun s => fexs d s) l -> forall b D F w, Fex (dnl l) F (fst (fWL d l b D F w)).
  Proof. intros d l H. induction H as [|s r [Hl Hc] _ IH]; intros b D F w; [apply fex_refl|].
    change (dnl (s :: r)) with (dnums s ++ dnl r).
    assert (Sl : forall v, In v (dnums s) -> In v (dnums s ++ dnl r)) by (intros; apply in_or_app; auto).
    assert (Sr : forall v, In v (dnl r) -> In v (dnums s ++ dnl r)) by (intros; apply in_or_app; auto).
    destruct (compound s) eqn:C.
    - rewrite fWL_comp by exact C. specialize (Hc eq_refl b F w). destruct (fWS d s b F w) as [F1 w1].
      eapply fex_trans; [exact (@fex_sub _ _ _ _ Hc Sl)|exact (@fex_sub _ _ _ _ (IH _ _ _ _) Sr)].
    - destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
      + destruct s; try discriminate Ds. rewrite fWL_decl. unfold s5_declare.
        eapply fex_trans; [exact (@fex_sub _ _ _ _ (fex_var F v (b, decl_seq w b r v)) Sl)|exact (@fex_sub _ _ _ _ (IH _ _ _ _) Sr)].
      + assert (Nd : forall v t, s <> SDecl v t) by (intros v t ->; discriminate Ds).
        rewrite fWL_leaf by assumption.
        specialize (Hl eq_refl Nd r b F (s5_ended Q F (tickw w) b s r D)). destruct (s_leaf _ _ _ _ _ _ _) as [F1 w1].
        eapply fex_trans; [exact (@fex_sub _ _ _ _ Hl Sl)|exact (@fex_sub _ _ _ _ (IH _ _ _ _) Sr)]. Qed.
  Lemma fex_all : forall d s, fexs d s.
  Proof. intro d. apply (@stmt_ind2 (fun s => fexs d s)).
    - intros s C. split; [|congruence]. intros _ Nd rest b F w.
      assert (D0 : forall w0 v, Fex (dnums s) F (fst (s1_define F w0 v))) by (intros; apply fex_define).
      destruct s; try discriminate C; cbn [s_leaf]; try (cbn [fst]; apply fex_refl); try (apply D0).
      + apply fex_obj.
      + destruct k; cbv zeta; try apply D0;
          (match goal with |- context [s1_define F ?x v] => pose proof (D0 x v) as H; destruct (s1_define F x v) as [F' u] end; exact H).
      + match goal with |- context [s1_define F ?x v] => pose proof (D0 x v) as H; destruct (s1_define F x v) as [F' u] end. exact H.
      + cbv zeta. match goal with |- context [s1_define F ?x v] => pose proof (D0 x v) as H; destruct (s1_define F x v) as [F' u] end.
        match goal with |- context [if ?c then _ else (F', _)] => destruct c end; exact H.
      + match goal with |- context [s1_define F ?x v] => pose proof (D0 x v) as H; destruct (s1_define F x v) as [F' u] end. exact H.
      + apply fex_calls.
    - intros a b Ha Hb. split; [discriminate|]. intros _ bb F w. unfold fWS. cbn [walk_s]. cbv zeta.
      change (dnums (SIf a b)) with (dnums (SBlk a) ++ dnums (SBlk b)).
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf a ?i [] F ?x] => pose proof (@fex_list d a Ha i [] F x) as H1; unfold fWL in H1; destruct (walk_list P0 dt c wsf a i [] F x) as [F1 w1] end.
      cbn [fst] in H1.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf b ?i [] ?G ?x] => pose proof (@fex_list d b Hb i [] G x) as H2; unfold fWL in H2; destruct (walk_list P0 dt c wsf b i [] G x) as [F2 w2] end.
      cbn [fst] in *. rewrite !dnums_blk. eapply fex_trans; [eapply fex_sub; [exact H1|]|eapply fex_sub; [exact H2|]]; intros; apply in_or_app; auto.
    - intros b Hb. split; [discriminate|]. intros _ bb F w. unfold fWS. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf b ?i [] F ?x] => pose proof (@fex_list d b Hb i [] F x) as H1; unfold fWL in H1; destruct (walk_list P0 dt c wsf b i [] F x) as [F1 w1] end.
      rewrite dnums_loop. exact H1.
    - intros b Hb. split; [discriminate|]. intros _ bb F w. unfold fWS. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list ?P0 ?dt ?c ?wsf b ?i [] F ?x] => pose proof (@fex_list d b Hb i [] F x) as H1; unfold fWL in H1; destruct (walk_list P0 dt c wsf b i [] F x) as [F1 w1] end.
      rewrite dnums_blk. exact H1.
    - intros l b [_ Hb]. split; [discriminate|]. intros _ bb F w. unfold fWS.
      change (walk_s Q no_dtor (call_u Q no_dtor d) (SLab l b) bb F w) with
        (let '(F1,w1) := walk_s Q no_dtor (call_u Q no_dtor d) (SBlk b) bb F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some l) (fpos w1)) w1)).
      pose proof (Hb eq_refl bb F w) as H1. unfold fWS in H1. destruct (walk_s Q no_dtor (call_u Q no_dtor d) (SBlk b) bb F w) as [F1 w1].
      exact H1.
  Qed.
  Lemma wl_fex : forall d l b D F w, Fex (dnl l) F (fst (fWL d l b D F w)).
  Proof. intros. apply fex_list, Forall_forall. intros. apply fex_all. Qed.
End Fexs.
End WithTable.

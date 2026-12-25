(** HoldBirth.v -- a hold whose base is an object has [hborn = Some] of the declaration of that object, as the walk has noted it
    ([Rule.Born]).  From [wf]: names are declared before use ([declared_fn]), and a place that starts at an object is typed. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Lower Rule CallContract Wf Resolve UnfoldedFacts WalkCounters RunKinds.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the object [v] of the frame [f] is declared at [so] of the block [bo] *)
Definition obj_at (w:facts) (f v bo so:nat) : Prop := In (Born f v bo so) (falt w).
Definition HK (w:facts) : Prop := forall h f v, In h (fH w) -> hbase h = BObj f v ->
  exists bo so, hborn h = Some (bo,so) /\ obj_at w f v bo so.
Definition Step (w w':facts) : Prop := incl (falt w) (falt w') /\ (HK w -> HK w').
(** what the walk knows of its objects *)
Definition FC (F:Rule.frame) (w:facts) : Prop := forall v bo so, alook_ (fobj F) v = Some (bo,so) -> obj_at w (ffid F) v bo so.
(** every object among the declared names [ds] has been walked *)
Definition KD (F:Rule.frame) (ds:list nat) : Prop := forall o, In o ds -> tlookup (objs (fty F)) o <> None -> alook_ (fobj F) o <> None.

Lemma step_refl : forall w, Step w w. Proof. intro w. split; [apply incl_refl|auto]. Qed.
Lemma step_trans : forall a b c, Step a b -> Step b c -> Step a c.
Proof. intros a b c [A H] [B I]. split; [eapply incl_tran; eassumption|auto]. Qed.
Lemma cov_step : forall w w' f v bo so, incl (falt w) (falt w') -> obj_at w f v bo so -> obj_at w' f v bo so.
Proof. intros w w' f v bo so A I. exact (A _ I). Qed.
#[global] Arguments cov_step {w w' f v bo so}.
Lemma FC_step : forall F w w', Step w w' -> FC F w -> FC F w'.
Proof. intros F w w' [A _] H v bo so E. exact (cov_step A (H v bo so E)). Qed.
(** operations that add no hold *)
Lemma step_same : forall w w', incl (falt w) (falt w') -> fH w' = fH w -> Step w w'.
Proof. intros w w' A E. split; [exact A|]. intros H h f v I B. rewrite E in I. destruct (H h f v I B) as (bo & so & Hb & C).
  exists bo, so. split; [exact Hb|exact (cov_step A C)]. Qed.
End WithTable.
Ltac same := apply step_same; [first [apply incl_refl|apply incl_tl, incl_refl]|reflexivity].
Section WithTable.
Context {TB:Table}.
Lemma st_E : forall w e, Step w (with_E e w). Proof. intros. same. Qed.
Lemma st_C : forall w c, Step w (with_C c w). Proof. intros. same. Qed.
Lemma st_A : forall w a, Step w (with_A a w). Proof. intros. same. Qed.
Lemma st_bad : forall w, Step w (with_bad w). Proof. intros. same. Qed.
Lemma st_tick : forall w, Step w (tickw w). Proof. intros. same. Qed.
Lemma st_frame : forall w, Step w (new_frame w). Proof. intros. same. Qed.
Lemma st_open : forall w a b c, Step w (open_blk a b c w). Proof. intros. same. Qed.
Lemma st_close : forall w i, Step w (close_blk i w). Proof. intros. same. Qed.
Lemma st_alt : forall w al, Step w (with_alt al w). Proof. intros. same. Qed.
Lemma st_acc : forall w b p m, Step w (acc w b p m). Proof. intros. apply st_A. Qed.
Lemma st_fold : forall (A:Type) (f:facts -> A -> facts), (forall w x, Step w (f w x)) -> forall l w, Step w (fold_left f l w).
Proof. intros A f H. induction l as [|x l IH]; intro w; [apply step_refl|]. cbn [fold_left]. eapply step_trans; [apply H|apply IH]. Qed.

Definition born_c (w:facts) (r:base) (born:option (nat*nat)) : Prop :=
  forall f v, r = BObj f v -> exists bo so, born = Some (bo,so) /\ obj_at w f v bo so.
Lemma st_hold : forall w r p t n b born own, born_c w r born -> Step w (s4_hold w r p t n b born own).
Proof. intros w r p t n b born own Bc. split; [apply incl_refl|]. intros H h f v I B. unfold s4_hold, with_H in I. cbn [fH] in I.
  apply in_app_or in I as [I|[<-|[]]]; [exact (H h f v I B)|]. exact (Bc f v B). Qed.
Lemma born_var_c : forall w k v born, born_c w (BVar k v) born.
Proof. intros w k v born f v0 E. discriminate E. Qed.

Lemma st_moveread : forall F w v d, Step w (s9_moveread F w v d). Proof. intros. apply st_acc. Qed.
Lemma st_define : forall F w v, Step w (snd (s1_define F w v)).
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); [apply st_acc|apply step_refl]. Qed.
Lemma st_decay : forall F w v d n b, Step w (s1_decay F w v d n b).
Proof. intros. unfold s1_decay. destruct (vtype F v) as [[| |[] ?]|]; try apply step_refl; destruct d as [[| |[] ?]|]; try apply step_refl;
  (eapply step_trans; [apply st_acc|apply st_hold, born_var_c]). Qed.
Lemma st_put : forall F w u d c b, Step w (s3_put F w u d c b).
Proof. intros. unfold s3_put. eapply step_trans; [apply st_E|apply st_decay]. Qed.
Lemma st_read : forall F w pl, Step w (s7_read_through F w pl).
Proof. intros. unfold s7_read_through. cbv zeta. apply st_fold. intros. apply st_acc. Qed.
Lemma st_ended : forall P F w b st rest D, Step w (s5_ended P F w b st rest D).
Proof. intros. unfold s5_ended. apply st_fold. intros w0 v. destruct (ends_here P F st rest v); [apply st_C|apply step_refl]. Qed.

(** what a frame keeps *)
Definition keep (F F':Rule.frame) : Prop := ffid F' = ffid F /\ fty F' = fty F /\ fret F' = fret F /\ fobj F' = fobj F.
Lemma keep_refl : forall F, keep F F. Proof. repeat split. Qed.
Lemma keep_trans : forall a b c, keep a b -> keep b c -> keep a c.
Proof. intros a b c (A & B & C & D) (E & G & H & I). repeat split; congruence. Qed.
Lemma keep_define : forall F w v, keep F (fst (s1_define F w v)).
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); repeat split. Qed.
Lemma define_both : forall F w v, keep F (fst (s1_define F w v)) /\ Step w (snd (s1_define F w v)).
Proof. intros. split; [apply keep_define|apply st_define]. Qed.

Lemma params_ok : forall P g b F w, keep F (fst (declare_params P g b F w)) /\ Step w (snd (declare_params P g b F w)).
Proof. intros P g b F w. unfold declare_params. generalize (params g). intro l. revert F w.
  induction l as [|p l IH]; intros F w; [split; [apply keep_refl|apply step_refl]|]. cbn [fold_left].
  unfold s5_declare at 2. 
  match goal with |- context [fold_left _ l (fr_def ?F1 ?v, ?w1)] => destruct (IH (fr_def F1 v) w1) as [K S] end.
  split; [eapply keep_trans; [|exact K]; repeat split|]. eapply step_trans; [|exact S].
  match goal with |- context [if ?c then _ else _] => destruct c end; [apply step_refl|apply st_C]. Qed.

Definition call_keeps (c:caller) : Prop := forall F w v g a b, keep F (fst (c F w v g a b)) /\ Step w (snd (c F w v g a b)).

(* ---------- places ---------- *)
Lemma root_obj : forall F w pl f o, rbase (s4_resolve F w pl) = BObj f o -> place_ty (fty F) pl <> None ->
  f = ffid F /\ In o (lw_pl pl) /\ isstatn o = false /\ tlookup (objs (fty F)) o <> None /\
  rborn (s4_resolve F w pl) = match alook_ (fobj F) o with Some (b,s) => Some (b,s) | None => None end.
Proof. intros F w pl f o. induction pl as [o0 p|v p|c IH p]; cbn [s4_resolve]; intros B T.
  - destruct (isstatn o0) eqn:S; cbn [rbase] in B; [discriminate B|]. injection B as <- <-. cbn [rborn lw_pl place_ty] in *. rewrite S in T.
    split; [reflexivity|]. split; [left; reflexivity|]. split; [exact S|]. split; [|destruct (alook_ (fobj F) o0) as [[? ?]|]; reflexivity]. intro N. rewrite N in T. exact (T eq_refl).
  - discriminate B.
  - cbn [rbase rborn lw_pl] in *. apply IH; [exact B|]. intro N. cbn [place_ty] in T. rewrite N in T. exact (T eq_refl). Qed.

(** the names of a statement that [dbu] has checked *)
Definition seen (ds:list nat) (st:stmt) : Prop := forallb (fun v => isstatn v || smem_ v ds) (st_names st) = true.
Lemma resolve_born : forall F w w' pl ds, seen ds (SRead pl) -> KD F ds -> FC F w -> incl (falt w) (falt w') -> place_ty (fty F) pl <> None ->
  born_c w' (rbase (s4_resolve F w pl)) (rborn (s4_resolve F w pl)).
Proof. intros F w w' pl ds S K Fc A T f o B. destruct (root_obj F w pl B T) as (-> & I & Ns & Ob & Rb).
  unfold seen in S. cbn [st_names] in S. rewrite forallb_forall in S. specialize (S o I). rewrite Ns in S. cbn [orb] in S.
  assert (In o ds) as J. { unfold smem_ in S. apply existsb_exists in S as (y & Iy & E). apply Nat.eqb_eq in E. subst. exact Iy. }
  specialize (K o J Ob). destruct (alook_ (fobj F) o) as [[bo so]|] eqn:E; [|congruence].
  exists bo, so. split; [exact Rb|]. exact (cov_step A (Fc o bo so E)). Qed.
Lemma wf_place_ty : forall ti pl t, wf_place ti pl = Some t -> place_ty ti pl <> None.
Proof. intros ti pl t H. unfold wf_place in H. destruct (managed_path ti pl && x_cells ti pl && x_seen ti pl); [congruence|discriminate H]. Qed.

(* ---------- one leaf statement that is no [SObj] ---------- *)
Lemma leaf_ok : forall P dt c, call_keeps c -> forall st rest b F w ds, (forall v t, st <> SObj v t) ->
  wf_stmt P (fty F) (fret F) st = true -> seen ds st -> KD F ds -> FC F w ->
  keep F (fst (s_leaf dt c st rest b F w)) /\ Step w (snd (s_leaf dt c st rest b F w)).
Proof. intros P dt c Hc st rest b F w ds No Wf0 Sn Kd Fc.
  assert (D : forall w0 v, Step w w0 -> keep F (fst (s1_define F w0 v)) /\ Step w (snd (s1_define F w0 v))).
  { intros w0 v H. split; [apply keep_define|exact (step_trans H (st_define F w0 v))]. }
  destruct st; cbn [s_leaf]; try (cbn [fst snd]; split; [apply keep_refl|apply st_bad]); try (split; [apply keep_refl|apply step_refl]).
  - exfalso. exact (No _ _ eq_refl).
  - assert (G : forall k0, k0 <> KR -> let x := 
      (let r := s4_resolve F w p in let ex := kx k0 in
      let w0 := if ex && base_eqb (rbase r) BStat then with_bad w else w in let own := nacc w0 in
      let w1 := acc w0 (rbase r) (rpath r) (md_of k0) in
      let w2 := w1 in
      let '(F0, w3) := s1_define F w2 v in
      let w4 := with_E (s3_through (rthru r) (Rule.V (vhid F0 v) 0)) w3 in
      let w5 := with_E (s3_copy (Rule.behind p (rcont r)) [Rule.V (vhid F0 v) 1; Rule.V (vhid F0 v) 2; Rule.V (vhid F0 v) 2]) w4 in let w5 := with_E (Rule.at_static p (Rule.vnodes F0 v)) w5 in
      (F0, s4_hold w5 (rbase r) (rpath r) k0 (Rule.V (vhid F0 v) 0) b (rborn r) own)) in keep F (fst x) /\ Step w (snd x)).
    { intros k0 Kn. cbv zeta. set (r := s4_resolve F w p).
      set (w0 := if kx k0 && base_eqb (rbase r) BStat then with_bad w else w).
      assert (A0 : Step w w0) by (unfold w0; destruct (_ && _); [apply st_bad|apply step_refl]).
      set (w1 := acc w0 (rbase r) (rpath r) (md_of k0)).
      assert (A1 : Step w w1) by exact (step_trans A0 (st_acc _ _ _ _)).
      match goal with |- context [s1_define F ?x v] => assert (A2 : Step w x); [|generalize dependent x] end.
      { exact A1. }
      intros w2 A2. destruct (D w2 v A2) as [K3 A3]. destruct (s1_define F w2 v) as [F0 w3]. cbn [fst snd] in *.
      split; [exact K3|]. eapply step_trans; [exact A3|]. eapply step_trans; [apply st_E|]. eapply step_trans; [apply st_E|]. eapply step_trans; [apply st_E|].
      apply st_hold. assert (T : place_ty (fty F) p <> None).
      { cbn [wf_stmt] in Wf0. destruct (wf_place (fty F) p) eqn:E; [|discriminate Wf0]. exact (wf_place_ty _ _ E). }
      apply (@resolve_born F w _ p ds); try assumption.
      - unfold seen in *. cbn [st_names] in *. cbn [forallb] in Sn. apply andb_prop in Sn as [_ Sn]. exact Sn.
      - cbn [fC with_E]. exact (proj1 A3). }
    destruct k; [exact (G KX ltac:(discriminate))|exact (G KM ltac:(discriminate))|exact (G KS ltac:(discriminate))| |exact (G KN ltac:(discriminate))].
    apply D, st_read.
  - pose proof (D (s9_moveread F w w0 (vtype F v)) v (st_moveread _ _ _ _)) as [K A].
    destruct (s1_define F _ v) as [F0 w1]. cbn [fst snd] in *. split; [exact K|exact (step_trans A (st_put _ _ _ _ _ _))].
  - cbv zeta. set (r := s4_resolve F w p).
    match goal with |- context [if ?c then with_bad w else w] => set (wl := if c then with_bad w else w); assert (Al : Step w wl) by (unfold wl; destruct c; [apply st_bad|apply step_refl]) end.
    match goal with |- context [s1_define F (acc wl ?bb ?pp ?m) v] => pose proof (D (acc wl bb pp m) v (step_trans Al (st_acc _ _ _ _))) as [K A0];
      destruct (s1_define F (acc wl bb pp m) v) as [F0 w1] end. cbn [fst snd] in K, A0.
    match goal with |- context [if ?c0 then _ else _] => destruct c0 end; cbn [fst snd]; (split; [exact K|]).
    + eapply step_trans; [exact A0|]. eapply step_trans; [apply st_E|]. eapply step_trans; [apply st_E|]. eapply step_trans; [apply st_acc|].
      apply st_hold. assert (T : place_ty (fty F) p <> None).
      { cbn [wf_stmt] in Wf0. destruct (wf_place (fty F) p) eqn:E; [|discriminate Wf0]. exact (wf_place_ty _ _ E). }
      apply (@resolve_born F w _ p ds); try assumption.
      * unfold seen in *. cbn [st_names] in *. cbn [forallb] in Sn. apply andb_prop in Sn as [_ Sn]. exact Sn.
      * cbn [fC acc with_A with_E]. exact (proj1 A0).
    + eapply step_trans; [exact A0|apply st_E].
  - cbv zeta. cbn [fst snd]. split; [apply keep_refl|]. eapply step_trans; [apply st_moveread|]. eapply step_trans; [apply st_acc|apply st_put].
  - cbv zeta. cbn [fst snd]. split; [apply keep_refl|]. eapply step_trans; [apply st_moveread|]. eapply step_trans; [apply st_acc|apply st_put].
  - pose proof (D (acc w BStat [] MR) v (st_acc _ _ _ _)) as [K A]. destruct (s1_define F _ v) as [F0 w1]. cbn [fst snd] in *.
    split; [exact K|exact (step_trans A (st_E _ _))].
  - apply D, step_refl.
  - apply D, st_acc.
  - apply D, step_refl.
  - apply D, step_refl.
  - (* SAcc *) cbv zeta. cbn [fst snd]. split; [apply keep_refl|].
    match goal with |- Step w (acc ?wl ?bb ?pp ?mm) => assert (Al : Step w wl); [|exact (step_trans Al (st_acc _ _ _ _))] end.
    destruct m; try apply step_refl. destruct (base_eqb _ BStat); [apply st_bad|apply step_refl].
  - cbn [fst snd]. split; [apply keep_refl|]. eapply step_trans; [|apply st_alt]. apply (rets_inv (Step w) F b); [|apply step_refl]. intros w0 iv H0. unfold ret_one. cbv zeta.
    destruct (fR F); [eapply step_trans; [exact H0|eapply step_trans; [apply st_moveread|apply st_put]]|eapply step_trans; [exact H0|apply st_moveread]].
  - apply Hc.
  - (* SRTake *) apply D, step_refl.
  - (* SKill *) cbn [fst snd]. split; [apply keep_refl|]. apply (end_obj_inv (Step w)); [| | | |apply step_refl]; intros;
      (eapply step_trans; [eassumption|]); [apply st_C|apply st_acc|apply st_bad|apply st_alt].
  - (* SExit *) cbn [fst snd]. split; [apply keep_refl|apply st_alt].
Qed.

(* ---------- lists and compound statements ---------- *)
Fixpoint dbl (l:list stmt) (ds:list nat) : bool * list nat :=
  match l with [] => (true, ds) | s :: r => let '(a,ds1) := dbu s ds in let '(c,ds2) := dbl r ds1 in (a && c, ds2) end.
Lemma dbu_blk : forall b ds, dbu (SBlk b) ds = dbl b ds. Proof. reflexivity. Qed.
Lemma dbu_loop : forall b ds, dbu (SLoop b) ds = dbl b ds. Proof. reflexivity. Qed.
Lemma dbu_if : forall a b ds, dbu (SIf a b) ds = let '(x,ds1) := dbl a ds in let '(y,ds2) := dbl b ds1 in (x && y, ds2).
Proof. reflexivity. Qed.

Definition Res (F:Rule.frame) (w:facts) (ds:list nat) (x:Rule.frame*facts) : Prop :=
  ffid (fst x) = ffid F /\ fty (fst x) = fty F /\ fret (fst x) = fret F /\ KD (fst x) ds /\ FC (fst x) (snd x) /\ Step w (snd x).
(** a change that leaves the objects *)
Lemma res_keep : forall F w ds F' w', keep F F' -> Step w w' -> KD F ds -> FC F w -> Res F w ds (F', w').
Proof. intros F w ds F' w' (A & B & C & D) S K Fc. unfold Res. cbn [fst snd]. repeat (split; [assumption|]). split; [|split].
  - intros o I N. rewrite D. rewrite B in N. exact (K o I N).
  - intros v bo so E. rewrite D in E. rewrite A. exact (cov_step (proj1 S) (Fc v bo so E)).
  - exact S. Qed.
Lemma res_then : forall F w ds F1 w1 ds' x, Res F w ds (F1,w1) -> Res F1 w1 ds' x -> Res F w ds' x.
Proof. intros F w ds F1 w1 ds' x (A & B & C & _ & _ & S) (A' & B' & C' & K & Fc & S'). cbn [fst snd] in *.
  split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [exact K|]. split; [exact Fc|exact (step_trans S S')]. Qed.

Lemma res_alt : forall r F w ds F1 w1, Res F w ds (F1,w1) -> Res F w ds (F1, with_alt r w1).
Proof. intros r F w ds F1 w1 H. eapply res_then; [exact H|]. destruct H as (_ & _ & _ & K & Fc & _). apply res_keep; [apply keep_refl|apply st_alt|exact K|exact Fc]. Qed.

Section Body.
  Variable P : prog.
  Variable dt : nat -> bool.
  Variable c : caller.
  Hypothesis Hc : call_keeps c.

  Definition Lok (l:list stmt) : Prop := forall b D F w ds, Forall (body_ok P (fty F) (fret F)) l -> fst (dbl l ds) = true ->
    KD F ds -> FC F w -> Res F w (snd (dbl l ds)) (walk_list P dt c (walk_s P dt c) l b D F w).
  Definition Wok (s:stmt) : Prop := compound s = true -> forall b F w ds, body_ok P (fty F) (fret F) s -> fst (dbu s ds) = true ->
    KD F ds -> FC F w -> Res F w (snd (dbu s ds)) (walk_s P dt c s b F w).

  Lemma sobj_ok : forall v t rest b F w ds, decl_ok (fty F) (SObj v t) -> KD F ds -> FC F w ->
    Res F w (v :: ds) (s_leaf dt c (SObj v t) rest b F w).
  Proof. intros v t rest b F w ds _ K Fc. cbn [s_leaf].
    assert (St : Step w (note_obj F w v b rest)).
    { apply (note_obj_inv (Step w)); [| | |apply step_refl]; intros; (eapply step_trans; [eassumption|]); [apply st_C|apply st_alt|apply st_alt]. }
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [fst snd]. split; [|split; [|exact St]].
    - intros o [<-|I] N; cbn [fr_obj fobj]; unfold alook_; cbn [find fst]; rewrite ?Nat.eqb_refl; [discriminate|].
      destruct (Nat.eqb v o); [discriminate|]. exact (K o I N).
    - intros u bo so E. unfold fr_obj in E. cbn [fobj] in E. unfold alook_ in E. cbn [find fst] in E.
      destruct (Nat.eqb_spec v u) as [<-|Nv].
      + cbn [option_map snd] in E. injection E as <- <-. unfold obj_at, note_obj. cbv zeta. destruct (existsb (kills_o v) rest); left; reflexivity.
      + apply (cov_step (w:=w)); [exact (proj1 St)|]. exact (Fc u bo so E). Qed.

  Lemma list_ok : forall l, Forall Wok l -> Lok l.
  Proof. intros l H. induction H as [|s r Hs _ IH]; intros b D F w ds Bo Db K Fc.
    { cbn [walk_list dbl snd]. apply res_keep; [apply keep_refl|apply step_refl|exact K|exact Fc]. }
    inversion Bo as [|? ? Bs Br]; subst. cbn [dbl] in Db |- *.
    destruct (dbu s ds) as [a ds1] eqn:Du. destruct (dbl r ds1) as [c0 ds2] eqn:Dr. cbn [fst snd] in Db |- *.
    apply andb_prop in Db as [Da Dc]. subst a c0.
    assert (Go : forall b D F1 w1, Res F w ds1 (F1,w1) -> Res F w ds2 (walk_list P dt c (walk_s P dt c) r b D F1 w1)).
    { intros b0 D0 F1 w1 R. eapply res_then; [exact R|]. destruct R as (_ & B & C & K1 & F1c & _). cbn [fst snd] in *.
      specialize (IH b0 D0 F1 w1 ds1). rewrite Dr, B, C in IH. apply IH; auto. }
    destruct (compound s) eqn:Cs.
    - assert (E : walk_list P dt c (walk_s P dt c) (s :: r) b D F w =
        let '(F1,w1) := walk_s P dt c s b F w in walk_list P dt c (walk_s P dt c) r b D F1 (s5_ended P F1 w1 b s r D))
        by (destruct s; try discriminate Cs; reflexivity).
      rewrite E. pose proof (Hs Cs b F w ds Bs) as R. rewrite Du in R. specialize (R eq_refl K Fc). cbn [snd] in R.
      destruct (walk_s P dt c s b F w) as [F1 w1]. apply Go. eapply res_then; [exact R|].
      destruct R as (_ & _ & _ & K1 & F1c & _). cbn [fst snd] in *.
      apply res_keep; [apply keep_refl|apply st_ended|exact K1|exact F1c].
    - destruct (match s with SDecl _ _ => true | _ => false end) eqn:Sd.
      + destruct s; try discriminate Sd. cbn [walk_list]. unfold s5_declare. cbv iota.
        cbn [dbu] in Du. injection Du as <-. destruct (Bs _ (st_self _)) as [_ (_ & _ & On)].
        apply Go. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [fst snd fr_var fobj ffid fty]. split; [|split].
        * intros o [<-|I] N; cbn [fr_var fty] in N; [exfalso; exact (N On)|exact (K o I N)].
        * intros u bo so E. cbn [fobj fr_var] in E. cbn [ffid fr_var].
          match goal with |- obj_at ?ww _ _ _ _ => apply (cov_step (w:=w) (w':=ww)) end; [|exact (Fc u bo so E)].
          destruct (s5_early P F r v); apply incl_refl.
        * destruct (s5_early P F r v); [apply step_refl|apply st_C].
      + assert (E : walk_list P dt c (walk_s P dt c) (s :: r) b D F w =
          let '(F1,w1) := s_leaf dt c s r b F (s5_ended P F (tickw w) b s r D) in walk_list P dt c (walk_s P dt c) r b D F1 w1)
          by (destruct s; try discriminate Cs; try discriminate Sd; reflexivity).
        rewrite E. set (w0 := s5_ended P F (tickw w) b s r D).
        assert (S0 : Step w w0) by exact (step_trans (st_tick w) (st_ended P F (tickw w) b s r D)).
        assert (F0c : FC F w0) by exact (FC_step S0 Fc).
        assert (R0 : Res F w ds (F,w0)) by (apply res_keep; [apply keep_refl|exact S0|exact K|exact Fc]).
        assert (R : Res F w ds1 (s_leaf dt c s r b F w0)).
        { eapply res_then; [exact R0|]. destruct (Bs _ (st_self s)) as [Wf0 Dk].
          destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
          - destruct s; try discriminate So. cbn [dbu] in Du. injection Du as <-. apply sobj_ok; assumption.
          - assert (Sn : seen ds s /\ ds1 = ds).
            { destruct s; try discriminate So; try discriminate Cs; try discriminate Sd; cbn [dbu] in Du; first [injection Du as Du <-|injection Du as <-; pose proof (eq_refl true) as Du]; split;
                try reflexivity; exact Du. }
            destruct Sn as [Sn ->].
            assert (No : forall v t, s <> SObj v t) by (intros v t ->; discriminate So).
            destruct (@leaf_ok P dt c Hc s r b F w0 ds No Wf0 Sn K F0c) as [Kp Sp].
            rewrite (surjective_pairing (s_leaf dt c s r b F w0)). apply res_keep; assumption. }
        destruct (s_leaf dt c s r b F w0) as [F1 w1]. apply Go, R. Qed.

  Lemma sub_ok : forall (lp:bool) l b F w ds, Lok l -> Forall (body_ok P (fty F) (fret F)) l -> fst (dbl l ds) = true -> KD F ds -> FC F w ->
    Res F w (snd (dbl l ds))
      (let i := fnblk w in let w1 := open_blk (Some b) lp (S (fpos w)) w in
       let '(F1, w2) := walk_list P dt c (walk_s P dt c) l i [] F w1 in (F1, close_blk i w2)).
  Proof. intros lp l b F w ds L Bo Db K Fc. cbv zeta. set (w1 := open_blk (Some b) lp (S (fpos w)) w).
    assert (R0 : Res F w ds (F,w1)) by (apply res_keep; [apply keep_refl|apply st_open|exact K|exact Fc]).
    assert (R : Res F w (snd (dbl l ds)) (walk_list P dt c (walk_s P dt c) l (fnblk w) [] F w1)).
    { eapply res_then; [exact R0|]. destruct R0 as (_ & _ & _ & K1 & F1c & _). apply L; assumption. }
    destruct (walk_list _ _ _ _ _ _ _ _ _) as [F1 w2]. eapply res_then; [exact R|]. destruct R as (_ & _ & _ & K1 & F1c & _). cbn [fst snd] in *.
    apply res_keep; [repeat split|exact (st_close _ _)|exact K1|exact F1c]. Qed.

  Lemma all_wok : forall s, Wok s.
  Proof. apply (@Resolve.stmt_ind2 Wok).
    - intros a b Ha Hb _ bb F w ds Bo Db K Fc. destruct (body_ok_if Bo) as (Ba & Bb). rewrite dbu_if in Db |- *.
      destruct (dbl a ds) as [x ds1] eqn:Da. destruct (dbl b ds1) as [y ds2] eqn:Dbb. cbn [fst snd] in *.
      apply andb_prop in Db as [-> ->]. cbn [walk_s]. cbv zeta.
      pose proof (@sub_ok false a bb F w ds (list_ok Ha) Ba) as R. rewrite Da in R. cbn [fst snd] in R. specialize (R eq_refl K Fc).
      cbv zeta in R. destruct (walk_list P dt c (walk_s P dt c) a (fnblk w) [] F _) as [F1 w2]. 
      destruct R as (A1 & B1 & C1 & K1 & F1c & S1). cbn [fst snd] in *.
      eapply res_then; [split; [exact A1|split; [exact B1|split; [exact C1|split; [exact K1|split; [exact F1c|exact S1]]]]]|].
      match goal with |- context [open_blk (Some bb) false (S (fpos ?wa)) ?wa] => 
        pose proof (@sub_ok false b bb F1 wa ds1 (list_ok Hb)) as R2 end.
      rewrite Dbb, B1, C1 in R2. cbn [fst snd] in R2. specialize (R2 Bb eq_refl K1 F1c).
      destruct (walk_list P dt c (walk_s P dt c) b _ [] _ _) as [F3 w3]. apply res_alt, res_alt, R2.
    - intros b Hb _ bb F w ds Bo Db K Fc. destruct (body_ok_loop Bo) as (Bb & _). rewrite dbu_loop in *. cbn [walk_s].
      pose proof (@sub_ok true b bb F w ds (list_ok Hb) Bb Db K Fc) as R. cbv zeta in R |- *.
      destruct (walk_list P dt c (walk_s P dt c) b _ [] _ _) as [F1 w2]. apply res_alt, R.
    - intros b Hb _ bb F w ds Bo Db K Fc. pose proof (body_ok_blk Bo) as Bb. rewrite dbu_blk in *. cbn [walk_s].
      exact (@sub_ok false b bb F w ds (list_ok Hb) Bb Db K Fc).
    - intros s L Q. destruct s; try discriminate Q; destruct L.
    - intros l b Hb _ bb F w ds Bo Db K Fc.
      change (walk_s P dt c (SLab l b) bb F w) with
        (let '(F1,w1) := walk_s P dt c (SBlk b) bb F w in (F1, with_alt (Catch (fnblk w) (ffid F1) (Some l) (fpos w1)) w1)).
      pose proof (Hb eq_refl bb F w ds (body_ok_lab Bo) Db K Fc) as R. destruct (walk_s P dt c (SBlk b) bb F w) as [F1 w1].
      apply res_alt, R. Qed.

  Lemma list_any : forall l, Lok l.
  Proof. intro l. apply list_ok. apply Forall_forall. intros s _. apply all_wok. Qed.
End Body.

(* ---------- calls ---------- *)
Section Calls.
  Variable Q : prog.
  Hypothesis Po : prog_ok Q.
  Hypothesis Dec : forall n h, find_fn Q n = Some h -> declared_fn h = true.

  Lemma args_step : forall (F:Rule.frame) n t b (l:list (nat*ty*nat)) (xs:list nat) w,
    Step w (fold_left (fun w pa => let '((p,pt),a) := pa in let ha := HArg (ffid F) n p in
                          let w := s9_moveread F w a (Some pt) in let w := with_C (mkC ha t (inr (Some t)) None) w in
                          s3_put F w a (Some pt) (Rule.V ha 0) b) l (if nodup_b xs then w else with_bad w)).
  Proof. intros. eapply step_trans; [instantiate (1 := if nodup_b xs then w else with_bad w); destruct (nodup_b xs); [apply step_refl|apply st_bad]|].
    apply st_fold. intros w0 [[p pt] a]. cbv zeta. eapply step_trans; [apply st_moveread|]. eapply step_trans; [apply st_C|apply st_put]. Qed.
  Lemma call_ok_ : forall dt stop d, call_keeps (call_s Q dt stop d).
  Proof.
    intros dt stop d. induction d as [|d IH]; intros F w v g args b.
    all: cbn [call_s].
    all: destruct (find_fn Q g) as [h|] eqn:Fg.
    2,4: cbn [fst snd]; split; [apply keep_refl|apply st_bad].
    all: cbv zeta.
    all: match goal with |- context [fold_left ?f ?l (if nodup_b ?xs then ?w0 else with_bad ?w0)] =>
           set (wb := fold_left f l (if nodup_b xs then w0 else with_bad w0)) end.
    all: match goal with _ := fold_left _ _ (if nodup_b _ then ?w0 else _) |- _ => assert (Sb : Step w0 wb) by (unfold wb; apply args_step) end.
    all: match goal with |- context [fold_left (recv_one ?R0) _ (fr_call ?Fc, ?t)] => set (wz := t) end.
    all: match goal with _ := fold_left _ _ (if nodup_b _ then ?w0 else _) |- _ => assert (Sz : Step w0 wz) end.
    2,4: clearbody wz; assert (Kc : keep F (fr_call F)) by (repeat split);
         apply (recvs_inv (fun Fw => keep F (fst Fw) /\ Step w (snd Fw))); [|split; [exact Kc|exact Sz]];
         intros [F0 u0] x [K0 S0]; cbn [fst snd] in K0, S0; unfold recv_one;
         pose proof (define_both F0 u0 x) as [K1 S1]; destruct (s1_define F0 u0 x) as [F1 w1]; cbn [fst snd] in *;
         split; [exact (keep_trans K0 K1)|exact (step_trans S0 (step_trans S1 (st_E _ _)))].
    all: unfold wz; eapply step_trans; [|apply st_C]; eapply step_trans; [|apply st_tick].
    - exact (step_trans Sb (st_E _ _)).
    - destruct (stop g (fstack F)); [exact (step_trans Sb (st_E _ _))|].
      set (wf_ := new_frame wb). set (wo := open_blk (Some b) false (fpos wf_) wf_).
      set (G := new_fr Q h (fnf wo) (Some (HRes (ffid F) (fcall F))) (g :: fstack F) (fnblk wf_, pred (fpos wo))).
      assert (So : Step w wo) by exact (step_trans Sb (step_trans (st_frame _) (st_open _ _ _ _))).
      pose proof (params_ok Q h (fnblk wf_) G wo) as [Kp Sp]. destruct (declare_params Q h (fnblk wf_) G wo) as [G1 wp]. cbn [fst snd] in Kp, Sp.
      match goal with |- context [fold_left ?f (params h) wp] => set (wq := fold_left f (params h) wp);
        assert (Sq : Step wp wq) by (unfold wq; apply st_fold; intros w0 p0; match goal with |- context [match ?m with _ => _ end] => destruct m end; [apply st_E|apply step_refl]) end.
      destruct Kp as (I1 & T1 & R1 & O1).
      pose proof (Po _ Fg) as Fo. pose proof (Dec _ Fg) as Dh. unfold declared_fn in Dh. rewrite dbu_blk in Dh.
      assert (Ty : fty G1 = infer Q h) by exact T1. assert (Rt : fret G1 = ret h) by exact R1.
      assert (Bo : Forall (body_ok Q (fty G1) (fret G1)) (body h)).
      { rewrite Ty, Rt. apply Forall_forall. exact (fo_body Fo). }
      assert (K : KD G1 (map fst (params h))).
      { intros o I N. exfalso. apply N. rewrite Ty. apply in_map_iff in I as (p0 & <- & I). exact (proj1 (proj2 (fo_param Fo _ I))). }
      assert (Fc : FC G1 wq). { intros u bo so E. rewrite O1 in E. cbn [G new_fr fobj] in E. discriminate E. }
      pose proof (@list_any Q dt _ IH (body h) (fnblk wf_) (map fst (params h)) G1 wq _ Bo Dh K Fc) as R.
      unfold walk_body. destruct (walk_list Q dt (call_s Q dt stop d) (walk_s Q dt (call_s Q dt stop d)) (body h) (fnblk wf_) (map fst (params h)) G1 wq) as [G2 wr].
      destruct R as (_ & _ & _ & _ & _ & Sr). cbn [snd] in Sr.
      eapply step_trans; [exact So|]. eapply step_trans; [exact Sp|]. eapply step_trans; [exact Sq|]. eapply step_trans; [exact Sr|].
      eapply step_trans; [apply st_close|]. apply st_alt. Qed.
End Calls.

Theorem holds_born : forall P entry m fuel, wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  HK (facts_u (res_prog P) no_dtor fuel m).
Proof. intros P entry m fuel W Fm. set (Q := res_prog P) in *.
  pose proof (@wf_prog_ok _ P entry W) as Po. change (map resolve_fn P) with Q in Po.
  assert (Dec : forall n h, find_fn Q n = Some h -> declared_fn h = true).
  { intros n h F. unfold wf in W. apply andb_prop in W as [W _]. apply andb_prop in W as [_ W]. change (map resolve_fn P) with Q in W. rewrite forallb_forall in W.
    apply W. unfold find_fn in F. apply find_some in F. exact (proj1 F). }
  assert (Pm : params m = []) by exact (proj2 (proj2 (@root_typed _ P entry m W Fm))).
  unfold facts_u. cbv zeta.
  set (w0 := with_C _ (with_C _ _)). set (F0 := new_fr Q m 0 (Some HRet) [fname m] (0,0)).
  unfold declare_params. rewrite Pm. cbn [fold_left filter map]. unfold walk_body.
  assert (H0 : HK w0) by (intros h f v [] ).
  assert (Bo : Forall (body_ok Q (fty F0) (fret F0)) (body m)).
  { apply Forall_forall. exact (fo_body (Po _ _ Fm)). }
  pose proof (Dec _ _ Fm) as Dh. unfold declared_fn in Dh. rewrite dbu_blk, Pm in Dh. cbn [map] in Dh.
  assert (K : KD F0 []) by (intros o []).
  assert (Fc : FC F0 w0) by (intros u bo so E; discriminate E).
  pose proof (@list_any Q no_dtor _ (call_ok_ Po Dec no_dtor st_never fuel) (body m) 0 [] F0 w0 [] Bo Dh K Fc) as R.
  destruct (walk_list Q no_dtor (call_s Q no_dtor st_never fuel) (walk_s Q no_dtor (call_s Q no_dtor st_never fuel)) (body m) 0 [] F0 w0) as [F2 w2].
  destruct R as (_ & _ & _ & _ & _ & S). cbn [snd] in S.
  exact (proj2 (step_trans S (st_close _ _)) H0). Qed.
End WithTable.

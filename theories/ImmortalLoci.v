(** ImmortalLoci.v -- what [wf] gives about immortal loci, for K and for the placed callees.  This file unfolds the functions of the walk. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Resolve.
From Staccato Require Import Syntax Lower Rule Wf ModuleInline WitnessSplit.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- the facts ---------- *)
Definition aok (a:access) : Prop := abase a = BStat -> weak (amode a) = true.
Definition hok (h:hold) : Prop := (hbase h = BStat -> kx (htr h) = false) /\ (hborn h = None -> hbase h = BStat).
Definition Ob (w:facts) : Prop := fbad w = true \/ ((forall a, In a (fA w) -> aok a) /\ (forall h, In h (fH w) -> hok h)).
Definition mono (w w':facts) : Prop := fbad w = true -> fbad w' = true.
Lemma Ob_same : forall w w', Ob w -> fA w' = fA w -> fH w' = fH w -> mono w w' -> Ob w'.
Proof. intros w w' [B|[A H]] Ea Eh M; [left; exact (M B)|right]. rewrite Ea, Eh. split; assumption. Qed.
Lemma Ob_A : forall w a, Ob w -> (fbad w = true \/ aok a) -> Ob (with_A a w).
Proof. intros w a [B|[A H]] K; [left; exact B|]. destruct K as [B|K]; [left; exact B|]. right. split; [|exact H].
  intros x I. cbn [with_A fA] in I. apply in_app_iff in I as [I|[<-|[]]]; [exact (A x I)|exact K]. Qed.
Lemma Ob_H : forall w h, Ob w -> (fbad w = true \/ hok h) -> Ob (with_H h w).
Proof. intros w h [B|[A H]] K; [left; exact B|]. destruct K as [B|K]; [left; exact B|]. right. split; [exact A|].
  intros x I. cbn [with_H fH] in I. apply in_app_iff in I as [I|[<-|[]]]; [exact (H x I)|exact K]. Qed.
Lemma Ob_E : forall w e, Ob w -> Ob (with_E e w). Proof. intros w e O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_C : forall w c, Ob w -> Ob (with_C c w). Proof. intros w c O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_tick : forall w, Ob w -> Ob (tickw w). Proof. intros w O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_new : forall w, Ob w -> Ob (new_frame w). Proof. intros w O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_open : forall w p l s, Ob w -> Ob (open_blk p l s w). Proof. intros w p l s O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_close : forall w i, Ob w -> Ob (close_blk i w). Proof. intros w i O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_alt : forall w y, Ob w -> Ob (with_alt y w). Proof. intros w y O. apply (Ob_same w); [exact O|reflexivity|reflexivity|intro B; exact B]. Qed.
Lemma Ob_bad : forall w, Ob (with_bad w). Proof. intro w. left. reflexivity. Qed.
Lemma Ob_acc : forall w b p m, Ob w -> (b = BStat -> weak m = true) -> Ob (acc w b p m).
Proof. intros w b p m O H. apply Ob_A; [exact O|right; exact H]. Qed.
Lemma Ob_acc_var : forall w f v p m, Ob w -> Ob (acc w (BVar f v) p m).
Proof. intros. apply Ob_acc; [assumption|discriminate]. Qed.
Lemma Ob_hold : forall w r p (ex:kd) n b born own, Ob w -> (r = BStat -> kx ex = false) -> (born = None -> r = BStat) -> Ob (s4_hold w r p ex n b born own).
Proof. intros. apply Ob_H; [assumption|right; split; assumption]. Qed.

(* ---------- the frame: every object that has been named is known ---------- *)
Section Body.
  Variable ti : tinfo.
  Hypothesis sep : forall o, tlookup (objs ti) o <> None -> tlookup (vars ti) o = None.
  Definition Vn (v:nat) : Prop := tlookup (vars ti) v <> None.
  Definition Know (ds:list nat) (F:frame) : Prop := forall o, In o ds -> ~ Vn o -> alook_ (fobj F) o <> None.
  Definition Fr (ds:list nat) (F:frame) : Prop := fty F = ti /\ Know ds F.

  Lemma define_Fr : forall ds F w v, Ob w -> Fr ds F -> Ob (snd (s1_define F w v)) /\ Fr ds (fst (s1_define F w v)).
  Proof. intros ds F w v O K. unfold s1_define. destruct (smem_ v (fdefd F)); cbn [fst snd]; [split; [apply Ob_acc_var; exact O|exact K]|split; [exact O|exact K]]. Qed.
  Lemma decay_Ob : forall F w u d n b, Ob w -> Ob (s1_decay F w u d n b).
  Proof. intros. unfold s1_decay. destruct (vtype F u) as [[| |k s]|]; try exact H. destruct k; try exact H; (destruct d as [[| |k2 s2]|]; try exact H);
    destruct k2; try exact H; (apply Ob_hold; [apply Ob_acc_var; exact H|discriminate|discriminate]). Qed.
  Lemma put_Ob : forall F w u d c b, Ob w -> Ob (s3_put F w u d c b).
  Proof. intros. unfold s3_put. apply decay_Ob, Ob_E. assumption. Qed.
  Lemma moveread_Ob : forall F w v d, Ob w -> Ob (s9_moveread F w v d).
  Proof. intros. unfold s9_moveread. apply Ob_acc_var. assumption. Qed.
  Definition named (ds:list nat) (l:list nat) : Prop := forall v, In v l -> isstatn v = true \/ In v ds.
  (** a place whose names are known has a birth place, or starts at an immortal object *)
  Lemma resolve_born : forall ds F w pl, Fr ds F -> named ds (lw_pl pl) -> place_ty ti pl <> None ->
    rborn (s4_resolve F w pl) = None -> rbase (s4_resolve F w pl) = BStat.
  Proof. intros ds F w pl [_ K]. induction pl as [o p|v p|c IH p]; intros N T B.
    - cbn [s4_resolve] in *. destruct (isstatn o) eqn:S; [reflexivity|]. exfalso. cbn [rborn] in B.
      cbn [place_ty] in T. rewrite S in T. destruct (tlookup (objs ti) o) as [t|] eqn:E; [|destruct (T eq_refl)].
      assert (Io : In o ds) by (destruct (N o (or_introl eq_refl)) as [Q|Q]; [congruence|exact Q]).
      assert (Nv : ~ Vn o). { intro V. apply V, sep. congruence. }
      pose proof (K o Io Nv) as A. destruct (alook_ (fobj F) o) as [[k s]|]; [discriminate B|destruct (A eq_refl)].
    - discriminate B.
    - cbn [s4_resolve rbase rborn] in *. apply IH; [exact N| |exact B]. cbn [place_ty] in T. destruct (place_ty ti c); [discriminate|exact T]. Qed.

  (** the reads through a raw operand *)
  Lemma reads_Ob : forall r qs w, Ob w -> Ob (fold_left (fun w q => acc w r q MR) qs w).
  Proof. intros r qs. induction qs as [|q t IH]; intros w O; [exact O|]. cbn [fold_left]. apply IH. apply Ob_acc; [exact O|reflexivity]. Qed.

  Variable P : prog.
  Variable rt : option ty.
  Lemma wf_place_ty : forall pl t, wf_place ti pl = Some t -> place_ty ti pl = Some t.
  Proof. intros pl t H. unfold wf_place in H. destruct (managed_path ti pl && x_cells ti pl && x_seen ti pl); [exact H|discriminate H]. Qed.

  Lemma sref_Ob : forall v (k0:kd) pl b ds F w, Ob w -> Fr ds F -> named ds (lw_pl pl) -> place_ty ti pl <> None ->
    let x := (let r := s4_resolve F w pl in
      let ex := kx k0 in
      let w := if ex && base_eqb (rbase r) BStat then with_bad w else w in
      let own := nacc w in
      let w := acc w (rbase r) (rpath r) (md_of k0) in
      let '(F, w) := s1_define F w v in
      let w := with_E (s3_through (rthru r) (V (vhid F v) 0)) w in
      let w := with_E (s3_copy (behind pl (rcont r)) [V (vhid F v) 1; V (vhid F v) 2; V (vhid F v) 2]) w in let w := with_E (at_static pl (vnodes F v)) w in
      (F, s4_hold w (rbase r) (rpath r) k0 (V (vhid F v) 0) b (rborn r) own)) in
    Ob (snd x) /\ Fr ds (fst x).
  Proof. intros v k0 pl b ds F w O K N T. cbv zeta. pose proof (resolve_born ds F w pl K N T) as Bn. set (r := s4_resolve F w pl) in *. set (ex := kx k0).
    set (w1 := if ex && base_eqb (rbase r) BStat then with_bad w else w).
    assert (O1 : Ob w1) by (unfold w1; destruct (ex && base_eqb (rbase r) BStat); [apply Ob_bad|exact O]).
    (* a [$] on an immortal object is refused; then nothing is asked any more *)
    assert (Cx : fbad w1 = true \/ (rbase r = BStat -> kx k0 = false)).
    { unfold w1, ex. destruct (kx k0); [|right; intros _; reflexivity]. cbn [andb]. destruct (base_eqb (rbase r) BStat) eqn:Q; [left; reflexivity|].
      right. intro E. rewrite E in Q. discriminate Q. }
    clearbody w1. set (w2 := acc w1 (rbase r) (rpath r) (md_of k0)).
    assert (O2 : Ob w2).
    { unfold w2, acc. apply Ob_A; [exact O1|]. destruct Cx as [C|C]; [left; exact C|right]. intro E. cbn [abase amode] in *. pose proof (C E) as Nk. destruct k0; try reflexivity; discriminate Nk. }
    assert (B2 : fbad w2 = fbad w1) by reflexivity.
    set (w3 := w2). assert (O3 : Ob w3) by exact O2. assert (B3 : fbad w3 = fbad w2) by reflexivity.
    clearbody w3. destruct (define_Fr ds F w3 v O3 K) as [O4 K4].
    assert (B4 : fbad (snd (s1_define F w3 v)) = fbad w3) by (unfold s1_define; destruct (smem_ v (fdefd F)); reflexivity).
    destruct (s1_define F w3 v) as [F4 w4]. cbn [fst snd] in *. split; [|exact K4].
    destruct Cx as [C|C].
    - left. change (fbad w4 = true). rewrite B4, B3, B2. exact C.
    - apply Ob_hold; [apply Ob_E, Ob_E; exact O4|exact C|exact Bn]. Qed.

  Definition plc (st:stmt) : option Syntax.place := match st with SSetk p | SRead p | SRef _ _ p | SLoad _ p | SStore p _ | SAcc _ p => Some p | _ => None end.
  Lemma wf_stmt_place : forall st p, wf_stmt P ti rt st = true -> plc st = Some p -> place_ty ti p <> None.
  Proof. intros st p W Q.
    assert (H : exists t, wf_place ti p = Some t).
    { destruct st; try discriminate Q; injection Q as <-; cbn [wf_stmt] in W;
        match goal with |- context [wf_place ti ?q] => destruct (wf_place ti q) as [t|] eqn:E; [eauto|] end.
      all: try discriminate W. all: unfold asg in W; destruct (tlookup (vars ti) w); discriminate W. }
    destruct H as (t & E). rewrite (wf_place_ty _ _ E). discriminate. Qed.
  Lemma place_names : forall st p, plc st = Some p -> forall v, In v (lw_pl p) -> In v (st_names st).
  Proof. intros st p Q v I. destruct st; try discriminate Q; injection Q as <-; cbn [st_names]; try exact I; right; exact I. Qed.

  Definition Res (ds:list nat) (x:frame * facts) : Prop := Ob (snd x) /\ Fr ds (fst x).
  Lemma leaf_Ob : forall dt c st rest b ds F w, (match st with SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end) ->
    wf_stmt P ti rt st = true -> named ds (match st with SObj _ _ => [] | _ => st_names st end) -> Ob w -> Fr ds F ->
    Res (match st with SObj v _ => v :: ds | _ => ds end) (s_leaf dt c st rest b F w).
  Proof. intros dt c st rest b ds F w Nc W N O K. unfold Res.
    assert (Np : forall p, plc st = Some p -> named ds (lw_pl p) /\ place_ty ti p <> None).
    { intros p Q. split; [|exact (wf_stmt_place st p W Q)]. intros v I. apply N.
      destruct st; try discriminate Q; exact (place_names _ _ Q v I). }
    assert (Tf : fty F = ti) by exact (proj1 K).
    destruct st as [v t|pl|pl|v k pl|v u|v pl|pl u|u|v|v|v u|v s|v k r|md pl|x y|x|x|vs|v g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|u|v t|xl xb|xe];
      cbn [s_leaf]; try contradiction; try discriminate W; try (split; [apply Ob_bad|exact K]).
    - split; [apply note_obj_inv; [intros; apply Ob_C; assumption|intros ? w1 O1; apply (Ob_same w1); [exact O1|reflexivity|reflexivity|intro B; exact B]
        |intros ? ? ? ? w1 O1; apply (Ob_same w1); [exact O1|reflexivity|reflexivity|intro B; exact B]|exact O]|]. cbn [fst snd]. split; [exact Tf|]. intros o [->|I] Nv; cbn [fr_obj fobj alook_ find fst].
      + unfold alook_. cbn [find fst]. rewrite Nat.eqb_refl. discriminate.
      + unfold alook_. cbn [find fst]. destruct (Nat.eqb v o); [discriminate|exact (proj2 K o I Nv)].
    - split; [apply Ob_acc; [exact O|reflexivity]|exact K].
    - split; [apply Ob_acc; [exact O|reflexivity]|exact K].
    - assert (Raw : Ob (snd (s1_define F (s7_read_through F w pl) v)) /\ Fr ds (fst (s1_define F (s7_read_through F w pl) v))).
      { apply define_Fr; [|exact K]. unfold s7_read_through. apply reads_Ob. exact O. }
      destruct (Np pl eq_refl) as [N1 T1].
      destruct k; [exact (sref_Ob v KX pl b ds F w O K N1 T1)|exact (sref_Ob v KM pl b ds F w O K N1 T1)
        |exact (sref_Ob v KS pl b ds F w O K N1 T1)|exact Raw|exact (sref_Ob v KN pl b ds F w O K N1 T1)].
    - destruct (define_Fr ds F (s9_moveread F w u (vtype F v)) v (moveread_Ob _ _ _ _ O) K) as [O1 K1].
      destruct (s1_define F (s9_moveread F w u (vtype F v)) v) as [F2 w2]. cbn [fst snd] in *. split; [apply put_Ob; exact O1|exact K1].
    - destruct (Np pl eq_refl) as [N1 T1]. cbv zeta. pose proof (resolve_born ds F w pl K N1 T1) as Bn.
      rewrite Tf. set (r := s4_resolve F w pl) in *.
      match goal with |- context [acc ?u (rbase r) (rpath r) ?m] => set (w1 := u); set (md := m) end.
      assert (O1 : Ob (acc w1 (rbase r) (rpath r) md)).
      { unfold w1, md. destruct (excl_ty (place_ty ti pl)) eqn:X; cbn [andb].
        - destruct (base_eqb (rbase r) BStat) eqn:Y.
          + left. reflexivity.
          + apply Ob_acc; [exact O|]. intro E. rewrite E in Y. discriminate Y.
        - unfold moves_ty. rewrite X. apply Ob_acc; [exact O|reflexivity]. }
      (* an immortal object that holds an exclusive reference is refused *)
      assert (Bd : excl_ty (place_ty ti pl) = true -> rbase r = BStat -> fbad (snd (s1_define F (acc w1 (rbase r) (rpath r) md) v)) = true).
      { intros X Y. unfold s1_define, w1. rewrite X, Y. destruct (smem_ v (fdefd F)); reflexivity. }
      destruct (define_Fr ds F _ v O1 K) as [O2 K2]. clearbody w1 md. destruct (s1_define F (acc w1 (rbase r) (rpath r) md) v) as [F2 w2]. cbn [fst snd] in *.
      destruct (place_ty ti pl) as [[| |k1 s1]|]; try destruct k1; destruct (vtype F v) as [[| |k2 s2]|]; try destruct k2; cbn [fst snd];
        (split; [|exact K2]); try (apply Ob_E; exact O2);
        first [apply Ob_hold; [apply Ob_acc; [apply Ob_E, Ob_E; exact O2|reflexivity]|discriminate|exact Bn]
              |destruct (rbase r) eqn:Y; [left; exact (Bd eq_refl eq_refl)|..];
               (apply Ob_hold; [apply Ob_acc; [apply Ob_E, Ob_E; exact O2|discriminate]|discriminate|exact Bn])].
    - cbv zeta. split; [|exact K]. cbn [snd]. apply put_Ob, Ob_acc; [apply moveread_Ob; exact O|reflexivity].
    - split; [|exact K]. cbn [snd]. apply put_Ob, Ob_acc; [apply moveread_Ob; exact O|reflexivity].
    - cbv zeta. destruct (define_Fr ds F (acc w BStat [] MR) v (Ob_acc w BStat [] MR O (fun _ => eq_refl)) K) as [O1 K1].
      destruct (s1_define F (acc w BStat [] MR) v) as [F2 w2]. cbn [fst snd] in *. split; [apply Ob_E; exact O1|exact K1].
    - apply define_Fr; assumption.
    - apply define_Fr; [apply Ob_acc_var; exact O|exact K].
    - apply define_Fr; assumption.
    - apply define_Fr; assumption.
    - (* SAcc *) destruct (Np pl eq_refl) as [N1 T1]. cbv zeta. rewrite ?Tf. set (r := s4_resolve F w pl) in *. split; [|exact K]. cbn [snd].
      destruct md.
      + apply Ob_acc; [exact O|reflexivity].
      + apply Ob_acc; [exact O|reflexivity].
      + destruct (base_eqb (rbase r) BStat) eqn:Y; [left; reflexivity|]. apply Ob_acc; [exact O|]. intro E. rewrite E in Y. discriminate Y.
    - cbn [fst snd]. split; [|exact K]. apply (rets_inv Ob F b); [|exact O]. intros w0 iv O0. unfold ret_one. cbv zeta. destruct (fR F); [apply put_Ob|]; apply moveread_Ob; exact O0.
    - (* SRSet *) split; [exact O|exact K].
    - (* SRPut *) split; [apply moveread_Ob; exact O|exact K].
    - (* SRTake *) apply define_Fr; assumption.
    - (* SKill *) split; [|exact K]. cbn [snd]. unfold end_obj. destruct (alook_ (fobj F) u) as [[bo so]|]; [|exact O]. destruct (Nat.eqb bo b); [|apply Ob_bad].
      cbv zeta. destruct (existsb (fun s => names s u) rest); [apply Ob_bad|].
      match goal with |- Ob (with_alt _ ?w1) => apply (Ob_same w1); [|reflexivity|reflexivity|intro B; exact B] end. apply Ob_C, Ob_acc; [exact O|discriminate].
    - split; [exact O|exact K]. Qed.
End Body.

(* ---------- the walk ---------- *)
Definition dbl (l:list stmt) (ds:list nat) : bool * list nat := dbu (SBlk l) ds.
Lemma dbl_cons : forall s r ds, dbl (s::r) ds = (fst (dbu s ds) && fst (dbl r (snd (dbu s ds))), snd (dbl r (snd (dbu s ds)))).
Proof. intros s r ds. unfold dbl. cbn [dbu]. destruct (dbu s ds) as [a d1]. cbn [fst snd].
  match goal with |- context [let '(b,ds) := ?e in _] => destruct e end. reflexivity. Qed.
Lemma dbu_if : forall x y ds, dbu (SIf x y) ds = (fst (dbl x ds) && fst (dbl y (snd (dbl x ds))), snd (dbl y (snd (dbl x ds)))).
Proof. intros x y ds. unfold dbl. cbn [dbu].
  match goal with |- context [let '(a,ds) := ?e in _] => destruct e as [a d1] end. cbn [fst snd].
  match goal with |- context [let '(b,ds) := ?e in _] => destruct e end. reflexivity. Qed.
Lemma dbu_loop : forall c ds, dbu (SLoop c) ds = dbl c ds. Proof. reflexivity. Qed.
Lemma dbu_blk : forall c ds, dbu (SBlk c) ds = dbl c ds. Proof. reflexivity. Qed.
Lemma dbu_plain : forall st ds, compound st = false -> (match st with SObj _ _ | SDecl _ _ => False | _ => True end) ->
  dbu st ds = (forallb (fun v => isstatn v || smem_ v ds) (st_names st), ds).
Proof. intros st ds C N. destruct st; try reflexivity; try discriminate C; destruct N. Qed.
Lemma all_cons : forall s r x, In x (body_all (s::r)) <-> In x (st_all s) \/ In x (body_all r).
Proof. intros. unfold body_all. cbn [flat_map]. apply in_app_iff. Qed.
Lemma all_self : forall s, In s (st_all s). Proof. intro s. destruct s; left; reflexivity. Qed.
Lemma all_go : forall l x, In x ((fix go (l:list stmt) : list stmt := match l with [] => [] | y::r => st_all y ++ go r end) l) <-> In x (body_all l).
Proof. induction l as [|y r IH]; intro x; [reflexivity|]. rewrite all_cons, in_app_iff, IH. reflexivity. Qed.
Lemma all_if : forall a b x, In x (body_all a) \/ In x (body_all b) -> In x (st_all (SIf a b)).
Proof. intros a b x H. cbn [st_all]. right. apply in_app_iff. rewrite !all_go. exact H. Qed.
Lemma all_loop : forall c x, In x (body_all c) -> In x (st_all (SLoop c)).
Proof. intros c x H. cbn [st_all]. right. apply all_go. exact H. Qed.
Lemma all_blk : forall c x, In x (body_all c) -> In x (st_all (SBlk c)).
Proof. intros c x H. cbn [st_all]. right. apply all_go. exact H. Qed.

Section Walk.
  Variable ti : tinfo.
  Hypothesis sep : forall o, tlookup (objs ti) o <> None -> tlookup (vars ti) o = None.
  Variable P : prog.
  Variable rt : option ty.
  Variable dt : nat -> bool.
  Definition wfs (s:stmt) : Prop := wf_stmt P ti rt s = true /\ (forall v t, s = SDecl v t -> Vn ti v).
  Definition All (w:facts) (L:list inst) : Prop := Ob w /\ forall x, In x L -> Ob (iw x).
  Definition cok (call:callerL) : Prop := forall ds F w v g args b L, Fr ti ds F -> All w L ->
    let '((F',w'),L1) := call F w v g args b in Fr ti ds F' /\ All w' (L ++ L1).
  Definition wok (ws:stmt -> nat -> frame -> facts -> list inst -> (frame * facts) * list inst) (st:stmt) : Prop :=
    compound st = true -> forall ds b F w L, fst (dbu st ds) = true -> (forall s, In s (st_all st) -> wfs s) -> Fr ti ds F -> All w L ->
    let '((F',w'),L') := ws st b F w L in Fr ti (snd (dbu st ds)) F' /\ All w' L'.
  Lemma All_w : forall w w' L, All w L -> Ob w' -> All w' L.
  Proof. intros w w' L [_ B] A. split; assumption. Qed.
  Lemma ended_Ob : forall F w b st r decls, Ob w -> Ob (s5_ended P F w b st r decls).
  Proof. intros F w b st r decls. unfold s5_ended. revert w. induction decls as [|v d IH]; intros w O; [exact O|]. cbn [fold_left]. apply IH.
    destruct (ends_here P F st r v); [apply Ob_C; exact O|exact O]. Qed.
  Lemma list_ok : forall call ws, cok call -> forall l, Forall (wok ws) l -> forall ds b decls F w L,
    fst (dbl l ds) = true -> (forall s, In s (body_all l) -> wfs s) -> Fr ti ds F -> All w L ->
    let '((F',w'),L') := walk_list_L P dt call ws l b decls F w L in Fr ti (snd (dbl l ds)) F' /\ All w' L'.
  Proof. intros call ws Hc l Hl. induction Hl as [|st r Hs Hr IH]; intros ds b decls F w L D W K A.
    { cbn [walk_list_L]. split; [exact K|exact A]. }
    rewrite dbl_cons in D |- *. cbn [fst snd] in *. apply andb_true_iff in D as [D1 D2].
    assert (Ws : forall s, In s (st_all st) -> wfs s) by (intros s I; apply W, all_cons; left; exact I).
    assert (Wr : forall s, In s (body_all r) -> wfs s) by (intros s I; apply W, all_cons; right; exact I).
    assert (Wst : wfs st) by (apply Ws, all_self).
    assert (Go : forall F1 w1 L1 decls1, Fr ti (snd (dbu st ds)) F1 -> All w1 L1 ->
       let '((F',w'),L') := walk_list_L P dt call ws r b decls1 F1 w1 L1 in Fr ti (snd (dbl r (snd (dbu st ds)))) F' /\ All w' L').
    { intros F1 w1 L1 decls1 K1 A1. exact (IH (snd (dbu st ds)) b decls1 F1 w1 L1 D2 Wr K1 A1). }
    cbn [walk_list_L].
    assert (Cp : compound st = true -> let '((F',w'),L') := (let '((F, w), L) := ws st b F w L in walk_list_L P dt call ws r b decls F (s5_ended P F w b st r decls) L) in
                 Fr ti (snd (dbl r (snd (dbu st ds)))) F' /\ All w' L').
    { intro Cs. specialize (Hs Cs ds b F w L D1 Ws K A). destruct (ws st b F w L) as [[F1 w1] L1]. destruct Hs as [K1 A1].
      apply Go; [exact K1|]. apply (All_w w1); [exact A1|apply ended_Ob; exact (proj1 A1)]. }
    assert (Si : (match st with SDecl _ _ => False | _ => True end) -> compound st = false ->
      let '((F',w'),L') := (let w1 := s5_ended P F (tickw w) b st r decls in
          match st with
          | SCall v g args => let '((F, w), L1) := call F w1 v g args b in walk_list_L P dt call ws r b decls F w (L ++ L1)
          | _ => let '(F, w) := s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w1 in walk_list_L P dt call ws r b decls F w L
          end) in Fr ti (snd (dbl r (snd (dbu st ds)))) F' /\ All w' L').
    { intros Nd Cs. cbv zeta. set (w1 := s5_ended P F (tickw w) b st r decls).
      assert (A1 : All w1 L). { apply (All_w w); [exact A|]. apply ended_Ob, Ob_tick. exact (proj1 A). }
      assert (Lf : (match st with SCall _ _ _ => False | _ => True end) ->
        let '((F',w'),L') := (let '(F, w) := s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w1 in walk_list_L P dt call ws r b decls F w L)
        in Fr ti (snd (dbl r (snd (dbu st ds)))) F' /\ All w' L').
      { intro Nc.
        assert (Nm : named ds (match st with SObj _ _ => [] | _ => st_names st end)).
        { destruct st; try solve [intros v0 []]; try (rewrite (dbu_plain _ ds Cs I) in D1; cbn [fst] in D1; rewrite forallb_forall in D1;
            intros v0 I0; specialize (D1 v0 I0); apply orb_true_iff in D1 as [Q|Q]; [left; exact Q|right; apply smem_In; exact Q]).
          all: try discriminate Cs; destruct Nd. }
        assert (Ed : snd (dbu st ds) = match st with SObj v _ => v :: ds | _ => ds end).
        { destruct st; try reflexivity; try discriminate Cs; destruct Nd. }
        assert (Nc' : match st with SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end).
        { destruct st; try exact I; try discriminate Cs; exact Nc. }
        pose proof (leaf_Ob ti sep P rt dt (fun F w _ _ _ _ => (F, w)) st r b ds F w1 Nc' (proj1 Wst) Nm (proj1 A1) K) as [O2 K2].
        rewrite <- Ed in K2. destruct (s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w1) as [F2 w2]. cbn [fst snd] in *.
        apply Go; [exact K2|apply (All_w w1); assumption]. }
      destruct st; try (apply Lf; exact I).
      match goal with |- context [call F w1 ?v ?g ?args b] =>
        pose proof (Hc ds F w1 v g args b L K A1) as C; destruct (call F w1 v g args b) as [[F2 w2] L1] end.
      destruct C as [K2 A2]. apply Go; [|exact A2].
      rewrite (dbu_plain _ ds Cs I). exact K2. }
    destruct st; try (apply Si; [exact I|reflexivity]); try (apply Cp; reflexivity).
    (* SDecl *)
    match goal with |- context [s5_declare F w b ?sq ?v ?e] =>
      assert (D0 : Fr ti (v :: ds) (fst (s5_declare F w b sq v e)) /\ All (snd (s5_declare F w b sq v e)) L) end.
    { unfold s5_declare. cbn [fst snd]. split.
      - split; [exact (proj1 K)|]. intros o [<-|I] Nv.
        + exfalso. apply Nv. exact (proj2 Wst _ _ eq_refl).
        + exact (proj2 K o I Nv).
      - apply (All_w w); [exact A|]. match goal with |- context [if ?c then _ else _] => destruct c end; [exact (proj1 A)|apply Ob_C; exact (proj1 A)]. }
    match goal with |- context [s5_declare F w b ?sq ?v ?e] => destruct (s5_declare F w b sq v e) as [F1 w1] end.
    cbn [fst snd] in D0. destruct D0 as [K1 A1]. apply Go; assumption. Qed.

  Lemma walk_s_ok : forall call, cok call -> forall st, wok (walk_s_L P dt call) st.
  Proof. intros call Hc. apply (stmt_ind_l (wok (walk_s_L P dt call))). intro s.
    assert (Sub : forall (lp:bool) (c:list stmt), Forall (wok (walk_s_L P dt call)) c -> forall ds b F w L,
      fst (dbl c ds) = true -> (forall s, In s (body_all c) -> wfs s) -> Fr ti ds F -> All w L ->
      let '((F',w'),L') := (let '((F1, w1), L1) := walk_list_L P dt call (walk_s_L P dt call) c (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w) L in
                            ((F1, close_blk (fnblk w) w1), L1)) in Fr ti (snd (dbl c ds)) F' /\ All w' L').
    { intros lp c Hcc ds b F w L D W K A.
      assert (A1 : All (open_blk (Some b) lp (S (fpos w)) w) L) by (apply (All_w w); [exact A|apply Ob_open; exact (proj1 A)]).
      pose proof (list_ok call (walk_s_L P dt call) Hc c Hcc ds (fnblk w) [] F _ L D W K A1) as R.
      destruct (walk_list_L P dt call (walk_s_L P dt call) c (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w) L) as [[F1 w1] L1].
      destruct R as [K1 A2]. split; [exact K1|]. apply (All_w w1); [exact A2|apply Ob_close; exact (proj1 A2)]. }
    destruct s; try (intro Cs; discriminate Cs).
    - intros Ha Hb _ ds b0 F w L D W K A. rewrite dbu_if in D |- *. cbn [fst snd] in *. apply andb_true_iff in D as [D1 D2].
      cbn [walk_s_L].
      assert (Wa : forall s, In s (body_all a) -> wfs s) by (intros s I; apply W, all_if; left; exact I).
      assert (Wb : forall s, In s (body_all b) -> wfs s) by (intros s I; apply W, all_if; right; exact I).
      pose proof (Sub false a Ha ds b0 F w L D1 Wa K A) as R1.
      destruct (walk_list_L P dt call (walk_s_L P dt call) a (fnblk w) [] F (open_blk (Some b0) false (S (fpos w)) w) L) as [[F1 w1] L1].
      destruct R1 as [K1 A1]. set (w1' := close_blk (fnblk w) w1) in *.
      pose proof (Sub false b Hb (snd (dbl a ds)) b0 F1 w1' L1 D2 Wb K1 A1) as R2.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b (fnblk w1') [] _ (open_blk (Some b0) false (S (fpos w1')) w1') L1) as [[F2 w2] L2].
      destruct R2 as [K2 A2]. split; [exact K2|]. apply (All_w _ _ _ A2), Ob_alt, Ob_alt. exact (proj1 A2).
    - intros Ha _ ds b0 F w L D W K A. rewrite dbu_loop in D |- *. cbn [walk_s_L].
      cbv zeta. pose proof (Sub true b Ha ds b0 F w L D (fun s I => W s (all_loop _ _ I)) K A) as R1.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b (fnblk w) [] F (open_blk (Some b0) true (S (fpos w)) w) L) as [[F1 w1] L1].
      destruct R1 as [K1 A1]. split; [exact K1|]. exact (All_w _ _ _ A1 (Ob_alt _ _ (proj1 A1))).
    - intros Ha _ ds b0 F w L D W K A. rewrite dbu_blk in D |- *. cbn [walk_s_L].
      exact (Sub false b Ha ds b0 F w L D (fun s I => W s (all_blk _ _ I)) K A).
    - intros Ha _ ds b0 F w L D W K A. change (dbu (SLab l b) ds) with (dbl b ds) in *. cbn [walk_s_L].
      cbv zeta. pose proof (Sub false b Ha ds b0 F w L D (fun s I => W s (or_intror (proj2 (all_go b s) I))) K A) as R1.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b (fnblk w) [] F (open_blk (Some b0) false (S (fpos w)) w) L) as [[F1 w1] L1].
      destruct R1 as [K1 A1]. split; [exact K1|]. exact (All_w _ _ _ A1 (Ob_alt _ _ (proj1 A1))). Qed.
End Walk.

(* ---------- what [wf] gives a body ---------- *)
Lemma tl_app : forall e v t u, tlookup e u <> None -> tlookup (e ++ [(v,t)]) u <> None.
Proof. intros e v t u H. unfold tlookup in *. induction e as [|[a b] r IH]; [destruct (H eq_refl)|]. cbn [app find fst] in *.
  destruct (Nat.eqb a u); [exact H|exact (IH H)]. Qed.
Lemma tl_new : forall e v t, tlookup (e ++ [(v,t)]) v <> None.
Proof. intros e v t. unfold tlookup. induction e as [|[a b] r IH]; cbn [app find fst]; [rewrite Nat.eqb_refl; discriminate|].
  destruct (Nat.eqb a v); [discriminate|exact IH]. Qed.
Lemma tadd_keep : forall e v t u, tlookup e u <> None -> tlookup (tadd e v t) u <> None.
Proof. intros. unfold tadd. destruct (tlookup e v); [assumption|apply tl_app; assumption]. Qed.
Lemma tadd_new : forall e v t, tlookup (tadd e v t) v <> None.
Proof. intros. unfold tadd. destruct (tlookup e v) eqn:E; [congruence|apply tl_new]. Qed.
Lemma fold_tadd_keep : forall (l:list (nat*ty)) e u, tlookup e u <> None -> tlookup (fold_left (fun e (xt:nat*ty) => tadd e (fst xt) (snd xt)) l e) u <> None.
Proof. induction l as [|x r IH]; intros e u H; [exact H|]. cbn [fold_left]. apply IH, tadd_keep, H. Qed.
Lemma leaf_keep : forall P st ti u, Vn ti u -> Vn (infer_leaf P st ti) u.
Proof. intros P st ti u H. unfold Vn in *. destruct st; cbn [infer_leaf]; try exact H;
  repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; cbn [vars]; try exact H; try (apply tadd_keep; exact H); apply fold_tadd_keep, tadd_keep, H. Qed.
Lemma infer_keep : forall P st ti u, Vn ti u -> Vn (infer_s P st ti) u.
Proof. intros P st ti u. revert st ti. apply (stmt_ind_l (fun st => forall ti, Vn ti u -> Vn (infer_s P st ti) u)). intro s.
  assert (G : forall l, Forall (fun st => forall ti, Vn ti u -> Vn (infer_s P st ti) u) l -> forall ti, Vn ti u ->
     Vn ((fix go (l:list stmt) (ti:tinfo) : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) l ti) u).
  { intros l F. induction F as [|y r Hy Hr IH]; intros ti H; [exact H|]. apply IH, Hy. exact H. }
  destruct s; try (intros ti H; apply leaf_keep; exact H).
  - intros Ha Hb ti H. cbn [infer_s]. apply (G b Hb), (G a Ha). exact H.
  - intros Ha ti H. cbn [infer_s]. apply (G b Ha). exact H.
  - intros Ha ti H. cbn [infer_s]. apply (G b Ha). exact H.
  - intros Ha ti H. cbn [infer_s]. apply (G b Ha). exact H. Qed.
Lemma infer_b_keep : forall P l ti u, Vn ti u -> Vn (infer_b P l ti) u.
Proof. intros P l. induction l as [|s r IH]; intros ti u H; [exact H|]. cbn [infer_b]. apply IH, infer_keep. exact H. Qed.
Lemma infer_decl : forall P v t st ti, In (SDecl v t) (st_all st) -> Vn (infer_s P st ti) v.
Proof. intros P v t st. revert st. apply (stmt_ind_l (fun st => forall ti, In (SDecl v t) (st_all st) -> Vn (infer_s P st ti) v)). intro s.
  assert (G : forall l, Forall (fun st => forall ti, In (SDecl v t) (st_all st) -> Vn (infer_s P st ti) v) l -> forall ti, In (SDecl v t) (body_all l) ->
     Vn ((fix go (l:list stmt) (ti:tinfo) : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) l ti) v).
  { intros l F. induction F as [|y r Hy Hr IH]; intros ti I; [destruct I|]. apply all_cons in I as [I|I]; [|exact (IH _ I)].
    assert (K : forall r ti0, Vn ti0 v -> Vn ((fix go (l:list stmt) (ti:tinfo) : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) r ti0) v).
    { clear. induction r as [|z r IH]; intros ti0 H; [exact H|]. apply IH, infer_keep. exact H. }
    apply K, Hy. exact I. }
  destruct s; try (intros ti [I|[]]; discriminate I).
  - intros Ha Hb ti I. cbn [st_all] in I. destruct I as [I|I]; [discriminate I|]. apply in_app_iff in I. rewrite !all_go in I. cbn [infer_s].
    destruct I as [I|I]; [|exact (G b Hb _ I)].
    assert (K : forall r ti0, Vn ti0 v -> Vn ((fix go (l:list stmt) (ti:tinfo) : tinfo := match l with [] => ti | s::r => go r (infer_s P s ti) end) r ti0) v).
    { clear. induction r as [|z r IH]; intros ti0 H; [exact H|]. apply IH, infer_keep. exact H. }
    apply K, (G a Ha). exact I.
  - intros Ha ti I. cbn [st_all] in I. destruct I as [I|I]; [discriminate I|]. apply all_go in I. exact (G b Ha ti I).
  - intros Ha ti I. cbn [st_all] in I. destruct I as [I|I]; [discriminate I|]. apply all_go in I. exact (G b Ha ti I).
  - intros ti [I|[]]. injection I as -> ->. cbn [infer_s infer_leaf vars]. apply tadd_new.
  - intros Ha ti I. cbn [st_all] in I. destruct I as [I|I]; [discriminate I|]. apply all_go in I. exact (G b Ha ti I). Qed.
Lemma infer_b_decl : forall P v t l ti, In (SDecl v t) (body_all l) -> Vn (infer_b P l ti) v.
Proof. intros P v t l. induction l as [|s r IH]; intros ti I; [destruct I|]. cbn [infer_b]. apply all_cons in I as [I|I]; [|exact (IH _ I)].
  apply infer_b_keep, (infer_decl P v t). exact I. Qed.

Lemma tl_in : forall e o t, tlookup e o = Some t -> In (o,t) e.
Proof. induction e as [|[a b] r IH]; intros o t H; [discriminate H|]. cbn [tlookup] in H. destruct (Nat.eqb a o) eqn:Q.
  - apply Nat.eqb_eq in Q. injection H as <-. subst. left. reflexivity.
  - right. exact (IH _ _ H). Qed.
Lemma tl_has : forall e o t, In (o,t) e -> tlookup e o <> None.
Proof. induction e as [|[a b] r IH]; intros o t H; [destruct H|]. cbn [tlookup]. destruct (Nat.eqb a o) eqn:Q; [discriminate|].
  destruct H as [H|H]; [injection H as -> ->; rewrite Nat.eqb_refl in Q; discriminate Q|exact (IH _ _ H)]. Qed.

Definition Fine (Q:prog) (g:fn) : Prop :=
  (forall o, tlookup (objs (infer Q g)) o <> None -> tlookup (vars (infer Q g)) o = None) /\
  (forall s, In s (body_all (body g)) -> wfs (infer Q g) Q (ret g) s) /\
  fst (dbl (body g) (map fst (params g))) = true /\
  (forall p, In p (params g) -> Vn (infer Q g) (fst p)).
Lemma fine_of : forall P entry g h, wf P entry = true -> find_fn (res_prog P) g = Some h -> Fine (res_prog P) h.
Proof. intros P entry g h W E. unfold wf in W. unfold res_prog in *. set (Q := map resolve_fn P) in *.
  repeat (apply andb_true_iff in W as [W ?H]). apply find_some in E as [Ih _].
  assert (Ih' : In h Q) by exact Ih. unfold Q in Ih'. apply in_map_iff in Ih' as (g0 & Eh & I0).
  assert (Id : resolve_fn h = h) by (rewrite <- Eh; apply Resolve.resolve_fn_idem).
  assert (Ti : infer Q h = infer P h).
  { pose proof (Resolve.infer_resolved P g0) as A. rewrite Resolve.resolve_fn_idem, Eh in A. exact A. }
  assert (Bd : resolve_body h = body h).
  { rewrite <- Eh. destruct (Resolve.resolve_body_idem g0) as (A & _). rewrite A. reflexivity. }
  assert (In1 : infer Q h = infer_b Q (body h) (mkTI (params h) [] [])) by (unfold infer; rewrite Bd; reflexivity).
  split; [|split; [|split]].
  - intros o Ho.
    match goal with X : forallb (lower_fn P) P = true |- _ => rename X into Lw end. rewrite forallb_forall in Lw. specialize (Lw g0 I0).
    unfold lower_fn in Lw. repeat (apply andb_true_iff in Lw as [Lw ?L]).
    match goal with S : sep_fn _ _ = true |- _ => unfold sep_fn in S; rewrite Eh, <- Ti in S; rewrite forallb_forall in S; rename S into Sp end.
    destruct (tlookup (objs (infer Q h)) o) as [t|] eqn:T; [|destruct (Ho eq_refl)].
    pose proof (tl_in _ _ _ T) as Ip. specialize (Sp _ Ip). cbn [fst] in Sp. destruct (tlookup (vars (infer Q h)) o); [discriminate Sp|reflexivity].
  - intros s Is. split.
    + match goal with X : forallb (wf_fn Q) Q = true |- _ => rewrite forallb_forall in X; specialize (X h Ih); unfold wf_fn in X end.
      match goal with X : forallb (wf_stmt Q (infer Q h) (ret h)) (body_all (body h)) = true |- _ => rewrite forallb_forall in X; exact (X s Is) end.
    + intros v t ->. unfold Vn. rewrite In1. apply (infer_b_decl Q v t). exact Is.
  - match goal with X : forallb declared_fn Q = true |- _ => rewrite forallb_forall in X; exact (X h Ih) end.
  - intros p Ip. unfold Vn. rewrite In1. apply infer_b_keep. unfold Vn. cbn [vars]. apply (tl_has _ (fst p) (snd p)). destruct p. exact Ip. Qed.

(* ---------- the calls ---------- *)
Section Calls.
  Variable Q : prog.
  Variable dt : nat -> bool.
  Variable stop : stop_t.
  Hypothesis fine : forall g h, find_fn Q g = Some h -> Fine Q h.

  Lemma pre_Ob : forall F w h args b, Ob w -> Ob (call_pre F w h args b).
  Proof. intros F w h args b O. unfold call_pre.
    match goal with |- Ob (fold_left ?f ?l ?u) => assert (O1 : Ob u); [|revert O1; generalize u; induction l as [|[[p pt] a] r IH]; intros v O1; [exact O1|]] end.
    - match goal with |- context [if ?c then _ else _] => destruct c end; [exact O|apply Ob_bad].
    - cbn [fold_left]. apply IH. apply put_Ob, Ob_C, moveread_Ob. exact O1. Qed.
  Lemma post_ok : forall ti ds F w t R h v, Ob w -> Fr ti ds F -> Fr ti ds (fst (call_post F w t R h v)) /\ Ob (snd (call_post F w t R h v)).
  Proof. intros ti ds F w t R h v O K. unfold call_post. assert (K' : Fr ti ds (fr_call F)) by exact K.
    assert (O1 : Ob (with_C (mkC R t (inr (Some (fpos (tickw w)))) None) (tickw w))) by (apply Ob_C, Ob_tick; exact O).
    assert (Go : forall l F0 w0, Fr ti ds F0 -> Ob w0 -> Fr ti ds (fst (fold_left (recv_one R) l (F0, w0))) /\ Ob (snd (fold_left (recv_one R) l (F0, w0)))).
    { induction l as [|x r IH]; intros F0 w0 K0 O0; [split; assumption|]. cbn [fold_left]. unfold recv_one at 2 4.
      destruct (define_Fr ti ds F0 _ x O0 K0) as [O2 K2]. destruct (s1_define F0 w0 x) as [F3 w3]. cbn [fst snd] in *. apply IH; [exact K2|apply Ob_E; exact O2]. }
    apply Go; [exact K'|exact O1]. Qed.

  Lemma paste_Ob : forall d, (forall g h, find_fn Q g = Some h -> True) ->
    (forall ti, (forall o, tlookup (objs ti) o <> None -> tlookup (vars ti) o = None) -> cok ti (plain (call_s Q dt stop d))) ->
    forall F A R h g g0 b w, find_fn Q g0 = Some h -> Ob w -> Ob (call_paste Q dt stop d F A R h g b w).
  Proof. intros d _ Hc F A R h g g0 b w Fd O. destruct (fine _ _ Fd) as (Sp & Ws & Dc & Pv). unfold call_paste.
    set (w1 := open_blk (Some b) false (fpos (new_frame w)) (new_frame w)).
    assert (O1 : Ob w1) by (apply Ob_open, Ob_new; exact O).
    set (G := new_fr Q h (fnf w1) (Some R) (g :: fstack F) (fnblk (new_frame w), Init.Nat.pred (fpos w1))).
    assert (KG : Fr (infer Q h) (map fst (params h)) G).
    { split; [reflexivity|]. intros o I Nv. exfalso. apply in_map_iff in I as (p & <- & Ip). exact (Nv (Pv p Ip)). }
    assert (Pr : forall i, Fr (infer Q h) (map fst (params h)) (fst (declare_params Q h i G w1)) /\ Ob (snd (declare_params Q h i G w1))).
    { intro i. unfold declare_params. set (f := fun (Fw:frame * facts) (p:nat * ty) => _).
      assert (H : forall l Fw, Fr (infer Q h) (map fst (params h)) (fst Fw) /\ Ob (snd Fw) ->
                 Fr (infer Q h) (map fst (params h)) (fst (fold_left f l Fw)) /\ Ob (snd (fold_left f l Fw))).
      { intro l. induction l as [|p r IH]; intros [F1 x1] H; [exact H|]. cbn [fold_left]. apply IH. unfold f, s5_declare.
        destruct H as [H1 H2]. cbn [fst snd] in *. split; [exact H1|].
        match goal with |- context [if ?c then _ else _] => destruct c end; [exact H2|apply Ob_C; exact H2]. }
      apply H. split; assumption. }
    specialize (Pr (fnblk (new_frame w))). change (fnblk (new_frame w)) with (fnblk w) in *.
    destruct (declare_params Q h (fnblk w) G w1) as [G2 w2]. cbn [fst snd] in Pr. destruct Pr as [K2 O2].
    match goal with |- context [fold_left ?f (params h) w2] => set (bind := f) end.
    assert (Bd : forall l u, Ob u -> Ob (fold_left bind l u)).
    { induction l as [|p r IH]; intros u Ou; [exact Ou|]. cbn [fold_left]. apply IH. unfold bind. destruct (alook_ A (fst p)); [apply Ob_E|]; exact Ou. }
    pose proof (Bd (params h) w2 O2) as O3. set (w3 := fold_left bind (params h) w2) in *.
    assert (A3 : All w3 []) by (split; [exact O3|intros x []]).
    pose proof (list_ok (infer Q h) Sp Q (ret h) dt (plain (call_s Q dt stop d)) (walk_s_L Q dt (plain (call_s Q dt stop d)))
                  (Hc (infer Q h) Sp) (body h)
                  (proj2 (Forall_forall _ _) (fun s _ => walk_s_ok (infer Q h) Sp Q (ret h) dt _ (Hc (infer Q h) Sp) s))
                  (map fst (params h)) (fnblk w) (map fst (params h)) G2 w3 [] Dc Ws K2 A3) as R0.
    rewrite walk_plain in R0. destruct (walk_body Q dt (call_s Q dt stop d) (body h) (fnblk w) (map fst (params h)) G2 w3) as [G4 w4].
    destruct R0 as [_ [O4 _]]. apply Ob_alt, Ob_close. exact O4. Qed.

  Lemma plain_cok : forall d ti, (forall o, tlookup (objs ti) o <> None -> tlookup (vars ti) o = None) -> cok ti (plain (call_s Q dt stop d)).
  Proof. induction d as [|d IH]; intros ti S ds F w v g args b L K A; unfold plain; rewrite app_nil_r.
    all: destruct (find_fn Q g) as [h|] eqn:E; [|cbn [call_s]; rewrite E; split; [exact K|apply (All_w w); [exact A|apply Ob_bad]]].
    all: assert (O1 : Ob (call_pre F w h args b)) by (apply pre_Ob; exact (proj1 A)).
    - rewrite (@call_depth0 _ Q dt stop 0 F w v g args b). rewrite (@call_f_sig _ Q dt 0 F w v g args b h E).
      destruct (post_ok ti ds F (with_E (call_routes h (call_A F w h args) (call_R F w)) (call_pre F w h args b)) (fpos w) (call_R F w) h v (Ob_E _ _ O1) K) as [K2 O2].
      destruct (call_post F _ (fpos w) (call_R F w) h v) as [F2 w2]. split; [exact K2|apply (All_w w); assumption].
    - rewrite (@call_f_unf _ Q dt stop d F w v g args b h E).
      match goal with |- context [call_post F ?m ?t ?r h v] =>
        assert (Om : Ob m); [|destruct (post_ok ti ds F m t r h v Om K) as [K2 O2]; destruct (call_post F m t r h v) as [F2 w2]; split; [exact K2|apply (All_w w); assumption]] end.
      destruct (stop g (fstack F)); [apply Ob_E; exact O1|].
      apply (paste_Ob d (fun _ _ _ => I) (fun ti0 S0 => IH ti0 S0) F _ _ h g g b _ E O1). Qed.

  Lemma K_cok : forall d ti, cok ti (call_K Q dt stop d).
  Proof. intros d ti ds F w v g args b L K A. unfold call_K.
    destruct (find_fn Q g) as [h|] eqn:E; [|rewrite app_nil_r; split; [exact K|apply (All_w w); [exact A|apply Ob_bad]]].
    cbv zeta. assert (O1 : Ob (call_pre F w h args b)) by (apply pre_Ob; exact (proj1 A)).
    set (w1 := call_pre F w h args b) in *.
    assert (Ok : Ob (with_E (call_routes h (call_A F w h args) (call_R F w)) w1)) by (apply Ob_E; exact O1).
    set (wk := with_E (call_routes h (call_A F w h args) (call_R F w)) w1) in *.
    destruct (stop g (fstack F)).
    { rewrite app_nil_r. destruct (post_ok ti ds F wk (fpos w) (call_R F w) h v Ok K) as [K2 O2].
      destruct (call_post F wk (fpos w) (call_R F w) h v) as [F2 w2]. split; [exact K2|apply (All_w w); assumption]. }
    match goal with |- context [skip wk ?p] => set (pst := p) end.
    assert (Os : Ob (skip wk pst)).
    { destruct Ok as [B|[Aa Hh]]; [left; exact B|right]. split; [|exact Hh]. intros a Ia. unfold skip in Ia. cbn [fA] in Ia.
      apply in_app_iff in Ia as [Ia|Ia]; [exact (Aa a Ia)|]. apply repeat_spec in Ia. subst a. intro Q0. discriminate Q0. }
    destruct (post_ok ti ds F (skip wk pst) (fpos w) (call_R F w) h v Os K) as [K2 O2].
    destruct (call_post F (skip wk pst) (fpos w) (call_R F w) h v) as [F2 w2]. split; [exact K2|]. cbn [fst snd] in *.
    split; [exact O2|]. intros x Ix. apply in_app_iff in Ix as [Ix|[<-|[]]]; [exact (proj2 A x Ix)|].
    cbn [place iw]. apply (paste_Ob d (fun _ _ _ => I) (fun ti0 S0 => plain_cok d ti0 S0) F _ _ h g g b _ E).
    right. split; [|intros x []]. intros a Ia. unfold strip in Ia. cbn [fA] in Ia. apply repeat_spec in Ia. subst a. intro Q0. discriminate Q0. Qed.
End Calls.

Lemma Ob_o3 : forall w, Ob w -> fbad w = false -> o3 w.
Proof. intros w [B|[A H]] F; [congruence|]. split.
  - intros i a Ha E. exact (A a (nth_error_In _ _ Ha) E).
  - intros h Ih. exact (H h Ih). Qed.
Theorem o3_of_K : forall P entry, wf P entry = true -> forall dt stop d n g stack, find_fn (res_prog P) n = Some g ->
  forall wk Ar R L, facts_K (res_prog P) dt stop d stack g = ((wk,Ar,R),L) -> All wk L.
Proof. intros P entry W dt stop d n g stack Hg wk Ar R L. set (Q := res_prog P) in *.
  assert (Fi : forall g0 h, find_fn Q g0 = Some h -> Fine Q h) by (intros g0 h; exact (fine_of P entry g0 h W)).
  destruct (Fi n g Hg) as (Sp & Ws & Dc & Pv). unfold facts_K. cbv zeta.
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (F := new_fr Q g 0 (Some HRet) stack (0,0)).
  assert (O0 : Ob w0) by (right; split; intros ? []).
  assert (KF : Fr (infer Q g) (map fst (params g)) F).
  { split; [reflexivity|]. intros o I Nv. exfalso. apply in_map_iff in I as (p & <- & Ip). exact (Nv (Pv p Ip)). }
  assert (Pr : Fr (infer Q g) (map fst (params g)) (fst (declare_params Q g 0 F w0)) /\ Ob (snd (declare_params Q g 0 F w0))).
  { unfold declare_params. set (f := fun (Fw:frame * facts) (p:nat * ty) => _).
    assert (H : forall l Fw, Fr (infer Q g) (map fst (params g)) (fst Fw) /\ Ob (snd Fw) ->
               Fr (infer Q g) (map fst (params g)) (fst (fold_left f l Fw)) /\ Ob (snd (fold_left f l Fw))).
    { intro l. induction l as [|p r IH]; intros [F1 x1] H; [exact H|]. cbn [fold_left]. apply IH. unfold f, s5_declare.
      destruct H as [H1 H2]. cbn [fst snd] in *. split; [exact H1|].
      match goal with |- context [if ?c then _ else _] => destruct c end; [exact H2|apply Ob_C; exact H2]. }
    apply H. split; assumption. }
  destruct (declare_params Q g 0 F w0) as [F1 w1]. cbn [fst snd] in Pr. destruct Pr as [K1 O1].
  set (AA := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g))).
  match goal with |- context [fold_left ?f AA w1] => set (bind := f) end.
  assert (Bd : forall l u, Ob u -> Ob (fold_left bind l u)).
  { induction l as [|p r IH]; intros u Ou; [exact Ou|]. cbn [fold_left]. apply IH. unfold bind. apply Ob_E, Ob_C. exact Ou. }
  pose proof (Bd AA w1 O1) as O2. set (w2 := fold_left bind AA w1) in *.
  assert (A2 : All w2 []) by (split; [exact O2|intros x []]).
  pose proof (K_cok Q dt stop Fi d (infer Q g)) as Hc.
  pose proof (list_ok (infer Q g) Sp Q (ret g) dt (call_K Q dt stop d) (walk_s_L Q dt (call_K Q dt stop d)) Hc (body g)
                (proj2 (Forall_forall _ _) (fun s _ => walk_s_ok (infer Q g) Sp Q (ret g) dt _ Hc s))
                (map fst (params g)) 0 (map fst (params g)) F1 w2 [] Dc Ws K1 A2) as R0.
  destruct (walk_list_L Q dt (call_K Q dt stop d) (walk_s_L Q dt (call_K Q dt stop d)) (body g) 0 (map fst (params g)) F1 w2 []) as [[F3 w3] L3].
  destruct R0 as [_ A3]. intro E. injection E as <- <- <- <-. apply (All_w w3); [exact A3|]. apply Ob_close. exact (proj1 A3). Qed.
End WithTable.

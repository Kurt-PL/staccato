(** TypeParamWeakening.v -- type parameters: the walk of a generic body and that of an instance, side by side.  The instance is the same statements
    under weaker types ([weak]), in the lowering in which every transfer of a value is followed, in its block, by [SKill] of the source ([covered]).
    The facts of the instance are below those of the generic body ([Monotonicity.facts_le]), hence an accepted generic body gives an accepted
    instance ([instance_mono]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Lower Rule Ways Check Wf CallContract ModuleInline Monotonicity.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== the types ====================== *)
(** [a'], a type of the instance, is weaker than [a], the type of the generic body at the same place *)
Definition weak (a' a:option ty) : Prop := (excl_ty a' = true -> excl_ty a = true) /\ (carries a' = true -> carries a = true).
(** the decay of a value of the type [s] that arrives in a holder of the type [d] ([Rule.s1_decay]) *)
Definition dec (s d:option ty) : option kd :=
  match s, d with Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) => Some k | _, _ => None end.
Lemma dec_decays : forall a b, decays_ty a b = match dec a b with Some _ => true | None => false end.
Proof. intros [[| |[] ?]|] [[| |[] ?]|]; reflexivity. Qed.
Lemma moves_weak : forall a' a b' b, (excl_ty a' = true -> excl_ty a = true) -> (excl_ty b' = true -> excl_ty b = true) -> dec a' b' = dec a b -> moves_ty a' b' = true -> moves_ty a b = true.
Proof. intros a' a b' b Wa Wb D H. unfold moves_ty in *. rewrite dec_decays in *. rewrite D in H. apply andb_prop in H as [H N]. apply andb_prop in H as [A B].
  rewrite (Wa A), (Wb B), N. reflexivity. Qed.
#[global] Arguments moves_weak {a' a b' b} _ _ _ _.
(** a value goes on as it is where the type is the same *)
Lemma dec_self : forall a b, dec a a = dec b b.
Proof. intros [[| |[] ?]|] [[| |[] ?]|]; reflexivity. Qed.
Lemma weak_refl : forall a, weak a a. Proof. intro a. split; auto. Qed.

(* ====================== facts ====================== *)
Section Facts.
  Notation le := facts_le.
  Lemma le_E : forall x y e' e, le x y -> incl e' e -> le (with_E e' x) (with_E e y).
  Proof. intros. apply le_tail; assumption. Qed.
  Lemma le_C : forall x y c, le x y -> le (with_C c x) (with_C c y).
  Proof. intros x y c H. exact (@k_C x y [] c H). Qed.
  Lemma le_A : forall x y a' a, le x y -> acc_le a' a -> le (with_A a' x) (with_A a y).
  Proof. intros x y a' a [] Ha. constructor; cbn [with_A fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; auto.
    apply Forall2_app; [assumption|constructor; [exact Ha|constructor]]. Qed.
  Lemma le_H : forall x y h, le x y -> le (with_H h x) (with_H h y).
  Proof. intros x y h H. exact (@k_H x y [] h H). Qed.
  Lemma le_tick : forall x y, le x y -> le (tickw x) (tickw y).
  Proof. intros x y H. exact (@k_tick x y [] H). Qed.
  Lemma le_bad : forall x y (b' b:bool), le x y -> (b' = true -> b = true) -> le (if b' then with_bad x else x) (if b then with_bad y else y).
  Proof. intros x y b' b H I. destruct b'.
    - rewrite (I eq_refl). exact (@k_bad x y [] H).
    - destruct b; [|exact H]. destruct H. constructor; cbn [with_bad fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; auto. Qed.
  Lemma le_open : forall x y p l s, le x y -> le (open_blk p l s x) (open_blk p l s y).
  Proof. intros x y p l s H. exact (@k_open x y [] p l s H). Qed.
  Lemma le_close : forall x y i, le x y -> le (close_blk i x) (close_blk i y).
  Proof. intros x y i H. pose proof (le_blook H i) as B. destruct H as [P1 P2 P3 P4 P5 P6 PE PC PH PA].
    constructor; cbn [close_blk fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; auto; congruence. Qed.
  Lemma le_alt : forall x y r, le x y -> le (with_alt r x) (with_alt r y).
  Proof. intros x y r [P1 P2 P3 P4 P5 P6 PE PC PH PA PT]. constructor; cbn [with_alt fpos fnf fnblk fblk fE_ fC fA fH fend fbad falt]; auto. congruence. Qed.
  Lemma le_pos : forall x y, le x y -> fpos x = fpos y. Proof. intros x y H. exact (fl_pos H). Qed.
  Lemma le_nacc : forall x y, le x y -> nacc x = nacc y.
  Proof. intros x y H. unfold nacc. pose proof (fl_A H) as F. clear - F. induction F; cbn; congruence. Qed.
  Lemma le_acc : forall x y b p m' m, le x y -> (forall t, clash m' t = true -> clash m t = true) -> le (acc x b p m') (acc y b p m).
  Proof. intros x y b p m' m H M. unfold acc. apply le_A; [exact H|]. rewrite (le_pos H). repeat split; exact M. Qed.
  Lemma le_acc_eq : forall x y b p m, le x y -> le (acc x b p m) (acc y b p m).
  Proof. intros. apply le_acc; auto. Qed.
  (** a mode that asks for exclusivity of the value is weaker where the value is not *)
  Lemma mv_mr : forall (c' c:bool), (c' = true -> c = true) -> forall t, clash (if c' then MV else MR) t = true -> clash (if c then MV else MR) t = true.
  Proof. intros c' c I t. destruct c'; [rewrite (I eq_refl); auto|cbn; discriminate]. Qed.
  Lemma of_incl : forall a' a e, (carries a' = true -> carries a = true) -> incl (of_value a' e) (of_value a e).
  Proof. intros a' a e I. unfold of_value. destruct (carries a'); [rewrite (I eq_refl); apply incl_refl|apply incl_nil_l]. Qed.
End Facts.

(* ====================== the lowering ====================== *)
Definition simple (s:stmt) : bool := match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => false | _ => true end.
Definition is_kill (s:stmt) : bool := match s with SKill _ => true | _ => false end.
Section Low.
  Variables (P:prog) (F:frame).
  (** every transfer that the generic body makes is followed, in its block, by the emptying of its source, before any exit out of the block *)
  Fixpoint covered_s (s:stmt) : Prop :=
    let go := fix go (l:list stmt) : Prop := match l with [] => True | s::r =>
                 covered_s s /\ (forall v, simple s = true -> is_kill s = false -> transfers P F s v = true -> comes (SKill v) r) /\ go r end in
    match s with SIf a b => go a /\ go b | SLoop b | SBlk b | SLab _ b => go b | _ => True end.
  Fixpoint covered (l:list stmt) : Prop :=
    match l with [] => True | s::r =>
      covered_s s /\ (forall v, simple s = true -> is_kill s = false -> transfers P F s v = true -> comes (SKill v) r) /\ covered r end.
  Lemma covered_go : forall l,
    (fix go (l:list stmt) : Prop := match l with [] => True | s::r =>
       covered_s s /\ (forall v, simple s = true -> is_kill s = false -> transfers P F s v = true -> comes (SKill v) r) /\ go r end) l = covered l.
  Proof. induction l as [|s r IH]; [reflexivity|]. cbn [covered]. rewrite <- IH. reflexivity. Qed.
  Lemma covered_if : forall a b, covered_s (SIf a b) = (covered a /\ covered b).
  Proof. intros. cbn [covered_s]. rewrite !covered_go. reflexivity. Qed.
  Lemma covered_loop : forall b, covered_s (SLoop b) = covered b. Proof. intro b. cbn [covered_s]. rewrite covered_go. reflexivity. Qed.
  Lemma covered_lab : forall l b, covered_s (SLab l b) = covered b. Proof. intros l b. cbn [covered_s]. rewrite covered_go. reflexivity. Qed.
  Lemma covered_blk : forall b, covered_s (SBlk b) = covered b. Proof. intro b. cbn [covered_s]. rewrite covered_go. reflexivity. Qed.
End Low.

(* ====================== the two frames ====================== *)
Section Two.
  Notation le := facts_le.
  Variables (P P':prog) (dt:nat -> bool).
  (** [ti], [rett]: the typing and result type of the generic body; [ti'], [rett']: of the instance *)
  Variables (ti ti':tinfo) (rett rett':option ty).
  Hypothesis Wv : forall v, weak (tlookup (vars ti') v) (tlookup (vars ti) v).
  Hypothesis Wp : forall pl, excl_ty (place_ty ti' pl) = true -> excl_ty (place_ty ti pl) = true.
  Hypothesis Wl : forall i, weak (ret_ty rett' i) (ret_ty rett i).
  Definition rt (F:frame) : frame := mkFr (ffid F) ti' rett' (fvar F) (fdefd F) (fobj F) (fR F) (fstack F) (fcall F) (fdflt F).
  Definition typed (F:frame) : Prop := fty F = ti /\ fret F = rett.
  Definition vt (v:nat) := tlookup (vars ti) v.
  Definition vt' (v:nat) := tlookup (vars ti') v.
  (** no decay appears or disappears in the instance, at any place where a statement moves a value: a type parameter is opaque, so where one side of
      the move is of its type both are *)
  Fixpoint decays_ok (s:stmt) : Prop :=
    let go := fix go (l:list stmt) : Prop := match l with [] => True | s::r => decays_ok s /\ go r end in
    match s with
    | SCopy v u => dec (vt' u) (vt' v) = dec (vt u) (vt v)
    | SStore pl u => dec (vt' u) (place_ty ti' pl) = dec (vt u) (place_ty ti pl) /\
                     (carries (place_ty ti' pl) = true -> carries (place_ty ti pl) = true)
    | SGst u => dec (vt' u) (Some global_ty) = dec (vt u) (Some global_ty)
    | SLoad v pl => dec (place_ty ti' pl) (vt' v) = dec (place_ty ti pl) (vt v)
    | SRet us => Forall (fun iu => dec (vt' (snd iu)) (ret_ty rett' (fst iu)) = dec (vt (snd iu)) (ret_ty rett (fst iu))) (enum us)
    | SCall _ g args => match find_fn P g, find_fn P' g with
                        | Some h, Some h' => Forall (fun q => dec (vt' (snd q)) (Some (snd (snd (fst q)))) = dec (vt (snd q)) (Some (snd (fst (fst q)))))
                                                    (combine (combine (params h) (params h')) args)
                        | _, _ => True end
    | SIf a b => go a /\ go b | SLoop b | SBlk b | SLab _ b => go b
    | _ => True end.

  (** the callees: the same names of parameters, weaker types, no more routes *)
  Definition sig_le : Prop := forall g, match find_fn P g, find_fn P' g with
     | Some h, Some h' => Forall2 (fun p p' => fst p' = fst p /\ weak (Some (snd p')) (Some (snd p))) (params h) (params h') /\
                          incl (s12_routes h') (s12_routes h) /\ further_ret (s12_routes h') = further_ret (s12_routes h)
     | None, None => True
     | _, _ => False end.
  Hypothesis Sg : sig_le.

  (* ---------- the operations ---------- *)
  Lemma resolve_rt : forall F x y pl, s4_resolve (rt F) x pl = s4_resolve F y pl.
  Proof. intros F x y. induction pl as [o p|n p|c IH p]; cbn [s4_resolve].
    - reflexivity.
    - reflexivity.
    - rewrite IH. reflexivity. Qed.
  Lemma define_w : forall F x y v, typed F -> le x y ->
    let '(G',x') := s1_define (rt F) x v in let '(G,y') := s1_define F y v in G' = rt G /\ typed G /\ le x' y'.
  Proof. intros F x y v T H. unfold s1_define. cbn [rt fdefd ffid]. destruct (smem_ v (fdefd F)).
    - split; [reflexivity|]. split; [exact T|]. apply le_acc_eq, H.
    - split; [reflexivity|]. split; [exact T|exact H]. Qed.
  Lemma moveread_w : forall F x y v d d', typed F -> le x y -> (moves_ty (vt' v) d' = true -> moves_ty (vt v) d = true) ->
    le (s9_moveread (rt F) x v d') (s9_moveread F y v d).
  Proof. intros F x y v d d' T H I. unfold s9_moveread. apply le_acc; [exact H|]. apply mv_mr. unfold isx, vtype. rewrite (proj1 T). cbn [rt fty].
    exact I. Qed.
  Lemma born_rt : forall F x y v, born_var (rt F) x v = born_var F y v. Proof. reflexivity. Qed.
  Lemma decay_w : forall F x y v d d' n b, typed F -> le x y -> dec (vt' v) d' = dec (vt v) d -> le (s1_decay (rt F) x v d' n b) (s1_decay F y v d n b).
  Proof. intros F x y v d d' n b T H D.
    assert (Sh : forall G w dd, s1_decay G w v dd n b = match dec (vtype G v) dd with
        | Some k => s4_hold (acc w (BVar (ffid G) v) [star] (md_of k)) (BVar (ffid G) v) [star] k n b (Some (born_var G w v)) (nacc w)
        | None => w end).
    { intros G w dd. unfold s1_decay, dec. destruct (vtype G v) as [[| |[] ?]|]; try reflexivity; destruct dd as [[| |[] ?]|]; reflexivity. }
    rewrite !Sh. replace (vtype (rt F) v) with (vt' v) by reflexivity. replace (vtype F v) with (vt v) by (unfold vt, vtype; rewrite (proj1 T); reflexivity).
    rewrite D. destruct (dec (vt v) d) as [k|]; [|exact H]. cbn [rt ffid]. rewrite (born_rt F x y), (le_nacc H). unfold s4_hold.
    pose proof (le_acc_eq (BVar (ffid F) v) [star] (md_of k) H) as H1. rewrite (le_pos H1). apply le_H, H1. Qed.
  Lemma put_w : forall F x y u d d' c b, typed F -> le x y -> (carries d' = true -> carries d = true) -> dec (vt' u) d' = dec (vt u) d ->
    le (s3_put (rt F) x u d' c b) (s3_put F y u d c b).
  Proof. intros F x y u d d' c b T H C D. unfold s3_put. apply decay_w; [exact T| |exact D]. apply le_E; [exact H|]. apply of_incl. exact C. Qed.
  Lemma reads_w : forall F x y pl, le x y -> le (s7_read_through (rt F) x pl) (s7_read_through F y pl).
  Proof. intros F x y pl H. unfold s7_read_through. rewrite (resolve_rt F x y). cbv zeta.
    generalize (rbase (s4_resolve F y pl)). intro bb. generalize (through_reads [] (rpath (s4_resolve F y pl))). intro l.
    revert x y H. induction l as [|q r IH]; intros x y H; [exact H|]. cbn [fold_left]. apply IH. apply le_acc_eq, H. Qed.

  (* ---------- one statement that is no call ---------- *)
  Definition lq (p q:frame * facts) : Prop := fst p = rt (fst q) /\ typed (fst q) /\ le (snd p) (snd q).
  Lemma lq_define : forall F x y v, typed F -> le x y -> lq (s1_define (rt F) x v) (s1_define F y v).
  Proof. intros F x y v T H. pose proof (define_w v T H) as Q. unfold lq. destruct (s1_define (rt F) x v) as [G' x2], (s1_define F y v) as [G y2].
    cbn [fst snd]. exact Q. Qed.
  Lemma lq_self : forall F x y, typed F -> le x y -> lq (rt F, x) (F, y). Proof. intros F x y T H. exact (conj eq_refl (conj T H)). Qed.
  Lemma vt_of : forall F v, typed F -> vtype F v = vt v. Proof. intros F v T. unfold vtype, vt. rewrite (proj1 T). reflexivity. Qed.
  Lemma vt'_of : forall F v, vtype (rt F) v = vt' v. Proof. reflexivity. Qed.

  Lemma leaf_w : forall c c' st rest b F x y, (forall v g a, st <> SCall v g a) -> typed F -> le x y -> decays_ok st ->
    lq (s_leaf dt c' st rest b (rt F) x) (s_leaf dt c st rest b F y).
  Proof. intros c c' st rest b F x y NC T H D.
    assert (Bad : lq (rt F, with_bad x) (F, with_bad y)) by (apply lq_self; [exact T|exact (@le_bad x y true true H (fun q => q))]).
    pose proof (le_pos H) as Ps.
    destruct st as [v t|pl|pl|v k pl|v u|v pl|pl u|u|v|v|v u|v s|v k r|md pl|xa ya|la|lb|vs|ds g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe]; cbn [s_leaf decays_ok] in *; try exact Bad.
    - (* SObj *) unfold lq. cbn [fst snd]. unfold note_obj. cbv zeta. rewrite (le_blook H), Ps. split; [reflexivity|]. split; [exact T|].
      change (ffid (rt F)) with (ffid F).
      match goal with |- le (if _ then ?a else _) (if _ then ?d else _) => assert (H1 : le a d) by (apply le_alt; destruct (gets_out rest); [exact H|apply le_alt, H]) end.
      destruct (existsb (kills_o v) rest); [exact H1|apply le_C, H1].
    - (* SSetk *) rewrite (resolve_rt F x y). apply lq_self; [exact T|]. apply le_acc_eq, H.
    - (* SRead *) rewrite (resolve_rt F x y). apply lq_self; [exact T|]. apply le_acc_eq, H.
    - (* SRef *)
      assert (Raw : lq (s1_define (rt F) (s7_read_through (rt F) x pl) v) (s1_define F (s7_read_through F y pl) v)) by (apply lq_define; [exact T|apply reads_w, H]).
      assert (Ref : forall kk, lq
         (let r := s4_resolve (rt F) x pl in let ex := kx kk in
          let w := if ex && base_eqb (rbase r) BStat then with_bad x else x in let own := nacc w in
          let w0 := acc w (rbase r) (rpath r) (md_of kk) in let '(G, w1) := s1_define (rt F) w0 v in
          let w2 := with_E (s3_through (rthru r) (V (vhid G v) 0)) w1 in
          let w3 := with_E (s3_copy (behind pl (rcont r)) [V (vhid G v) 1; V (vhid G v) 2; V (vhid G v) 2]) w2 in let w3 := with_E (at_static pl (vnodes G v)) w3 in
          (G, s4_hold w3 (rbase r) (rpath r) kk (V (vhid G v) 0) b (rborn r) own))
         (let r := s4_resolve F y pl in let ex := kx kk in
          let w := if ex && base_eqb (rbase r) BStat then with_bad y else y in let own := nacc w in
          let w0 := acc w (rbase r) (rpath r) (md_of kk) in let '(G, w1) := s1_define F w0 v in
          let w2 := with_E (s3_through (rthru r) (V (vhid G v) 0)) w1 in
          let w3 := with_E (s3_copy (behind pl (rcont r)) [V (vhid G v) 1; V (vhid G v) 2; V (vhid G v) 2]) w2 in let w3 := with_E (at_static pl (vnodes G v)) w3 in
          (G, s4_hold w3 (rbase r) (rpath r) kk (V (vhid G v) 0) b (rborn r) own))).
      { intro kk. cbv zeta. rewrite (resolve_rt F x y). set (r := s4_resolve F y pl).
        pose proof (@le_bad x y (kx kk && base_eqb (rbase r) BStat) (kx kk && base_eqb (rbase r) BStat) H (fun q => q)) as H1.
        set (x1 := if kx kk && base_eqb (rbase r) BStat then with_bad x else x) in *.
        set (y1 := if kx kk && base_eqb (rbase r) BStat then with_bad y else y) in *.
        rewrite (le_nacc H1). pose proof (le_acc_eq (rbase r) (rpath r) (md_of kk) H1) as H2.
        pose proof (define_w v T H2) as Q. destruct (s1_define (rt F) (acc x1 _ _ _) v) as [G' x2], (s1_define F (acc y1 _ _ _) v) as [G y2].
        destruct Q as (-> & TG & H3). unfold lq. cbn [fst snd]. split; [reflexivity|]. split; [exact TG|].
        change (vhid (rt G) v) with (vhid G v). change (vnodes (rt G) v) with (vnodes G v). unfold s4_hold.
        assert (H4 : le (with_E (at_static pl (vnodes G v)) (with_E (s3_copy (behind pl (rcont r)) [V (vhid G v) 1; V (vhid G v) 2; V (vhid G v) 2]) (with_E (s3_through (rthru r) (V (vhid G v) 0)) x2)))
                        (with_E (at_static pl (vnodes G v)) (with_E (s3_copy (behind pl (rcont r)) [V (vhid G v) 1; V (vhid G v) 2; V (vhid G v) 2]) (with_E (s3_through (rthru r) (V (vhid G v) 0)) y2))))
          by (apply le_E; [apply le_E; [apply le_E; [exact H3|apply incl_refl]|apply incl_refl]|apply incl_refl]).
        rewrite (le_pos H4). apply le_H, H4. }
      destruct k; try exact Raw; apply Ref.
    - (* SCopy *) cbv zeta. rewrite !vt'_of, (vt_of v T).
      assert (H1 : le (s9_moveread (rt F) x u (vt' v)) (s9_moveread F y u (vt v)))
        by (apply moveread_w; [exact T|exact H|exact (moves_weak (proj1 (Wv u)) (proj1 (Wv v)) D)]).
      pose proof (define_w v T H1) as Q. destruct (s1_define (rt F) _ v) as [G' x2], (s1_define F _ v) as [G y2]. destruct Q as (-> & TG & H2).
      unfold lq. cbn [fst snd]. split; [reflexivity|]. split; [exact TG|]. change (vhid (rt G) v) with (vhid G v).
      rewrite !vt'_of, (vt_of v TG). apply put_w; [exact TG|exact H2|exact (proj2 (Wv v))|exact D].
    - (* SLoad *) cbv zeta. rewrite (resolve_rt F x y). set (r := s4_resolve F y pl). cbn [rt fty]. rewrite (proj1 T), !vt'_of, (vt_of v T).
      set (dk' := match vt' v with Some (TRef k _) => k | _ => KS end). set (dk := match vt v with Some (TRef k _) => k | _ => KS end).
      set (dc' := decays_ty (place_ty ti' pl) (vt' v)). set (dc := decays_ty (place_ty ti pl) (vt v)).
      assert (Dc : dc' = dc /\ (dc = true -> dk' = dk)).
      { unfold dc', dc. rewrite !dec_decays, D. split; [reflexivity|]. intro Z.
        assert (Dk_ : forall a b, dec a b <> None -> dec a b = Some (match b with Some (TRef k _) => k | _ => KS end)).
        { intros [[| |[] ?]|] [[| |[] ?]|] Nn; try reflexivity; exfalso; apply Nn; reflexivity. }
        assert (N1 : dec (place_ty ti pl) (vt v) <> None) by (intro Q; rewrite Q in Z; discriminate Z).
        assert (N2 : dec (place_ty ti' pl) (vt' v) <> None) by (rewrite D; exact N1).
        pose proof (Dk_ _ _ N1) as E1. pose proof (Dk_ _ _ N2) as E2. rewrite D, E1 in E2. injection E2 as E2. unfold dk', dk. symmetry. exact E2. }
      destruct Dc as [Dc Dk].
      assert (H1 : le (if excl_ty (place_ty ti' pl) && base_eqb (rbase r) BStat then with_bad x else x)
                      (if excl_ty (place_ty ti pl) && base_eqb (rbase r) BStat then with_bad y else y)).
      { apply le_bad; [exact H|]. intro Q. apply andb_prop in Q as [A B]. rewrite (Wp pl A), B. reflexivity. }
      set (x1 := if _ && base_eqb (rbase r) BStat then with_bad x else x) in *. set (y1 := if _ && base_eqb (rbase r) BStat then with_bad y else y) in *.
      assert (H2 : le (acc x1 (rbase r) (rpath r) (if moves_ty (place_ty ti' pl) (vt' v) then MV else MR))
                      (acc y1 (rbase r) (rpath r) (if moves_ty (place_ty ti pl) (vt v) then MV else MR)))
        by (apply le_acc; [exact H1|apply mv_mr; exact (moves_weak (Wp pl) (proj1 (Wv v)) D)]).
      pose proof (define_w v T H2) as Q. destruct (s1_define (rt F) (acc x1 _ _ _) v) as [G' x2], (s1_define F (acc y1 _ _ _) v) as [G y2].
      destruct Q as (-> & TG & H3). change (vnodes (rt G) v) with (vnodes G v). change (vhid (rt G) v) with (vhid G v).
      assert (H4 : le (with_E (of_value (vt' v) (s3_copy (view (rcont r)) (vnodes G v))) x2) (with_E (of_value (vt v) (s3_copy (view (rcont r)) (vnodes G v))) y2))
        by (apply le_E; [exact H3|apply of_incl; exact (proj2 (Wv v))]).
      rewrite Dc. destruct dc eqn:Z; unfold lq; cbn [fst snd]; (split; [reflexivity|]); (split; [exact TG|]); [|exact H4].
      rewrite (Dk eq_refl). set (x3 := with_E (of_value (vt' v) _) x2) in *. set (y3 := with_E (of_value (vt v) _) y2) in *.
      pose proof (@le_E x3 y3 (s3_through (rthru r) (V (vhid G v) 0)) _ H4 (incl_refl _)) as H5. rewrite (le_nacc H5).
      pose proof (le_acc_eq (rbase r) (rpath r ++ [star]) (md_of dk) H5) as H6. unfold s4_hold. rewrite (le_pos H6). apply le_H, H6.
    - (* SStore *) cbv zeta. cbn [rt fty]. rewrite (proj1 T). rewrite (resolve_rt F _ (s9_moveread F y u (place_ty ti pl)) pl).
      assert (H1 : le (s9_moveread (rt F) x u (place_ty ti' pl)) (s9_moveread F y u (place_ty ti pl)))
        by (apply moveread_w; [exact T|exact H|exact (moves_weak (proj1 (Wv u)) (Wp pl) (proj1 D))]).
      apply lq_self; [exact T|]. apply put_w; [exact T|apply le_acc_eq, H1|exact (proj2 D)|exact (proj1 D)].
    - (* SGst *) cbv zeta. apply lq_self; [exact T|]. apply put_w; [exact T| |auto|exact D]. apply le_acc_eq. apply moveread_w; [exact T|exact H|exact (moves_weak (proj1 (Wv u)) (fun q => q) D)].
    - (* SGld *) cbv zeta. pose proof (define_w v T (le_acc_eq BStat [] MR H)) as Q.
      destruct (s1_define (rt F) _ v) as [G' x2], (s1_define F _ v) as [G y2]. destruct Q as (-> & TG & H2).
      unfold lq. cbn [fst snd]. split; [reflexivity|]. split; [exact TG|]. apply le_E; [exact H2|apply incl_refl].
    - (* SLit *) apply lq_define; assumption.
    - (* SUnm *) cbv zeta. apply lq_define; [exact T|]. apply le_acc_eq. exact H.
    - (* SRaw *) apply lq_define; assumption.
    - (* SMng *) apply lq_define; assumption.
    - (* SAcc *) cbv zeta. rewrite (resolve_rt F x y). apply lq_self; [exact T|]. apply le_acc_eq.
      destruct md; try exact H. apply le_bad; [exact H|auto].
    - (* SRet *) apply lq_self; [exact T|]. cbn [decays_ok] in D. clear Bad Ps. rewrite (le_pos H). change (ffid (rt F)) with (ffid F). apply le_alt. revert x y H D. generalize (enum vs) as l.
      induction l as [|iv l IH]; intros x y H D; [exact H|]. inversion D as [|? ? D0 Dr]; subst. cbn [fold_left]. apply IH; [|exact Dr].
      unfold ret_one. cbv zeta. cbn [rt fret fR]. rewrite (proj2 T).
      assert (H1 : le (s9_moveread (rt F) x (snd iv) (ret_ty rett' (fst iv))) (s9_moveread F y (snd iv) (ret_ty rett (fst iv))))
        by (apply moveread_w; [exact T|exact H|exact (moves_weak (proj1 (Wv (snd iv))) (proj1 (Wl (fst iv))) D0)]).
      destruct (fR F); [apply put_w; [exact T|exact H1|exact (proj2 (Wl (fst iv)))|exact D0]|exact H1].
    - (* SCall *) exfalso. exact (NC _ _ _ eq_refl).
    - (* SRSet *) apply lq_self; [exact T|exact H].
    - (* SRPut *) cbv zeta. apply lq_self; [exact T|]. apply moveread_w; [exact T|exact H|rewrite vt'_of, (vt_of _ T); exact (moves_weak (proj1 (Wv rpw)) (proj1 (Wv rpw)) (dec_self _ _))].
    - (* SRTake *) apply lq_define; assumption.
    - (* SKill *) apply lq_self; [exact T|]. unfold end_obj. change (fobj (rt F)) with (fobj F). change (ffid (rt F)) with (ffid F). destruct (alook_ (fobj F) v) as [[bo so]|]; [|exact H].
      destruct (Nat.eqb bo b); [|exact (@le_bad x y true true H (fun q => q))]. cbv zeta.
      pose proof (le_acc_eq (BObj (ffid F) v) [] MV H) as H1. change (blook (acc x (BObj (ffid F) v) [] MV) b) with (blook x b). change (blook (acc y (BObj (ffid F) v) [] MV) b) with (blook y b). rewrite (le_blook H), Ps.
      match goal with |- le (if _ then with_bad ?a else _) (if _ then with_bad ?d else _) => assert (H2 : le a d) by (apply le_alt, le_C, H1) end.
      apply le_bad; [exact H2|auto].
    - (* SExit *) apply lq_self; [assumption|]. rewrite (le_pos H). change (ffid (rt F)) with (ffid F). apply le_alt. exact H. Qed.

  (* ---------- what holds nothing after a statement is the same in both ---------- *)
  Definition emp (F:frame) (v:nat) (s:stmt) : bool := s5_empties P F s v.
  Definition emp' (F:frame) (v:nat) (s:stmt) : bool := s5_empties P' (rt F) s v.
  Lemma transfers_le : forall F s v, typed F -> decays_ok s -> transfers P' (rt F) s v = true -> transfers P F s v = true.
  Proof. intros F s v T D H. destruct s; cbn [transfers decays_ok] in *; try exact H;
      apply andb_prop in H as [I H]; (assert (I' : isx F v = true) by (unfold isx in *; rewrite (vt_of _ T); rewrite vt'_of in I; exact (proj1 (Wv _) I))); rewrite I'; cbn [andb];
      try discriminate H; rewrite ?vt'_of, ?(vt_of _ T) in *.
    - (* SCopy *) apply andb_prop in H as [A B]. rewrite A. cbn [andb]. apply andb_prop in A as [A _]. apply Nat.eqb_eq in A. subst v.
      exact (moves_weak (proj1 (Wv _)) (proj1 (Wv _)) D B).
    - (* SStore *) apply andb_prop in H as [A B]. rewrite A. cbn [andb]. rewrite (proj1 T). cbn [rt fty] in B. apply Nat.eqb_eq in A. subst v.
      exact (moves_weak (proj1 (Wv _)) (Wp _) (proj1 D) B).
    - (* SRet *) apply existsb_exists in H as (iw & In_ & C). apply existsb_exists. exists iw. split; [exact In_|]. apply andb_prop in C as [A B]. rewrite A. cbn [andb].
      rewrite (proj2 T). apply Nat.eqb_eq in A. rewrite Forall_forall in D. specialize (D _ In_). rewrite A in D. exact (moves_weak (proj1 (Wv _)) (proj1 (Wl _)) D B).
    - (* SCall *)
      match goal with |- context [find_fn P ?g] => pose proof (Sg g) as Q; destruct (find_fn P g) as [h|], (find_fn P' g) as [h'|]; try contradiction; try discriminate H end.
      destruct Q as [Q _]. match type of H with existsb2 _ ?a _ = true => revert H D; generalize a end. intro aa. revert aa.
      induction Q as [|p p' l l' [_ W] _ IH]; intros [|a r] H D; cbn [existsb2] in *; try discriminate H.
      cbn [combine] in D. inversion D as [|? ? D0 Dr]; subst. cbn [fst snd] in D0.
      apply orb_true_iff in H as [H|H]; apply orb_true_iff; [left|right; exact (IH _ H Dr)].
      apply andb_prop in H as [A B]. rewrite A. cbn [andb]. apply Nat.eqb_eq in A. subst a. exact (moves_weak (proj1 (Wv _)) (proj1 W) D0 B). Qed.
  Lemma decays_go : forall l,
    (fix go (l:list stmt) : Prop := match l with [] => True | s::r => decays_ok s /\ go r end) l -> Forall decays_ok l.
  Proof. induction l as [|s r IH]; intro H; [constructor|]. constructor; [exact (proj1 H)|apply IH; exact (proj2 H)]. Qed.
  Lemma decays_all : forall s, decays_ok s -> forall x, In x (st_all s) -> decays_ok x.
  Proof. apply (stmt_ind_l (fun s => decays_ok s -> forall x, In x (st_all s) -> decays_ok x)). intro s.
    assert (M : forall l, Forall (fun s => decays_ok s -> forall x, In x (st_all s) -> decays_ok x) l -> Forall decays_ok l -> forall x, In x (flat_map st_all l) -> decays_ok x).
    { intros l H D x I. apply in_flat_map in I as (y & Iy & I). rewrite Forall_forall in H, D. exact (H y Iy (D y Iy) x I). }
    destruct s; try (intros D x [<-|[]]; exact D).
    - intros Ha Hb D x [<-|I]; [exact D|]. cbn [decays_ok] in D. destruct D as [Da Db]. apply in_app_or in I as [I|I]; [exact (M _ Ha (decays_go _ Da) x I)|exact (M _ Hb (decays_go _ Db) x I)].
    - intros Ha D x [<-|I]; [exact D|]. exact (M _ Ha (decays_go _ D) x I).
    - intros Ha D x [<-|I]; [exact D|]. exact (M _ Ha (decays_go _ D) x I).
    - intros Ha D x [<-|I]; [exact D|]. exact (M _ Ha (decays_go _ D) x I). Qed.
  Lemma emp_le : forall F v, typed F -> forall s, decays_ok s -> emp' F v s = true -> emp F v s = true.
  Proof. intros F v T s D. apply empties_le. intros x I _. apply transfers_le; [exact T|exact (decays_all s D x I)]. Qed.
  (** ... and conversely where the generic body is covered: for a statement with a block in it *)
  Lemma emp_cov : forall F v, typed F -> forall s, covered_s P F s -> simple s = false -> emp F v s = true -> emp' F v s = true.
  Proof. intros F v T.
    set (t := fun s => transfers P F s v). set (t' := fun s => transfers P' (rt F) s v).
    set (Stm := fun s => covered_s P F s -> simple s = false -> ways_le t' t s).
    assert (L : forall l, Forall Stm l -> covered P F l -> forall k, list_by t' l k = true -> list_by t l k = true).
    { intros l H. induction H as [|x r Hx _ IH]; intros C k Q; [exact Q|]. cbn [covered] in C. destruct C as (Cx & Kx & Cr).
      cbn [list_by] in *. fold (list_by t') in Q. fold (list_by t). apply orb_true_iff in Q. apply orb_true_iff. destruct (simple x) eqn:Sx.
      - destruct Q as [Q|Q].
        + left. destruct k; [|exact Q]. destruct x; try discriminate Sx; exact Q.
        + right. apply andb_true_iff in Q as [A B]. apply andb_true_iff. split; [|exact (IH Cr _ B)].
          destruct (leaves_by t x None) eqn:E; [reflexivity|]. exfalso.
          destruct (is_kill x) eqn:K; [destruct x; try discriminate K; cbn [leaves_by t t' transfers] in A, E; congruence|].
          assert (Tx : transfers P F x v = true) by (destruct x; try discriminate Sx; try discriminate A; cbn [leaves_by] in E; apply negb_false_iff in E; exact E).
          pose proof (Kx v eq_refl eq_refl Tx) as Cm. rewrite (@comes_by t' (SKill v) r k eq_refl eq_refl (Nat.eqb_refl v) Cm) in B. discriminate B.
      - specialize (Hx Cx Sx). destruct Q as [Q|Q].
        + left. destruct k; [exact (Hx _ Q)|exact Q].
        + right. apply andb_true_iff in Q as [A B]. apply andb_true_iff. split; [exact (Hx _ A)|exact (IH Cr _ B)]. }
    assert (S : forall s, Stm s).
    { apply (stmt_ind_l Stm). intro s. destruct s; try (unfold Stm; intros; discriminate).
      - intros Ha Hb C _ k. rewrite covered_if in C. destruct C as [Ca Cb]. rewrite !by_if, !orb_true_iff. intros [Q|Q]; [left; exact (L _ Ha Ca k Q)|right; exact (L _ Hb Cb k Q)].
      - intros H C _ k. rewrite covered_loop in C. rewrite !by_loop. destruct k; [exact (L _ H C _)|reflexivity].
      - intros H C _ k. rewrite covered_blk in C. rewrite !by_blk. exact (L _ H C _).
      - intros H C _ k. rewrite covered_lab in C. rewrite !by_lab. destruct k as [m|]; [rewrite !andb_true_iff; intros [A Q]; split; [exact A|exact (L _ H C _ Q)]|].
        rewrite !orb_true_iff. intros [Q|Q]; [left|right]; exact (L _ H C _ Q). }
    intros s C Sx E. unfold emp, emp', s5_empties in *. apply negb_true_iff in E. apply negb_true_iff.
    destruct (leaves_by (fun s => transfers P' (rt F) s v) s None) eqn:Q; [|reflexivity]. pose proof (S s C Sx None Q) as Z. unfold t in Z. congruence. Qed.
  Definition stops_ (s:stmt) : bool := match s with SRet _ | SExit _ => true | _ => false end.
  Lemma emp_eq_here : forall F v s r, typed F -> decays_ok s -> covered_s P F s ->
    (simple s = true -> is_kill s = false -> transfers P F s v = true -> comes (SKill v) r) ->
    existsb (fun x => mentions x v) r = false -> emp F v s = emp' F v s.
  Proof. intros F v s r T D C K M. destruct (emp' F v s) eqn:A; [exact (emp_le v T _ D A)|]. destruct (emp F v s) eqn:B; [|reflexivity]. exfalso.
    destruct (simple s) eqn:Sx.
    - destruct (is_kill s) eqn:Ks.
      + destruct s; try discriminate Ks. unfold emp, emp', s5_empties in *. cbn [leaves_by transfers] in *. congruence.
      + destruct (stops_ s) eqn:St; [destruct s; try discriminate St; discriminate A|].
        assert (B' : transfers P F s v = true) by (unfold emp, s5_empties in B; destruct s; try discriminate Sx; try discriminate St; cbn [leaves_by] in B; rewrite negb_involutive in B; exact B).
        specialize (K eq_refl eq_refl B'). apply comes_In in K.
        assert (Z : existsb (fun x => mentions x v) r = true).
        { apply existsb_exists. exists (SKill v). split; [exact K|]. unfold mentions. apply orb_true_iff. right. cbn [st_uses smem_ existsb]. rewrite Nat.eqb_refl. reflexivity. }
        congruence.
    - rewrite (emp_cov v T s C Sx B) in A. discriminate A. Qed.
  Lemma last_split : forall l v s, last_mention l v = Some s -> exists a r, l = a ++ s :: r /\ existsb (fun x => mentions x v) r = false.
  Proof. intros l v s. unfold last_mention. induction l as [|x r IH] using rev_ind; [discriminate|]. rewrite fold_left_app. cbn [fold_left].
    destruct (mentions x v) eqn:M.
    - intro H. injection H as <-. exists r, []. auto.
    - intro H. destruct (IH H) as (a & r' & E & N). exists a, (r' ++ [x]). split; [rewrite E, <- app_assoc; reflexivity|].
      rewrite existsb_app, N. cbn [existsb]. rewrite M. reflexivity. Qed.
  Lemma covered_app : forall F a l, covered P F (a ++ l) -> covered P F l.
  Proof. intros F. induction a as [|x a IH]; intros l H; [exact H|]. apply IH. exact (proj2 (proj2 H)). Qed.
  Lemma early_eq : forall F l v, typed F -> Forall decays_ok l -> covered P F l -> s5_early P' (rt F) l v = s5_early P F l v.
  Proof. intros F l v T D C. unfold s5_early. destruct (last_mention l v) as [s|] eqn:L; [|reflexivity]. f_equal.
    apply last_split in L as (a & r & -> & N). apply covered_app in C. destruct C as (Cs & K & _). symmetry. apply Forall_app in D as [_ D]. inversion D; subst.
    eapply emp_eq_here; [exact T|assumption|exact Cs|exact (K v)|exact N]. Qed.
  Lemma ended_w : forall F b st r d x y, typed F -> decays_ok st -> covered_s P F st ->
    (forall v, simple st = true -> is_kill st = false -> transfers P F st v = true -> comes (SKill v) r) ->
    le x y -> le (s5_ended P' (rt F) x b st r d) (s5_ended P F y b st r d).
  Proof. intros F b st r d x y T D C K. unfold s5_ended. revert x y. induction d as [|v d IH]; intros x y H; [exact H|]. cbn [fold_left].
    assert (E : ends_here P' (rt F) st r v = ends_here P F st r v).
    { unfold ends_here. destruct (mentions st v); [|reflexivity]. destruct (existsb (fun s => mentions s v) r) eqn:N; [reflexivity|].
      cbn [andb negb]. f_equal. symmetry. eapply emp_eq_here; [exact T|exact D|exact C|exact (K v)|exact N]. }
    rewrite E. apply IH. destruct (ends_here P F st r v); [|exact H]. rewrite (born_rt F x y). change (vhid (rt F) v) with (vhid F v).
    rewrite (le_blook H), (le_pos H). apply le_C, H. Qed.

  (* ---------- the walk ---------- *)
  Definition call_w (c' c:caller) : Prop := forall F x y v g args b, typed F -> le x y -> decays_ok (SCall v g args) ->
    lq (c' (rt F) x v g args b) (c F y v g args b).
  Variables c' c : caller.
  Hypothesis Cw : call_w c' c.
  Definition walk_w (s:stmt) : Prop := forall b F x y, typed F -> le x y -> covered_s P F s -> decays_ok s ->
    compound s = true -> lq (walk_s P' dt c' s b (rt F) x) (walk_s P dt c s b F y).
  Lemma cov_typed : forall F G l, typed F -> typed G -> covered P F l -> covered P G l.
  Proof. intros F G l TF TG.
    assert (Tr : forall s v, transfers P G s v = transfers P F s v).
    { intros s v. destruct s; try reflexivity; cbn [transfers]; unfold isx, vtype; rewrite ?(proj1 TF), ?(proj1 TG), ?(proj2 TF), ?(proj2 TG); reflexivity. }
    assert (A : forall s, covered_s P F s -> covered_s P G s).
    { apply (stmt_ind_l (fun s => covered_s P F s -> covered_s P G s)). intro s.
      assert (M : forall l, Forall (fun s => covered_s P F s -> covered_s P G s) l -> covered P F l -> covered P G l).
      { intros l0 H. induction H as [|x r Hx _ IH]; cbn [covered]; [auto|]. intros (A & B & C). split; [auto|]. split; [|auto].
        intros v S K Q. rewrite Tr in Q. exact (B v S K Q). }
      destruct s; try (intros _; exact I).
      - intros Ha Hb Q. rewrite covered_if in *. destruct Q. split; [exact (M _ Ha H)|exact (M _ Hb H0)].
      - intros H Q. rewrite covered_loop in *. exact (M _ H Q).
      - intros H Q. rewrite covered_blk in *. exact (M _ H Q).
      - intros H Q. rewrite covered_lab in *. exact (M _ H Q). }
    induction l as [|x r IH]; cbn [covered]; [auto|]. intros (Q1 & Q2 & Q3). split; [auto|]. split; [|auto]. intros v S K Q. rewrite Tr in Q. exact (Q2 v S K Q). Qed.
  Lemma list_w : forall l, Forall walk_w l -> forall b d F x y, typed F -> le x y -> covered P F l -> Forall decays_ok l ->
    lq (walk_list P' dt c' (walk_s P' dt c') l b d (rt F) x) (walk_list P dt c (walk_s P dt c) l b d F y).
  Proof. intros l H. induction H as [|s r Hs _ IH]; intros b d F x y T L C D; [apply lq_self; assumption|].
    cbn [covered] in C. destruct C as (Cs & K & Cr). inversion D as [|? ? Ds Dr]; subst.
    assert (Decl : forall v t, s = SDecl v t ->
      lq (walk_list P' dt c' (walk_s P' dt c') (s::r) b d (rt F) x) (walk_list P dt c (walk_s P dt c) (s::r) b d F y)).
    { intros v t ->. cbn [walk_list]. assert (EQ : s5_early P' (rt F) r v = s5_early P F r v) by (eapply early_eq; [exact T|exact Dr|exact Cr]). rewrite EQ.
      assert (Ds' : decl_seq x b r v = decl_seq y b r v) by (unfold decl_seq; rewrite (le_pos L); reflexivity).
      rewrite Ds'. unfold s5_declare. change (vhid (rt F) v) with (vhid F v). rewrite (le_blook L).
      change (fr_var (rt F) v (b, decl_seq y b r v)) with (rt (fr_var F v (b, decl_seq y b r v))).
      apply IH; [exact T| |eapply cov_typed; [| |exact Cr]; exact T|exact Dr].
      destruct (s5_early P F r v); [exact L|]. apply le_C, L. }
    assert (Leaf : (forall v t, s <> SDecl v t) -> compound s = false ->
      lq (walk_list P' dt c' (walk_s P' dt c') (s::r) b d (rt F) x) (walk_list P dt c (walk_s P dt c) (s::r) b d F y)).
    { intros Nd Nc.
      assert (Q : forall PP cc G u, walk_list PP dt cc (walk_s PP dt cc) (s::r) b d G u =
                 let '(G1,u1) := s_leaf dt cc s r b G (s5_ended PP G (tickw u) b s r d) in walk_list PP dt cc (walk_s PP dt cc) r b d G1 u1).
      { intros. destruct s; try discriminate Nc; try reflexivity. exfalso. exact (Nd _ _ eq_refl). }
      rewrite !Q. assert (H1 : le (s5_ended P' (rt F) (tickw x) b s r d) (s5_ended P F (tickw y) b s r d)) by (eapply ended_w; [exact T|exact Ds|exact Cs|exact K|exact (le_tick L)]).
      set (x1 := s5_ended P' (rt F) (tickw x) b s r d) in *. set (y1 := s5_ended P F (tickw y) b s r d) in *.
      assert (H2 : lq (s_leaf dt c' s r b (rt F) x1) (s_leaf dt c s r b F y1)).
      { destruct s; try (apply leaf_w; [intros ? ? ?; discriminate|exact T|exact H1|exact Ds]). cbn [s_leaf]. apply Cw; assumption. }
      destruct (s_leaf dt c' s r b (rt F) x1) as [G' x2], (s_leaf dt c s r b F y1) as [G y2]. destruct H2 as (E & TG & H3). cbn [fst snd] in *. subst G'.
      apply IH; [exact TG|exact H3|eapply cov_typed; [exact T|exact TG|exact Cr]|exact Dr]. }
    destruct (compound s) eqn:Cm.
    - assert (Q : forall PP cc G u, walk_list PP dt cc (walk_s PP dt cc) (s::r) b d G u =
                 let '(G1,u1) := walk_s PP dt cc s b G u in walk_list PP dt cc (walk_s PP dt cc) r b d G1 (s5_ended PP G1 u1 b s r d)).
      { intros. destruct s; try discriminate Cm; reflexivity. }
      rewrite !Q. pose proof (Hs b F x y T L Cs Ds Cm) as H1.
      destruct (walk_s P' dt c' s b (rt F) x) as [G' x2], (walk_s P dt c s b F y) as [G y2]. destruct H1 as (E & TG & H3). cbn [fst snd] in *. subst G'.
      assert (CsG : covered_s P G s).
      { pose proof (cov_typed (F:=F) (G:=G) [s] T TG) as Z. cbn [covered] in Z. apply Z. split; [exact Cs|]. split; [|exact I].
        intros v Sm Kl Q0. exfalso. destruct s; try discriminate Cm; discriminate Sm. }
      apply IH; [exact TG| |eapply cov_typed; [exact T|exact TG|exact Cr]|exact Dr]. apply ended_w; [exact TG|exact Ds|exact CsG| |exact H3].
      intros v Sm. exfalso. destruct s; try discriminate Cm; discriminate Sm.
    - destruct s; try (apply Leaf; [intros ? ?; discriminate|reflexivity]). exact (Decl _ _ eq_refl). Qed.
  Lemma block_w : forall l, Forall walk_w l -> forall (lp:bool) b F x y, typed F -> le x y -> covered P F l -> Forall decays_ok l ->
    lq (let i := fnblk x in let u := open_blk (Some b) lp (S (fpos x)) x in
        let '(G,u1) := walk_list P' dt c' (walk_s P' dt c') l i [] (rt F) u in (G, close_blk i u1))
       (let i := fnblk y in let u := open_blk (Some b) lp (S (fpos y)) y in
        let '(G,u1) := walk_list P dt c (walk_s P dt c) l i [] F u in (G, close_blk i u1)).
  Proof. intros l Hl lp b F x y T L C D. cbv zeta. rewrite (le_pos L), (fl_nb L).
    pose proof (list_w Hl (fnblk y) [] T (le_open (Some b) lp (S (fpos y)) L) C D) as H.
    destruct (walk_list P' dt c' _ l _ _ _ _) as [G' x2], (walk_list P dt c _ l _ _ _ _) as [G y2].
    destruct H as (E & TG & H). cbn [fst snd] in *. subst G'. split; [reflexivity|split; [exact TG|apply le_close, H]]. Qed.
  Lemma walk_all : forall s, walk_w s.
  Proof. apply (stmt_ind_l walk_w). intro s. destruct s; try (intros b0 F0 x0 y0 _ _ _ _ Z; discriminate Z).
    - intros Ha Hb bb F0 x0 y0 T L C D _. rewrite covered_if in C. destruct C as [Ca Cb]. cbn [decays_ok] in D. destruct D as [Da Db].
      apply decays_go in Da. apply decays_go in Db. cbn [walk_s]. cbv zeta.
      match goal with |- context [walk_list P dt c (walk_s P dt c) ?la (fnblk y0) [] F0 _] =>
        pose proof (block_w (l:=la) Ha false bb T L Ca Da) as H1 end. cbv zeta in H1.
      match type of H1 with lq (let '(G,u) := ?m1 in _) (let '(G0,u0) := ?m2 in _) => destruct m1 as [G' x2], m2 as [G y2] end.
      destruct H1 as (E & TG & H). cbn [fst snd] in E, TG, H. rewrite E.
      match goal with |- lq (let '(G1,u1) := ?m1 in _) (let '(G2,u2) := ?m2 in _) => assert (H2 : lq m1 m2) end.
      { eapply block_w; [exact Hb|exact TG|exact H|eapply cov_typed; [exact T|exact TG|exact Cb]|exact Db]. }
      match type of H2 with lq ?m1 ?m2 => destruct m1 as [G3 x3], m2 as [G4 y3] end.
      destruct H2 as (E2 & TG2 & H2). cbn [fst snd] in *. split; [exact E2|]. split; [exact TG2|]. cbn [snd].
      rewrite (le_pos L), (le_pos H), (le_pos H2). apply le_alt, le_alt. exact H2.
    - intros Hl bb F0 x0 y0 T L C D _. rewrite covered_loop in C. cbn [decays_ok] in D. apply decays_go in D. cbn [walk_s]. cbv zeta.
      pose proof (block_w Hl true bb T L C D) as H1. cbv zeta in H1.
      match type of H1 with lq (let '(G,u) := ?m1 in _) (let '(G0,u0) := ?m2 in _) => destruct m1 as [G' x2], m2 as [G y2] end.
      destruct H1 as (E & TG & H). cbn [fst snd] in E, TG, H. rewrite (le_pos L), (le_pos H). split; [exact E|]. split; [exact TG|]. apply le_alt. exact H.
    - intros Hl bb F0 x0 y0 T L C D _. rewrite covered_blk in C. cbn [decays_ok] in D. apply decays_go in D. cbn [walk_s]. eapply block_w; [exact Hl|exact T|exact L|exact C|exact D].
    - intros Hl bb F0 x0 y0 T L C D _. rewrite covered_lab in C. cbn [decays_ok] in D. apply decays_go in D. cbn [walk_s]. cbv zeta.
      pose proof (block_w Hl false bb T L C D) as H1. cbv zeta in H1.
      match type of H1 with lq (let '(G,u) := ?m1 in _) (let '(G0,u0) := ?m2 in _) => destruct m1 as [G' x2], m2 as [G y2] end.
      destruct H1 as (E & TG & H). cbn [fst snd] in E, TG, H. rewrite (fl_nb L) in H |- *. rewrite E, (le_pos H).
      split; [reflexivity|]. split; [exact TG|]. apply le_alt. exact H. Qed.
  Lemma body_w : forall l b d F x y, typed F -> le x y -> covered P F l -> Forall decays_ok l ->
    lq (walk_body P' dt c' l b d (rt F) x) (walk_body P dt c l b d F y).
  Proof. intros. unfold walk_body. apply list_w; try assumption. apply Forall_forall. intros s _. apply walk_all. Qed.
End Two.

(* ====================== the call judged by signature, and the body ====================== *)
Section Body.
  Notation le := facts_le.
  Variables (P P':prog) (dt:nat -> bool).
  Variables (ti ti':tinfo) (rett rett':option ty).
  Hypothesis Wv : forall v, weak (tlookup (vars ti') v) (tlookup (vars ti) v).
  Hypothesis Sg : sig_le P P'.
  Notation rt := (rt ti' rett').
  Notation typed := (typed ti rett).

  Lemma call_args : forall F h h' args b x y, typed F -> le x y ->
    Forall2 (fun p p' => fst p' = fst p /\ weak (Some (snd p')) (Some (snd p))) (params h) (params h') ->
    Forall (fun q => dec (tlookup (vars ti') (snd q)) (Some (snd (snd (fst q)))) = dec (tlookup (vars ti) (snd q)) (Some (snd (fst (fst q)))))
           (combine (combine (params h) (params h')) args) ->
    le (call_pre (rt F) x h' args b) (call_pre F y h args b) /\ call_A (rt F) x h' args = call_A F y h args.
  Proof. intros F h h' args b x y T H Pa Dc. split.
    - unfold call_pre. cbv zeta. rewrite (le_pos H).
      set (bad' := nodup_b _). set (bad := nodup_b (map snd (filter _ (combine (params h) args)))).
      assert (Nd : bad = true -> bad' = true).
      { unfold bad, bad'. clear bad bad' H. intro Q.
        assert (Sub : forall (l:list (nat*ty)) l' aa (ct:nat -> nat),
                  Forall2 (fun p p' => fst p' = fst p /\ weak (Some (snd p')) (Some (snd p))) l l' ->
                  Forall (fun q => dec (tlookup (vars ti') (snd q)) (Some (snd (snd (fst q)))) = dec (tlookup (vars ti) (snd q)) (Some (snd (fst (fst q))))) (combine (combine l l') aa) ->
                  (forall z, In z (map snd (filter (fun pa => isx (rt F) (snd pa) && (Nat.ltb 1 (ct (snd pa)) || moves_ty (vtype (rt F) (snd pa)) (Some (snd (fst pa))))) (combine l' aa))) ->
                             In z (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (ct (snd pa)) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) (combine l aa)))) /\
                  (nodup_b (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (ct (snd pa)) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) (combine l aa))) = true ->
                   nodup_b (map snd (filter (fun pa => isx (rt F) (snd pa) && (Nat.ltb 1 (ct (snd pa)) || moves_ty (vtype (rt F) (snd pa)) (Some (snd (fst pa))))) (combine l' aa))) = true)).
        { intros l l' aa ct Q2. revert aa. induction Q2 as [|p p' l l' [_ W] _ IH]; intros [|a aa] Dz; cbn [combine filter map]; try (split; [intros z []|auto]).
          cbn [combine] in Dz. inversion Dz as [|? ? Dz0 Dzr]; subst. cbn [fst snd] in Dz0.
          destruct (IH aa Dzr) as [I N]. cbn [fst snd].
          assert (Imp : isx (rt F) a && (Nat.ltb 1 (ct a) || moves_ty (vtype (rt F) a) (Some (snd p'))) = true -> isx F a && (Nat.ltb 1 (ct a) || moves_ty (vtype F a) (Some (snd p))) = true).
          { intro Z. apply andb_prop in Z as [A B]. apply andb_true_iff. split.
            - unfold isx, vtype in *. rewrite (proj1 T). exact (proj1 (Wv a) A).
            - apply orb_true_iff in B. apply orb_true_iff. destruct B as [B|B]; [left; exact B|right].
              unfold vtype in *. rewrite (proj1 T). exact (moves_weak (proj1 (Wv a)) (proj1 W) Dz0 B). }
          destruct (isx (rt F) a && (Nat.ltb 1 (ct a) || moves_ty (vtype (rt F) a) (Some (snd p')))) eqn:E'.
          - rewrite (Imp eq_refl). cbn [map nodup_b snd]. split.
            + intros z [<-|Z]; [left; reflexivity|right; exact (I _ Z)].
            + intro Z. apply andb_prop in Z as [A B]. apply andb_true_iff. split; [|exact (N B)].
              apply negb_true_iff. apply negb_true_iff in A. unfold smem_ in *. destruct (existsb (Nat.eqb a) (map snd (filter (fun pa => isx (rt F) (snd pa) && (Nat.ltb 1 (ct (snd pa)) || moves_ty (vtype (rt F) (snd pa)) (Some (snd (fst pa))))) (combine l' aa)))) eqn:Ex; [|reflexivity].
              apply existsb_exists in Ex as (z & Iz & Ez). apply I in Iz.
              assert (existsb (Nat.eqb a) (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (ct (snd pa)) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) (combine l aa))) = true)
                by (apply existsb_exists; exists z; split; assumption). congruence.
          - destruct (isx F a && (Nat.ltb 1 (ct a) || moves_ty (vtype F a) (Some (snd p)))); cbn [map nodup_b snd]; split.
            + intros z Z. right. exact (I _ Z).
            + intro Z. apply andb_prop in Z as [_ B]. exact (N B).
            + exact I.
            + exact N. }
        exact (proj2 (Sub _ _ args (fun v => count_ v args) Pa Dc) Q). }
      assert (H1 : le (if bad' then x else with_bad x) (if bad then y else with_bad y)).
      { destruct bad eqn:B1.
        - rewrite (Nd eq_refl). exact H.
        - destruct H as [P1 P2 P3 P4 P5 P6 PE PC PH PA].
          destruct bad'; constructor; cbn [with_bad fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; auto. }
      assert (Ix : forall (w:facts) (bb:bool), fpos (if bb then w else with_bad w) = fpos w) by (intros w []; reflexivity).
      revert H1. generalize (if bad' then x else with_bad x) (if bad then y else with_bad y). generalize (fpos y). intro t.
      clear bad bad' Nd Ix H. revert args Pa Dc. generalize (params h) (params h'). intros l l' args Q. revert args.
      induction Q as [|p p' l l' [Nm W] _ IH]; intros [|a args] Dc u v H1; cbn [combine fold_left]; try exact H1.
      cbn [combine] in Dc. inversion Dc as [|? ? D0 Dr]; subst. cbn [fst snd] in D0. destruct p as [pn pt], p' as [pn' pt']. cbn [fst snd] in *. subst pn'.
      apply IH; [exact Dr|]. change (ffid (rt F)) with (ffid F). change (fcall (rt F)) with (fcall F).
      apply put_w with (ti := ti) (ti' := ti') (rett := rett); [exact T| |exact (proj2 W)|exact D0].
      apply le_C. apply moveread_w with (ti := ti) (ti' := ti') (rett := rett); [exact T|exact H1|exact (moves_weak (proj1 (Wv a)) (proj1 W) D0)].
    - unfold call_A. unfold holder_. cbn [rt ffid fcall]. clear Dc H. revert Pa. generalize (params h) (params h'). intros l l' Q. revert args.
      induction Q as [|p p' l l' [Nm _] _ IH]; intros [|a args]; cbn [combine filter map]; try reflexivity. cbn [fst]. rewrite Nm. f_equal. apply IH. Qed.

  Lemma call_sig_w : forall d, call_w P P' ti ti' rett rett' (call_s P' dt st_sig d) (call_s P dt st_sig d).
  Proof. intros d F x y v g args b T H D.
    rewrite <- (@call_depth0 _ P' dt st_sig d), <- (@call_depth0 _ P dt st_sig d).
    pose proof (Sg g) as S. cbn [decays_ok] in D.
    destruct (find_fn P g) as [h|] eqn:E, (find_fn P' g) as [h'|] eqn:E'; try contradiction.
    2:{ cbn [call_s]. rewrite E, E'. apply lq_self; [exact T|exact (@le_bad x y true true H (fun q => q))]. }
    destruct S as [Pa Ro].
    rewrite (@call_f_sig _ P' dt 0 (rt F) x v g args b h' E'), (@call_f_sig _ P dt 0 F y v g args b h E).
    destruct (call_args h h' args b T H Pa D) as [H1 A]. rewrite A. change (call_R (rt F) x) with (call_R F y).
    assert (H2 : le (with_E (call_routes h' (call_A F y h args) (call_R F y)) (call_pre (rt F) x h' args b))
                    (with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F y h args b)))
      by (apply le_E; [exact H1|apply routes_incl; [exact (proj1 Ro)|exact (proj2 Ro)]]).
    rewrite (le_pos H). unfold call_post. cbv zeta. rewrite (le_pos (le_tick H2)).
    match goal with |- context [with_C ?c0 (tickw ?u)] => idtac end.
    pose proof (le_C (mkC (call_R F y) (fpos y) (inr (Some (fpos (tickw (with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F y h args b)))))) None) (le_tick H2)) as H3.
    change (fr_call (rt F)) with (rt (fr_call F)). assert (Tc : typed (fr_call F)) by exact T.
    revert H3. generalize (with_C (mkC (call_R F y) (fpos y) (inr (Some (fpos (tickw (with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F y h args b)))))) None)
                           (tickw (with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F y h args b)))).
    generalize (with_C (mkC (call_R F y) (fpos y) (inr (Some (fpos (tickw (with_E (call_routes h (call_A F y h args) (call_R F y)) (call_pre F y h args b)))))) None)
                           (tickw (with_E (call_routes h' (call_A F y h args) (call_R F y)) (call_pre (rt F) x h' args b)))).
    revert Tc. generalize (fr_call F) as F0. induction v as [|vv r IH]; intros F0 Tc u1 u2 H3; [apply lq_self; assumption|]. cbn [fold_left].
    unfold recv_one at 2 4. pose proof (define_w (ti:=ti) (rett:=rett) ti' rett' vv Tc H3) as Q.
    match type of Q with let '(_,_) := ?a in let '(_,_) := ?c0 in _ => destruct a as [G' x2], c0 as [G y2] end.
    destruct Q as (-> & TG & H4). apply IH; [exact TG|]. change (vnodes (rt G) vv) with (vnodes G vv). apply le_E; [exact H4|]. apply of_incl.
    unfold vtype. rewrite (proj1 TG). exact (proj2 (Wv vv)). Qed.
End Body.

(* ====================== the types written in a statement are not read by the walk ====================== *)
(** an instance writes other types at the declarations of its variables and objects; they reach the rule through [infer] only *)
Fixpoint er (s:stmt) : stmt :=
  match s with
  | SDecl v _ => SDecl v TInt | SObj v _ => SObj v TInt
  | SRTake v _ r q => SRTake v KX r q   (* the tribe written there is a written type too: the walk does not read it *)
  | SIf a b => SIf (map er a) (map er b) | SLoop b => SLoop (map er b) | SBlk b => SBlk (map er b)
  | SLab l b => SLab l (map er b)
  | _ => s end.
Definition er_go (l:list stmt) : Prop := Forall (fun s => st_defs (er s) = st_defs s /\ st_uses (er s) = st_uses s) l.
Lemma er_vars : forall s, st_defs (er s) = st_defs s /\ st_uses (er s) = st_uses s.
Proof. apply (stmt_ind_l (fun s => st_defs (er s) = st_defs s /\ st_uses (er s) = st_uses s)). intro s.
  assert (M : forall l, er_go l ->
     (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_defs s ++ go r end) (map er l) =
     (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_defs s ++ go r end) l /\
     (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_uses s ++ go r end) (map er l) =
     (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_uses s ++ go r end) l).
  { intros l H. induction H as [|x r [A B] _ [C D]]; [split; reflexivity|]. cbn [map]. split; [rewrite A, C|rewrite B, D]; reflexivity. }
  destruct s; try (split; reflexivity).
  - intros Ha Hb. destruct (M _ Ha) as [A B], (M _ Hb) as [C D]. cbn [er st_defs st_uses]. split; [rewrite A, C|rewrite B, D]; reflexivity.
  - intro H. cbn [er st_defs st_uses]. exact (M _ H).
  - intro H. cbn [er st_defs st_uses]. exact (M _ H).
  - intro H. cbn [er st_defs st_uses]. exact (M _ H). Qed.
Lemma er_mentions : forall s v, mentions (er s) v = mentions s v.
Proof. intros. unfold mentions. rewrite (proj1 (er_vars s)), (proj2 (er_vars s)). reflexivity. Qed.
Lemma er_compound : forall s, compound (er s) = compound s. Proof. intros []; reflexivity. Qed.
Lemma er_empties : forall PP F v s, s5_empties PP F (er s) v = s5_empties PP F s v.
Proof. intros PP F v s. unfold s5_empties. f_equal. generalize (@None nat). revert s. set (t := fun s => transfers PP F s v).
  assert (M : forall l, Forall (fun s => forall k, leaves_by t (er s) k = leaves_by t s k) l -> forall k, list_by t (map er l) k = list_by t l k).
  { intros l H. induction H as [|x r Hx _ IH]; intro k; [reflexivity|]. cbn [map list_by]. fold (list_by t). rewrite !Hx, IH. reflexivity. }
  apply (stmt_ind_l (fun s => forall k, leaves_by t (er s) k = leaves_by t s k)). intro s. destruct s; try reflexivity.
  - intros Ha Hb k. cbn [er]. rewrite !by_if, (M _ Ha), (M _ Hb). reflexivity.
  - intros H k. cbn [er]. rewrite !by_loop, (M _ H). reflexivity.
  - intros H k. cbn [er]. rewrite !by_blk. exact (M _ H k).
  - intros H k. cbn [er]. rewrite !by_lab, !(M _ H). reflexivity. Qed.
Lemma er_last : forall l v, last_mention (map er l) v = option_map er (last_mention l v).
Proof. intros l v. unfold last_mention. induction l as [|x r IH] using rev_ind; [reflexivity|]. rewrite map_app, !fold_left_app. cbn [map fold_left].
  rewrite er_mentions. destruct (mentions x v); [reflexivity|exact IH]. Qed.
Lemma er_early : forall PP F l v, s5_early PP F (map er l) v = s5_early PP F l v.
Proof. intros. unfold s5_early. rewrite er_last. destruct (last_mention l v) as [s|]; [|reflexivity]. cbn [option_map].
  rewrite (proj1 (er_vars s)), er_empties. reflexivity. Qed.
Lemma er_exists : forall l v, existsb (fun s => mentions s v) (map er l) = existsb (fun s => mentions s v) l.
Proof. induction l as [|x r IH]; intro v; [reflexivity|]. cbn [map existsb]. rewrite er_mentions, IH. reflexivity. Qed.
Lemma er_ended : forall PP F w b s r d, s5_ended PP F w b (er s) (map er r) d = s5_ended PP F w b s r d.
Proof. intros. unfold s5_ended. revert w. induction d as [|v d IH]; intro w; [reflexivity|]. cbn [fold_left].
  assert (E : ends_here PP F (er s) (map er r) v = ends_here PP F s r v).
  { unfold ends_here. rewrite er_mentions, er_exists, (proj1 (er_vars s)), er_empties. reflexivity. }
  rewrite E. apply IH. Qed.

Lemma er_gets : forall l, gets_out (map er l) = gets_out l.
Proof.
  assert (G : forall l, (fix go (l:list stmt) : bool * list nat * bool := match l with [] => (true, [], false)
      | x::r => let '(f, e, t) := outs x in if f then let '(f2, e2, t2) := go r in (f2, e ++ e2, t || t2) else (false, e, t) end) l = outsl l).
  { induction l as [|x r IH]; [reflexivity|]. cbn [outsl]. rewrite IH. reflexivity. }
  assert (M : forall l, Forall (fun s => outs (er s) = outs s) l -> outsl (map er l) = outsl l).
  { intros l H. induction H as [|x r A _ IH]; [reflexivity|]. cbn [map outsl]. rewrite A, IH. reflexivity. }
  assert (W : forall s, outs (er s) = outs s).
  { apply (stmt_ind_l (fun s => outs (er s) = outs s)). intro s. destruct s; try reflexivity.
    - intros Ha Hb. cbn [er outs]. rewrite (G (map er a)), (G (map er b)), (G a), (G b), (M _ Ha), (M _ Hb). reflexivity.
    - intros Ha. cbn [er outs]. rewrite (G (map er b)), (G b), (M _ Ha). reflexivity.
    - intros Ha. cbn [er outs]. rewrite (G (map er b)), (G b), (M _ Ha). reflexivity.
    - intros Ha. cbn [er outs]. rewrite (G (map er b)), (G b), (M _ Ha). reflexivity. }
  intro l. unfold gets_out. rewrite (M l); [reflexivity|]. apply Forall_forall. intros s _. apply W. Qed.
Lemma er_objs : forall s, st_objs (er s) = st_objs s.
Proof. apply (stmt_ind_l (fun s => st_objs (er s) = st_objs s)). intro s.
  assert (M : forall l, Forall (fun s => st_objs (er s) = st_objs s) l ->
     (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_objs s ++ go r end) (map er l) =
     (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_objs s ++ go r end) l).
  { intros l H. induction H as [|x r A _ IH]; [reflexivity|]. cbn [map]. rewrite A, IH. reflexivity. }
  destruct s; try reflexivity.
  - intros Ha Hb. cbn [er st_objs]. rewrite (M _ Ha), (M _ Hb). reflexivity.
  - intros Ha. exact (M _ Ha).
  - intros Ha. exact (M _ Ha).
  - intros Ha. exact (M _ Ha). Qed.
Lemma er_names : forall o l, existsb (fun s => names s o) (map er l) = existsb (fun s => names s o) l.
Proof. intros o l. induction l as [|x r IH]; [reflexivity|]. cbn [map existsb]. rewrite IH. unfold names. rewrite er_objs. reflexivity. Qed.
Lemma er_kills : forall o l, existsb (kills_o o) (map er l) = existsb (kills_o o) l.
Proof. intros o l. induction l as [|x r IH]; [reflexivity|]. cbn [map existsb]. rewrite IH. destruct x; reflexivity. Qed.
Lemma er_s_leaf : forall dt c s r b F w, s_leaf dt c (er s) (map er r) b F w = s_leaf dt c s r b F w.
Proof. intros. destruct s; try reflexivity; cbn [er s_leaf].
  - unfold note_obj. rewrite er_gets, er_kills. reflexivity.
  - unfold end_obj. rewrite er_names. reflexivity. Qed.
Section Erase.
  Variables (P:prog) (dt:nat -> bool) (c:caller).
  Definition walk_er (s:stmt) : Prop := forall b F w, walk_s P dt c (er s) b F w = walk_s P dt c s b F w.
  Lemma list_er : forall l, Forall walk_er l -> forall b d F w,
    walk_list P dt c (walk_s P dt c) (map er l) b d F w = walk_list P dt c (walk_s P dt c) l b d F w.
  Proof. intros l H. induction H as [|s r Hs _ IH]; intros b d F w; [reflexivity|].
    assert (Q : forall y t G u, (forall v t0, y <> SDecl v t0) ->
       walk_list P dt c (walk_s P dt c) (y::t) b d G u =
       if compound y then let '(G1,u1) := walk_s P dt c y b G u in walk_list P dt c (walk_s P dt c) t b d G1 (s5_ended P G1 u1 b y t d)
       else let '(G1,u1) := s_leaf dt c y t b G (s5_ended P G (tickw u) b y t d) in walk_list P dt c (walk_s P dt c) t b d G1 u1).
    { intros y t G u N. destruct y; try reflexivity. exfalso. exact (N _ _ eq_refl). }
    change (map er (s::r)) with (er s :: map er r).
    assert (L : (forall v t0, s <> SDecl v t0) -> walk_list P dt c (walk_s P dt c) (er s :: map er r) b d F w =
                                                  walk_list P dt c (walk_s P dt c) (s::r) b d F w).
    { intro N. rewrite (Q s r F w N), Q by (intros v t0; destruct s; try discriminate; exfalso; exact (N _ _ eq_refl)).
      rewrite er_compound. destruct (compound s).
      - rewrite Hs. destruct (walk_s P dt c s b F w) as [G u]. rewrite er_ended. apply IH.
      - rewrite er_ended, er_s_leaf. destruct (s_leaf dt c s r b F _) as [G u]. apply IH. }
    destruct s; try (apply L; intros ? ?; discriminate).
    cbn [er walk_list]. rewrite er_early. unfold decl_seq.
    destruct (s5_declare F w b _ v _) as [G u]. apply IH. Qed.
  Lemma s_er : forall s, walk_er s.
  Proof. apply (stmt_ind_l walk_er). intro s. destruct s; try (intros b0 F0 w0; reflexivity).
    - intros Ha Hb b0 F0 w0. cbn [er walk_s]. rewrite (list_er Ha).
      match goal with |- context [walk_list P dt c ?ws a ?i ?d ?F ?w] => destruct (walk_list P dt c ws a i d F w) end. rewrite (list_er Hb).
      match goal with |- context [walk_list P dt c ?ws b ?i ?d ?F ?w] => destruct (walk_list P dt c ws b i d F w) end. reflexivity.
    - intros H b0 F0 w0. cbn [er walk_s]. rewrite (list_er H). match goal with |- context [walk_list P dt c ?ws ?l ?i ?d ?F ?w] => destruct (walk_list P dt c ws l i d F w) end. reflexivity.
    - intros H b0 F0 w0. cbn [er walk_s]. rewrite (list_er H). match goal with |- context [walk_list P dt c ?ws ?l ?i ?d ?F ?w] => destruct (walk_list P dt c ws l i d F w) end. reflexivity.
    - intros H b0 F0 w0. cbn [er walk_s]. rewrite (list_er H). match goal with |- context [walk_list P dt c ?ws ?l ?i ?d ?F ?w] => destruct (walk_list P dt c ws l i d F w) end. reflexivity. Qed.
  Lemma body_er : forall l b d F w, walk_body P dt c (map er l) b d F w = walk_body P dt c l b d F w.
  Proof. intros. unfold walk_body. apply list_er. apply Forall_forall. intros s _. apply s_er. Qed.
End Erase.

(* ====================== the theorem ====================== *)
Section Instance.
  Variables (P P':prog) (dt:nat -> bool) (g g':fn).
  Let ti := infer P g. Let ti' := infer P' g'.
  Hypothesis Wv : forall v, weak (tlookup (vars ti') v) (tlookup (vars ti) v).
  Hypothesis Wp : forall pl, excl_ty (place_ty ti' pl) = true -> excl_ty (place_ty ti pl) = true.
  Hypothesis Wl : forall i, weak (ret_ty (ret g') i) (ret_ty (ret g) i).
  Hypothesis Sg : sig_le P P'.
  (** the same body but for the written types, under the same name, the parameters by the same names, the routes of the generic signature written out *)
  Hypothesis Nm : fname g' = fname g.
  Hypothesis Bd : map er (body g') = map er (body g).
  Hypothesis Pn : map fst (params g') = map fst (params g).
  Hypothesis Ro : s12_routes g' = s12_routes g.
  Hypothesis Len : length P' = length P.
  (** the lowering: every transfer of the generic body is followed by the emptying of its source, and no decay differs *)
  Hypothesis Cov : forall F, typed ti (ret g) F -> covered P F (body g).
  Hypothesis Dec : Forall (decays_ok P P' ti ti' (ret g) (ret g')) (body g).

  Lemma facts_w :
    let '(w1,A1,R1) := facts_of P' dt false g' in let '(w2,A2,R2) := facts_of P dt false g in facts_le w1 w2 /\ A1 = A2 /\ R1 = R2.
  Proof. unfold facts_of. cbv zeta. rewrite Nm, Pn, Len. unfold new_fr. fold ti ti'.
    set (F0 := mkFr 0 ti (ret g) [] [] [] (Some HRet) [fname g] 1 (0,0)).
    change (mkFr 0 ti' (ret g') [] [] [] (Some HRet) [fname g] 1 (0,0)) with (rt ti' (ret g') F0).
    set (w0 := with_C _ (with_C _ (open_blk None false 1 facts0))).
    assert (T0 : typed ti (ret g) F0) by (split; reflexivity).
    assert (Par : forall (l l':list (nat*ty)) F u v, map fst l' = map fst l -> typed ti (ret g) F -> facts_le u v ->
       let '(G1,u1) := fold_left (fun Fw p => let '(F,w) := Fw in let '(F,w) := s5_declare F w 0 (bs (blook w 0) - 1) (fst p) (s5_early P' F (body g') (fst p)) in (fr_def F (fst p), w)) l' (rt ti' (ret g') F, u) in
       let '(G,v1) := fold_left (fun Fw p => let '(F,w) := Fw in let '(F,w) := s5_declare F w 0 (bs (blook w 0) - 1) (fst p) (s5_early P F (body g) (fst p)) in (fr_def F (fst p), w)) l (F, v) in
       G1 = rt ti' (ret g') G /\ typed ti (ret g) G /\ facts_le u1 v1).
    { induction l as [|p r IH]; intros l' F u v Q T H; destruct l' as [|p' r']; try discriminate Q; [cbn; auto|].
      cbn [map] in Q. injection Q as Q1 Q2. cbn [fold_left]. rewrite Q1.
      assert (E : s5_early P' (rt ti' (ret g') F) (body g') (fst p) = s5_early P F (body g) (fst p)).
      { rewrite <- (er_early _ _ (body g')), Bd, er_early. apply early_eq with (ti := ti) (rett := ret g); [exact Wv|exact Wp|exact Wl|exact Sg|exact T|exact Dec|apply Cov; exact T]. }
      rewrite E, (le_blook H). unfold s5_declare. change (vhid (rt ti' (ret g') F) (fst p)) with (vhid F (fst p)). rewrite (le_blook H).
      change (fr_def (fr_var (rt ti' (ret g') F) (fst p) (0, bs (blook v 0) - 1)) (fst p)) with (rt ti' (ret g') (fr_def (fr_var F (fst p) (0, bs (blook v 0) - 1)) (fst p))).
      apply IH; [exact Q2|exact T|]. destruct (s5_early P F (body g) (fst p)); [exact H|]. apply le_C, H. }
    unfold declare_params.
    specialize (Par (params g) (params g') F0 w0 w0 Pn T0 (facts_le_refl w0)).
    destruct (fold_left _ (params g') (rt ti' (ret g') F0, w0)) as [G1 u1].
    destruct (fold_left _ (params g) (F0, w0)) as [G v1].
    destruct Par as (-> & TG & H1).
    assert (A : map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g'))
              = map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g))).
    { unfold holder_. revert Pn. generalize (params g) (params g'). intro l. induction l as [|p r IH]; intros [|p' r'] Q; try discriminate Q; [reflexivity|].
      cbn [map] in Q. injection Q as Q1 Q2. cbn [filter map]. rewrite Q1, (IH _ Q2). reflexivity. }
    rewrite A. set (AA := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g))).
    match goal with |- context [fold_left ?f AA u1] => set (fa := f) end.
    match goal with |- context [fold_left ?f AA v1] => set (fc := f) end.
    assert (H2 : facts_le (fold_left fa AA u1) (fold_left fc AA v1)).
    { clearbody AA. revert u1 v1 H1. induction AA as [|pa r IH]; intros u v H; [exact H|]. cbn [fold_left]. apply IH. unfold fa, fc.
      change (vnodes (rt ti' (ret g') G) (fst pa)) with (vnodes G (fst pa)). apply le_E; [apply le_C, H|apply incl_refl]. }
    unfold call_f.
    assert (C : covered P G (body g)) by (apply Cov; exact TG).
    rewrite <- (body_er P' dt _ (body g')), Bd, body_er.
    assert (B : lq ti ti' (ret g) (ret g')
                  (walk_body P' dt (call_s P' dt st_sig (length P)) (body g) 0 (map fst (params g)) (rt ti' (ret g') G) (fold_left fa AA u1))
                  (walk_body P dt (call_s P dt st_sig (length P)) (body g) 0 (map fst (params g)) G (fold_left fc AA v1))).
    { eapply body_w; try eassumption. eapply call_sig_w; eassumption. }
    destruct (walk_body P' dt (call_s P' dt st_sig (length P)) (body g) 0 (map fst (params g)) (rt ti' (ret g') G) (fold_left fa AA u1)) as [G2 x2],
             (walk_body P dt (call_s P dt st_sig (length P)) (body g) 0 (map fst (params g)) G (fold_left fc AA v1)) as [G3 y2].
    destruct B as (Eg & _ & B). cbn [fst snd] in B, Eg. subst G2. split; [apply le_close, B|split; reflexivity]. Qed.

  (** a generic body that is accepted: every such instance of it is *)
  Theorem instance_mono : forall root, frame_ok P dt false root g -> frame_ok P' dt false root g'.
  Proof. intro root. unfold frame_ok. pose proof facts_w as H.
    destruct (facts_of P' dt false g') as [[w1 A1] R1], (facts_of P dt false g) as [[w2 A2] R2]. destruct H as (L & -> & ->).
    intros [A B]. split; [exact (accept_mono L A)|]. intros Q s t Is It D. specialize (B Q s t Is It). unfold s11_routes_ok in B. rewrite Ro.
    apply B. clear - L D. induction D as [a b E|a|a b c _ IH1 _ IH2]; [apply rt_step|apply rt_refl|eapply rt_trans; eassumption].
    unfold edge_rel in *. apply in_app_iff in E as [E|E]; apply in_app_iff; [left; exact (fl_E L _ E)|right; exact E]. Qed.
End Instance.

(** the callees of an instance have the routes of the generic callees as written: then nothing is asked of [**return] *)
Definition sig_same (P P':prog) : Prop := forall g, match find_fn P g, find_fn P' g with
   | Some h, Some h' => Forall2 (fun p p' => fst p' = fst p /\ weak (Some (snd p')) (Some (snd p))) (params h) (params h') /\
                        same_routes (s12_routes h') (s12_routes h)
   | None, None => True
   | _, _ => False end.
Lemma sig_same_le : forall P P', sig_same P P' -> sig_le P P'.
Proof. intros P P' H g. specialize (H g). destruct (find_fn P g), (find_fn P' g); try exact H.
  destruct H as [A B]. split; [exact A|]. split; [exact (proj1 B)|exact (same_further B)]. Qed.
(** [instance_mono] for equal routes *)
Corollary instance_mono_same : forall (P P':prog) (dt:nat -> bool) (g g':fn),
  (forall v, weak (tlookup (vars (infer P' g')) v) (tlookup (vars (infer P g)) v)) ->
  (forall pl, excl_ty (place_ty (infer P' g') pl) = true -> excl_ty (place_ty (infer P g) pl) = true) ->
  weak (option_map res_ty (ret g')) (option_map res_ty (ret g)) ->
  (forall i, weak (ret_ty (ret g') i) (ret_ty (ret g) i)) ->
  sig_same P P' ->
  fname g' = fname g -> map er (body g') = map er (body g) -> map fst (params g') = map fst (params g) -> s12_routes g' = s12_routes g ->
  length P' = length P ->
  (forall F, typed (infer P g) (ret g) F -> covered P F (body g)) ->
  Forall (decays_ok P P' (infer P g) (infer P' g') (ret g) (ret g')) (body g) ->
  forall root, frame_ok P dt false root g -> frame_ok P' dt false root g'.
Proof. intros P P' dt g g' Wv Wp Wr Wl Sg. intros. eapply instance_mono; try eassumption. apply sig_same_le, Sg. Qed.

(* ====================== the hypotheses can be met: the generic [T = $N] and the instances [T = &mut N], [T = int] ====================== *)
(** an instance makes no place exclusive that the generic body does not: a place of the instance has the type that it has there, or none, where no variable
    of the instance refers to another struct *)
Lemma place_weak : forall ti ti', objs ti' = objs ti ->
  (forall v k s, tlookup (vars ti') v = Some (TRef k s) -> exists k', tlookup (vars ti) v = Some (TRef k' s)) ->
  forall pl, excl_ty (place_ty ti' pl) = true -> excl_ty (place_ty ti pl) = true.
Proof. intros ti ti' O V pl.
  assert (Q : place_ty ti' pl = place_ty ti pl \/ place_ty ti' pl = None).
  { induction pl as [o p|v p|c IH p]; cbn [place_ty].
    - rewrite O. left. reflexivity.
    - destruct (tlookup (vars ti') v) as [[|s|k s]|] eqn:E; try (right; reflexivity).
      destruct (V _ _ _ E) as [k' ->]. left. reflexivity.
    - destruct IH as [-> | ->]; [left|right]; reflexivity. }
  destruct Q as [-> | ->]; [auto|]. intro Z; discriminate Z. Qed.

Definition tg_fn (t:ty) := mkFn 3 [(7,t)] (Some t) (Some (s12_routes (mkFn 3 [(7,TRef KX sN)] (Some (TRef KX sN)) None [])))
                                [SDecl 5 t; SCall [5] 2 [7]; SKill 7; SRet [5]; SKill 5].
Definition tg_id (t:ty) := mkFn 2 [(7,t)] (Some t) None [SRet [7]].
Definition tg (t:ty) : prog := [tg_fn t; tg_id t].
End WithTable.
(** The implicit arguments of these two are written out: found automatically, Rocq looks for them by reducing the conclusion [frame_ok ...], which
    computes the whole rule on the programme, here over an unknown table. *)
Unset Implicit Arguments.
Lemma tg_mono {TB:Table} : forall [t], t = TRef KM sN \/ t = TInt ->
  forall [root], frame_ok (tg (TRef KX sN)) no_dtor false root (tg_fn (TRef KX sN)) -> frame_ok (tg t) no_dtor false root (tg_fn t).
Proof. intros t Ht. apply instance_mono.
  - intro v. destruct Ht as [-> | ->]; do 9 (try (destruct v as [|v]; [split; vm_compute; auto|])); split; vm_compute; auto.
  - apply place_weak; destruct Ht as [-> | ->]; try reflexivity; intros v k s; do 9 (try destruct v as [|v]); vm_compute; intro E; try discriminate E;
      injection E as <- <-; eexists; reflexivity.
  - intro i. destruct Ht as [-> | ->]; do 2 (try destruct i as [|i]); split; vm_compute; auto.
  - intro g. unfold tg, find_fn. cbn [find tg_fn tg_id mkFn fname].
    destruct (Nat.eqb 3 g); [|destruct (Nat.eqb 2 g); [|exact I]]; cbn [params]; destruct Ht as [-> | ->];
      (split; [repeat constructor; vm_compute; auto|split; [vm_compute; intros x H; exact H || destruct H|vm_compute; reflexivity]]).
  - reflexivity.
  - destruct Ht as [-> | ->]; reflexivity.
  - destruct Ht as [-> | ->]; reflexivity.
  - destruct Ht as [-> | ->]; vm_compute; reflexivity.
  - reflexivity.
  - intros F T. cbn [body tg_fn mkFn covered covered_s simple is_kill].
    repeat match goal with |- _ /\ _ => split end; try exact I; intros v _ K H; try discriminate K; cbn [transfers] in H.
    all: try (apply andb_prop in H as [_ H]).
    all: try discriminate H.
    all: assert (v = 7 \/ v = 5) as [-> | ->] by
           (destruct v as [|[|[|[|[|[|[|[|v]]]]]]]]; vm_compute in H; try discriminate H; auto).
    all: try (vm_compute in H; discriminate H); apply comes_kill; reflexivity.
  - repeat constructor; cbn [decays_ok enum length seq combine]; repeat constructor; destruct Ht as [-> | ->]; try (vm_compute; reflexivity);
      repeat match goal with |- context [find_fn ?P ?g] => let r := eval vm_compute in (find_fn P g) in change (find_fn P g) with r end; repeat constructor. Qed.
Example tg_generic_accepted {TB:Table} : check_frame (tg (TRef KX sN)) no_dtor false true (tg_fn (TRef KX sN)) = None. Proof. vm_compute. reflexivity. Qed.

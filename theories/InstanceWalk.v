(** InstanceWalk.v -- the walk of an instance body against that of the generic body ([InstanceWalkRel.Inv]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Ways ModuleInline FactMaps CrossRoutes LeadsMap InstanceWalkRel.
From Staccato Require Images.
From Staccato Require WalkCounters.
Import ListNotations.
Set Implicit Arguments.

Section Walk.
Context {TB:Table}.
Variables (vs : nat -> list nat) (mv : nat -> nat) (am : nat -> nat -> nat) (ins : nat -> bool) (tm : nat -> nat) (Xe : list edge).
(** the calls of the instance are numbered as those of the generic body, those that stand for nothing passed over *)
Hypothesis tm_step : forall t, tm (S t) = if ins t then tm t else S (tm t).
Hypothesis vs_mv : forall v x, In x (vs v) -> mv x = v.
Hypothesis vs_nodup : forall v, NoDup (vs v).
Hypothesis vs_ne : forall v, vs v <> [].
(** variables that neither body empties: those of a copyable type parameter, for which the instance may have a datum that it does not mention *)
Variable nev : nat -> Prop.
(** the names that objects have; and those that no variable has beside.  An object has its name in the instance, a variable those of its constituents *)
Variables (ob po : nat -> Prop).
Variables (P P':prog) (dt:nat -> bool).
Variables (ti ti':tinfo) (rett rett':option ty).

Abbreviation nm := (FactMaps.nm (phi mv am ins tm)).
Abbreviation valid := (valid vs mv).
Abbreviation Inv := (Inv vs mv am ins tm Xe nev).
Abbreviation FR := (FR vs mv tm ob).
Abbreviation place := Syntax.place.

(* ====================== the types and the places ====================== *)
Definition vt (v:nat) := tlookup (vars ti) v.
Definition vt' (v:nat) := tlookup (vars ti') v.
(** what the walk reads of a type *)
Definition xk (t:option ty) : option kd := match t with Some (TRef KM _) => Some KM | Some (TRef KS _) => Some KS | _ => None end.
(** the exclusive kind of a type *)
Definition ekd (t:option ty) : option kd := match t with Some (TRef KX _) => Some KX | Some (TRef KN _) => Some KN | _ => None end.
Lemma ekd_excl : forall a b, ekd a = ekd b -> excl_ty a = excl_ty b.
Proof. intros [[| |[] ?]|] [[| |[] ?]|] H; try discriminate H; reflexivity. Qed.
Definition sim (a b:option ty) : Prop := ekd a = ekd b /\ carries a = carries b /\ xk a = xk b.
(** the kind that a decay gives, of a value of the type [s] where the type [d] is wanted *)
Definition dkd (s d:option ty) : option kd :=
  match s, d with Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) => Some k | _, _ => None end.
(** a value of the type [s'] goes where [d'] is wanted, in the generic body one of [s] where [d] is: it is transferred only if that one is, it decays
    as that one does, and it carries dependence only if that one does.  A type parameter may stand for less than the generic body reckons with *)
Definition pair_ok (s' d' s d:option ty) : Prop :=
  (moves_ty s' d' = true -> moves_ty s d = true) /\ dkd s' d' = dkd s d /\ (carries d' = true -> carries d = true).
Lemma decays_dkd : forall s d, decays_ty s d = match dkd s d with Some _ => true | None => false end.
Proof. intros [[| |[] ?]|] [[| |[] ?]|]; reflexivity. Qed.
Definition typed (F:frame) : Prop := fty F = ti /\ fret F = rett.
Definition typed' (F:frame) : Prop := fty F = ti' /\ fret F = rett'.
Definition rn (v:nat) : nat := hd v (vs v).
Definition single (v:nat) : Prop := vs v = [rn v].
Fixpoint rpl (p:place) : place := match p with PObj o q => PObj o q | PThru v q => PThru (rn v) q | PCell c q => PCell (rpl c) q end.
Definition ext (p:place) (s:fpath) : place :=
  match p with PObj o q => PObj o (q ++ s) | PThru v q => PThru v (q ++ s) | PCell c q => PCell c (q ++ s) end.
Lemma ext_nil : forall p, ext p [] = p.
Proof. intros [o q|v q|c q]; cbn [ext]; rewrite app_nil_r; reflexivity. Qed.
Fixpoint singp (p:place) : Prop := match p with PObj _ _ => True | PThru v _ => single v | PCell c _ => singp c end.
Lemma rn_in : forall v, In (rn v) (vs v).
Proof. intro v. unfold rn. destruct (vs v) eqn:E; [destruct (@vs_ne v E)|left; reflexivity]. Qed.
Lemma rn_mv : forall v, mv (rn v) = v. Proof. intro v. apply vs_mv, rn_in. Qed.
Lemma rn_valid : forall v, valid (rn v). Proof. intro v. unfold InstanceWalkRel.valid. rewrite rn_mv. apply rn_in. Qed.
Lemma in_valid : forall v x, In x (vs v) -> valid x /\ mv x = v.
Proof. intros v x H. split; [unfold InstanceWalkRel.valid; rewrite (vs_mv _ _ H); exact H|exact (vs_mv _ _ H)]. Qed.

Lemma is_prefix_app : forall a b, is_prefix a (a ++ b) = true.
Proof. induction a as [|x r IH]; intro b; [reflexivity|]. cbn. rewrite Nat.eqb_refl. apply IH. Qed.

(* ====================== frames ====================== *)
Lemma born_le : forall pos x F' F v w, pos 0 = 0 -> FR pos x F' F -> valid v ->
  born_var F w (mv v) = pe pos (born_var F' x v) /\ snd (born_var F' x v) <= fpos x.
Proof. intros pos x F' F v w P0 R Vv. unfold born_var. rewrite (f_var R v Vv). destruct (alook_ (fvar F') v) as [[b s]|] eqn:Q; cbn [option_map].
  - split; [reflexivity|]. eapply (f_varb R); exact Q.
  - destruct (f_dflt R) as [-> ->]. split; [|cbn; lia]. unfold pe. cbn. rewrite P0. reflexivity. Qed.

(** the frames differ only in what has been defined *)
Lemma FR_fr_def : forall pos x F' F v, FR pos x F' F -> smem_ (mv v) (fdefd F) = true -> FR pos x (fr_def F' v) F.
Proof. intros pos x F' F v [A B C D E G H I J OB] Q. constructor; auto. intros u Vu K. cbn [fr_def fdefd] in K. unfold smem_ in K. cbn [existsb] in K.
  apply orb_true_iff in K as [K|K]; [apply Nat.eqb_eq in K; subst u; exact Q|apply H; assumption]. Qed.
Lemma FR_defy : forall pos x F' F v, FR pos x F' F -> FR pos x F' (fr_def F v).
Proof. intros pos x F' F v [A B C D E G H I J OB]. constructor; auto. intros u Vu K. cbn [fr_def fdefd]. unfold smem_. cbn [existsb].
  apply orb_true_iff. right. exact (H u Vu K). Qed.

(* ====================== places ====================== *)
Record rrel (pos:nat->nat) (x:facts) (s:fpath) (r' r:rplace) : Prop := {
  rr_base : mb mv (rbase r') = rbase r;
  rr_path : rpath r' = rpath r ++ map pstep s;
  rr_cont : nm (rcont r') = rcont r;
  rr_thru : map nm (rthru r') = rthru r;
  rr_born : rborn r = option_map (pe pos) (rborn r');
  rr_bound : forall bo so, rborn r' = Some (bo,so) -> so <= fpos x /\ (~ In star (rpath r') -> stp pos so) }.
Lemma resolve_rel : forall pos x y F' F p, pos 0 = 0 -> FR pos x F' F -> singp p ->
  rrel pos x [] (s4_resolve F' x (rpl p)) (s4_resolve F y p).
Proof. intros pos x y F' F p P0 R. pose proof (f_id R) as [I' I]. induction p as [o q|v q|c IH q]; intros Sg; cbn [singp] in Sg; cbn [rpl s4_resolve].
  - destruct (isstatn o).
    + constructor; cbn [rbase rpath rcont rthru rborn]; try reflexivity; [rewrite app_nil_r; reflexivity|discriminate].
    + constructor; cbn [rbase rpath rcont rthru rborn].
      * cbn [mb]. rewrite I', I. reflexivity.
      * rewrite app_nil_r. reflexivity.
      * unfold FactMaps.nm, V. cbn. rewrite I', I. reflexivity.
      * reflexivity.
      * apply (f_obj R).
      * intros bo so K. destruct (f_objb R _ K) as [A B]. split; [exact A|intros _; exact B].
  - destruct (@born_le pos x F' F (rn v) y P0 R (rn_valid v)) as [B1 B2]. rewrite rn_mv in B1.
    constructor; cbn [rbase rpath rcont rthru rborn].
    + cbn [mb]. rewrite rn_mv, I', I. reflexivity.
    + rewrite app_nil_r. reflexivity.
    + unfold FactMaps.nm, V, vhid. cbn. rewrite rn_mv, I', I. reflexivity.
    + unfold FactMaps.nm, V, vhid. cbn. rewrite rn_mv, I', I. reflexivity.
    + cbn [option_map]. f_equal. exact B1.
    + intros bo so K. injection K as K. split; [rewrite K in B2; exact B2|]. intro N. exfalso. apply N. left. reflexivity.
  - specialize (IH Sg). destruct IH as [A B C D E G]. rewrite app_nil_r in B. constructor; cbn [rbase rpath rcont rthru rborn].
    + exact A.
    + rewrite app_nil_r, B. reflexivity.
    + rewrite <- C. unfold FactMaps.nm, V. reflexivity.
    + rewrite map_app, D. cbn [map]. rewrite C. reflexivity.
    + exact E.
    + intros bo so K. destruct (G bo so K) as [G1 G2]. split; [exact G1|]. intro N. apply G2. intro Z. apply N. apply in_app_iff. left. exact Z. Qed.
Lemma resolve_ext : forall F w p s,
  let r := s4_resolve F w p in let r2 := s4_resolve F w (ext p s) in
  rbase r2 = rbase r /\ rpath r2 = rpath r ++ map pstep s /\ rcont r2 = rcont r /\ rthru r2 = rthru r /\ rborn r2 = rborn r.
Proof. intros F w p s. destruct p as [o q|v q|c q]; cbn [ext s4_resolve].
  - destruct (isstatn o); cbn [rbase rpath rcont rthru rborn]; rewrite map_app; repeat split; reflexivity.
  - cbn [rbase rpath rcont rthru rborn]. rewrite map_app. repeat split; reflexivity.
  - cbn [rbase rpath rcont rthru rborn]. rewrite map_app, <- app_assoc. repeat split; reflexivity. Qed.
Lemma resolve_grp : forall pos x y F' F p s, pos 0 = 0 -> FR pos x F' F -> singp p ->
  rrel pos x s (s4_resolve F' x (ext (rpl p) s)) (s4_resolve F y p).
Proof. intros pos x y F' F p s P0 R Sg. destruct (@resolve_rel pos x y F' F p P0 R Sg) as [A B C D E G]. rewrite app_nil_r in B.
  destruct (resolve_ext F' x (rpl p) s) as (Q1 & Q2 & Q3 & Q4 & Q5). constructor.
  - rewrite Q1. exact A.
  - rewrite Q2, B. reflexivity.
  - rewrite Q3. exact C.
  - rewrite Q4. exact D.
  - rewrite Q5. exact E.
  - intros bo so K. rewrite Q5 in K. destruct (G bo so K) as [G1 G2]. split; [exact G1|]. intro N. apply G2. intro Z. apply N.
    rewrite Q2. apply in_app_iff. left. exact Z. Qed.

Lemma resolve_same : forall F F2 w p, ffid F2 = ffid F -> (forall u z, born_var F2 z u = born_var F z u) -> fobj F2 = fobj F -> s4_resolve F2 w p = s4_resolve F w p.
Proof. intros F F2 w p I B Ob. induction p as [o q|v q|c IH q]; cbn [s4_resolve].
  - rewrite I, Ob. reflexivity.
  - unfold vhid. rewrite I, B. reflexivity.
  - rewrite IH. reflexivity. Qed.

(* ====================== the instance adds what has an image in [Y] ====================== *)
(** the images of the references already made are below [m] *)
Definition HM (m:nat) (AP:list nat) (x:facts) : Prop := forall h k, In h (fH x) -> nth_error AP (hown h) = Some k -> k < m.
Definition St (m:nat) (O:list nat) (pos:nat->nat) (AP:list nat) (x Y:facts) : Prop := Inv 0 O pos AP x Y /\ HM m AP x.
Lemma HM_le : forall m n AP x, HM m AP x -> m <= n -> HM n AP x.
Proof. intros m n AP x H L h k I Q. specialize (H h k I Q). lia. Qed.
Lemma HM_init : forall k O pos AP x y, Inv k O pos AP x y -> HM (length (fA y)) AP x.
Proof. intros k O pos AP x y V0 h j I Q. destruct (i_H V0 _ I) as (h' & _ & _ & Q' & _). clear Q'.
  assert (L : hown h < length (fA x)) by (rewrite <- (i_len V0); apply nth_error_Some; congruence).
  apply nth_error_Some in L. destruct (nth_error (fA x) (hown h)) as [a|] eqn:E; [|congruence].
  destruct (i_A V0 _ E) as (j2 & a' & Q1 & Q2 & _). rewrite Q in Q1. injection Q1 as <-. apply nth_error_Some. congruence. Qed.
Lemma st_pos : forall m O pos AP x Y, St m O pos AP x Y -> pos (fpos x) = fpos Y /\ pos 0 = 0.
Proof. intros m O pos AP x Y [V0 _]. split; [rewrite (i_shift V0) by lia; lia|exact (i_zero V0)]. Qed.
Lemma st_E : forall m O pos AP x Y e, St m O pos AP x Y -> (forall a b, In (a,b) e -> depends (fE_ Y) (nm a) (nm b)) ->
  St m O pos AP (with_E e x) Y.
Proof. intros m O pos AP x Y e [V0 H] K. split; [exact (add_E _ V0 K)|exact H]. Qed.
Lemma st_C0 : forall m O pos AP x Y c, St m O pos AP x Y -> In (mapC mv am ins tm pos c) (fC Y) \/ free vs mv ins nev (chid c) ->
  clo c <= fpos x -> oleb (cseq c) (fpos x) -> (forall e, chi_blk c = inr e -> oleb e (fpos x)) -> St m O pos AP (with_C c x) Y.
Proof. intros m O pos AP x Y c [V0 H] K B1 B2 B3. split; [exact (add_C0 _ V0 K B1 B2 B3)|exact H]. Qed.
Lemma st_C : forall m O pos AP x Y c, St m O pos AP x Y -> In (mapC mv am ins tm pos c) (fC Y) ->
  clo c <= fpos x -> oleb (cseq c) (fpos x) -> (forall e, chi_blk c = inr e -> oleb e (fpos x)) -> St m O pos AP (with_C c x) Y.
Proof. intros m O pos AP x Y c [V0 H] K B1 B2 B3. split; [exact (add_C _ V0 K B1 B2 B3)|exact H]. Qed.
Lemma st_bad : forall m O pos AP x Y, St m O pos AP x Y -> fbad Y = true -> St m O pos AP (with_bad x) Y.
Proof. intros m O pos AP x Y [V0 H] K. split; [exact (add_bad V0 K)|exact H]. Qed.
Lemma st_A : forall m O pos AP x Y b p md j b' p' md', St m O pos AP x Y -> m <= j ->
  nth_error (fA Y) j = Some (mkA (fpos Y) b' p' md') -> mb mv b = b' -> is_prefix p' p = true -> mle md md' ->
  St m O pos (AP ++ [j]) (acc x b p md) Y.
Proof. intros m O pos AP x Y b p md j b' p' md' S0 L N B Pf Md. pose proof (st_pos S0) as [PX _]. destruct S0 as [V0 H]. split.
  - unfold acc. apply (@add_A _ _ _ _ _ _ _ 0 _ _ _ _ _ _ j (mkA (fpos Y) b' p' md') V0 N).
    + repeat split; cbn [apos abase apath amode]; auto.
    + cbn. lia.
    + intros h k I Q. specialize (H h k I Q). lia.
  - intros h k I Q. change (fH (acc x b p md)) with (fH x) in I.
    assert (Lh : hown h < length AP).
    { destruct (i_H V0 _ I) as (g0 & _ & _ & Q' & _). apply nth_error_Some. congruence. }
    rewrite nth_error_app1 in Q by exact Lh. exact (H h k I Q). Qed.
Lemma st_H : forall m O pos AP x Y h h' j, St m O pos AP x Y -> m <= j -> In h' (fH Y) -> hrel mv am ins tm pos h h' ->
  nth_error AP (hown h) = Some j -> hown h' = j -> (forall i k, nth_error AP i = Some k -> hown h < i -> j < k) ->
  hpos h <= fpos x -> (forall bo so, hborn h = Some (bo,so) -> so <= fpos x /\ (~ In star (hpath h) -> stp pos so)) ->
  St (S j) O pos AP (with_H h x) Y.
Proof. intros m O pos AP x Y h h' j [V0 H] L I R N E La B1 B2. split.
  - apply (@add_H _ _ _ _ _ _ _ 0 _ _ _ _ _ h h' V0 I R); try assumption; [rewrite E; exact N|].
    rewrite E. exact La.
  - intros g k J Q. change (fH (with_H h x)) with (fH x ++ [h]) in J. apply in_app_iff in J as [J|[<-|[]]].
    + specialize (H g k J Q). lia.
    + rewrite N in Q. injection Q as <-. lia. Qed.
Lemma st_len : forall m O pos AP x Y, St m O pos AP x Y -> length AP = length (fA x).
Proof. intros m O pos AP x Y [V0 _]. exact (i_len V0). Qed.

(* ---------- the operations of the walk, seen from [Y] ---------- *)
(** [Y] has the access [(b,p,md)] of the current position, at an index not below [m] *)
Definition Yacc (m:nat) (Y:facts) (b:Rule.base) (p:list nat) (md:mode) : Prop :=
  exists j, m <= j /\ nth_error (fA Y) j = Some (mkA (fpos Y) b p md).
Lemma st_acc : forall m O pos AP x Y b p md b' p' md', St m O pos AP x Y -> Yacc m Y b' p' md' -> mb mv b = b' -> is_prefix p' p = true -> mle md md' ->
  exists AP', St m O pos AP' (acc x b p md) Y.
Proof. intros m O pos AP x Y b p md b' p' md' S0 (j & L & N) B Pf Md. eexists. eapply st_A; eassumption. Qed.
Lemma mle_refl : forall md, mle md md. Proof. intros md t H. exact H. Qed.
Lemma prefix_refl : forall p, is_prefix p p = true.
Proof. intro p. rewrite <- (app_nil_r p) at 2. apply is_prefix_app. Qed.

(** (1) a definition: a replacement writes *)
Definition Ydef (m:nat) (F':frame) (Y:facts) (v:nat) : Prop :=
  smem_ v (fdefd F') = true -> Yacc m Y (BVar 0 (mv v)) [] MW.
Lemma st_define : forall m O pos AP x Y F' F v, St m O pos AP x Y -> FR pos x F' F -> smem_ (mv v) (fdefd F) = true -> Ydef m F' Y v ->
  exists AP' F2 x2, s1_define F' x v = (F2, x2) /\ St m O pos AP' x2 Y /\ FR pos x2 F2 F /\ fpos x2 = fpos x /\ fnblk x2 = fnblk x /\
    (F2 = F' \/ F2 = fr_def F' v) /\ (AP' = AP \/ exists j, m <= j /\ AP' = AP ++ [j]).
Proof. intros m O pos AP x Y F' F v S0 R D K. unfold s1_define. destruct (smem_ v (fdefd F')) eqn:Q.
  - destruct (f_id R) as [I' _]. rewrite I'. destruct (K Q) as (j & Lj & Nj).
    assert (S1 : St m O pos (AP ++ [j]) (acc x (BVar 0 v) [] MW) Y).
    { eapply st_A; [exact S0|exact Lj|exact Nj|reflexivity|reflexivity|intros t Z; exact Z]. }
    exists (AP ++ [j]), F', (acc x (BVar 0 v) [] MW). split; [reflexivity|]. split; [exact S1|].
    split; [destruct R; constructor; assumption|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|right; exists j; auto].
  - exists AP, (fr_def F' v), x. split; [reflexivity|]. split; [exact S0|]. split; [exact (@FR_fr_def pos x F' F v R D)|].
    split; [reflexivity|]. split; [reflexivity|]. split; [right; reflexivity|left; reflexivity]. Qed.

(** whether a value decays, and into which kind *)
Lemma dec_sim : forall (s s' d d':option ty), dkd s' d' = dkd s d ->
  forall A (f:kd -> A) (z:A),
  match s', d' with Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) => f k | _, _ => z end =
  match s, d with Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) => f k | _, _ => z end.
Proof. intros s s' d d' E A f z.
  assert (N : forall a b, match a, b with Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) => f k | _, _ => z end =
     match dkd a b with Some k => f k | None => z end) by (intros [[| |[] ?]|] [[| |[] ?]|]; reflexivity).
  rewrite !N, E. reflexivity. Qed.
Lemma sim_pair : forall s s' d d', ekd s' = ekd s -> sim d' d -> pair_ok s' d' s d.
Proof. intros s s' d d' E (Ed & Cy & K).
  assert (D : dkd s' d' = dkd s d) by (destruct s as [[| |[] ?]|], s' as [[| |[] ?]|]; try discriminate E; try reflexivity;
    destruct d as [[| |[] ?]|], d' as [[| |[] ?]|]; try discriminate K; try discriminate Ed; reflexivity).
  split; [|split; [exact D|rewrite Cy; auto]]. unfold moves_ty. rewrite !decays_dkd, D, (ekd_excl s' s E), (ekd_excl d' d Ed). auto. Qed.
Lemma mle_moves : forall s' d' s d, (moves_ty s' d' = true -> moves_ty s d = true) -> mle (if moves_ty s' d' then MV else MR) (if moves_ty s d then MV else MR).
Proof. intros s' d' s d H. destruct (moves_ty s' d'); [rewrite (H eq_refl); apply mle_refl|]. destruct (moves_ty s d); intros z Z; [destruct z; try discriminate Z; exact Z|exact Z]. Qed.

(** a value taken by its own type is transferred where it is exclusive *)
Lemma moves_self : forall t, moves_ty t t = excl_ty t.
Proof. intros [[| |[] ?]|]; reflexivity. Qed.

(** a read of a variable *)
Lemma st_moveread : forall m O pos AP x Y F' F u d' d, St m O pos AP x Y -> FR pos x F' F ->
  (moves_ty (vt' u) d' = true -> moves_ty (vt (mv u)) d = true) ->
  typed F -> typed' F' ->
  Yacc m Y (BVar 0 (mv u)) [] (if moves_ty (vtype F (mv u)) d then MV else MR) ->
  exists AP', St m O pos AP' (s9_moveread F' x u d') Y /\ FR pos (s9_moveread F' x u d') F' F.
Proof. intros m O pos AP x Y F' F u d' d S0 R E T T' K. unfold s9_moveread. destruct (f_id R) as [I' _]. rewrite I'.
  assert (Q2 : moves_ty (vtype F' u) d' = true -> moves_ty (vtype F (mv u)) d = true).
  { unfold vtype. rewrite (proj1 T), (proj1 T'). exact E. }
  destruct (@st_acc m O pos AP x Y (BVar 0 u) [] _ (BVar 0 (mv u)) [] _ S0 K eq_refl eq_refl (@mle_moves _ _ _ _ Q2)) as (AP' & S1).
  exists AP'. split; [exact S1|]. destruct R; constructor; assumption. Qed.

(** a reference made: its access and the reference *)
Lemma st_made : forall m O pos AP x Y b p md kk n n' bl born born', St m O pos AP x Y ->
  (exists j, m <= j /\ nth_error (fA Y) j = Some (mkA (fpos Y) (mb mv b) p md) /\ In (mkH (fpos Y) (mb mv b) p kk n' bl born' j) (fH Y)) ->
  nm n = n' -> born' = option_map (pe pos) born ->
  (forall bo so, born = Some (bo,so) -> so <= fpos x /\ (~ In star p -> stp pos so)) ->
  exists AP' m', m <= m' /\ St m' O pos AP' (s4_hold (acc x b p md) b p kk n bl born (nacc x)) Y.
Proof. intros m O pos AP x Y b p md kk n n' bl born born' S0 (j & L & N & H) En Eb Bb. pose proof (st_pos S0) as [PX _].
  pose proof (st_len S0) as Ln.
  assert (S1 : St m O pos (AP ++ [j]) (acc x b p md) Y).
  { eapply st_A; [exact S0|exact L|exact N|reflexivity|apply prefix_refl|apply mle_refl]. }
  exists (AP ++ [j]), (S j). split; [lia|]. unfold s4_hold. unfold nacc.
  eapply (@st_H m _ _ _ _ _ _ (mkH (fpos Y) (mb mv b) p kk n' bl born' j) j S1 L H).
  - unfold hrel. cbn [hpos hbase hpath htr hnode hblk hborn]. rewrite En, Eb. repeat split; try reflexivity. symmetry. exact PX.
  - cbn [hown]. rewrite <- Ln, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
  - reflexivity.
  - cbn [hown]. intros i k Ni Li. assert (i < length (AP ++ [j])) by (apply nth_error_Some; congruence). rewrite length_app in H0. cbn in H0. lia.
  - cbn. lia.
  - cbn [hborn hpath]. exact Bb. Qed.

(** (3) the value of a variable goes to a holder, with the decay *)
Lemma img_put : forall F' F u c, ffid F' = 0 -> ffid F = 0 ->
  img mv am ins tm (put_edges (vnodes F' u) c) (put_edges (vnodes F (mv u)) (nm c)).
Proof. intros F' F u c I' I. unfold put_edges. change (nd (nm c)) with (nd c).
  assert (E : map nm (vnodes F' u) = vnodes F (mv u)).
  { unfold vnodes, vhid. rewrite I', I. reflexivity. }
  destruct (Nat.eqb (nd c) 0); rewrite <- E.
  - rewrite <- map_view. apply img_copy.
  - apply img_store. Qed.
Definition Yput (m:nat) (F:frame) (Y:facts) (u:nat) (d:option ty) (c:node) (b:nat) : Prop :=
  incl (of_value d (put_edges (vnodes F u) c)) (fE_ Y) /\
  match vtype F u, d with
  | Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) =>
      exists j, m <= j /\ nth_error (fA Y) j = Some (mkA (fpos Y) (BVar (ffid F) u) [star] (md_of k)) /\
                In (mkH (fpos Y) (BVar (ffid F) u) [star] k (put_node c) b (Some (born_var F Y u)) j) (fH Y)
  | _, _ => True end.
Definition nodecay (t d:option ty) : Prop := decays_ty t d = false.
Lemma st_put : forall m O pos AP x Y F' F u d' d c b, St m O pos AP x Y -> FR pos x F' F -> typed F -> typed' F' -> valid u ->
  pair_ok (vt' u) d' (vt (mv u)) d ->
  Yput m F Y (mv u) d (nm c) b ->
  exists AP' m', (m <= m' /\ (nodecay (vt (mv u)) d -> m' = m)) /\ St m' O pos AP' (s3_put F' x u d' c b) Y /\ FR pos (s3_put F' x u d' c b) F' F /\
    fpos (s3_put F' x u d' c b) = fpos x /\ fnblk (s3_put F' x u d' c b) = fnblk x.
Proof. intros m O pos AP x Y F' F u d' d c b S0 R T T' Vu (_ & K & Cy) [HE HD]. destruct (f_id R) as [I' I].
  unfold s3_put. set (w1 := with_E (of_value d' (put_edges (vnodes F' u) c)) x).
  assert (S1 : St m O pos AP w1 Y).
  { apply st_E; [exact S0|]. intros a0 b0 Z. unfold of_value in Z. destruct (carries d') eqn:Cd; [|destruct Z]. unfold of_value in HE. rewrite (Cy eq_refl) in HE.
    eapply img_dep; [exact (@img_put F' F u c I' I)|exact HE|exact Z]. }
  assert (R1 : FR pos w1 F' F) by (destruct R; constructor; assumption).
  assert (Ev : vtype F (mv u) = vt (mv u)) by (unfold vtype, vt; rewrite (proj1 T); reflexivity).
  assert (Ev' : vtype F' u = vt' u) by (unfold vtype, vt'; rewrite (proj1 T'); reflexivity).
  unfold s1_decay. rewrite Ev'. rewrite Ev in HD.
  rewrite (@dec_sim (vt (mv u)) (vt' u) d d' K _ (fun k => s4_hold (acc w1 (BVar (ffid F') u) [star] (md_of k)) (BVar (ffid F') u) [star] k
              (put_node c) b (Some (born_var F' w1 u)) (nacc w1)) w1).
  destruct (vt (mv u)) as [[| |[] ?]|] eqn:Q1; try (exists AP, m; split; [split; [lia|reflexivity]|]; split; [exact S1|]; split; [exact R1|]; split; reflexivity);
  (destruct d as [[| |[] ?]|]; try (exists AP, m; split; [split; [lia|reflexivity]|]; split; [exact S1|]; split; [exact R1|]; split; reflexivity)).
  all: rewrite I in HD; rewrite I'; destruct (@born_le pos w1 F' F u Y (proj2 (st_pos S1)) R1 Vu) as [B1 B2];
    destruct HD as (j & Lj & Nj & Hj);
    match type of Hj with In (mkH _ _ _ ?kk ?n' _ _ _) _ =>
    destruct (@st_made m O pos AP w1 Y (BVar 0 u) [star] (md_of kk) kk (put_node c) n' b (Some (born_var F' w1 u)) (Some (born_var F Y (mv u))) S1) as (AP' & m' & Lm & S2) end;
    [exists j; repeat split; assumption
    |unfold put_node; change (nd (nm c)) with (nd c); destruct (Nat.eqb (nd c) 0); [reflexivity|apply Images.ins_nm]
    |cbn [option_map]; f_equal; exact B1
    |intros bo so Z; injection Z as Z; split; [rewrite Z in B2; exact B2|intro N; exfalso; apply N; left; reflexivity]
    |exists AP', m'; split; [split; [exact Lm|intro Z; discriminate Z]|]; split; [exact S2|]; split; [destruct R1; constructor; assumption|]; split; reflexivity]. Qed.

(* ---------- the same operations on the generic side ---------- *)
Lemma y_put : forall F y u d c b,
  grows y (s3_put F y u d c b) /\ Yput (length (fA y)) F (s3_put F y u d c b) u d c b.
Proof. intros F y u d c b. unfold s3_put. set (w1 := with_E (of_value d (put_edges (vnodes F u) c)) y).
  assert (G1 : grows y w1) by apply grows_E.
  assert (I1 : incl (of_value d (put_edges (vnodes F u) c)) (fE_ w1)) by (apply incl_appr, incl_refl).
  unfold s1_decay, Yput. destruct (vtype F u) as [[| |[] ?]|]; try (split; [exact G1|split; [exact I1|exact Logic.I]]);
  (destruct d as [[| |[] ?]|]; try (split; [exact G1|split; [exact I1|exact Logic.I]])).
  all: unfold s4_hold; split;
    [eapply grows_trans; [exact G1|eapply grows_trans; [apply grows_acc|apply grows_H]]
    |split; [exact I1|exists (length (fA y)); split; [lia|split]];
      [cbn [fA with_H acc with_A fpos w1 with_E]; rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity
      |cbn [fH with_H acc with_A]; apply in_app_iff; right; left; reflexivity]]. Qed.
Lemma Yput_grows : forall m m' F y Y u d c b, Yput m F y u d c b -> grows y Y -> fpos Y = fpos y -> m' <= m -> Yput m' F Y u d c b.
Proof. intros m m' F y Y u d c b [A B] G E L. split; [eapply incl_tran; [exact A|exact (g_E G)]|].
  destruct (vtype F u) as [[| |[] ?]|]; try exact Logic.I; (destruct d as [[| |[] ?]|]; try exact Logic.I).
  all: destruct B as (j & Lj & N & H); exists j; split; [lia|]; rewrite E; split; [eapply grows_nth; eassumption|exact (g_H G _ H)]. Qed.
Lemma Yacc_grows : forall m m' y Y b p md, Yacc m y b p md -> grows y Y -> fpos Y = fpos y -> m' <= m -> Yacc m' Y b p md.
Proof. intros m m' y Y b p md (j & L & N) G E Lm. exists j. split; [lia|]. rewrite E. eapply grows_nth; eassumption. Qed.
Lemma y_acc : forall y b p md, Yacc (length (fA y)) (acc y b p md) b p md.
Proof. intros y b p md. exists (length (fA y)). split; [lia|]. cbn [fA acc with_A fpos]. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.
Lemma y_define : forall F y v, exists F2 y2, s1_define F y v = (F2, y2) /\ grows y y2 /\
  (smem_ v (fdefd F) = true -> Yacc (length (fA y)) y2 (BVar (ffid F) v) [] MW) /\ smem_ v (fdefd F2) = true /\
  (F2 = F /\ smem_ v (fdefd F) = true \/ F2 = fr_def F v).
Proof. intros F y v. unfold s1_define. destruct (smem_ v (fdefd F)) eqn:Q.
  - exists F, (acc y (BVar (ffid F) v) [] MW). repeat split; try apply grows_acc; try exact Q; [intros _; apply y_acc|left; split; reflexivity].
  - exists (fr_def F v), y. repeat split; try apply grows_refl; [discriminate| |right; reflexivity].
    cbn [fr_def fdefd]. unfold smem_. cbn [existsb]. rewrite Nat.eqb_refl. reflexivity. Qed.

(* ====================== the statements of the two bodies ====================== *)
(** what the walk asks of a group [g] that stands for the statement [s] before the rest [r] of the block: the constituent [x] of [v] is mentioned as [v]
    is (where [r] mentions the variable again, it does not matter); it is emptied and not defined only where [v] is, and is so after the last mention
    of [v] wherever [v] is.  Of a variable that stands for data nothing is asked: what it holds is behind no reference *)
Definition Gpr (r:list stmt) (s:stmt) (g:list stmt) : Prop := forall F F' v x, typed F -> typed' F' -> In x (vs v) -> ~ po v ->
  nev v \/ ((mentions s v = existsb (fun m => mentions m x) g \/ existsb (fun m => mentions m v) r = true) /\
  (forall m, In m g -> mentions m x = true -> s5_empties P' F' m x = true -> smem_ x (st_defs m) = false ->
     s5_empties P F s v = true /\ smem_ v (st_defs s) = false) /\
  (existsb (fun m => mentions m v) r = false -> s5_empties P F s v = true -> smem_ v (st_defs s) = false ->
     forall m, In m g -> mentions m x = true -> s5_empties P' F' m x = true /\ smem_ x (st_defs m) = false)).

(** the accesses through [%] where the value is data in the instance (a type parameter bound to a type without references): no reference goes
    into the cell and none comes out of it *)
Inductive xdata : stmt -> list stmt -> Prop :=
  | XD_put : forall r q q' w, single r -> xdata (SRPut r q w) [SRSet (rn r) q']
  (* a value without references is, in the instance, a variable of a [%] type that stands for the datum: it is copied, passed and returned as any
     value is, and a load of the datum defines it ([SRaw]) *)
  | XD_take : forall v k r q q' c, single r -> single v -> xdata (SRTake v k r q) [SRSet (rn r) q'; SRaw (rn v) c]
  (* the datum read from its cell, or written there: an access to the cell and no reference *)
  | XD_load : forall v p m m' c, singp p -> single v -> m = SRead (rpl p) \/ m = SAcc AR (rpl p) -> m' = SRaw (rn v) c -> xdata (SLoad v p) [m; m']
  | XD_store : forall p w m, singp p -> m = SSetk (rpl p) \/ m = SAcc AW (rpl p) -> xdata (SStore p w) [m].

(** the result: the constituents of the [i]th variable returned stand at [j], [j+1], ... *)
Fixpoint retrel (i j:nat) (us:list nat) : Prop :=
  match us with
  | [] => True
  | v :: r => (forall k x, nth_error (vs v) k = Some x ->
                 pair_ok (vt' x) (ret_ty rett' (j+k)) (vt v) (ret_ty rett i)) /\
              (length (vs v) <= 1 \/ nodecay (vt v) (ret_ty rett i)) /\
              retrel (S i) (j + length (vs v)) r
  end.
(** the arguments of the [n]th call: the constituents of an argument go to constituents of its parameter *)
Inductive argrel (n:nat) : list (nat*ty) -> list nat -> list (nat*ty) -> Prop :=
  | arg_nil : argrel n [] [] []
  | arg_cons : forall p t a ps as_ pvs ps', length pvs = length (vs a) -> (length (vs a) <= 1 \/ nodecay (vt a) (Some t)) ->
      (forall q x, In (q,x) (combine pvs (vs a)) -> am n (fst q) = p /\ pair_ok (vt' x) (Some (snd q)) (vt a) (Some t)) ->
      argrel n ps as_ ps' -> argrel n ((p,t) :: ps) (a :: as_) (pvs ++ ps').

(** the calls that a statement makes, each counted once *)
Fixpoint ncs (s:stmt) : nat :=
  let go := fix go (l:list stmt) : nat := match l with [] => 0 | x::r => ncs x + go r end in
  match s with SCall _ _ _ => 1 | SIf a b => go a + go b | SLoop b | SBlk b | SLab _ b => go b | _ => 0 end.
Fixpoint ncl (l:list stmt) : nat := match l with [] => 0 | x::r => ncs x + ncl r end.

Definition simp (s:stmt) : Prop := match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SDecl _ _ => False | _ => True end.
(** [xst n k k s g]: [g] stands for [s]; the first call of [s] is the [n]th of its body, that of [g] the [k]th of the instance *)
Inductive xst (n k:nat) : stmt -> list stmt -> Prop :=
  | X_obj : forall v t t', ob v -> xst n k (SObj v t) [SObj v t']
  | X_set : forall p, singp p -> xst n k (SSetk p) [SSetk (rpl p)]
  | X_read : forall p, singp p -> xst n k (SRead p) [SRead (rpl p)]
  | X_ref : forall v kd p, single v -> singp p -> xst n k (SRef v kd p) [SRef (rn v) kd (rpl p)]
  | X_copy : forall v w, length (vs v) = length (vs w) -> (length (vs v) <= 1 \/ nodecay (vt w) (vt v)) ->
      (forall a b, In (a,b) (combine (vs v) (vs w)) -> pair_ok (vt' b) (vt' a) (vt w) (vt v)) ->
      xst n k (SCopy v w) (map (fun ab => SCopy (fst ab) (snd ab)) (combine (vs v) (vs w)))
  | X_load : forall v p sfx pre, length sfx = length (vs v) -> singp p ->
      (nodecay (place_ty ti p) (vt v) \/ (length (vs v) <= 1 /\ forall s, In s sfx -> s = [])) ->
      (pre = [] \/ exists m, pre = [SAcc m (rpl p)] /\ (moves_ty (place_ty ti p) (vt v) = true \/ m = AR /\ nodecay (place_ty ti p) (vt v))) ->
      (forall x s, In (x,s) (combine (vs v) sfx) -> pair_ok (place_ty ti' (ext (rpl p) s)) (vt' x) (place_ty ti p) (vt v) /\
        (excl_ty (place_ty ti' (ext (rpl p) s)) = true -> excl_ty (place_ty ti p) = true)) ->
      xst n k (SLoad v p) (pre ++ map (fun xs => SLoad (fst xs) (ext (rpl p) (snd xs))) (combine (vs v) sfx))
  | X_store : forall p w sfx post, length sfx = length (vs w) -> singp p -> (nodecay (vt w) (place_ty ti p) \/ (length (vs w) <= 1 /\ post = [])) ->
      (post = [] \/ exists m, post = [SAcc m (rpl p)] /\ (m = AR \/ m = AW)) ->
      (forall x s, In (x,s) (combine (vs w) sfx) -> pair_ok (vt' x) (place_ty ti' (ext (rpl p) s)) (vt w) (place_ty ti p)) ->
      xst n k (SStore p w) (map (fun xs => SStore (ext (rpl p) (snd xs)) (fst xs)) (combine (vs w) sfx) ++ post)
  | X_gst : forall w, single w -> pair_ok (vt' (rn w)) (Some global_ty) (vt w) (Some global_ty) -> xst n k (SGst w) [SGst (rn w)]
  | X_gld : forall v, single v -> xst n k (SGld v) [SGld (rn v)]
  | X_lit : forall v, single v -> xst n k (SLit v) [SLit (rn v)]
  | X_raw : forall v c c', single v -> xst n k (SRaw v c) [SRaw (rn v) c']
  | X_mng : forall v kd r, single v -> single r -> xst n k (SMng v kd r) [SMng (rn v) kd (rn r)]
  | X_unm : forall v u, single v -> single u -> xst n k (SUnm v u) [SUnm (rn v) (rn u)]
  | X_acc : forall m p, singp p -> xst n k (SAcc m p) [SAcc m (rpl p)]
  | X_kill : forall w, ~ ob w -> (forall x, In x (vs w) -> ~ ob x) -> xst n k (SKill w) (map SKill (vs w))
  (* the end of an object *)
  | X_kill_o : forall w, xst n k (SKill w) [SKill w]
  (* accesses through [%]: the paths written are not read by the walk *)
  | X_rset : forall r q q', single r -> xst n k (SRSet r q) [SRSet (rn r) q']
  | X_rput : forall r q w qs, single r -> length qs = length (vs w) -> (forall x, In x (vs w) -> excl_ty (vt' x) = true -> excl_ty (vt w) = true) ->
      xst n k (SRPut r q w) (map (fun xq => SRPut (rn r) (snd xq) (fst xq)) (combine (vs w) qs))
  | X_rtake : forall v kd r q kqs, single r -> length kqs = length (vs v) ->
      xst n k (SRTake v kd r q) (map (fun xq => SRTake (fst xq) (fst (snd xq)) (rn r) (snd (snd xq))) (combine (vs v) kqs))
  | X_ret : forall us, retrel 0 0 us -> xst n k (SRet us) [SRet (flat_map vs us)]
  | X_call : forall dsts f args f' h h', ins k = false -> find_fn P f = Some h -> find_fn P' f' = Some h' ->
      argrel n (params h) args (params h') -> length args = length (params h) ->
      NoDup (flat_map vs dsts) ->
      (forall v x, In v dsts -> In x (vs v) -> carries (vt' x) = true -> carries (vt v) = true) ->
      (forall a b, In (a,b) (s12_routes h') -> In (ksl (am n) a, ksl (am n) b) (s12_routes h)) ->
      further_ret (s12_routes h') = further_ret (s12_routes h) ->
      (forall (F F':frame), typed F -> typed' F' ->
         nodup_b (map snd (filter (fun pa => isx F' (snd pa) && (Nat.ltb 1 (count_ (snd pa) (flat_map vs args)) || moves_ty (vtype F' (snd pa)) (Some (snd (fst pa)))))
                                  (combine (params h') (flat_map vs args)))) = false ->
         nodup_b (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa)))))
                                  (combine (params h) args))) = false) ->
      (forall v x, In v dsts -> In x (vs v) -> True) ->
      xst n k (SCall dsts f args) [SCall (flat_map vs dsts) f' (flat_map vs args)]
  | X_decl : forall v t (tf:nat -> ty), ~ po v -> xst n k (SDecl v t) (map (fun x => SDecl x (tf x)) (vs v))
  | X_if : forall a b a' b', xl n k a a' -> xl (n + ncl a) (k + ncl a') b b' -> xst n k (SIf a b) [SIf a' b']
  | X_loop : forall a a', xl n k a a' -> xst n k (SLoop a) [SLoop a']
  | X_blk : forall a a', xl n k a a' -> xst n k (SBlk a) [SBlk a']
  | X_lab : forall l a a', xl n k a a' -> xst n k (SLab l a) [SLab l a']
  | X_exit : forall l, xst n k (SExit l) [SExit l]
with xl (n k:nat) : list stmt -> list stmt -> Prop :=
  | xl_nil : xl n k [] []
  | xl_cons : forall s g r r', xst n k s g -> Gpr r s g -> xl (n + ncs s) (k + ncl g) r r' -> xl n k (s :: r) (g ++ r')
  | xl_data : forall s g r r', xdata s g -> Gpr r s g -> xl (n + ncs s) (k + ncl g) r r' -> xl n k (s :: r) (g ++ r')
  (* a call that stands for nothing, before a statement: no arguments, no result, no route *)
  | xl_fill : forall s r l' f0 h0, simp s -> (match s with SObj _ _ => False | _ => True end) -> ins k = true ->
      find_fn P' f0 = Some h0 -> params h0 = [] -> s12_routes h0 = [] -> xl n (S k) (s :: r) l' -> xl n k (s :: r) (SCall [] f0 [] :: l').

(* ---------- what a list mentions and empties ---------- *)
Definition xls (l l':list stmt) : Prop := exists n k, xl n k l l'.
Lemma xls_nil : forall l', xls [] l' -> l' = [].
Proof. intros l' (n & k & X). inversion X; reflexivity. Qed.
Lemma xls_cons : forall s r l', xls (s :: r) l' -> exists g r', l' = g ++ r' /\ Gpr r s g /\ xls r r'.
Proof. intros s r l' (n & k & X). remember (s :: r) as l eqn:El. revert s r El.
  induction X as [n k|n k s0 g r0 r' _ Hg Hr _|n k s0 g r0 r' _ Hg Hr _|n k s0 r0 l' f0 h0 _ _ _ _ _ _ X IH]; intros s r El; [discriminate El| | |].
  - injection El as -> ->. exists g, r'. split; [reflexivity|]. split; [exact Hg|]. do 2 eexists. exact Hr.
  - injection El as -> ->. exists g, r'. split; [reflexivity|]. split; [exact Hg|]. do 2 eexists. exact Hr.
  - destruct (IH s r El) as (g & r' & -> & Hg & Hr). exists (SCall [] f0 [] :: g), r'. split; [reflexivity|]. split; [|exact Hr].
    intros F F' v x T T' I Np. destruct (Hg F F' v x T T' I Np) as [N|(A & B & C)]; [left; exact N|right]. split; [exact A|]. split.
    + intros m [<-|Im] M; [discriminate M|exact (B m Im M)].
    + intros Nr Es Ds m [<-|Im] M; [discriminate M|exact (C Nr Es Ds m Im M)]. Qed.
Lemma xl_mentions : forall F F' l l' v x, typed F -> typed' F' -> In x (vs v) -> ~ po v -> xls l l' ->
  existsb (fun s => mentions s v) l = existsb (fun s => mentions s x) l' \/ nev v.
Proof. intros F F' l. induction l as [|s r IH]; intros l' v x T T' I Np X; [rewrite (xls_nil X); left; reflexivity|].
  pose proof (xls_cons X) as K.
  destruct K as (g & r' & -> & Hg & Hr). cbn [existsb]. rewrite existsb_app.
  destruct (IH r' v x T T' I Np Hr) as [E|N]; [|right; exact N]. rewrite <- E.
  destruct (Hg F F' v x T T' I Np) as [M|([M|M] & _)]; [right; exact M|left; rewrite M; reflexivity|]. left. rewrite M, !orb_true_r. reflexivity. Qed.
Lemma last_cons : forall s r v, last_mention (s :: r) v =
  if existsb (fun m => mentions m v) r then last_mention r v else if mentions s v then Some s else None.
Proof. intros s r v. unfold last_mention. cbn [fold_left].
  assert (K : forall l init, fold_left (fun m s0 => if mentions s0 v then Some s0 else m) l init =
     if existsb (fun m => mentions m v) l then fold_left (fun m s0 => if mentions s0 v then Some s0 else m) l None else init).
  { induction l as [|a l IH]; intro init; [reflexivity|]. cbn [fold_left existsb]. rewrite (IH (if mentions a v then Some a else init)).
    rewrite (IH (if mentions a v then Some a else None)). destruct (mentions a v); cbn [orb]; destruct (existsb (fun m => mentions m v) l); reflexivity. }
  rewrite K. destruct (existsb (fun m => mentions m v) r); [reflexivity|]. destruct (mentions s v); reflexivity. Qed.
Lemma last_app : forall a b v, existsb (fun m => mentions m v) b = true -> last_mention (a ++ b) v = last_mention b v.
Proof. induction a as [|s a IH]; intros b v E; [reflexivity|]. cbn [app]. rewrite last_cons, existsb_app, E, orb_true_r. apply IH, E. Qed.
Lemma last_app_no : forall a b v, existsb (fun m => mentions m v) b = false -> last_mention (a ++ b) v = last_mention a v.
Proof. intros a b v E. unfold last_mention. rewrite fold_left_app. revert E. generalize (fold_left (fun m s => if mentions s v then Some s else m) a None).
  induction b as [|s b IH]; intros o E; [reflexivity|]. cbn [existsb] in E. apply orb_false_iff in E as [E1 E2]. cbn [fold_left]. rewrite E1. apply IH, E2. Qed.
Lemma last_some : forall g v, existsb (fun m => mentions m v) g = true -> exists m, last_mention g v = Some m /\ In m g /\ mentions m v = true.
Proof. induction g as [|s g IH]; intros v E; [discriminate|]. rewrite last_cons. destruct (existsb (fun m => mentions m v) g) eqn:Q.
  - destruct (IH v Q) as (m & L & I & M). exists m. repeat split; auto. right. exact I.
  - cbn [existsb] in E. rewrite Q, orb_false_r in E. rewrite E. exists s. repeat split; auto. left. reflexivity. Qed.
(** emptied early in the generic body => emptied early in the instance *)
Lemma xl_early : forall F F' l l' v x, typed F -> typed' F' -> In x (vs v) -> ~ po v -> xls l l' ->
  s5_early P F l v = true -> s5_early P' F' l' x = true \/ nev v.
Proof. intros F F' l. induction l as [|s r IH]; intros l' v x T T' I Np X E; [discriminate E|].
  pose proof (xls_cons X) as K.
  destruct K as (g & r' & -> & Hg & Hr). unfold s5_early in E |- *. rewrite last_cons in E.
  destruct (@xl_mentions F F' r r' v x T T' I Np Hr) as [Mr|N].
  2:{ right. exact N. }
  destruct (existsb (fun m => mentions m v) r) eqn:Q.
  - rewrite last_app by (symmetry; exact Mr). exact (IH r' v x T T' I Np Hr E).
  - rewrite last_app_no by (symmetry; exact Mr). destruct (mentions s v) eqn:Ms; [|discriminate E].
    apply andb_prop in E as [E3 E4]. apply negb_true_iff in E3. destruct (Hg F F' v x T T' I Np) as [N|(M & _ & G3)]; [right; exact N|left].
    destruct M as [M|M]; [|congruence].
    rewrite Ms in M. symmetry in M. destruct (last_some g x M) as (m & L & Im & Mm). rewrite L.
    destruct (G3 Q E4 E3 m Im Mm) as [A B]. rewrite B, A. reflexivity. Qed.
Lemma ends_img : forall F F' s g r r' g2 m x, typed F -> typed' F' -> Gpr r s g -> xls r r' -> valid x -> ~ po (mv x) -> In m g ->
  (forall z, In z g2 -> In z g) ->
  ends_here P' F' m (g2 ++ r') x = true -> ends_here P F s r (mv x) = true \/ nev (mv x).
Proof. intros F F' s g r r' g2 m x T T' Hg Hr Vx Np Im Sub E. unfold ends_here in *.
  apply andb_prop in E as [E E4]. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply negb_true_iff in E2. apply negb_true_iff in E3. rewrite existsb_app in E2. apply orb_false_iff in E2 as [_ E2].
  destruct (Hg F F' (mv x) x T T' Vx Np) as [N|(M & G2 & _)]; [right; exact N|]. destruct (G2 m Im E1 E4 E3) as [A B].
  destruct (@xl_mentions F F' r r' (mv x) x T T' Vx Np Hr) as [N|N]; [|right; exact N]. rewrite E2 in N. left.
  destruct M as [M|M]; [|congruence].
  rewrite M. replace (existsb (fun m0 => mentions m0 x) g) with true by (symmetry; apply existsb_exists; exists m; auto).
  rewrite N, B, A. reflexivity. Qed.

(* ====================== the ends of one statement ====================== *)
Lemma ended_fields : forall P0 F w b st rest D, let w' := s5_ended P0 F w b st rest D in
  fpos w' = fpos w /\ fnblk w' = fnblk w /\ (forall i, blook w' i = blook w i) /\ grows w w' /\ fA w' = fA w /\ fH w' = fH w /\ fE_ w' = fE_ w /\
  fbad w' = fbad w.
Proof. intros P0 F w b st rest D. unfold s5_ended. revert w. induction D as [|v D IH]; intro w; [cbn; repeat split; try reflexivity; try apply grows_refl|].
  cbn [fold_left]. destruct (ends_here P0 F st rest v); [|apply IH].
  match goal with |- context [fold_left ?f D (with_C ?c w)] => destruct (IH (with_C c w)) as (A & B & C & G & E1 & E2 & E3 & E4) end.
  cbn zeta in *. split; [rewrite A; reflexivity|]. split; [rewrite B; reflexivity|]. split; [intro i; rewrite C; reflexivity|].
  split; [eapply grows_trans; [apply grows_C|exact G]|]. split; [rewrite E1; reflexivity|]. split; [rewrite E2; reflexivity|].
  split; [rewrite E3; reflexivity|]. rewrite E4. reflexivity. Qed.
Definition ecover (F:frame) (w:facts) (b v:nat) : cover :=
  mkC (vhid F v) (bs (blook w b)) (inr (Some (fpos w))) (Some (snd (born_var F w v))).
Lemma ended_in : forall P0 F w b st rest D v, In v D -> ends_here P0 F st rest v = true ->
  In (ecover F w b v) (fC (s5_ended P0 F w b st rest D)).
Proof. intros P0 F w b st rest D v. unfold s5_ended. revert w. induction D as [|u D IH]; intros w I E; [destruct I|].
  cbn [fold_left]. destruct I as [->|I].
  - rewrite E. match goal with |- context [fold_left ?f D (with_C ?c w)] =>
      destruct (@ended_fields P0 F (with_C c w) b st rest D) as (_ & _ & _ & G & _) end. apply (g_C G). cbn [fC with_C]. apply in_app_iff. right. left. reflexivity.
  - destruct (ends_here P0 F st rest u); [|apply IH; assumption].
    match goal with |- context [fold_left ?f D (with_C ?c w)] => exact (IH (with_C c w) I E) end. Qed.
Definition decls_ok (D' D:list nat) : Prop := forall x, In x D' -> valid x /\ In (mv x) D /\ ~ po (mv x).
Lemma st_ended : forall m O pos AP x Y y1 F' G F b st rest D' s r D,
  St m O pos AP x Y -> FR pos x F' G -> (forall v w, born_var F w v = born_var G w v) -> ffid F = ffid G -> decls_ok D' D ->
  (forall x0, In x0 D' -> ends_here P' F' st rest x0 = true -> ends_here P F s r (mv x0) = true \/ nev (mv x0)) ->
  incl (fC (s5_ended P F y1 b s r D)) (fC Y) -> (forall i, blook Y i = blook y1 i) -> fpos Y = fpos y1 ->
  St m O pos AP (s5_ended P' F' x b st rest D') Y /\ FR pos (s5_ended P' F' x b st rest D') F' G /\
  fpos (s5_ended P' F' x b st rest D') = fpos x /\ fnblk (s5_ended P' F' x b st rest D') = fnblk x.
Proof. intros m O pos AP x Y y1 F' G F b st rest D' s r D S0 R BV FI DK En Inc Bk Fp.
  assert (Gx : St m O pos AP (s5_ended P' F' x b st rest D') Y).
  { unfold s5_ended at 1. revert x S0 R DK En. induction D' as [|u D' IH]; intros x S0 R DK En; [exact S0|]. cbn [fold_left].
    assert (DK' : decls_ok D' D) by (intros z Z; apply DK; right; exact Z).
    assert (En' : forall x0, In x0 D' -> ends_here P' F' st rest x0 = true -> ends_here P F s r (mv x0) = true \/ nev (mv x0)) by (intros z Z; apply En; right; exact Z).
    destruct (ends_here P' F' st rest u) eqn:E; [|apply IH; assumption].
    destruct (DK u (or_introl eq_refl)) as (Vu & Iu & _). pose proof (En u (or_introl eq_refl) E) as Ey.
    pose proof (st_pos S0) as [PX P0]. destruct (@born_le pos x F' G u y1 P0 R Vu) as [B1 B2].
    assert (Bnd : bnd (fpos x) x) by exact (i_bnd (proj1 S0)).
    apply IH; try assumption.
    - apply st_C0; [exact S0| | | | ].
      + destruct Ey as [Ey|Ey]; [left|right; right; split; [exact Vu|exact Ey]]. apply Inc. replace (mapC mv am ins tm pos (mkC (vhid F' u) (bs (blook x b)) (inr (Some (fpos x))) (Some (snd (born_var F' x u))))) with (ecover F y1 b (mv u));
          [apply ended_in; assumption|].
        unfold ecover, mapC. cbn [chid clo chi_blk cseq mchi option_map]. destruct (f_id R) as [I' I]. unfold vhid. rewrite I', FI, I. cbn [phi].
        f_equal.
        * rewrite <- (Bk b), (i_blk (proj1 S0) b). reflexivity.
        * rewrite PX, Fp. reflexivity.
        * rewrite BV, B1. reflexivity.
      + cbn. destruct (b_B Bnd b). lia.
      + cbn. exact B2.
      + cbn. intros e K. injection K as <-. cbn. lia.
    - destruct R; constructor; assumption. }
  split; [exact Gx|]. destruct (@ended_fields P' F' x b st rest D') as (A & B & _). cbn zeta in *.
  split; [destruct R; constructor; rewrite ?A; assumption|]. split; assumption. Qed.
(* ====================== one statement that is no block ====================== *)
Definition cy := call_f P dt false (length P).
Definition cx := call_f P' dt false (length P').
Abbreviation wx := (walk_list P' dt cx (walk_s P' dt cx)).
Abbreviation wy := (walk_list P dt cy (walk_s P dt cy)).
Lemma walk_step : forall Q c ws s rest b D F w, simp s -> walk_list Q dt c ws (s :: rest) b D F w =
  let w1 := s5_ended Q F (tickw w) b s rest D in let '(F1,w2) := s_leaf dt c s rest b F w1 in walk_list Q dt c ws rest b D F1 w2.
Proof. intros Q c ws s rest b D F w Hs. destruct s; try destruct Hs; reflexivity. Qed.
Lemma inv_weaken : forall O pos AP x y, Inv 0 O pos AP x y -> Inv 1 O pos AP x y.
Proof. intros O pos AP x y [P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 P16 P17 PK P18]. constructor; auto.
  - destruct P12 as (F1 & F2 & F3 & (S1 & S2 & _)). split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact S1|]. split; [exact S2|intro Z; discriminate Z].
  - apply (@bnd_le (0 + fpos x)); [exact P18|lia]. Qed.

Lemma inv_here : forall k O pos AP x y, Inv k O pos AP x y -> pos (fpos x) = fpos y.
Proof. intros k O pos AP x y V0. rewrite (i_shift V0) by lia. lia. Qed.
(** what a statement starts from: the relation after both sides have taken its position.  For an object the position is new on both *)
Definition fresh_at (s:stmt) (pos:nat -> nat) (x:facts) : Prop := match s with SObj _ _ => stp pos (S (fpos x)) | _ => True end.
Lemma define_fcall : forall F w v, fcall (fst (s1_define F w v)) = fcall F.
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); reflexivity. Qed.
Lemma quiet_fcall : forall c s r b F w, simp s -> ncs s = 0 -> fcall (fst (s_leaf dt c s r b F w)) = fcall F.
Proof. intros c s r b F w Sm N. destruct s; try destruct Sm; try discriminate N; cbn [s_leaf]; try reflexivity; try apply define_fcall.
  - destruct k; try apply define_fcall; cbn zeta; match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end; exact E.
  - match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end; exact E.
  - match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end.
    destruct (decays_ty _ _); exact E.
  - match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end; exact E. Qed.
Definition quiet (s:stmt) : Prop := simp s /\ ncs s = 0.
Lemma ncl_map : forall (A:Type) (mem:A -> stmt) l, (forall a, In a l -> quiet (mem a)) -> ncl (map mem l) = 0.
Proof. intros A mem l H. induction l as [|a l IH]; [reflexivity|]. cbn [map ncl]. rewrite (proj2 (H a (or_introl eq_refl))), IH; [reflexivity|]. intros b I. apply H. right. exact I. Qed.
(** the two ticks and the ends *)
Lemma ready : forall O pos AP x y F' F b s r D m g2 g r' D',
  Inv 0 O pos AP (tickw x) (tickw y) -> FR pos (tickw x) F' F -> fresh_at s pos x -> typed F -> typed' F' -> decls_ok D' D -> Gpr r s g -> xls r r' -> In m g -> (forall z, In z g2 -> In z g) ->
  let y1 := s5_ended P F (tickw y) b s r D in let x1 := s5_ended P' F' (tickw x) b m (g2 ++ r') D' in
  St (length (fA y)) O pos AP x1 y1 /\ FR pos x1 F' F /\ (match s with SObj _ _ => stp pos (fpos x1) | _ => True end) /\ fpos x1 = S (fpos x) /\ fnblk x1 = fnblk x.
Proof. intros O pos AP x y F' F b s r D m g2 g r' D' V0 R0 St0 T T' DK Hg Hr Im Sub y1 x1.
  destruct (@ended_fields P F (tickw y) b s r D) as (A1 & A2 & A3 & A4 & _). cbn zeta in A1, A2, A3, A4.
  assert (S0 : St (length (fA y)) O pos AP (tickw x) y1).
  { split; [eapply inv_grows; [exact V0|exact A4]|]. intros h k I Q. eapply (HM_init V0); eassumption. }
  destruct (@st_ended (length (fA y)) O pos AP (tickw x) y1 (tickw y) F' F F b m (g2 ++ r') D' s r D S0 R0 (fun _ _ => eq_refl) eq_refl DK) as (S1 & R1 & E1 & E2).
  - intros x0 I E. destruct (DK x0 I) as (Vx & _ & Np). eapply ends_img; eassumption.
  - apply incl_refl.
  - exact A3.
  - exact A1.
  - split; [exact S1|]. split; [exact R1|]. split; [|split; [exact E1|exact E2]].
    unfold x1. rewrite E1. destruct s; try exact Logic.I. exact St0. Qed.

(** a group: [Y] is the generic state after its statement; the members see it one after the other *)
Lemma run_group : forall (A:Type) (mem:A -> stmt) (l:list A) m O b D' r' F2 Y y1 F s r D (Good:list A -> frame -> Prop),
  decls_ok D' D -> Gpr r s (map mem l) -> (forall a, In a l -> quiet (mem a)) -> xls r r' -> typed F ->
  incl (fC (s5_ended P F y1 b s r D)) (fC Y) -> (forall i, blook Y i = blook y1 i) -> fpos Y = fpos y1 ->
  (forall done a todo F' x1 pos AP, l = done ++ a :: todo -> Good done F' -> typed' F' -> St m O pos AP x1 Y -> FR pos x1 F' F2 ->
     exists F1 x2 pos' AP' m', s_leaf dt cx (mem a) (map mem todo ++ r') b F' x1 = (F1,x2) /\ St m' O pos' AP' x2 Y /\ FR pos' x2 F1 F2 /\
       Good (done ++ [a]) F1 /\ typed' F1 /\ fpos x2 = fpos x1 /\ fnblk x2 = fnblk x1 /\ (todo <> [] -> m' = m)) ->
  (forall v w, born_var F w v = born_var F2 w v) -> ffid F = ffid F2 ->
  forall todo done F' x pos AP, l = done ++ todo -> todo <> [] -> Good done F' -> typed' F' ->
  St m O pos AP (tickw x) Y -> FR pos (tickw x) F' F2 ->
  exists F2' x2 pos' AP', wx (map mem todo ++ r') b D' F' x = wx r' b D' F2' x2 /\ Inv 1 O pos' AP' x2 Y /\ FR pos' x2 F2' F2 /\ typed' F2' /\
    Good l F2' /\ fnblk x2 = fnblk x /\ fpos x <= fpos x2 /\ fcall F2' = fcall F'.
Proof. intros A mem l m O b D' r' F2 Y y1 F s r D Good DK Hg Sm Hr T Inc Bk Fp Step BV FI todo.
  induction todo as [|a todo IH]; intros done F' x pos AP E Ne G T' S0 R; [congruence|].
  assert (Ia : In a l) by (rewrite E; apply in_app_iff; right; left; reflexivity).
  cbn [map app]. rewrite walk_step by (apply Sm; exact Ia).
  pose proof (fun w => @quiet_fcall cx (mem a) (map mem todo ++ r') b F' w (proj1 (Sm a Ia)) (proj2 (Sm a Ia))) as Fq.
  pose proof R as R0.
  set (x1 := s5_ended P' F' (tickw x) b (mem a) (map mem todo ++ r') D').
  assert (En : St m O pos AP x1 Y /\ FR pos x1 F' F2 /\ fpos x1 = S (fpos x) /\ fnblk x1 = fnblk x).
  { destruct (@st_ended m O pos AP (tickw x) Y y1 F' F2 F b (mem a) (map mem todo ++ r') D' s r D S0 R0 BV FI DK) as (U1 & U2 & U3 & U4); try assumption.
    - intros x0 I0 E0. destruct (DK x0 I0) as (Vx & _ & Np).
      eapply ends_img; [exact T|exact T'|exact Hg|exact Hr|exact Vx|exact Np|exact (in_map mem l a Ia)| |exact E0].
      intros z Z. apply in_map_iff in Z as (a0 & <- & Z). apply in_map. rewrite E. apply in_app_iff. right. right. exact Z.
    - split; [exact U1|]. split; [exact U2|]. split; [exact U3|exact U4]. }
  destruct En as (S1 & R2 & E1 & E2).
  destruct (Step done a todo F' x1 pos AP E G T' S1 R2) as (F1 & x2 & pos' & AP' & m' & L & S2 & R3 & G1 & T1 & Q1 & Q2 & Q3).
  cbn zeta. fold x1. specialize (Fq x1). rewrite L in Fq |- *. cbn [fst] in Fq.
  destruct todo as [|a2 todo].
  - exists F1, x2, pos', AP'. split; [reflexivity|]. split; [exact (inv_weaken (proj1 S2))|]. split; [exact R3|]. split; [exact T1|].
    split; [rewrite E; exact G1|]. split; [congruence|]. split; [lia|exact Fq].
  - assert (Qm : m' = m) by (apply Q3; discriminate). subst m'.
    assert (S3 : St m O (lower (fpos x2) pos') AP' (tickw x2) Y) by (split; [exact (inv_tick_x (proj1 S2))|exact (proj2 S2)]).
    assert (E' : l = (done ++ [a]) ++ a2 :: todo) by (rewrite <- app_assoc; exact E).
    destruct (IH (done ++ [a]) F1 x2 (lower (fpos x2) pos') AP' E' ltac:(discriminate) G1 T1 S3 (FR_le (tickw x2) (FR_lower R3) (Nat.le_succ_diag_r _)))
      as (F2' & x3 & pos'' & AP'' & W & V3 & R4 & T2 & G2 & B1 & B2 & B3).
    exists F2', x3, pos'', AP''. split; [exact W|]. split; [exact V3|]. split; [exact R4|]. split; [exact T2|]. split; [exact G2|]. split; [congruence|]. split; [lia|congruence]. Qed.

(* ====================== the statements, one by one ====================== *)
(** what the step of one generic statement [s] against its group [g] gives *)
Definition done_ (s:stmt) (g:list stmt) : Prop :=
  forall O pos AP b D D' F F' x y r r',
    Inv 0 O pos AP (tickw x) (tickw y) -> FR pos (tickw x) F' F -> fresh_at s pos x -> typed F -> typed' F' -> decls_ok D' D -> xls r r' -> Gpr r s g ->
    let y1 := s5_ended P F (tickw y) b s r D in
    exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\
    exists F2' x2 pos' AP', wx (g ++ r') b D' F' x = wx r' b D' F2' x2 /\ Inv 1 O pos' AP' x2 y2 /\ FR pos' x2 F2' F2 /\ typed' F2' /\ fnblk x2 = fnblk x /\ fcall F2' = fcall F' + ncl g.

Lemma vtype_t : forall F v, typed F -> vtype F v = vt v. Proof. intros F v [H _]. unfold vtype, vt. rewrite H. reflexivity. Qed.
Lemma vtype_t' : forall F v, typed' F -> vtype F v = vt' v. Proof. intros F v [H _]. unfold vtype, vt'. rewrite H. reflexivity. Qed.
Lemma fty_t : forall F, typed F -> fty F = ti. Proof. intros F [H _]. exact H. Qed.
Lemma fty_t' : forall F, typed' F -> fty F = ti'. Proof. intros F [H _]. exact H. Qed.

(** one member for one statement: its ticks and ends done, the rest is left to the statement *)
Lemma single_case1 : forall s m, quiet m ->
  (forall b F F' r r' x1 y1 O pos AP (y0:facts),
     St (length (fA y0)) O pos AP x1 y1 -> FR pos x1 F' F -> typed F -> typed' F' -> (match s with SObj _ _ => stp pos (fpos x1) | _ => True end) -> length (fA y1) = length (fA y0) -> xls r r' ->
     exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\
     exists F2' x2 pos' AP', s_leaf dt cx m r' b F' x1 = (F2',x2) /\ Inv 1 O pos' AP' x2 y2 /\ FR pos' x2 F2' F2 /\ typed' F2' /\ fnblk x2 = fnblk x1) ->
  done_ s [m].
Proof. intros s m [Sm Qm] K O pos AP b D D' F F' x y r r' V0 R St0 T T' DK Hr Hg y1.
  destruct (@ready O pos AP x y F' F b s r D m [] [m] r' D' V0 R St0 T T' DK Hg Hr (or_introl eq_refl) ltac:(intros z [])) as (S1 & R1 & St1 & E1 & E2).
  destruct (@ended_fields P F (tickw y) b s r D) as (_ & _ & _ & _ & A5 & _). cbn zeta in A5.
  destruct (K b F F' r r' _ _ O pos AP y S1 R1 T T' St1 ltac:(fold y1 in A5 |- *; rewrite A5; reflexivity) Hr)
    as (F2 & y2 & Ly & T2 & F2' & x2 & pos' & AP' & Lx & S2 & R2 & T2' & Nb).
  exists F2, y2. split; [exact Ly|]. split; [exact T2|].
  exists F2', x2, pos', AP'. split.
  - cbn [app]. rewrite walk_step by exact Sm. cbn zeta. cbn [app] in Lx. rewrite Lx. reflexivity.
  - split; [exact S2|]. split; [exact R2|]. split; [exact T2'|]. split; [congruence|]. cbn [ncl]. rewrite Qm. pose proof (@quiet_fcall cx m r' b F' (s5_ended P' F' (tickw x) b m ([] ++ r') D') Sm Qm) as Q. rewrite Lx in Q. cbn [fst] in Q. lia. Qed.

Lemma single_case0 : forall s m, quiet m ->
  (forall b F F' r r' x1 y1 O pos AP (y0:facts),
     St (length (fA y0)) O pos AP x1 y1 -> FR pos x1 F' F -> typed F -> typed' F' -> (match s with SObj _ _ => stp pos (fpos x1) | _ => True end) -> length (fA y1) = length (fA y0) -> xls r r' ->
     exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\
     exists F2' x2 pos' AP' m', s_leaf dt cx m r' b F' x1 = (F2',x2) /\ St m' O pos' AP' x2 y2 /\ FR pos' x2 F2' F2 /\ typed' F2' /\ fnblk x2 = fnblk x1) ->
  done_ s [m].
Proof. intros s m Qm K. apply single_case1; [exact Qm|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  destruct (K b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr) as (F2 & y2 & Ly & T2 & F2' & x2 & pos' & AP' & m' & Lx & S2 & Q). exists F2, y2. split; [exact Ly|]. split; [exact T2|].
  exists F2', x2, pos', AP'. split; [exact Lx|]. split; [exact (inv_weaken (proj1 S2))|exact Q]. Qed.

Lemma single_case : forall s m, quiet m ->
  (forall b F F' r r' x1 y1 O pos AP (y0:facts),
     St (length (fA y0)) O pos AP x1 y1 -> FR pos x1 F' F -> typed F -> typed' F' -> (match s with SObj _ _ => stp pos (fpos x1) | _ => True end) -> length (fA y1) = length (fA y0) -> xls r r' ->
     exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\ grows y1 y2 /\
     exists F2' x2 pos' AP' m', s_leaf dt cx m r' b F' x1 = (F2',x2) /\ St m' O pos' AP' x2 y2 /\ FR pos' x2 F2' F2 /\ typed' F2' /\ fnblk x2 = fnblk x1) ->
  done_ s [m].
Proof. intros s m Qm K. apply single_case0; [exact Qm|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  destruct (K b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr) as (F2 & y2 & Ly & T2 & _ & Q). exists F2, y2. auto. Qed.

(** as [done_], for a statement whose first call is the [n]th of the body *)
Definition done_c (n k:nat) (s:stmt) (g:list stmt) : Prop :=
  forall O pos AP b D D' F F' x y r r', fcall F = n -> fcall F' = k ->
    Inv 0 O pos AP (tickw x) (tickw y) -> FR pos (tickw x) F' F -> fresh_at s pos x -> typed F -> typed' F' -> decls_ok D' D -> xls r r' -> Gpr r s g ->
    let y1 := s5_ended P F (tickw y) b s r D in
    exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\
    exists F2' x2 pos' AP', wx (g ++ r') b D' F' x = wx r' b D' F2' x2 /\ Inv 1 O pos' AP' x2 y2 /\ FR pos' x2 F2' F2 /\ typed' F2' /\ fnblk x2 = fnblk x /\ fcall F2' = fcall F' + ncl g.
Lemma done_any : forall n k s g, done_ s g -> done_c n k s g.
Proof. intros n k s g H O pos AP b D D' F F' x y r r' _ _. apply H. Qed.

(** a group *)
Lemma group_data0 : forall (A:Type) (mem:A -> stmt) (l:list A) s (defn:A -> list nat),
  l <> [] -> (forall a, In a l -> quiet (mem a)) ->
  (forall b F r r' y1, typed F -> (forall o, alook_ (fobj F) o <> None -> ob o) -> xls r r' ->
     exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\ grows y1 y2 /\
       (forall v w, born_var F w v = born_var F2 w v) /\ ffid F = ffid F2 /\
       (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\
       (forall F' rest done a todo x1 O pos AP (y0:facts),
          l = done ++ a :: todo -> FR pos x1 F' F2 -> typed' F' ->
          (forall u, valid u -> smem_ u (fdefd F') = true -> smem_ (mv u) (fdefd F) = true \/ In u (flat_map defn done)) ->
          length (fA y1) = length (fA y0) -> St (length (fA y0)) O pos AP x1 y2 ->
          exists F1 x2 pos' AP' m', s_leaf dt cx (mem a) rest b F' x1 = (F1,x2) /\ St m' O pos' AP' x2 y2 /\ FR pos' x2 F1 F2 /\
            (forall u, valid u -> smem_ u (fdefd F1) = true -> smem_ (mv u) (fdefd F) = true \/ In u (flat_map defn (done ++ [a]))) /\
            typed' F1 /\ fpos x2 = fpos x1 /\ fnblk x2 = fnblk x1 /\ (todo <> [] -> m' = length (fA y0)))) ->
  done_ s (map mem l).
Proof. intros A mem l s defn Ne Sm K O pos AP b D D' F F' x y r r' V0 R St0 T T' DK Hr Hg y1.
  assert (Of : forall o, alook_ (fobj F) o <> None -> ob o) by (intros o Z; apply (f_ob R o); intro Q; apply Z; rewrite (f_obj R o), Q; reflexivity).
  destruct (K b F r r' y1 T Of Hr) as (F2 & y2 & Ly & T2 & Gy & BV & FI & FRk & Step).
  exists F2, y2. split; [exact Ly|]. split; [exact T2|].
  destruct (@ended_fields P F (tickw y) b s r D) as (A1 & A2 & A3 & A4 & A5 & _). cbn zeta in A1, A2, A3, A4, A5. fold y1 in A1, A2, A3, A4, A5.
  assert (S0 : St (length (fA y)) O pos AP (tickw x) y2).
  { split; [eapply inv_grows; [exact V0|eapply grows_trans; [exact A4|exact Gy]]|]. intros h k I Q. eapply (HM_init V0); eassumption. }
  destruct (@run_group A mem l (length (fA y)) O b D' r' F2 y2 (tickw y) F s r D
              (fun done F1 => forall u, valid u -> smem_ u (fdefd F1) = true -> smem_ (mv u) (fdefd F) = true \/ In u (flat_map defn done)))
    with (todo := l) (done := @nil A) (F' := F') (x := x) (pos := pos) (AP := AP)
    as (F2' & x2 & pos' & AP' & W & V1 & R1 & T1 & _ & B1 & B2 & B3); try assumption; try reflexivity.
  - exact (g_C Gy).
  - intro i. rewrite (g_blk Gy). apply A3.
  - rewrite (g_fpos Gy). exact A1.
  - intros done a todo F1 x1 pos1 AP1 E Gd T1 S1 R1.
    exact (Step F1 (map mem todo ++ r') done a todo x1 O pos1 AP1 y E R1 T1 Gd ltac:(rewrite A5; reflexivity) S1).
  - intros u Vu Q. left. exact (f_def R u Vu Q).
  - apply FRk, R.
  - exists F2', x2, pos', AP'. split; [exact W|]. split; [exact V1|]. split; [exact R1|]. split; [exact T1|]. split; [exact B1|]. rewrite (ncl_map mem l Sm). lia. Qed.
Lemma group_data : forall (A:Type) (mem:A -> stmt) (l:list A) s (defn:A -> list nat),
  l <> [] -> (forall a, In a l -> quiet (mem a)) ->
  (forall b F r r' y1, typed F -> xls r r' ->
     exists F2 y2, s_leaf dt cy s r b F y1 = (F2,y2) /\ typed F2 /\ grows y1 y2 /\
       (forall v w, born_var F w v = born_var F2 w v) /\ ffid F = ffid F2 /\
       (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\
       (forall F' rest done a todo x1 O pos AP (y0:facts),
          l = done ++ a :: todo -> FR pos x1 F' F2 -> typed' F' ->
          (forall u, valid u -> smem_ u (fdefd F') = true -> smem_ (mv u) (fdefd F) = true \/ In u (flat_map defn done)) ->
          length (fA y1) = length (fA y0) -> St (length (fA y0)) O pos AP x1 y2 ->
          exists F1 x2 pos' AP' m', s_leaf dt cx (mem a) rest b F' x1 = (F1,x2) /\ St m' O pos' AP' x2 y2 /\ FR pos' x2 F1 F2 /\
            (forall u, valid u -> smem_ u (fdefd F1) = true -> smem_ (mv u) (fdefd F) = true \/ In u (flat_map defn (done ++ [a]))) /\
            typed' F1 /\ fpos x2 = fpos x1 /\ fnblk x2 = fnblk x1 /\ (todo <> [] -> m' = length (fA y0)))) ->
  done_ s (map mem l).
Proof. intros A mem l s defn Ne Sm K. apply (@group_data0 A mem l s defn Ne Sm). intros b F r r' y1 T _ Hr. exact (K b F r r' y1 T Hr). Qed.
(* ---------- small helpers ---------- *)
Lemma pos_now : forall m O pos AP x Y, St m O pos AP x Y -> fpos Y = pos (fpos x).
Proof. intros. symmetry. exact (proj1 (st_pos H)). Qed.
Lemma base_static : forall b, base_eqb (mb mv b) BStat = base_eqb b BStat. Proof. intros [| |]; reflexivity. Qed.
Lemma res_bad : forall pos x y F' F p s, pos 0 = 0 -> FR pos x F' F -> singp p ->
  base_eqb (rbase (s4_resolve F y p)) BStat = base_eqb (rbase (s4_resolve F' x (ext (rpl p) s))) BStat.
Proof. intros. rewrite <- (rr_base (@resolve_grp pos x y F' F p s H H0 H1)). apply base_static. Qed.

(* ---------- declarations of objects ---------- *)
(** the two bodies can be left in the same ways ([Rule.outs]) *)
Definition seq_out (p q:bool * list nat * bool) : bool * list nat * bool := let '(f, e, t) := p in if f then let '(f2, e2, t2) := q in (f2, e ++ e2, t || t2) else (false, e, t).
Lemma outs_go : forall l, (fix go (l:list stmt) : bool * list nat * bool := match l with [] => (true, [], false)
    | x::r => let '(f, e, t) := outs x in if f then let '(f2, e2, t2) := go r in (f2, e ++ e2, t || t2) else (false, e, t) end) l = outsl l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [outsl]. rewrite IH. reflexivity. Qed.
Lemma outsl_app : forall a b, outsl (a ++ b) = seq_out (outsl a) (outsl b).
Proof. induction a as [|x a IH]; intro b; [cbn; destruct (outsl b) as [[f e] t]; reflexivity|]. cbn [app outsl]. destruct (outs x) as [[f e] t]. destruct f; [|reflexivity]. rewrite IH.
  destruct (outsl a) as [[f2 e2] t2]. unfold seq_out. destruct f2; [|reflexivity]. destruct (outsl b) as [[f3 e3] t3]. rewrite app_assoc, orb_assoc. reflexivity. Qed.
Definition goes_on (s:stmt) : Prop := match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SRet _ | SExit _ => False | _ => True end.
Lemma outsl_on : forall g, (forall m, In m g -> goes_on m) -> outsl g = (true, [], false).
Proof. induction g as [|m g IH]; intro H; [reflexivity|]. cbn [outsl]. rewrite (IH (fun z I => H z (or_intror I))). pose proof (H m (or_introl eq_refl)) as F. destruct m; try destruct F; reflexivity. Qed.
Scheme xst_mind1 := Minimality for xst Sort Prop with xl_mind1 := Minimality for xl Sort Prop.
Lemma xl_outs : forall n k l l', xl n k l l' -> outsl l' = outsl l.
Proof. assert (On : forall s g, goes_on s -> (forall m, In m g -> goes_on m) -> outsl g = outsl [s]) by (intros s g Hs Hg; rewrite (outsl_on g Hg), (outsl_on [s]); [reflexivity|intros m [<-|[]]; exact Hs]).
  assert (One : forall s s', outs s' = outs s -> outsl [s'] = outsl [s]) by (intros s s' E; cbn [outsl]; rewrite E; reflexivity).
  apply (@xl_mind1 (fun _ _ s g => outsl g = outsl [s]) (fun _ _ l l' => outsl l' = outsl l));
    try (intros; apply On; [exact Logic.I|]; intros mm Im;
      repeat match type of Im with
        | In _ (_ ++ _) => apply in_app_iff in Im as [Im|Im]
        | In _ (map _ _) => apply in_map_iff in Im as (? & <- & _); exact Logic.I
        | In _ (_ :: _) => destruct Im as [<-|Im]; [exact Logic.I|]
        | In _ [] => destruct Im
        | _ => match goal with H : _ = [] \/ (exists _, _) |- _ => destruct H as [->|(? & -> & _)]; [destruct Im|] end end; fail).
  - intros n k us _. reflexivity.
  - intros n k a b a' b' _ A _ B. apply One. cbn [outs]. rewrite (outs_go a'), (outs_go b'), (outs_go a), (outs_go b), A, B. reflexivity.
  - intros n k a a' _ A. apply One. cbn [outs]. rewrite (outs_go a'), (outs_go a), A. reflexivity.
  - intros n k a a' _ A. apply One. cbn [outs]. rewrite (outs_go a'), (outs_go a), A. reflexivity.
  - intros n k l a a' _ A. apply One. cbn [outs]. rewrite (outs_go a'), (outs_go a), A. reflexivity.
  - intros n k l. reflexivity.
  - intros n k. reflexivity.
  - intros n k s g r r' _ Hs _ _ Hr. change (s :: r) with ([s] ++ r). rewrite !outsl_app, Hs, Hr. reflexivity.
  - intros n k s g r r' Hd _ _ Hr. change (s :: r) with ([s] ++ r). rewrite !outsl_app, Hr. f_equal.
    destruct Hd as [| |? ? ? ? ? _ _ [->| ->] ->|? ? ? _ [->| ->]]; apply On; try exact Logic.I; intros z Iz; repeat (destruct Iz as [<-|Iz]; [exact Logic.I|]); destruct Iz.
  - intros n k s r l' f0 h0 _ _ _ _ _ _ _ A. rewrite <- A. cbn [outsl outs]. destruct (outsl l') as [[f e] t]. reflexivity. Qed.
Lemma xl_gets : forall l l', xls l l' -> gets_out l' = gets_out l.
Proof. intros l l' (n & k & X). unfold gets_out. rewrite (xl_outs X). reflexivity. Qed.
(** what follows a statement names an object in the instance only where it does in the generic body, and ends one where that does *)
Lemma rpl_objs : forall p, pl_objs (rpl p) = pl_objs p. Proof. induction p; [reflexivity|reflexivity|assumption]. Qed.
Lemma ext_objs : forall p s, pl_objs (ext p s) = pl_objs p. Proof. intros [o q|v q|c q] s; reflexivity. Qed.
Definition obj_img (l l':list stmt) : Prop := forall o, ob o -> existsb (kills_o o) l' = existsb (kills_o o) l /\ (existsb (fun s => names s o) l' = true -> existsb (fun s => names s o) l = true).
Lemma objs_go : forall l o, smem_ o ((fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_objs s ++ go r end) l) = existsb (fun s => names s o) l.
Proof. induction l as [|s r IH]; intro o; [reflexivity|]. cbn [existsb]. rewrite <- IH. unfold names, smem_. apply existsb_app. Qed.
Lemma smem_app : forall o a b, smem_ o (a ++ b) = smem_ o a || smem_ o b. Proof. intros. apply existsb_app. Qed.
(** a group of which no member ends an object, and each names what the statement names *)
Lemma obj_group : forall s g, (forall o, ob o -> kills_o o s = false) -> (forall m, In m g -> (forall o, ob o -> kills_o o m = false) /\ incl (st_objs m) (st_objs s)) -> obj_img [s] g.
Proof. intros s g Hs Hg o Oo. cbn [existsb]. rewrite !orb_false_r, (Hs o Oo). split.
  - destruct (existsb (kills_o o) g) eqn:E; [|reflexivity]. apply existsb_exists in E as (m & Im & K). rewrite (proj1 (Hg m Im) o Oo) in K. discriminate K.
  - intro E. apply existsb_exists in E as (m & Im & K). unfold names, smem_ in *. apply existsb_exists in K as (z & Iz & Q). apply existsb_exists. exists z. split; [exact (proj2 (Hg m Im) z Iz)|exact Q]. Qed.
Lemma obj_app : forall a a' b b', obj_img a a' -> obj_img b b' -> obj_img (a ++ b) (a' ++ b').
Proof. intros a a' b b' A B o Oo. destruct (A o Oo) as [A1 A2], (B o Oo) as [B1 B2]. rewrite !existsb_app, A1, B1. split; [reflexivity|]. intro E. apply orb_true_iff in E as [E|E]; apply orb_true_iff; auto. Qed.
Lemma obj_sub : forall s s', (forall o, kills_o o s = false) -> (forall o, kills_o o s' = false) -> (forall o, ob o -> smem_ o (st_objs s') = true -> smem_ o (st_objs s) = true) -> obj_img [s] [s'].
Proof. intros s s' K K' N o Oo. cbn [existsb]. rewrite !orb_false_r, K, K'. split; [reflexivity|]. exact (N o Oo). Qed.
Lemma xl_objs : forall n k l l', xl n k l l' -> obj_img l l'.
Proof. apply (@xl_mind1 (fun _ _ s g => obj_img [s] g) (fun _ _ l l' => obj_img l l'));
    try (intros; apply obj_group; [intros; reflexivity|]; intros mm Im;
      repeat match type of Im with
        | In _ (_ ++ _) => apply in_app_iff in Im as [Im|Im]
        | In _ (map _ _) => apply in_map_iff in Im as (? & <- & _)
        | In _ (_ :: _) => destruct Im as [<-|Im]
        | In _ [] => destruct Im
        | _ => match goal with H : _ = [] \/ (exists _, _) |- _ => destruct H as [->|(? & -> & _)] end end;
      (split; [intros; reflexivity|cbn [st_objs]; rewrite ?ext_objs, ?rpl_objs; try apply incl_refl; try (intros ? [])]); fail).
  - intros n k w Nw Nx o Oo. cbn [existsb]. rewrite !orb_false_r.
    assert (Z : forall l, (forall x, In x l -> ~ ob x) -> existsb (kills_o o) (map SKill l) = false /\ existsb (fun s => names s o) (map SKill l) = false).
    { induction l as [|x l IH]; intro H; [split; reflexivity|]. destruct (IH (fun z I => H z (or_intror I))) as [A B]. cbn [map existsb]. rewrite A, B, !orb_false_r. unfold names. cbn [kills_o st_objs smem_ existsb]. rewrite orb_false_r.
      assert (N : x <> o) by (intros ->; exact (H o (or_introl eq_refl) Oo)). rewrite (proj2 (Nat.eqb_neq x o) N), (proj2 (Nat.eqb_neq o x) (fun e => N (eq_sym e))). split; reflexivity. }
    destruct (Z (vs w) Nx) as [A B]. rewrite A, B. split; [|discriminate]. cbn [kills_o]. symmetry. apply Nat.eqb_neq. intros ->. exact (Nw Oo).
  - intros n k w o Oo. split; auto.
  - intros n k a b a' b' _ Ha _ Hb. apply obj_sub; try reflexivity. intros o Oo. cbn [st_objs]. rewrite !smem_app, !objs_go. intro E. apply orb_true_iff in E as [E|E]; apply orb_true_iff; [left; exact (proj2 (Ha o Oo) E)|right; exact (proj2 (Hb o Oo) E)].
  - intros n k a a' _ Ha. apply obj_sub; try reflexivity. intros o Oo. cbn [st_objs]. rewrite !objs_go. exact (proj2 (Ha o Oo)).
  - intros n k a a' _ Ha. apply obj_sub; try reflexivity. intros o Oo. cbn [st_objs]. rewrite !objs_go. exact (proj2 (Ha o Oo)).
  - intros n k l a a' _ Ha. apply obj_sub; try reflexivity. intros o Oo. cbn [st_objs]. rewrite !objs_go. exact (proj2 (Ha o Oo)).
  - intros n k o _. split; auto.
  - intros n k s g r r' _ Hs _ _ Hr. exact (obj_app Hs Hr).
  - intros n k s g r r' Hd _ _ Hr. apply (@obj_app [s] g r r'); [|exact Hr]. destruct Hd as [| |? ? ? ? ? _ _ [->| ->] ->|? ? ? _ [->| ->]]; apply obj_group; try (intros; reflexivity); intros z Iz;
      repeat (destruct Iz as [<-|Iz]); try destruct Iz; (split; [intros; reflexivity|cbn [st_objs]; rewrite ?rpl_objs; try apply incl_refl; intros ? []]).
  - intros n k s r l' f0 h0 _ _ _ _ _ _ _ H o Oo. exact (H o Oo). Qed.
Lemma case_obj : forall v t t', ob v -> done_ (SObj v t) [SObj v t'].
Proof. intros v t t' Ov. apply single_case0; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x0 yn O pos AP y0 S0 R0 T T' St0 L Hr.
  cbn [s_leaf]. unfold note_obj. cbv zeta. rewrite (xl_gets Hr). assert (Kr : existsb (kills_o v) r' = existsb (kills_o v) r) by (destruct Hr as (n1 & k1 & X); exact (proj1 (xl_objs X Ov))). rewrite Kr.
  pose proof (st_pos S0) as [PX0 _]. destruct (f_id R0) as [I' I].
  set (x1 := with_alt (Born (ffid F') v b (fpos x0)) (if gets_out r then x0 else with_alt (stay_mark (b, fpos x0)) x0)).
  set (y1 := with_alt (Born (ffid F) v b (fpos yn)) (if gets_out r then yn else with_alt (stay_mark (b, fpos yn)) yn)).
  assert (S1 : St (length (fA y0)) O pos AP x1 y1).
  { assert (Sa : St (length (fA y0)) O pos AP (if gets_out r then x0 else with_alt (stay_mark (b, fpos x0)) x0) (if gets_out r then yn else with_alt (stay_mark (b, fpos yn)) yn))
      by (destruct (gets_out r); [exact S0|]; split; [exact (inv_note b (proj1 S0) St0)|exact (proj2 S0)]).
    split; [|exact (proj2 Sa)]. unfold x1, y1. rewrite I', I. pose proof (inv_way (Born 0 v b (fpos x0)) (proj1 Sa) Logic.I) as W. cbn [rway] in W. rewrite (inv_here (proj1 S0)) in W. exact W. }
  assert (Fx : fpos x1 = fpos x0 /\ fnblk x1 = fnblk x0 /\ blook x1 b = blook x0 b) by (unfold x1; destruct (gets_out r); repeat split).
  assert (Fy : fpos y1 = fpos yn /\ blook y1 b = blook yn b) by (unfold y1; destruct (gets_out r); split; reflexivity).
  destruct Fx as (Fx1 & Fx2 & Fx3), Fy as (Fy1 & Fy2). rewrite <- Fx1, <- Fx3, <- Fy1, <- Fy2.
  assert (R : FR pos x1 F' F) by (eapply FR_le; [exact R0|rewrite Fx1; apply le_n]). cbn beta iota in St0. rewrite <- Fx1 in St0. rename St0 into St1.
  eexists. eexists. split; [reflexivity|]. split; [exact T|].
  pose proof (pos_now S1) as PX. pose proof (st_pos S1) as [_ P0].
  assert (Q : pos (bs (blook x1 b)) = bs (blook y1 b)) by (rewrite (i_blk (proj1 S1) b); reflexivity).
  eexists. eexists. exists pos, AP, (length (fA y0)). split; [reflexivity|].
  split; [|split; [|split; [exact T'|destruct (existsb (kills_o v) r); exact Fx2]]].
  - destruct (existsb (kills_o v) r); [exact S1|].
    set (y2 := with_C (mkC (HObj (ffid F) v) (bs (blook y1 b)) (inl b) (Some (fpos y1))) y1).
    assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|apply grows_C]|exact (proj2 S1)]).
    apply st_C; [exact S2| | | |].
    + unfold mapC, y2. cbn [chid clo chi_blk cseq mchi option_map fC with_C]. rewrite I', I. cbn [phi]. rewrite Q, <- PX. apply in_app_iff. right. left. reflexivity.
    + cbn [clo]. exact (proj1 (b_B (i_bnd (proj1 S1)) b)).
    + cbn [cseq oleb]. apply le_n.
    + cbn [chi_blk]. discriminate.
  - apply (@FR_le _ _ _ _ pos x1); [|destruct (existsb (kills_o v) r); apply le_n].
    destruct R as [A B C D E G H J K OB]. constructor; cbn [fr_obj ffid fcall fR fdflt fvar fdefd fobj with_C fpos]; auto.
    + intro o. unfold alook_. cbn [find fst]. destruct (Nat.eqb v o); [cbn [option_map snd]; unfold pe; cbn [fst snd]; rewrite PX; reflexivity|].
      exact (J o).
    + intros o b0 s0 Z. unfold alook_ in Z. cbn [find fst] in Z. destruct (Nat.eqb v o); [|exact (K o b0 s0 Z)].
      cbn [option_map snd] in Z. injection Z as _ <-. split; [apply le_n|exact St1].
    + intros o Z. unfold alook_ in Z. cbn [find fst] in Z. destruct (Nat.eqb_spec v o) as [Evo|_]; [rewrite <- Evo; exact Ov|exact (OB o Z)]. Qed.

(* ---------- reads, writes, whole accesses ---------- *)
Lemma case_access : forall (s m:stmt) (p:place) (md:mode),
  quiet m -> singp p ->
  (forall dt0 c st rest b F w, st = s -> exists bad:bool,
      s_leaf dt0 c st rest b F w = (F, acc (if bad then with_bad w else w) (rbase (s4_resolve F w p)) (rpath (s4_resolve F w p)) md) /\
      bad = (match s with SAcc AV _ => base_eqb (rbase (s4_resolve F w p)) BStat | _ => false end)) ->
  (forall dt0 c rest b F w, s_leaf dt0 c m rest b F w =
      (F, acc (if (match s with SAcc AV _ => base_eqb (rbase (s4_resolve F w (rpl p))) BStat | _ => false end) then with_bad w else w)
              (rbase (s4_resolve F w (rpl p))) (rpath (s4_resolve F w (rpl p))) md)) ->
  done_ s [m].
Proof. intros s m p md Sm Sg Ly Lx. apply single_case; [exact Sm|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  destruct (Ly dt cy s r b F y1 eq_refl) as (bad & Eq & Eb). rewrite Eq. eexists. eexists. split; [reflexivity|]. split; [exact T|].
  split; [eapply grows_trans; [|apply grows_acc]; destruct bad; [apply grows_bad|apply grows_refl]|].
  pose proof (st_pos S1) as [PX P0].
  set (yb := if bad then with_bad y1 else y1).
  set (y2 := acc yb (rbase (s4_resolve F y1 p)) (rpath (s4_resolve F y1 p)) md).
  assert (Gy : grows y1 y2) by (eapply grows_trans; [|apply grows_acc]; unfold yb; destruct bad; [apply grows_bad|apply grows_refl]).
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact Gy]|exact (proj2 S1)]).
  pose proof (@resolve_rel pos x1 y1 F' F p P0 R Sg) as RR.
  assert (Ya : Yacc (length (fA y0)) y2 (rbase (s4_resolve F y1 p)) (rpath (s4_resolve F y1 p)) md).
  { eapply (@Yacc_grows (length (fA y0)) (length (fA y0))); [|apply grows_refl|reflexivity|lia].
    assert (Z : length (fA yb) = length (fA y0)) by (unfold yb; destruct bad; exact L). rewrite <- Z. apply y_acc. }
  rewrite Lx.
  assert (Eb' : (match s with SAcc AV _ => base_eqb (rbase (s4_resolve F' x1 (rpl p))) BStat | _ => false end) = bad).
  { rewrite Eb. pose proof (@res_bad pos x1 y1 F' F p [] P0 R Sg) as Z. rewrite ext_nil in Z. rewrite Z. reflexivity. }
  rewrite Eb'. set (xb := if bad then with_bad x1 else x1).
  assert (Sb : St (length (fA y0)) O pos AP xb y2).
  { unfold xb. destruct bad eqn:B; [|exact S2]. apply st_bad; [exact S2|]. unfold y2, yb. reflexivity. }
  destruct (@st_acc (length (fA y0)) O pos AP xb y2 (rbase (s4_resolve F' x1 (rpl p))) (rpath (s4_resolve F' x1 (rpl p))) md _ _ md Sb Ya
              (rr_base RR)) as (AP' & S3).
  { rewrite (rr_path RR). cbn [map]. rewrite app_nil_r. apply prefix_refl. }
  { apply mle_refl. }
  exists F', (acc xb (rbase (s4_resolve F' x1 (rpl p))) (rpath (s4_resolve F' x1 (rpl p))) md), pos, AP', (length (fA y0)).
  split; [reflexivity|]. split; [exact S3|]. split; [|split; [exact T'|unfold xb; destruct bad; reflexivity]].
  apply (@FR_le _ _ _ _ pos x1); [exact R|]. unfold xb. destruct bad; cbn; lia. Qed.

Lemma case_set : forall p, singp p -> done_ (SSetk p) [SSetk (rpl p)].
Proof. intros p Sg. apply (@case_access (SSetk p) (SSetk (rpl p)) p MW (conj Logic.I eq_refl) Sg).
  - intros dt0 c st rest b F w ->. exists false. split; reflexivity.
  - intros dt0 c rest b F w. reflexivity. Qed.
Lemma case_read : forall p, singp p -> done_ (SRead p) [SRead (rpl p)].
Proof. intros p Sg. apply (@case_access (SRead p) (SRead (rpl p)) p MR (conj Logic.I eq_refl) Sg).
  - intros dt0 c st rest b F w ->. exists false. split; reflexivity.
  - intros dt0 c rest b F w. reflexivity. Qed.
Lemma case_acc : forall m p, singp p -> done_ (SAcc m p) [SAcc m (rpl p)].
Proof. intros m p Sg. apply (@case_access (SAcc m p) (SAcc m (rpl p)) p (match m with AR => MR | AW => MW | AV => MV end) (conj Logic.I eq_refl) Sg).
  - intros dt0 c st rest b F w ->. cbn [s_leaf]. destruct m; [exists false|exists false|exists (base_eqb (rbase (s4_resolve F w p)) BStat)]; split; reflexivity.
  - intros dt0 c rest b F w. cbn [s_leaf]. destruct m; try reflexivity. Qed.

(** a definition by a statement that makes nothing else *)
Lemma case_fresh : forall s m v, single v -> quiet m ->
  (forall dt0 c rest b F w, s_leaf dt0 c s rest b F w = s1_define F w v) ->
  (forall dt0 c rest b F w, s_leaf dt0 c m rest b F w = s1_define F w (rn v)) -> done_ s [m].
Proof. intros s m v Sv Sm Ly Lx. apply single_case; [exact Sm|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  rewrite Ly. destruct (y_define F y1 v) as (F2 & y2 & E & Gy & Ya & Df & Cs). rewrite E. exists F2, y2. split; [reflexivity|].
  split; [destruct Cs as [[-> _]| ->]; exact T|]. split; [exact Gy|].
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact Gy]|exact (proj2 S1)]).
  assert (R2 : FR pos x1 F' F2) by (destruct Cs as [[-> _]| ->]; [exact R|apply FR_defy, R]).
  rewrite Lx.
  destruct (@st_define (length (fA y0)) O pos AP x1 y2 F' F2 (rn v) S2 R2) as (AP' & F1 & x2 & Ex & S3 & R3 & E1 & E2 & C & _).
  { rewrite rn_mv. exact Df. }
  { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
    { pose proof (f_def R (rn v) (rn_valid v) Z) as W. rewrite rn_mv in W. exact W. }
    destruct (f_id R) as [_ I]. specialize (Ya Q). rewrite I, L in Ya. exact Ya. }
  exists F1, x2, pos, AP', (length (fA y0)). split; [exact Ex|]. split; [exact S3|]. split; [exact R3|].
  split; [destruct C as [-> | ->]; exact T'|exact E2]. Qed.
Lemma case_nothing : forall s m, quiet m ->
  (forall dt0 c rest b F w, s_leaf dt0 c s rest b F w = (F,w)) -> (forall dt0 c rest b F w, s_leaf dt0 c m rest b F w = (F,w)) -> done_ s [m].
Proof. intros s m Sm Ly Lx. apply single_case; [exact Sm|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  rewrite Ly. exists F, y1. split; [reflexivity|]. split; [exact T|]. split; [apply grows_refl|].
  exists F', x1, pos, AP, (length (fA y0)). split; [apply Lx|]. split; [exact S1|]. split; [exact R|]. split; [exact T'|reflexivity]. Qed.

(** [unm]: a read and a definition *)
Lemma case_move_def : forall s m v u, single v -> single u -> quiet m ->
  (forall dt0 c rest b F w, s_leaf dt0 c s rest b F w = s1_define F (acc w (BVar (ffid F) u) [] MR) v) ->
  (forall dt0 c rest b F w, s_leaf dt0 c m rest b F w = s1_define F (acc w (BVar (ffid F) (rn u)) [] MR) (rn v)) -> done_ s [m].
Proof. intros s m v u Sv Su Sm Ly Lx. apply single_case; [exact Sm|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  rewrite Ly. set (w0 := acc y1 (BVar (ffid F) u) [] MR).
  destruct (y_define F w0 v) as (F2 & y2 & E & Gy & Ya & Df & Cs). rewrite E. exists F2, y2. split; [reflexivity|].
  split; [destruct Cs as [[-> _]| ->]; exact T|].
  assert (G0 : grows y1 w0) by apply grows_acc. assert (G1 : grows y1 y2) by (eapply grows_trans; eassumption). split; [exact G1|].
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact G1]|exact (proj2 S1)]).
  assert (R2 : FR pos x1 F' F2) by (destruct Cs as [[-> _]| ->]; [exact R|apply FR_defy, R]).
  destruct (f_id R) as [_ I].
  assert (Ym : Yacc (length (fA y0)) y2 (BVar 0 (mv (rn u))) [] MR).
  { rewrite rn_mv. eapply (@Yacc_grows (length (fA y0))); [|exact Gy|exact (g_fpos Gy)|lia]. unfold w0. rewrite I, <- L. apply y_acc. }
  rewrite Lx.
  destruct (f_id R) as [I' _]. rewrite I'.
  destruct (@st_acc (length (fA y0)) O pos AP x1 y2 (BVar 0 (rn u)) [] MR (BVar 0 (mv (rn u))) [] MR S2 Ym eq_refl eq_refl (@mle_refl _)) as (AP1 & S3).
  set (x3 := acc x1 (BVar 0 (rn u)) [] MR) in *.
  assert (R3 : FR pos x3 F' F) by (destruct R; constructor; assumption).
  assert (R4 : FR pos x3 F' F2) by (destruct Cs as [[-> _]| ->]; [exact R3|apply FR_defy, R3]).
  destruct (@st_define (length (fA y0)) O pos AP1 x3 y2 F' F2 (rn v) S3 R4) as (AP' & F1 & x2 & Ex & S4 & R5 & E1 & E2 & C & _).
  { rewrite rn_mv. exact Df. }
  { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
    { pose proof (f_def R (rn v) (rn_valid v) Z) as W. rewrite rn_mv in W. exact W. }
    specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (length (fA y0))); [exact Ya|apply grows_refl|reflexivity|].
    unfold w0. cbn. rewrite length_app. lia. }
  exists F1, x2, pos, AP', (length (fA y0)). split; [exact Ex|]. split; [exact S4|]. split; [exact R5|].
  split; [destruct C as [-> | ->]; exact T'|]. rewrite E2. reflexivity. Qed.

(** [static = w] *)
Lemma case_gst : forall w, single w -> pair_ok (vt' (rn w)) (Some global_ty) (vt w) (Some global_ty) -> done_ (SGst w) [SGst (rn w)].
Proof. intros w Sw Ex0. apply single_case; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  cbn [s_leaf]. set (g := Some global_ty). set (w0 := s9_moveread F y1 w g). set (w1 := acc w0 BStat [] MW).
  set (y2 := s3_put F w1 w g (V HStat 0) b). destruct (y_put F w1 w g (V HStat 0) b) as [Gp0 Yp]. fold y2 in Gp0, Yp.
  assert (G0 : grows y1 w1) by (eapply grows_trans; [apply grows_acc|apply grows_acc]).
  assert (G1 : grows y1 y2) by (eapply grows_trans; eassumption).
  exists F, y2. split; [reflexivity|]. split; [exact T|]. split; [exact G1|].
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact G1]|exact (proj2 S1)]).
  destruct (f_id R) as [_ I].
  assert (Ym : Yacc (length (fA y0)) y2 (BVar 0 (mv (rn w))) [] (if moves_ty (vtype F (mv (rn w))) g then MV else MR)).
  { rewrite rn_mv. eapply (@Yacc_grows (length (fA y0)) (length (fA y0))); [|eapply grows_trans; [apply grows_acc|exact Gp0]| |lia].
    - unfold w0, s9_moveread. rewrite I, <- L. apply y_acc.
    - exact (g_fpos Gp0). }
  destruct (@st_moveread (length (fA y0)) O pos AP x1 y2 F' F (rn w) g g S2 R) as (AP1 & S3 & R3); try assumption; try reflexivity.
  { rewrite rn_mv. exact (proj1 Ex0). }
  set (x3 := s9_moveread F' x1 (rn w) g) in *.
  assert (Ys : Yacc (length (fA y0)) y2 BStat [] MW).
  { eapply (@Yacc_grows (length (fA w0)) (length (fA y0))); [apply y_acc|exact Gp0|exact (g_fpos Gp0)|].
    unfold w0, s9_moveread. cbn. rewrite length_app. lia. }
  destruct (@st_acc (length (fA y0)) O pos AP1 x3 y2 BStat [] MW BStat [] MW S3 Ys eq_refl eq_refl (@mle_refl _)) as (AP2 & S4).
  set (x4 := acc x3 BStat [] MW) in *.
  assert (R4 : FR pos x4 F' F) by (destruct R3; constructor; assumption).
  destruct (@st_put (length (fA y0)) O pos AP2 x4 y2 F' F (rn w) g g (V HStat 0) b S4 R4 T T' (rn_valid w)) as (AP' & m' & _ & S5 & R5 & E1 & E2).
  { rewrite rn_mv. exact Ex0. }
  { rewrite rn_mv. eapply Yput_grows; [exact Yp|apply grows_refl|reflexivity|]. unfold w1, w0, s9_moveread. cbn. rewrite !length_app. lia. }
  exists F', (s3_put F' x4 (rn w) g (V HStat 0) b), pos, AP', m'. split; [reflexivity|]. split; [exact S5|]. split; [exact R5|]. split; [exact T'|].
  rewrite E2. reflexivity. Qed.

(** [v = static] *)
Lemma case_gld : forall v, single v -> done_ (SGld v) [SGld (rn v)].
Proof. intros v Sv. apply single_case; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  cbn [s_leaf]. set (w0 := acc y1 BStat [] MR).
  destruct (y_define F w0 v) as (F2 & w1 & E & Gy & Ya & Df & Cs). rewrite E.
  set (y2 := with_E (s3_copy STAT (vnodes F2 v)) w1). exists F2, y2. split; [reflexivity|].
  split; [destruct Cs as [[-> _]| ->]; exact T|].
  assert (G0 : grows y1 w0) by apply grows_acc. assert (G1 : grows y1 y2) by (eapply grows_trans; [exact G0|eapply grows_trans; [exact Gy|apply grows_E]]).
  split; [exact G1|].
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact G1]|exact (proj2 S1)]).
  assert (R2 : FR pos x1 F' F2) by (destruct Cs as [[-> _]| ->]; [exact R|apply FR_defy, R]).
  destruct (f_id R) as [_ I].
  assert (Ys : Yacc (length (fA y0)) y2 BStat [] MR).
  { eapply (@Yacc_grows (length (fA y0)) (length (fA y0))); [rewrite <- L; apply y_acc|eapply grows_trans; [exact Gy|apply grows_E]| |lia].
    exact (g_fpos Gy). }
  destruct (@st_acc (length (fA y0)) O pos AP x1 y2 BStat [] MR BStat [] MR S2 Ys eq_refl eq_refl (@mle_refl _)) as (AP1 & S3).
  set (x3 := acc x1 BStat [] MR) in *. assert (R3 : FR pos x3 F' F2) by (destruct R2; constructor; assumption).
  destruct (@st_define (length (fA y0)) O pos AP1 x3 y2 F' F2 (rn v) S3 R3) as (AP' & F1 & x2 & Ex & S4 & R5 & E1 & E2 & C & _).
  { rewrite rn_mv. exact Df. }
  { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
    { pose proof (f_def R (rn v) (rn_valid v) Z) as W. rewrite rn_mv in W. exact W. }
    specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (length (fA y0))); [exact Ya|apply grows_E|reflexivity|].
    unfold w0. cbn. rewrite length_app. lia. }
  cbn [s_leaf]. change (acc x1 BStat [] MR) with x3. rewrite Ex.
  eexists F1, _, pos, AP', (length (fA y0)). split; [reflexivity|].
  assert (S5 : St (length (fA y0)) O pos AP' (with_E (s3_copy STAT (vnodes F1 (rn v))) x2) y2).
  { apply st_E; [exact S4|]. intros a0 b0 Z. eapply img_dep; [apply img_copy| |exact Z].
    assert (Q : map nm (vnodes F1 (rn v)) = vnodes F2 v).
    { assert (I1 : ffid F1 = 0) by exact (proj1 (f_id R5)). assert (I2 : ffid F2 = 0) by exact (proj2 (f_id R5)).
      unfold vnodes, vhid. rewrite I1, I2. rewrite <- (rn_mv v) at 2. reflexivity. }
    change (map nm STAT) with STAT. rewrite Q. unfold y2. cbn [fE_ with_E]. apply incl_appr, incl_refl. }
  split; [exact S5|]. split; [destruct R5; constructor; assumption|]. split; [destruct C as [-> | ->]; exact T'|]. exact E2. Qed.

(* ---------- a reference expression ---------- *)
Lemma y_reads : forall bs0 l w, let w' := fold_left (fun w q => acc w bs0 q MR) l w in
  grows w w' /\ fpos w' = fpos w /\ (forall q, In q l -> Yacc (length (fA w)) w' bs0 q MR).
Proof. intros bs0. induction l as [|q l IH]; intro w; cbn zeta; cbn [fold_left]; [split; [apply grows_refl|split; [reflexivity|intros q []]]|].
  destruct (IH (acc w bs0 q MR)) as (G & E & K). cbn zeta in *. split; [eapply grows_trans; [apply grows_acc|exact G]|]. split; [rewrite E; reflexivity|].
  intros q0 [<-|I].
  - eapply (@Yacc_grows (length (fA w))); [apply y_acc|exact G|exact E|lia].
  - eapply (@Yacc_grows (length (fA (acc w bs0 q MR)))); [exact (K q0 I)|apply grows_refl|reflexivity|]. cbn. rewrite length_app. lia. Qed.
Lemma x_reads : forall m O pos Y F' F bx by_ l AP x, St m O pos AP x Y -> FR pos x F' F -> mb mv bx = by_ -> (forall q, In q l -> Yacc m Y by_ q MR) ->
  let x' := fold_left (fun w q => acc w bx q MR) l x in exists AP', St m O pos AP' x' Y /\ FR pos x' F' F /\ fpos x' = fpos x /\ fnblk x' = fnblk x.
Proof. intros m O pos Y F' F bx by_ l. induction l as [|q l IH]; intros AP x S0 R B K; cbn zeta; cbn [fold_left]; [exists AP; auto|].
  destruct (@st_acc m O pos AP x Y bx q MR _ q MR S0 (K q (or_introl eq_refl)) B (prefix_refl q) (@mle_refl _)) as (AP1 & S1).
  assert (R1 : FR pos (acc x bx q MR) F' F) by (destruct R; constructor; assumption).
  destruct (IH AP1 (acc x bx q MR) S1 R1 B (fun q0 I => K q0 (or_intror I))) as (AP' & S2 & R2 & E1 & E2).
  exists AP'. split; [exact S2|]. split; [exact R2|]. split; [exact E1|exact E2]. Qed.

Lemma case_raw_ref : forall v p, single v -> singp p -> done_ (SRef v KR p) [SRef (rn v) KR (rpl p)].
Proof. intros v p Sv Sg. apply single_case; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  destruct (f_id R) as [I' I]. pose proof (st_pos S1) as [PX P0]. cbn [s_leaf].
  set (w0 := s7_read_through F y1 p).
  pose proof (@resolve_rel pos x1 y1 F' F p P0 R Sg) as RR.
  assert (Path : rpath (s4_resolve F' x1 (rpl p)) = rpath (s4_resolve F y1 p)) by (rewrite (rr_path RR); cbn [map]; apply app_nil_r).
  destruct (y_reads (rbase (s4_resolve F y1 p)) (through_reads [] (rpath (s4_resolve F y1 p))) y1) as (G0 & E0 & K0). cbn zeta in G0, E0, K0.
  change (fold_left (fun w q => acc w (rbase (s4_resolve F y1 p)) q MR) (through_reads [] (rpath (s4_resolve F y1 p))) y1) with w0 in G0, E0, K0.
  destruct (y_define F w0 v) as (F2 & y2 & E & Gy & Ya & Df & Cs). rewrite E. exists F2, y2. split; [reflexivity|].
  split; [destruct Cs as [[-> _]| ->]; exact T|].
  assert (G1 : grows y1 y2) by (eapply grows_trans; eassumption). split; [exact G1|].
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact G1]|exact (proj2 S1)]).
  assert (R2 : FR pos x1 F' F2) by (destruct Cs as [[-> _]| ->]; [exact R|apply FR_defy, R]).
  unfold s7_read_through at 1. cbv zeta. rewrite Path.
  destruct (@x_reads (length (fA y0)) O pos y2 F' F2 (rbase (s4_resolve F' x1 (rpl p))) (rbase (s4_resolve F y1 p))
              (through_reads [] (rpath (s4_resolve F y1 p))) AP x1 S2 R2 (rr_base RR)) as (AP1 & S3 & R3 & E1 & E2).
  { intros q Iq. eapply (@Yacc_grows (length (fA y1))); [exact (K0 q Iq)|exact Gy|exact (g_fpos Gy)|lia]. }
  set (x3 := fold_left _ (through_reads [] (rpath (s4_resolve F y1 p))) x1) in *.
  destruct (@st_define (length (fA y0)) O pos AP1 x3 y2 F' F2 (rn v) S3 R3) as (AP' & F1 & x2 & Ex & S4 & R5 & E3 & E4 & C & _).
  { rewrite rn_mv. exact Df. }
  { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
    { pose proof (f_def R (rn v) (rn_valid v) Z) as W. rewrite rn_mv in W. exact W. }
    specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (length (fA y0))); [exact Ya|apply grows_refl|reflexivity|].
    destruct (g_A G0) as [la Ela]. rewrite Ela, length_app. lia. }
  exists F1, x2, pos, AP', (length (fA y0)). split; [exact Ex|]. split; [exact S4|]. split; [exact R5|].
  split; [destruct C as [-> | ->]; exact T'|]. congruence. Qed.

(** a reference of a managed kind *)
Lemma case_ref : forall v k p, k <> KR -> single v -> singp p -> done_ (SRef v k p) [SRef (rn v) k (rpl p)].
Proof. intros v k p Nk Sv Sg. apply single_case; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  destruct (f_id R) as [I' I]. pose proof (st_pos S1) as [PX P0].
  assert (Unf : forall c F0 w u q, s_leaf dt c (SRef u k q) r b F0 w = s_leaf dt c (SRef u k q) r' b F0 w) by (intros; destruct k; try congruence; reflexivity).
  set (ry := s4_resolve F y1 p). set (rx := s4_resolve F' x1 (rpl p)).
  pose proof (@resolve_rel pos x1 y1 F' F p P0 R Sg) as RR. fold rx ry in RR.
  assert (Path : rpath rx = rpath ry) by (rewrite (rr_path RR); cbn [map]; apply app_nil_r).
  (* the generic side *)
  set (bad := kx k && base_eqb (rbase ry) BStat).
  set (yb := if bad then with_bad y1 else y1).
  set (w0 := acc yb (rbase ry) (rpath ry) (md_of k)).
  destruct (y_define F w0 v) as (F2 & w1 & E & Gy & Ya & Df & Cs).
  set (w2 := with_E (s3_through (rthru ry) (V (vhid F2 v) 0)) w1).
  set (w3 := with_E (s3_copy (behind p (rcont ry)) [V (vhid F2 v) 1; V (vhid F2 v) 2; V (vhid F2 v) 2]) w2).
  set (w3b := with_E (at_static p (vnodes F2 v)) w3).
  set (y2 := s4_hold w3b (rbase ry) (rpath ry) k (V (vhid F2 v) 0) b (rborn ry) (nacc yb)).
  exists F2, y2. split.
  { assert (Q : s_leaf dt cy (SRef v k p) r b F y1 = let '(F3,w) := s1_define F w0 v in
       (F3, s4_hold (with_E (at_static p (vnodes F3 v)) (with_E (s3_copy (behind p (rcont ry)) [V (vhid F3 v) 1; V (vhid F3 v) 2; V (vhid F3 v) 2]) (with_E (s3_through (rthru ry) (V (vhid F3 v) 0)) w)))
               (rbase ry) (rpath ry) k (V (vhid F3 v) 0) b (rborn ry) (nacc yb))).
    { destruct k; try congruence; reflexivity. }
    rewrite Q, E. reflexivity. }
  split; [destruct Cs as [[-> _]| ->]; exact T|].
  assert (Gb : grows y1 yb) by (unfold yb; destruct bad; [apply grows_bad|apply grows_refl]).
  assert (G0 : grows yb w0) by apply grows_acc.
  assert (G3 : grows w1 y2).
  { eapply grows_trans; [apply grows_E|]. eapply grows_trans; [apply grows_E|]. eapply grows_trans; [apply grows_E|]. apply grows_H. }
  assert (G1 : grows y1 y2) by (eapply grows_trans; [exact Gb|]; eapply grows_trans; [exact G0|]; eapply grows_trans; [exact Gy|exact G3]).
  split; [exact G1|].
  assert (Lb : length (fA yb) = length (fA y0)) by (unfold yb; destruct bad; exact L).
  (* what [y2] holds *)
  assert (Yo : Yacc (length (fA y0)) y2 (rbase ry) (rpath ry) (md_of k)).
  { eapply (@Yacc_grows (length (fA y0)) (length (fA y0))); [rewrite <- Lb; apply y_acc|eapply grows_trans; [exact Gy|exact G3]| |lia].
    rewrite (g_fpos G3). exact (g_fpos Gy). }
  assert (Hy : In (mkH (fpos y2) (rbase ry) (rpath ry) k (V (vhid F2 v) 0) b (rborn ry) (length (fA y0))) (fH y2)).
  { unfold y2, s4_hold. cbn [fH with_H fpos]. apply in_app_iff. right. left. unfold nacc. rewrite Lb. reflexivity. }
  assert (Ny : nth_error (fA y2) (length (fA y0)) = Some (mkA (fpos y2) (rbase ry) (rpath ry) (md_of k))).
  { assert (Nw : nth_error (fA w0) (length (fA y0)) = Some (mkA (fpos yb) (rbase ry) (rpath ry) (md_of k))).
    { unfold w0, acc. cbn [fA with_A]. rewrite nth_error_app2 by lia. rewrite Lb, Nat.sub_diag. reflexivity. }
    assert (Fp : fpos y2 = fpos yb) by (rewrite (g_fpos G3), (g_fpos Gy); reflexivity). rewrite Fp.
    eapply grows_nth; [eapply grows_trans; [exact Gy|exact G3]|exact Nw]. }
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact G1]|exact (proj2 S1)]).
  assert (R2 : FR pos x1 F' F2) by (destruct Cs as [[-> _]| ->]; [exact R|apply FR_defy, R]).
  (* the instance *)
  set (xb := if bad then with_bad x1 else x1).
  assert (Sb : St (length (fA y0)) O pos AP xb y2).
  { unfold xb. destruct bad eqn:Bd; [|exact S2]. apply st_bad; [exact S2|]. apply (g_bad (grows_trans G0 (grows_trans Gy G3))).
    unfold yb. try rewrite Bd. reflexivity. }
  set (m0 := length (fA y0)).
  assert (S3 : St m0 O pos (AP ++ [m0]) (acc xb (rbase rx) (rpath rx) (md_of k)) y2).
  { eapply st_A; [exact Sb|unfold m0; lia|exact Ny|exact (rr_base RR)|rewrite Path; apply prefix_refl|apply mle_refl]. }
  set (x3 := acc xb (rbase rx) (rpath rx) (md_of k)) in *.
  assert (R3 : FR pos x3 F' F2).
  { assert (Fb : fpos x3 = fpos x1) by (unfold x3, xb; destruct bad; reflexivity). destruct R2; constructor; try assumption; rewrite Fb; assumption. }
  assert (S3' : St (S m0) O pos (AP ++ [m0]) x3 y2) by (split; [exact (proj1 S3)|eapply HM_le; [exact (proj2 S3)|lia]]).
  destruct (@st_define (S m0) O pos (AP ++ [m0]) x3 y2 F' F2 (rn v) S3' R3) as (AP' & F1 & x4 & Ex & S4 & R5 & E3 & E4 & C & Ap).
  { rewrite rn_mv. exact Df. }
  { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
    { pose proof (f_def R (rn v) (rn_valid v) Z) as W. rewrite rn_mv in W. exact W. }
    specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (S m0)); [exact Ya|exact G3|exact (g_fpos G3)|].
    unfold m0, w0, acc. cbn [fA with_A]. rewrite length_app. cbn [length]. lia. }
  (* the references on the way, and the copy of the content *)
  assert (S4' : St m0 O pos AP' x4 y2).
  { split; [exact (proj1 S4)|]. intros h j Ih Q.
    (* the references of [x4] are those made before this statement *)
    assert (Hh : fH x4 = fH x1).
    { assert (Z : forall F0 w u, fH (snd (s1_define F0 w u)) = fH w) by (intros; unfold s1_define; destruct (smem_ u (fdefd F0)); reflexivity).
      pose proof (Z F' x3 (rn v)) as Z'. rewrite Ex in Z'. cbn [snd] in Z'. rewrite Z'. unfold x3, xb. destruct bad; reflexivity. }
    rewrite Hh in Ih. destruct (i_H (proj1 S2) _ Ih) as (g0 & _ & _ & Q1 & _).
    assert (Lh : hown h < length AP) by (apply nth_error_Some; congruence).
    assert (Q2 : nth_error AP (hown h) = Some j).
    { assert (Pre : exists l, AP' = AP ++ l).
      { destruct Ap as [-> |(j0 & _ & ->)]; [exists [m0]; reflexivity|exists [m0; j0]; rewrite <- app_assoc; reflexivity]. }
      destruct Pre as (l & El). rewrite El, nth_error_app1 in Q by exact Lh. exact Q. }
    exact (proj2 S2 h j Ih Q2). }
  destruct (f_id R5) as [I1 I2].
  assert (Nv : forall d, nm (V (vhid F1 (rn v)) d) = V (vhid F2 v) d).
  { intro d. unfold vhid, FactMaps.nm, V. cbn [nh nd ng phi]. rewrite I1, I2, rn_mv. reflexivity. }
  set (x5 := with_E (s3_through (rthru rx) (V (vhid F1 (rn v)) 0)) x4).
  assert (S5 : St m0 O pos AP' x5 y2).
  { apply st_E; [exact S4'|]. intros a0 b0 Z. eapply img_dep; [apply img_through| |exact Z].
    rewrite (rr_thru RR), Nv. eapply incl_tran; [|exact (g_E (grows_trans (grows_E w2 _) (grows_trans (grows_E w3 _) (grows_H w3b _))))]. apply incl_appr, incl_refl. }
  set (x6 := with_E (s3_copy (behind (rpl p) (rcont rx)) [V (vhid F1 (rn v)) 1; V (vhid F1 (rn v)) 2; V (vhid F1 (rn v)) 2]) x5).
  assert (S6 : St m0 O pos AP' x6 y2).
  { apply st_E; [exact S5|]. intros a0 b0 Z. unfold w3, behind in *.
    replace (plain_op (rpl p)) with (plain_op p) in Z by (destruct p; reflexivity). destruct (plain_op p); [destruct Z|].
    eapply img_dep; [apply img_copy| |exact Z].
    rewrite map_view, (rr_cont RR). cbn [map]. rewrite !Nv. eapply incl_tran; [|exact (g_E (grows_trans (grows_E w3 _) (grows_H w3b _)))]. apply incl_appr, incl_refl. }
  set (x7 := with_E (at_static (rpl p) (vnodes F1 (rn v))) x6).
  assert (S6b : St m0 O pos AP' x7 y2).
  { apply st_E; [exact S6|]. intros a0 b0 Z. unfold w3b, at_static in *.
    replace (static_op (rpl p)) with (static_op p) in Z by (destruct p; reflexivity). destruct (static_op p); [|destruct Z].
    eapply img_dep; [apply img_copy| |exact Z].
    assert (Zs : map nm STAT = STAT) by reflexivity.
    assert (Zv : map nm (vnodes F1 (rn v)) = vnodes F2 v) by (unfold vnodes, nodes; cbn [map]; fold (V (vhid F1 (rn v)) 0) (V (vhid F1 (rn v)) 1) (V (vhid F1 (rn v)) 2); rewrite !Nv; reflexivity).
    rewrite Zs, Zv. eapply incl_tran; [|exact (g_E (grows_H w3b _))]. apply incl_appr, incl_refl. }
  assert (Own : nacc xb = length AP) by (unfold nacc; rewrite (st_len S2); unfold xb; destruct bad; reflexivity).
  assert (F4 : fpos x4 = fpos x1) by (rewrite E3; unfold x3, xb; destruct bad; reflexivity).
  assert (N4 : nth_error AP' (length AP) = Some m0 /\ (forall i1 k1, nth_error AP' i1 = Some k1 -> length AP < i1 -> m0 < k1)).
  { assert (Base : nth_error (AP ++ [m0]) (length AP) = Some m0) by (rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; reflexivity).
    assert (Bl : length (AP ++ [m0]) = S (length AP)) by (rewrite length_app; cbn; lia).
    destruct Ap as [-> |(j & Lj & ->)].
    - split; [exact Base|]. intros i1 k1 Ni Li. assert (i1 < length (AP ++ [m0])) by (apply nth_error_Some; congruence). lia.
    - split; [rewrite nth_error_app1; [exact Base|lia]|]. intros i1 k1 Ni Li.
      assert (Z : i1 < length ((AP ++ [m0]) ++ [j])) by (apply nth_error_Some; congruence). rewrite length_app in Z. cbn [length] in Z.
      assert (i1 = S (length AP)) by lia. subst i1. rewrite nth_error_app2 in Ni by lia. rewrite Bl, Nat.sub_diag in Ni. injection Ni as <-. lia. }
  destruct N4 as (N4 & N5).
  set (hx := mkH (fpos x7) (rbase rx) (rpath rx) k (V (vhid F1 (rn v)) 0) b (rborn rx) (nacc xb)).
  assert (S7 : St (S m0) O pos AP' (with_H hx x7) y2).
  { assert (S6' : St m0 O pos AP' x7 y2) by exact S6b.
    assert (Fx6 : fpos x7 = fpos x1) by (change (fpos x7) with (fpos x4); exact F4).
    eapply (@st_H m0 _ _ _ _ _ _ (mkH (fpos y2) (rbase ry) (rpath ry) k (V (vhid F2 v) 0) b (rborn ry) m0) m0 S6' (le_n _) Hy).
    - unfold hrel, hx. cbn [hpos hbase hpath htr hnode hblk hborn]. rewrite Nv, (rr_base RR), Path, (rr_born RR).
      repeat split; try reflexivity. rewrite Fx6. exact (pos_now S2).
    - unfold hx. cbn [hown]. rewrite Own. exact N4.
    - reflexivity.
    - unfold hx. cbn [hown]. rewrite Own. exact N5.
    - unfold hx. cbn [hpos]. lia.
    - unfold hx. cbn [hborn hpath]. intros bo so Z. destruct (rr_bound RR Z) as [B1 B2].
      split; [rewrite Fx6; exact B1|]. exact B2. }
  exists F1, (with_H hx x7), pos, AP', (S m0). split.
  { assert (Bx : (kx k && base_eqb (rbase rx) BStat) = bad).
    { unfold bad. rewrite <- (rr_base RR), base_static. reflexivity. }
    assert (Q : s_leaf dt cx (SRef (rn v) k (rpl p)) r' b F' x1 =
       let w := if kx k && base_eqb (rbase rx) BStat then with_bad x1 else x1 in
       let '(F3,w') := s1_define F' (acc w (rbase rx) (rpath rx) (md_of k)) (rn v) in
       (F3, s4_hold (with_E (at_static (rpl p) (vnodes F3 (rn v))) (with_E (s3_copy (behind (rpl p) (rcont rx)) [V (vhid F3 (rn v)) 1; V (vhid F3 (rn v)) 2; V (vhid F3 (rn v)) 2]) (with_E (s3_through (rthru rx) (V (vhid F3 (rn v)) 0)) w')))
               (rbase rx) (rpath rx) k (V (vhid F3 (rn v)) 0) b (rborn rx) (nacc w))).
    { destruct k; try congruence; reflexivity. }
    assert (Leaf : s_leaf dt cx (SRef (rn v) k (rpl p)) r' b F' x1 = (F1, with_H hx x7)).
    { rewrite Q. cbv zeta. rewrite Bx. change (if bad then with_bad x1 else x1) with xb. change (acc xb (rbase rx) (rpath rx) (md_of k)) with x3.
      rewrite Ex. reflexivity. }
    exact Leaf. }
  split; [exact S7|]. split; [|split; [destruct C as [-> | ->]; exact T'|]].
  - assert (F7 : fpos (with_H hx x7) = fpos x4) by reflexivity. destruct R5; constructor; try assumption.
  - cbn [fnblk with_H]. change (fnblk x7) with (fnblk x4). rewrite E4. unfold x3, xb. destruct bad; reflexivity. Qed.

(* ---------- the groups ---------- *)
Lemma map_fst_combine : forall (A B:Type) (a:list A) (b:list B), length a = length b -> map fst (combine a b) = a.
Proof. induction a as [|x a IH]; intros [|y b] E; try discriminate E; [reflexivity|]. cbn. rewrite IH; [reflexivity|]. injection E as E. exact E. Qed.
Lemma flat_single : forall (A:Type) (f:A -> nat) l, flat_map (fun a => [f a]) l = map f l.
Proof. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma not_yet : forall (A:Type) (f:A -> nat) l done a todo, l = done ++ a :: todo -> NoDup (map f l) -> ~ In (f a) (flat_map (fun a => [f a]) done).
Proof. intros A f l done a todo E N I. rewrite flat_single in I. rewrite E, map_app in N. cbn [map] in N. apply NoDup_remove_2 in N.
  apply N. apply in_app_iff. left. exact I. Qed.
Lemma l_ne : forall (A B:Type) (a:list A) (b:list B), a <> [] -> length a = length b -> combine a b <> [].
Proof. intros A B [|x a] [|y b] N E; try congruence; discriminate. Qed.
Lemma one_todo : forall (A:Type) (l done:list A) a todo v, l = done ++ a :: todo -> length l = length (vs v) -> length (vs v) <= 1 -> todo = [].
Proof. intros A l done a todo v E L K. rewrite E, length_app in L. cbn [length] in L. destruct todo; [reflexivity|cbn in L; lia]. Qed.

Lemma case_copy : forall v w, length (vs v) = length (vs w) -> (length (vs v) <= 1 \/ nodecay (vt w) (vt v)) ->
  (forall a b, In (a,b) (combine (vs v) (vs w)) -> pair_ok (vt' b) (vt' a) (vt w) (vt v)) ->
  let g := map (fun ab => SCopy (fst ab) (snd ab)) (combine (vs v) (vs w)) in done_ (SCopy v w) g.
Proof. intros v w Ln Nd Ty g. unfold g in *.
  apply (@group_data (nat*nat) (fun ab => SCopy (fst ab) (snd ab)) (combine (vs v) (vs w)) (SCopy v w) (fun ab => [fst ab])).
  - apply l_ne; [apply vs_ne|exact Ln].
  - intros a _. (split; [exact Logic.I|reflexivity]).
  - intros b F r r' y1 T Hr. cbn [s_leaf].
    set (md := if moves_ty (vtype F w) (vtype F v) then MV else MR).
    set (w0 := s9_moveread F y1 w (vtype F v)).
    assert (W0 : w0 = acc y1 (BVar (ffid F) w) [] md) by reflexivity.
    destruct (y_define F w0 v) as (F2 & w1 & E & Gy & Ya & Df & Cs). rewrite E.
    destruct (y_put F2 w1 w (vtype F2 v) (V (vhid F2 v) 0) b) as [Gp0 Yp].
    set (y2 := s3_put F2 w1 w (vtype F2 v) (V (vhid F2 v) 0) b) in *.
    assert (G0 : grows y1 w0) by (rewrite W0; apply grows_acc).
    assert (G1 : grows y1 y2) by (eapply grows_trans; [exact G0|]; eapply grows_trans; eassumption).
    assert (Fv : (forall u z, born_var F z u = born_var F2 z u) /\ ffid F = ffid F2 /\ (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\
                 typed F2 /\ (forall u, vtype F2 u = vtype F u)).
    { destruct Cs as [[-> _]| ->].
      - split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. split; [exact T|reflexivity].
      - split; [reflexivity|]. split; [reflexivity|]. split; [intros; apply FR_defy; assumption|]. split; [exact T|reflexivity]. }
    destruct Fv as (BV & FI & FRk & T2 & VT).
    exists F2, y2. split; [reflexivity|]. split; [exact T2|]. split; [exact G1|]. split; [exact BV|]. split; [exact FI|]. split; [exact FRk|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1. destruct a as [a c]. cbn [fst snd].
    assert (Iac : In (a,c) (combine (vs v) (vs w))) by (rewrite El; apply in_app_iff; right; left; reflexivity).
    pose proof (Ty a c Iac) as Pk.
    assert (Iav : In a (vs v)) by exact (in_combine_l _ _ _ _ Iac). assert (Icw : In c (vs w)) by exact (in_combine_r _ _ _ _ Iac).
    destruct (in_valid _ _ Iav) as [Va Ma]. destruct (in_valid _ _ Icw) as [Vc Mc].
    destruct (f_id R2) as [I' I2]. assert (I : ffid F = 0) by congruence.
    pose proof (st_pos S1) as [PX P0].
    assert (I2' : ffid F2 = 0) by exact I2.
    assert (Yr : Yacc (length (fA y0)) y2 (BVar 0 (mv c)) [] (if moves_ty (vtype F2 (mv c)) (vtype F v) then MV else MR)).
    { rewrite Mc, (VT w). fold md.
      eapply (@Yacc_grows (length (fA y0)) (length (fA y0)) w0 y2); [rewrite W0, I, <- L; apply y_acc|eapply grows_trans; [exact Gy|exact Gp0]| |lia].
      rewrite (g_fpos Gp0), (g_fpos Gy). reflexivity. }
    cbn [s_leaf].
    destruct (@st_moveread (length (fA y0)) O pos AP x1 y2 F' F2 c (vtype F' a) (vtype F v) S1 R2) as (AP1 & S3 & R3); try assumption.
    { rewrite (@vtype_t' F' a T'), (@vtype_t F v T), Mc. exact (proj1 Pk). }
    set (x3 := s9_moveread F' x1 c (vtype F' a)) in *.
    assert (Da : smem_ (mv a) (fdefd F2) = true) by (rewrite Ma; exact Df).
    destruct (@st_define (length (fA y0)) O pos AP1 x3 y2 F' F2 a S3 R3 Da) as (AP2 & F1 & x4 & Ex & S4 & R4 & E1 & E2 & Cd & _).
    { intro Z. rewrite Ma. assert (Q : smem_ v (fdefd F) = true).
      { destruct (Gd a Va Z) as [Q|Q]; [rewrite Ma in Q; exact Q|]. exfalso.
        refine (@not_yet _ fst _ _ _ _ El _ Q). rewrite map_fst_combine by exact Ln. apply vs_nodup. }
      specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (length (fA y0))); [exact Ya|exact Gp0|exact (g_fpos Gp0)|].
      rewrite W0. cbn [fA acc with_A]. rewrite length_app. lia. }
    rewrite Ex.
    assert (T1 : typed' F1) by (destruct Cd as [-> | ->]; exact T').
    assert (Vx : vtype F1 a = vtype F' a) by (destruct Cd as [-> | ->]; reflexivity).
    destruct (f_id R4) as [I1 _].
    assert (Pk' : pair_ok (vt' c) (vtype F1 a) (vt (mv c)) (vtype F2 v)) by (rewrite Vx, (@vtype_t' F' a T'), (VT v), (@vtype_t F v T), Mc; exact Pk).
    destruct (@st_put (length (fA y0)) O pos AP2 x4 y2 F1 F2 c (vtype F1 a) (vtype F2 v) (V (vhid F1 a) 0) b S4 R4 T2 T1 Vc Pk') as (AP' & m' & (Lm & Nm) & S5 & R5 & E3 & E4).
    { assert (Q : nm (V (vhid F1 a) 0) = V (vhid F2 v) 0) by (unfold vhid, FactMaps.nm, V; cbn [nh nd ng phi]; rewrite I1, I2', Ma; reflexivity).
      rewrite Q, Mc. eapply Yput_grows; [exact Yp|apply grows_refl|reflexivity|].
      destruct (g_A Gy) as [la Ela]. rewrite Ela, W0. cbn [fA acc with_A]. rewrite !length_app. lia. }
    exists F1, (s3_put F1 x4 c (vtype F1 a) (V (vhid F1 a) 0) b), pos, AP', m'.
    split; [reflexivity|]. split; [exact S5|]. split; [exact R5|]. split.
    { intros u Vu Z. assert (Q : smem_ u (fdefd F') = true \/ u = a).
      { destruct Cd as [-> | ->]; [left; exact Z|]. cbn [fr_def fdefd] in Z. unfold smem_ in Z |- *. cbn [existsb] in Z.
        apply orb_true_iff in Z as [Z|Z]; [right; apply Nat.eqb_eq; exact Z|left; exact Z]. }
      destruct Q as [Q| ->].
      - destruct (Gd u Vu Q) as [Q1|Q1]; [left; exact Q1|right]. rewrite flat_map_app. apply in_app_iff. left. exact Q1.
      - right. rewrite flat_map_app. apply in_app_iff. right. left. reflexivity. }
    split; [exact T1|]. split; [rewrite E3; exact E1|]. split; [rewrite E4; exact E2|].
    intro Ne. apply Nm. rewrite Mc. destruct Nd as [Nd|Nd].
    + exfalso. apply Ne. apply (@one_todo _ (combine (vs v) (vs w)) done (a,c) todo v El); [|exact Nd].
      rewrite length_combine. rewrite <- Ln. apply Nat.min_id.
    + rewrite (VT v). rewrite (@vtype_t F v T). exact Nd. Qed.

Lemma case_kill : forall w, ~ ob w -> (forall x, In x (vs w) -> ~ ob x) -> done_ (SKill w) (map SKill (vs w)).
Proof. intros w Nw Nx. apply (@group_data0 nat SKill (vs w) (SKill w) (fun _ => [])).
  - apply vs_ne.
  - intros a _. (split; [exact Logic.I|reflexivity]).
  - intros b F r r' y1 T Of Hr. exists F, y1. split.
    { cbn [s_leaf]. unfold end_obj. destruct (alook_ (fobj F) w) eqn:E; [|reflexivity]. exfalso. apply Nw, Of. rewrite E. discriminate. } split; [exact T|]. split; [apply grows_refl|].
    split; [reflexivity|]. split; [reflexivity|]. split; [auto|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1.
    exists F', x1, pos, AP, (length (fA y0)). split.
    { cbn [s_leaf]. unfold end_obj. destruct (alook_ (fobj F') a) eqn:E; [|reflexivity]. exfalso. apply (Nx a); [rewrite El; apply in_app_iff; right; left; reflexivity|]. apply (f_ob R2). rewrite E. discriminate. }
    split; [exact S1|]. split; [exact R2|]. split.
    { intros u Vu Z. destruct (Gd u Vu Z) as [Q|Q]; [left; exact Q|right].
      assert (E0 : forall l:list nat, flat_map (fun _ : nat => @nil nat) l = []) by (induction l; auto). rewrite E0 in Q. destruct Q. }
    split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

(** the end of an object *)
Lemma case_kill_o : forall w, done_ (SKill w) [SKill w].
Proof. intros w. apply single_case0; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' _ L Hr.
  cbn [s_leaf]. unfold end_obj. pose proof (f_obj R w) as Ew. destruct (f_id R) as [I' I].
  do 2 eexists. split; [reflexivity|]. split; [exact T|]. exists F'.
  destruct (alook_ (fobj F') w) as [[bo so]|] eqn:E'; cbn [option_map] in Ew; rewrite Ew.
  2:{ eexists. exists pos, AP, (length (fA y0)). split; [reflexivity|]. split; [exact S1|]. split; [exact R|]. split; [exact T'|reflexivity]. }
  unfold pe. cbn [fst snd]. destruct (Nat.eqb bo b).
  2:{ eexists. exists pos, AP, (length (fA y0)). split; [reflexivity|]. split; [|split; [destruct R; constructor; assumption|split; [exact T'|reflexivity]]].
      apply st_bad; [|reflexivity]. split; [eapply inv_grows; [exact (proj1 S1)|apply grows_bad]|exact (proj2 S1)]. }
  cbv zeta. rewrite I', I.
  assert (Ow : ob w) by (apply (f_ob R); rewrite E'; discriminate).
  assert (Nm : existsb (fun s => names s w) r' = true -> existsb (fun s => names s w) r = true) by (destruct Hr as (n1 & k1 & X); exact (proj2 (xl_objs X Ow))).
  destruct (f_objb R w E') as [Bs _].
  set (ya := acc y1 (BObj 0 w) [] MV). set (xa := acc x1 (BObj 0 w) [] MV).
  set (cy0 := mkC (HObj 0 w) (bs (blook ya b)) (inr (Some (fpos ya))) (Some (pos so))). set (cx0 := mkC (HObj 0 w) (bs (blook xa b)) (inr (Some (fpos xa))) (Some so)).
  assert (S2 : St (length (fA y0)) O pos AP x1 (with_C cy0 ya)) by (split; [eapply inv_grows; [exact (proj1 S1)|eapply grows_trans; [apply grows_acc|apply grows_C]]|exact (proj2 S1)]).
  assert (Ya : Yacc (length (fA y0)) (with_C cy0 ya) (BObj 0 w) [] MV).
  { eapply (@Yacc_grows (length (fA y0)) (length (fA y0))); [|apply grows_C|reflexivity|lia]. rewrite <- L. apply y_acc. }
  destruct (@st_acc (length (fA y0)) O pos AP x1 (with_C cy0 ya) (BObj 0 w) [] MV (BObj 0 w) [] MV S2 Ya eq_refl eq_refl (mle_refl MV)) as (AP' & S3). fold xa in S3.
  pose proof (inv_here (proj1 S1)) as PX.
  assert (S4 : St (length (fA y0)) O pos AP' (with_C cx0 xa) (with_C cy0 ya)).
  { apply st_C; [exact S3| | | |].
    - unfold mapC, cx0, cy0. cbn [chid clo chi_blk cseq mchi option_map fC with_C phi]. apply in_app_iff. right. left.
      change (fpos ya) with (fpos y1). change (fpos xa) with (fpos x1). change (blook ya b) with (blook y1 b). change (blook xa b) with (blook x1 b).
      rewrite PX, (i_blk (proj1 S1) b). reflexivity.
    - cbn. change (blook xa b) with (blook x1 b). destruct (b_B (i_bnd (proj1 S1)) b). lia.
    - cbn. exact Bs.
    - cbn. intros e Q. injection Q as <-. cbn. lia. }
  pose proof (inv_way (Ends 0 w (fpos x1)) (proj1 S4) Logic.I) as V5. cbn [rway] in V5. rewrite PX in V5.
  eexists. exists pos, AP', (length (fA y0)). split; [reflexivity|]. split; [|split; [|split; [exact T'|destruct (existsb _ r'); reflexivity]]].
  - assert (S6 : forall Y, grows (with_alt (Ends 0 w (fpos y1)) (with_C cy0 ya)) Y -> St (length (fA y0)) O pos AP' (with_alt (Ends 0 w (fpos x1)) (with_C cx0 xa)) Y)
      by (intros Y G; split; [eapply inv_grows; [exact V5|exact G]|exact (proj2 S4)]).
    destruct (existsb (fun s => names s w) r') eqn:Q; [rewrite (Nm eq_refl); apply st_bad; [apply S6, grows_bad|reflexivity]|].
    destruct (existsb (fun s => names s w) r); apply S6; [apply grows_bad|apply grows_refl].
  - apply (@FR_le _ _ _ _ pos x1); [exact R|destruct (existsb _ r'); apply le_n]. Qed.

(* ---------- accesses through [%] ---------- *)
Lemma case_rput : forall r q w qs, length qs = length (vs w) -> (forall x, In x (vs w) -> excl_ty (vt' x) = true -> excl_ty (vt w) = true) ->
  let g := map (fun xq => SRPut (rn r) (snd xq) (fst xq)) (combine (vs w) qs) in done_ (SRPut r q w) g.
Proof. intros r q w qs Ln Ex0 g. subst g. apply (@group_data _ (fun xq : nat * list nat => SRPut (rn r) (snd xq) (fst xq)) (combine (vs w) qs) (SRPut r q w) (fun _ => [])).
  - apply l_ne; [apply vs_ne|symmetry; exact Ln].
  - intros a _. (split; [exact Logic.I|reflexivity]).
  - intros b F r0 r' y1 T Hr. cbn [s_leaf]. set (d := vtype F w). set (w1 := s9_moveread F y1 w d).
    exists F, w1. split; [reflexivity|]. split; [exact T|]. assert (G1 : grows y1 w1) by apply grows_acc. split; [exact G1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [auto|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1. destruct a as [a qa]. cbn [fst snd s_leaf].
    assert (Iav : In a (vs w)).
    { assert (Ip : In (a,qa) (combine (vs w) qs)) by (rewrite El; apply in_app_iff; right; left; reflexivity). exact (in_combine_l _ _ _ _ Ip). }
    destruct (in_valid _ _ Iav) as [Va Ma].
    assert (Ea : excl_ty (vtype F' a) = true -> excl_ty (vtype F w) = true) by (rewrite (@vtype_t' F' a T'), (@vtype_t F w T); exact (Ex0 a Iav)).
    destruct (f_id R2) as [I' I].
    assert (Ym : Yacc (length (fA y0)) w1 (BVar 0 (mv a)) [] (if moves_ty (vtype F (mv a)) (vtype F w) then MV else MR)).
    { rewrite Ma, <- L. unfold w1, d, s9_moveread. rewrite I. apply y_acc. }
    destruct (@st_moveread (length (fA y0)) O pos AP x1 w1 F' F a (vtype F' a) (vtype F w) S1 R2) as (AP1 & S3 & R3); try assumption.
    { rewrite Ma, <- (@vtype_t F w T), <- (@vtype_t' F' a T'), !moves_self. exact Ea. }
    exists F', (s9_moveread F' x1 a (vtype F' a)), pos, AP1, (length (fA y0)). split; [reflexivity|]. split; [exact S3|]. split; [exact R3|]. split.
    { intros u Vu Z. destruct (Gd u Vu Z) as [Q|Q]; [left; exact Q|right].
      assert (E0 : forall l:list (nat*list nat), flat_map (fun _ => @nil nat) l = []) by (induction l; auto). rewrite E0 in Q. destruct Q. }
    split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.

Lemma case_rtake : forall v k r q kqs, length kqs = length (vs v) ->
  let g := map (fun xq => SRTake (fst xq) (fst (snd xq)) (rn r) (snd (snd xq))) (combine (vs v) kqs) in done_ (SRTake v k r q) g.
Proof. intros v k r q kqs Ln g. subst g.
  apply (@group_data _ (fun xq : nat * (kd * list nat) => SRTake (fst xq) (fst (snd xq)) (rn r) (snd (snd xq))) (combine (vs v) kqs) (SRTake v k r q) (fun a => [fst a])).
  - apply l_ne; [apply vs_ne|symmetry; exact Ln].
  - intros a _. (split; [exact Logic.I|reflexivity]).
  - intros b F r0 r' y1 T Hr. cbn [s_leaf].
    destruct (y_define F y1 v) as (F2 & w2 & E & Gy & Ya & Df & Cs). rewrite E.
    assert (Fv : (forall u z, born_var F z u = born_var F2 z u) /\ ffid F = ffid F2 /\ (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\ typed F2).
    { destruct Cs as [[-> _]| ->].
      - split; [reflexivity|]. split; [reflexivity|]. split; [auto|exact T].
      - split; [reflexivity|]. split; [reflexivity|]. split; [intros; apply FR_defy; assumption|exact T]. }
    destruct Fv as (BV & FI & FRk & T2).
    exists F2, w2. split; [reflexivity|]. split; [exact T2|]. split; [exact Gy|]. split; [exact BV|]. split; [exact FI|]. split; [exact FRk|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1. destruct a as [a [ka qa]]. cbn [fst snd s_leaf].
    assert (Iav : In a (vs v)).
    { assert (Ip : In (a,(ka,qa)) (combine (vs v) kqs)) by (rewrite El; apply in_app_iff; right; left; reflexivity). exact (in_combine_l _ _ _ _ Ip). }
    destruct (in_valid _ _ Iav) as [Va Ma].
    destruct (f_id R2) as [I' I2]. assert (I : ffid F = 0) by congruence.
    assert (Da : smem_ (mv a) (fdefd F2) = true) by (rewrite Ma; exact Df).
    destruct (@st_define (length (fA y0)) O pos AP x1 w2 F' F2 a S1 R2 Da) as (AP2 & F1 & x4 & Ex & S4 & R4 & E1 & E2 & Cd & Ap).
    { intro Z. rewrite Ma. assert (Q : smem_ v (fdefd F) = true).
      { destruct (Gd a Va Z) as [Q|Q]; [rewrite Ma in Q; exact Q|]. exfalso.
        assert (N : NoDup (flat_map (fun a : nat * (kd * list nat) => [fst a]) (combine (vs v) kqs))).
        { assert (Z2 : forall c:list (nat*(kd*list nat)), flat_map (fun a => [fst a]) c = map fst c) by (induction c as [|z c IH]; [reflexivity|]; cbn; rewrite IH; reflexivity).
          rewrite Z2, map_fst_combine by (symmetry; exact Ln). apply vs_nodup. }
        rewrite El, flat_map_app in N. cbn [flat_map app fst] in N. apply NoDup_remove_2 in N. apply N. apply in_app_iff. left. exact Q. }
      specialize (Ya Q). rewrite I, L in Ya. exact Ya. }
    exists F1, x4, pos, AP2, (length (fA y0)). split; [exact Ex|]. split; [exact S4|]. split; [exact R4|]. split.
    { intros u Vu Z. assert (Q : smem_ u (fdefd F') = true \/ u = a).
      { destruct Cd as [-> | ->]; [left; exact Z|]. cbn [fr_def fdefd] in Z. unfold smem_ in Z |- *. cbn [existsb] in Z.
        apply orb_true_iff in Z as [Z|Z]; [right; apply Nat.eqb_eq; exact Z|left; exact Z]. }
      rewrite flat_map_app. destruct Q as [Q| ->].
      - destruct (Gd u Vu Q) as [Q1|Q1]; [left; exact Q1|right]. apply in_app_iff. left. exact Q1.
      - right. apply in_app_iff. right. left. reflexivity. }
    split; [destruct Cd as [-> | ->]; exact T'|]. split; [exact E1|]. split; [exact E2|reflexivity]. Qed.

(** a reference-free value stored through [%]: the generic body reads its variable, the instance moves bytes only *)
Lemma case_put_data : forall r q q' w, done_ (SRPut r q w) [SRSet (rn r) q'].
Proof. intros r q q' w. apply (@group_data unit (fun _ => SRSet (rn r) q') [tt] (SRPut r q w) (fun _ => [])).
  - discriminate.
  - intros a _. (split; [exact Logic.I|reflexivity]).
  - intros b F r0 r' y1 T Hr. cbn [s_leaf]. set (d := vtype F w).
    exists F, (s9_moveread F y1 w d). split; [reflexivity|]. split; [exact T|]. assert (G1 : grows y1 (s9_moveread F y1 w d)) by apply grows_acc. split; [exact G1|].
    split; [reflexivity|]. split; [reflexivity|]. split; [auto|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1. cbn [s_leaf].
    exists F', x1, pos, AP, (length (fA y0)). split; [reflexivity|]. split; [exact S1|]. split; [exact R2|]. split.
    { intros u Vu Z. destruct (Gd u Vu Z) as [Q|Q]; [left; exact Q|right].
      assert (E0 : forall l:list unit, flat_map (fun _ => @nil nat) l = []) by (induction l; auto). rewrite E0 in Q. destruct Q. }
    split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|]. reflexivity. Qed.
(** ... loaded through [%]: the generic body defines a variable, so does the instance *)
Lemma case_take_data : forall v k r q q' c, single v -> done_ (SRTake v k r q) [SRSet (rn r) q'; SRaw (rn v) c].
Proof. intros v k r q q' c Sv.
  apply (@group_data bool (fun b : bool => if b then SRaw (rn v) c else SRSet (rn r) q') [false;true] (SRTake v k r q) (fun b : bool => if b then [rn v] else [])).
  - discriminate.
  - intros [|] _; (split; [exact Logic.I|reflexivity]).
  - intros b F r0 r' y1 T Hr. cbn [s_leaf].
    destruct (y_define F y1 v) as (F2 & w2 & E & Gy & Ya & Df & Cs). rewrite E.
    assert (Fv : (forall u z, born_var F z u = born_var F2 z u) /\ ffid F = ffid F2 /\ (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\ typed F2).
    { destruct Cs as [[-> _]| ->].
      - split; [reflexivity|]. split; [reflexivity|]. split; [auto|exact T].
      - split; [reflexivity|]. split; [reflexivity|]. split; [intros; apply FR_defy; assumption|exact T]. }
    destruct Fv as (BV & FI & FRk & T2).
    exists F2, w2. split; [reflexivity|]. split; [exact T2|]. split; [exact Gy|]. split; [exact BV|]. split; [exact FI|]. split; [exact FRk|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1.
    destruct done as [|a0 [|a1 done]].
    + injection El as <- <-. cbn [s_leaf].
      exists F', x1, pos, AP, (length (fA y0)). split; [reflexivity|]. split; [exact S1|]. split; [exact R2|]. split.
      { intros u Vu Z. destruct (Gd u Vu Z) as [Q|[]]; left; exact Q. }
      split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|]. reflexivity.
    + injection El as <- <- <-. cbn [s_leaf].
      destruct (f_id R2) as [I' I2]. assert (I : ffid F = 0) by congruence.
      assert (Da : smem_ (mv (rn v)) (fdefd F2) = true) by (rewrite rn_mv; exact Df).
      destruct (@st_define (length (fA y0)) O pos AP x1 w2 F' F2 (rn v) S1 R2 Da) as (AP2 & F1 & x4 & Ex & S4 & R4 & E1 & E2 & Cd & Ap).
      { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
        { destruct (Gd (rn v) (rn_valid v) Z) as [Q|[]]. rewrite rn_mv in Q. exact Q. }
        specialize (Ya Q). rewrite I, L in Ya. exact Ya. }
      exists F1, x4, pos, AP2, (length (fA y0)). split; [exact Ex|]. split; [exact S4|]. split; [exact R4|]. split.
      { intros u Vu Z. assert (Q : smem_ u (fdefd F') = true \/ u = rn v).
        { destruct Cd as [-> | ->]; [left; exact Z|]. cbn [fr_def fdefd] in Z. unfold smem_ in Z |- *. cbn [existsb] in Z.
          apply orb_true_iff in Z as [Z|Z]; [right; apply Nat.eqb_eq; exact Z|left; exact Z]. }
        cbn [flat_map app]. destruct Q as [Q| ->].
        - destruct (Gd u Vu Q) as [Q1|[]]. left. exact Q1.
        - right. left. reflexivity. }
      split; [destruct Cd as [-> | ->]; exact T'|]. split; [exact E1|]. split; [exact E2|reflexivity].
    + exfalso. apply (f_equal (@length _)) in El. cbn in El. rewrite length_app in El. cbn in El. lia. Qed.

(* ---------- a datum in its cell ---------- *)
Lemma case_store_data : forall p w m, singp p -> m = SSetk (rpl p) \/ m = SAcc AW (rpl p) -> done_ (SStore p w) [m].
Proof. intros p w m Sg Hm. apply single_case; [destruct Hm as [-> | ->]; (split; [exact Logic.I|reflexivity])|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  cbn [s_leaf]. set (t := place_ty (fty F) p). set (w0 := s9_moveread F y1 w t). set (ry := s4_resolve F w0 p).
  set (w1 := acc w0 (rbase ry) (rpath ry) MW). set (y2 := s3_put F w1 w t (rcont ry) b).
  destruct (y_put F w1 w t (rcont ry) b) as [Gp0 _]. fold y2 in Gp0.
  assert (G0 : grows y1 w0) by apply grows_acc. assert (G01 : grows w0 w1) by apply grows_acc.
  assert (G1 : grows y1 y2) by (eapply grows_trans; [exact G0|]; eapply grows_trans; eassumption).
  exists F, y2. split; [reflexivity|]. split; [exact T|]. split; [exact G1|].
  assert (S2 : St (length (fA y0)) O pos AP x1 y2) by (split; [eapply inv_grows; [exact (proj1 S1)|exact G1]|exact (proj2 S1)]).
  pose proof (st_pos S1) as [PX P0].
  assert (Yst : Yacc (length (fA y0)) y2 (rbase ry) (rpath ry) MW).
  { eapply (@Yacc_grows (length (fA w0)) (length (fA y0)) w1 y2); [apply y_acc|exact Gp0|exact (g_fpos Gp0)|].
    unfold w0, s9_moveread. cbn [fA acc with_A]. rewrite length_app. lia. }
  set (rx := s4_resolve F' x1 (rpl p)).
  assert (RR : rrel pos x1 [] rx (s4_resolve F w0 p)) by (apply resolve_rel; assumption).
  change (s4_resolve F w0 p) with ry in RR.
  assert (Pf : is_prefix (rpath ry) (rpath rx) = true) by (rewrite (rr_path RR); apply is_prefix_app).
  destruct (@st_acc (length (fA y0)) O pos AP x1 y2 (rbase rx) (rpath rx) MW _ _ MW S2 Yst (rr_base RR) Pf (@mle_refl _)) as (AP1 & S3).
  exists F', (acc x1 (rbase rx) (rpath rx) MW), pos, AP1, (length (fA y0)).
  split. { destruct Hm as [-> | ->]; reflexivity. }
  split; [exact S3|]. split; [destruct R; constructor; assumption|]. split; [exact T'|reflexivity]. Qed.
Lemma case_load_data : forall v p m m' c, singp p -> single v -> m = SRead (rpl p) \/ m = SAcc AR (rpl p) -> m' = SRaw (rn v) c -> done_ (SLoad v p) [m; m'].
Proof. intros v p m m' c Sg Sv Hm Hm'.
  apply (@group_data bool (fun b : bool => if b then m' else m) [false;true] (SLoad v p) (fun b : bool => if b then [rn v] else [])).
  - discriminate.
  - intros [|] _; [subst m'; (split; [exact Logic.I|reflexivity])|destruct Hm as [-> | ->]; (split; [exact Logic.I|reflexivity])].
  - intros b F r r' y1 T Hr. cbn [s_leaf].
    set (ry := s4_resolve F y1 p). set (t := place_ty (fty F) p). set (dv := vtype F v). set (decay := decays_ty t dv).
    set (dk := match dv with Some (TRef k _) => k | _ => KS end).
    set (yb := if excl_ty t && base_eqb (rbase ry) BStat then with_bad y1 else y1).
    set (md := if moves_ty t dv then MV else MR). set (w1 := acc yb (rbase ry) (rpath ry) md).
    destruct (y_define F w1 v) as (F2 & w2 & E & Gy & Ya & Df & Cs). rewrite E.
    set (w3 := with_E (of_value dv (s3_copy (view (rcont ry)) (vnodes F2 v))) w2).
    set (w4 := with_E (s3_through (rthru ry) (V (vhid F2 v) 0)) w3).
    set (y2 := if decay then s4_hold (acc w4 (rbase ry) (rpath ry ++ [star]) (md_of dk)) (rbase ry) (rpath ry ++ [star]) dk (V (vhid F2 v) 0) b (rborn ry) (nacc w4) else w3).
    assert (Gb : grows y1 yb) by (unfold yb; destruct (excl_ty t && _); [apply grows_bad|apply grows_refl]).
    assert (G1w : grows yb w1) by apply grows_acc.
    assert (G23 : grows w2 y2).
    { unfold y2. destruct decay; [|apply grows_E]. unfold s4_hold. eapply grows_trans; [apply grows_E|]. eapply grows_trans; [apply grows_E|]. eapply grows_trans; [apply grows_acc|apply grows_H]. }
    assert (Fv : (forall u z, born_var F z u = born_var F2 z u) /\ ffid F = ffid F2 /\ (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\ typed F2).
    { destruct Cs as [[-> _]| ->].
      - split; [reflexivity|]. split; [reflexivity|]. split; [auto|exact T].
      - split; [reflexivity|]. split; [reflexivity|]. split; [intros; apply FR_defy; assumption|exact T]. }
    destruct Fv as (BV & FI & FRk & T2).
    exists F2, y2. split; [unfold y2; destruct decay; reflexivity|]. split; [exact T2|].
    split; [eapply grows_trans; [exact Gb|]; eapply grows_trans; [exact G1w|]; eapply grows_trans; [exact Gy|exact G23]|].
    split; [exact BV|]. split; [exact FI|]. split; [exact FRk|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1.
    assert (Fb : length (fA yb) = length (fA y0)) by (unfold yb; destruct (excl_ty t && _); exact L).
    destruct (f_id R2) as [I' I2]. assert (I : ffid F = 0) by congruence.
    destruct done as [|a0 [|a1 done]].
    + injection El as <- <-. pose proof (st_pos S1) as [PX P0].
      set (rx := s4_resolve F' x1 (rpl p)).
      assert (RR : rrel pos x1 [] rx (s4_resolve F2 y1 p)) by (apply resolve_rel; assumption).
      assert (Ry : s4_resolve F2 y1 p = ry).
      { unfold ry. apply resolve_same; [congruence|intros; symmetry; apply BV|destruct Cs as [[-> _]| ->]; reflexivity]. }
      rewrite Ry in RR.
      assert (Yr : Yacc (length (fA y0)) y2 (rbase ry) (rpath ry) md).
      { eapply (@Yacc_grows (length (fA yb)) (length (fA y0)) w1 y2); [apply y_acc|eapply grows_trans; [exact Gy|exact G23]|rewrite (g_fpos G23), (g_fpos Gy); reflexivity|lia]. }
      assert (Pf : is_prefix (rpath ry) (rpath rx) = true) by (rewrite (rr_path RR); apply is_prefix_app).
      assert (Ml : mle MR md) by (unfold md; destruct (moves_ty t dv); intros z Z; [destruct z; try discriminate Z; exact Z|exact Z]).
      destruct (@st_acc (length (fA y0)) O pos AP x1 y2 (rbase rx) (rpath rx) MR _ _ md S1 Yr (rr_base RR) Pf Ml) as (AP1 & S3).
      exists F', (acc x1 (rbase rx) (rpath rx) MR), pos, AP1, (length (fA y0)).
      split; [destruct Hm as [-> | ->]; reflexivity|]. split; [exact S3|]. split; [destruct R2; constructor; assumption|]. split.
      { intros u Vu Z. destruct (Gd u Vu Z) as [Q|[]]; left; exact Q. }
      split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|]. reflexivity.
    + injection El as <- <- <-. subst m'. cbn [s_leaf].
      assert (Da : smem_ (mv (rn v)) (fdefd F2) = true) by (rewrite rn_mv; exact Df).
      destruct (@st_define (length (fA y0)) O pos AP x1 y2 F' F2 (rn v) S1 R2 Da) as (AP2 & F1 & x4 & Ex & S4 & R4 & E1 & E2 & Cd & Ap).
      { intro Z. rewrite rn_mv. assert (Q : smem_ v (fdefd F) = true).
        { destruct (Gd (rn v) (rn_valid v) Z) as [Q|[]]. rewrite rn_mv in Q. exact Q. }
        specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (length (fA y0)) w2 y2); [exact Ya|exact G23|rewrite (g_fpos G23); reflexivity|].
        unfold w1. cbn [fA acc with_A]. rewrite length_app. lia. }
      exists F1, x4, pos, AP2, (length (fA y0)). split; [exact Ex|]. split; [exact S4|]. split; [exact R4|]. split.
      { intros u Vu Z. assert (Q : smem_ u (fdefd F') = true \/ u = rn v).
        { destruct Cd as [-> | ->]; [left; exact Z|]. cbn [fr_def fdefd] in Z. unfold smem_ in Z |- *. cbn [existsb] in Z.
          apply orb_true_iff in Z as [Z|Z]; [right; apply Nat.eqb_eq; exact Z|left; exact Z]. }
        cbn [flat_map app]. destruct Q as [Q| ->].
        - destruct (Gd u Vu Q) as [Q1|[]]. left. exact Q1.
        - right. left. reflexivity. }
      split; [destruct Cd as [-> | ->]; exact T'|]. split; [exact E1|]. split; [exact E2|reflexivity].
    + exfalso. apply (f_equal (@length _)) in El. cbn in El. rewrite length_app in El. cbn in El. lia. Qed.

(* ---------- loads ---------- *)
Lemma case_load : forall v p sfx pre, length sfx = length (vs v) -> singp p ->
  (nodecay (place_ty ti p) (vt v) \/ (length (vs v) <= 1 /\ forall s, In s sfx -> s = [])) ->
  (pre = [] \/ exists m, pre = [SAcc m (rpl p)] /\ (moves_ty (place_ty ti p) (vt v) = true \/ m = AR /\ nodecay (place_ty ti p) (vt v))) ->
  (forall x s, In (x,s) (combine (vs v) sfx) -> pair_ok (place_ty ti' (ext (rpl p) s)) (vt' x) (place_ty ti p) (vt v) /\
        (excl_ty (place_ty ti' (ext (rpl p) s)) = true -> excl_ty (place_ty ti p) = true)) ->
  let g := pre ++ map (fun xs => SLoad (fst xs) (ext (rpl p) (snd xs))) (combine (vs v) sfx) in done_ (SLoad v p) g.
Proof. intros v p sfx pre Ln Sg Nd Pre Ty g.
  set (mem := fun a : Syntax.amode + (nat*fpath) => match a with inl m => SAcc m (rpl p) | inr xs => SLoad (fst xs) (ext (rpl p) (snd xs)) end).
  set (pl := match pre with [SAcc m _] => [@inl Syntax.amode (nat*fpath) m] | _ => [] end).
  set (l := pl ++ map inr (combine (vs v) sfx)).
  assert (Eg : g = map mem l).
  { unfold g, l, pl. rewrite map_app, map_map. apply (f_equal2 (@app stmt)); [|apply map_ext; reflexivity]. destruct Pre as [-> |(m & -> & _)]; reflexivity. }
  rewrite Eg.
  apply (@group_data _ mem l (SLoad v p) (fun a => match a with inl _ => [] | inr xs => [fst xs] end)).
  - unfold l. intro Z. apply app_eq_nil in Z as [_ Z]. apply map_eq_nil in Z. revert Z. apply l_ne; [apply vs_ne|symmetry; exact Ln].
  - intros [m|xs] _; (split; [exact Logic.I|reflexivity]).
  - intros b F r r' y1 T Hr. cbn [s_leaf].
    set (ry := s4_resolve F y1 p). set (t := place_ty (fty F) p). set (dv := vtype F v).
    set (decay := decays_ty t dv).
    set (dk := match dv with Some (TRef k _) => k | _ => KS end).
    set (bad := excl_ty t && base_eqb (rbase ry) BStat).
    set (yb := if bad then with_bad y1 else y1).
    set (md := if moves_ty t dv then MV else MR).
    set (w1 := acc yb (rbase ry) (rpath ry) md).
    destruct (y_define F w1 v) as (F2 & w2 & E & Gy & Ya & Df & Cs). rewrite E.
    set (w3 := with_E (of_value dv (s3_copy (view (rcont ry)) (vnodes F2 v))) w2).
    set (w4 := with_E (s3_through (rthru ry) (V (vhid F2 v) 0)) w3).
    set (dacc := acc w4 (rbase ry) (rpath ry ++ [star]) (md_of dk)).
    set (y2 := if decay then s4_hold dacc (rbase ry) (rpath ry ++ [star]) dk (V (vhid F2 v) 0) b (rborn ry) (nacc w4) else w3).
    assert (Fv : (forall u z, born_var F z u = born_var F2 z u) /\ ffid F = ffid F2 /\ (forall pos x F', FR pos x F' F -> FR pos x F' F2) /\
                 typed F2 /\ (forall u, vtype F2 u = vtype F u)).
    { destruct Cs as [[-> _]| ->].
      - split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. split; [exact T|reflexivity].
      - split; [reflexivity|]. split; [reflexivity|]. split; [intros; apply FR_defy; assumption|]. split; [exact T|reflexivity]. }
    destruct Fv as (BV & FI & FRk & T2 & VT).
    assert (Gb : grows y1 yb) by (unfold yb; destruct bad; [apply grows_bad|apply grows_refl]).
    assert (G1w : grows yb w1) by apply grows_acc.
    assert (G23 : grows w2 w3) by apply grows_E.
    assert (G34 : grows w3 y2).
    { unfold y2. destruct decay; [|apply grows_refl]. unfold s4_hold, dacc. eapply grows_trans; [apply grows_E|].
      eapply grows_trans; [apply grows_acc|apply grows_H]. }
    assert (G1 : grows y1 y2) by (eapply grows_trans; [exact Gb|]; eapply grows_trans; [exact G1w|]; eapply grows_trans; [exact Gy|];
      eapply grows_trans; [exact G23|exact G34]).
    exists F2, y2. split.
    { unfold y2, dacc, w4, w3. destruct decay; reflexivity. }
    split; [exact T2|]. split; [exact G1|]. split; [exact BV|]. split; [exact FI|]. split; [exact FRk|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1.
    destruct (f_id R2) as [I' I2]. assert (I : ffid F = 0) by congruence.
    pose proof (st_pos S1) as [PX P0].
    assert (Lb : length (fA yb) = length (fA y0)) by (unfold yb; destruct bad; exact L).
    assert (Yr : Yacc (length (fA y0)) y2 (rbase ry) (rpath ry) md).
    { eapply (@Yacc_grows (length (fA y0)) (length (fA y0)) w1 y2); [rewrite <- Lb; apply y_acc| | |lia].
      - eapply grows_trans; [exact Gy|]. eapply grows_trans; [exact G23|exact G34].
      - rewrite (g_fpos G34), (g_fpos G23), (g_fpos Gy). reflexivity. }
    assert (Tt : t = place_ty ti p) by (unfold t; rewrite (@fty_t F T); reflexivity).
    assert (Dv : dv = vt v) by (unfold dv; exact (@vtype_t F v T)).
    destruct a as [m|[a s]].
    + (* the access to the whole place *)
      assert (Ip : In (@inl Syntax.amode (nat*fpath) m) l) by (rewrite El; apply in_app_iff; right; left; reflexivity).
      assert (Pm : moves_ty t dv = true \/ m = AR).
      { unfold l in Ip. apply in_app_iff in Ip as [Ip|Ip].
        - destruct Pre as [->|(m0 & Ep & E1)]; [destruct Ip|]. unfold pl in Ip. rewrite Ep in Ip. destruct Ip as [Z|[]]. injection Z as ->.
          rewrite Tt, Dv. destruct E1 as [E1|[E1 _]]; auto.
        - apply in_map_iff in Ip as (z & Z & _). discriminate Z. }
      assert (RR : rrel pos x1 [] (s4_resolve F' x1 (rpl p)) (s4_resolve F2 y1 p)) by (apply resolve_rel; assumption).
      assert (Ry : s4_resolve F2 y1 p = ry).
      { unfold ry. apply resolve_same; [congruence|intros; symmetry; apply BV|destruct Cs as [[-> _]| ->]; reflexivity]. }
      rewrite Ry in RR. unfold mem. cbn [s_leaf]. set (rx := s4_resolve F' x1 (rpl p)) in *.
      set (xbad := match m with AV => base_eqb (rbase rx) BStat | _ => false end).
      set (xb := if xbad then with_bad x1 else x1).
      set (xm := match m with AR => MR | AW => MW | AV => MV end).
      assert (Sb : St (length (fA y0)) O pos AP xb y2).
      { unfold xb. destruct xbad eqn:Bd; [|exact S1]. apply st_bad; [exact S1|].
        apply (g_bad (grows_trans G1w (grows_trans Gy (grows_trans G23 G34)))).
        assert (Bt : bad = true).
        { assert (Et : excl_ty t = true).
          { destruct Pm as [Pm|Pm]; [|unfold xbad in Bd; rewrite Pm in Bd; discriminate Bd]. unfold moves_ty in Pm. apply andb_prop in Pm as [Pm _]. apply andb_prop in Pm as [Pm _]. exact Pm. }
          unfold bad. rewrite Et. cbn. rewrite <- (rr_base RR), base_static. unfold xbad in Bd. destruct m; try discriminate Bd. exact Bd. }
        unfold yb. rewrite Bt. reflexivity. }
      destruct (@st_acc (length (fA y0)) O pos AP xb y2 (rbase rx) (rpath rx) xm _ _ md Sb Yr (rr_base RR)) as (AP1 & S3).
      { rewrite (rr_path RR). cbn [map]. rewrite app_nil_r. apply prefix_refl. }
      { unfold md. destruct Pm as [Pm|Pm]; [rewrite Pm; intros z _; reflexivity|]. unfold xm. rewrite Pm. destruct (moves_ty t dv); intros z Z; [reflexivity|exact Z]. }
      exists F', (acc xb (rbase rx) (rpath rx) xm), pos, AP1, (length (fA y0)).
      split. { unfold xb, xbad, xm. destruct m; reflexivity. }
      split; [exact S3|]. split.
      { assert (Fx : fpos (acc xb (rbase rx) (rpath rx) xm) = fpos x1) by (unfold xb; destruct xbad; reflexivity).
        destruct R2; constructor; try assumption; rewrite Fx; assumption. }
      split.
      { intros u Vu Z. destruct (Gd u Vu Z) as [Q|Q]; [left; exact Q|right]. rewrite flat_map_app. apply in_app_iff. left. exact Q. }
      split; [exact T'|]. split; [unfold xb; destruct xbad; reflexivity|]. split; [unfold xb; destruct xbad; reflexivity|reflexivity].
    + (* a constituent *)
      unfold mem. cbn [fst snd s_leaf].
      assert (Ix : In (a,s) (combine (vs v) sfx)).
      { assert (Ip : In (@inr Syntax.amode (nat*fpath) (a,s)) l) by (rewrite El; apply in_app_iff; right; left; reflexivity).
        unfold l in Ip. apply in_app_iff in Ip as [Ip|Ip].
        - unfold pl in Ip. destruct Pre as [->|(m0 & -> & _)]; cbn in Ip; [destruct Ip|]. destruct Ip as [Z|[]]. discriminate Z.
        - apply in_map_iff in Ip as (z & Z & Iz). injection Z as ->. exact Iz. }
      destruct (Ty a s Ix) as [(Mv1 & Dk1 & Cd1) Ex1].
      assert (Iav : In a (vs v)) by exact (in_combine_l _ _ _ _ Ix). destruct (in_valid _ _ Iav) as [Va Ma].
      assert (RR : rrel pos x1 s (s4_resolve F' x1 (ext (rpl p) s)) (s4_resolve F2 y1 p)) by (apply resolve_grp; assumption).
      assert (Ry : s4_resolve F2 y1 p = ry).
      { unfold ry. apply resolve_same; [congruence|intros; symmetry; apply BV|destruct Cs as [[-> _]| ->]; reflexivity]. }
      rewrite Ry in RR. set (rx := s4_resolve F' x1 (ext (rpl p) s)) in *.
      set (t' := place_ty (fty F') (ext (rpl p) s)). set (dv' := vtype F' a).
      assert (Et' : t' = place_ty ti' (ext (rpl p) s)) by (unfold t'; rewrite (@fty_t' F' T'); reflexivity).
      assert (Ed' : dv' = vt' a) by exact (@vtype_t' F' a T').
      assert (Cdd : carries dv' = true -> carries dv = true) by (rewrite Ed', Dv; exact Cd1).
      assert (Kdd : dkd t' dv' = dkd t dv) by (rewrite Et', Ed', Tt, Dv; exact Dk1).
      assert (Edc : decays_ty t' dv' = decay) by (unfold decay; rewrite !decays_dkd, Kdd; reflexivity).
      rewrite Edc.
      set (xbad := excl_ty t' && base_eqb (rbase rx) BStat).
      assert (Bx : xbad = true -> bad = true).
      { unfold xbad, bad. intro Z. apply andb_prop in Z as [Z1 Z2]. rewrite Et' in Z1. rewrite Tt, (Ex1 Z1). rewrite <- (rr_base RR), base_static. exact Z2. }
      set (xb := if xbad then with_bad x1 else x1).
      set (md' := if moves_ty t' dv' then MV else MR).
      assert (Md : mle md' md) by (unfold md, md'; apply mle_moves; rewrite Et', Ed', Tt, Dv; exact Mv1).
      assert (Sb : St (length (fA y0)) O pos AP xb y2).
      { unfold xb. destruct xbad eqn:Bd; [|exact S1]. apply st_bad; [exact S1|].
        apply (g_bad (grows_trans G1w (grows_trans Gy (grows_trans G23 G34)))). unfold yb. rewrite (Bx eq_refl). reflexivity. }
      assert (Pf : is_prefix (rpath ry) (rpath rx) = true) by (rewrite (rr_path RR); apply is_prefix_app).
      destruct (@st_acc (length (fA y0)) O pos AP xb y2 (rbase rx) (rpath rx) md' _ _ md Sb Yr (rr_base RR) Pf Md) as (AP1 & S3).
      set (x3 := acc xb (rbase rx) (rpath rx) md') in *.
      assert (Fx3 : fpos x3 = fpos x1 /\ fnblk x3 = fnblk x1) by (unfold x3, xb; destruct xbad; split; reflexivity).
      destruct Fx3 as [Fx3 Bx3].
      assert (R3 : FR pos x3 F' F2) by (destruct R2; constructor; try assumption; rewrite Fx3; assumption).
      assert (Da : smem_ (mv a) (fdefd F2) = true) by (rewrite Ma; exact Df).
      destruct (@st_define (length (fA y0)) O pos AP1 x3 y2 F' F2 a S3 R3 Da) as (AP2 & F1 & x4 & Ex & S4 & R4 & E1 & E2 & Cd & Ap).
      { intro Z. rewrite Ma. assert (Q : smem_ v (fdefd F) = true).
        { destruct (Gd a Va Z) as [Q|Q]; [rewrite Ma in Q; exact Q|]. exfalso.
          assert (N : NoDup (flat_map (fun a => match a with inl _ => [] | inr xs => [fst xs] end) l)).
          { unfold l. rewrite flat_map_app.
            assert (Z1 : flat_map (fun a : Syntax.amode + (nat*fpath) => match a with inl _ => [] | inr xs => [fst xs] end) pl = [])
              by (unfold pl; destruct Pre as [->|(m0 & -> & _)]; reflexivity).
            assert (Z2 : forall c:list (nat*fpath), flat_map (fun a : Syntax.amode + (nat*fpath) => match a with inl _ => [] | inr xs => [fst xs] end) (map inr c) = map fst c)
              by (induction c as [|z c IH]; [reflexivity|]; cbn; rewrite IH; reflexivity).
            rewrite Z1, Z2, map_fst_combine by (symmetry; exact Ln). apply vs_nodup. }
          rewrite El, flat_map_app in N. cbn [flat_map app] in N. apply NoDup_remove_2 in N. apply N. apply in_app_iff. left. exact Q. }
        specialize (Ya Q). rewrite I in Ya. eapply (@Yacc_grows _ (length (fA y0)) w2 y2); [exact Ya|eapply grows_trans; [exact G23|exact G34]| |].
        - rewrite (g_fpos G34), (g_fpos G23). reflexivity.
        - unfold w1. cbn [fA acc with_A]. rewrite length_app. lia. }
      rewrite Ex. destruct (f_id R4) as [I1 _].
      assert (Nv : nm (V (vhid F1 a) 0) = V (vhid F2 v) 0) by (unfold vhid, FactMaps.nm, V; cbn [nh nd ng phi]; rewrite I1, I2, Ma; reflexivity).
      assert (Nvs : map nm (vnodes F1 a) = vnodes F2 v) by (unfold vnodes, vhid; rewrite I1, I2, <- Ma; reflexivity).
      set (x5 := with_E (of_value dv' (s3_copy (view (rcont rx)) (vnodes F1 a))) x4).
      assert (S5 : St (length (fA y0)) O pos AP2 x5 y2).
      { apply st_E; [exact S4|]. intros a0 b0 Z. unfold of_value in Z. destruct (carries dv') eqn:Cv'; [|destruct Z]. pose proof (Cdd eq_refl) as Cv.
        eapply img_dep; [apply img_copy| |exact Z]. rewrite map_view, (rr_cont RR), Nvs.
        eapply incl_tran; [|exact (g_E G34)]. unfold w3. cbn [fE_ with_E]. apply incl_appr. unfold of_value. rewrite Cv. apply incl_refl. }
      assert (Ty1 : typed' F1) by (destruct Cd as [-> | ->]; exact T').
      assert (Gd1 : forall u, valid u -> smem_ u (fdefd F1) = true -> smem_ (mv u) (fdefd F) = true \/
          In u (flat_map (fun a => match a with inl _ => [] | inr xs => [fst xs] end) (done ++ [@inr Syntax.amode (nat*fpath) (a,s)]))).
      { intros u Vu Z. assert (Q : smem_ u (fdefd F') = true \/ u = a).
        { destruct Cd as [-> | ->]; [left; exact Z|]. cbn [fr_def fdefd] in Z. unfold smem_ in Z |- *. cbn [existsb] in Z.
          apply orb_true_iff in Z as [Z|Z]; [right; apply Nat.eqb_eq; exact Z|left; exact Z]. }
        rewrite flat_map_app. destruct Q as [Q| ->].
        - destruct (Gd u Vu Q) as [Q1|Q1]; [left; exact Q1|right]. apply in_app_iff. left. exact Q1.
        - right. apply in_app_iff. right. left. reflexivity. }
      assert (R5 : FR pos x5 F1 F2) by (destruct R4; constructor; assumption).
      destruct decay eqn:Dc.
      * (* a decay: one constituent, the whole place *)
        assert (Nod : ~ nodecay (place_ty ti p) (vt v)).
        { rewrite <- Tt, <- Dv. unfold nodecay. fold decay. congruence. }
        destruct Nd as [Nd|[Ln1 Snil]]; [contradiction|].
        assert (Es : s = []) by (apply Snil; exact (in_combine_r _ _ _ _ Ix)).
        assert (Todo : todo = []).
        { assert (Pn : pre = []).
          { destruct Pre as [->|(m0 & _ & Ev2)]; [reflexivity|]. exfalso. apply Nod. destruct Ev2 as [Ev2|[_ Ev2]]; [|exact Ev2]. unfold nodecay. unfold moves_ty in Ev2. apply andb_prop in Ev2 as [_ Ev2]. apply negb_true_iff, Ev2. }
          assert (Ll : length l <= 1).
          { unfold l, pl. rewrite Pn. cbn [app]. rewrite length_map, length_combine, Ln, Nat.min_id. exact Ln1. }
          rewrite El, length_app in Ll. cbn [length] in Ll. destruct todo; [reflexivity|cbn in Ll; lia]. }
        assert (Path : rpath rx = rpath ry) by (rewrite (rr_path RR), Es; cbn [map]; apply app_nil_r).
        set (x6 := with_E (s3_through (rthru rx) (V (vhid F1 a) 0)) x5).
        assert (S6 : St (length (fA y0)) O pos AP2 x6 y2).
        { apply st_E; [exact S5|]. intros a0 b0 Z. eapply img_dep; [apply img_through| |exact Z].
          rewrite (rr_thru RR), Nv. eapply incl_tran; [|apply incl_refl]. unfold y2, s4_hold, dacc. cbn [fE_ with_H acc with_A]. unfold w4. cbn [fE_ with_E]. apply incl_appr, incl_refl. }
        assert (Dk : match dv' with Some (TRef k _) => k | _ => KS end = dk).
        { unfold dk. unfold decay in Dc. revert Dc Kdd. destruct t as [[| |[] ?]|]; try discriminate; destruct dv as [[| |[] ?]|]; try discriminate;
            intros _; destruct t' as [[| |[] ?]|]; try discriminate; destruct dv' as [[| |[] ?]|]; cbn; intro K0; try discriminate K0; reflexivity. }
        rewrite Dk.
        set (jd := length (fA w4)).
        assert (Ljd : length (fA y0) <= jd).
        { unfold jd, w4, w3. cbn [fA with_E]. destruct (g_A Gy) as [la Ela]. rewrite Ela. unfold w1. cbn [fA acc with_A]. rewrite !length_app. lia. }
        assert (Fy : fpos y2 = fpos w4) by (unfold y2, s4_hold, dacc; reflexivity).
        assert (Yd : exists j, length (fA y0) <= j /\ nth_error (fA y2) j = Some (mkA (fpos y2) (mb mv (rbase rx)) (rpath rx ++ [star]) (md_of dk)) /\
                     In (mkH (fpos y2) (mb mv (rbase rx)) (rpath rx ++ [star]) dk (V (vhid F2 v) 0) b (rborn ry) j) (fH y2)).
        { exists jd. split; [exact Ljd|]. rewrite (rr_base RR), Path, Fy. split.
          - unfold y2, s4_hold, dacc. cbn [fA with_H acc with_A]. unfold jd. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
          - unfold y2, s4_hold, dacc. cbn [fH with_H acc with_A]. apply in_app_iff. right. left. unfold nacc, jd. reflexivity. }
        destruct (@st_made (length (fA y0)) O pos AP2 x6 y2 (rbase rx) (rpath rx ++ [star]) (md_of dk) dk (V (vhid F1 a) 0) (V (vhid F2 v) 0) b (rborn rx) (rborn ry) S6 Yd Nv (rr_born RR)) as (AP3 & m' & _ & S7).
        { intros bo so Z. destruct (rr_bound RR Z) as [B1 B2].
          assert (F6 : fpos x6 = fpos x1) by (change (fpos x6) with (fpos x4); rewrite E1; exact Fx3).
          split; [rewrite F6; exact B1|]. intro N. apply B2. intro Z1. apply N. apply in_app_iff. left. exact Z1. }
        exists F1. eexists. exists pos, AP3, m'. split; [reflexivity|]. split; [exact S7|]. split.
        { destruct R5; constructor; assumption. }
        split; [exact Gd1|]. split; [exact Ty1|]. split.
        { change (fpos x4 = fpos x1). rewrite E1. exact Fx3. }
        split; [change (fnblk x4 = fnblk x1); rewrite E2; exact Bx3|]. intro Z. contradiction.
      * exists F1, x5, pos, AP2, (length (fA y0)). split; [reflexivity|]. split; [exact S5|]. split; [exact R5|].
        split; [exact Gd1|]. split; [exact Ty1|]. split; [change (fpos x4 = fpos x1); rewrite E1; exact Fx3|].
        split; [change (fnblk x4 = fnblk x1); rewrite E2; exact Bx3|reflexivity]. Qed.

(* ---------- stores ---------- *)
Lemma case_store : forall p w sfx post, length sfx = length (vs w) -> singp p ->
  (nodecay (vt w) (place_ty ti p) \/ (length (vs w) <= 1 /\ post = [])) ->
  (post = [] \/ exists m, post = [SAcc m (rpl p)] /\ (m = AR \/ m = AW)) ->
  (forall x s, In (x,s) (combine (vs w) sfx) -> pair_ok (vt' x) (place_ty ti' (ext (rpl p) s)) (vt w) (place_ty ti p)) ->
  let g := map (fun xs => SStore (ext (rpl p) (snd xs)) (fst xs)) (combine (vs w) sfx) ++ post in done_ (SStore p w) g.
Proof. intros p w sfx post Ln Sg Nd Po Ty g.
  set (mem := fun a : (nat*fpath) + Syntax.amode => match a with inl xs => SStore (ext (rpl p) (snd xs)) (fst xs) | inr m => SAcc m (rpl p) end).
  set (pl := match post with [SAcc m _] => [@inr (nat*fpath) Syntax.amode m] | _ => [] end).
  set (l := map inl (combine (vs w) sfx) ++ pl).
  assert (Eg : g = map mem l).
  { unfold g, l, pl. rewrite map_app, map_map. apply (f_equal2 (@app stmt)); [apply map_ext; reflexivity|]. destruct Po as [-> |(m & -> & _)]; reflexivity. }
  rewrite Eg.
  apply (@group_data _ mem l (SStore p w) (fun _ => [])).
  - unfold l. intro Z. apply app_eq_nil in Z as [Z _]. apply map_eq_nil in Z. revert Z. apply l_ne; [apply vs_ne|symmetry; exact Ln].
  - intros [xs|m] _; (split; [exact Logic.I|reflexivity]).
  - intros b F r r' y1 T Hr. cbn [s_leaf].
    set (t := place_ty (fty F) p). set (w0 := s9_moveread F y1 w t). set (ry := s4_resolve F w0 p).
    set (w1 := acc w0 (rbase ry) (rpath ry) MW). set (y2 := s3_put F w1 w t (rcont ry) b).
    destruct (y_put F w1 w t (rcont ry) b) as [Gp0 Yp]. fold y2 in Gp0, Yp.
    assert (G0 : grows y1 w0) by apply grows_acc. assert (G01 : grows w0 w1) by apply grows_acc.
    assert (G1 : grows y1 y2) by (eapply grows_trans; [exact G0|]; eapply grows_trans; eassumption).
    exists F, y2. split; [reflexivity|]. split; [exact T|]. split; [exact G1|]. split; [reflexivity|]. split; [reflexivity|]. split; [auto|].
    intros F' rest done a todo x1 O pos AP y0 El R2 T' Gd L S1.
    destruct (f_id R2) as [I' I]. pose proof (st_pos S1) as [PX P0].
    assert (Tt : t = place_ty ti p) by (unfold t; rewrite (@fty_t F T); reflexivity).
    set (j1 := length (fA y1)).
    assert (Ymv : Yacc (length (fA y0)) y2 (BVar 0 w) [] (if moves_ty (vtype F w) t then MV else MR)).
    { eapply (@Yacc_grows (length (fA y0)) (length (fA y0)) w0 y2); [rewrite <- L, <- I; unfold w0, s9_moveread; apply y_acc|
        eapply grows_trans; [exact G01|exact Gp0]|rewrite (g_fpos Gp0); reflexivity|lia]. }
    assert (Yst : Yacc (length (fA y0)) y2 (rbase ry) (rpath ry) MW).
    { eapply (@Yacc_grows (length (fA w0)) (length (fA y0)) w1 y2); [apply y_acc|exact Gp0|exact (g_fpos Gp0)|].
      unfold w0, s9_moveread. cbn [fA acc with_A]. rewrite length_app. lia. }
    assert (Gd0 : forall (dn:list ((nat*fpath) + Syntax.amode)) u, In u (flat_map (fun _ : (nat*fpath) + Syntax.amode => @nil nat) dn) -> False).
    { intros dn u Z. apply in_flat_map in Z as (z & _ & []). }
    destruct a as [[a s]|m].
    + unfold mem. cbn [fst snd s_leaf].
      assert (Ix : In (a,s) (combine (vs w) sfx)).
      { assert (Ip : In (@inl (nat*fpath) Syntax.amode (a,s)) l) by (rewrite El; apply in_app_iff; right; left; reflexivity).
        unfold l in Ip. apply in_app_iff in Ip as [Ip|Ip].
        - apply in_map_iff in Ip as (z & Z & Iz). injection Z as ->. exact Iz.
        - unfold pl in Ip. destruct Po as [->|(m0 & -> & _)]; cbn in Ip; [destruct Ip|]. destruct Ip as [Z|[]]. discriminate Z. }
      pose proof (Ty a s Ix) as Pk.
      assert (Iaw : In a (vs w)) by exact (in_combine_l _ _ _ _ Ix). destruct (in_valid _ _ Iaw) as [Va Ma].
      set (t' := place_ty (fty F') (ext (rpl p) s)).
      assert (Pk' : pair_ok (vt' a) t' (vt (mv a)) t) by (unfold t'; rewrite (@fty_t' F' T'), Tt, Ma; exact Pk).
      assert (Ym' : Yacc (length (fA y0)) y2 (BVar 0 (mv a)) [] (if moves_ty (vtype F (mv a)) t then MV else MR))
        by (rewrite Ma; exact Ymv).
      destruct (@st_moveread (length (fA y0)) O pos AP x1 y2 F' F a t' t S1 R2 (proj1 Pk') T T' Ym') as (AP1 & S3 & R3).
      set (x2 := s9_moveread F' x1 a t') in *.
      assert (Fx2 : fpos x2 = fpos x1 /\ fnblk x2 = fnblk x1) by (split; reflexivity). destruct Fx2 as [Fx2 Bx2].
      set (rx := s4_resolve F' x2 (ext (rpl p) s)).
      assert (RR : rrel pos x2 s rx (s4_resolve F w0 p)) by (apply resolve_grp; assumption).
      change (s4_resolve F w0 p) with ry in RR.
      assert (Pf : is_prefix (rpath ry) (rpath rx) = true) by (rewrite (rr_path RR); apply is_prefix_app).
      destruct (@st_acc (length (fA y0)) O pos AP1 x2 y2 (rbase rx) (rpath rx) MW _ _ MW S3 Yst (rr_base RR) Pf (@mle_refl _)) as (AP2 & S4).
      set (x3 := acc x2 (rbase rx) (rpath rx) MW) in *.
      assert (R4 : FR pos x3 F' F) by (destruct R3; constructor; assumption).
      assert (Va' : valid a) by exact Va.
      assert (Yp' : Yput (length (fA y0)) F y2 (mv a) t (nm (rcont rx)) b).
      { rewrite Ma, (rr_cont RR). eapply Yput_grows; [exact Yp|apply grows_refl|reflexivity|].
        unfold w1, w0, s9_moveread. cbn [fA acc with_A]. rewrite !length_app. lia. }
      destruct (@st_put (length (fA y0)) O pos AP2 x3 y2 F' F a t' t (rcont rx) b S4 R4 T T' Va' Pk' Yp') as (AP' & m' & (Lm & Nm) & S5 & R5 & E3 & E4).
      exists F', (s3_put F' x3 a t' (rcont rx) b), pos, AP', m'. split; [reflexivity|]. split; [exact S5|]. split; [exact R5|].
      split. { intros u Vu Z. destruct (Gd u Vu Z) as [Q|Q]; [left; exact Q|destruct (Gd0 _ _ Q)]. }
      split; [exact T'|]. split; [rewrite E3; reflexivity|]. split; [rewrite E4; reflexivity|].
      intro Ne. apply Nm. rewrite Ma. destruct Nd as [Nd|[Ln1 Pn]].
      * rewrite Tt. exact Nd.
      * exfalso. apply Ne. assert (Ll : length l <= 1).
        { unfold l, pl. rewrite Pn. rewrite app_nil_r, length_map, length_combine, Ln, Nat.min_id. exact Ln1. }
        rewrite El, length_app in Ll. cbn [length] in Ll. destruct todo; [reflexivity|cbn in Ll; lia].
    + unfold mem. cbn [s_leaf].
      assert (Ip : In (@inr (nat*fpath) Syntax.amode m) l) by (rewrite El; apply in_app_iff; right; left; reflexivity).
      assert (Md : m = AR \/ m = AW).
      { unfold l in Ip. apply in_app_iff in Ip as [Ip|Ip]; [apply in_map_iff in Ip as (z & Z & _); discriminate Z|].
        unfold pl in Ip. destruct Po as [->|(m0 & -> & Mo)]; cbn in Ip; [destruct Ip|]. destruct Ip as [Z|[]]. injection Z as <-. exact Mo. }
      set (rx := s4_resolve F' x1 (rpl p)).
      assert (RR : rrel pos x1 [] rx (s4_resolve F w0 p)) by (apply resolve_rel; assumption).
      change (s4_resolve F w0 p) with ry in RR.
      set (xm := match m with AR => MR | AW => MW | AV => MV end).
      assert (Ml : mle xm MW) by (destruct Md as [-> | ->]; intros z Z; [destruct z; discriminate Z|exact Z]).
      assert (Pf : is_prefix (rpath ry) (rpath rx) = true) by (rewrite (rr_path RR); apply is_prefix_app).
      destruct (@st_acc (length (fA y0)) O pos AP x1 y2 (rbase rx) (rpath rx) xm _ _ MW S1 Yst (rr_base RR) Pf Ml) as (AP1 & S3).
      exists F', (acc x1 (rbase rx) (rpath rx) xm), pos, AP1, (length (fA y0)).
      split. { unfold xm. destruct Md as [-> | ->]; reflexivity. }
      split; [exact S3|]. split; [destruct R2; constructor; assumption|].
      split. { intros u Vu Z. destruct (Gd u Vu Z) as [Q|Q]; [left; exact Q|destruct (Gd0 _ _ Q)]. }
      split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|reflexivity]. Qed.

(* ---------- return ---------- *)
Definition rfold (F:frame) (b i:nat) (us:list nat) (w:facts) : facts := fold_left (ret_one F b) (combine (seq i (length us)) us) w.
Lemma rfold_app : forall F b i a c w, rfold F b i (a ++ c) w = rfold F b (i + length a) c (rfold F b i a w).
Proof. intros F b i a. revert i. induction a as [|x a IH]; intros i c w; [cbn; rewrite Nat.add_0_r; reflexivity|].
  unfold rfold in *. cbn [app length seq combine fold_left]. rewrite IH. replace (i + S (length a)) with (S i + length a) by lia. reflexivity. Qed.
Lemma y_ret_one : forall F b w i v R, fR F = Some R ->
  grows w (ret_one F b w (i,v)) /\
  Yacc (length (fA w)) (ret_one F b w (i,v)) (BVar (ffid F) v) [] (if moves_ty (vtype F v) (ret_ty (fret F) i) then MV else MR) /\
  Yput (length (fA w)) F (ret_one F b w (i,v)) v (ret_ty (fret F) i) (V R 0) b.
Proof. intros F b w i v R Q. unfold ret_one. cbn [fst snd]. rewrite Q. set (t := ret_ty (fret F) i). set (w0 := s9_moveread F w v t).
  destruct (y_put F w0 v t (V R 0) b) as [G Yp].
  assert (G0 : grows w w0) by apply grows_acc.
  split; [eapply grows_trans; eassumption|]. split.
  - eapply (@Yacc_grows (length (fA w)) (length (fA w)) w0); [apply y_acc|exact G|exact (g_fpos G)|lia].
  - eapply Yput_grows; [exact Yp|apply grows_refl|reflexivity|]. unfold w0, s9_moveread. cbn [fA acc with_A]. rewrite length_app. lia. Qed.
Lemma ret_const : forall F' F b i v Y m c j AP O pos x, fR F' = Some HRet -> ffid F = 0 -> typed F -> typed' F' -> FR pos x F' F ->
  (forall k z, nth_error c k = Some z -> In z (vs v) /\ pair_ok (vt' z) (ret_ty rett' (j+k)) (vt v) (ret_ty rett i)) ->
  (length c <= 1 \/ nodecay (vt v) (ret_ty rett i)) ->
  St m O pos AP x Y -> Yacc m Y (BVar 0 v) [] (if moves_ty (vtype F v) (ret_ty rett i) then MV else MR) -> Yput m F Y v (ret_ty rett i) (V HRet 0) b ->
  exists AP' m', St m' O pos AP' (rfold F' b j c x) Y /\ FR pos (rfold F' b j c x) F' F /\ fpos (rfold F' b j c x) = fpos x /\ fnblk (rfold F' b j c x) = fnblk x.
Proof. intros F' F b i v Y m c. induction c as [|z c IH]; intros j AP O pos x HR If T T' R Ty Nd S0 Ya Yp.
  - exists AP, m. unfold rfold. cbn. auto.
  - destruct (Ty 0 z eq_refl) as (Iz & Pk). rewrite Nat.add_0_r in Pk. destruct (in_valid _ _ Iz) as [Vz Mz].
    unfold rfold. cbn [length seq combine fold_left]. fold (rfold F' b (S j) c (ret_one F' b x (j,z))).
    unfold ret_one. cbn [fst snd]. rewrite HR. set (t' := ret_ty (fret F') j).
    assert (Tt : t' = ret_ty rett' j) by (unfold t'; rewrite (proj2 T'); reflexivity).
    assert (Pk' : pair_ok (vt' z) t' (vt (mv z)) (ret_ty rett i)) by (rewrite Tt, Mz; exact Pk).
    assert (Ym : Yacc m Y (BVar 0 (mv z)) [] (if moves_ty (vtype F (mv z)) (ret_ty rett i) then MV else MR))
      by (rewrite Mz; exact Ya).
    destruct (@st_moveread m O pos AP x Y F' F z t' (ret_ty rett i) S0 R (proj1 Pk') T T' Ym) as (AP1 & S1 & R1).
    set (x1 := s9_moveread F' x z t') in *.
    assert (Yp' : Yput m F Y (mv z) (ret_ty rett i) (nm (V HRet 0)) b) by (rewrite Mz; exact Yp).
    destruct (@st_put m O pos AP1 x1 Y F' F z t' (ret_ty rett i) (V HRet 0) b S1 R1 T T' Vz Pk' Yp') as (AP2 & m' & (Lm & Nm) & S2 & R2 & E1 & E2).
    set (x2 := s3_put F' x1 z t' (V HRet 0) b) in *.
    assert (Fx : fpos x2 = fpos x /\ fnblk x2 = fnblk x) by (rewrite E1, E2; split; reflexivity). destruct Fx as [F2 B2].
    destruct c as [|z2 c].
    + exists AP2, m'. unfold rfold. cbn [length seq combine fold_left]. split; [exact S2|]. split; [exact R2|]. split; assumption.
    + assert (Nod : nodecay (vt v) (ret_ty rett i)) by (destruct Nd as [Nd|Nd]; [cbn in Nd; lia|exact Nd]).
      assert (Qm : m' = m) by (apply Nm; rewrite Mz; exact Nod). subst m'.
      destruct (IH (S j) AP2 O pos x2 HR If T T' R2) as (AP' & m' & S3 & R3 & E3 & E4); try assumption.
      * intros k u N. destruct (Ty (S k) u N) as (A & B). split; [exact A|]. replace (S j + k) with (j + S k) by lia. exact B.
      * right. exact Nod.
      * exists AP', m'. split; [exact S3|]. split; [exact R3|]. split; [congruence|congruence]. Qed.
Lemma ret_sim : forall F' F b us i j O pos AP x y, fR F' = Some HRet -> fR F = Some HRet -> ffid F = 0 -> typed F -> typed' F' -> FR pos x F' F ->
  retrel i j us -> Inv 0 O pos AP x y ->
  grows y (rfold F b i us y) /\ exists AP', Inv 0 O pos AP' (rfold F' b j (flat_map vs us) x) (rfold F b i us y) /\
    FR pos (rfold F' b j (flat_map vs us) x) F' F /\ fpos (rfold F' b j (flat_map vs us) x) = fpos x /\ fnblk (rfold F' b j (flat_map vs us) x) = fnblk x.
Proof. intros F' F b us. induction us as [|v us IH]; intros i j O pos AP x y HR HR2 If T T' R Rr V0.
  - cbn [flat_map]. unfold rfold. cbn. split; [apply grows_refl|]. exists AP. auto.
  - cbn [retrel] in Rr. destruct Rr as (Ty & Nd & Rr).
    assert (Ey : rfold F b i (v :: us) y = rfold F b (S i) us (ret_one F b y (i,v))) by reflexivity.
    set (y1 := ret_one F b y (i,v)) in *. destruct (@y_ret_one F b y i v HRet HR2) as (G1 & Ya & Yp). fold y1 in G1, Ya, Yp.
    rewrite (proj2 T) in Ya, Yp. rewrite If in Ya.
    assert (S1 : St (length (fA y)) O pos AP x y1).
    { split; [eapply inv_grows; [exact V0|exact G1]|]. exact (HM_init V0). }
    cbn [flat_map]. rewrite rfold_app.
    destruct (@ret_const F' F b i v y1 (length (fA y)) (vs v) j AP O pos x HR If T T' R) as (AP1 & m' & S2 & R2 & E1 & E2); try assumption.
    { intros k z N. split; [exact (nth_error_In _ _ N)|]. exact (Ty k z N). }
    destruct (IH (S i) (j + length (vs v)) O pos AP1 _ y1 HR HR2 If T T' R2 Rr (proj1 S2)) as (G2 & AP' & V2 & R3 & E3 & E4).
    rewrite Ey. split; [eapply grows_trans; eassumption|]. exists AP'. split; [exact V2|]. split; [exact R3|]. split; congruence. Qed.
Lemma case_ret : forall us, retrel 0 0 us -> done_ (SRet us) [SRet (flat_map vs us)].
Proof. intros us Rr. apply single_case1; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  cbn [s_leaf]. destruct (f_R R) as [HR' HR]. destruct (f_id R) as [_ If].
  assert (HRx : fR F' = Some HRet) by congruence.
  destruct (@ret_sim F' F b us 0 0 O pos AP x1 y1 HRx HR If T T' R Rr (proj1 S1)) as (G & AP' & V2 & R2 & E1 & E2).
  set (x2 := rfold F' b 0 (flat_map vs us) x1) in *. set (y2 := rfold F b 0 us y1) in *.
  exists F, (with_alt (Leave (fpos y1) (ffid F) None) y2). split; [reflexivity|]. split; [exact T|].
  exists F', (with_alt (Leave (fpos x1) (ffid F') None) x2), pos, AP'. split; [reflexivity|].
  split; [rewrite <- E1, <- (g_fpos G), <- (inv_here V2), (proj1 (f_id R)), (proj2 (f_id R)); exact (inv_leave (Leave (fpos x2) 0 None) V2 eq_refl)|]. split; [destruct R2; constructor; assumption|]. split; [exact T'|exact E2]. Qed.
Lemma case_exit : forall l, done_ (SExit l) [SExit l].
Proof. intros l. apply single_case1; [split; [exact Logic.I|reflexivity]|]. intros b F F' r r' x1 y1 O pos AP y0 S1 R T T' St1 L Hr.
  cbn [s_leaf]. destruct (f_id R) as [I1 I2]. rewrite I1, I2, <- (inv_here (proj1 S1)).
  do 2 eexists. split; [reflexivity|]. split; [exact T|]. do 2 eexists. exists pos, AP. split; [reflexivity|].
  split; [|split; [destruct R; constructor; assumption|split; [exact T'|reflexivity]]].
  destruct (Nat.eqb l never_lab); [exact (inv_leave (Stop (fpos x1)) (proj1 S1) eq_refl)|exact (inv_leave (Leave (fpos x1) 0 (Some l)) (proj1 S1) eq_refl)]. Qed.

(* ---------- a call ---------- *)
Definition astep (F:frame) (b t n:nat) (w:facts) (pa:(nat*ty)*nat) : facts :=
  let '((p,pt),a) := pa in
  let ha := HArg (ffid F) n p in
  let w := s9_moveread F w a (Some pt) in
  let w := with_C (mkC ha t (inr (Some t)) None) w in
  s3_put F w a (Some pt) (V ha 0) b.
Lemma y_astep : forall F b t n w p pt a,
  let w' := astep F b t n w ((p,pt),a) in
  grows w w' /\ Yacc (length (fA w)) w' (BVar (ffid F) a) [] (if moves_ty (vtype F a) (Some pt) then MV else MR) /\
  In (mkC (HArg (ffid F) n p) t (inr (Some t)) None) (fC w') /\ Yput (length (fA w)) F w' a (Some pt) (V (HArg (ffid F) n p) 0) b.
Proof. intros F b t n w p pt a w'. unfold w', astep. set (w0 := s9_moveread F w a (Some pt)).
  set (w1 := with_C (mkC (HArg (ffid F) n p) t (inr (Some t)) None) w0).
  destruct (y_put F w1 a (Some pt) (V (HArg (ffid F) n p) 0) b) as [G Yp].
  assert (G0 : grows w w0) by apply grows_acc. assert (G1 : grows w0 w1) by apply grows_C.
  split; [eapply grows_trans; [exact G0|]; eapply grows_trans; eassumption|]. split.
  - eapply (@Yacc_grows (length (fA w)) (length (fA w)) w0); [apply y_acc|eapply grows_trans; [exact G1|exact G]|rewrite (g_fpos G); reflexivity|lia].
  - split; [apply (g_C G); unfold w1; cbn [fC with_C]; apply in_app_iff; right; left; reflexivity|].
    eapply Yput_grows; [exact Yp|apply grows_refl|reflexivity|]. unfold w1, w0, s9_moveread. cbn [fA with_C acc with_A]. rewrite length_app. lia. Qed.
Lemma arg_const : forall F' F b tx ty_ n n' p t a Y m (pvs:list (nat*ty)) (c:list nat) AP O pos x,
  ffid F = 0 -> ffid F' = 0 -> typed F -> typed' F' -> FR pos x F' F -> tx <= fpos x -> pos tx = ty_ ->
  length pvs = length c ->
  (forall q z, In (q,z) (combine pvs c) -> am n (fst q) = p /\ pair_ok (vt' z) (Some (snd q)) (vt a) (Some t) /\ In z (vs a)) ->
  (length c <= 1 \/ nodecay (vt a) (Some t)) ->
  St m O pos AP x Y -> Yacc m Y (BVar 0 a) [] (if moves_ty (vtype F a) (Some t) then MV else MR) ->
  In (mkC (HArg 0 n p) ty_ (inr (Some ty_)) None) (fC Y) -> Yput m F Y a (Some t) (V (HArg 0 n p) 0) b -> tm n' = n ->
  exists AP' m', let x' := fold_left (astep F' b tx n') (combine pvs c) x in
    St m' O pos AP' x' Y /\ FR pos x' F' F /\ fpos x' = fpos x /\ fnblk x' = fnblk x.
Proof. intros F' F b tx ty_ n n' p t a Y m pvs. induction pvs as [|[pj tj] pvs IH]; intros c AP O pos x If If' T T' R Tx Pt Ln Q Nd S0 Ya Yc Yp En.
  - exists AP, m. cbn. auto.
  - destruct c as [|z c]; [discriminate Ln|]. injection Ln as Ln.
    destruct (Q (pj,tj) z (or_introl eq_refl)) as (Mp & Pk & Iz). cbn [fst snd] in Mp, Pk.
    destruct (in_valid _ _ Iz) as [Vz Mz].
    cbn [combine fold_left].
    assert (Pk' : pair_ok (vt' z) (Some tj) (vt (mv z)) (Some t)) by (rewrite Mz; exact Pk).
    assert (Ym : Yacc m Y (BVar 0 (mv z)) [] (if moves_ty (vtype F (mv z)) (Some t) then MV else MR))
      by (rewrite Mz; exact Ya).
    destruct (@st_moveread m O pos AP x Y F' F z (Some tj) (Some t) S0 R (proj1 Pk') T T' Ym) as (AP1 & S1 & R1).
    set (x1 := s9_moveread F' x z (Some tj)) in *.
    assert (Fx1 : fpos x1 = fpos x /\ fnblk x1 = fnblk x) by (split; reflexivity). destruct Fx1 as [F1 B1].
    set (cv := mkC (HArg 0 n' pj) tx (inr (Some tx)) None).
    assert (S2 : St m O pos AP1 (with_C cv x1) Y).
    { apply st_C; [exact S1| | | |].
      - unfold mapC, cv. cbn [chid clo chi_blk cseq mchi option_map phi]. rewrite En, Mp, Pt. exact Yc.
      - change (tx <= fpos x1). rewrite F1. exact Tx.
      - exact Logic.I.
      - intros e E. injection E as <-. change (tx <= fpos x1). rewrite F1. exact Tx. }
    set (x2 := with_C cv x1) in *.
    assert (R2 : FR pos x2 F' F) by (destruct R1; constructor; assumption).
    assert (Yp' : Yput m F Y (mv z) (Some t) (nm (V (HArg 0 n' pj) 0)) b).
    { rewrite Mz. replace (nm (V (HArg 0 n' pj) 0)) with (V (HArg 0 n p) 0) by (unfold FactMaps.nm, V; cbn [nh nd ng phi]; rewrite En, Mp; reflexivity). exact Yp. }
    destruct (@st_put m O pos AP1 x2 Y F' F z (Some tj) (Some t) (V (HArg 0 n' pj) 0) b S2 R2 T T' Vz Pk' Yp') as (AP3 & m' & (Lm & Nm) & S3 & R3 & E1 & E2).
    set (x3 := s3_put F' x2 z (Some tj) (V (HArg 0 n' pj) 0) b) in *.
    assert (Fx3 : fpos x3 = fpos x /\ fnblk x3 = fnblk x) by (rewrite E1, E2; split; reflexivity). destruct Fx3 as [F3 B3].
    assert (Ea : astep F' b tx n' x (pj,tj,z) = x3) by (unfold astep; rewrite If'; reflexivity). rewrite Ea.
    destruct c as [|z2 c].
    + destruct pvs; [|discriminate Ln]. exists AP3, m'. cbn [combine fold_left]. split; [exact S3|]. split; [exact R3|]. split; assumption.
    + assert (Nod : nodecay (vt a) (Some t)) by (destruct Nd as [Nd|Nd]; [cbn in Nd; lia|exact Nd]).
      assert (Qm : m' = m) by (apply Nm; rewrite Mz; exact Nod). subst m'.
      destruct (IH (z2 :: c) AP3 O pos x3 If If' T T' R3) as (AP' & m' & S4 & R4 & E3 & E4); try assumption.
      * rewrite F3. exact Tx.
      * intros q u I. apply Q. right. exact I.
      * right. exact Nod.
      * exists AP', m'. split; [exact S4|]. split; [exact R4|]. split; congruence. Qed.
Lemma combine_app : forall (A B:Type) (a c:list A) (d e:list B), length a = length d -> combine (a ++ c) (d ++ e) = combine a d ++ combine c e.
Proof. induction a as [|x a IH]; intros c [|y d] e E; try discriminate E; [reflexivity|]. cbn. rewrite IH; [reflexivity|]. injection E as E. exact E. Qed.
Lemma arg_sim : forall F' F b tx ty_ n n' ps as_ ps', tm n' = n -> argrel n ps as_ ps' -> forall AP O pos x y,
  ffid F = 0 -> ffid F' = 0 -> typed F -> typed' F' -> FR pos x F' F -> tx <= fpos x -> pos tx = ty_ -> Inv 0 O pos AP x y ->
  let y' := fold_left (astep F b ty_ n) (combine ps as_) y in let x' := fold_left (astep F' b tx n') (combine ps' (flat_map vs as_)) x in
  grows y y' /\ exists AP', Inv 0 O pos AP' x' y' /\ FR pos x' F' F /\ fpos x' = fpos x /\ fnblk x' = fnblk x.
Proof. intros F' F b tx ty_ n n' ps as_ ps' En H. induction H as [|p t a ps as_ pvs ps' Ln Nd Q H IH]; intros AP O pos x y If If' T T' R Tx Pt V0.
  - cbn. split; [apply grows_refl|]. exists AP. auto.
  - cbn zeta. cbn [combine fold_left flat_map]. set (y1 := astep F b ty_ n y (p,t,a)).
    destruct (y_astep F b ty_ n y p t a) as (G1 & Ya & Yc & Yp). cbn zeta in G1, Ya, Yc, Yp. fold y1 in G1, Ya, Yc, Yp. rewrite If in Ya, Yc, Yp.
    assert (S1 : St (length (fA y)) O pos AP x y1).
    { split; [eapply inv_grows; [exact V0|exact G1]|]. exact (HM_init V0). }
    rewrite combine_app by exact Ln. rewrite fold_left_app.
    destruct (@arg_const F' F b tx ty_ n n' p t a y1 (length (fA y)) pvs (vs a) AP O pos x If If' T T' R Tx Pt Ln) as (AP1 & m' & K); try assumption.
    { intros q z I. destruct (Q q z I) as (A & B). split; [exact A|]. split; [exact B|]. exact (in_combine_r _ _ _ _ I). }
    cbn zeta in K. destruct K as (S2 & R2 & E1 & E2). set (x1 := fold_left (astep F' b tx n') (combine pvs (vs a)) x) in *.
    destruct (IH AP1 O pos x1 y1 If If' T T' R2 ltac:(rewrite E1; exact Tx) Pt (proj1 S2)) as (G2 & AP' & V2 & R3 & E3 & E4).
    split; [eapply grows_trans; eassumption|]. exists AP'. split; [exact V2|]. split; [exact R3|]. split; congruence. Qed.

(* the receivers *)
Lemma recv_const : forall (R Ry:hid) (v:nat) (Fy:frame) (Y:facts) (m:nat) (c:list nat) (Fx:frame) (x:facts) AP O pos (F0d:list nat) (done:list nat),
  ffid Fy = 0 -> typed Fy -> typed' Fx -> FR pos x Fx Fy -> phi mv am ins tm R = Ry ->
  (forall u, In u c -> In u (vs v) /\ (carries (vt' u) = true -> carries (vt v) = true)) -> NoDup (done ++ c) ->
  (forall u, valid u -> smem_ u (fdefd Fx) = true -> smem_ (mv u) F0d = true \/ In u done) ->
  smem_ v (fdefd Fy) = true ->
  (smem_ v F0d = true -> Yacc m Y (BVar 0 v) [] MW) ->
  incl (of_value (vt v) (s3_copy (nodes Ry) (vnodes Fy v))) (fE_ Y) ->
  St m O pos AP x Y ->
  exists AP', let p := fold_left (recv_one R) c (Fx,x) in
    St m O pos AP' (snd p) Y /\ FR pos (snd p) (fst p) Fy /\ typed' (fst p) /\ fpos (snd p) = fpos x /\ fnblk (snd p) = fnblk x /\
    (forall u, valid u -> smem_ u (fdefd (fst p)) = true -> smem_ (mv u) F0d = true \/ In u (done ++ c)) /\ fcall (fst p) = fcall Fx.
Proof. intros R Ry v Fy Y m c. induction c as [|u c IH]; intros Fx x AP O pos F0d done If T T' RR PR Q Nd Gd Df Ya Inc S0.
  - exists AP. cbn. rewrite app_nil_r. split; [exact S0|]. split; [exact RR|]. split; [exact T'|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Gd|reflexivity].
  - destruct (Q u (or_introl eq_refl)) as [Iu Cu]. destruct (in_valid _ _ Iu) as [Vu Mu].
    cbn [fold_left].
    assert (Da : smem_ (mv u) (fdefd Fy) = true) by (rewrite Mu; exact Df).
    destruct (@st_define m O pos AP x Y Fx Fy u S0 RR Da) as (AP1 & F1 & x1 & Ex & S1 & R1 & E1 & E2 & Cd & _).
    { intro Z. rewrite Mu. apply Ya. destruct (Gd u Vu Z) as [Z1|Z1]; [rewrite Mu in Z1; exact Z1|]. exfalso.
      apply NoDup_remove_2 in Nd. apply Nd. apply in_app_iff. left. exact Z1. }
    assert (T1 : typed' F1) by (destruct Cd as [-> | ->]; exact T').
    destruct (f_id R1) as [I1 _].
    set (x2 := with_E (of_value (vtype F1 u) (s3_copy (nodes R) (vnodes F1 u))) x1).
    assert (S2 : St m O pos AP1 x2 Y).
    { apply st_E; [exact S1|]. intros a0 b0 Z. unfold of_value in Z. rewrite (@vtype_t' F1 u T1) in Z.
      destruct (carries (vt' u)) eqn:Cv; [|destruct Z]. eapply img_dep; [apply img_copy| |exact Z].
      assert (Q1 : map nm (nodes R) = nodes Ry) by (change (map nm (nodes R)) with (nodes (phi mv am ins tm R)); rewrite PR; reflexivity).
      assert (Q2 : map nm (vnodes F1 u) = vnodes Fy v) by (unfold vnodes, vhid; rewrite I1, If, <- Mu; reflexivity).
      rewrite Q1, Q2. assert (Cw : carries (vt v) = true) by exact (Cu eq_refl). unfold of_value in Inc. rewrite Cw in Inc. exact Inc. }
    assert (R2 : FR pos x2 F1 Fy) by (destruct R1; constructor; assumption).
    assert (Er : recv_one R (Fx,x) u = (F1,x2)) by (unfold recv_one; rewrite Ex; reflexivity). rewrite Er.
    assert (Gd1 : forall z, valid z -> smem_ z (fdefd F1) = true -> smem_ (mv z) F0d = true \/ In z (done ++ [u])).
    { intros z Vz Z. assert (Qz : smem_ z (fdefd Fx) = true \/ z = u).
      { destruct Cd as [-> | ->]; [left; exact Z|]. cbn [fr_def fdefd] in Z. unfold smem_ in Z |- *. cbn [existsb] in Z.
        apply orb_true_iff in Z as [Z|Z]; [right; apply Nat.eqb_eq; exact Z|left; exact Z]. }
      destruct Qz as [Qz| ->]; [destruct (Gd z Vz Qz) as [A|A]; [left; exact A|right; apply in_app_iff; left; exact A]|right; apply in_app_iff; right; left; reflexivity]. }
    destruct (IH F1 x2 AP1 O pos F0d (done ++ [u]) If T T1 R2 PR) as (AP' & K); try assumption.
    + intros z I. apply Q. right. exact I.
    + rewrite <- app_assoc. exact Nd.
    + cbn zeta in K. destruct K as (S3 & R3 & T3 & A1 & A2 & A3 & A4). exists AP'. cbn zeta.
      split; [exact S3|]. split; [exact R3|]. split; [exact T3|]. split; [rewrite A1; exact E1|]. split; [rewrite A2; exact E2|].
      split; [rewrite <- app_assoc in A3; exact A3|]. rewrite A4. destruct Cd as [-> | ->]; reflexivity. Qed.

Lemma y_recvs : forall (R:hid) dsts F w, let p := fold_left (recv_one R) dsts (F,w) in
  grows w (snd p) /\ ffid (fst p) = ffid F /\ fvar (fst p) = fvar F /\ fobj (fst p) = fobj F /\ fcall (fst p) = fcall F /\ fR (fst p) = fR F /\
  fdflt (fst p) = fdflt F /\ fty (fst p) = fty F /\ fret (fst p) = fret F /\ (forall u, smem_ u (fdefd F) = true -> smem_ u (fdefd (fst p)) = true) /\
  (forall v, In v dsts -> smem_ v (fdefd (fst p)) = true /\ (smem_ v (fdefd F) = true -> Yacc (length (fA w)) (snd p) (BVar (ffid F) v) [] MW) /\
     incl (of_value (vtype F v) (s3_copy (nodes R) (vnodes F v))) (fE_ (snd p))).
Proof. intros R dsts. induction dsts as [|v r IH]; intros F w; cbn zeta; cbn [fold_left].
  - split; [apply grows_refl|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. intros v0 I0. destruct I0.
  - destruct (y_define F w v) as (F1 & w1 & E & G1 & Ya & Df & Cs).
    assert (Er : recv_one R (F,w) v = (F1, with_E (of_value (vtype F1 v) (s3_copy (nodes R) (vnodes F1 v))) w1)) by (unfold recv_one; rewrite E; reflexivity).
    rewrite Er. set (w2 := with_E (of_value (vtype F1 v) (s3_copy (nodes R) (vnodes F1 v))) w1).
    assert (Same : ffid F1 = ffid F /\ fvar F1 = fvar F /\ fobj F1 = fobj F /\ fcall F1 = fcall F /\ fR F1 = fR F /\ fdflt F1 = fdflt F /\ fty F1 = fty F /\ fret F1 = fret F).
    { destruct Cs as [[-> _]| ->]; repeat split. }
    destruct Same as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8).
    assert (Mono : forall u, smem_ u (fdefd F) = true -> smem_ u (fdefd F1) = true).
    { intros u Q. destruct Cs as [[-> _]| ->]; [exact Q|]. cbn [fr_def fdefd]. unfold smem_ in *. cbn [existsb]. rewrite Q. apply orb_true_r. }
    assert (Ev : vtype F1 v = vtype F v /\ vnodes F1 v = vnodes F v) by (unfold vtype, vnodes, vhid; rewrite S1, S7; auto). destruct Ev as [Ev Evn].
    destruct (IH F1 w2) as (G & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10). cbn zeta in *.
    assert (G2 : grows w w2) by (eapply grows_trans; [exact G1|apply grows_E]).
    split; [eapply grows_trans; eassumption|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|].
    split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [congruence|]. split; [intros u Q; apply A9, Mono, Q|].
    intros v0 [<-|I].
    + split; [apply A9, Df|]. split.
      * intro Q. specialize (Ya Q). eapply (@Yacc_grows _ (length (fA w)) w1); [exact Ya| | |lia].
        -- eapply grows_trans; [apply grows_E|exact G].
        -- rewrite (g_fpos G). reflexivity.
      * rewrite <- Ev, <- Evn. eapply incl_tran; [|exact (g_E G)]. unfold w2. cbn [fE_ with_E]. apply incl_appr, incl_refl.
    + destruct (A10 v0 I) as (B1 & B2 & B3). split; [exact B1|]. split.
      * intro Q. specialize (B2 (Mono _ Q)). rewrite S1 in B2. eapply (@Yacc_grows _ (length (fA w))); [exact B2|apply grows_refl|reflexivity|].
        destruct (g_A G2) as [la Ela]. rewrite Ela, length_app. lia.
      * assert (Ev0 : vtype F1 v0 = vtype F v0 /\ vnodes F1 v0 = vnodes F v0) by (unfold vtype, vnodes, vhid; rewrite S1, S7; auto).
        destruct Ev0 as [E1 E2]. rewrite E1, E2 in B3. exact B3. Qed.
Lemma recv_all : forall (R Ry:hid) (Fy:frame) (Y:facts) (m:nat) (F0d:list nat) dsts (Fx:frame) (x:facts) AP O pos (done:list nat),
  ffid Fy = 0 -> typed Fy -> typed' Fx -> FR pos x Fx Fy -> phi mv am ins tm R = Ry ->
  (forall v u, In v dsts -> In u (vs v) -> carries (vt' u) = true -> carries (vt v) = true) -> NoDup (done ++ flat_map vs dsts) ->
  (forall u, valid u -> smem_ u (fdefd Fx) = true -> smem_ (mv u) F0d = true \/ In u done) ->
  (forall v, In v dsts -> smem_ v (fdefd Fy) = true /\ (smem_ v F0d = true -> Yacc m Y (BVar 0 v) [] MW) /\
     incl (of_value (vt v) (s3_copy (nodes Ry) (vnodes Fy v))) (fE_ Y)) ->
  St m O pos AP x Y ->
  exists AP', let p := fold_left (recv_one R) (flat_map vs dsts) (Fx,x) in
    St m O pos AP' (snd p) Y /\ FR pos (snd p) (fst p) Fy /\ typed' (fst p) /\ fpos (snd p) = fpos x /\ fnblk (snd p) = fnblk x.
Proof. intros R Ry Fy Y m F0d dsts. induction dsts as [|v r IH]; intros Fx x AP O pos done If T T' RR PR Sm Nd Gd Yf S0.
  - exists AP. cbn. split; [exact S0|]. split; [exact RR|]. split; [exact T'|]. split; reflexivity.
  - cbn [flat_map]. rewrite fold_left_app.
    destruct (Yf v (or_introl eq_refl)) as (Df & Ya & Inc).
    assert (Nd' : NoDup ((done ++ vs v) ++ flat_map vs r)) by (rewrite <- app_assoc; exact Nd).
    destruct (@recv_const R Ry v Fy Y m (vs v) Fx x AP O pos F0d done If T T' RR PR) as (AP1 & K); try assumption.
    + intros u I. split; [exact I|]. exact (Sm v u (or_introl eq_refl) I).
    + clear - Nd'. induction (done ++ vs v) as [|a l IHl] in Nd' |- *; [constructor|]. cbn [app] in Nd'. apply NoDup_cons_iff in Nd' as [A B].
      constructor; [intro I; apply A, in_app_iff; left; exact I|exact (IHl B)].
    + cbn zeta in K. destruct K as (S1 & R1 & T1 & E1 & E2 & Gd1 & _).
      destruct (fold_left (recv_one R) (vs v) (Fx,x)) as [Fx1 x1] eqn:Q. cbn [fst snd] in S1, R1, T1, E1, E2, Gd1.
      destruct (IH Fx1 x1 AP1 O pos (done ++ vs v) If T T1 R1 PR) as (AP' & K); try assumption.
      * intros v0 u I. apply Sm. right. exact I.
      * intros v0 I. apply Yf. right. exact I.
      * cbn zeta in K. destruct K as (S2 & R2 & T2 & E3 & E4). exists AP'. cbn zeta. split; [exact S2|]. split; [exact R2|]. split; [exact T2|].
        split; congruence. Qed.

Lemma call_sig0 : forall Q d F w dsts g args b, call_s Q dt st_sig d F w dsts g args b = call_s Q dt st_sig 0 F w dsts g args b.
Proof. intros. destruct d; reflexivity. Qed.
Lemma filter_holders : forall l:list ((nat*ty)*nat), filter (fun pa => holder_ (snd (fst pa))) l = l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [filter]. change (holder_ (snd (fst x))) with true. cbn iota. rewrite IH. reflexivity. Qed.
Definition hA (n:nat) (l:list ((nat*ty)*nat)) : list (nat*hid) := map (fun pa => (fst (fst pa), HArg 0 n (fst (fst pa)))) l.
Lemma hA_look : forall n l p h, alook_ (hA n l) p = Some h -> In p (map (fun pa => fst (fst pa)) l) /\ h = HArg 0 n p.
Proof. intros n l p h. unfold alook_. destruct (find _ _) as [z|] eqn:F; [|discriminate]. intro Q. injection Q as <-.
  apply find_some in F as [I E]. apply in_map_iff in I as (x & <- & I). cbn [fst snd] in *. apply Nat.eqb_eq in E. subst. split; [|reflexivity].
  apply in_map_iff. exists x. auto. Qed.
Lemma hA_in : forall n l p, In p (map (fun pa => fst (fst pa)) l) -> alook_ (hA n l) p = Some (HArg 0 n p).
Proof. intros n l p I. unfold alook_, hA. induction l as [|x r IH]; [destruct I|]. cbn [map find fst].
  destruct (Nat.eqb_spec (fst (fst x)) p) as [<-|N]; [reflexivity|]. apply IH. destruct I as [I|I]; [contradiction|exact I]. Qed.
Lemma arg_names : forall n ps as_ ps', argrel n ps as_ ps' -> forall q, In q (map (fun pa => fst (fst pa)) (combine ps' (flat_map vs as_))) ->
  In (am n q) (map (fun pa => fst (fst pa)) (combine ps as_)).
Proof. intros n ps as_ ps' H. induction H as [|p t a ps as_ pvs ps' Ln Nd Q H IH]; intros q I; [destruct I|].
  cbn [flat_map combine map fst] in I |- *. rewrite combine_app in I by exact Ln. rewrite map_app in I. apply in_app_iff in I as [I|I].
  - left. apply in_map_iff in I as ([[pj tj] z] & E & I). cbn [fst] in E. subst pj.
    assert (K : In ((q,tj), z) (combine pvs (vs a))) by exact I. destruct (Q _ _ K) as (A & _). cbn [fst] in A.
    symmetry. exact A.
  - right. exact (IH q I). Qed.

Lemma case_call : forall n k dsts f args f' h h', ins k = false -> find_fn P f = Some h -> find_fn P' f' = Some h' ->
  argrel n (params h) args (params h') -> NoDup (flat_map vs dsts) ->
  (forall v x, In v dsts -> In x (vs v) -> carries (vt' x) = true -> carries (vt v) = true) ->
  (forall a b, In (a,b) (s12_routes h') -> In (ksl (am n) a, ksl (am n) b) (s12_routes h)) ->
  further_ret (s12_routes h') = further_ret (s12_routes h) ->
  (forall F F', typed F -> typed' F' ->
     nodup_b (map snd (filter (fun pa => isx F' (snd pa) && (Nat.ltb 1 (count_ (snd pa) (flat_map vs args)) || moves_ty (vtype F' (snd pa)) (Some (snd (fst pa)))))
                              (combine (params h') (flat_map vs args)))) = false ->
     nodup_b (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa)))))
                              (combine (params h) args))) = false) ->
  done_c n k (SCall dsts f args) [SCall (flat_map vs dsts) f' (flat_map vs args)].
Proof. intros n0 k0 dsts f args f' h h' Hi Hf Hf' Ar Nd Sm Rt Fu Bad O pos AP b D D' F F' x y r r' Fn Fk V0 R St0 T T' DK Hr Hg y1. subst n0 k0.
  set (m1 := SCall (flat_map vs dsts) f' (flat_map vs args)).
  destruct (@ready O pos AP x y F' F b (SCall dsts f args) r D m1 [] [m1] r' D' V0 R St0 T T' DK Hg Hr (or_introl eq_refl) ltac:(intros z [])) as (S1 & R1 & _ & _ & Nb1).
  destruct (@ended_fields P F (tickw y) b (SCall dsts f args) r D) as (_ & _ & _ & _ & A5' & _). cbn zeta in A5'. fold y1 in A5', S1.
  set (x1 := s5_ended P' F' (tickw x) b m1 ([] ++ r') D') in *.
  assert (L : length (fA y1) = length (fA y)) by (rewrite A5'; reflexivity).
  assert (Core : exists F2 y2, s_leaf dt cy (SCall dsts f args) r b F y1 = (F2,y2) /\ typed F2 /\
     exists F2' x2 pos' AP' m', s_leaf dt cx m1 r' b F' x1 = (F2',x2) /\ St m' O pos' AP' x2 y2 /\ FR pos' x2 F2' F2 /\ typed' F2' /\ fnblk x2 = fnblk x1 /\ fcall F2' = S (fcall F')).
  2:{ destruct Core as (F2 & y2 & Ly & T2 & F2' & x2 & pos' & AP' & m' & Lx & S2 & R2 & T2' & Nb & Fc). exists F2, y2. split; [exact Ly|]. split; [exact T2|].
      exists F2', x2, pos', AP'. split.
      - cbn [app]. rewrite walk_step by exact Logic.I. cbn zeta. cbn [app] in Lx. fold m1. change (s5_ended P' F' (tickw x) b m1 r' D') with x1. rewrite Lx. reflexivity.
      - split; [exact (inv_weaken (proj1 S2))|]. split; [exact R2|]. split; [exact T2'|]. split; [congruence|]. cbn [ncl ncs m1]. rewrite Fc. lia. }
  clearbody x1. clear V0 R. rename R1 into R. set (y0 := y) in L, S1.
  destruct (f_id R) as [I' I]. destruct (f_R R) as [HR' HR]. pose proof (st_pos S1) as [PX P0].
  set (n := fcall F). set (n' := fcall F') in *. assert (Hn : tm n' = n) by (symmetry; exact (f_call R)). set (R0 := HRes 0 n). set (Rh := HRes 0 n').
  assert (Ph : phi mv am ins tm Rh = R0) by (cbn [phi Rh]; rewrite Hi, Hn; reflexivity).
  set (ty0 := fpos y1). set (tx0 := fpos x1).
  set (pa := combine (params h) args). set (pa' := combine (params h') (flat_map vs args)).
  set (xs := map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) pa)).
  set (xs' := map snd (filter (fun pa => isx F' (snd pa) && (Nat.ltb 1 (count_ (snd pa) (flat_map vs args)) || moves_ty (vtype F' (snd pa)) (Some (snd (fst pa))))) pa')).
  set (w0 := if nodup_b xs then y1 else with_bad y1).
  set (w1 := fold_left (astep F b ty0 n) pa w0).
  set (w2 := with_E (s10_routes (s12_routes h) (hA n pa) R0) w1).
  set (w3 := tickw w2).
  set (w4 := with_C (mkC R0 ty0 (inr (Some (fpos w3))) None) w3).
  set (pr := fold_left (recv_one R0) dsts (fr_call F, w4)).
  assert (Ly : s_leaf dt cy (SCall dsts f args) r b F y1 = pr).
  { cbn [s_leaf]. unfold cy, call_f. rewrite call_sig0. cbn [call_s]. rewrite Hf. cbv zeta. rewrite filter_holders.
    unfold pr, w4, w3, w2, w1, w0, R0, hA, xs, pa, ty0, n. clear - I. destruct F. simpl in I |- *. subst. reflexivity. }
  (* the generic side *)
  assert (Gr0 : grows y1 w0) by (unfold w0; destruct (nodup_b xs); [apply grows_refl|apply grows_bad]).
  assert (Gr1 : grows w0 w1).
  { unfold w1. generalize pa w0. clear. intro l. induction l as [|[[p pt] a] l IH]; intro w; [apply grows_refl|]. cbn [fold_left].
    eapply grows_trans; [|apply IH]. exact (proj1 (y_astep _ _ _ _ _ _ _ _)). }
  assert (Gr2 : grows w1 w2) by apply grows_E.
  destruct (y_recvs R0 dsts (fr_call F) w4) as (Gr4 & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10). fold pr in Gr4, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10.
  destruct pr as [F2 y2] eqn:Epr. cbn [fst snd] in Gr4, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10.
  exists F2, y2. split; [exact Ly|].
  assert (T2 : typed F2) by (split; [rewrite A7; exact (proj1 T)|rewrite A8; exact (proj2 T)]). split; [exact T2|].
  assert (F3 : fpos w3 = S (fpos y1)).
  { unfold w3. cbn [tickw fpos]. f_equal. rewrite (g_fpos (grows_trans Gr0 (grows_trans Gr1 Gr2))). reflexivity. }
  (* the instance side *)
  set (v0 := if nodup_b xs' then x1 else with_bad x1).
  assert (Sv : St (length (fA y0)) O pos AP v0 w0).
  { unfold v0, w0. destruct (nodup_b xs') eqn:Q'.
    - destruct (nodup_b xs); [exact S1|]. split; [eapply inv_grows; [exact (proj1 S1)|apply grows_bad]|exact (proj2 S1)].
    - assert (Q2 : nodup_b xs = false) by exact (Bad F F' T T' Q'). rewrite Q2. apply st_bad; [|reflexivity]. split; [eapply inv_grows; [exact (proj1 S1)|apply grows_bad]|exact (proj2 S1)]. }
  assert (Fv0 : fpos v0 = fpos x1 /\ fnblk v0 = fnblk x1) by (unfold v0; destruct (nodup_b xs'); split; reflexivity). destruct Fv0 as [Fv0 Bv0].
  assert (Rv : FR pos v0 F' F) by (destruct R; constructor; try assumption; rewrite Fv0; assumption).
  assert (Py : pos tx0 = ty0) by exact PX.
  destruct (@arg_sim F' F b tx0 ty0 n n' (params h) args (params h') Hn Ar AP O pos v0 w0 I I' T T' Rv) as (_ & AP1 & V1 & R1 & E1 & E2).
  { rewrite Fv0. apply le_n. }
  { exact Py. }
  { exact (proj1 Sv). }
  cbn zeta in V1, R1, E1, E2. fold pa pa' in V1, R1, E1, E2. fold w1 in V1.
  set (v1 := fold_left (astep F' b tx0 n') pa' v0) in *.
  set (v2 := with_E (s10_routes (s12_routes h') (hA n' pa') Rh) v1).
  assert (V2 : Inv 0 O pos AP1 v2 w2).
  { unfold w2. eapply inv_grows in V1; [|apply (grows_E w1 (s10_routes (s12_routes h) (hA n pa) R0))].
    apply add_E; [exact V1|]. intros a0 b0 Z. eapply img_dep; [apply (@Images.img_s10 (phi mv am ins tm) eq_refl (am n) (s12_routes h') (s12_routes h) (hA n' pa') (hA n pa) Rh R0)| |exact Z].
    - intros p hd Q. apply hA_look in Q as [Ip ->]. cbn [phi]. rewrite Hn. exact (hA_in n _ _ (arg_names Ar _ Ip)).
    - exact Ph.
    - exact Rt.
    - exact Fu.
    - intros q Iq. apply in_map_iff in Iq as (z & <- & Iz). cbn [snd].
      assert (Ip : In (am n (fst (fst z))) (map (fun pa0 => fst (fst pa0)) pa)).
      { apply (arg_names Ar). apply in_map_iff. exists z. auto. }
      apply in_map_iff in Ip as (z2 & Ez & Iz2). exists (fst (fst z2), HArg 0 n (fst (fst z2))). split.
      + apply in_map_iff. exists z2. auto.
      + cbn [snd phi]. rewrite Hn, Ez. reflexivity.
    - cbn [fE_ with_E]. apply incl_appr, incl_refl. }
  set (v3 := tickw v2).
  assert (V3 : Inv 0 O pos AP1 v3 w3) by (exact (tick_both V2)).
  set (v4 := with_C (mkC Rh tx0 (inr (Some (fpos v3))) None) v3).
  assert (Fx3 : fpos v3 = S (fpos x1)).
  { unfold v3, v2. cbn [tickw fpos with_E]. rewrite E1, Fv0. reflexivity. }
  assert (V4 : Inv 0 O pos AP1 v4 w4).
  { unfold w4. eapply inv_grows in V3; [|apply (grows_C w3 (mkC R0 ty0 (inr (Some (fpos w3))) None))].
    apply add_C; [exact V3| | | |].
    - unfold mapC. cbn [chid clo chi_blk cseq mchi option_map phi Rh]. rewrite Hi, Hn, Py.
      assert (Pp : pos (fpos v3) = fpos w3).
      { pose proof (i_shift V3 (le_n (fpos v3))) as Z. rewrite Z. rewrite Nat.sub_diag. apply Nat.add_0_r. }
      rewrite Pp. cbn [fC with_C]. apply in_app_iff. right. left. reflexivity.
    - cbn [clo]. unfold tx0. lia.
    - exact Logic.I.
    - intros e Ee. injection Ee as <-. cbn [oleb]. lia. }
  set (m := length (fA w4)).
  assert (S4 : St m O pos AP1 v4 w4) by (split; [exact V4|exact (HM_init V4)]).
  assert (G42 : grows w4 y2) by exact Gr4.
  assert (S5 : St m O pos AP1 v4 y2) by (split; [eapply inv_grows; [exact V4|exact G42]|exact (proj2 S4)]).
  assert (T3 : typed F2) by exact T2.
  assert (R2 : FR pos v4 (fr_call F') F2).
  { assert (Lv : fpos v1 <= fpos v4) by (change (fpos v4) with (fpos v3); rewrite Fx3, E1, Fv0; lia).
    assert (R1' : FR pos v4 F' F) by (eapply FR_le; [exact R1|exact Lv]). destruct R1' as [B1 B2 B3 B4 B5 B6 B7 B8 B9 OB].
    constructor; cbn [fr_call ffid fcall fR fdflt fvar fdefd fobj].
    - split; [exact (proj1 B1)|rewrite A1; exact (proj2 B1)].
    - rewrite A4. cbn [fr_call fcall]. rewrite tm_step. unfold n' in Hi. rewrite Hi. f_equal. exact B2.
    - rewrite A5. exact B3.
    - rewrite A6. exact B4.
    - intros u Vu. rewrite A2. exact (B5 u Vu).
    - exact B6.
    - intros u Vu Z. apply A9. exact (B7 u Vu Z).
    - intro o. rewrite A3. exact (B8 o).
    - exact B9.
    - exact OB. }
  assert (I2 : ffid F2 = 0) by (rewrite A1; exact I).
  assert (T4 : typed' (fr_call F')) by exact T'.
  destruct (@recv_all Rh R0 F2 y2 m (fdefd F) dsts (fr_call F') v4 AP1 O pos [] I2 T2 T4 R2 Ph Sm Nd) as (AP' & K).
  { intros u Vu Z. left. exact (f_def R u Vu Z). }
  { intros v Iv. destruct (A10 v Iv) as (B1 & B2 & B3). split; [exact B1|]. split.
    - intro Q. specialize (B2 Q). cbn [fr_call ffid] in B2. rewrite I in B2. exact B2.
    - assert (Ev : vtype (fr_call F) v = vt v) by exact (@vtype_t F v T).
      assert (En : vnodes (fr_call F) v = vnodes F2 v) by (unfold vnodes, vhid; rewrite A1; reflexivity).
      rewrite Ev, En in B3. exact B3. }
  { exact S5. }
  cbn zeta in K. destruct K as (S6 & R3 & T5 & E3 & E4).
  set (pr' := fold_left (recv_one Rh) (flat_map vs dsts) (fr_call F', v4)) in *.
  assert (Lx : s_leaf dt cx (SCall (flat_map vs dsts) f' (flat_map vs args)) r' b F' x1 = pr').
  { cbn [s_leaf]. unfold cx, call_f. rewrite call_sig0. cbn [call_s]. rewrite Hf'. cbv zeta. rewrite filter_holders.
    unfold pr', v4, v3, v2, v1, v0, Rh, hA, xs', pa', tx0, n'. clear - I'. destruct F'. simpl in I' |- *. subst. reflexivity. }
  exists (fst pr'), (snd pr'), pos, AP', m. split; [unfold m1; rewrite Lx; apply surjective_pairing|]. split; [exact S6|]. split; [exact R3|]. split; [exact T5|].
  split; [rewrite E4; change (fnblk v4) with (fnblk v1); rewrite E2; exact Bv0|].
  destruct (y_recvs Rh (flat_map vs dsts) (fr_call F') v4) as (_ & _ & _ & _ & Z & _). exact Z. Qed.

(* ====================== the walk ====================== *)
(** a list may begin where only the instance has a position to take: the generic body has taken that of its first statement already *)
Definition lead (l:list stmt) : Prop := match l with s :: _ => simp s /\ match s with SObj _ _ => False | _ => True end | [] => False end.
Definition ent (l:list stmt) (O:list nat) (pos:nat->nat) (AP:list nat) (x y:facts) (F' F:frame) : Prop :=
  (Inv 1 O pos AP x y /\ FR pos x F' F) \/ (lead l /\ Inv 0 O pos AP (tickw x) (tickw y) /\ FR pos (tickw x) F' F).
Definition walk_ok (n k:nat) (l l':list stmt) : Prop :=
  forall O pos AP b D D' F F' x y, fcall F = n -> fcall F' = k ->
    ent l O pos AP x y F' F -> typed F -> typed' F' -> decls_ok D' D -> b < fnblk x ->
    let py := wy l b D F y in let px := wx l' b D' F' x in
    fcall (fst py) = n + ncl l /\ fcall (fst px) = k + ncl l' /\ exists pos' AP', Inv 1 O pos' AP' (snd px) (snd py) /\ FR pos' (snd px) (fst px) (fst py) /\ typed (fst py) /\ typed' (fst px) /\ fnblk x <= fnblk (snd px).
Definition sub_ (Q:prog) (c:caller) (lp:bool) (l:list stmt) (b:nat) (F:frame) (w:facts) : frame * facts :=
  let i := fnblk w in
  let w := open_blk (Some b) lp (S (fpos w)) w in
  let '(F,w) := walk_list Q dt c (walk_s Q dt c) l i [] F w in (F, close_blk i w).
Lemma sig_ok : forall Q n, WalkCounters.call_ok Q 0 (call_f Q dt false n).
Proof. intros Q n F w v g args b. unfold call_f. rewrite call_sig0. exact (WalkCounters.call_u_ok Q dt 0 F w v g args b). Qed.
Lemma sub_facts : forall Q n lp l b F w, let r := snd (sub_ Q (call_f Q dt false n) lp l b F w) in
  fnblk w < fnblk r /\ (bs (blook r (fnblk w)) = S (fpos w) /\ S (be (blook r (fnblk w))) = fpos r /\ fpos w < fpos r) /\ (forall i, i < fnblk w -> blook r i = blook w i).
Proof. intros Q n lp l b F w. unfold sub_. cbv zeta.
  pose proof (@WalkCounters.walk_list_ok _ Q dt 0 (call_f Q dt false n) l (proj2 (Forall_forall _ _) (fun x _ => WalkCounters.walk_all dt (sig_ok Q n) x))
                (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w)) as [_ E].
  destruct (walk_list Q dt _ _ l (fnblk w) [] F _) as [G u]. cbn [snd] in *.
  pose proof (WalkCounters.ext_nb E) as Nb. cbn [open_blk fnblk] in Nb.
  pose proof (WalkCounters.ext_pos E) as Ps. cbn [open_blk fpos] in Ps.
  assert (K : blook u (fnblk w) = mkB (Some b) lp (S (fpos w)) (S (fpos w))).
  { rewrite (WalkCounters.ext_B E) by (cbn; lia). rewrite blook_open, Nat.eqb_refl. reflexivity. }
  split; [change (fnblk w < fnblk u); lia|]. split.
  - rewrite blook_close, Nat.eqb_refl, K. cbn [bs be close_blk fpos]. split; [reflexivity|]. split; [reflexivity|lia].
  - intros i Hi. rewrite blook_close. destruct (Nat.eqb_spec (fnblk w) i); [lia|]. rewrite (WalkCounters.ext_B E) by (cbn; lia).
    rewrite blook_open. destruct (Nat.eqb_spec (fnblk w) i); [lia|reflexivity]. Qed.

Definition sub_ok (n k:nat) (a a':list stmt) : Prop := forall lp O pos AP b F F' x y, fcall F = n -> fcall F' = k ->
  Inv 1 O pos AP x y -> FR pos x F' F -> typed F -> typed' F' ->
  let py := sub_ P cy lp a b F y in let px := sub_ P' cx lp a' b F' x in
  fcall (fst py) = n + ncl a /\ fcall (fst px) = k + ncl a' /\ exists pos' AP', Inv 0 O pos' AP' (snd px) (snd py) /\ FR pos' (snd px) (fst px) (fst py) /\ typed (fst py) /\ typed' (fst px) /\ fnblk x <= fnblk (snd px).
Lemma sub_of : forall n k a a', walk_ok n k a a' -> sub_ok n k a a'.
Proof. intros n k a a' W lp O pos AP b F F' x y Fn Fk V0 R T T'. unfold sub_. cbv zeta.
  assert (Ni : fnblk y = fnblk x) by (symmetry; exact (i_nb V0)). rewrite Ni.
  pose proof (inv_open (Some b) lp V0) as V1.
  set (x1 := open_blk (Some b) lp (S (fpos x)) x) in *. set (y1 := open_blk (Some b) lp (S (fpos y)) y) in *.
  assert (R1 : FR pos x1 F' F) by (destruct R; constructor; assumption).
  destruct (W (fnblk x :: O) pos AP (fnblk x) [] [] F F' x1 y1 Fn Fk (or_introl (conj V1 R1)) T T' ltac:(intros z []) ltac:(change (fnblk x < S (fnblk x)); lia))
    as (Fc & Fc' & pos' & AP' & V2 & R2 & T2 & T3 & Nb). cbv zeta in Fc, Fc', V2, R2, T2, T3, Nb.
  destruct (wy a (fnblk x) [] F y1) as [G w2]. destruct (wx a' (fnblk x) [] F' x1) as [G' x2]. cbn [fst snd] in *.
  change (fnblk x1) with (S (fnblk x)) in Nb. split; [exact Fc|]. split; [exact Fc'|].
  exists pos', AP'. split; [exact (inv_close V2 ltac:(lia))|]. split.
  { assert (R3 : FR pos' (close_blk (fnblk x) x2) G' G) by (eapply FR_le; [exact R2|cbn; lia]). destruct R3. constructor; assumption. }
  split; [exact T2|]. split; [exact T3|]. change (fnblk x <= fnblk x2). lia. Qed.

(** the declarations of the constituents *)
Lemma alook_cons : forall (A:Type) (u:nat) (a:A) l k, alook_ ((u,a) :: l) k = if Nat.eqb u k then Some a else alook_ l k.
Proof. intros. unfold alook_. cbn [find fst]. destruct (Nat.eqb u k); reflexivity. Qed.
Lemma early_typing : forall F G l u, fty G = fty F -> fret G = fret F -> s5_early P' G l u = s5_early P' F l u.
Proof. intros F G l u A B. unfold s5_early. destruct (last_mention l u) as [s0|]; [|reflexivity]. f_equal.
  apply empties_ext. intro s1. unfold transfers, isx, vtype. rewrite A, B. reflexivity. Qed.
Lemma mentions_decl : forall u t z, mentions (SDecl u t) z = false. Proof. reflexivity. Qed.
Lemma early_decls : forall F (tf:nat -> ty) c tail u, s5_early P' F (map (fun z => SDecl z (tf z)) c ++ tail) u = s5_early P' F tail u.
Proof. intros F tf c tail u. unfold s5_early. assert (E : last_mention (map (fun z => SDecl z (tf z)) c ++ tail) u = last_mention tail u).
  { induction c as [|z c IH]; [reflexivity|]. cbn [map app]. rewrite last_cons, mentions_decl. rewrite IH.
    destruct (existsb (fun m => mentions m u) (map (fun z0 => SDecl z0 (tf z0)) c ++ tail)) eqn:Q; [reflexivity|].
    unfold last_mention. rewrite existsb_app in Q. apply orb_false_iff in Q as [_ Q]. pose proof (@last_app_no [] tail u Q) as Z. cbn in Z. symmetry. exact Z. }
  rewrite E. reflexivity. Qed.
(** [v] declared by the generic body, its constituents by the instance *)
Lemma x_decls : forall (tf:nat -> ty) tail b v py ysq (F0 Fy:frame) (y:facts) c (F' Fx:frame) x AP O pos D' (early_y:bool),
  (forall u, In u c -> In u (vs v)) -> typed' F' -> fty Fx = fty F' -> fret Fx = fret F' -> ysq = fpos y -> py = bs (blook y b) ->
  Inv 1 O pos AP x y -> (early_y = true -> forall u, In u c -> s5_early P' F' tail u = true \/ nev v) ->
  (early_y = false -> In (mkC (HVar 0 v) py (inl b) (Some ysq)) (fC y)) -> ffid Fx = 0 ->
  (forall u s bb, alook_ (fvar Fx) u = Some (bb,s) -> s <= fpos x) ->
  exists F2 x2, wx (map (fun z => SDecl z (tf z)) c ++ tail) b D' Fx x = wx tail b (rev c ++ D') F2 x2 /\
    Inv 1 O pos AP x2 y /\ fpos x2 = fpos x /\ fnblk x2 = fnblk x /\
    ffid F2 = ffid Fx /\ fcall F2 = fcall Fx /\ fR F2 = fR Fx /\ fdflt F2 = fdflt Fx /\ fdefd F2 = fdefd Fx /\ fobj F2 = fobj Fx /\ fty F2 = fty Fx /\ fret F2 = fret Fx /\
    (forall u, alook_ (fvar F2) u = if existsb (Nat.eqb u) c then Some (b, fpos x) else alook_ (fvar Fx) u).
Proof. intros tf tail b v py ysq F0 Fy y c. induction c as [|u c IH]; intros F' Fx x AP O pos D' ey Sub T' A B Eq Ep V0 He Hy If Hb.
  - exists Fx, x. cbn [map app rev existsb]. split; [reflexivity|]. split; [exact V0|]. do 10 (split; [reflexivity|]). intro u; reflexivity.
  - cbn [map app walk_list].
    assert (Early : s5_early P' Fx (map (fun z => SDecl z (tf z)) c ++ tail) u = s5_early P' F' tail u).
    { rewrite early_decls. apply early_typing; assumption. }
    rewrite Early. unfold s5_declare at 1. unfold decl_seq.
    set (e := s5_early P' F' tail u). set (Fx1 := fr_var Fx u (b, fpos x)).
    set (x1 := if e then x else with_C (mkC (vhid Fx u) (bs (blook x b)) (inl b) (Some (fpos x))) x).
    assert (Fx1p : fpos x1 = fpos x /\ fnblk x1 = fnblk x) by (unfold x1; destruct e; split; reflexivity). destruct Fx1p as [P1 N1].
    assert (V1 : Inv 1 O pos AP x1 y).
    { unfold x1. destruct e eqn:Ee; [exact V0|]. destruct (i_bnd V0) as [_ _ _ Bb].
      assert (Px : pos (fpos x) = fpos y) by (rewrite (i_shift V0) by lia; lia).
      apply add_C0; [exact V0| | | |].
      - assert (Ey : ey = false \/ nev v) by (destruct ey; [|left; reflexivity]; destruct (He eq_refl u (or_introl eq_refl)) as [Z|Z]; [unfold e in Ee; congruence|right; exact Z]).
        destruct Ey as [Ey|Ey]; [left|right; right; cbn [chid]; unfold vhid; destruct (in_valid _ _ (Sub u (or_introl eq_refl))) as [Vu Mu]; split; [exact Vu|rewrite Mu; exact Ey]].
        specialize (Hy Ey). unfold mapC. cbn [chid clo chi_blk cseq mchi option_map]. unfold vhid. rewrite If. cbn [phi].
        destruct (in_valid _ _ (Sub u (or_introl eq_refl))) as [_ Mu]. rewrite Mu, Px, <- Eq.
        replace (pos (bs (blook x b))) with py; [exact Hy|]. rewrite Ep, (i_blk V0 b). reflexivity.
      - cbn [clo]. exact (proj1 (Bb b)).
      - cbn. lia.
      - cbn. discriminate. }
    destruct (IH F' Fx1 x1 AP O pos (u :: D') ey (fun z I => Sub z (or_intror I)) T' A B Eq Ep V1
                 (fun H z I => He H z (or_intror I)) Hy If) as (F2 & x2 & W & V2 & E1 & E2 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
    { intros z s0 bb Z. cbn [Fx1 fr_var fvar] in Z. rewrite alook_cons in Z. destruct (Nat.eqb u z).
      - injection Z as _ <-. lia.
      - rewrite P1. exact (Hb z s0 bb Z). }
    exists F2, x2. split.
    { change (wx (map (fun z => SDecl z (tf z)) c ++ tail) b (u :: D') Fx1 x1 = wx tail b (rev (u :: c) ++ D') F2 x2).
      rewrite W. cbn [rev]. rewrite <- app_assoc. reflexivity. }
    split; [exact V2|]. split; [congruence|]. split; [congruence|]. repeat (split; [assumption|]).
    intro z. rewrite G9. cbn [existsb Fx1 fr_var fvar]. rewrite alook_cons, P1, (Nat.eqb_sym u z).
    destruct (Nat.eqb z u), (existsb (Nat.eqb z) c); reflexivity. Qed.

Lemma ex_in : forall u l, existsb (Nat.eqb u) l = true <-> In u l.
Proof. intros u l. rewrite existsb_exists. split; [intros (z & I & E); apply Nat.eqb_eq in E; subst; exact I|intro I; exists u; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma FR_declared : forall pos x y F' F Fx v b, FR pos x F' F -> pos (fpos x) = fpos y ->
  ffid Fx = ffid F' -> fcall Fx = fcall F' -> fR Fx = fR F' -> fdflt Fx = fdflt F' -> fdefd Fx = fdefd F' -> fobj Fx = fobj F' ->
  (forall u, alook_ (fvar Fx) u = if existsb (Nat.eqb u) (vs v) then Some (b, fpos x) else alook_ (fvar F') u) ->
  FR pos x Fx (fr_var F v (b, fpos y)).
Proof. intros pos x y F' F Fx v b [A B C D E G H I J OB] Px Q1 Q2 Q3 Q4 Q5 Q6 Q7. constructor; cbn [fr_var ffid fcall fR fdflt fvar fdefd fobj].
  - rewrite Q1. exact A.
  - rewrite Q2. exact B.
  - rewrite Q3. exact C.
  - rewrite Q4. exact D.
  - intros u Vu. rewrite alook_cons, Q7. destruct (existsb (Nat.eqb u) (vs v)) eqn:Z.
    + apply ex_in in Z. rewrite (vs_mv _ _ Z), Nat.eqb_refl. cbn. unfold pe. cbn. rewrite Px. reflexivity.
    + assert (Ne : mv u <> v). { intro M. unfold InstanceWalkRel.valid in Vu. rewrite M in Vu. apply ex_in in Vu. congruence. }
      destruct (Nat.eqb_spec v (mv u)) as [K|_]; [congruence|]. exact (E u Vu).
  - intros u bb s0 Z. rewrite Q7 in Z. destruct (existsb (Nat.eqb u) (vs v)); [injection Z as _ <-; lia|exact (G u bb s0 Z)].
  - intros u Vu Z. rewrite Q5 in Z. exact (H u Vu Z).
  - intro o. rewrite Q6. exact (I o).
  - intros o bb s0 Z. rewrite Q6 in Z. exact (J o bb s0 Z).
  - intros o Z. rewrite Q6 in Z. exact (OB o Z). Qed.

Lemma ok_decl : forall n k v t (tf:nat -> ty) r r', ~ po v -> xls r r' -> walk_ok n k r r' ->
  walk_ok n k (SDecl v t :: r) (map (fun z => SDecl z (tf z)) (vs v) ++ r').
Proof. intros n k v t tf r r' Np Hr W O pos AP b D D' F F' x y Fn Fk [[V0 R]|[[[] _] _]] T T' DK Lb. cbn zeta. cbn [walk_list].
  unfold s5_declare at 1 2 3. unfold decl_seq. set (ey := s5_early P F r v).
  set (cvy := mkC (vhid F v) (bs (blook y b)) (inl b) (Some (fpos y))). set (y1 := if ey then y else with_C cvy y).
  assert (Gy : grows y y1) by (unfold y1; destruct ey; [apply grows_refl|apply grows_C]).
  assert (V1 : Inv 1 O pos AP x y1) by (eapply inv_grows; eassumption).
  assert (Py : fpos y1 = fpos y /\ blook y1 b = blook y b) by (unfold y1; destruct ey; split; reflexivity). destruct Py as [Py By].
  destruct (f_id R) as [I' I].
  destruct (@x_decls tf r' b v (bs (blook y b)) (fpos y) F F y1 (vs v) F' F' x AP O pos D' ey) as (F2 & x2 & Wk & V2 & E1 & E2 & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9);
    try assumption; try reflexivity; try (symmetry; assumption).
  - auto.
  - rewrite By. reflexivity.
  - intros Ee u Iu. exact (@xl_early F F' r r' v u T T' Iu Np Hr Ee).
  - intro Ee. unfold y1. rewrite Ee. cbn [fC with_C]. apply in_app_iff. right. left. unfold cvy, vhid. rewrite I. reflexivity.
  - intros u s0 bb Z. exact (f_varb R _ Z).
  - rewrite Wk.
    assert (Px : pos (fpos x) = fpos y) by (rewrite (i_shift V0) by lia; lia).
    assert (R2 : FR pos x2 F2 (fr_var F v (b, fpos y))).
    { assert (Q : FR pos x F2 (fr_var F v (b, fpos y))) by (eapply FR_declared; eassumption). eapply FR_le; [exact Q|lia]. }
    assert (DK' : decls_ok (rev (vs v) ++ D') (v :: D)).
    { intros z Z. apply in_app_iff in Z as [Z|Z].
      - apply in_rev in Z. destruct (in_valid _ _ Z) as [Vz Mz]. split; [exact Vz|]. split; [left; symmetry; exact Mz|rewrite Mz; exact Np].
      - destruct (DK z Z) as (A & B & C). split; [exact A|]. split; [right; exact B|exact C]. }
    assert (T2 : typed' F2) by (split; [rewrite G7; exact (proj1 T')|rewrite G8; exact (proj2 T')]).
    destruct (W O pos AP b (v :: D) (rev (vs v) ++ D') (fr_var F v (b, fpos y)) F2 x2 y1 Fn (eq_trans G2 Fk) (or_introl (conj V2 R2)) T T2 DK' ltac:(rewrite E2; exact Lb))
      as (Fc & Fc' & pos' & AP' & V3 & R3 & T3 & T4 & Nb). cbn zeta in *. split; [exact Fc|].
    split; [rewrite Fc'; f_equal; clear; induction (vs v) as [|z c IH]; [reflexivity|exact IH]|].
    exists pos', AP'. split; [exact V3|]. split; [exact R3|]. split; [exact T3|]. split; [exact T4|]. rewrite <- E2. exact Nb. Qed.

(* ---------- a statement with blocks ---------- *)
Definition ws_ok (n k:nat) (s s':stmt) : Prop := forall O pos AP b F F' x y, fcall F = n -> fcall F' = k ->
  Inv 1 O pos AP x y -> FR pos x F' F -> typed F -> typed' F' ->
  let py := walk_s P dt cy s b F y in let px := walk_s P' dt cx s' b F' x in
  fcall (fst py) = n + ncs s /\ fcall (fst px) = k + ncs s' /\ exists pos' AP', Inv 0 O pos' AP' (snd px) (snd py) /\ FR pos' (snd px) (fst px) (fst py) /\ typed (fst py) /\ typed' (fst px) /\ fnblk x <= fnblk (snd px).
Definition comp (s:stmt) : Prop := match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => True | _ => False end.
Lemma ok_comp : forall n k s s' r r', comp s -> comp s' -> Gpr r s [s'] -> xls r r' -> ws_ok n k s s' -> walk_ok (n + ncs s) (k + ncs s') r r' -> walk_ok n k (s :: r) (s' :: r').
Proof. intros n k s s' r r' Cs Cs' Hg Hr Ws W O pos AP b D D' F F' x y Fn Fk En T T' DK Lb. destruct En as [[V0 R]|[[Ls _] _]]; [|destruct s; destruct Cs; destruct Ls]. cbn zeta.
  assert (Ey : wy (s :: r) b D F y = let '(F1,y2) := walk_s P dt cy s b F y in wy r b D F1 (s5_ended P F1 y2 b s r D))
    by (destruct s; try destruct Cs; reflexivity).
  assert (Ex : wx (s' :: r') b D' F' x = let '(F1,x2) := walk_s P' dt cx s' b F' x in wx r' b D' F1 (s5_ended P' F1 x2 b s' r' D'))
    by (destruct s'; try destruct Cs'; reflexivity).
  rewrite Ey, Ex. destruct (Ws O pos AP b F F' x y Fn Fk V0 R T T') as (Fc & Fc' & pos' & AP' & V1 & R1 & T1 & T1' & Nb). cbv zeta in Fc, Fc', V1, R1, T1, T1', Nb.
  destruct (walk_s P dt cy s b F y) as [F1 y2]. destruct (walk_s P' dt cx s' b F' x) as [F1' x2]. cbn [fst snd] in *.
  set (Y := s5_ended P F1 y2 b s r D).
  destruct (@ended_fields P F1 y2 b s r D) as (A1 & A2 & A3 & A4 & _). cbn zeta in A1, A2, A3, A4. fold Y in A1, A2, A3, A4.
  assert (S1 : St (length (fA y2)) O pos' AP' x2 Y).
  { split; [eapply inv_grows; [exact V1|exact A4]|]. exact (HM_init V1). }
  destruct (@st_ended (length (fA y2)) O pos' AP' x2 Y y2 F1' F1 F1 b s' r' D' s r D S1 R1 (fun _ _ => eq_refl) eq_refl DK) as (S2 & R2 & E1 & E2).
  { intros x0 I E. destruct (DK x0 I) as (Vx & _ & Np).
    exact (@ends_img F1 F1' s [s'] r r' [] s' x0 T1 T1' Hg Hr Vx Np (or_introl eq_refl) ltac:(intros z []) E). }
  { apply incl_refl. }
  { exact A3. }
  { exact A1. }
  set (x3 := s5_ended P' F1' x2 b s' r' D') in *.
  assert (Lb' : b < fnblk x3) by lia.
  destruct (W O pos' AP' b D D' F1 F1' x3 Y Fc Fc' (or_introl (conj (inv_weaken (proj1 S2)) R2)) T1 T1' DK Lb') as (Fc2 & Fc3 & pos'' & AP'' & V3 & R3 & T2 & T2' & Nb2).
  cbv zeta in Fc2, Fc3, V3, R3, T2, T2', Nb2. split; [cbn [ncl]; rewrite Nat.add_assoc; exact Fc2|]. split; [cbn [ncl]; rewrite Nat.add_assoc; exact Fc3|]. exists pos'', AP''. split; [exact V3|]. split; [exact R3|]. split; [exact T2|]. split; [exact T2'|]. lia. Qed.
Lemma ncs_blk : forall b, ncs (SBlk b) = ncl b.
Proof. intro b. cbn [ncs]. induction b as [|s r IH]; [reflexivity|]. cbn [ncl]. rewrite <- IH. reflexivity. Qed.
Lemma ncs_loop : forall b, ncs (SLoop b) = ncl b. Proof. exact ncs_blk. Qed.
Lemma ncs_if : forall a b, ncs (SIf a b) = ncl a + ncl b.
Proof. intros a b. rewrite <- !ncs_blk. reflexivity. Qed.
(** a finished block is of the same places in the two walks: its ways out and those around it start where the last position of a group is *)
Lemma block_ways : forall O pos AP x y i p q p' q', Inv 0 O pos AP x y -> i < fnblk x -> ~ In i O ->
  bs (blook x i) = S p /\ S (be (blook x i)) = q -> bs (blook y i) = S p' /\ S (be (blook y i)) = q' ->
  (lastp pos p /\ pos p = p') /\ (lastp pos (pred q) /\ pos (pred q) = pred q') /\ pos q = q' /\ q <= fpos x.
Proof. intros O pos AP x y i p q p' q' V0 L No [B1 E1] [B2 E2]. destruct (i_fend V0) as (_ & _ & _ & (S1 & _ & _)). destruct (i_be V0 L No) as [E3 E4]. destruct (i_bnd V0) as [_ _ _ Bb].
  rewrite (i_blk V0 i) in B2, E2. cbn [mapB bs be] in B2, E2. pose proof (i_bs V0 i (proj1 (Bb i))) as St. rewrite B1 in B2, St. destruct St as [St|St]; [discriminate St|].
  replace (S p - 1) with p in St by lia. pose proof (S1 p). pose proof (S1 (be (blook x i))). subst q q'. cbn [Nat.pred]. unfold lastp. lia. Qed.
Lemma not_open : forall k O pos AP x y i, Inv k O pos AP x y -> fnblk x <= i -> ~ In i O.
Proof. intros k O pos AP x y i V0 L Q. destruct (i_fend V0) as (_ & _ & (W & _) & _). rewrite Forall_forall in W. specialize (W _ Q). lia. Qed.
Lemma FR_same : forall pos x F' F, FR pos x F' F -> forall r, FR pos (with_alt r x) F' F.
Proof. intros pos x F' F R r. eapply FR_le; [exact R|apply le_n]. Qed.
Lemma ws_blk : forall n k a a', sub_ok n k a a' -> ws_ok n k (SBlk a) (SBlk a').
Proof. intros n k a a' H. exact (H false). Qed.
Lemma ws_loop : forall n k a a', sub_ok n k a a' -> ws_ok n k (SLoop a) (SLoop a').
Proof. intros n k a a' Ha O pos AP b F F' x y Fn Fk V0 R T T'. cbv zeta.
  assert (Ey : walk_s P dt cy (SLoop a) b F y = let '(G,w) := sub_ P cy true a b F y in (G, with_alt (Also (fpos y) (fpos w)) w)) by reflexivity.
  assert (Ex : walk_s P' dt cx (SLoop a') b F' x = let '(G,w) := sub_ P' cx true a' b F' x in (G, with_alt (Also (fpos x) (fpos w)) w)) by reflexivity.
  rewrite Ey, Ex, !ncs_loop. destruct (Ha true O pos AP b F F' x y Fn Fk V0 R T T') as (Fc1 & Fc1' & pos1 & AP1 & V1 & R1 & T1 & T1' & N1). cbv zeta in Fc1, Fc1', V1, R1, T1, T1', N1.
  pose proof (sub_facts P (length P) true a b F y) as Sy1. pose proof (sub_facts P' (length P') true a' b F' x) as Sx1. cbv zeta in Sy1, Sx1.
  change (call_f P dt false (length P)) with cy in Sy1. change (call_f P' dt false (length P')) with cx in Sx1.
  destruct (sub_ P cy true a b F y) as [G y1]. destruct (sub_ P' cx true a' b F' x) as [G' x1]. cbn [fst snd] in *.
  destruct Sy1 as (Ly1 & (By1 & Ey1 & Py1) & _), Sx1 as (Lx1 & (Bx1 & Ex1 & Px1) & _). rewrite <- (i_nb V0) in Ly1, By1, Ey1.
  destruct (block_ways V1 Lx1 (not_open V0 (le_n _)) (conj Bx1 Ex1) (conj By1 Ey1)) as ((A1 & A2) & _ & A4 & A5).
  split; [exact Fc1|]. split; [exact Fc1'|]. exists pos1, AP1. split.
  { rewrite <- A4. rewrite <- A2 at 1. apply (inv_way (Also (fpos x) (fpos x1)) V1). split; [lia|exact A1]. }
  split; [exact (FR_same R1 _)|]. split; [exact T1|]. split; [exact T1'|exact N1]. Qed.
Lemma ws_lab : forall n k l a a', sub_ok n k a a' -> ws_ok n k (SLab l a) (SLab l a').
Proof. intros n k l a a' Ha O pos AP b F F' x y Fn Fk V0 R T T'. cbv zeta.
  assert (Ey : walk_s P dt cy (SLab l a) b F y = let '(G,w) := sub_ P cy false a b F y in (G, with_alt (Catch (fnblk y) (ffid G) (Some l) (fpos w)) w)) by reflexivity.
  assert (Ex : walk_s P' dt cx (SLab l a') b F' x = let '(G,w) := sub_ P' cx false a' b F' x in (G, with_alt (Catch (fnblk x) (ffid G) (Some l) (fpos w)) w)) by reflexivity.
  assert (En : ncs (SLab l a) = ncl a /\ ncs (SLab l a') = ncl a') by (split; reflexivity). destruct En as [En En'].
  rewrite Ey, Ex, En, En'. destruct (Ha false O pos AP b F F' x y Fn Fk V0 R T T') as (Fc1 & Fc1' & pos1 & AP1 & V1 & R1 & T1 & T1' & N1). cbv zeta in Fc1, Fc1', V1, R1, T1, T1', N1.
  pose proof (proj1 (sub_facts P' (length P') false a' b F' x)) as Lx1. change (call_f P' dt false (length P')) with cx in Lx1.
  destruct (sub_ P cy false a b F y) as [G y1]. destruct (sub_ P' cx false a' b F' x) as [G' x1]. cbn [fst snd] in *.
  split; [exact Fc1|]. split; [exact Fc1'|]. exists pos1, AP1. split.
  { rewrite <- (inv_here V1), <- (i_nb V0), (proj1 (f_id R1)), (proj2 (f_id R1)).
    apply (inv_way (Catch (fnblk x) 0 (Some l) (fpos x1)) V1). split; [split; [exact Lx1|exact (not_open V0 (le_n _))]|apply le_n]. }
  split; [exact (FR_same R1 _)|]. split; [exact T1|]. split; [exact T1'|exact N1]. Qed.
Lemma ws_if : forall n k a b0 a' b', sub_ok n k a a' -> sub_ok (n + ncl a) (k + ncl a') b0 b' -> ws_ok n k (SIf a b0) (SIf a' b').
Proof. intros n k a b0 a' b' Ha Hb O pos AP b F F' x y Fn Fk V0 R T T'. cbv zeta.
  assert (Ey : walk_s P dt cy (SIf a b0) b F y = let '(G,w) := sub_ P cy false a b F y in
            let '(G2,w2) := sub_ P cy false b0 b G w in (G2, with_alt (Also (fpos y) (fpos w)) (with_alt (Goto (pred (fpos w)) (fpos w2)) w2))) by reflexivity.
  assert (Ex : walk_s P' dt cx (SIf a' b') b F' x = let '(G,w) := sub_ P' cx false a' b F' x in
            let '(G2,w2) := sub_ P' cx false b' b G w in (G2, with_alt (Also (fpos x) (fpos w)) (with_alt (Goto (pred (fpos w)) (fpos w2)) w2))) by reflexivity.
  rewrite Ey, Ex, !ncs_if. destruct (Ha false O pos AP b F F' x y Fn Fk V0 R T T') as (Fc1 & Fc1' & pos1 & AP1 & V1 & R1 & T1 & T1' & N1). cbv zeta in Fc1, Fc1', V1, R1, T1, T1', N1.
  pose proof (sub_facts P (length P) false a b F y) as Sy1. pose proof (sub_facts P' (length P') false a' b F' x) as Sx1. cbv zeta in Sy1, Sx1.
  change (call_f P dt false (length P)) with cy in Sy1. change (call_f P' dt false (length P')) with cx in Sx1.
  destruct (sub_ P cy false a b F y) as [G y1]. destruct (sub_ P' cx false a' b F' x) as [G' x1]. cbn [fst snd] in *.
  destruct (Hb false O pos1 AP1 b G G' x1 y1 Fc1 Fc1' (inv_weaken V1) R1 T1 T1') as (Fc2 & Fc2' & pos2 & AP2 & V2 & R2 & T2 & T2' & N2). cbv zeta in Fc2, Fc2', V2, R2, T2, T2', N2.
  pose proof (sub_facts P (length P) false b0 b G y1) as Sy2. pose proof (sub_facts P' (length P') false b' b G' x1) as Sx2. cbv zeta in Sy2, Sx2.
  change (call_f P dt false (length P)) with cy in Sy2. change (call_f P' dt false (length P')) with cx in Sx2.
  destruct (sub_ P cy false b0 b G y1) as [G2 y2]. destruct (sub_ P' cx false b' b G' x1) as [G2' x2]. cbn [fst snd] in *.
  destruct Sy1 as (Ly1 & (By1 & Ey1 & Py1) & _), Sx1 as (Lx1 & (Bx1 & Ex1 & Px1) & _), Sy2 as (Ly2 & (_ & Ey2 & Py2) & Ky2), Sx2 as (Lx2 & (_ & Ex2 & Px2) & Kx2).
  rewrite <- (Ky2 _ Ly1) in By1, Ey1. rewrite <- (Kx2 _ Lx1) in Bx1, Ex1. rewrite <- (i_nb V0) in Ly1, By1, Ey1.
  destruct (block_ways V2 (Nat.lt_trans _ _ _ Lx1 Lx2) (not_open V0 (le_n _)) (conj Bx1 Ex1) (conj By1 Ey1)) as ((A1 & A2) & (A3 & A3') & A4 & A5).
  split; [rewrite Nat.add_assoc; exact Fc2|]. split; [rewrite Nat.add_assoc; exact Fc2'|].
  exists pos2, AP2. split.
  { assert (M1 : may_note O pos2 x2 (Goto (pred (fpos x1)) (fpos x2))) by (split; [lia|exact A3]).
    pose proof (inv_way (Goto (pred (fpos x1)) (fpos x2)) V2 M1) as V3. cbn [rway] in V3. rewrite A3', (inv_here V2) in V3.
    assert (M2 : may_note O pos2 (with_alt (Goto (pred (fpos x1)) (fpos x2)) x2) (Also (fpos x) (fpos x1))) by (split; [split; [exact Px1|exact A5]|exact A1]).
    pose proof (inv_way (Also (fpos x) (fpos x1)) V3 M2) as V4. cbn [rway] in V4. rewrite A2, A4 in V4. exact V4. }
  split; [exact (FR_same (FR_same R2 _) _)|]. split; [exact T2|]. split; [exact T2'|]. change (fnblk x <= fnblk x2). lia. Qed.

(* ---------- the number of the next call ---------- *)
Definition called (s:stmt) : Prop := match s with SCall _ f _ => find_fn P f <> None | _ => True end.
Lemma leaf_fcall : forall s r b F w, simp s -> called s -> fcall (fst (s_leaf dt cy s r b F w)) = fcall F + ncs s.
Proof. intros s r b F w Sm Cl.
  assert (D : forall (F:frame) w v (f:frame*facts -> frame*facts), (forall z, fcall (fst (f z)) = fcall (fst z)) -> fcall (fst (f (s1_define F w v))) = fcall F).
  { intros F0 w0 v0 f E. rewrite E. apply define_fcall. }
  destruct s; try destruct Sm; cbn [ncs]; rewrite ?Nat.add_0_r; cbn [s_leaf]; try reflexivity; try apply define_fcall.
  - destruct k; try apply define_fcall; cbn zeta; match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end; exact E.
  - match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end; exact E.
  - match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end.
    destruct (decays_ty _ _); exact E.
  - match goal with |- context [s1_define F ?w0 ?v0] => pose proof (define_fcall F w0 v0) as E; destruct (s1_define F w0 v0) end; exact E.
  - unfold cy, call_f. rewrite call_sig0. cbn [call_s]. cbn [called] in Cl. destruct (find_fn P f) as [h|]; [|congruence]. cbv zeta.
    match goal with |- fcall (fst (fold_left (recv_one ?R0) dsts (?F0, ?w0))) = _ => pose proof (y_recvs R0 dsts F0 w0) as K end.
    cbn zeta in K. destruct K as (_ & _ & _ & _ & A4 & _). rewrite A4. cbn [fr_call fcall]. lia. Qed.

(* ---------- all statements ---------- *)
Scheme xst_mind := Minimality for xst Sort Prop with xl_mind := Minimality for xl Sort Prop.
Definition stmt_ok (n k:nat) (s:stmt) (g:list stmt) : Prop :=
  match s with
  | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => exists s', g = [s'] /\ comp s' /\ ws_ok n k s s'
  | SDecl v _ => ~ po v /\ exists tf:nat -> ty, g = map (fun z => SDecl z (tf z)) (vs v)
  | _ => simp s -> done_c n k s g /\ called s end.
Lemma ent_tick : forall s r O pos AP x y F' F, ent (s :: r) O pos AP x y F' F -> Inv 0 O pos AP (tickw x) (tickw y) /\ FR pos (tickw x) F' F /\ fresh_at s pos x.
Proof. intros s r O pos AP x y F' F [[V0 R]|[[Ls Lo] [V0 R]]].
  - split; [exact (tick_both V0)|]. split; [eapply FR_le; [exact R|cbn; lia]|]. unfold fresh_at. destruct s; try exact Logic.I. right. replace (S (fpos x) - 1) with (fpos x) by lia. rewrite !(i_shift V0) by lia. lia.
  - split; [exact V0|]. split; [exact R|]. unfold fresh_at. destruct s; try exact Logic.I. destruct Lo. Qed.
Lemma ok_done : forall n k s g r r', simp s -> done_c n k s g -> called s -> Gpr r s g -> xls r r' -> walk_ok (n + ncs s) (k + ncl g) r r' -> walk_ok n k (s :: r) (g ++ r').
Proof. intros n k s g r r' Sm H Cl Hg Hr W O pos AP b D D' F F' x y Fn Fk En T T' DK Lb. cbn zeta. destruct (ent_tick En) as (V0 & R & St0).
  destruct (H O pos AP b D D' F F' x y r r' Fn Fk V0 R St0 T T' DK Hr Hg) as (F2 & y2 & Ly & T2 & F2' & x2 & pos' & AP' & Lx & V1 & R1 & T2' & Nb & Fk').
  rewrite (@walk_step P cy (walk_s P dt cy) s r b D F y Sm). cbv zeta. rewrite Ly, Lx.
  assert (F3 : fcall F2 = n + ncs s) by (rewrite <- Fn, <- (@leaf_fcall s r b F (s5_ended P F (tickw y) b s r D) Sm Cl), Ly; reflexivity).
  destruct (W O pos' AP' b D D' F2 F2' x2 y2 F3 ltac:(rewrite Fk', Fk; reflexivity) (or_introl (conj V1 R1)) T2 T2' DK ltac:(rewrite Nb; exact Lb)) as (Fc & Fc' & pos'' & AP'' & V2 & R2 & T3 & T3' & Nb2).
  cbv zeta in Fc, Fc', V2, R2, T3, T3', Nb2. split; [cbn [ncl]; rewrite Nat.add_assoc; exact Fc|].
  split; [rewrite Fc'; clear; induction g as [|z g IH]; cbn [ncl app]; lia|]. exists pos'', AP''. split; [exact V2|]. split; [exact R2|]. split; [exact T3|]. split; [exact T3'|]. lia. Qed.

(* ---------- a call that stands for nothing ---------- *)
Hypothesis Static : forall k, ins k = true -> incl (s10_routes [] [] HStat) Xe.
Lemma ok_fill : forall n k s r l' f0 h0, simp s -> (match s with SObj _ _ => False | _ => True end) -> ins k = true -> find_fn P' f0 = Some h0 -> params h0 = [] -> s12_routes h0 = [] ->
  walk_ok n (S k) (s :: r) l' -> walk_ok n k (s :: r) (SCall [] f0 [] :: l').
Proof. intros n k s r l' f0 h0 Sm No Hi Ef Ep Er W O pos AP b D D' F F' x y Fn Fk En T T' DK Lb. cbn zeta. destruct (ent_tick En) as (V0 & R & _).
  rewrite (@walk_step P' cx (walk_s P' dt cx) (SCall [] f0 []) l' b D' F' x Logic.I). cbv zeta.
  assert (Ed : s5_ended P' F' (tickw x) b (SCall [] f0 []) l' D' = tickw x).
  { unfold s5_ended. generalize (tickw x). induction D' as [|u D' IH]; intro w; [reflexivity|]. cbn [fold_left]. replace (ends_here P' F' (SCall [] f0 []) l' u) with false by reflexivity. apply IH. intros z Z. apply DK. right. exact Z. }
  rewrite Ed. destruct (f_id R) as [I' I]. set (Rh := HRes 0 k). set (x1 := tickw x) in *.
  set (x2 := with_C (mkC Rh (fpos x1) (inr (Some (S (fpos x1)))) None) (tickw (with_E (s10_routes [] [] Rh) x1))).
  assert (Lx : s_leaf dt cx (SCall [] f0 []) l' b F' x1 = (fr_call F', x2)).
  { cbn [s_leaf]. unfold cx, call_f. rewrite call_sig0. cbn [call_s]. rewrite Ef, Ep, Er. cbv zeta. cbn [combine filter map fold_left nodup_b]. unfold x2, Rh. rewrite I', <- Fk. reflexivity. }
  rewrite Lx.
  assert (Ph : phi mv am ins tm Rh = HStat) by (cbn [phi Rh]; rewrite Hi; reflexivity).
  assert (V1 : Inv 0 O pos AP (with_E (s10_routes [] [] Rh) x1) (tickw y)).
  { apply add_E0; [exact V0|]. intros a0 b0 Z. eapply img_dep; [apply (@Images.img_s10 (phi mv am ins tm) eq_refl (fun p => p) [] [] [] [] Rh HStat)| |exact Z].
    - intros p hd Q. discriminate Q.
    - exact Ph.
    - intros a1 b1 [].
    - reflexivity.
    - intros q [].
    - eapply incl_tran; [exact (Static Hi)|]. apply incl_appl, incl_refl. }
  pose proof (inv_tick_x V1) as V2.
  assert (V3 : Inv 0 O (lower (fpos x1) pos) AP x2 (tickw y)).
  { unfold x2. apply add_C0; [exact V2|right; left; exact Hi| | |].
    - cbn. lia.
    - exact Logic.I.
    - intros e E. injection E as <-. cbn. lia. }
  pose proof (inv_tick_x V3) as V4.
  assert (R2 : FR (lower (fpos x1) pos) x2 (fr_call F') F).
  { pose proof (FR_le x2 (FR_lower R) ltac:(cbn; lia)) as [B1 B2 B3 B4 B5 B6 B7 B8 B9 OB]. constructor; try assumption. cbn [fr_call fcall]. rewrite tm_step, Fk, Hi, <- Fk. exact B2. }
  destruct (W O _ AP b D D' F (fr_call F') x2 y Fn ltac:(cbn [fr_call fcall]; rewrite Fk; reflexivity) (or_intror (conj (conj Sm No) (conj V4 (FR_le (tickw x2) (FR_lower R2) (Nat.le_succ_diag_r _))))) T T' DK Lb)
    as (Fc & Fc' & pos'' & AP'' & V5 & R5 & T3 & T3' & Nb2). cbv zeta in *. split; [exact Fc|]. split; [cbn [ncl ncs]; rewrite Fc'; lia|]. exists pos'', AP''. auto. Qed.

Theorem walk_sim : forall n k l l', xl n k l l' -> walk_ok n k l l'.
Proof. apply (@xl_mind stmt_ok walk_ok); unfold stmt_ok.
  - intros n k v t t' Ov _. split; [apply done_any, case_obj, Ov|exact Logic.I].
  - intros n k p Sg _. split; [apply done_any, case_set; assumption|exact Logic.I].
  - intros n k p Sg _. split; [apply done_any, case_read; assumption|exact Logic.I].
  - intros n k v kd p Sv Sg _. split; [apply done_any|exact Logic.I]. destruct (kd_eqb kd KR) eqn:Q.
    + assert (kd = KR) by (destruct kd; try discriminate Q; reflexivity). subst kd. apply case_raw_ref; assumption.
    + apply case_ref; try assumption. intros ->. discriminate Q.
  - intros n k v w Ln Nd Ty _. split; [apply done_any, case_copy; assumption|exact Logic.I].
  - intros n k v p sfx pre Ln Sg Nd Pre Ty _. split; [apply done_any, case_load; assumption|exact Logic.I].
  - intros n k p w sfx post Ln Sg Nd Po Ty _. split; [apply done_any, case_store; assumption|exact Logic.I].
  - intros n k w Sw Ex _. split; [apply done_any, case_gst; assumption|exact Logic.I].
  - intros n k v Sv _. split; [apply done_any, case_gld; assumption|exact Logic.I].
  - intros n k v Sv _. split; [apply done_any, (@case_fresh (SLit v) (SLit (rn v)) v); try assumption; try (split; [exact Logic.I|reflexivity]); intros; reflexivity|exact Logic.I].
  - intros n k v c c' Sv _. split; [apply done_any, (@case_fresh (SRaw v c) (SRaw (rn v) c') v); try assumption; try (split; [exact Logic.I|reflexivity]); intros; reflexivity|exact Logic.I].
  - intros n k v kd w Sv Sw _. split; [apply done_any, (@case_fresh (SMng v kd w) (SMng (rn v) kd (rn w)) v); try assumption; try (split; [exact Logic.I|reflexivity]); intros; reflexivity|exact Logic.I].
  - intros n k v u Sv Su _. split; [apply done_any, (@case_move_def (SUnm v u) (SUnm (rn v) (rn u)) v u); try assumption; try (split; [exact Logic.I|reflexivity]); intros; reflexivity|exact Logic.I].
  - intros n k m p Sg _. split; [apply done_any, case_acc; assumption|exact Logic.I].
  - intros n k w Nw Nx _. split; [apply done_any, case_kill; assumption|exact Logic.I].
  - intros n k w _. split; [apply done_any, case_kill_o|exact Logic.I].
  - intros n k r q q' Sr _. split; [apply done_any, (@case_nothing (SRSet r q) (SRSet (rn r) q')); try assumption; try (split; [exact Logic.I|reflexivity]); intros; reflexivity|exact Logic.I].
  - intros n k r q w qs Sr Ln Ex _. split; [apply done_any, case_rput; assumption|exact Logic.I].
  - intros n k v kd r q kqs Sr Ln _. split; [apply done_any, case_rtake; assumption|exact Logic.I].
  - intros n k us Rr _. split; [apply done_any, case_ret; assumption|exact Logic.I].
  - intros n k dsts f args f' h h' Hi Hf Hf' Ar Ln Nd Sm Rt Fu Bad _ _. split; [apply (@case_call n k dsts f args f' h h'); assumption|]. cbn [called]. congruence.
  - intros n k v t tf Np. split; [exact Np|exists tf; reflexivity].
  - intros n k a b0 a' b' Xa IHa Xb IHb. exists (SIf a' b'). split; [reflexivity|]. split; [exact Logic.I|]. apply ws_if; apply sub_of; assumption.
  - intros n k a a' Xa IHa. exists (SLoop a'). split; [reflexivity|]. split; [exact Logic.I|].
    exact (ws_loop (sub_of IHa)).
  - intros n k a a' Xa IHa. exists (SBlk a'). split; [reflexivity|]. split; [exact Logic.I|].
    exact (ws_blk (sub_of IHa)).
  - intros n k l a a' Xa IHa. exists (SLab l a'). split; [reflexivity|]. split; [exact Logic.I|].
    exact (ws_lab l (sub_of IHa)).
  - intros n k l _. split; [apply done_any, case_exit|exact Logic.I].
  - intros n k O pos AP b D D' F F' x y Fn Fk En T T' DK Lb. destruct En as [[V0 R]|[[] _]]. cbn. rewrite !Nat.add_0_r. split; [exact Fn|]. split; [exact Fk|]. exists pos, AP. split; [exact V0|]. split; [exact R|]. split; [exact T|]. split; [exact T'|]. apply le_n.
  - intros n k s g r r' Hs IHs Hg Hr IHr. assert (Hr' : xls r r') by (do 2 eexists; exact Hr). destruct s; cbn [stmt_ok] in IHs;
      try (apply ok_done; [exact Logic.I|exact (proj1 (IHs Logic.I))|exact (proj2 (IHs Logic.I))|exact Hg|exact Hr'|exact IHr]).
    + destruct IHs as (s' & -> & Cs & Ws). cbn [ncl] in IHr. rewrite Nat.add_0_r in IHr. apply (@ok_comp n k _ s'); try assumption; exact Logic.I.
    + destruct IHs as (s' & -> & Cs & Ws). cbn [ncl] in IHr. rewrite Nat.add_0_r in IHr. apply (@ok_comp n k _ s'); try assumption; exact Logic.I.
    + destruct IHs as (s' & -> & Cs & Ws). cbn [ncl] in IHr. rewrite Nat.add_0_r in IHr. apply (@ok_comp n k _ s'); try assumption; exact Logic.I.
    + destruct IHs as (Np & tf & E). rewrite E in IHr |- *. cbn [ncs] in IHr. replace (ncl (map (fun z => SDecl z (tf z)) (vs v))) with 0 in IHr by (clear; induction (vs v) as [|z c IH]; [reflexivity|exact IH]).
      rewrite !Nat.add_0_r in IHr. apply ok_decl; assumption.
    + destruct IHs as (s' & -> & Cs & Ws). cbn [ncl] in IHr. rewrite Nat.add_0_r in IHr. apply (@ok_comp n k _ s'); try assumption; exact Logic.I.
  - intros n k s g r r' Hd Hg Hr IHr. assert (Hr' : xls r r') by (do 2 eexists; exact Hr). destruct Hd as [r0 q q' w Sr|v kd r0 q q' c Sr Sv|v p m m' c Sg Sv Hm Hm'|p w m Sg Hm];
      (apply ok_done; [exact Logic.I|apply done_any|exact Logic.I|exact Hg|exact Hr'|exact IHr]).
    + apply case_put_data.
    + apply case_take_data, Sv.
    + apply (@case_load_data v p m m' c); assumption.
    + apply case_store_data; assumption.
  - intros n k s r l' f0 h0 Sm No Hi Ef Ep Er _ IH. eapply ok_fill; eassumption.
  Qed.
End Walk.

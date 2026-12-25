(** InstanceAccept.v -- a generic body and its instance: [instance_frame_ok]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule FactMaps CrossEdges CrossRoutes InstanceFrame LeadsMap InstanceWalkRel InstanceWalk DataVars.
From Staccato Require ModuleInline.
Import ListNotations.
Set Implicit Arguments.

Section Final.
Context {TB:Table}.
Variables (vs : nat -> list nat) (mv : nat -> nat).
Hypothesis vs_mv : forall v x, In x (vs v) -> mv x = v.
Hypothesis vs_nodup : forall v, NoDup (vs v).
Hypothesis vs_ne : forall v, vs v <> [].
Variable am : nat -> nat -> nat.
Hypothesis am_own : forall p, am 0 p = mv p.
(** the calls that stand for nothing in the generic body, and what they say of immortal storage *)
Variables (ins : nat -> bool) (tm : nat -> nat) (Xe : list edge).
Hypothesis tm_zero : tm 0 = 0.
Hypothesis tm_one : tm 1 = 1.
Hypothesis tm_step : forall t, tm (S t) = if ins t then tm t else S (tm t).
Hypothesis Static : forall k, ins k = true -> incl (s10_routes [] [] HStat) Xe.
Variable nev : nat -> Prop.
Variables (ob po : nat -> Prop).
Variables (P P':prog) (dt:nat -> bool) (g g':fn).
Abbreviation ti := (infer P g).
Abbreviation ti' := (infer P' g').

(** the instance [g'] of the generic body [g] *)
Record instance_rel_ : Prop := {
  io_params : exists tf:nat -> ty, params g' = flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) (params g);
  (* a parameter has not the name of an object *)
  io_pars : forall p, In p (map fst (params g)) -> ~ po p;
  io_body : xl vs am ins nev ob po P P' ti ti' (ret g) (ret g') 1 1 (body g) (body g');
  (* the routes of the instance are the product of those of the generic signature over the constituents *)
  io_prod : forall a b a' b', In (a,b) (s12_routes g) -> ksl mv a' = a -> ksl mv b' = b ->
              CrossRoutes.valid (map fst (params g')) a' -> CrossRoutes.valid (map fst (params g')) b' -> In (a',b') (s12_routes g');
  io_further : further_ret (s12_routes g') = further_ret (s12_routes g);
  (* what stands for data holds no reference and none is made through it *)
  io_off : forall v u, nev v -> In u (vs v) -> carries (tlookup (vars ti') u) = false /\ offl u P' ti' (ret g') (body g') }.

(** what [Xe] says is so in the generic body, which has the holder of immortal storage *)
Hypothesis Xe_in : forall a b, In (a,b) Xe -> depends (fE_ (fst (fst (facts_of P dt false g)))) a b.
Hypothesis St_in : forall t, ins t = true -> In (mkC HStat 0 (inr None) None) (fC (fst (fst (facts_of P dt false g)))).
Lemma fhom_ext : forall (x y:facts) p1 p2 cv img pos, (forall h, p1 h = p2 h) -> fhom x y p1 cv img pos -> fhom x y p2 cv img pos.
Proof. intros x y p1 p2 cv img pos E [M1 M2 M3 M4 M5 M6 Mbr Mbk Mst M7 M8 M9 M10 M11 Mc M12 M13 M14 M15 M16].
  assert (N : forall n, FactMaps.nm p1 n = FactMaps.nm p2 n) by (intro n; unfold FactMaps.nm; rewrite E; reflexivity).
  constructor; try assumption.
  - intros a b I. rewrite <- !N. exact (M8 a b I).
  - intros c I. rewrite <- E. exact (M9 c I).
  - intros h I. destruct (M14 h I) as (h' & A & B & C & D). exists h'. split; [exact A|]. split; [exact B|]. split; [rewrite <- N; exact C|exact D]. Qed.

Lemma prefix_trans : forall a b c, is_prefix a b = true -> is_prefix b c = true -> is_prefix a c = true.
Proof. induction a as [|x a IH]; intros [|y b] [|z c] H K; cbn in *; try discriminate; try reflexivity.
  apply andb_prop in H as [A B]. apply andb_prop in K as [C D]. apply Nat.eqb_eq in A, C. subst. rewrite Nat.eqb_refl. exact (IH b c B D). Qed.
Lemma prefix_both : forall a b c, is_prefix a c = true -> is_prefix b c = true -> is_prefix a b = true \/ is_prefix b a = true.
Proof. induction a as [|x a IH]; intros [|y b] c H K; cbn in *; auto. destruct c as [|z c]; [discriminate|].
  apply andb_prop in H as [A B]. apply andb_prop in K as [C D]. apply Nat.eqb_eq in A, C. subst. rewrite Nat.eqb_refl. cbn. exact (IH b c B D). Qed.

(** the invariant of two finished walks is the map of facts that acceptance needs *)
Definition statc : cover := mkC HStat 0 (inr None) None.
Definition cvm (pos:nat->nat) (c:cover) : cover := if idle ins (chid c) then statc else mapC mv am ins tm pos c.
Lemma idle_phi : forall h, idle ins h = true -> phi mv am ins tm h = HStat.
Proof. intros [| | | | |f t] H; try discriminate H. cbn in *. rewrite H. reflexivity. Qed.
Lemma dep_all : forall (E F:list edge) a b, (forall u v, In (u,v) E -> depends F u v) -> depends (E ++ F) a b -> depends F a b.
Proof. intros E F a b H D. induction D as [u v I|u|u v w _ IH1 _ IH2]; [|apply rt_refl|eapply rt_trans; eassumption]. unfold edge_rel in I. apply in_app_iff in I as [I|I]; [exact (H _ _ I)|apply rt_step; exact I]. Qed.
Lemma inv_wmap : forall pos AP x y, Inv vs mv am ins tm Xe nev 0 [] pos AP x y -> wmap x y pos (fun i => i) (fun f => f).
Proof. intros pos AP x y V0. destruct (i_fend V0) as (_ & _ & (_ & A & B) & (S1 & S2 & _)).
  assert (Pf : pos (fpos x) = fpos y) by exact (inv_here V0).
  assert (On : forall p q, lastp pos p -> lastp pos q -> pos p = pos q -> p = q).
  { intros p q Lp Lq E. unfold lastp in *. destruct (lt_eq_lt_dec p q) as [[G|G]|G]; [|exact G|]; exfalso; pose proof (i_mono V0 G); lia. }
  assert (Bk : forall i, bs (blook y i) = pos (bs (blook x i)) /\ be (blook y i) = pos (be (blook x i))) by (intro i; rewrite (i_blk V0 i); split; reflexivity).
  constructor.
  - intros p L. pose proof (S1 p). pose proof (i_mono V0 (Nat.le_succ_diag_r p)). pose proof (i_mono V0 L). unfold lastp. lia.
  - intros p q I. exact (proj2 (A _ I)).
  - intros p q I. exact (proj2 (A _ I)).
  - intros p f l I. exact (proj2 (A _ I)).
  - intros i f l q I. split; [exact (proj2 (proj2 (A _ I)))|exact (Bk i)].
  - intros p q H. exact (i_mono V0 H).
  - intros p Lp [I|(f & l & I)]; destruct (B _ I) as (p0 & _ & L0 & E & Q); rewrite (On _ _ Lp L0 (eq_sym E)); exact Q.
  - intros p q Lp I. destruct (B _ I) as (p0 & q0 & _ & L0 & E & Q). rewrite (On _ _ Lp L0 (eq_sym E)). exists q0. exact Q.
  - intros b L. assert (Lb : b < fnblk x) by (destruct (Nat.lt_ge_cases b (fnblk x)) as [G|G]; [exact G|rewrite (i_fresh V0 G) in L; discriminate L]).
    split; [rewrite (i_blk V0 b); exact L|]. destruct (i_be V0 Lb (fun z => z)) as [_ Be]. pose proof (S1 (be (blook x b))) as S3. pose proof (S2 b Lb) as S4.
    destruct (i_bnd V0) as [_ _ _ Bb]. destruct (i_bs V0 b (proj1 (Bb b))) as [E|E]; [lia|]. pose proof (S1 (pred (bs (blook x b)))) as S5. unfold lastp.
    replace (S (pred (bs (blook x b)))) with (bs (blook x b)) in * by lia. replace (bs (blook x b) - 1) with (pred (bs (blook x b))) in E by lia.
    split; [lia|]. split; [lia|]. split; [exact S4|exact (Bk b)]. Qed.
Lemma inv_fhom : forall pos AP x y, (forall a b, In (a,b) Xe -> depends (fE_ y) a b) -> (forall t, ins t = true -> In statc (fC y)) ->
  (forall c f u, relied x c -> chid c = HVar f u -> In u (vs (mv u)) -> ~ nev (mv u)) -> Inv vs mv am ins tm Xe nev 0 [] pos AP x y ->
  fhom x y (phi mv am ins tm) (cvm pos) (fun h h' => hrel mv am ins tm pos h h' /\ nth_error AP (hown h) = Some (hown h') /\
                       (forall i j, nth_error AP i = Some j -> hown h < i -> hown h' < j)) pos.
Proof. intros pos AP x y Xy Sy Nx V0.
  assert (Bl : forall i, blook y i = mapB pos (blook x i)) by exact (i_blk V0).
  assert (Cl : forall i, pos (be (blook x i)) < pos (S (be (blook x i)))).
  { intro i. destruct (Nat.lt_ge_cases i (fnblk x)) as [L|L]; [destruct (i_be V0 L (fun z => z)) as [_ Z]; exact Z|]. rewrite (i_fresh V0 L). exact (i_one V0). }
  pose proof (inv_wmap V0) as Wm.
  constructor.
  - exact (fun p q H => i_mono V0 H).
  - symmetry. exact (i_nb V0).
  - intro i. rewrite Bl. reflexivity.
  - intro i. rewrite Bl. reflexivity.
  - intro i. rewrite Bl. reflexivity.
  - intro i. rewrite Bl. reflexivity.
  - intros p a H. exact (leads_map Wm H).
  - intros b Lb Ly. destruct (w_loop Wm b Lb) as (_ & Le & _ & _ & _ & Ee). rewrite Ee in Ly. exact (w_left Wm Le Ly).
  - intros h bo so Ih Hb Ns Sm. change (In (stay_mark (bo, pos so)) (falt y)) in Sm. destruct (i_fend V0) as (_ & _ & (_ & _ & Sk) & _). destruct (Sk _ Sm) as (p & Lp & Sp & Ep & Ip). cbn [pend fst snd] in Ep, Ip.
    destruct (i_H V0 h Ih) as (h' & _ & _ & _ & _ & Sb). pose proof (Sb bo so Hb Ns) as Ss.
    replace so with p; [exact Ip|]. destruct (lt_eq_lt_dec p so) as [[G|G]|G]; [|exact G|]; exfalso.
    + destruct Ss as [Z|Ss]; [lia|]. assert (Q : p <= so - 1) by lia. pose proof (i_mono V0 Q). lia.
    + destruct Sp as [Z|Sp]; [lia|]. assert (Q : so <= p - 1) by lia. pose proof (i_mono V0 Q). lia.
  - exact (i_bad V0).
  - intros a b I. exact (@dep_all Xe (fE_ y) _ _ Xy (i_E V0 a b I)).
  - intros c Rc. assert (I : In c (fC x)) by (destruct Rc as (h & _ & Dc); exact (proj1 Dc)). unfold cvm. destruct (idle ins (chid c)) eqn:Q; [split; [destruct (chid c) as [| | | | |f0 t0]; try discriminate Q; exact (Sy t0 Q)|symmetry; exact (idle_phi _ Q)]|]. destruct (i_C V0 c I) as [Z|Z]; [split; [exact Z|reflexivity]|]. destruct Z as [Z|Z]; [congruence|]. exfalso. destruct (chid c) as [| |f1 u| | |] eqn:Ec; try exact Z. exact (Nx c f1 u Rc Ec (proj1 Z) (proj2 Z)).
  - intros c a I R. unfold cvm. destruct (idle ins (chid c)); [reflexivity|]. unfold cov_end in *. cbn [mapC chi_blk fst] in *. destruct (chi_blk c) as [i|e]; cbn [mchi fst] in *.
    + rewrite Bl. cbn [mapB be reaches] in *. apply Nat.leb_le in R. apply Nat.leb_le. exact (i_mono V0 R).
    + destruct e as [e|]; cbn [option_map reaches] in *; [|reflexivity]. apply Nat.leb_le in R. apply Nat.leb_le. exact (i_mono V0 R).
  - intros c b I R. unfold cvm. destruct (idle ins (chid c)); [reflexivity|]. rewrite Bl. cbn [mapB be]. pose proof (Cl b) as K.
    assert (Z : forall e, S (be (blook x b)) <= e -> S (pos (be (blook x b))) <= pos e).
    { intros e L. pose proof (i_mono V0 L). lia. }
    unfold cov_end in *. cbn [mapC chi_blk fst] in *. destruct (chi_blk c) as [i|e]; cbn [mchi fst] in *.
    + rewrite Bl. cbn [mapB be reaches] in *. apply Nat.leb_le in R. apply Nat.leb_le. exact (Z _ R).
    + destruct e as [e|]; cbn [option_map reaches] in *; [|reflexivity]. apply Nat.leb_le in R. apply Nat.leb_le. exact (Z _ R).
  - intros c a I Lc. unfold cvm. destruct (idle ins (chid c)); [unfold cov_lo, statc; cbn [clo]; lia|]. unfold cov_lo in *. cbn [mapC clo]. exact (i_mono V0 Lc).
  - intros c b I L. unfold cvm. destruct (idle ins (chid c)); [rewrite Bl; unfold cov_lo in *; cbn; pose proof (i_mono V0 (p:=1) (q:=bs (blook x b)) ltac:(lia)); pose proof (i_one V0); lia|]. rewrite Bl. cbn [mapB bs mapC clo].
    destruct (i_bnd V0) as [_ _ _ Bb]. destruct (i_bs V0 b (proj1 (Bb b))) as [E|E]; [unfold cov_lo in L; lia|].
    unfold cov_lo in *. cbn [mapC clo]. assert (clo c <= bs (blook x b) - 1) by lia. pose proof (i_mono V0 H). lia.
  - intros c h bo so Ic Ih Hb Ns La. unfold cvm. destruct (idle ins (chid c)); [reflexivity|]. destruct (i_H V0 h Ih) as (h' & _ & _ & _ & _ & Sb). pose proof (Sb bo so Hb Ns) as St.
    pose proof (Cl bo) as K. unfold cov_end in *. cbn [mapC chi_blk cseq] in *.
    assert (Q : forall (e:option nat) (s:option nat), later (e,s) (Some (be (blook x bo)), Some so) = true ->
               later (option_map pos e, option_map pos s) (Some (pos (be (blook x bo))), Some (pos so)) = true).
    { intros [e|] s; cbn [later option_map]; [|auto]. intro H. apply orb_true_iff in H as [H|H]; apply orb_true_iff.
      - left. apply Nat.ltb_lt in H. apply Nat.ltb_lt. assert (S (be (blook x bo)) <= e) by lia. pose proof (i_mono V0 H0). lia.
      - apply andb_prop in H as [E1 E2]. apply Nat.eqb_eq in E1. subst e. destruct s as [s|]; cbn [option_map] in *; [|discriminate E2].
        apply Nat.ltb_lt in E2. destruct St as [St|St]; [lia|]. assert (s <= so - 1) by lia. pose proof (i_mono V0 H) as M.
        right. apply andb_true_iff. split; [apply Nat.eqb_refl|]. apply Nat.ltb_lt. lia. }
    rewrite Bl. cbn [mapB be]. destruct (chi_blk c) as [i|e]; cbn [mchi] in *.
    + rewrite Bl. cbn [mapB be]. exact (Q (Some (be (blook x i))) (cseq c) La).
    + exact (Q e (cseq c) La).
  - intros h I. destruct (i_H V0 h I) as (h' & I' & R & Own & Ord & _). exists h'. split; [exact I'|]. split; [auto|].
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7). split; [exact R5|]. split; [exact R6|]. split; [exact R7|]. split; [exact R1|rewrite R3; auto].
  - intros i a h h' Na I I' (R & Own & Ord). destruct (i_A V0 _ Na) as (j & a' & N1 & N2 & (A1 & A2 & A3 & A4)).
    destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7). exists j, a'. split; [exact N2|]. split; [exact A1|]. split.
    { unfold s4_overlap. intro O. apply andb_prop in O as [O1 O2]. apply andb_true_iff. split.
      - assert (K : abase a = hbase h) by (revert O1; destruct (abase a), (hbase h); cbn; try discriminate; try reflexivity;
          intro K; apply andb_prop in K as [K1 K2]; apply Nat.eqb_eq in K1, K2; congruence).
        rewrite A2, R2, K. destruct (mb mv (hbase h)); cbn; rewrite ?Nat.eqb_refl; reflexivity.
      - rewrite R3. apply orb_true_iff in O2 as [O2|O2].
        + apply orb_true_iff. left. exact (prefix_trans _ _ _ A3 O2).
        + apply orb_true_iff. exact (prefix_both _ _ _ A3 O2). }
    split; [rewrite R4; exact (A4 (htr h))|]. intro L. exact (Ord i j N1 L).
  - exact (proj1 (proj2 (i_fend V0))). Qed.

(* ====================== the whole body ====================== *)
Definition open_w : facts := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0)).
Lemma inv_start : Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] open_w open_w.
Proof. constructor.
  - auto.
  - reflexivity.
  - auto.
  - intros q Q. change (fpos open_w) with 1 in *. lia.
  - auto.
  - reflexivity.
  - intro i. unfold mapB. destruct (blook open_w i); reflexivity.
  - intros i L. change (1 <= i) in L. unfold open_w, blook. cbn. destruct i; [lia|reflexivity].
  - intros i B. destruct (bs (blook open_w i)) eqn:E; [left; reflexivity|right; lia].
  - intros i L N. change (i < 1) in L. exfalso. apply N. left. lia.
  - auto.
  - split; [reflexivity|]. split; [reflexivity|]. split; [split; [constructor; [cbn; lia|constructor]|split; intros z []]|].
    split; [intro p; lia|]. split; [intros i L; assert (i = 0) as -> by (cbn in L; lia); apply le_n|intro Z; discriminate Z].
  - intros a b [].
  - intros c [<-|[<-|[]]]; cbn; auto.
  - reflexivity.
  - intros i a H. destruct i; discriminate H.
  - intros h [].
  - lia.
  - constructor.
    + intros a [].
    + intros h [].
    + intros c [<-|[<-|[]]]; cbn; repeat split; try lia; try (intros e E; injection E as <-; exact Logic.I); try exact Logic.I.
    + intro i. unfold open_w, blook. cbn. destruct i; cbn; lia. Qed.

Definition dstep (Q:prog) (h:fn) (Fw:frame*facts) (p:nat*ty) : frame*facts :=
  let '(F,w) := Fw in let '(F,w) := s5_declare F w 0 (bs (blook w 0) - 1) (fst p) (s5_early Q F (body h) (fst p)) in (fr_def F (fst p), w).
Lemma declare_fold : forall Q h F w, declare_params Q h 0 F w = fold_left (dstep Q h) (params h) (F,w).
Proof. reflexivity. Qed.
(** what the declarations of the parameters leave *)
Record PS (x y:facts) (F' F:frame) : Prop := {
  ps_inv : Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x y;
  ps_fr : FR vs mv tm ob (fun p => p) x F' F;
  ps_pos : fpos x = 1 /\ fpos y = 1;
  ps_T : typed (infer P g) (ret g) F;
  ps_T' : typed (infer P' g') (ret g') F';
  ps_blk : blook x 0 = mkB None false 1 1 /\ blook y 0 = mkB None false 1 1;
  ps_nb : fnblk x = 1;
  ps_call : fcall F = 1 /\ fcall F' = 1 }.

(* ---------- the constituents of one parameter are declared ---------- *)
Lemma PS_consts : forall v (tf:nat -> ty) (y:facts) c x F' (early':nat -> bool),
  (forall u, In u c -> In u (vs v)) -> Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x y -> fpos x = 1 -> blook x 0 = mkB None false 1 1 -> ffid F' = 0 ->
  (forall u G, fty G = fty F' -> fret G = fret F' -> s5_early P' G (body g') u = early' u) ->
  (forall u, In u c -> early' u = false -> In (mkC (HVar 0 v) 1 (inl 0) (Some 0)) (fC y) \/ nev v) ->
  exists F2 x2, fold_left (dstep P' g') (map (fun u => (u, tf u)) c) (F',x) = (F2,x2) /\
    Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x2 y /\ fpos x2 = 1 /\ fnblk x2 = fnblk x /\ (forall i, blook x2 i = blook x i) /\
    ffid F2 = ffid F' /\ fcall F2 = fcall F' /\ fR F2 = fR F' /\ fdflt F2 = fdflt F' /\ fobj F2 = fobj F' /\ fty F2 = fty F' /\ fret F2 = fret F' /\
    (forall z, alook_ (fvar F2) z = if existsb (Nat.eqb z) c then Some (0,0) else alook_ (fvar F') z) /\
    (forall z, smem_ z (fdefd F2) = true -> In z c \/ smem_ z (fdefd F') = true).
Proof. intros v tf y c. induction c as [|u c IH]; intros x F' early' Sub V0 Px Bx If Ea Hy.
  - exists F', x. cbn. split; [reflexivity|]. split; [exact V0|]. split; [exact Px|]. do 9 (split; [reflexivity|]). split; [intro z; reflexivity|]. intros z Z. right. exact Z.
  - cbn [map fold_left]. unfold dstep at 2. cbn [fst].
    assert (Sq : bs (blook x 0) - 1 = 0) by (rewrite Bx; reflexivity).
    rewrite (Ea u F' eq_refl eq_refl). unfold s5_declare. rewrite Sq.
    set (x1 := if early' u then x else with_C (mkC (vhid F' u) (bs (blook x 0)) (inl 0) (Some 0)) x).
    set (F1 := fr_def (fr_var F' u (0,0)) u).
    assert (V1 : Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x1 y).
    { unfold x1. destruct (early' u) eqn:E; [exact V0|]. apply add_C0; [exact V0| | | |].
      - destruct (Hy u (or_introl eq_refl) E) as [Hv|Hv]; [left|right; right; cbn [chid]; unfold vhid; split; [unfold InstanceWalkRel.valid; rewrite (vs_mv _ _ (Sub u (or_introl eq_refl))); exact (Sub u (or_introl eq_refl))|rewrite (vs_mv _ _ (Sub u (or_introl eq_refl))); exact Hv]]. unfold mapC, vhid. cbn [chid clo chi_blk cseq mchi option_map]. rewrite If. cbn [phi].
        rewrite (vs_mv _ _ (Sub u (or_introl eq_refl))), Bx. exact Hv.
      - rewrite Bx. cbn. lia.
      - cbn. lia.
      - cbn. discriminate. }
    assert (Q : fpos x1 = 1 /\ fnblk x1 = fnblk x /\ (forall i, blook x1 i = blook x i)) by (unfold x1; destruct (early' u); repeat split; exact Px).
    destruct Q as (Q1 & Q2 & Q3).
    destruct (IH x1 F1 early' (fun z I => Sub z (or_intror I)) V1 Q1 ltac:(rewrite Q3; exact Bx) If Ea (fun z I => Hy z (or_intror I)))
      as (F2 & x2 & E & V2 & A1 & A2 & A3 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
    exists F2, x2. split; [exact E|]. split; [exact V2|]. split; [exact A1|]. split; [congruence|]. split; [intro i; rewrite A3; apply Q3|].
    do 7 (split; [assumption|]). split.
    + intro z. rewrite B8. cbn [existsb F1 fr_def fr_var fvar]. rewrite alook_cons, (Nat.eqb_sym u z). destruct (Nat.eqb z u), (existsb (Nat.eqb z) c); reflexivity.
    + intros z Z. destruct (B9 z Z) as [K|K]; [left; right; exact K|]. cbn [F1 fr_def fr_var fdefd] in K. unfold smem_ in K. cbn [existsb] in K.
      apply orb_true_iff in K as [K|K]; [left; left; symmetry; apply Nat.eqb_eq; exact K|right; exact K]. Qed.

Lemma PS_all : instance_rel_ -> forall (tf:nat -> ty) ps x y F' F, (forall pt, In pt ps -> ~ po (fst pt)) -> PS x y F' F ->
  exists F2' x2 F2 y2, fold_left (dstep P' g') (flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) ps) (F',x) = (F2',x2) /\
    fold_left (dstep P g) ps (F,y) = (F2,y2) /\ PS x2 y2 F2' F2.
Proof. intros IO tf ps. induction ps as [|[v t] ps IH]; intros x y F' F Pp S0.
  - exists F', x, F, y. auto.
  - destruct S0 as [V0 R [Px Py] T T' [Bx By] Nb Fc].
    cbn [flat_map fst]. rewrite fold_left_app. cbn [fold_left].
    assert (Sq : bs (blook y 0) - 1 = 0) by (rewrite By; reflexivity).
    set (ey := s5_early P F (body g) v).
    set (cvy := mkC (vhid F v) (bs (blook y 0)) (inl 0) (Some 0)).
    set (y1 := if ey then y else with_C cvy y). set (F1 := fr_def (fr_var F v (0,0)) v).
    assert (Ed : dstep P g (F,y) (v,t) = (F1,y1)).
    { unfold dstep, s5_declare. cbn [fst]. rewrite Sq. reflexivity. }
    rewrite Ed. destruct (f_id R) as [I' I].
    assert (V1 : Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x y1) by (eapply inv_grows; [exact V0|unfold y1; destruct ey; [apply grows_refl|apply grows_C]]).
    destruct (@PS_consts v tf y1 (vs v) x F' (fun u => s5_early P' F' (body g') u)) as (G' & x2 & E & V2 & A1 & A2 & A3 & B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9);
      try assumption; try (intros; assumption).
    { intros u G K1 K2. apply early_typing; assumption. }
    { intros u Iu Ee. assert (Ey : ey = false \/ nev v).
      { destruct ey eqn:Z; [|left; reflexivity]. assert (s5_early P' F' (body g') u = true \/ nev v).
        { exact (@xl_early _ vs am ins nev ob po P P' (infer P g) (infer P' g') (ret g) (ret g') F F' (body g) (body g') v u T T' Iu (Pp (v,t) (or_introl eq_refl)) (ex_intro _ 1 (ex_intro _ 1 (io_body IO))) Z). }
        destruct H as [H|H]; [congruence|right; exact H]. }
      destruct Ey as [Ey|Ey]; [left|right; exact Ey]. unfold y1. rewrite Ey. cbn [fC with_C]. apply in_app_iff. right. left. unfold cvy, vhid. rewrite I, By. reflexivity. }
    rewrite E.
    apply (IH x2 y1 G' F1); [intros pt I0; exact (Pp pt (or_intror I0))|].
    constructor.
    + exact V2.
    + destruct R as [C1 C2 C3 C4 C5 C6 C7 C8 C9 OB]. constructor; cbn [F1 fr_def fr_var ffid fcall fR fdflt fvar fdefd fobj].
      * split; [rewrite B1; exact I'|exact I].
      * rewrite B2. exact C2.
      * rewrite B3. exact C3.
      * rewrite B4. exact C4.
      * intros z Vz. rewrite alook_cons, B8. destruct (existsb (Nat.eqb z) (vs v)) eqn:Z.
        -- apply ex_in in Z. rewrite (vs_mv _ _ Z), Nat.eqb_refl. reflexivity.
        -- assert (Ne : mv z <> v). { intro M. unfold InstanceWalkRel.valid in Vz. rewrite M in Vz. apply ex_in in Vz. congruence. }
           destruct (Nat.eqb_spec v (mv z)) as [K|_]; [congruence|]. exact (C5 z Vz).
      * intros z bb s0 Z. rewrite B8 in Z. rewrite A1. destruct (existsb (Nat.eqb z) (vs v)); [injection Z as _ <-; lia|]. specialize (C6 z bb s0 Z). lia.
      * intros z Vz Z. unfold smem_. cbn [existsb]. apply orb_true_iff. destruct (B9 z Z) as [K|K].
        -- left. rewrite (vs_mv _ _ K). apply Nat.eqb_refl.
        -- right. exact (C7 z Vz K).
      * intro o. rewrite B5. exact (C8 o).
      * intros o bb s0 Z. rewrite B5 in Z. rewrite A1. specialize (C9 o bb s0 Z). rewrite Px in C9. exact C9.
      * intros o Z. rewrite B5 in Z. exact (OB o Z).
    + split; [exact A1|]. unfold y1. destruct ey; exact Py.
    + exact T.
    + destruct T' as [U1 U2]. split; congruence.
    + split; [rewrite A3; exact Bx|]. unfold y1. destruct ey; exact By.
    + congruence.
    + split; [exact (proj1 Fc)|]. rewrite B2. exact (proj2 Fc). Qed.

(* ---------- the arguments ---------- *)
Definition astp (F:frame) (w:facts) (pa:nat*hid) : facts :=
  with_E (s3_copy (nodes (snd pa)) (vnodes F (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w).
Lemma args_consts : forall v (y:facts) c x F', (forall u, In u c -> In u (vs v)) -> ffid F' = 0 -> Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x y ->
  In (mkC (par v) 0 (inr None) None) (fC y) -> incl (s3_copy (nodes (par v)) (nodes (HVar 0 v))) (fE_ y) ->
  let x2 := fold_left (astp F') (map (fun u => (u, par u)) c) x in Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x2 y /\ fpos x2 = fpos x /\ fnblk x2 = fnblk x.
Proof. intros v y c. induction c as [|u c IH]; intros x F' Sub If V0 Cy Ey; cbn zeta; cbn [map fold_left]; [auto|].
  pose proof (vs_mv _ _ (Sub u (or_introl eq_refl))) as Mu.
  assert (V1 : Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] (astp F' x (u, par u)) y).
  { unfold astp. cbn [fst snd]. apply add_E.
    - apply add_C; [exact V0| | | |].
      + unfold mapC, par. cbn [chid clo chi_blk cseq mchi option_map phi]. rewrite tm_zero, am_own, Mu. exact Cy.
      + cbn. lia.
      + exact Logic.I.
      + cbn. intros e Q. injection Q as <-. exact Logic.I.
    - intros a0 b0 Z. eapply img_dep; [apply img_copy| |exact Z].
      assert (Q1 : map (FactMaps.nm (phi mv am ins tm)) (nodes (par u)) = nodes (par v)) by (unfold par; change (map (FactMaps.nm (phi mv am ins tm)) (nodes (HArg 0 0 u))) with (nodes (HArg 0 (tm 0) (am (tm 0) u))); rewrite tm_zero, am_own, Mu; reflexivity).
      assert (Q2 : map (FactMaps.nm (phi mv am ins tm)) (vnodes F' u) = nodes (HVar 0 v)).
      { unfold vnodes, vhid. rewrite If. change (map (FactMaps.nm (phi mv am ins tm)) (nodes (HVar 0 u))) with (nodes (HVar 0 (mv u))). rewrite Mu. reflexivity. }
      rewrite Q1, Q2. exact Ey. }
  destruct (IH (astp F' x (u, par u)) F' (fun z I => Sub z (or_intror I)) If V1 Cy Ey) as (V2 & A & B).
  cbn zeta in V2, A, B. split; [exact V2|]. split; assumption. Qed.
Lemma args_all : forall (tf:nat -> ty) ps x y F' F, ffid F' = 0 -> ffid F = 0 -> Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x y ->
  let x2 := fold_left (astp F') (map (fun p:nat*ty => (fst p, par (fst p))) (flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) ps)) x in
  let y2 := fold_left (astp F) (map (fun p:nat*ty => (fst p, par (fst p))) ps) y in
  Inv vs mv am ins tm Xe nev 1 [0] (fun p => p) [] x2 y2 /\ fpos x2 = fpos x /\ fnblk x2 = fnblk x.
Proof. intros tf ps. induction ps as [|[v t] ps IH]; intros x y F' F If' If V0; cbn zeta; cbn [flat_map map fold_left fst]; [auto|].
  rewrite map_app, fold_left_app, map_map. cbn [fst].
  set (y1 := astp F y (v, par v)).
  assert (Gy : grows y y1) by (unfold y1, astp; eapply grows_trans; [apply grows_C|apply grows_E]).
  assert (Cy : In (mkC (par v) 0 (inr None) None) (fC y1)) by (unfold y1, astp; cbn [fC with_E with_C fst snd]; apply in_app_iff; right; left; reflexivity).
  assert (Ey : incl (s3_copy (nodes (par v)) (nodes (HVar 0 v))) (fE_ y1)).
  { unfold y1, astp. cbn [fE_ with_E with_C fst snd]. apply incl_appr. unfold vnodes, vhid. rewrite If. apply incl_refl. }
  destruct (@args_consts v y1 (vs v) x F' (fun z I => I) If' (inv_grows V0 Gy) Cy Ey) as (V1 & A & B). cbn zeta in V1, A, B.
  destruct (IH (fold_left (astp F') (map (fun u => (u, par u)) (vs v)) x) y1 F' F If' If V1) as (V2 & C & D). cbn zeta in V2, C, D.
  split; [exact V2|]. split; congruence. Qed.

(** an instance of an accepted generic body is accepted *)
Lemma rel_fhom : instance_rel_ -> exists cv img pos, fhom (fst (fst (facts_of P' dt false g'))) (fst (fst (facts_of P dt false g))) (CrossRoutes.phi mv (phi mv am ins tm)) cv img pos.
Proof. intro IO.
  destruct (io_params IO) as (tf & Ep).
  assert (M : exists cv img pos, fhom (fst (fst (facts_of P' dt false g'))) (fst (fst (facts_of P dt false g))) (CrossRoutes.phi mv (phi mv am ins tm)) cv img pos).
  { pose proof Xe_in as Xi. pose proof St_in as Si.
    assert (No : forall c f u, relied (fst (fst (facts_of P' dt false g'))) c -> chid c = HVar f u -> In u (vs (mv u)) -> ~ nev (mv u)).
    { intros c f u (h & Ih & Dc) Ec Iu N. destruct (io_off IO u N Iu) as [Tu Ou]. exact (@data_behind _ u P' dt g' h c f Tu Ou Ih Dc Ec). }
    revert Xi Si No. unfold facts_of. cbv zeta. fold open_w.
    set (F0' := new_fr P' g' 0 (Some HRet) [fname g'] (0,0)). set (F0 := new_fr P g 0 (Some HRet) [fname g] (0,0)).
    assert (S0 : PS open_w open_w F0' F0).
    { constructor.
      - exact inv_start.
      - constructor; cbn [F0 F0' new_fr ffid fcall fR fdflt fvar fdefd fobj]; try (split; reflexivity); try reflexivity; try (intros; reflexivity); try (intros; discriminate); try (symmetry; exact tm_one).
        intros o Z. exfalso. exact (Z eq_refl).
      - split; reflexivity.
      - split; reflexivity.
      - split; reflexivity.
      - split; reflexivity.
      - reflexivity.
      - split; reflexivity. }
    destruct (@PS_all IO tf (params g) _ _ _ _ (fun pt I0 => io_pars IO (in_map fst _ _ I0)) S0) as (F2' & x2 & F2 & y2 & Ex & Ey & S2).
    rewrite !declare_fold, Ey, Ep, Ex. rewrite !filter_all.
    destruct S2 as [V2 R2 [Px Py] T T' [Bx By] Nb Fc]. destruct (f_id R2) as [I' I].
    destruct (@args_all tf (params g) x2 y2 F2' F2 I' I V2) as (V3 & A3 & B3). cbn zeta in V3, A3, B3.
    set (xa := fold_left (astp F2') (map (fun p:nat*ty => (fst p, par (fst p))) (flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) (params g))) x2) in *.
    set (ya := fold_left (astp F2) (map (fun p:nat*ty => (fst p, par (fst p))) (params g)) y2) in *.
    change (fold_left (fun w pa => with_E (s3_copy (nodes (snd pa)) (vnodes F2' (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w))
              (map (fun p:nat*ty => (fst p, HArg 0 0 (fst p))) (flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) (params g))) x2) with xa.
    change (fold_left (fun w pa => with_E (s3_copy (nodes (snd pa)) (vnodes F2 (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w))
              (map (fun p:nat*ty => (fst p, HArg 0 0 (fst p))) (params g)) y2) with ya.
    assert (R3 : FR vs mv tm ob (fun p => p) xa F2' F2) by (eapply FR_le; [exact R2|lia]).
    assert (DK : decls_ok vs mv po (map fst (flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) (params g))) (map fst (params g))).
    { intros u Iu. apply in_map_iff in Iu as (z & <- & Iz). apply in_flat_map in Iz as (pt & Ipt & Iz). apply in_map_iff in Iz as (u0 & <- & Iu0). cbn [fst].
      split; [unfold InstanceWalkRel.valid; rewrite (vs_mv _ _ Iu0); exact Iu0|]. rewrite (vs_mv _ _ Iu0). split; [apply in_map; exact Ipt|exact (io_pars IO (in_map fst _ _ Ipt))]. }
    pose proof (@walk_sim _ vs mv am ins tm Xe tm_step vs_mv vs_nodup vs_ne nev ob po P P' dt (infer P g) (infer P' g') (ret g) (ret g') Static 1 1 (body g) (body g') (io_body IO)) as W.
    destruct (W [0] (fun p => p) [] 0 (map fst (params g)) (map fst (flat_map (fun pt => map (fun u => (u, tf u)) (vs (fst pt))) (params g))) F2 F2' xa ya
                (proj1 Fc) (proj2 Fc) (or_introl (conj V3 R3)) T T' DK ltac:(rewrite B3, Nb; lia)) as (_ & _ & pos & AP & V4 & Rz & _ & _ & Nb4).
    cbv zeta in V4, Rz, Nb4. unfold walk_body. unfold cy, cx in V4, Rz, Nb4.
    destruct (walk_list P dt (call_f P dt false (length P)) (walk_s P dt (call_f P dt false (length P))) (body g) 0 (map fst (params g)) F2 ya) as [G y4].
    destruct (walk_list P' dt (call_f P' dt false (length P')) (walk_s P' dt (call_f P' dt false (length P'))) (body g') 0 _ F2' xa) as [G' x4].
    cbn [fst snd] in *. intros Xi Si No.
    assert (L4 : 0 < fnblk x4) by lia. pose proof (inv_close V4 L4) as V5.
    do 3 eexists. eapply fhom_ext; [|exact (@inv_fhom _ _ _ _ Xi Si No V5)].
    intros [| |f v|f o|f t p|f t]; try reflexivity. destruct f as [|f]; [destruct t; [cbn; rewrite tm_zero, am_own; reflexivity|reflexivity]|reflexivity]. }
  exact M. Qed.
Theorem instance_rel_ok_ : instance_rel_ -> frame_ok P dt false false g -> frame_ok P' dt false false g'.
Proof. intro IO. destruct (io_params IO) as (tf & Ep). destruct (rel_fhom IO) as (cv & img0 & pos & M).
  apply (@instance_frame _ P P' dt g g' mv (phi mv am ins tm) cv img0 pos).
  - intros q Iq. rewrite Ep in Iq. apply in_map_iff in Iq as (z & <- & Iz). apply in_flat_map in Iz as (pt & Ipt & Iz).
    apply in_map_iff in Iz as (u & <- & Iu). cbn [fst]. rewrite (vs_mv _ _ Iu). apply in_map. exact Ipt.
  - intros p Ip. apply in_map_iff in Ip as ([p0 t0] & <- & Ipt). cbn [fst].
    destruct (vs p0) as [|u r] eqn:E; [destruct (vs_ne E)|]. exists u. split.
    + rewrite Ep. apply in_map_iff. exists (u, tf u). split; [reflexivity|]. apply in_flat_map. exists (p0,t0). split; [exact Ipt|].
      cbn [fst]. rewrite E. left. reflexivity.
    + apply (vs_mv p0). rewrite E. left. reflexivity.
  - exact (io_prod IO).
  - exact (io_further IO).
  - exact M. Qed.
(** the same of an evaluation root, of whose routes nothing is asked *)
Theorem instance_rel_root_ : instance_rel_ -> frame_ok P dt false true g -> frame_ok P' dt false true g'.
Proof. intros IO F. destruct (rel_fhom IO) as (cv & img0 & pos & M). unfold frame_ok in *. destruct (facts_of P dt false g) as [[y By] Ry]. destruct (facts_of P' dt false g') as [[x Bx] Rx]. cbn [fst] in M.
  split; [exact (hom_accept M (proj1 F))|discriminate]. Qed.
End Final.
(** the instance of a generic body: for some names that objects have in it, and that of these no variable has beside *)
Definition instance_rel {TB:Table} (vs:nat -> list nat) (mv:nat -> nat) (am:nat -> nat -> nat) (ins:nat -> bool) (nev:nat -> Prop) (P P':prog) (g g':fn) : Prop :=
  exists ob po, instance_rel_ vs mv am ins nev ob po P P' g g'.
Theorem instance_rel_ok : forall {TB:Table} (vs:nat -> list nat) (mv:nat -> nat), (forall v x, In x (vs v) -> mv x = v) -> (forall v, NoDup (vs v)) ->
  (forall v, vs v <> []) -> forall am:nat -> nat -> nat, (forall p, am 0 p = mv p) -> forall (ins:nat -> bool) (tm:nat -> nat) (Xe:list edge),
  tm 0 = 0 -> tm 1 = 1 -> (forall t, tm (S t) = if ins t then tm t else S (tm t)) -> (forall k, ins k = true -> incl (s10_routes [] [] HStat) Xe) ->
  forall (nev:nat -> Prop) (P P':prog) (dt:nat -> bool) (g g':fn), (forall a b, In (a,b) Xe -> depends (fE_ (fst (fst (facts_of P dt false g)))) a b) ->
  (forall t, ins t = true -> In (mkC HStat 0 (inr None) None) (fC (fst (fst (facts_of P dt false g))))) ->
  instance_rel vs mv am ins nev P P' g g' -> frame_ok P dt false false g -> frame_ok P' dt false false g'.
Proof. intros TB vs mv A B C am Ao ins tm Xe T0 T1 Ts St nev P P' dt g g' Xi Si (ob & po & IO). apply (@instance_rel_ok_ TB vs mv A B C am Ao ins tm Xe) with (nev := nev) (ob := ob) (po := po); assumption. Qed.
Theorem instance_rel_root : forall {TB:Table} (vs:nat -> list nat) (mv:nat -> nat), (forall v x, In x (vs v) -> mv x = v) -> (forall v, NoDup (vs v)) ->
  (forall v, vs v <> []) -> forall am:nat -> nat -> nat, (forall p, am 0 p = mv p) -> forall (ins:nat -> bool) (tm:nat -> nat) (Xe:list edge),
  tm 0 = 0 -> tm 1 = 1 -> (forall t, tm (S t) = if ins t then tm t else S (tm t)) -> (forall k, ins k = true -> incl (s10_routes [] [] HStat) Xe) ->
  forall (nev:nat -> Prop) (P P':prog) (dt:nat -> bool) (g g':fn), (forall a b, In (a,b) Xe -> depends (fE_ (fst (fst (facts_of P dt false g)))) a b) ->
  (forall t, ins t = true -> In (mkC HStat 0 (inr None) None) (fC (fst (fst (facts_of P dt false g))))) ->
  instance_rel vs mv am ins nev P P' g g' -> frame_ok P dt false true g -> frame_ok P' dt false true g'.
Proof. intros TB vs mv A B C am Ao ins tm Xe T0 T1 Ts St nev P P' dt g g' Xi Si (ob & po & IO). apply (@instance_rel_root_ TB vs mv A B C am Ao ins tm Xe) with (nev := nev) (ob := ob) (po := po); assumption. Qed.

(** the relation where a callee's parameters are renamed as the body's own variables are, no variable is left out, and each call stands for one *)
Definition no_ins : nat -> bool := fun _ => false.
Definition instance_of {TB:Table} (vs:nat -> list nat) (mv:nat -> nat) (P P':prog) (g g':fn) : Prop :=
  instance_rel vs mv (fun _ => mv) no_ins (fun _ => False) P P' g g'.
Theorem instance_same_ok : forall {TB:Table} (vs:nat -> list nat) (mv:nat -> nat), (forall v x, In x (vs v) -> mv x = v) -> (forall v, NoDup (vs v)) ->
  (forall v, vs v <> []) -> forall am, (forall p, am 0 p = mv p) -> forall nev P P' (dt:nat -> bool) g g', instance_rel vs mv am no_ins nev P P' g g' -> frame_ok P dt false false g -> frame_ok P' dt false false g'.
Proof. intros TB vs mv A B C am Ao nev P P' dt g g' IO F.
  eapply instance_rel_ok with (am := am) (ins := no_ins) (Xe := []) (tm := fun t => t); try eassumption; try reflexivity; try discriminate. intros a b []. Qed.
Theorem instance_frame_ok : forall {TB:Table} (vs:nat -> list nat) (mv:nat -> nat), (forall v x, In x (vs v) -> mv x = v) -> (forall v, NoDup (vs v)) ->
  (forall v, vs v <> []) -> forall P P' (dt:nat -> bool) g g', instance_of vs mv P P' g g' -> frame_ok P dt false false g -> frame_ok P' dt false false g'.
Proof. intros TB vs mv A B C P P' dt g g' IO. intro F. eapply (instance_same_ok A B C) with (am := fun _ => mv); [reflexivity|exact IO|exact F]. Qed.

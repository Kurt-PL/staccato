(** WalkRecords.v -- the walk side of the node agreement.  [fend] gets only entries for accesses that are appended (no destructor pairs: [no_dtor]),
    and every leaf statement of [s_leaf] appends the records that [RecordSteps] asks for. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule CallContract WalkCounters WalkRel TraceSem RecordDefs RecordStatement RecordSteps.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** what [fend] and [fA] do from [w] to [w'] *)
Definition Fx (w w':facts) : Prop :=
  nacc w <= nacc w' /\ app_of (fA w) (fA w') /\ app_of (fH w) (fH w') /\
  exists l, fend w' = l ++ fend w /\ Forall (fun p => nacc w <= fst p < nacc w') l.
Definition Bnd (w:facts) : Prop := Forall (fun p => fst p < nacc w) (fend w).
Lemma fx_refl : forall w, Fx w w.
Proof. intro w. split; [apply le_n|]. split; [apply app_refl|]. split; [apply app_refl|]. exists []. split; [reflexivity|constructor]. Qed.
Lemma fx_trans : forall a b c, Fx a b -> Fx b c -> Fx a c.
Proof. intros a b c (L1 & A1 & H1 & l1 & E1 & F1) (L2 & A2 & H2 & l2 & E2 & F2). split; [lia|]. split; [eapply app_trans; eassumption|].
  split; [eapply app_trans; eassumption|]. exists (l2 ++ l1). split; [rewrite E2, E1, app_assoc; reflexivity|].
  apply Forall_app. split; [eapply Forall_impl; [|exact F2]|eapply Forall_impl; [|exact F1]]; intros p; cbn; lia. Qed.
Lemma fx_bnd : forall w w', Bnd w -> Fx w w' -> Bnd w'.
Proof. intros w w' B (L & _ & _ & l & E & F). unfold Bnd in *. rewrite E. apply Forall_app. split.
  - eapply Forall_impl; [|exact F]. intros p; cbn; lia.
  - eapply Forall_impl; [|exact B]. intros p; cbn; lia. Qed.
(** operations that leave the accesses, the holds and [fend] *)
Lemma fx_same : forall w w', fA w' = fA w -> fH w' = fH w -> fend w' = fend w -> Fx w w'.
Proof. intros w w' A0 H E. unfold Fx, nacc. rewrite A0, H, E. split; [apply le_n|]. split; [apply app_refl|]. split; [apply app_refl|].
  exists []. split; [reflexivity|constructor]. Qed.
End WithTable.
Ltac same := apply fx_same; reflexivity.
Section WithTable.
Context {TB:Table}.
Lemma fx_E : forall w e, Fx w (with_E e w). Proof. intros. same. Qed.
Lemma fx_C : forall w c, Fx w (with_C c w). Proof. intros. same. Qed.
Lemma fx_bad : forall w, Fx w (with_bad w). Proof. intros. same. Qed.
Lemma fx_tick : forall w, Fx w (tickw w). Proof. intros. same. Qed.
Lemma fx_frame : forall w, Fx w (new_frame w). Proof. intros. same. Qed.
Lemma fx_open : forall w a b c, Fx w (open_blk a b c w). Proof. intros. same. Qed.
Lemma fx_alt : forall r w, Fx w (with_alt r w). Proof. intros. same. Qed.
Lemma fx_close : forall w i, Fx w (close_blk i w). Proof. intros. same. Qed.
Lemma fx_acc : forall w b p m, Fx w (acc w b p m).
Proof. intros. unfold acc, with_A, Fx, nacc. cbn. rewrite length_app. split; [lia|]. split; [apply app_one|]. split; [apply app_refl|].
  exists []. split; [reflexivity|constructor]. Qed.
Lemma fx_hold : forall w r p t n b bo own, Fx w (s4_hold w r p t n b bo own).
Proof. intros. unfold s4_hold, with_H, Fx, nacc. cbn. split; [lia|]. split; [apply app_refl|]. split; [apply app_one|].
  exists []. split; [reflexivity|constructor]. Qed.
Lemma fx_preserved : preserved Fx.
Proof. constructor. exact fx_refl. exact fx_trans. exact fx_E. exact fx_C. exact fx_bad. exact fx_tick. exact fx_frame. exact fx_open. exact fx_close.
  exact fx_acc. exact fx_hold. intros w ij _. apply fx_same; reflexivity.
  intros w f o c. eapply fx_trans; [apply fx_acc|]. apply fx_same; reflexivity. Qed.
Lemma fx_fold : forall (A:Type) (f:facts -> A -> facts), (forall w x, Fx w (f w x)) -> forall l w, Fx w (fold_left f l w).
Proof. exact (pr_fold fx_preserved). Qed.
Lemma fx_moveread : forall F w v d, Fx w (s9_moveread F w v d).
Proof. exact (pr_moveread fx_preserved). Qed.
Lemma fx_define : forall F w v, Fx w (snd (s1_define F w v)).
Proof. exact (pr_define fx_preserved). Qed.
Lemma fx_put : forall F w u d c b, Fx w (s3_put F w u d c b).
Proof. exact (pr_put fx_preserved). Qed.
Lemma fx_ended : forall P F w b st rest D, Fx w (s5_ended P F w b st rest D).
Proof. exact (pr_ended fx_preserved). Qed.
Definition cfx : caller -> Prop := caller_pr Fx.
Lemma fx_leaf : forall c, cfx c -> forall st rest b F w, Fx w (snd (s_leaf no_dtor c st rest b F w)).
Proof. exact (pr_leaf fx_preserved). Qed.
Lemma body_fx : forall P c, cfx c -> forall l b D F w, Fx w (snd (walk_list P no_dtor c (walk_s P no_dtor c) l b D F w)).
Proof. intros P c Hc l. exact (body_pr fx_preserved P Hc l). Qed.
Lemma all_wfx : forall P c, cfx c -> forall s, compound s = true -> forall b F w, Fx w (snd (walk_s P no_dtor c s b F w)).
Proof. intros P c Hc s. exact (all_wpr fx_preserved P Hc s). Qed.
Lemma fx_params : forall P h i G w, Fx w (snd (declare_params P h i G w)).
Proof. exact (pr_params fx_preserved). Qed.
Lemma call_fx : forall P stop d, cfx (call_s P no_dtor stop d).
Proof. exact (call_pr fx_preserved). Qed.

(* ====================================================================================================================================
   the records of the leaf statements
   ==================================================================================================================================== *)
(** the block where the object of the locus was declared contains the position [q] *)
Definition BornOk (W:facts) (q:nat) (born:option (nat*nat)) : Prop :=
  match born with Some (bo,_) => bs (blook W bo) <= q <= be (blook W bo) | None => True end.

(** [w0]: the facts of the walk when the access is made; [w1]: those after the statement; [W]: any later ones *)
Lemma has_of : forall w0 w1 W q b p md, Bnd w0 -> fpos w0 = q -> fend w1 = fend w0 -> app_of (fA (acc w0 b p md)) (fA w1) -> Fx w1 W ->
  Has W q (nacc w1) (nacc w0) b p md.
Proof. intros w0 w1 W q b p md B P E A0 (L & A1 & _ & l & El & Fl).
  assert (N0 : nth_error (fA (acc w0 b p md)) (nacc w0) = Some (mkA q b p md)).
  { unfold acc, with_A, nacc. cbn [fA]. rewrite nth_error_app2 by apply le_n. rewrite Nat.sub_diag, P. reflexivity. }
  assert (Lt : nacc w0 < nacc w1).
  { unfold nacc at 2. apply nth_error_Some. destruct A0 as (x & ->). rewrite nth_error_app1; [congruence|].
    apply nth_error_Some. congruence. }
  split; [exact Lt|]. split.
  - destruct A0 as (x & Ex). destruct A1 as (y & ->). assert (N1 : nth_error (fA w1) (nacc w0) = Some (mkA q b p md)).
    { rewrite Ex, nth_error_app1; [exact N0|apply nth_error_Some; congruence]. }
    rewrite nth_error_app1; [exact N1|apply nth_error_Some; congruence].
  - rewrite El, E. assert (G : forall (x y:list (nat*(nat*nat))) j, Forall (fun p0 => fst p0 <> j) x -> alook_ (x ++ y) j = alook_ y j).
    { intros x y j. induction 1 as [|[a v] r H _ IH]; [reflexivity|]. unfold alook_ in *. cbn [app find fst] in *.
      destruct (Nat.eqb_spec a j); [contradiction|exact IH]. }
    rewrite G by (eapply Forall_impl; [|exact Fl]; intros a Ha; cbn in Ha; lia).
    rewrite <- (app_nil_r (fend w0)). rewrite G; [reflexivity|]. eapply Forall_impl; [|exact B]. intros a Ha; cbn in Ha; lia. Qed.

Lemma holds_of : forall W q m b p n kk bb born own w1, Fx w1 W -> In (mkH q b p kk n bb born own) (fH w1) -> BornOk W q born ->
  Has W q m own b p (md_of kk) -> Holds W q m b p n kk.
Proof. intros W q m b p n kk bb born own w1 (_ & _ & (x & E) & _) I0 Bo H. exists (mkH q b p kk n bb born own).
  split; [rewrite E; apply in_or_app; left; exact I0|]. repeat (split; [reflexivity|]). split; [exact Bo|exact H]. Qed.

Definition decays (a d:option ty) (kk:kd) : Prop :=
  exists k1 s1 s2, a = Some (TRef k1 s1) /\ d = Some (TRef kk s2) /\ kx k1 = true /\ kd_decays k1 kk = true /\ kk <> KR.

(** a value of the variable [u] goes where a value of type [dest] is wanted, into the node [c] *)
Lemma put_rec : forall F w0 u dest c b W kk, Bnd w0 -> Fx (s3_put F w0 u dest c b) W -> decays (vtype F u) dest kk ->
  let w1 := s3_put F w0 u dest c b in
  BornOk W (fpos w0) (Some (born_var F w0 u)) ->
  Holds W (fpos w0) (nacc w1) (BVar (ffid F) u) [star] (put_node c) kk /\
  exists j, Has W (fpos w0) (nacc w1) j (BVar (ffid F) u) [star] (md_of kk).
Proof. intros F w0 u dest c b W kk B X (k1 & s1 & s2 & T1 & T2 & Kx1 & Kd & Nr) w1 Bo.
  set (wE := with_E (of_value dest (put_edges (vnodes F u) c)) w0).
  assert (E1 : w1 = s4_hold (acc wE (BVar (ffid F) u) [star] (md_of kk)) (BVar (ffid F) u) [star] kk (put_node c) b (Some (born_var F w0 u)) (nacc wE)).
  { unfold w1, s3_put, s1_decay, born_var. fold wE. rewrite T1, T2. destruct k1; try discriminate Kx1; destruct kk; try discriminate Kd; try contradiction; reflexivity. }
  assert (H : Has W (fpos w0) (nacc w1) (nacc wE) (BVar (ffid F) u) [star] (md_of kk)).
  { apply (@has_of wE w1 W (fpos w0)); try reflexivity; [exact B| | |exact X].
    - rewrite E1. reflexivity.
    - rewrite E1. apply app_refl. }
  split; [|eauto]. eapply holds_of with (w1 := w1); [exact X| |exact Bo|exact H].
  rewrite E1. unfold s4_hold, with_H. cbn [fH fpos acc with_A]. apply in_or_app. right. left. reflexivity. Qed.

(** the facts with only the accesses (and holds) numbered in [lo, hi): the others are replaced by one of another position *)
Definition trim (lo hi q:nat) (W:facts) : facts :=
  Rule.mkF (fpos W) (fnf W) (fnblk W) (fblk W) (fE_ W) (fC W) (repeat (mkA (S q) BStat [] MR) lo ++ skipn lo (firstn hi (fA W)))
      (filter (fun h => Nat.leb lo (hown h) && Nat.ltb (hown h) hi) (fH W)) (fend W) (fbad W) (falt W).
Lemma trim_nth : forall lo hi q W j, lo <= j -> j < hi -> nth_error (fA (trim lo hi q W)) j = nth_error (fA W) j.
Proof. intros lo hi q W j A B. cbn [trim fA]. rewrite nth_error_app2; rewrite repeat_length; [|exact A]. rewrite nth_error_skipn. replace (lo + (j - lo)) with j by lia.
  rewrite nth_error_firstn. destruct (Nat.ltb_spec j hi); [reflexivity|lia]. Qed.
Lemma trim_in : forall lo hi q W j x, nth_error (fA (trim lo hi q W)) j = Some x -> apos x = q -> lo <= j /\ j < hi /\ nth_error (fA W) j = Some x.
Proof. intros lo hi q W j x H P. cbn [trim fA] in H. destruct (Nat.lt_ge_cases j lo) as [L|L].
  - rewrite nth_error_app1 in H by (rewrite repeat_length; exact L). apply nth_error_In, repeat_spec in H. subst x. cbn [apos] in P. lia.
  - rewrite nth_error_app2 in H; rewrite repeat_length in *; [|exact L]. rewrite nth_error_skipn in H. replace (lo + (j - lo)) with j in H by lia.
    rewrite nth_error_firstn in H. destruct (Nat.ltb_spec j hi); [auto|discriminate H]. Qed.
Lemma trim_Has : forall lo hi q W m j b p md, Has W q m j b p md -> lo <= j -> j < hi -> Has (trim lo hi q W) q hi j b p md.
Proof. intros lo hi q W m j b p md (_ & N & E) A B. split; [exact B|]. split; [rewrite trim_nth by assumption; exact N|exact E]. Qed.

(** [put_rec] with the index of the decay's access and hold *)
Lemma put_rec_at : forall F w0 u dest c b W kk lo hi, Bnd w0 -> Fx (s3_put F w0 u dest c b) W -> decays (vtype F u) dest kk ->
  BornOk W (fpos w0) (Some (born_var F w0 u)) -> lo <= nacc w0 -> nacc (s3_put F w0 u dest c b) <= hi ->
  Holds (trim lo hi (fpos w0) W) (fpos w0) hi (BVar (ffid F) u) [star] (put_node c) kk /\
  exists j, Has (trim lo hi (fpos w0) W) (fpos w0) hi j (BVar (ffid F) u) [star] (md_of kk).
Proof. intros F w0 u dest c b W kk lo hi B X (k1 & s1 & s2 & T1 & T2 & Kx1 & Kd & Nr) Bo Lo Hi.
  set (w1 := s3_put F w0 u dest c b) in *.
  set (wE := with_E (of_value dest (put_edges (vnodes F u) c)) w0).
  assert (E1 : w1 = s4_hold (acc wE (BVar (ffid F) u) [star] (md_of kk)) (BVar (ffid F) u) [star] kk (put_node c) b (Some (born_var F w0 u)) (nacc wE)).
  { unfold w1, s3_put, s1_decay, born_var. fold wE. rewrite T1, T2. destruct k1; try discriminate Kx1; destruct kk; try discriminate Kd; try contradiction; reflexivity. }
  assert (H : Has W (fpos w0) (nacc w1) (nacc wE) (BVar (ffid F) u) [star] (md_of kk)).
  { apply (@has_of wE w1 W (fpos w0)); try reflexivity; [exact B| | |exact X].
    - rewrite E1. reflexivity.
    - rewrite E1. apply app_refl. }
  assert (Ne : nacc wE = nacc w0) by reflexivity.
  assert (Lt : nacc w0 < nacc w1) by (rewrite <- Ne; exact (proj1 H)).
  assert (Ht : Has (trim lo hi (fpos w0) W) (fpos w0) hi (nacc wE) (BVar (ffid F) u) [star] (md_of kk)).
  { apply (@trim_Has lo hi (fpos w0) W (nacc w1)); [exact H|rewrite Ne; exact Lo|rewrite Ne; lia]. }
  split; [|eauto].
  assert (In_ : In (mkH (fpos w0) (BVar (ffid F) u) [star] kk (put_node c) b (Some (born_var F w0 u)) (nacc wE)) (fH w1)).
  { rewrite E1. unfold s4_hold, with_H. cbn [fH fpos acc with_A]. apply in_or_app. right. left. reflexivity. }
  destruct X as (_ & _ & (y & Ey) & _).
  exists (mkH (fpos w0) (BVar (ffid F) u) [star] kk (put_node c) b (Some (born_var F w0 u)) (nacc wE)).
  split. { cbn [trim fH]. apply filter_In. split; [rewrite Ey; apply in_or_app; left; exact In_|]. cbn [hown]. rewrite Ne. apply andb_true_iff. split; [apply Nat.leb_le; exact Lo|apply Nat.ltb_lt; lia]. }
  repeat (split; [reflexivity|]). split; [exact Bo|exact Ht]. Qed.

(** what a transfer out of the variable [u] records *)
Definition MoveRec (F:Rule.frame) (W:facts) (q m u:nat) (dest:option ty) : Prop :=
  moves_ty (vtype F u) dest = true -> exists j, Has W q m j (BVar (ffid F) u) [] MV.
Definition DecayRec (F:Rule.frame) (w:facts) (W:facts) (q m u:nat) (dest:option ty) (n:node) : Prop :=
  forall kk, decays (vtype F u) dest kk -> BornOk W q (Some (born_var F w u)) ->
    Holds W q m (BVar (ffid F) u) [star] n kk /\ exists j, Has W q m j (BVar (ffid F) u) [star] (md_of kk).

(** move, then possibly more accesses, then put: the shape of [SStore], [SGst], [SRet], [SCopy] *)
Lemma move_put : forall F G w wm u dest c b W, Bnd w -> ffid G = ffid F -> vtype G u = vtype F u -> born_var G wm u = born_var F w u ->
  fpos wm = fpos w -> fend wm = fend w -> Bnd wm -> app_of (fA (s9_moveread F w u dest)) (fA wm) ->
  Fx (s3_put G wm u dest c b) W ->
  let w1 := s3_put G wm u dest c b in
  MoveRec F W (fpos w) (nacc w1) u dest /\ DecayRec F w W (fpos w) (nacc w1) u dest (put_node c).
Proof. intros F G w wm u dest c b W B Fi Vt Bv Pm Em Bm Am X w1.
  assert (Ew : fend w1 = fend w).
  { unfold w1, s3_put, s1_decay. destruct (vtype G u) as [[| |[] ?]|]; try exact Em; destruct dest as [[| |[] ?]|]; exact Em. }
  assert (Aw : app_of (fA wm) (fA w1)).
  { exact (proj1 (proj2 (fx_put G wm u dest c b))). }
  split.
  - intro M. exists (nacc w). apply (@has_of w w1 W (fpos w)); try reflexivity; try assumption.
    eapply app_trans; [|exact Aw]. unfold s9_moveread in Am. rewrite M in Am. exact Am.
  - intros kk D Bo. rewrite <- Vt in D. rewrite <- Bv, <- Pm in Bo.
    destruct (@put_rec G wm u dest c b W kk Bm X D Bo) as [H1 H2]. rewrite Pm, Fi in H1, H2. split; assumption. Qed.

Lemma bnd_move : forall F w u d, Bnd w -> Bnd (s9_moveread F w u d).
Proof. intros. eapply fx_bnd; [eassumption|apply fx_moveread]. Qed.

(* ---------- per statement ---------- *)
Section Leaf.
  Variables (call:caller) (F:Rule.frame) (w W:facts) (rest:list stmt) (b:nat).
  Hypothesis B : Bnd w.
  Notation q := (fpos w).
  Notation w1 st := (snd (s_leaf no_dtor call st rest b F w)).
  Notation HasQ st := (Has W q (nacc (w1 st))).
  Notation HoldsQ st := (Holds W q (nacc (w1 st))).

  Theorem w_SSetk : forall pl, Fx (w1 (SSetk pl)) W ->
    exists j, HasQ (SSetk pl) j (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) MW.
  Proof. intros pl X. cbn [s_leaf snd] in *. exists (nacc w). apply (@has_of w); try reflexivity; [exact B|apply app_refl|exact X]. Qed.

  Theorem w_SAcc : forall m pl, Fx (w1 (SAcc m pl)) W ->
    exists j, HasQ (SAcc m pl) j (rbase (s4_resolve F w pl)) (rpath (s4_resolve F w pl)) (match m with AR => MR | AW => MW | AV => MV end).
  Proof. intros m pl X. unfold HasQ. cbn [s_leaf snd] in *. set (rr := s4_resolve F w pl) in *.
    set (wl0 := match m with AV => if base_eqb (rbase rr) BStat then with_bad w else w | _ => w end) in *.
    assert (Al : Fx w wl0) by (unfold wl0; destruct m; try apply fx_refl; destruct (base_eqb _ BStat); [apply fx_bad|apply fx_refl]).
    assert (Wq : fpos wl0 = q /\ fend wl0 = fend w /\ nacc wl0 = nacc w) by (unfold wl0; destruct m; try (repeat split; reflexivity); destruct (base_eqb _ BStat); repeat split; reflexivity).
    destruct Wq as (Q1 & Q2 & _). exists (nacc wl0).
    apply (@has_of wl0); try assumption; try reflexivity; [eapply fx_bnd; [exact B|exact Al]|apply app_refl]. Qed.

  Theorem w_SStore : forall pl u, Fx (w1 (SStore pl u)) W ->
    let r := s4_resolve F (s9_moveread F w u (place_ty (fty F) pl)) pl in
    MoveRec F W q (nacc (w1 (SStore pl u))) u (place_ty (fty F) pl) /\
    (exists j, HasQ (SStore pl u) j (rbase r) (rpath r) MW) /\
    DecayRec F w W q (nacc (w1 (SStore pl u))) u (place_ty (fty F) pl) (put_node (rcont r)).
  Proof. intros pl u X r. cbn [s_leaf snd] in *. fold r in X |- *.
    set (t := place_ty (fty F) pl) in *. set (wa := s9_moveread F w u t) in *.
    set (wm := acc wa (rbase r) (rpath r) MW) in *.
    assert (Ba : Bnd wa) by (apply bnd_move, B).
    assert (Bm : Bnd wm) by (eapply fx_bnd; [exact Ba|apply fx_acc]).
    destruct (@move_put F F w wm u t (rcont r) b W B eq_refl eq_refl eq_refl eq_refl eq_refl Bm) as [M D]; [apply app_one|exact X|].
    split; [exact M|]. split; [|exact D]. exists (nacc wa). apply (@has_of wa); try reflexivity; [exact Ba| | |exact X].
    - unfold s3_put, s1_decay. destruct (vtype F u) as [[| |[] ?]|]; try reflexivity; destruct t as [[| |[] ?]|]; reflexivity.
    - exact (proj1 (proj2 (fx_put F wm u t (rcont r) b))). Qed.

  Theorem w_SGst : forall u, Fx (w1 (SGst u)) W ->
    MoveRec F W q (nacc (w1 (SGst u))) u (Some global_ty) /\
    (exists j, HasQ (SGst u) j BStat [] MW) /\
    DecayRec F w W q (nacc (w1 (SGst u))) u (Some global_ty) (put_node (Rule.V HStat 0)).
  Proof. intros u X. cbn [s_leaf snd] in *.
    set (wa := s9_moveread F w u (Some global_ty)) in *. set (wm := acc wa BStat [] MW) in *.
    assert (Ba : Bnd wa) by (apply bnd_move, B).
    assert (Bm : Bnd wm) by (eapply fx_bnd; [exact Ba|apply fx_acc]).
    destruct (@move_put F F w wm u (Some global_ty) (Rule.V HStat 0) b W B eq_refl eq_refl eq_refl eq_refl eq_refl Bm) as [M D];
      [apply app_one|exact X|].
    split; [exact M|]. split; [|exact D]. exists (nacc wa). apply (@has_of wa); try reflexivity; [exact Ba| | |exact X].
    - unfold s3_put, s1_decay. destruct (vtype F u) as [[| |[] ?]|]; reflexivity.
    - exact (proj1 (proj2 (fx_put F wm u (Some global_ty) (Rule.V HStat 0) b))). Qed.

  Lemma ret_one_pos : forall u iv, fpos (ret_one F b u iv) = fpos u.
  Proof. intros u iv. unfold ret_one, s3_put, s1_decay. cbv zeta. destruct (fR F); [|reflexivity].
    repeat match goal with |- context [match ?x with _ => _ end] => destruct x end; reflexivity. Qed.
  Lemma ret_one_fx : forall u iv, Fx u (ret_one F b u iv).
  Proof. intros u iv. unfold ret_one. cbv zeta. destruct (fR F); [eapply fx_trans; [apply fx_moveread|apply fx_put]|apply fx_moveread]. Qed.
  Lemma rets_fx : forall l u, Fx u (fold_left (ret_one F b) l u).
  Proof. induction l as [|x r IH]; intro u; [apply fx_refl|]. cbn [fold_left]. eapply fx_trans; [apply ret_one_fx|apply IH]. Qed.

  (** ... each in its own stretch: the leaf [j] is moved between [lo] and [hi], the leaves before it end at [lo] *)
  Theorem w_SRet_at : forall vs R, fR F = Some R -> Fx (w1 (SRet vs)) W ->
    forall j v, nth_error vs j = Some v -> forall u, u = fold_left (ret_one F b) (firstn j (enum vs)) w ->
    let lo := nacc u in let hi := nacc (ret_one F b u (j,v)) in
      lo <= hi /\ MoveRec F (trim lo hi (fpos w) W) (fpos w) hi v (ret_ty (fret F) j) /\
      DecayRec F w (trim lo hi (fpos w) W) (fpos w) hi v (ret_ty (fret F) j) (put_node (Rule.V R 0)).
  Proof. intros vs R Er X0 j v N u Eu lo hi. cbn [s_leaf snd] in X0. pose proof (fx_trans (fx_alt _ _) X0) as X. clear X0.
    assert (Sp : enum vs = firstn j (enum vs) ++ (j,v) :: skipn (S j) (enum vs)).
    { assert (Ne : nth_error (enum vs) j = Some (j,v)).
      { unfold enum. assert (G : forall (l:list nat) k i x, nth_error l i = Some x -> nth_error (combine (seq k (length l)) l) i = Some (k+i, x)).
        { induction l as [|a r IH]; intros k [|i] x Q; try discriminate Q; cbn [nth_error length seq combine] in *.
          - injection Q as <-. rewrite Nat.add_0_r. reflexivity.
          - rewrite Nat.add_succ_r. exact (IH (S k) i x Q). }
        exact (G vs 0 j v N). }
      assert (G : forall (A:Type) (l:list A) i x, nth_error l i = Some x -> l = firstn i l ++ x :: skipn (S i) l).
      { intros A. induction l as [|a r IH]; intros [|i] x Q; try discriminate Q; cbn [nth_error firstn skipn app] in *; [injection Q as <-; reflexivity|]. f_equal. exact (IH i x Q). }
      exact (G _ _ _ _ Ne). }
    assert (Bu : Bnd u) by (rewrite Eu; exact (fx_bnd B (rets_fx _ _))).
    assert (Pu : fpos u = fpos w).
    { rewrite Eu. apply (rets_inv (fun z => fpos z = fpos w) F b); [|reflexivity]. intros z iv Q. rewrite ret_one_pos. exact Q. }
    assert (Xu : Fx (ret_one F b u (j,v)) W).
    { rewrite Sp in X. rewrite fold_left_app in X. cbn [fold_left] in X. rewrite <- Eu in X. exact (fx_trans (rets_fx _ _) X). }
    assert (Le : lo <= hi) by (exact (proj1 (ret_one_fx u (j,v)))). split; [exact Le|].
    assert (Q : ret_one F b u (j,v) = s3_put F (s9_moveread F u v (ret_ty (fret F) j)) v (ret_ty (fret F) j) (Rule.V R 0) b).
    { unfold ret_one. cbv zeta. rewrite Er. reflexivity. }
    set (t := ret_ty (fret F) j) in *. set (wm := s9_moveread F u v t) in *.
    assert (Bm : Bnd wm) by (apply bnd_move, Bu).
    assert (Xp : Fx (s3_put F wm v t (Rule.V R 0) b) W) by (rewrite <- Q; exact Xu).
    assert (Pm : fpos wm = fpos w) by exact Pu.
    assert (Lm : lo <= nacc wm) by (unfold lo, wm, s9_moveread, acc, nacc; cbn [with_A fA]; rewrite length_app; lia).
    assert (Hm : nacc (s3_put F wm v t (Rule.V R 0) b) <= hi) by (unfold hi; rewrite Q; apply le_n).
    split.
    - intro M. exists lo.
      assert (Ea : app_of (fA (acc u (BVar (ffid F) v) [] MV)) (fA (s3_put F wm v t (Rule.V R 0) b))).
      { unfold wm, s9_moveread. rewrite M. exact (proj1 (proj2 (fx_put F (acc u (BVar (ffid F) v) [] MV) v t (Rule.V R 0) b))). }
      assert (En : fend (s3_put F wm v t (Rule.V R 0) b) = fend u).
      { unfold s3_put, s1_decay. destruct (vtype F v) as [[| |[] ?]|]; try reflexivity; destruct t as [[| |[] ?]|]; reflexivity. }
      pose proof (@has_of u (s3_put F wm v t (Rule.V R 0) b) W (fpos w) (BVar (ffid F) v) [] MV Bu Pu En Ea Xp) as H.
      apply (@trim_Has lo hi (fpos w) W (nacc (s3_put F wm v t (Rule.V R 0) b))); [exact H|apply le_n|]. pose proof (proj1 H). unfold lo. lia.
    - intros kk D Bo.
      assert (Bo' : BornOk W (fpos wm) (Some (born_var F wm v))) by (rewrite Pm; exact Bo).
      destruct (@put_rec_at F wm v t (Rule.V R 0) b W kk lo hi Bm Xp D Bo' Lm Hm) as [H1 H2]. rewrite Pm in H1, H2. split; assumption. Qed.

  Theorem w_SCopy : forall v u, Fx (w1 (SCopy v u)) W ->
    MoveRec F W q (nacc (w1 (SCopy v u))) u (vtype F v) /\
    DecayRec F w W q (nacc (w1 (SCopy v u))) u (vtype F v) (Rule.V (vhid F v) 0).
  Proof. intros v u X. cbn [s_leaf] in *. set (wa := s9_moveread F w u (vtype F v)) in *.
    assert (Ba : Bnd wa) by (apply bnd_move, B).
    destruct (s1_define F wa v) as [G wm] eqn:D. cbn [snd] in *.
    assert (FG : ffid G = ffid F /\ fty G = fty F /\ fvar G = fvar F /\ fdflt G = fdflt F /\ fpos wm = fpos wa /\ fend wm = fend wa /\ app_of (fA wa) (fA wm)).
    { unfold s1_define in D. destruct (smem_ v (fdefd F)); injection D as <- <-; repeat split; try apply app_refl; apply app_one. }
    destruct FG as (G1 & G2 & G3 & G4 & G5 & G6 & G7).
    assert (Vh : vhid G v = vhid F v) by (unfold vhid; rewrite G1; reflexivity). rewrite Vh in X |- *.
    assert (Bm : Bnd wm). { pose proof (fx_define F wa v) as Y. rewrite D in Y. cbn [snd] in Y. exact (fx_bnd Ba Y). }
    assert (Vt : vtype G v = vtype F v) by (unfold vtype; rewrite G2; reflexivity). rewrite Vt in X |- *.
    apply (@move_put F G w wm u (vtype F v) (Rule.V (vhid F v) 0) b W B G1); try assumption.
    - unfold vtype. rewrite G2. reflexivity.
    - unfold born_var. rewrite G3, G4. reflexivity. Qed.

  Theorem w_SRef : forall v k pl, k <> KR -> Fx (w1 (SRef v k pl)) W ->
    let r := s4_resolve F w pl in
    (exists j, HasQ (SRef v k pl) j (rbase r) (rpath r) (md_of k)) /\
    (BornOk W q (rborn r) -> HoldsQ (SRef v k pl) (rbase r) (rpath r) (Rule.V (vhid F v) 0) k).
  Proof. intros v k pl Nk X r.
    set (w0 := if kx k && base_eqb (rbase r) BStat then with_bad w else w).
    assert (B0 : Bnd w0) by (unfold w0; destruct (_ && _); exact B).
    assert (P0 : fpos w0 = q) by (unfold w0; destruct (_ && _); reflexivity).
    set (wa := acc w0 (rbase r) (rpath r) (md_of k)).
    set (wm := snd (s1_define F wa v)). set (G := fst (s1_define F wa v)).
    assert (E : exists wz, w1 (SRef v k pl) = s4_hold wz (rbase r) (rpath r) k (Rule.V (vhid G v) 0) b (rborn r) (nacc w0)
              /\ fpos wz = q /\ fend wz = fend w0 /\ app_of (fA wa) (fA wz)).
    { assert (Fd : fpos wm = fpos wa /\ fend wm = fend wa /\ app_of (fA wa) (fA wm)).
      { unfold wm, s1_define. destruct (smem_ v (fdefd F)); cbn [snd]; repeat split; try apply app_refl; apply app_one. }
      exists (with_E (Rule.at_static pl (Rule.vnodes G v)) (with_E (s3_copy (Rule.behind pl (rcont r)) [Rule.V (vhid G v) 1; Rule.V (vhid G v) 2; Rule.V (vhid G v) 2]) (with_E (s3_through (rthru r) (Rule.V (vhid G v) 0)) wm))).
      split.
      { destruct k; try congruence; cbn [s_leaf]; cbv zeta; fold r; fold w0; fold wa; unfold wm, G;
          destruct (s1_define F wa v) as [G0 w2]; reflexivity. }
      destruct Fd as (F1 & F2 & F3). split; [|split].
      - change (fpos wm = q). rewrite F1. exact P0.
      - exact F2.
      - exact F3. }
    destruct E as (wz & E & Pz & Ez & Az). rewrite E in X |- *.
    assert (Vh : vhid G v = vhid F v).
    { unfold vhid, G, s1_define. destruct (smem_ v (fdefd F)); reflexivity. }
    rewrite Vh in X |- *.
    set (w2 := s4_hold wz (rbase r) (rpath r) k (Rule.V (vhid F v) 0) b (rborn r) (nacc w0)) in *.
    assert (H : Has W q (nacc w2) (nacc w0) (rbase r) (rpath r) (md_of k)).
    { apply (@has_of w0 w2 W q); try assumption. }
    split; [eauto|]. intro Bo. eapply holds_of with (w1 := w2); [exact X| |exact Bo|exact H].
    unfold w2, s4_hold, with_H. cbn [fH]. apply in_or_app. right. left. rewrite Pz. reflexivity. Qed.

  Theorem w_SLoad : forall v pl, Fx (w1 (SLoad v pl)) W ->
    let r := s4_resolve F w pl in
    let t := place_ty (fty F) pl in
    (forall kk, decays t (vtype F v) kk ->
       (BornOk W q (rborn r) -> HoldsQ (SLoad v pl) (rbase r) (rpath r ++ [star]) (Rule.V (vhid F v) 0) kk) /\
       (exists j, HasQ (SLoad v pl) j (rbase r) (rpath r ++ [star]) (md_of kk))) /\
    (moves_ty t (vtype F v) = true -> exists j, HasQ (SLoad v pl) j (rbase r) (rpath r) MV).
  Proof. intros v pl X r t. cbn [s_leaf] in *. fold r in X |- *. fold t in X |- *.
    set (decay := decays_ty t (vtype F v)) in *.
    set (dk0 := match vtype F v with Some (TRef k _) => k | _ => KS end) in *.
    set (md := if moves_ty t (vtype F v) then MV else MR) in *.
    match goal with |- context [if ?c then with_bad w else w] => set (wl := if c then with_bad w else w) in * end.
    assert (Al : Fx w wl) by (unfold wl; match goal with |- context [if ?c then _ else _] => destruct c end; [apply fx_bad|apply fx_refl]).
    assert (Wq : fpos wl = fpos w /\ fend wl = fend w) by (unfold wl; match goal with |- context [if ?c then _ else _] => destruct c end; split; reflexivity).
    assert (Bl : Bnd wl) by (eapply fx_bnd; [exact B|exact Al]).
    set (wa := acc wl (rbase r) (rpath r) md) in *.
    destruct (s1_define F wa v) as [G wm] eqn:D. cbv zeta.
    assert (Fd : ffid G = ffid F /\ fpos wm = fpos wa /\ fend wm = fend wa /\ app_of (fA wa) (fA wm)).
    { unfold s1_define in D. destruct (smem_ v (fdefd F)); injection D as <- <-; repeat split; try apply app_refl; apply app_one. }
    destruct Fd as (F1 & F2 & F3 & F4).
    assert (Vh : vhid G v = vhid F v) by (unfold vhid; rewrite F1; reflexivity).
    assert (Vn : vnodes G v = vnodes F v) by (unfold vnodes; rewrite Vh; reflexivity).
    cbv zeta in X. rewrite ?Vh, ?Vn in X |- *.
    set (wz := with_E (of_value (vtype F v) (s3_copy (Rule.view (rcont r)) (vnodes F v))) wm) in *.
    assert (Bm : Bnd wz). { pose proof (fx_define F wa v) as Y. rewrite D in Y. cbn [snd] in Y. eapply fx_bnd; [|exact Y]. eapply fx_bnd; [exact B|exact (fx_trans Al (fx_acc _ _ _ _))]. }
    assert (First : forall w9, fend w9 = fend w -> app_of (fA wz) (fA w9) -> Fx w9 W -> moves_ty t (vtype F v) = true ->
              exists j, Has W q (nacc w9) j (rbase r) (rpath r) MV).
    { intros w9 E9 A9 X9 Et. assert (Md : md = MV).
      { unfold md. rewrite Et. reflexivity. }
      exists (nacc wl). apply (@has_of wl w9 W q); try assumption.
      - rewrite (proj1 Wq). reflexivity.
      - rewrite (proj2 Wq). exact E9.
      - rewrite <- Md. fold wa. eapply app_trans; [exact F4|exact A9]. }
    destruct decay eqn:Dc.
    - cbn [snd] in *.
      match goal with |- context [s4_hold (acc ?x _ _ _) _ _ _ _ _ _ ?o] => set (wt := x) in *; set (own := o) in * end.
      set (w9 := s4_hold (acc wt (rbase r) (rpath r ++ [star]) (md_of dk0)) (rbase r) (rpath r ++ [star]) dk0 (Rule.V (vhid F v) 0) b (rborn r) own) in *.
      assert (Bt : Bnd wt) by exact Bm.
      assert (H : Has W q (nacc w9) own (rbase r) (rpath r ++ [star]) (md_of dk0)).
      { change own with (nacc wt). apply (@has_of wt w9 W q); try reflexivity; try assumption; try apply app_refl.
        all: change (fpos wm = q); rewrite F2; change (fpos wl = q); rewrite (proj1 Wq); reflexivity. }
      split.
      + intros kk (k1 & s1 & s2 & T1 & T2 & _).
        assert (Ek : dk0 = kk) by (unfold dk0; rewrite T2; reflexivity). rewrite <- Ek. split.
        * intro Bo. eapply holds_of with (w1 := w9); [exact X| |exact Bo|exact H].
          unfold w9, s4_hold, with_H. cbn [fH]. apply in_or_app. right. left. change (fpos (acc wt (rbase r) (rpath r ++ [star]) (md_of dk0))) with (fpos wm).
          rewrite F2. change (fpos wa) with (fpos wl). rewrite (proj1 Wq). reflexivity.
        * eauto.
      + intros Et. exfalso. unfold moves_ty in Et. fold decay in Et. rewrite Dc, andb_false_r in Et. discriminate Et.
    - cbn [snd] in *. split.
      + intros kk (k1 & s1 & s2 & T1 & T2 & Kx1 & Kd & Nr). exfalso. unfold decay in Dc. rewrite T1, T2 in Dc.
        destruct k1; try discriminate Kx1; destruct kk; try discriminate Kd; try discriminate Dc; congruence.
      + intros Et. apply (First wz); try assumption; try apply app_refl. change (fend wm = fend w). rewrite F3. change (fend wl = fend w). exact (proj2 Wq). Qed.
End Leaf.

(** a stretch justified by trimmed facts is justified by all the facts, before whatever the later accesses justify *)
Lemma just_down : forall W lit sn q fs vms sig l k a b, a <= b -> Just W lit sn q fs vms sig k b l -> Just W lit sn q fs vms sig k a l.
Proof. intros W lit sn q fs vms sig [|e r] k a b L H; [exact Logic.I|]. destruct H as (m & Lm & (R1 & R2) & J). exists m. split; [lia|]. split; [|exact J]. split.
  - intros x I As. destruct (R1 x I As) as (j & y & Rg & Q). exists j, y. split; [lia|exact Q].
  - intros d s t E N. destruct (R2 d s t E N) as (h & y & A & B & C & D & F & G & Rg & Q). exists h, y. repeat (split; [assumption|]). split; [lia|exact Q]. Qed.
Lemma just_trim : forall lo hi W lit sn q fs vms sig l k a r, lo <= hi -> a <= hi ->
  Just (trim lo hi q W) lit sn q fs vms sig k a l -> Just W lit sn q fs vms sig (k + ntok l) hi r -> Just W lit sn q fs vms sig k (Nat.max a lo) (l ++ r).
Proof. intros lo hi W lit sn q fs vms sig. induction l as [|e l IH]; intros k a r Lh La J Jr.
  - cbn [app]. change (ntok []) with 0 in Jr. rewrite Nat.add_0_r in Jr. apply (@just_down W lit sn q fs vms sig r k _ hi); [lia|exact Jr].
  - destruct J as (m & Lm & (R1 & R2) & J). cbn [app Just].
    set (m2 := Nat.max (Nat.min m hi) (Nat.max a lo)). exists m2. split; [lia|]. split.
    + split.
      * intros x I As. destruct (R1 x I As) as (j & y & Rg & N & P & Md & Lc & Fe). destruct (@trim_in lo hi q W j y N P) as (A1 & A2 & A3).
        exists j, y. split; [unfold m2; lia|]. auto 6.
      * intros d s t E Nh. destruct (R2 d s t E Nh) as (h & y & Ih & Hp & Lc & Hn & Ht & Bo & Rg & N & P & Ab & Ap & Am & Fe).
        cbn [trim fH] in Ih. apply filter_In in Ih as [Ih F]. apply andb_prop in F as [F1 F2]. apply Nat.leb_le in F1. apply Nat.ltb_lt in F2.
        destruct (@trim_in lo hi q W (hown h) y N P) as (_ & _ & A3). exists h, y. repeat (split; [assumption|]). split; [unfold m2; lia|]. auto 8.
    + assert (K : k + ntok (e :: l) = (k + ntok [e]) + ntok l).
      { unfold ntok. cbn [filter]. destruct (tokb e); cbn [length]; lia. }
      rewrite K in Jr. pose proof (IH (k + ntok [e]) m r Lh) as Q.
      destruct (Nat.le_gt_cases m hi) as [Mh|Mh].
      * pose proof (Q Mh J Jr) as G. replace m2 with (Nat.max m lo) by (unfold m2; lia). exact G.
      * (* every record lies below [hi] *)
        assert (Cut : forall l0 k0 a0, a0 <= hi -> Just (trim lo hi q W) lit sn q fs vms sig k0 a0 l0 -> Just (trim lo hi q W) lit sn q fs vms sig k0 (Nat.min a0 hi) l0 -> True) by auto.
        clear Cut.
        assert (Low : forall l0 k0 a0 a1, a0 <= hi -> a1 <= a0 \/ hi <= a1 -> Just (trim lo hi q W) lit sn q fs vms sig k0 a1 l0 ->
                  Just (trim lo hi q W) lit sn q fs vms sig k0 (Nat.min a1 hi) l0).
        { clear. induction l0 as [|e0 l0 IHl]; intros k0 a0 a1 _ _ J; [exact Logic.I|]. destruct J as (m0 & L0 & (R1 & R2) & J).
          exists (Nat.max (Nat.min m0 hi) (Nat.min a1 hi)). split; [lia|]. split.
          - split.
            + intros x I As. destruct (R1 x I As) as (j & y & Rg & N & P & Md & Lc & Fe). destruct (@trim_in lo hi q W j y N P) as (A1 & A2 & _). exists j, y. split; [lia|]. auto 8.
            + intros d s t E Nh. destruct (R2 d s t E Nh) as (h & y & Ih & Hp & Lc & Hn & Ht & Bo & Rg & N & P & Rest).
              pose proof Ih as Ih2. cbn [trim fH] in Ih2. apply filter_In in Ih2 as [_ F]. apply andb_prop in F as [_ F2]. apply Nat.ltb_lt in F2.
              exists h, y. repeat (split; [assumption|]). split; [lia|]. auto 8.
          - destruct (Nat.le_gt_cases m0 hi) as [C|C].
            + replace (Nat.max (Nat.min m0 hi) (Nat.min a1 hi)) with (Nat.min m0 hi) by lia. apply (IHl _ m0 m0 C (or_introl (le_n _)) J).
            + replace (Nat.max (Nat.min m0 hi) (Nat.min a1 hi)) with (Nat.min m0 hi) by lia. apply (IHl _ 0 m0 (Nat.le_0_l _) (or_intror (Nat.lt_le_incl _ _ C)) J). }
        pose proof (Low l (k + ntok [e]) 0 m (Nat.le_0_l _) (or_intror (Nat.lt_le_incl _ _ Mh)) J) as J2.
        replace (Nat.min m hi) with hi in J2 by lia. pose proof (IH (k + ntok [e]) hi r Lh (le_n _) J2 Jr) as G.
        replace m2 with (Nat.max hi lo) by (unfold m2; lia). exact G. Qed.
End WithTable.

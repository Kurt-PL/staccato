(** WalkCounters.v -- what the walk of the rule does to its numbers and lists, calls unfolded ([[Rule.call_s] with [st_never]]): it only adds edges,
    lifetimes, accesses and references; it advances the position by [TokenGhost.npos], the frame numbers by [TokenGhost.nframes] and the call
    number of the frame by [TokenGhost.ncalls].  So the positions, frames and call numbers that the instrumented run computes are those of the
    facts. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule TokenGhost UnfoldedFacts.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition app_of {A} (l l':list A) : Prop := exists x, l' = l ++ x.
Lemma app_refl : forall A (l:list A), app_of l l.
Proof. intros. exists []. symmetry. apply app_nil_r. Qed.
Lemma app_trans : forall A (a b c:list A), app_of a b -> app_of b c -> app_of a c.
Proof. intros A a b c [x ->] [y ->]. exists (x ++ y). symmetry. apply app_assoc. Qed.
Lemma app_one : forall A (l x:list A), app_of l (l ++ x).
Proof. intros. exists x. reflexivity. Qed.
Lemma app_In : forall A (l l':list A) a, app_of l l' -> In a l -> In a l'.
Proof. intros A l l' a [x ->] H. apply in_or_app. left. exact H. Qed.

(** [w'] is [w] with more in it, [n] positions and [m] frames later *)
Record ext (n m:nat) (w w':facts) : Prop := mkExt {
  ext_pos : fpos w' = fpos w + n; ext_nf : fnf w' = fnf w + m;
  ext_E : app_of (fE_ w) (fE_ w'); ext_C : app_of (fC w) (fC w'); ext_A : app_of (fA w) (fA w'); ext_H : app_of (fH w) (fH w');
  ext_bad : fbad w = true -> fbad w' = true;
  ext_nb : fnblk w <= fnblk w'; ext_B : forall i, i < fnblk w -> blook w' i = blook w i; ext_F : incl (falt w) (falt w') }.
Lemma ext_refl : forall w, ext 0 0 w w.
Proof. intro w. constructor; try lia; try apply app_refl; try apply incl_refl; auto. Qed.
Lemma ext_trans : forall a b c d n m w w1 w2, ext a b w w1 -> ext c d w1 w2 -> n = a + c -> m = b + d -> ext n m w w2.
Proof. intros a b c d n m w w1 w2 [P1 F1 E1 C1 A1 H1 B1 N1 K1 L1] [P2 F2 E2 C2 A2 H2 B2 N2 K2 L2] -> ->.
  constructor; try lia; try (eapply app_trans; eassumption); try (eapply incl_tran; eassumption); auto. intros i Hi. rewrite K2 by lia. apply K1, Hi. Qed.
Lemma ext0 : forall w w1 w2, ext 0 0 w w1 -> ext 0 0 w1 w2 -> ext 0 0 w w2.
Proof. intros. eapply ext_trans; [eassumption|eassumption|lia|lia]. Qed.

End WithTable.
(** what reads nothing of [falt] holds of [with_alt ij x] as of [x] *)
Ltac drop_alt := match goal with |- context [with_alt ?ij ?x] =>
  let H := fresh in match goal with |- ?G => let G' := eval pattern (with_alt ij x) in G in
    match G' with ?f _ => cut (f x); [exact (fun H => H)|cbv beta] end end end.

Ltac one := constructor; cbn; try lia; try apply app_refl; try apply app_one; try apply incl_refl; try (apply incl_tl, incl_refl); auto.
Section WithTable.
Context {TB:Table}.
Lemma e_E : forall e w, ext 0 0 w (with_E e w). Proof. intros. one. Qed.
Lemma e_C : forall c w, ext 0 0 w (with_C c w). Proof. intros. one. Qed.
Lemma e_A : forall a w, ext 0 0 w (with_A a w). Proof. intros. one. Qed.
Lemma e_H : forall h w, ext 0 0 w (with_H h w). Proof. intros. one. Qed.
Lemma e_bad : forall w, ext 0 0 w (with_bad w). Proof. intros. one. Qed.
Lemma e_alt : forall ij w, ext 0 0 w (with_alt ij w). Proof. intros. one. Qed.
Lemma e_tick : forall w, ext 1 0 w (tickw w). Proof. intros. one. Qed.
Lemma e_frame : forall w, ext 0 1 w (new_frame w). Proof. intros. one. Qed.
Lemma blook_cons : forall w w' i j b, fblk w' = (j,b) :: fblk w -> i <> j -> blook w' i = blook w i.
Proof. intros w w' i j b E N. unfold blook, alook_. rewrite E. cbn [find fst]. destruct (Nat.eqb_spec j i) as [->|]; [congruence|reflexivity]. Qed.
(** a block opened, walked and closed: the closing record is of a block that [w] did not have *)
Lemma e_block : forall n m p l s w w2, ext n m (open_blk p l s w) w2 -> ext (n+1) m w (close_blk (fnblk w) w2).
Proof. intros n m p l s w w2 [P1 F1 E1 C1 A1 H1 B1 N1 K1]. cbn [open_blk fpos fnf fnblk fE_ fC fA fH fbad] in *.
  constructor; cbn [close_blk fpos fnf fnblk fE_ fC fA fH fbad]; try lia; try assumption.
  intros i Hi. rewrite (@blook_cons w2 (close_blk (fnblk w) w2) i (fnblk w) _ eq_refl) by lia.
  rewrite K1 by (cbn [open_blk fnblk]; lia). eapply blook_cons; [reflexivity|lia]. Qed.
Lemma e_acc : forall w b p m, ext 0 0 w (acc w b p m). Proof. intros. apply e_A. Qed.
Lemma e_fold : forall A (f:facts -> A -> facts), (forall w a, ext 0 0 w (f w a)) -> forall l w, ext 0 0 w (fold_left f l w).
Proof. intros A f H. induction l as [|a r IH]; intro w; [apply ext_refl|]. cbn [fold_left]. eapply ext0; [apply H|apply IH]. Qed.

(** the frame keeps its number; its calls are counted *)
Definition same (k:nat) (F F':frame) : Prop := ffid F' = ffid F /\ fcall F' = fcall F + k.
Definition ext2 (n m k:nat) (F:frame) (w:facts) (x:frame*facts) : Prop := same k F (fst x) /\ ext n m w (snd x).
Lemma same0 : forall F, same 0 F F. Proof. intro F. split; [reflexivity|lia]. Qed.

Lemma e_define : forall F w v, ext2 0 0 0 F w (s1_define F w v).
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); (split; [split; [reflexivity|cbn; lia]|]); [apply e_acc|apply ext_refl]. Qed.
Lemma e_moveread : forall F w v d, ext 0 0 w (s9_moveread F w v d). Proof. intros. apply e_acc. Qed.
Lemma e_decay : forall F w v d n b, ext 0 0 w (s1_decay F w v d n b).
Proof. intros. unfold s1_decay. destruct (vtype F v) as [[| |[] s]|]; try apply ext_refl;
  destruct d as [[| |[] s']|]; try apply ext_refl; (eapply ext0; [apply e_acc|apply e_H]). Qed.
Lemma e_put : forall F w u d c b, ext 0 0 w (s3_put F w u d c b).
Proof. intros. unfold s3_put. eapply ext0; [apply e_E|apply e_decay]. Qed.
Lemma e_declare : forall F w b sq v early, ext2 0 0 0 F w (s5_declare F w b sq v early).
Proof. intros. unfold s5_declare. split; [split; [reflexivity|cbn; lia]|]. cbn [snd]. destruct early; [apply ext_refl|apply e_C]. Qed.
Lemma e_params : forall P g b F w, ext2 0 0 0 F w (declare_params P g b F w).
Proof. intros. unfold declare_params.
  assert (H : forall (f:frame*facts -> nat*ty -> frame*facts), (forall x p, ext2 0 0 0 (fst x) (snd x) (f x p)) ->
              forall l x, ext2 0 0 0 (fst x) (snd x) (fold_left f l x)).
  { intros f Hf. induction l as [|p r IH]; intro x; [split; [apply same0|apply ext_refl]|]. cbn [fold_left].
    destruct (Hf x p) as [[I1 K1] E1]. destruct (IH (f x p)) as [[I2 K2] E2]. split; [split; [congruence|lia]|eapply ext0; eassumption]. }
  apply H with (x := (F,w)). intros [G u] p. cbn [fst snd]. pose proof (e_declare G u b (bs (blook u b) - 1) (fst p) (s5_early P G (body g) (fst p))) as D.
  destruct (s5_declare _ _ _ _ _ _) as [G' u']. destruct D as [[I K] E]. split; [split; [exact I|exact K]|exact E]. Qed.
Lemma e_ended : forall P F w b st rest decls, ext 0 0 w (s5_ended P F w b st rest decls).
Proof. intros. unfold s5_ended. apply e_fold. intros u v. destruct (ends_here P F st rest v); [apply e_C|apply ext_refl]. Qed.
Lemma e_through : forall F w pl, ext 0 0 w (s7_read_through F w pl).
Proof. intros. unfold s7_read_through. apply e_fold. intros u q. apply e_acc. Qed.

(** ---------- statements ---------- *)
Section Ind.
  Variable Q : stmt -> Prop.
  Hypothesis leaf : forall s, compound s = false -> Q s.
  Hypothesis hif : forall a b, Forall Q a -> Forall Q b -> Q (SIf a b).
  Hypothesis hloop : forall b, Forall Q b -> Q (SLoop b).
  Hypothesis hblk : forall b, Forall Q b -> Q (SBlk b).
  Hypothesis hlab : forall l b, Q (SBlk b) -> Q (SLab l b).
  Fixpoint stmt_ind2 (s:stmt) : Q s :=
    let go := fix go (l:list stmt) : Forall Q l :=
      match l with [] => Forall_nil Q | x::r => Forall_cons x (stmt_ind2 x) (go r) end in
    match s with
    | SIf a b => hif (go a) (go b) | SLoop b => hloop (go b) | SBlk b => hblk (go b) | SLab l b => hlab l (hblk (go b))
    | x => match x as y return compound y = false -> Q y with
           | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => fun H => match Bool.diff_true_false H with end
           | _ => fun H => leaf _ H end
           match x as y return compound y = compound y with _ => eq_refl end
    end.
End Ind.

Section W.
  Variables (P:prog) (dt:nat -> bool).
  Definition nposl (d:nat) (l:list stmt) : nat := fold_right (fun y n => npos P d y + n) 0 l.
  Definition nframesl (d:nat) (l:list stmt) : nat := fold_right (fun y n => nframes P d y + n) 0 l.
  Definition ncallsl (l:list stmt) : nat := fold_right (fun y n => ncalls P y + n) 0 l.
  Lemma npos_go : forall d l, (fix go (l:list stmt) : nat := match l with [] => 0 | y::r => npos P d y + go r end) l = nposl d l.
  Proof. intro d. destruct d; (induction l as [|y r IH]; [reflexivity|]; unfold nposl in *; cbn [fold_right]; rewrite IH; reflexivity). Qed.
  Lemma nframes_go : forall d l, (fix go (l:list stmt) : nat := match l with [] => 0 | y::r => nframes P d y + go r end) l = nframesl d l.
  Proof. intro d. destruct d; (induction l as [|y r IH]; [reflexivity|]; unfold nframesl in *; cbn [fold_right]; rewrite IH; reflexivity). Qed.
  Lemma ncalls_go : forall l, (fix go (l:list stmt) : nat := match l with [] => 0 | y::r => ncalls P y + go r end) l = ncallsl l.
  Proof. induction l as [|y r IH]; [reflexivity|]. unfold ncallsl in *. cbn [fold_right]. rewrite IH. reflexivity. Qed.

  Lemma npos_sif : forall d a b, npos P d (SIf a b) = (nposl d a + 1) + (nposl d b + 1).
  Proof. intros d a b. rewrite <- !npos_go. destruct d; reflexivity. Qed.
  Lemma npos_sloop : forall d b, npos P d (SLoop b) = nposl d b + 1.
  Proof. intros d b. rewrite <- npos_go. destruct d; reflexivity. Qed.
  Lemma npos_sblk : forall d b, npos P d (SBlk b) = nposl d b + 1.
  Proof. intros d b. rewrite <- npos_go. destruct d; reflexivity. Qed.
  Lemma npos_slab : forall d l b, npos P d (SLab l b) = nposl d b + 1.
  Proof. intros d l b. rewrite <- npos_go. destruct d; reflexivity. Qed.
  Lemma nframes_slab : forall d l b, nframes P d (SLab l b) = nframesl d b.
  Proof. intros d l b. rewrite <- nframes_go. destruct d; reflexivity. Qed.
  Lemma nframes_sif : forall d a b, nframes P d (SIf a b) = nframesl d a + nframesl d b.
  Proof. intros d a b. rewrite <- !nframes_go. destruct d; reflexivity. Qed.
  Lemma nframes_sloop : forall d b, nframes P d (SLoop b) = nframesl d b.
  Proof. intros d b. rewrite <- nframes_go. destruct d; reflexivity. Qed.
  Lemma nframes_sblk : forall d b, nframes P d (SBlk b) = nframesl d b.
  Proof. intros d b. rewrite <- nframes_go. destruct d; reflexivity. Qed.

  Variables (d:nat) (call:caller).
  (** the caller advances the numbers as a call does that is unfolded [d] deep *)
  Definition call_ok : Prop := forall F w v g args b, ext2
    (match find_fn P g with Some h => match d with S d' => nposl d' (body h) + 2 | 0 => 1 end | None => 0 end)
    (match find_fn P g, d with Some h, S d' => S (nframesl d' (body h)) | _, _ => 0 end)
    (match find_fn P g with Some _ => 1 | None => 0 end) F w (call F w v g args b).
  Hypothesis C : call_ok.

  Definition stmt_ext (st:stmt) : Prop := forall rest b F w, compound st = false ->
    match st with SDecl _ _ => True | _ => ext2 (npos P d st - 1) (nframes P d st) (ncalls P st) F w (s_leaf dt call st rest b F w) end.
  Definition walk_ext (st:stmt) : Prop :=
    if compound st then forall b F w, ext2 (npos P d st) (nframes P d st) (ncalls P st) F w (walk_s P dt call st b F w) else True.

  Lemma leaf_ext : forall st, compound st = false -> stmt_ext st.
  Proof.
    intros st Hc rest b F w _.
    assert (Z : forall x, ext 0 0 w x -> ext2 0 0 0 F w (F, x)) by (intros x H; split; [apply same0|exact H]).
    assert (Df : forall w0 v, ext 0 0 w w0 -> ext2 0 0 0 F w (s1_define F w0 v)).
    { intros w0 v H. destruct (e_define F w0 v) as [S0 E]. split; [exact S0|eapply ext0; eassumption]. }
    assert (N : npos P d st - 1 = match st with SCall _ g _ => match find_fn P g with Some h => match d with S d' => nposl d' (body h) + 2 | 0 => 1 end | None => 0 end | _ => 0 end
                /\ nframes P d st = match st with SCall _ g _ => match find_fn P g, d with Some h, S d' => S (nframesl d' (body h)) | _, _ => 0 end | _ => 0 end
                /\ ncalls P st = match st with SCall _ g _ => match find_fn P g with Some _ => 1 | None => 0 end | _ => 0 end
                \/ exists v t, st = SDecl v t).
    { destruct st; try discriminate Hc; try (left; destruct d; repeat split; reflexivity); try (right; eauto; fail).
      left. destruct d as [|d']; cbn [npos nframes ncalls]; match goal with |- context [find_fn P ?gg] => destruct (find_fn P gg) end; repeat split; try reflexivity; try lia.
      unfold nposl. lia. }
    destruct N as [(Np & Nf & Nc)|(v & t & ->)]; [|exact I].
    destruct st; try discriminate Hc; try (rewrite Np, Nf, Nc); cbn [s_leaf]; try exact I;
      try (apply Z; apply e_bad); try (apply Df; apply ext_refl).
    - (* SObj *) split; [split; [reflexivity|cbn; lia]|]. cbn [snd].
      apply (note_obj_inv (ext 0 0 w)); [intros; eapply ext0; [eassumption|apply e_C]|intros; eapply ext0; [eassumption|apply e_alt]|intros; eapply ext0; [eassumption|apply e_alt]|apply ext_refl].
    - apply Z, e_acc.
    - apply Z, e_acc.
    - (* SRef *)
      assert (G : forall k0, ext2 0 0 0 F w
        (let r := s4_resolve F w p in let ex := kx k0 in
         let w1 := if ex && base_eqb (rbase r) BStat then with_bad w else w in
         let own := nacc w1 in
         let w2 := acc w1 (rbase r) (rpath r) (md_of k0) in
         let w3 := w2 in
         let '(F', w4) := s1_define F w3 v in
         let w5 := with_E (s3_through (rthru r) (V (vhid F' v) 0)) w4 in
         let w6 := with_E (s3_copy (behind p (rcont r)) [V (vhid F' v) 1; V (vhid F' v) 2; V (vhid F' v) 2]) w5 in let w6 := with_E (at_static p (vnodes F' v)) w6 in
         (F', s4_hold w6 (rbase r) (rpath r) k0 (V (vhid F' v) 0) b (rborn r) own))).
      { intro k0. cbv zeta.
        match goal with |- context [s1_define F ?x v] => assert (E3 : ext 0 0 w x) end.
        { assert (E1 : ext 0 0 w (if kx k0 && base_eqb (rbase (s4_resolve F w p)) BStat then with_bad w else w))
            by (destruct (kx k0 && base_eqb (rbase (s4_resolve F w p)) BStat); [apply e_bad|apply ext_refl]).
          eapply ext0; [exact E1|apply e_acc]. }
        match goal with |- context [s1_define F ?x v] => pose proof (Df x v E3) as D end.
        destruct (s1_define _ _ _) as [F' w4]. destruct D as [S0 E4]. split; [exact S0|]. cbn [snd] in *.
        eapply ext0; [exact E4|]. unfold s4_hold. eapply ext0; [apply e_E|]. eapply ext0; [apply e_E|]. eapply ext0; [apply e_E|apply e_H]. }
      destruct k; [exact (G KX)|exact (G KM)|exact (G KS)| |exact (G KN)]. apply Df, e_through.
    - (* SCopy *)
      pose proof (Df (s9_moveread F w w0 (vtype F v)) v (e_moveread _ _ _ _)) as D.
      destruct (s1_define _ _ _) as [F' u]. destruct D as [S0 E]. split; [exact S0|]. eapply ext0; [exact E|apply e_put].
    - (* SLoad *)
      cbv zeta.
      match goal with |- context [s1_define F ?x v] => assert (E3 : ext 0 0 w x) end.
      { match goal with |- context [if ?c then with_bad w else w] => destruct c end; [eapply ext0; [apply e_bad|apply e_acc]|apply e_acc]. }
      match goal with |- context [s1_define F ?x v] => pose proof (Df x v E3) as D end.
      destruct (s1_define _ _ _) as [F' u]. destruct D as [S0 E]. cbn [snd] in E.
      match goal with |- context [if ?c then _ else (F', _)] => destruct c end; (split; [exact S0|]); cbn [snd];
        (eapply ext0; [exact E|]); unfold s4_hold.
      + eapply ext0; [apply e_E|]. eapply ext0; [apply e_E|]. eapply ext0; [apply e_acc|apply e_H].
      + apply e_E.
    - (* SStore *) apply Z. eapply ext0; [apply e_moveread|]. eapply ext0; [apply e_acc|apply e_put].
    - (* SGst *) apply Z. eapply ext0; [apply e_moveread|]. eapply ext0; [apply e_acc|apply e_put].
    - (* SGld *)
      pose proof (Df (acc w BStat [] MR) v (e_acc _ _ _ _)) as D.
      destruct (s1_define _ _ _) as [F' u]. destruct D as [S0 E]. split; [exact S0|]. eapply ext0; [exact E|apply e_E].
    - (* SUnm *) apply Df, e_acc.
    - (* SAcc *) cbv zeta. apply Z. match goal with x : Syntax.amode |- _ => destruct x end;
        [apply e_acc|apply e_acc|eapply ext0; [|apply e_acc]; match goal with |- context [if ?c then with_bad w else w] => destruct c end; [apply e_bad|apply ext_refl]].
    - (* SRet *) apply Z. cbn [snd]. eapply ext0; [|apply e_alt]. apply (rets_inv (ext 0 0 w) F b); [|apply ext_refl].
      intros w0 iv H0. unfold ret_one. cbv zeta. destruct (fR F); [eapply ext0; [exact H0|eapply ext0; [apply e_moveread|apply e_put]]|eapply ext0; [exact H0|apply e_moveread]].
    - (* SCall *) apply C.
    - (* SRSet *) apply Z, ext_refl.
    - (* SRPut *) apply Z, e_moveread.
    - (* SKill *) apply Z. apply (end_obj_inv (ext 0 0 w)); [intros; eapply ext0; [eassumption|apply e_C]|intros; eapply ext0; [eassumption|apply e_acc]|intros; eapply ext0; [eassumption|apply e_bad]|intros; eapply ext0; [eassumption|apply e_alt]|apply ext_refl].
    - apply Z, e_alt.
  Qed.

  Lemma walk_list_ok : forall l, Forall (fun s => (compound s = false -> stmt_ext s) /\ walk_ext s) l ->
    forall b decls F w, ext2 (nposl d l) (nframesl d l) (ncallsl l) F w (walk_list P dt call (walk_s P dt call) l b decls F w).
  Proof. intros l H. induction H as [|s r [Hl Hw] _ IH]; intros b decls F w.
    - split; [apply same0|apply ext_refl].
    - assert (Step : forall F1 w1 decls1, ext2 (npos P d s) (nframes P d s) (ncalls P s) F w (F1,w1) ->
                ext2 (nposl d (s::r)) (nframesl d (s::r)) (ncallsl (s::r)) F w (walk_list P dt call (walk_s P dt call) r b decls1 F1 w1)).
      { intros F1 w1 decls1 [[I1 K1] E1]. destruct (IH b decls1 F1 w1) as [[I2 K2] E2]. cbn [fst snd] in *.
        split; [split; [congruence|unfold ncallsl in *; cbn [fold_right]; lia]|]. eapply ext_trans; [exact E1|exact E2|reflexivity|reflexivity]. }
      destruct (compound s) eqn:Cs.
      + assert (Q : walk_list P dt call (walk_s P dt call) (s::r) b decls F w =
                    let '(F1,w1) := walk_s P dt call s b F w in
                    walk_list P dt call (walk_s P dt call) r b decls F1 (s5_ended P F1 w1 b s r decls))
          by (destruct s; try discriminate Cs; reflexivity).
        rewrite Q. unfold walk_ext in Hw. rewrite Cs in Hw. specialize (Hw b F w). destruct (walk_s _ _ _ _ _ _ _) as [F1 w1].
        apply Step. destruct Hw as [S0 E]. split; [exact S0|]. cbn [snd] in *. eapply ext_trans; [exact E|apply e_ended|lia|lia].
      + destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
        * destruct s; try discriminate Ds. cbn [walk_list].
          pose proof (e_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as D. destruct (s5_declare _ _ _ _ _ _) as [F1 w1].
          apply Step. replace (npos P d (SDecl v t)) with 0 by (destruct d; reflexivity).
          replace (nframes P d (SDecl v t)) with 0 by (destruct d; reflexivity). replace (ncalls P (SDecl v t)) with 0 by reflexivity. exact D.
        * assert (Q : walk_list P dt call (walk_s P dt call) (s::r) b decls F w =
                      let w0 := s5_ended P F (tickw w) b s r decls in
                      let '(F1,w1) := s_leaf dt call s r b F w0 in walk_list P dt call (walk_s P dt call) r b decls F1 w1)
            by (destruct s; try discriminate Cs; try discriminate Ds; reflexivity).
          rewrite Q. cbv zeta. specialize (Hl eq_refl r b F (s5_ended P F (tickw w) b s r decls) Cs).
          assert (Hl' : ext2 (npos P d s - 1) (nframes P d s) (ncalls P s) F (s5_ended P F (tickw w) b s r decls)
                           (s_leaf dt call s r b F (s5_ended P F (tickw w) b s r decls))) by (destruct s; try discriminate Ds; exact Hl).
          assert (N1 : 1 <= npos P d s).
          { destruct s; try discriminate Cs; try discriminate Ds; destruct d; cbn [npos]; try lia; match goal with |- context [find_fn P ?gg] => destruct (find_fn P gg) end; lia. }
          destruct (s_leaf _ _ _ _ _ _ _) as [F1 w1]. apply Step. destruct Hl' as [S0 E]. split; [exact S0|]. cbn [snd] in *.
          eapply ext_trans; [|exact E| |]. { eapply ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]. } all: lia.
  Qed.

  Lemma walk_all : forall s, (compound s = false -> stmt_ext s) /\ walk_ext s.
  Proof. apply stmt_ind2.
    - intros s Cs. split; [intros _; apply leaf_ext; exact Cs|unfold walk_ext; rewrite Cs; exact I].
    - intros a b Ha Hb. split; [discriminate|]. intros bb F w.
      assert (Sub : forall l, Forall (fun s => (compound s = false -> stmt_ext s) /\ walk_ext s) l -> forall lp F0 w0,
        ext2 (nposl d l + 1) (nframesl d l) (ncallsl l) F0 w0
          (let i := fnblk w0 in let w1 := open_blk (Some bb) lp (S (fpos w0)) w0 in
           let '(F1,w2) := walk_list P dt call (walk_s P dt call) l i [] F0 w1 in (F1, close_blk i w2))).
      { intros l Hl lp F0 w0. cbv zeta. pose proof (@walk_list_ok l Hl (fnblk w0) [] F0 (open_blk (Some bb) lp (S (fpos w0)) w0)) as R.
        destruct (walk_list _ _ _ _ _ _ _ _ _) as [F1 w2]. destruct R as [S0 E]. split; [exact S0|]. cbn [snd] in *.
        eapply e_block. exact E. }
      cbn [walk_s]. cbv zeta. pose proof (Sub a Ha false F w) as R1. cbv zeta in R1.
      destruct (walk_list P dt call (walk_s P dt call) a (fnblk w) [] F _) as [F1 w1].
      match goal with |- context [walk_list P dt call (walk_s P dt call) b (fnblk ?u) [] ?G _] => pose proof (Sub b Hb false G u) as R2 end.
      cbv zeta in R2. destruct (walk_list P dt call (walk_s P dt call) b _ [] _ _) as [F2 w2].
      destruct R1 as [[I1 K1] E1]. destruct R2 as [[I2 K2] E2]. cbn [fst snd ffid fcall] in *.
      assert (Nc : ncalls P (SIf a b) = ncallsl a + ncallsl b) by (rewrite <- !ncalls_go; reflexivity).
      rewrite npos_sif, nframes_sif, Nc. split; [split; [cbn; congruence|cbn; lia]|]. cbn [snd].
      eapply ext_trans; [eapply ext_trans; [exact E1|exact E2|reflexivity|reflexivity]|eapply ext0; [apply e_alt|apply e_alt]|lia|lia].
    - intros b Hb. split; [discriminate|]. intros bb F w. cbn [walk_s]. cbv zeta.
      pose proof (@walk_list_ok b Hb (fnblk w) [] F (open_blk (Some bb) true (S (fpos w)) w)) as R.
      destruct (walk_list _ _ _ _ _ _ _ _ _) as [F1 w2]. destruct R as [S0 E].
      rewrite npos_sloop, nframes_sloop.
      replace (ncalls P (SLoop b)) with (ncallsl b) by (rewrite <- ncalls_go; reflexivity).
      split; [exact S0|]. cbn [snd] in *.
      eapply ext_trans; [eapply e_block; exact E|apply e_alt|lia|lia].
    - intros b Hb. split; [discriminate|]. intros bb F w. cbn [walk_s]. cbv zeta.
      pose proof (@walk_list_ok b Hb (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as R.
      destruct (walk_list _ _ _ _ _ _ _ _ _) as [F1 w2]. destruct R as [S0 E].
      rewrite npos_sblk, nframes_sblk.
      replace (ncalls P (SBlk b)) with (ncallsl b) by (rewrite <- ncalls_go; reflexivity).
      split; [exact S0|]. cbn [snd] in *.
      eapply e_block. exact E.
    - intros l b [_ Hb]. split; [discriminate|]. unfold walk_ext in *. cbn [compound] in *. intros bb F w. specialize (Hb bb F w).
      replace (npos P d (SLab l b)) with (npos P d (SBlk b)) by (destruct d; reflexivity). replace (nframes P d (SLab l b)) with (nframes P d (SBlk b)) by (destruct d; reflexivity).
      change (walk_s P dt call (SLab l b) bb F w) with
        (let '(G,u) := walk_s P dt call (SBlk b) bb F w in (G, with_alt (Catch (fnblk w) (ffid G) (Some l) (fpos u)) u)).
      destruct (walk_s P dt call (SBlk b) bb F w) as [G u]. destruct Hb as [[S1 S2] E]. cbn [fst snd] in *.
      split; [split; [exact S1|exact S2]|]. cbn [snd]. eapply ext_trans; [exact E|apply e_alt|lia|lia].
  Qed.
  Lemma walk_body_ok : forall l b decls F w, ext2 (nposl d l) (nframesl d l) (ncallsl l) F w (walk_body P dt call l b decls F w).
  Proof. intros. apply walk_list_ok. apply Forall_forall. intros s _. apply walk_all. Qed.
End W.

(** the parts of a call before and after the callee *)
Lemma e_args : forall F b n t (l:list (nat*ty*nat)) w,
  ext 0 0 w (fold_left (fun w pa => let '((p,pt),a) := pa in let ha := HArg (ffid F) n p in
                 let w := s9_moveread F w a (Some pt) in let w := with_C (mkC ha t (inr (Some t)) None) w in
                 s3_put F w a (Some pt) (V ha 0) b) l w).
Proof. intros. apply e_fold. intros u [[p pt] a]. cbv zeta. eapply ext0; [apply e_moveread|]. eapply ext0; [apply e_C|apply e_put]. Qed.
Lemma recvs_ext : forall R l Fw, ext 0 0 (snd Fw) (snd (fold_left (recv_one R) l Fw)).
Proof. intros R l Fw. apply (recvs_inv (fun Y => ext 0 0 (snd Fw) (snd Y)) R); [|apply ext_refl].
  intros [F0 u0] x X. cbn [snd] in X. unfold recv_one. pose proof (e_define F0 u0 x) as De. destruct (s1_define F0 u0 x) as [F1 w1]. destruct De as [_ X1]. cbn [snd] in *.
  eapply ext0; [exact X|]. eapply ext0; [exact X1|apply e_E]. Qed.

Lemma e_post : forall F w w2 n m t R (ds:list nat), ext n m w w2 ->
  ext2 (n+1) m 1 F w
    (let w3 := tickw w2 in let w4 := with_C (mkC R t (inr (Some (fpos w3))) None) w3 in
     fold_left (recv_one R) ds (fr_call F, w4)).
Proof. intros F w w2 n m t R ds E2. cbv zeta.
  assert (E4 : ext (n+1) m w (with_C (mkC R t (inr (Some (fpos (tickw w2)))) None) (tickw w2)))
    by (eapply ext_trans; [exact E2|eapply ext_trans; [apply e_tick|apply e_C|reflexivity|reflexivity]|lia|lia]).
  set (w4 := with_C _ _) in *. clearbody w4.
  assert (Go : forall l F0 w0, fcall F0 = fcall (fr_call F) -> ffid F0 = ffid (fr_call F) -> ext (n+1) m w w0 ->
             ext2 (n+1) m 1 F w (fold_left (recv_one R) l (F0, w0))).
  { induction l as [|x r IH]; intros F0 w0 H1 H2 E0.
    - cbn [fold_left]. split; [split; cbn [fst]; [exact H2|rewrite H1; cbn; lia]|exact E0].
    - cbn [fold_left]. unfold recv_one at 2.
      pose proof (e_define F0 w0 x) as D. destruct (s1_define F0 w0 x) as [F1 w5]. destruct D as [[I K] E5]. cbn [fst snd] in *.
      apply IH; [lia|congruence|]. eapply ext_trans; [exact E0|eapply ext0; [exact E5|apply e_E]|lia|lia]. }
  apply Go; [reflexivity|reflexivity|exact E4]. Qed.

(** the call unfolded [d] deep advances the numbers as [npos], [nframes], [ncalls] say *)
Theorem call_u_ok : forall P dt d, call_ok P d (call_u P dt d).
Proof. intros P dt. induction d as [|d IH]; unfold call_ok; intros F w v g args b.
  - cbn [call_s]. destruct (find_fn P g) as [h|] eqn:Fg; [|split; [apply same0|apply e_bad]]. cbv zeta.
    apply (@e_post F w _ 0 0). eapply ext0; [|apply e_E]. eapply ext0; [|apply e_args].
    match goal with |- ext 0 0 w (if ?c then _ else _) => destruct c; [apply ext_refl|apply e_bad] end.
  - cbn [call_s]. destruct (find_fn P g) as [h|] eqn:Fg; [|split; [apply same0|apply e_bad]]. cbv zeta. change (st_never g (fstack F)) with false. cbv iota.
    match goal with |- context [new_frame ?x] => assert (E0 : ext 0 0 w x); [|set (w1 := x) in *; clearbody w1] end.
    { eapply ext0; [|apply e_args]. match goal with |- ext 0 0 w (if ?c then _ else _) => destruct c; [apply ext_refl|apply e_bad] end. }
    set (w2 := new_frame w1). set (i := fnblk w2). set (w3 := open_blk (Some b) false (fpos w2) w2).
    set (G := new_fr P h (fnf w3) (Some (HRes (ffid F) (fcall F))) (g :: fstack F) (i, pred (fpos w3))).
    pose proof (e_params P h i G w3) as D. destruct (declare_params P h i G w3) as [G1 w4].
    match goal with |- context [walk_body P dt (call_u P dt d) (body h) i ?ds G1 ?x] =>
      assert (E5 : ext 0 0 w4 x);
      [apply e_fold; intros u p; match goal with |- context [alook_ ?a ?k] => destruct (alook_ a k) end; [apply e_E|apply ext_refl]
      |pose proof (walk_body_ok dt IH (body h) i ds G1 x) as R; destruct (walk_body P dt (call_u P dt d) (body h) i ds G1 x) as [G2 w6]] end.
    destruct D as [_ E4]. destruct R as [_ E6]. cbn [snd] in *.
    replace (nposl P d (body h) + 2) with (nposl P d (body h) + 1 + 1) by lia.
    apply (@e_post F w _ (nposl P d (body h) + 1) (S (nframesl P d (body h)))).
    assert (A : ext 0 1 w w2).
    { eapply ext_trans; [exact E0|apply e_frame|reflexivity|reflexivity]. }
    assert (B : ext (nposl P d (body h)) (nframesl P d (body h)) w3 w6).
    { eapply ext_trans; [eapply ext0; [exact E4|exact E5]|exact E6|reflexivity|reflexivity]. }
    assert (C0 : ext (nposl P d (body h) + 1) (nframesl P d (body h)) w2 (with_alt (Catch i (ffid G2) None (S (fpos w6))) (close_blk i w6))).
    { unfold i. eapply ext_trans; [eapply e_block; exact B|apply e_alt|lia|lia]. }
    eapply ext_trans; [exact A|exact C0|lia|lia].
Qed.

End WithTable.

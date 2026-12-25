(** Branches.v -- where the walk of a statement notes that control does not go on to the next position: read off the syntax ([Ms], [Ml]), and the walk
    notes it nowhere else ([walk_alts]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule CallContract TokenGhost UnfoldedFacts WalkCounters Stops.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
Variable P : prog.

(** the statement [x] that stands behind [p]: a point [a] of it that control leaves by a jump past a second branch ([Jump]), or by an exit, a return
    or not at all ([Out]); or where an object may have its end written ([Dies]) *)
Inductive spot := Jump | Out | Dies.
Definition Mfold (d:nat) (f:stmt -> nat -> Prop) : list stmt -> nat -> Prop :=
  fix go (l:list stmt) (p:nat) : Prop := match l with [] => False | y::r => f y p \/ go r (p + npos P d y) end.
Fixpoint Ms (k:spot) (dep:nat) (a:nat) : stmt -> nat -> Prop :=
  fix st_ (x:stmt) (p:nat) {struct x} : Prop :=
    let go := fix go (l:list stmt) (p:nat) {struct l} : Prop := match l with [] => False | y::r => st_ y p \/ go r (p + npos P dep y) end in
    match x with
    | SIf u v => (k = Jump /\ a = p + nposl P dep u) \/ go u p \/ go v (p + nposl P dep u + 1)
    | SLoop l | SBlk l | SLab _ l => go l p
    | SRet _ | SExit _ => k = Out /\ a = S p
    | SKill _ => k = Dies /\ a = S p
    | SCall _ g _ => match find_fn P g with
                     | Some h => match dep with S d => Mfold d (Ms k d a) (body h) (S p) | 0 => False end
                     | None => False end
    | _ => False end.
Definition Ml (k:spot) (d a:nat) : list stmt -> nat -> Prop := Mfold d (Ms k d a).
Lemma Ml_cons : forall k d a y r p, Ml k d a (y::r) p = (Ms k d a y p \/ Ml k d a r (p + npos P d y)).
Proof. reflexivity. Qed.
Lemma Ms_go : forall k d a l p,
  (fix go (l:list stmt) (p:nat) {struct l} : Prop := match l with [] => False | y::r => Ms k d a y p \/ go r (p + npos P d y) end) l p = Ml k d a l p.
Proof. intros k d a. induction l as [|y r IH]; intro p; [reflexivity|]. exact (f_equal (or (Ms k d a y p)) (IH (p + npos P d y))). Qed.
Lemma Ms_if : forall k d u v p a, Ms k d a (SIf u v) p = ((k = Jump /\ a = p + nposl P d u) \/ Ml k d a u p \/ Ml k d a v (p + nposl P d u + 1)).
Proof. intros. rewrite <- !Ms_go. destruct d; reflexivity. Qed.
Lemma Ms_loop : forall k d l p a, Ms k d a (SLoop l) p = Ml k d a l p.
Proof. intros. rewrite <- Ms_go. destruct d; reflexivity. Qed.
Lemma Ms_blk : forall k d l p a, Ms k d a (SBlk l) p = Ml k d a l p.
Proof. intros. rewrite <- Ms_go. destruct d; reflexivity. Qed.
Lemma Ms_lab : forall k d n l p a, Ms k d a (SLab n l) p = Ml k d a l p.
Proof. intros. rewrite <- Ms_go. destruct d; reflexivity. Qed.
Lemma Ms_call : forall k d v g args h p a, find_fn P g = Some h -> Ms k (S d) a (SCall v g args) p = Ml k d a (body h) (S p).
Proof. intros k d v g args h p a E. cbn [Ms]. rewrite E. reflexivity. Qed.
Lemma nposl_cons : forall d y r, nposl P d (y::r) = npos P d y + nposl P d r.
Proof. reflexivity. Qed.
Lemma npos_lab : forall d m l, npos P d (SLab m l) = nposl P d l + 1.
Proof. intros. replace (npos P d (SLab m l)) with (npos P d (SBlk l)) by (destruct d; reflexivity). apply npos_sblk. Qed.

(** the points are points of the statement: for a jump the first may be the one before it, and never its last; for an exit the other way round *)
Definition inr_ (k:spot) (p n a:nat) : Prop := match k with Jump => p <= a < p + n | _ => p < a <= p + n end.
Lemma Ml_in_ : forall k d a l, Forall (fun x => forall p, Ms k d a x p -> inr_ k p (npos P d x) a) l -> forall p, Ml k d a l p -> inr_ k p (nposl P d l) a.
Proof. intros k d a l H. induction H as [|y r Hy _ IH]; intros p X; [destruct X|]. rewrite Ml_cons in X. rewrite nposl_cons.
  unfold inr_ in *. destruct X as [X|X]; [apply Hy in X|apply IH in X]; destruct k; lia. Qed.
Lemma Ms_in : forall k d a x p, Ms k d a x p -> inr_ k p (npos P d x) a.
Proof. intros k. induction d as [d IHd] using lt_wf_ind. intros a. apply (@stmt_ind2 (fun x => forall p, Ms k d a x p -> inr_ k p (npos P d x) a)).
  - intros s Cs p X. destruct s; try discriminate Cs; try (destruct d; destruct X; fail).
    + assert (Y : k = Out /\ a = S p) by (destruct d; exact X). destruct Y as [-> ->]. unfold inr_. destruct d; cbn [npos]; lia.
    + match goal with f : nat |- _ => destruct (find_fn P f) as [h|] eqn:E; [|destruct d; cbn [Ms] in X; rewrite E in X; destruct X] end.
      destruct d as [|d']; [cbn [Ms] in X; rewrite E in X; destruct X|]. rewrite (@Ms_call k d' _ _ _ h p a E) in X.
      match goal with |- inr_ _ _ ?n _ => assert (Nc : n = nposl P d' (body h) + 3) by (cbn [npos]; rewrite E; reflexivity) end. rewrite Nc.
      apply Ml_in_ in X; [|apply Forall_forall; intros y _; apply IHd; lia]. unfold inr_ in *. destruct k; lia.
    + assert (Y : k = Dies /\ a = S p) by (destruct d; exact X). destruct Y as [-> ->]. unfold inr_. destruct d; cbn [npos]; lia.
    + assert (Y : k = Out /\ a = S p) by (destruct d; exact X). destruct Y as [-> ->]. unfold inr_. destruct d; cbn [npos]; lia.
  - intros u v Hu Hv p X. rewrite Ms_if in X. rewrite npos_sif. destruct X as [[-> ->]|[X|X]]; [unfold inr_; lia| |].
    + apply (@Ml_in_ _ _ _ _ Hu) in X. unfold inr_ in *. destruct k; lia.
    + apply (@Ml_in_ _ _ _ _ Hv) in X. unfold inr_ in *. destruct k; lia.
  - intros l H p X. rewrite Ms_loop in X. rewrite npos_sloop. apply (@Ml_in_ _ _ _ _ H) in X. unfold inr_ in *. destruct k; lia.
  - intros l H p X. rewrite Ms_blk in X. rewrite npos_sblk. apply (@Ml_in_ _ _ _ _ H) in X. unfold inr_ in *. destruct k; lia.
  - intros n l H p X. rewrite Ms_lab, <- (Ms_blk k d l p a) in X. rewrite npos_lab, <- npos_sblk. exact (H p X). Qed.
Lemma Ml_in : forall k d a l p, Ml k d a l p -> inr_ k p (nposl P d l) a.
Proof. intros k d a l. apply Ml_in_. apply Forall_forall. intros x _ p. apply Ms_in. Qed.

(** an entry is one that [X] knows of *)
Definition known (X:spot -> nat -> Prop) (r:way) : Prop :=
  match r with Goto a _ => X Jump a | Stop a | Leave a _ _ => X Out a | Ends _ _ a => X Dies a | _ => True end.
(** the entries that [w'] has beyond those of [w] are known *)
Definition alts (X:spot -> nat -> Prop) (w w':facts) : Prop := exists new, falt w' = new ++ falt w /\ Forall (known X) new.
(** nothing of the blocks or the pairs is touched *)
Definition same_alt (w w':facts) : Prop := falt w' = falt w /\ fnblk w' = fnblk w /\ fblk w' = fblk w.
Lemma sa_refl : forall w, same_alt w w. Proof. repeat split. Qed.
Lemma sa_trans : forall a b c, same_alt a b -> same_alt b c -> same_alt a c.
Proof. intros a b c (A & B & C) (D & E & F). repeat split; congruence. Qed.
Lemma sa_blook : forall w w' i, same_alt w w' -> blook w' i = blook w i.
Proof. intros w w' i (_ & _ & C). unfold blook. rewrite C. reflexivity. Qed.
Lemma alts_same : forall X w w', same_alt w w' -> alts X w w'.
Proof. intros X w w' (E & _). exists []. split; [exact E|constructor]. Qed.
Lemma alts_weak : forall (X Y:spot -> nat -> Prop) w w', (forall k a, X k a -> Y k a) -> alts X w w' -> alts Y w w'.
Proof. intros X Y w w' H (new & E & F). exists new. split; [exact E|]. eapply Forall_impl; [|exact F]. intros r K. destruct r; cbn in *; auto. Qed.
Lemma alts_trans : forall X w w1 w2, alts X w w1 -> alts X w1 w2 -> alts X w w2.
Proof. intros X w w1 w2 (n1 & E1 & F1) (n2 & E2 & F2). exists (n2 ++ n1). split; [rewrite E2, E1, app_assoc; reflexivity|apply Forall_app; auto]. Qed.
(** ... and around it what touches nothing *)
Lemma alts_wrap : forall X w w1 w2 w3, same_alt w w1 -> alts X w1 w2 -> same_alt w2 w3 -> alts X w w3.
Proof. intros X w w1 w2 w3 (A & _) (new & E & F) (B & _). exists new. split; [congruence|exact F]. Qed.
Lemma alts_one : forall (X:spot -> nat -> Prop) w w1 r, alts X w w1 -> known X r -> alts X w (with_alt r w1).
Proof. intros X w w1 r (new & E & F) K. exists (r :: new). split; [cbn [with_alt falt]; rewrite E; reflexivity|constructor; assumption]. Qed.
Lemma alts_incl : forall X w w', alts X w w' -> incl (falt w) (falt w').
Proof. intros X w w' (new & E & _) r I. rewrite E. apply in_or_app. right. exact I. Qed.

(* ---------- what writes no entry ---------- *)
Lemma sa_fold : forall A (f:facts -> A -> facts), (forall w a, same_alt w (f w a)) -> forall l w, same_alt w (fold_left f l w).
Proof. intros A f H. induction l as [|x r IH]; intro w; [apply sa_refl|]. cbn [fold_left]. eapply sa_trans; [apply H|apply IH]. Qed.
Lemma sa_decay : forall F w v d n b, same_alt w (s1_decay F w v d n b).
Proof. intros. unfold s1_decay. destruct (vtype F v) as [[| |[] s]|]; try apply sa_refl; destruct d as [[| |[] s']|]; try apply sa_refl; repeat split. Qed.
Lemma sa_put : forall F w u d c b, same_alt w (s3_put F w u d c b).
Proof. intros. unfold s3_put. eapply sa_trans; [|apply sa_decay]. repeat split. Qed.
Lemma sa_define : forall F w v, same_alt w (snd (s1_define F w v)).
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); repeat split. Qed.
Lemma sa_declare : forall F w b sq v early, same_alt w (snd (s5_declare F w b sq v early)).
Proof. intros. unfold s5_declare. destruct early; repeat split. Qed.
Lemma sa_params : forall Q g b F w, same_alt w (snd (declare_params Q g b F w)).
Proof. intros. unfold declare_params.
  assert (H : forall (f:frame*facts -> nat*ty -> frame*facts), (forall x p, same_alt (snd x) (snd (f x p))) ->
              forall l x, same_alt (snd x) (snd (fold_left f l x))).
  { intros f Hf. induction l as [|p r IH]; intro x; [apply sa_refl|]. cbn [fold_left]. eapply sa_trans; [apply Hf|apply IH]. }
  apply H with (x := (F,w)). intros [G u] p. cbn [fst snd]. pose proof (sa_declare G u b (bs (blook u b) - 1) (fst p) (s5_early Q G (body g) (fst p))) as D.
  destruct (s5_declare _ _ _ _ _ _) as [G' u']. exact D. Qed.
Lemma sa_ended : forall Q F w b st rest decls, same_alt w (s5_ended Q F w b st rest decls).
Proof. intros. unfold s5_ended. apply sa_fold. intros u v. destruct (ends_here Q F st rest v); repeat split. Qed.
Lemma sa_through : forall F w pl, same_alt w (s7_read_through F w pl).
Proof. intros. unfold s7_read_through. apply sa_fold. intros. repeat split. Qed.

Variable dt : nat -> bool.
Lemma sa_leaf : forall call st rest b F w, (forall v g args, st <> SCall v g args) -> (forall v t, st <> SObj v t) -> stops st = false -> (forall v, st <> SKill v) ->
  same_alt w (snd (s_leaf dt call st rest b F w)).
Proof. intros call st rest b F w Nc No Ns Nk.
  assert (Df : forall x v, same_alt w x -> same_alt w (snd (s1_define F x v))).
  { intros x v H. eapply sa_trans; [exact H|apply sa_define]. }
  destruct st; cbn [s_leaf]; try (exfalso; eapply Nc; reflexivity); try (exfalso; eapply No; reflexivity); try discriminate Ns; try (exfalso; eapply Nk; reflexivity); try (repeat split; fail); try (apply Df; repeat split; fail).
  - (* SRef *) assert (G : forall k0, same_alt w (snd
        (let r := s4_resolve F w p in let ex := kx k0 in
         let w1 := if ex && base_eqb (rbase r) BStat then with_bad w else w in
         let own := nacc w1 in
         let w2 := acc w1 (rbase r) (rpath r) (md_of k0) in
         let '(F', w4) := s1_define F w2 v in
         let w5 := with_E (s3_through (rthru r) (V (vhid F' v) 0)) w4 in
         let w6 := with_E (s3_copy (behind p (rcont r)) [V (vhid F' v) 1; V (vhid F' v) 2; V (vhid F' v) 2]) w5 in
         let w6 := with_E (at_static p (vnodes F' v)) w6 in
         (F', s4_hold w6 (rbase r) (rpath r) k0 (V (vhid F' v) 0) b (rborn r) own)))).
    { intro k0. cbv zeta. match goal with |- context [s1_define F ?x v] => assert (E : same_alt w x) end.
      { destruct (kx k0 && base_eqb (rbase (s4_resolve F w p)) BStat); repeat split. }
      match goal with |- context [s1_define F ?x v] => pose proof (Df x v E) as D end.
      destruct (s1_define _ _ _) as [F' w4]. cbn [snd] in *. eapply sa_trans; [exact D|repeat split]. }
    destruct k; [exact (G KX)|exact (G KM)|exact (G KS)| |exact (G KN)]. apply Df, sa_through.
  - (* SCopy *) pose proof (Df (s9_moveread F w w0 (vtype F v)) v ltac:(repeat split)) as D.
    destruct (s1_define _ _ _) as [F' u]. cbn [snd] in *. eapply sa_trans; [exact D|apply sa_put].
  - (* SLoad *) cbv zeta. match goal with |- context [s1_define F ?x v] => assert (E : same_alt w x) end.
    { match goal with |- context [if ?c then with_bad w else w] => destruct c end; repeat split. }
    match goal with |- context [s1_define F ?x v] => pose proof (Df x v E) as D end.
    destruct (s1_define _ _ _) as [F' u]. cbn [snd] in D.
    match goal with |- context [if ?c then _ else (F', _)] => destruct c end; cbn [snd]; (eapply sa_trans; [exact D|repeat split]).
  - (* SStore *) cbn [snd]. eapply sa_trans; [|apply sa_put]. repeat split.
  - (* SGst *) cbn [snd]. eapply sa_trans; [|apply sa_put]. repeat split.
  - (* SGld *) pose proof (Df (acc w BStat [] MR) v ltac:(repeat split)) as D.
    destruct (s1_define _ _ _) as [F' u]. cbn [snd] in *. eapply sa_trans; [exact D|repeat split].
  - (* SAcc *) cbv zeta. cbn [snd]. destruct m; try (repeat split; fail).
    destruct (base_eqb (rbase (s4_resolve F w p)) BStat); repeat split.
  Qed.
Lemma sa_rets : forall F b l w, same_alt w (fold_left (ret_one F b) l w).
Proof. intros. apply (rets_inv (same_alt w) F b); [|apply sa_refl].
  intros w0 iv H0. unfold ret_one. cbv zeta. destruct (fR F); [|eapply sa_trans; [exact H0|repeat split]].
  eapply sa_trans; [|apply sa_put]. eapply sa_trans; [exact H0|repeat split]. Qed.

(* ---------- the walk ---------- *)
Definition alts_s (d:nat) (s:stmt) : Prop :=
  if compound s then forall b F w, alts (fun k a => Ms k d a s (fpos w)) w (snd (walk_s P dt (call_u P dt d) s b F w))
  else forall rest b F w, (match s with SDecl _ _ => False | _ => True end) -> 1 <= fpos w ->
         alts (fun k a => Ms k d a s (fpos w - 1)) w (snd (s_leaf dt (call_u P dt d) s rest b F w)).
Lemma walk_moves : forall d l b decls F w,
  ext (nposl P d l) (nframesl P d l) w (snd (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l b decls F w)).
Proof. intros d l b decls F w.
  destruct (@walk_list_ok _ P dt d (call_u P dt d) l (proj2 (Forall_forall _ _) (fun x _ => walk_all dt (call_u_ok P dt d) x)) b decls F w) as [_ E].
  exact E. Qed.

Lemma alts_list : forall d l, Forall (alts_s d) l -> forall b decls F w,
  alts (fun k a => Ml k d a l (fpos w)) w (snd (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l b decls F w)).
Proof. intros d l H. induction H as [|s r Hs _ IH]; intros b decls F w.
  - apply alts_same, sa_refl.
  - assert (Step : forall F1 w1 x decls1, alts (fun k a => Ms k d a s (fpos w)) w w1 -> same_alt w1 x -> fpos x = fpos w + npos P d s ->
              alts (fun k a => Ml k d a (s::r) (fpos w)) w (snd (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) r b decls1 F1 x))).
    { intros F1 w1 x decls1 A1 Sx Pp. pose proof (IH b decls1 F1 x) as A2. rewrite Pp in A2. eapply alts_trans.
      - eapply alts_weak; [|exact A1]. intros k a X. cbv beta. rewrite Ml_cons. left. exact X.
      - eapply alts_wrap; [exact Sx| |apply sa_refl]. eapply alts_weak; [|exact A2]. intros k a X. cbv beta. rewrite Ml_cons. right. exact X. }
    destruct (walk_all dt (call_u_ok P dt d) s) as [Ws Wc].
    destruct (compound s) eqn:Cs.
    + assert (Q : walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) (s::r) b decls F w =
                  let '(F1,w1) := walk_s P dt (call_u P dt d) s b F w in
                  walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) r b decls F1 (s5_ended P F1 w1 b s r decls))
        by (destruct s; try discriminate Cs; reflexivity).
      rewrite Q. unfold alts_s in Hs. rewrite Cs in Hs. specialize (Hs b F w). unfold walk_ext in Wc. rewrite Cs in Wc. specialize (Wc b F w).
      destruct (walk_s _ _ _ _ _ _ _) as [F1 w1]. destruct Wc as [_ E]. cbn [fst snd] in *.
      apply (Step F1 w1 _ decls Hs (sa_ended _ _ _ _ _ _ _)).
      rewrite (ext_pos (e_ended P F1 w1 b s r decls)), (ext_pos E). lia.
    + destruct (match s with SDecl _ _ => true | _ => false end) eqn:Ds.
      * destruct s; try discriminate Ds. cbn [walk_list].
        pose proof (sa_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as D.
        pose proof (e_declare F w b (decl_seq w b r v) v (s5_early P F r v)) as De.
        destruct (s5_declare _ _ _ _ _ _) as [F1 w1]. destruct De as [_ E]. cbn [fst snd] in *.
        apply (Step F1 w1 w1); [apply alts_same, D|apply sa_refl|].
        rewrite (ext_pos E). replace (npos P d (SDecl v t)) with 0 by (destruct d; reflexivity). reflexivity.
      * assert (Q : walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) (s::r) b decls F w =
                    let w0 := s5_ended P F (tickw w) b s r decls in
                    let '(F1,w1) := s_leaf dt (call_u P dt d) s r b F w0 in walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) r b decls F1 w1)
          by (destruct s; try discriminate Cs; try discriminate Ds; reflexivity).
        rewrite Q. cbv zeta. unfold alts_s in Hs. rewrite Cs in Hs.
        set (w0 := s5_ended P F (tickw w) b s r decls) in *.
        assert (E0 : ext 1 0 w w0) by (eapply ext_trans; [apply e_tick|apply e_ended|reflexivity|reflexivity]).
        assert (A0 : same_alt w w0) by (eapply sa_trans; [|apply sa_ended]; repeat split).
        assert (P0 : fpos w0 = fpos w + 1) by exact (ext_pos E0).
        assert (Nd : match s with SDecl _ _ => False | _ => True end) by (destruct s; try discriminate Ds; exact Logic.I).
        specialize (Hs r b F w0 Nd ltac:(lia)).
        assert (Ee : ext (npos P d s - 1) (nframes P d s) w0 (snd (s_leaf dt (call_u P dt d) s r b F w0))).
        { specialize (Ws eq_refl r b F w0 Cs). destruct s; try discriminate Ds; exact (proj2 Ws). }
        assert (N1 : 1 <= npos P d s).
        { destruct s; try discriminate Cs; try discriminate Ds; destruct d; cbn [npos]; try lia; match goal with |- context [find_fn P ?gg] => destruct (find_fn P gg) end; lia. }
        destruct (s_leaf dt (call_u P dt d) s r b F w0) as [F1 w1]. cbn [fst snd] in *.
        apply (Step F1 w1 w1).
        -- replace (fpos w0 - 1) with (fpos w) in Hs by lia. eapply alts_wrap; [exact A0|exact Hs|apply sa_refl].
        -- apply sa_refl.
        -- rewrite (ext_pos Ee). lia. Qed.

(** a block opened, walked and closed *)
Lemma alts_block : forall d l, Forall (alts_s d) l -> forall par lp F w,
  let w3 := close_blk (fnblk w) (snd (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l (fnblk w) [] F (open_blk (Some par) lp (S (fpos w)) w))) in
  alts (fun k a => Ml k d a l (fpos w)) w w3 /\ fpos w3 = fpos w + nposl P d l + 1.
Proof. intros d l H par lp F w w3.
  pose proof (alts_list H (fnblk w) [] F (open_blk (Some par) lp (S (fpos w)) w)) as (new & E & Fa).
  pose proof (walk_moves d l (fnblk w) [] F (open_blk (Some par) lp (S (fpos w)) w)) as M.
  split; [exists new; split; [exact E|exact Fa]|]. unfold w3. cbn [close_blk fpos]. rewrite (ext_pos M). cbn [open_blk fpos]. lia. Qed.

Lemma walk_alts : forall d s, alts_s d s.
Proof. induction d as [d IHd] using lt_wf_ind. apply (@stmt_ind2 (alts_s d)).
  - intros s Cs. unfold alts_s. rewrite Cs. intros rest b F w Nd P1.
    destruct (match s with SCall _ _ _ => true | _ => false end) eqn:Sc.
    2:{ destruct (match s with SObj _ _ | SRet _ | SExit _ | SKill _ => true | _ => false end) eqn:So.
        2:{ apply alts_same, sa_leaf; [intros v g args E; subst s; discriminate Sc|intros v t E; subst s; discriminate So|destruct s; try discriminate So; reflexivity|intros v E; subst s; discriminate So]. }
        assert (Pw : fpos w = S (fpos w - 1)) by lia.
        destruct s; try discriminate So; cbn [s_leaf snd].
        - match goal with |- alts ?X w _ => apply (note_obj_inv (alts X w)) end; [| | |apply alts_same, sa_refl].
          + intros c0 x (new & E & Fa). exists new. auto.
          + intros x0 x H. apply alts_one; [exact H|exact Logic.I].
          + intros f0 o0 b0 s0 x H. apply alts_one; [exact H|exact Logic.I].
        - apply alts_one; [apply alts_same, sa_rets|]. cbn [known]. destruct d; split; try reflexivity; exact Pw.
        - unfold end_obj. destruct (alook_ (fobj F) v) as [[bo so]|]; [|apply alts_same, sa_refl]. destruct (Nat.eqb bo b); [|apply alts_same; repeat split]. cbv zeta.
          match goal with |- alts ?X w (if _ then _ else with_alt ?r ?x) => assert (A : alts X w (with_alt r x)) end.
          { apply alts_one; [apply alts_same; repeat split|]. cbn [known]. destruct d; split; try reflexivity; exact Pw. }
          destruct (existsb _ rest); [|exact A]. destruct A as (new & E & Fa). exists new. split; [exact E|exact Fa].
        - apply alts_one; [apply alts_same, sa_refl|]. destruct (Nat.eqb l never_lab); cbn [known]; destruct d; split; try reflexivity; exact Pw. }
    destruct s; try discriminate Sc. rename f into g.
    assert (Recv : forall R l Fw, same_alt (snd Fw) (snd (fold_left (recv_one R) l Fw))).
    { intros R. induction l as [|y r IH]; intros Fw; [apply sa_refl|]. cbn [fold_left]. eapply sa_trans; [|apply IH]. destruct Fw as [G0 u0]. unfold recv_one.
      pose proof (sa_define G0 u0 y) as D. destruct (s1_define G0 u0 y) as [G1 u1]. cbn [snd] in *. eapply sa_trans; [exact D|repeat split]. }
    cbn [s_leaf]. destruct d as [|d']; cbn [call_s]; destruct (find_fn P g) as [h|] eqn:Fg; try (apply alts_same; repeat split; fail).
    + cbv zeta.
      match goal with |- alts _ w (snd (fold_left (recv_one ?R) dsts ?x)) => assert (A : same_alt w (snd (fold_left (recv_one R) dsts x))) end.
      { eapply sa_trans; [|apply Recv]. cbn [snd].
        match goal with |- same_alt w (with_C _ (tickw (with_E _ ?u))) => assert (X : same_alt w u) end.
        { eapply sa_trans; [|apply sa_fold; intros u0 [[p pt] a0]; eapply sa_trans; [|apply sa_put]; repeat split].
          match goal with |- context [if ?c then w else with_bad w] => destruct c end; repeat split. }
        eapply sa_trans; [exact X|repeat split]. }
      apply alts_same, A.
    + cbv zeta. unfold st_never. unfold walk_body.
      match goal with |- alts _ w (snd (fold_left (recv_one ?R) dsts (_, ?z))) => set (Rr := R) end.
      match goal with |- context [if ?c then w else with_bad w] => set (wb := if c then w else with_bad w) end.
      match goal with |- context [fold_left ?f ?l wb] => set (w1 := fold_left f l wb) end.
      assert (A1 : same_alt w w1).
      { eapply sa_trans with wb; [unfold wb; match goal with |- context [if ?c then w else with_bad w] => destruct c end; repeat split|].
        unfold w1. apply sa_fold. intros u0 [[p pt] a0]. eapply sa_trans; [|apply sa_put]. repeat split. }
      assert (E1 : fpos w1 = fpos w).
      { unfold w1. enough (ext 0 0 wb (fold_left
          (fun w0 '(p, pt, a) => s3_put F (with_C (mkC (HArg (ffid F) (fcall F) p) (fpos w) (inr (Some (fpos w))) None) (s9_moveread F w0 a (Some pt))) a (Some pt) (V (HArg (ffid F) (fcall F) p) 0) b)
          (combine (params h) args) wb)) as E.
        { rewrite (ext_pos E). unfold wb. match goal with |- context [if ?c then w else with_bad w] => destruct c end; cbn; lia. }
        apply e_fold. intros u0 [[p pt] a0]. eapply ext0; [apply e_moveread|]. eapply ext0; [apply e_C|apply e_put]. }
      set (w2 := new_frame w1).
      match goal with |- context [declare_params P h ?i ?G ?u] => pose proof (sa_params P h i G u) as A3; pose proof (e_params P h i G u) as E3;
        destruct (declare_params P h i G u) as [G1 w3] end.
      cbn [snd] in A3. destruct E3 as [_ E3]. cbn [snd] in E3.
      match goal with |- context [fold_left ?f (params h) w3] => set (w4 := fold_left f (params h) w3) end.
      assert (A4 : same_alt w3 w4). { unfold w4. apply sa_fold. intros u0 p0. destruct (alook_ _ _); repeat split. }
      assert (E4 : ext 0 0 w3 w4). { unfold w4. apply e_fold. intros u0 p0. destruct (alook_ _ _); [apply e_E|apply ext_refl]. }
      assert (E24 : ext 0 0 (open_blk (Some b) false (fpos w2) w2) w4) by (eapply ext0; eassumption).
      assert (A24 : same_alt (open_blk (Some b) false (fpos w2) w2) w4) by (eapply sa_trans; eassumption).
      assert (Fa : Forall (alts_s d') (body h)) by (apply Forall_forall; intros x _; apply IHd; lia).
      pose proof (alts_list Fa (fnblk w2) (map fst (params h)) G1 w4) as (new & Ea & Fn).
      match goal with |- context [walk_list ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 w4] =>
        change (walk_list a1 a2 a3 a4 a5 a6 a7 a8 w4) with (walk_list P dt (call_u P dt d') (walk_s P dt (call_u P dt d')) (body h) a6 a7 a8 w4) end.
      destruct (walk_list _ _ _ _ _ _ _ _ _) as [G2 w5]. cbn [fst snd] in Ea, Fn.
      match goal with |- alts _ w (snd (fold_left (recv_one Rr) dsts (_, ?z))) => set (w9 := z) end.
      eapply alts_wrap; [apply sa_refl| |apply (Recv Rr)]. cbn [snd].
      assert (P4 : fpos w4 = fpos w) by (rewrite (ext_pos E24); cbn [open_blk fpos w2 new_frame]; lia).
      assert (Fb : falt w4 = falt w) by (destruct A24 as (X & _); destruct A1 as (Y & _); unfold w2 in X; cbn [open_blk new_frame falt] in X; congruence).
      assert (Spos : S (fpos w - 1) = fpos w4) by lia.
      eexists (_ :: new). split; [unfold w9; cbn [with_C tickw with_alt close_blk falt]; rewrite Ea, Fb; reflexivity|].
      constructor; [exact Logic.I|]. eapply Forall_impl; [|exact Fn]. intros r K. destruct r; cbn [known] in *; try exact Logic.I;
        rewrite (@Ms_call _ d' dsts g args h _ _ Fg), Spos; exact K.
  - intros u v Hu Hv. unfold alts_s. cbn [compound]. intros bb F w. cbn [walk_s]. cbv zeta.
    destruct (alts_block Hu bb false F w) as (A1 & Px).
    destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) u (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as [F1 w1].
    cbn [fst snd] in A1, Px. set (x1 := close_blk (fnblk w) w1) in *.
    destruct (alts_block Hv bb false F1 x1) as (A2 & _).
    destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) v (fnblk x1) [] F1 (open_blk (Some bb) false (S (fpos x1)) x1)) as [F2 w2].
    cbn [fst snd] in A2 |- *. rewrite Px in A2. apply alts_one; [apply alts_one|exact Logic.I].
    + eapply alts_trans; [eapply alts_weak; [|exact A1]|eapply alts_weak; [|exact A2]]; intros k a X; cbv beta; rewrite Ms_if; [right; left|right; right]; exact X.
    + cbn [known]. rewrite Ms_if, Px. left. split; [reflexivity|lia].
  - intros l H. unfold alts_s. cbn [compound]. intros bb F w. cbn [walk_s]. cbv zeta.
    destruct (alts_block H bb true F w) as (A & _).
    destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l (fnblk w) [] F (open_blk (Some bb) true (S (fpos w)) w)) as [F1 w1].
    cbn [fst snd] in *. apply alts_one; [|exact Logic.I]. eapply alts_weak; [|exact A]. intros k a X. cbv beta. rewrite Ms_loop. exact X.
  - intros l H. unfold alts_s. cbn [compound]. intros bb F w. cbn [walk_s]. cbv zeta.
    destruct (alts_block H bb false F w) as (A & _).
    destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as [F1 w1].
    cbn [fst snd] in *. eapply alts_weak; [|exact A]. intros k a X. cbv beta. rewrite Ms_blk. exact X.
  - intros m l H. unfold alts_s. cbn [compound]. intros bb F w. specialize (H bb F w). cbn [walk_s] in *. cbv zeta in H |- *.
    destruct (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l (fnblk w) [] F (open_blk (Some bb) false (S (fpos w)) w)) as [F1 w1].
    cbn [fst snd] in *. apply alts_one; [|exact Logic.I]. eapply alts_weak; [|exact H]. intros k a X. cbv beta in *. rewrite Ms_blk in X. rewrite Ms_lab. exact X. Qed.
Lemma walk_known : forall d l b decls F w,
  alts (fun k a => Ml k d a l (fpos w)) w (snd (walk_list P dt (call_u P dt d) (walk_s P dt (call_u P dt d)) l b decls F w)).
Proof. intros d l. apply alts_list. apply Forall_forall. intros x _. apply walk_alts. Qed.
End WithTable.

(** in the facts of a whole body, every entry is one that the syntax knows of *)
Lemma facts_known : forall {TB:Table} (P:prog) (dt:nat -> bool) (D:nat) (g:fn),
  Forall (known (fun k a => Ml P k D a (body g) 1)) (falt (facts_u P dt D g)).
Proof. intros TB P dt D g. unfold facts_u. cbv zeta.
  set (w0 := open_blk None false 1 facts0).
  set (w1 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) w0)).
  set (F0 := new_fr P g 0 (Some HRet) [fname g] (0,0)).
  pose proof (sa_params P g 0 F0 w1) as S2. pose proof (e_params P g 0 F0 w1) as [_ E2].
  destruct (declare_params P g 0 F0 w1) as [F1 w2] eqn:Ed. cbn [snd] in S2, E2.
  match goal with |- context [fold_left ?f ?l w2] => set (w3 := fold_left f l w2) end.
  assert (S3 : same_alt w2 w3) by (unfold w3; apply sa_fold; intros u pa; repeat split).
  assert (E3 : ext 0 0 w2 w3) by (unfold w3; apply e_fold; intros u pa; eapply ext0; [apply e_C|apply e_E]).
  assert (P3 : fpos w3 = 1) by (rewrite (ext_pos E3), (ext_pos E2); reflexivity).
  assert (F3 : falt w3 = []) by (destruct S3 as (X & _), S2 as (Y & _); rewrite X, Y; reflexivity).
  destruct (walk_known P dt D (body g) 0 (map fst (params g)) F1 w3) as (new & E & N). rewrite P3 in N. rewrite F3, app_nil_r in E.
  unfold walk_body.
  destruct (walk_list P dt (call_u P dt D) (walk_s P dt (call_u P dt D)) (body g) 0 (map fst (params g)) F1 w3) as [F4 w4]. cbn [snd close_blk falt] in *.
  rewrite E. exact N. Qed.
Lemma facts_jump : forall {TB:Table} (P:prog) (dt:nat -> bool) (D:nat) (g:fn) a q, In (Goto a q) (falt (facts_u P dt D g)) -> Ml P Jump D a (body g) 1.
Proof. intros TB P dt D g a q I. exact (proj1 (Forall_forall _ _) (facts_known P dt D g) _ I). Qed.
Lemma facts_left : forall {TB:Table} (P:prog) (dt:nat -> bool) (D:nat) (g:fn) a, left (facts_u P dt D g) a -> Ml P Out D a (body g) 1.
Proof. intros TB P dt D g a [I|(f & l & I)]; exact (proj1 (Forall_forall _ _) (facts_known P dt D g) _ I). Qed.

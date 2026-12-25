(** WeakenDecide.v -- [InstanceAnyKind.weakening] as a boolean, proved sound.  A new statement needs a case in [dec_s] where it moves a value, and
    in [st_uses] where it transfers one. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Ways ModuleInline TypeParamWeakening InstanceAnyKind InstanceDecide.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
Variables (P1:prog) (g1:fn) (P2:prog) (g2:fn).
Abbreviation t1 := (infer P1 g1).
Abbreviation t2 := (infer P2 g2).
Definition G0 := mkFr 0 t1 (ret g1) [] [] [] None [] 0 (0,0).

Definition weak_b (a' a:option ty) : bool := implb (excl_ty a') (excl_ty a) && implb (carries a') (carries a).
Lemma weak_ok : forall a' a, weak_b a' a = true -> weak a' a.
Proof. intros a' a H. apply andb_prop in H as [A B]. split; intro E; [rewrite E in A; exact A|rewrite E in B; exact B]. Qed.

(* ---------- covered ---------- *)
Lemma transfers_uses : forall F s v, is_kill s = false -> transfers P1 F s v = true -> In v (st_uses s).
Proof. intros F s v K H. destruct s; cbn [transfers is_kill] in *; try discriminate K; try (apply andb_prop in H as [_ H]; discriminate H).
  all: apply andb_prop in H as [_ H]; cbn [st_uses].
  - apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply Nat.eqb_eq in H. subst. left. reflexivity.
  - apply andb_prop in H as [H _]. apply Nat.eqb_eq in H. subst. left. reflexivity.
  - apply existsb_exists in H as ([i u] & I & H). apply andb_prop in H as [H _]. cbn [snd] in H. apply Nat.eqb_eq in H. subst. exact (in_combine_r _ _ _ _ I).
  - destruct (find_fn P1 f) as [h|]; [|discriminate H]. revert H. generalize (params h). induction args as [|a r IH]; intros [|p q] H; try discriminate H.
    cbn [existsb2] in H. apply orb_true_iff in H as [H|H]; [apply andb_prop in H as [H _]; apply Nat.eqb_eq in H; subst; left; reflexivity|right; exact (IH q H)]. Qed.
Definition kills_in (v:nat) (r:list stmt) : bool := comes_b (kills_ v) r.
Lemma kills_ok : forall v r, kills_in v r = true -> comes (SKill v) r.
Proof. exact comes_kill. Qed.
Definition here_b (s:stmt) (r:list stmt) : bool :=
  negb (simple s) || is_kill s || forallb (fun v => implb (transfers P1 G0 s v) (kills_in v r)) (st_uses s).
Fixpoint cov_s (s:stmt) : bool :=
  let go := fix go (l:list stmt) : bool := match l with [] => true | s::r => cov_s s && here_b s r && go r end in
  match s with SIf a b => go a && go b | SLoop b | SBlk b | SLab _ b => go b | _ => true end.
Fixpoint cov_b (l:list stmt) : bool := match l with [] => true | s::r => cov_s s && here_b s r && cov_b r end.
Lemma transfers_typing : forall F s v, fty F = t1 -> fret F = ret g1 -> transfers P1 F s v = transfers P1 G0 s v.
Proof. intros F s v A B. unfold transfers, isx, vtype. cbn [G0 fty fret]. rewrite A, B. reflexivity. Qed.
Lemma here_ok : forall F s r, fty F = t1 -> fret F = ret g1 -> here_b s r = true ->
  forall v, simple s = true -> is_kill s = false -> transfers P1 F s v = true -> comes (SKill v) r.
Proof. intros F s r A B H v S K T. unfold here_b in H. rewrite S, K in H. cbn [negb orb] in H. rewrite forallb_forall in H.
  specialize (H v (@transfers_uses F s v K T)). rewrite <- (@transfers_typing F s v A B), T in H. apply kills_ok, H. Qed.
Lemma cov_ok : forall F l, fty F = t1 -> fret F = ret g1 -> cov_b l = true -> covered P1 F l.
Proof. intros F l A B.
  assert (M : forall c, Forall (fun s => cov_s s = true -> covered_s P1 F s) c -> cov_b c = true -> covered P1 F c).
  { intros c H. induction H as [|s r Hs _ IH]; intro E; [exact Logic.I|]. cbn [cov_b] in E. apply andb_prop in E as [E C]. apply andb_prop in E as [D E].
    cbn [covered]. split; [exact (Hs D)|]. split; [exact (@here_ok F s r A B E)|exact (IH C)]. }
  apply M, Forall_forall. intros s _. revert s. apply (stmt_ind_l (fun s => cov_s s = true -> covered_s P1 F s)). intro s.
  destruct s; try (intros; exact Logic.I).
  - intros Ha Hb H. cbn [cov_s] in H. rewrite covered_if. apply andb_prop in H as [X Y]. split; [exact (M _ Ha X)|exact (M _ Hb Y)].
  - intros Ha H. rewrite covered_loop. exact (M _ Ha H).
  - intros Ha H. rewrite covered_blk. exact (M _ Ha H).
  - intros Ha H. rewrite covered_lab. exact (M _ Ha H). Qed.

(* ---------- decays ---------- *)
Definition kopt_b (a b:option kd) : bool := match a, b with Some x, Some y => kd_eqb x y | None, None => true | _, _ => false end.
Lemma kopt_ok : forall a b, kopt_b a b = true -> a = b.
Proof. intros [x|] [y|]; cbn; try discriminate; [|reflexivity]. destruct x, y; try discriminate; reflexivity. Qed.
Abbreviation v1 v := (tlookup (vars t1) v).
Abbreviation v2 v := (tlookup (vars t2) v).
Fixpoint dec_s (s:stmt) : bool :=
  let go := fix go (l:list stmt) : bool := match l with [] => true | s::r => dec_s s && go r end in
  match s with
  | SCopy v u => kopt_b (dec (v2 u) (v2 v)) (dec (v1 u) (v1 v))
  | SStore pl u => kopt_b (dec (v2 u) (place_ty t2 pl)) (dec (v1 u) (place_ty t1 pl)) && implb (carries (place_ty t2 pl)) (carries (place_ty t1 pl))
  | SGst u => kopt_b (dec (v2 u) (Some global_ty)) (dec (v1 u) (Some global_ty))
  | SLoad v pl => kopt_b (dec (place_ty t2 pl) (v2 v)) (dec (place_ty t1 pl) (v1 v))
  | SRet us => forallb (fun iu => kopt_b (dec (v2 (snd iu)) (ret_ty (ret g2) (fst iu))) (dec (v1 (snd iu)) (ret_ty (ret g1) (fst iu)))) (enum us)
  | SCall _ f args => match find_fn P1 f, find_fn P2 f with
                      | Some h, Some h' => forallb (fun q => kopt_b (dec (v2 (snd q)) (Some (snd (snd (fst q))))) (dec (v1 (snd q)) (Some (snd (fst (fst q))))))
                                                   (combine (combine (params h) (params h')) args)
                      | _, _ => true end
  | SIf a b => go a && go b | SLoop b | SBlk b | SLab _ b => go b
  | _ => true end.
Lemma dec_ok : forall s, dec_s s = true -> decays_ok P1 P2 t1 t2 (ret g1) (ret g2) s.
Proof. apply (stmt_ind_l (fun s => dec_s s = true -> decays_ok P1 P2 t1 t2 (ret g1) (ret g2) s)). intro s.
  assert (M : forall c, Forall (fun s => dec_s s = true -> decays_ok P1 P2 t1 t2 (ret g1) (ret g2) s) c ->
    (fix go (l:list stmt) : bool := match l with [] => true | s::r => dec_s s && go r end) c = true ->
    (fix go (l:list stmt) : Prop := match l with [] => True | s::r => decays_ok P1 P2 t1 t2 (ret g1) (ret g2) s /\ go r end) c).
  { intros c H. induction H as [|x r Hx _ IH]; intro E; [exact Logic.I|]. apply andb_prop in E as [A B]. split; [exact (Hx A)|exact (IH B)]. }
  destruct s; try (intros; exact Logic.I).
  all: try (intros Ha Hb E; cbn [dec_s] in E; apply andb_prop in E as [X Y]; split; [exact (M _ Ha X)|exact (M _ Hb Y)]).
  all: try (intros Ha E; exact (M _ Ha E)).
  all: intro E; cbn [dec_s] in E; cbn [decays_ok]; unfold vt, vt' in *.
  - exact (kopt_ok _ _ E).
  - exact (kopt_ok _ _ E).
  - apply andb_prop in E as [A B]. split; [exact (kopt_ok _ _ A)|]. intro C. rewrite C in B. exact B.
  - exact (kopt_ok _ _ E).
  - apply Forall_forall. intros iu I. rewrite forallb_forall in E. exact (kopt_ok _ _ (E _ I)).
  - destruct (find_fn P1 f) as [h|]; [|exact Logic.I]. destruct (find_fn P2 f) as [h'|]; [|exact Logic.I].
    apply Forall_forall. intros q I. rewrite forallb_forall in E. exact (kopt_ok _ _ (E _ I)). Qed.

(* ---------- types, signatures ---------- *)
Variable rs : list (nat*nat).
Definition Rs (s s':nat) : Prop := s = s' \/ In (s,s') rs.
Definition rs_b (s s':nat) : bool := Nat.eqb s s' || existsb (fun p => Nat.eqb (fst p) s && Nat.eqb (snd p) s') rs.
Lemma rs_ok : forall s s', rs_b s s' = true -> Rs s s'.
Proof. intros s s' H. apply orb_true_iff in H as [H|H]; [left; apply Nat.eqb_eq, H|right]. apply existsb_exists in H as ([a b] & I & E).
  apply andb_prop in E as [A B]. cbn in A, B. apply Nat.eqb_eq in A, B. subst. exact I. Qed.
Definition tsim_b (a b:ty) : bool := implb (excl_ty (Some a)) (excl_ty (Some b)) &&
  match a with TSt s => match b with TSt s' => rs_b s s' | _ => false end | TRef _ s => match b with TRef _ s' => rs_b s s' | _ => false end | TInt => true end.
Lemma tsim_ok : forall a b, tsim_b a b = true -> tsim Rs a b.
Proof. intros a b H. apply andb_prop in H as [A B]. split; [intro E; rewrite E in A; exact A|].
  destruct a as [|s|k s]; [exact Logic.I| |]; destruct b as [|s'|k' s']; try discriminate B.
  - exists s'. split; [reflexivity|apply rs_ok, B].
  - exists k', s'. split; [reflexivity|apply rs_ok, B]. Qed.
(** every field of [s] is answered by the same field of [s'] *)
Definition closed_b : bool := forallb (fun p =>
  negb (Nat.eqb (snd p) sInt && negb (Nat.eqb (fst p) sInt)) &&
  forallb (fun f => match tfield (fst p) f with None => true | Some t => match tfield (snd p) f with Some t' => tsim_b t t' | None => false end end)
          (tnames (fst p))) rs.
Lemma field_closed : closed_b = true -> forall s s' f t, Rs s s' -> tfield s f = Some t -> exists t', tfield s' f = Some t' /\ tsim Rs t t'.
Proof. intros C s s' f t [<-|I] E; [exists t; split; [exact E|apply tsim_refl; intro; left; reflexivity]|].
  unfold closed_b in C. rewrite forallb_forall in C. specialize (C _ I). cbn [fst snd] in C. apply andb_prop in C as [_ C]. rewrite forallb_forall in C.
  pose proof (t_names s f E) as N. destruct (is_elf f) eqn:El.
  - specialize (C _ N). assert (E1 : tfield s fE = Some t) by (rewrite <- (t_elem s f El); exact E). rewrite E1 in C.
    destruct (tfield s' fE) as [t'|] eqn:Q; [|discriminate C]. exists t'. split; [rewrite (t_elem s' f El); exact Q|apply tsim_ok, C].
  - specialize (C _ N). rewrite E in C. destruct (tfield s' f) as [t'|]; [|discriminate C]. exists t'. split; [reflexivity|apply tsim_ok, C]. Qed.
Lemma int_closed : closed_b = true -> forall s, Rs s sInt -> s = sInt.
Proof. intros C s [E|I]; [exact E|]. unfold closed_b in C. rewrite forallb_forall in C. specialize (C _ I). cbn [fst snd] in C.
  apply andb_prop in C as [C _]. rewrite Nat.eqb_refl in C. cbn in C. apply negb_true_iff, negb_false_iff, Nat.eqb_eq in C. exact C. Qed.
Definition env_b (e2 e1:tenv) : bool := forallb (fun p => match tlookup e2 (fst p) with None => true | Some t =>
   match tlookup e1 (fst p) with Some t' => tsim_b t t' | None => false end end) e2.
Lemma tlookup_in : forall e v t, tlookup e v = Some t -> exists t0, In (v,t0) e.
Proof. induction e as [|[a t0] e IH]; intros v t H; [discriminate H|]. cbn [tlookup] in H. destruct (Nat.eqb_spec a v) as [->|];
  [exists t0; left; reflexivity|destruct (IH _ _ H) as (t1' & I); exists t1'; right; exact I]. Qed.
Lemma env_ok : forall e2 e1, env_b e2 e1 = true -> env_sim Rs e2 e1.
Proof. intros e2 e1 H v t E. destruct (tlookup_in _ _ E) as (t0 & I). unfold env_b in H. rewrite forallb_forall in H. specialize (H _ I). cbn [fst] in H.
  rewrite E in H. destruct (tlookup e1 v) as [t'|]; [|discriminate H]. exists t'. split; [reflexivity|apply tsim_ok, H]. Qed.

Definition vars_b : bool := forallb (fun v => weak_b (tlookup (vars t2) v) (tlookup (vars t1) v)) (map fst (vars t1) ++ map fst (vars t2)).
Lemma vars_ok : vars_b = true -> forall v, weak (tlookup (vars t2) v) (tlookup (vars t1) v).
Proof. intros H v. destruct (in_dec Nat.eq_dec v (map fst (vars t1) ++ map fst (vars t2))) as [I|N].
  - unfold vars_b in H. rewrite forallb_forall in H. apply weak_ok, H, I.
  - assert (Z : forall e, ~ In v (map fst e) -> tlookup e v = None).
    { intros e Ne. destruct (tlookup e v) as [t|] eqn:E; [|reflexivity]. destruct (tlookup_in _ _ E) as (t0 & I). exfalso. apply Ne.
      apply in_map_iff. exists (v,t0). auto. }
    rewrite !Z; [apply weak_refl| |]; intro I; apply N, in_app_iff; auto. Qed.
Definition leaves_b : bool := forallb (fun i => weak_b (ret_ty (ret g2) i) (ret_ty (ret g1) i)) (seq 0 (length (ret_tys (ret g1)) + length (ret_tys (ret g2)))).
Lemma leaves_ok : leaves_b = true -> forall i, weak (ret_ty (ret g2) i) (ret_ty (ret g1) i).
Proof. intros H i. destruct (lt_dec i (length (ret_tys (ret g1)) + length (ret_tys (ret g2)))) as [L|L].
  - unfold leaves_b in H. rewrite forallb_forall in H. apply weak_ok, H, in_seq. lia.
  - unfold ret_ty. rewrite !(proj2 (nth_error_None _ _)) by lia. apply weak_refl. Qed.
Definition pair_ok (p p':nat*ty) : bool := Nat.eqb (fst p') (fst p) && weak_b (Some (snd p')) (Some (snd p)).
Fixpoint params_weak (l l':list (nat*ty)) : bool :=
  match l, l' with [], [] => true | p::r, p'::r' => pair_ok p p' && params_weak r r' | _, _ => false end.
Lemma params_ok : forall l l', params_weak l l' = true -> Forall2 (fun p p' => fst p' = fst p /\ weak (Some (snd p')) (Some (snd p))) l l'.
Proof. induction l as [|p r IH]; intros [|p' r'] H; try discriminate H; [constructor|]. cbn in H. apply andb_prop in H as [A B].
  apply andb_prop in A as [A1 A2]. constructor; [split; [apply Nat.eqb_eq, A1|apply weak_ok, A2]|exact (IH _ B)]. Qed.
Definition routes_incl (a b:list (slot*slot)) : bool := forallb (fun r => slot_in (fst r) (snd r) b) a.
Definition sig_at (n:nat) : bool :=
  match find_fn P1 n, find_fn P2 n with
  | Some h, Some h' => params_weak (params h) (params h') && routes_incl (s12_routes h') (s12_routes h) &&
                       Bool.eqb (further_ret (s12_routes h')) (further_ret (s12_routes h))
  | None, None => true | _, _ => false end.
Definition sigs_b : bool := forallb sig_at (map fname P1 ++ map fname P2).
Lemma sigs_ok : sigs_b = true -> sig_le P1 P2.
Proof. intros H n. destruct (in_dec Nat.eq_dec n (map fname P1 ++ map fname P2)) as [I|N].
  - unfold sigs_b in H. rewrite forallb_forall in H. specialize (H _ I). unfold sig_at in H.
    destruct (find_fn P1 n) as [h|], (find_fn P2 n) as [h'|]; try discriminate H; [|exact Logic.I].
    apply andb_prop in H as [H C]. apply andb_prop in H as [A B]. split; [apply params_ok, A|]. split; [|apply Bool.eqb_prop, C].
    intros [a b] J. unfold routes_incl in B. rewrite forallb_forall in B. exact (slot_in_ok _ _ _ (B _ J)).
  - assert (Z : forall Q:prog, ~ In n (map fname Q) -> find_fn Q n = None).
    { intros Q Nq. unfold find_fn. destruct (find _ Q) as [h|] eqn:E; [|reflexivity]. apply find_some in E as [I E]. apply Nat.eqb_eq in E.
      exfalso. apply Nq. rewrite <- E. apply in_map, I. }
    rewrite !Z; [exact Logic.I| |]; intro I; apply N, in_app_iff; auto. Qed.

Definition routes_eq_b (a b:list (slot*slot)) : bool :=
  if list_eq_dec (fun x y : slot*slot => ltac:(decide equality; decide equality; apply Nat.eq_dec)) a b then true else false.
Definition weakening_b : bool :=
  closed_b && env_b (vars t2) (vars t1) && env_b (objs t2) (objs t1) && vars_b &&
  weak_b (option_map res_ty (ret g2)) (option_map res_ty (ret g1)) && leaves_b && sigs_b &&
  Nat.eqb (fname g2) (fname g1) && stmts_b (map er (body g2)) (map er (body g1)) && nats_b (map fst (params g2)) (map fst (params g1)) &&
  routes_eq_b (s12_routes g2) (s12_routes g1) && Nat.eqb (length P2) (length P1) && cov_b (body g1) && forallb dec_s (body g1).
Theorem weakening_b_sound : weakening_b = true -> weakening P1 g1 P2 g2.
Proof. unfold weakening_b. intro H. repeat (apply andb_prop in H as [H ?]).
  rename H into C. constructor.
  - apply vars_ok. assumption.
  - apply places_weak with (Rs := Rs); [intro; left; reflexivity|exact (int_closed C)|exact (field_closed C)|apply env_ok; assumption|apply env_ok; assumption].
  - apply weak_ok. assumption.
  - apply leaves_ok. assumption.
  - apply sigs_ok. assumption.
  - apply Nat.eqb_eq. assumption.
  - apply stmts_ok. assumption.
  - apply nats_ok. assumption.
  - match goal with Q : routes_eq_b _ _ = true |- _ => unfold routes_eq_b in Q; destruct (list_eq_dec _ _ _); [assumption|discriminate Q] end.
  - apply Nat.eqb_eq. assumption.
  - intros F [A B]. apply cov_ok; assumption.
  - apply Forall_forall. intros s I. apply dec_ok.
    match goal with Q : forallb dec_s _ = true |- _ => rewrite forallb_forall in Q; exact (Q s I) end. Qed.
End WithTable.

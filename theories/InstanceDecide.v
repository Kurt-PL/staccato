(** InstanceDecide.v -- [InstanceAccept.instance_of] as a boolean, proved sound.  A new statement of the IR needs a case in [xst_b] (and in [glen] where
    it stands against more than one statement) and a constructor of [InstanceWalk.xst]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Ways Check ModuleInline FactMaps CrossEdges CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk InstanceAccept.
Import ListNotations.
Set Implicit Arguments.

Lemma place_dec : forall a b:Syntax.place, {a = b} + {a <> b}.
Proof. decide equality; (apply Nat.eq_dec || apply (list_eq_dec Nat.eq_dec)). Defined.
Lemma ty_dec : forall a b:ty, {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec. decide equality. Defined.
Fixpoint stmt_dec (a b:stmt) {struct a} : {a = b} + {a <> b}.
Proof. decide equality; try apply Nat.eq_dec; try apply place_dec; try apply ty_dec; try apply (list_eq_dec Nat.eq_dec);
  try apply (list_eq_dec stmt_dec); decide equality. Defined.
Definition stmts_b (a b:list stmt) : bool := if list_eq_dec stmt_dec a b then true else false.
Definition nats_b (a b:list nat) : bool := if list_eq_dec Nat.eq_dec a b then true else false.
Definition place_b (a b:Syntax.place) : bool := if place_dec a b then true else false.
Lemma stmts_ok : forall a b, stmts_b a b = true -> a = b. Proof. intros a b. unfold stmts_b. destruct (list_eq_dec stmt_dec a b); [auto|discriminate]. Qed.
Lemma nats_ok : forall a b, nats_b a b = true -> a = b. Proof. intros a b. unfold nats_b. destruct (list_eq_dec Nat.eq_dec a b); [auto|discriminate]. Qed.
Lemma place_b_ok : forall a b, place_b a b = true -> a = b. Proof. intros a b. unfold place_b. destruct (place_dec a b); [auto|discriminate]. Qed.

Fixpoint suffix_of (p q:list nat) : option (list nat) :=
  match p, q with [], _ => Some q | a::p', b::q' => if Nat.eqb a b then suffix_of p' q' else None | _, _ => None end.
Definition path_of (p:Syntax.place) : list nat := match p with PObj _ q => q | PThru _ q => q | PCell _ q => q end.
(** the fields by which [q] goes on from [p]; wrong guesses are caught by the comparison of the whole group *)
Definition sfx_of (p q:Syntax.place) : list nat := match suffix_of (path_of p) (path_of q) with Some s => s | None => [] end.

Section B.
Context {TB:Table}.
Variables (vs : nat -> list nat) (mv : nat -> nat).
Variables (P P':prog) (g g':fn).
Definition ti := infer P g.
Definition ti' := infer P' g'.
Definition F0 := mkFr 0 ti (ret g) [] [] [] None [] 0 (0,0).
Definition F0' := mkFr 0 ti' (ret g') [] [] [] None [] 0 (0,0).
Abbreviation vt := (InstanceWalk.vt ti).
Abbreviation vt' := (InstanceWalk.vt' ti').
Abbreviation rn := (InstanceWalk.rn vs).
Abbreviation rpl := (InstanceWalk.rpl vs).

Definition okd_eqb (a b:option kd) : bool := match a, b with Some x, Some y => kd_eqb x y | None, None => true | _, _ => false end.
Lemma okd_eq : forall a b, okd_eqb a b = true -> a = b.
Proof. intros [[]|] [[]|] H; try discriminate H; reflexivity. Qed.
Definition simb (a b:option ty) : bool := okd_eqb (ekd a) (ekd b) && Bool.eqb (carries a) (carries b) && okd_eqb (xk a) (xk b).
Lemma simb_ok : forall a b, simb a b = true -> sim a b.
Proof. intros a b H. unfold simb in H. apply andb_prop in H as [H K]. apply andb_prop in H as [A B].
  split; [apply okd_eq, A|]. split; [apply Bool.eqb_prop, B|apply okd_eq, K]. Qed.
Definition exb (a b:option ty) : bool := okd_eqb (ekd a) (ekd b).
Lemma exb_ok : forall a b, exb a b = true -> ekd a = ekd b. Proof. intros a b. apply okd_eq. Qed.
Definition nodecay_b (t d:option ty) : bool := negb (decays_ty t d).
Lemma nodecay_ok : forall t d, nodecay_b t d = true -> nodecay t d.
Proof. intros t d. apply negb_true_iff. Qed.
Definition single_b (v:nat) : bool := nats_b (vs v) [rn v].
Lemma single_ok : forall v, single_b v = true -> single vs v. Proof. intros v H. exact (nats_ok _ _ H). Qed.
Fixpoint singp_b (p:Syntax.place) : bool := match p with PObj _ _ => true | PThru v _ => single_b v | PCell c _ => singp_b c end.
Lemma singp_ok : forall p, singp_b p = true -> singp vs p.
Proof. induction p as [o q|v q|c IH q]; cbn; [auto|apply single_ok|exact IH]. Qed.
Definition short (v:nat) : bool := length (vs v) <=? 1.

(* ---------- [Gpr] ---------- *)
Definition names (s:stmt) : list nat := st_defs s ++ st_uses s.
Definition emp (s:stmt) (v:nat) : bool := s5_empties P F0 s v.
Definition emp' (s:stmt) (v:nat) : bool := s5_empties P' F0' s v.
Definition gp_at (s:stmt) (g0:list stmt) (v x:nat) : bool :=
  Bool.eqb (mentions s v) (existsb (fun m => mentions m x) g0) &&
  forallb (fun m => implb (mentions m x && emp' m x && negb (smem_ x (st_defs m))) (emp s v && negb (smem_ v (st_defs s)))) g0 &&
  implb (emp s v && negb (smem_ v (st_defs s))) (forallb (fun m => implb (mentions m x) (emp' m x && negb (smem_ x (st_defs m)))) g0).
Definition gp_b (s:stmt) (g0:list stmt) : bool :=
  forallb (fun v => forallb (fun x => gp_at s g0 v x) (vs v)) (names s ++ map mv (flat_map names g0)).

(** the same, the variable being mentioned again in the rest [r] of the block *)
Definition gpr_b (r:list stmt) (s:stmt) (g0:list stmt) : bool :=
  forallb (fun v => forallb (fun x =>
    (Bool.eqb (mentions s v) (existsb (fun m => mentions m x) g0) || existsb (fun m => mentions m v) r) &&
    forallb (fun m => implb (mentions m x && emp' m x && negb (smem_ x (st_defs m))) (emp s v && negb (smem_ v (st_defs s)))) g0 &&
    implb (emp s v && negb (smem_ v (st_defs s))) (forallb (fun m => implb (mentions m x) (emp' m x && negb (smem_ x (st_defs m)))) g0)) (vs v))
    (names s ++ map mv (flat_map names g0)).

Lemma empties_typing : forall Q F G s u, fty G = fty F -> fret G = fret F -> s5_empties Q G s u = s5_empties Q F s u.
Proof. intros Q F G s u A B. apply empties_ext. intro s0. unfold transfers, isx, vtype. rewrite A, B. reflexivity. Qed.
Lemma smem_in : forall v l, smem_ v l = true <-> In v l.
Proof. intros v l. unfold smem_. rewrite existsb_exists. split; [intros (z & I & E); apply Nat.eqb_eq in E; subst; exact I|intro I; exists v; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma mentions_in : forall s v, mentions s v = true <-> In v (names s).
Proof. intros s v. unfold mentions, names. rewrite orb_true_iff, in_app_iff, !smem_in. reflexivity. Qed.
Hypothesis vs_mv : forall v x, In x (vs v) -> mv x = v.
Lemma gp_ok : forall r s g0, gp_b s g0 = true -> Gpr vs (fun _ => False) (fun _ => False) P P' ti ti' (ret g) (ret g') r s g0.
Proof. intros r s g0 H F F' v x [T1 T2] [T1' T2'] Ix _.
  assert (E : forall m w, s5_empties P F m w = emp m w) by (intros m w; apply empties_typing; [exact T1|exact T2]).
  assert (E' : forall m w, s5_empties P' F' m w = emp' m w) by (intros m w; apply empties_typing; [exact T1'|exact T2']).
  right. destruct (in_dec Nat.eq_dec v (names s ++ map mv (flat_map names g0))) as [I|N].
  - unfold gp_b in H. rewrite forallb_forall in H. specialize (H v I). rewrite forallb_forall in H. specialize (H x Ix).
    unfold gp_at in H. apply andb_prop in H as [H C]. apply andb_prop in H as [A B]. apply Bool.eqb_prop in A. split; [left; exact A|]. split.
    + intros m Im M Em D. rewrite E' in Em. rewrite forallb_forall in B. specialize (B m Im). rewrite M, Em, D in B. cbn in B.
      apply andb_prop in B as [B1 B2]. apply negb_true_iff in B2. rewrite E. auto.
    + intros _ Es D m Im M. rewrite E in Es. rewrite Es, D in C. cbn in C. rewrite forallb_forall in C. specialize (C m Im). rewrite M in C. cbn in C.
      apply andb_prop in C as [C1 C2]. apply negb_true_iff in C2. rewrite E'. auto.
  - assert (Ms : mentions s v = false).
    { destruct (mentions s v) eqn:Q; [|reflexivity]. exfalso. apply N, in_app_iff. left. apply mentions_in, Q. }
    assert (Mm : forall m, In m g0 -> mentions m x = false).
    { intros m Im. destruct (mentions m x) eqn:Q; [|reflexivity]. exfalso. apply N, in_app_iff. right. rewrite <- (vs_mv _ _ Ix).
      apply in_map, in_flat_map. exists m. split; [exact Im|apply mentions_in, Q]. }
    split; [|split].
    + left. rewrite Ms. destruct (existsb (fun m => mentions m x) g0) eqn:Q; [|reflexivity]. apply existsb_exists in Q as (m & Im & M). rewrite (Mm m Im) in M. discriminate M.
    + intros m Im M. rewrite (Mm m Im) in M. discriminate M.
    + intros _ _ _ m Im M. rewrite (Mm m Im) in M. discriminate M. Qed.
Lemma gpr_ok : forall r s g0, gpr_b r s g0 = true -> Gpr vs (fun _ => False) (fun _ => False) P P' ti ti' (ret g) (ret g') r s g0.
Proof. intros r s g0 H F F' v x [T1 T2] [T1' T2'] Ix _.
  assert (E : forall m w, s5_empties P F m w = emp m w) by (intros m w; apply empties_typing; [exact T1|exact T2]).
  assert (E' : forall m w, s5_empties P' F' m w = emp' m w) by (intros m w; apply empties_typing; [exact T1'|exact T2']).
  right. destruct (in_dec Nat.eq_dec v (names s ++ map mv (flat_map names g0))) as [I|N].
  - unfold gpr_b in H. rewrite forallb_forall in H. specialize (H v I). rewrite forallb_forall in H. specialize (H x Ix).
    apply andb_prop in H as [H C]. apply andb_prop in H as [A B]. split.
    { apply orb_true_iff in A as [A|A]; [left; apply Bool.eqb_prop, A|right; exact A]. }
    split.
    + intros m Im M Em D. rewrite E' in Em. rewrite forallb_forall in B. specialize (B m Im). rewrite M, Em, D in B. cbn in B.
      apply andb_prop in B as [B1 B2]. apply negb_true_iff in B2. rewrite E. auto.
    + intros _ Es D m Im M. rewrite E in Es. rewrite Es, D in C. cbn in C. rewrite forallb_forall in C. specialize (C m Im). rewrite M in C. cbn in C.
      apply andb_prop in C as [C1 C2]. apply negb_true_iff in C2. rewrite E'. auto.
  - assert (Ms : mentions s v = false).
    { destruct (mentions s v) eqn:Q; [|reflexivity]. exfalso. apply N, in_app_iff. left. apply mentions_in, Q. }
    assert (Mm : forall m, In m g0 -> mentions m x = false).
    { intros m Im. destruct (mentions m x) eqn:Q; [|reflexivity]. exfalso. apply N, in_app_iff. right. rewrite <- (vs_mv _ _ Ix).
      apply in_map, in_flat_map. exists m. split; [exact Im|apply mentions_in, Q]. }
    split; [|split].
    + left. rewrite Ms. destruct (existsb (fun m => mentions m x) g0) eqn:Q; [|reflexivity]. apply existsb_exists in Q as (m & Im & M). rewrite (Mm m Im) in M. discriminate M.
    + intros m Im M. rewrite (Mm m Im) in M. discriminate M.
    + intros _ _ _ m Im M. rewrite (Mm m Im) in M. discriminate M. Qed.

(* ---------- the statements ---------- *)
(** the objects of the generic body, as the typing has them *)
Definition ob_b (o:nat) : bool := match tlookup (objs ti) o with Some _ => true | None => false end.
Definition OB (o:nat) : Prop := ob_b o = true.
Definition glen (s:stmt) (l:list stmt) : nat :=
  match s with
  | SDecl v _ | SCopy v _ => length (vs v)
  | SKill w => if ob_b w then 1 else length (vs w)
  | SRPut _ _ w => length (vs w)
  | SRTake v _ _ _ => length (vs v)
  | SLoad v _ => length (vs v) + match l with SAcc _ _ :: _ => 1 | _ => 0 end
  | SStore p w => length (vs w) + match nth_error l (length (vs w)) with Some (SAcc _ q) => if place_b q (rpl p) then 1 else 0 | _ => 0 end
  | _ => 1 end.
Fixpoint retrel_b (i j:nat) (us:list nat) : bool :=
  match us with
  | [] => true
  | v :: r => forallb (fun kx => exb (vt' (snd kx)) (vt v) && simb (ret_ty (ret g') (j + fst kx)) (ret_ty (ret g) i)) (combine (seq 0 (length (vs v))) (vs v))
              && (short v || nodecay_b (vt v) (ret_ty (ret g) i)) && retrel_b (S i) (j + length (vs v)) r
  end.
Lemma nth_combine_seq : forall (l:list nat) s0 k x, nth_error l k = Some x -> In (s0 + k, x) (combine (seq s0 (length l)) l).
Proof. induction l as [|y l IH]; intros s0 k x H; [destruct k; discriminate H|]. destruct k as [|k]; cbn in H |- *.
  - injection H as <-. left. f_equal. lia.
  - right. rewrite Nat.add_succ_r. exact (IH (S s0) k x H). Qed.
Lemma retrel_ok : forall us i j, retrel_b i j us = true -> retrel vs ti ti' (ret g) (ret g') i j us.
Proof. induction us as [|v r IH]; intros i j H; cbn [retrel_b retrel] in *; [exact Logic.I|]. apply andb_prop in H as [H C]. apply andb_prop in H as [A B].
  split; [|split; [|exact (IH _ _ C)]].
  - intros k x N. rewrite forallb_forall in A. specialize (A (k,x) (nth_combine_seq (vs v) 0 k N)). cbn [fst snd] in A.
    apply andb_prop in A as [A1 A2]. exact (sim_pair _ _ (exb_ok _ _ A1) (simb_ok _ _ A2)).
  - apply orb_true_iff in B as [B|B]; [left; apply Nat.leb_le, B|right; apply nodecay_ok, B]. Qed.
Fixpoint argrel_b (ps:list (nat*ty)) (as_:list nat) (ps':list (nat*ty)) : bool :=
  match ps, as_ with
  | [], [] => match ps' with [] => true | _ => false end
  | (p,t) :: ps, a :: as_ =>
      let n := length (vs a) in let pvs := firstn n ps' in
      Nat.eqb (length pvs) n && (short a || nodecay_b (vt a) (Some t)) &&
      forallb (fun qx => existsb (Nat.eqb (fst (fst qx))) (vs p) && simb (Some (snd (fst qx))) (Some t) && exb (vt' (snd qx)) (vt a)) (combine pvs (vs a)) &&
      argrel_b ps as_ (skipn n ps')
  | _, _ => false end.
Lemma argrel_ok : forall ps as_ ps', argrel_b ps as_ ps' = true -> forall n, argrel vs (fun _ => mv) ti ti' n ps as_ ps'.
Proof. induction ps as [|[p t] ps IH]; intros as_ ps' H n; destruct as_ as [|a as_]; cbn [argrel_b] in H; try discriminate H.
  - destruct ps'; [constructor|discriminate H].
  - cbv zeta in H. apply andb_prop in H as [H D]. apply andb_prop in H as [H C]. apply andb_prop in H as [A B]. apply Nat.eqb_eq in A.
    rewrite <- (firstn_skipn (length (vs a)) ps'). apply arg_cons; [exact A| | |exact (IH _ _ D _)].
    + apply orb_true_iff in B as [B|B]; [left; apply Nat.leb_le, B|right; apply nodecay_ok, B].
    + intros q x I. rewrite forallb_forall in C. specialize (C _ I). cbn [fst snd] in C. apply andb_prop in C as [C C3]. apply andb_prop in C as [C1 C2].
      split; [|exact (sim_pair _ _ (exb_ok _ _ C3) (simb_ok _ _ C2))]. apply existsb_exists in C1 as (z & Iz & Ez). apply Nat.eqb_eq in Ez. rewrite Ez. exact (vs_mv _ _ Iz). Qed.
Fixpoint nodup_nb (l:list nat) : bool := match l with [] => true | x :: r => negb (existsb (Nat.eqb x) r) && nodup_nb r end.
Lemma nodup_nb_ok : forall l, nodup_nb l = true -> NoDup l.
Proof. induction l as [|x r IH]; cbn; [constructor|]. intro H. apply andb_prop in H as [A B]. constructor; [|exact (IH B)].
  intro I. apply negb_true_iff in A. assert (existsb (Nat.eqb x) r = true) by (apply existsb_exists; exists x; split; [exact I|apply Nat.eqb_refl]). congruence. Qed.
Definition slot_in (a b:slot) (l:list (slot*slot)) : bool := existsb (fun r => slot_eqb a (fst r) && slot_eqb b (snd r)) l.
Lemma slot_eqb_ok : forall a b, slot_eqb a b = true -> a = b.
Proof. intros [p l|l|] [q m|m|]; cbn; try discriminate; intro H; try reflexivity.
  - apply andb_prop in H as [A B]. apply Nat.eqb_eq in A, B. congruence.
  - apply Nat.eqb_eq in H. congruence. Qed.
Lemma slot_in_ok : forall a b l, slot_in a b l = true -> In (a,b) l.
Proof. intros a b l H. apply existsb_exists in H as ([x y] & I & E). apply andb_prop in E as [E1 E2]. apply slot_eqb_ok in E1, E2. cbn in *. subst. exact I. Qed.
Definition bad_of (F:frame) (pa:list ((nat*ty)*nat)) (args:list nat) : bool :=
  nodup_b (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) pa)).
Definition call_b (dsts:list nat) (f:nat) (args d':list nat) (f':nat) (a':list nat) : bool :=
  match find_fn P f, find_fn P' f' with
  | Some h, Some h' =>
      nats_b d' (flat_map vs dsts) && nats_b a' (flat_map vs args) && argrel_b (params h) args (params h') &&
      Nat.eqb (length args) (length (params h)) && nodup_nb (flat_map vs dsts) &&
      forallb (fun v => forallb (fun x => simb (vt' x) (vt v)) (vs v)) dsts &&
      forallb (fun ab => slot_in (ksl mv (fst ab)) (ksl mv (snd ab)) (s12_routes h)) (s12_routes h') &&
      Bool.eqb (further_ret (s12_routes h')) (further_ret (s12_routes h)) &&
      implb (negb (bad_of F0' (combine (params h') (flat_map vs args)) (flat_map vs args))) (negb (bad_of F0 (combine (params h) args) args))
  | _, _ => false end.
Definition decl_of (d:stmt) : option nat := match d with SDecl x _ => Some x | _ => None end.

(** an access through [%] of the generic body that stands against statements on data: the length of the group *)
Definition data_b (s:stmt) (l:list stmt) : option nat :=
  match s, l with
  | SRPut r _ _, SRSet r' _ :: _ => if single_b r && Nat.eqb r' (rn r) then Some 1 else None
  | SRTake v _ r _, SRSet r' _ :: SRaw x _ :: _ => if single_b r && single_b v && Nat.eqb r' (rn r) && Nat.eqb x (rn v) then Some 2 else None
  | _, _ => None end.

Fixpoint xst_b (s:stmt) (g0:list stmt) {struct s} : bool :=
  let xl := fix go (l l':list stmt) {struct l} : bool :=
    match l with
    | [] => match l' with [] => true | _ => false end
    | s0 :: r => match data_b s0 l' with
                 | Some n => gpr_b r s0 (firstn n l') && go r (skipn n l')
                 | None => let n := glen s0 l' in Nat.leb n (length l') && xst_b s0 (firstn n l') && gp_b s0 (firstn n l') && go r (skipn n l') end
    end in
  match s with
  | SObj v _ => match g0 with [SObj v' _] => Nat.eqb v' v && ob_b v | _ => false end
  | SSetk p => singp_b p && stmts_b g0 [SSetk (rpl p)]
  | SRead p => singp_b p && stmts_b g0 [SRead (rpl p)]
  | SRef v k p => single_b v && singp_b p && stmts_b g0 [SRef (rn v) k (rpl p)]
  | SCopy v w => Nat.eqb (length (vs v)) (length (vs w)) && (short v || nodecay_b (vt w) (vt v)) &&
      forallb (fun ab => simb (vt' (fst ab)) (vt v) && exb (vt' (snd ab)) (vt w)) (combine (vs v) (vs w)) &&
      stmts_b g0 (map (fun ab => SCopy (fst ab) (snd ab)) (combine (vs v) (vs w)))
  | SLoad v p =>
      let pre := match g0 with SAcc m q :: _ => [SAcc m q] | _ => [] end in
      let sfx := map (fun i => match i with SLoad _ q => sfx_of (rpl p) q | _ => [] end) (skipn (length pre) g0) in
      Nat.eqb (length sfx) (length (vs v)) && singp_b p &&
      (nodecay_b (place_ty ti p) (vt v) || (short v && forallb (fun s0 => nats_b s0 []) sfx)) &&
      match pre with [] => true | [SAcc _ q] => place_b q (rpl p) && moves_ty (place_ty ti p) (vt v) | _ => false end &&
      forallb (fun xs => simb (place_ty ti' (ext (rpl p) (snd xs))) (place_ty ti p) && simb (vt' (fst xs)) (vt v)) (combine (vs v) sfx) &&
      stmts_b g0 (pre ++ map (fun xs => SLoad (fst xs) (ext (rpl p) (snd xs))) (combine (vs v) sfx))
  | SStore p w =>
      let post := skipn (length (vs w)) g0 in
      let sfx := map (fun i => match i with SStore q _ => sfx_of (rpl p) q | _ => [] end) (firstn (length (vs w)) g0) in
      Nat.eqb (length sfx) (length (vs w)) && singp_b p &&
      (nodecay_b (vt w) (place_ty ti p) || (short w && stmts_b post [])) &&
      match post with [] => true | [SAcc m q] => place_b q (rpl p) && match m with AR | AW => true | AV => false end | _ => false end &&
      forallb (fun xs => simb (place_ty ti' (ext (rpl p) (snd xs))) (place_ty ti p) && exb (vt' (fst xs)) (vt w)) (combine (vs w) sfx) &&
      stmts_b g0 (map (fun xs => SStore (ext (rpl p) (snd xs)) (fst xs)) (combine (vs w) sfx) ++ post)
  | SGst w => single_b w && exb (vt' (rn w)) (vt w) && stmts_b g0 [SGst (rn w)]
  (* accesses through [%]: the paths (and the tribe written at a take) of the instance are those that it wrote *)
  | SRSet r q => match g0 with [SRSet _ q'] => single_b r && stmts_b g0 [SRSet (rn r) q'] | _ => false end
  | SRPut r q w =>
      let qs := map (fun i => match i with SRPut _ q' _ => q' | _ => [] end) g0 in
      Nat.eqb (length qs) (length (vs w)) && single_b r && forallb (fun x => exb (vt' x) (vt w)) (vs w) &&
      stmts_b g0 (map (fun xq => SRPut (rn r) (snd xq) (fst xq)) (combine (vs w) qs))
  | SRTake v k r q =>
      let kqs := map (fun i => match i with SRTake _ k' _ q' => (k',q') | _ => (KX,[]) end) g0 in
      Nat.eqb (length kqs) (length (vs v)) && single_b r &&
      stmts_b g0 (map (fun xq => SRTake (fst xq) (fst (snd xq)) (rn r) (snd (snd xq))) (combine (vs v) kqs))
  | SGld v => single_b v && stmts_b g0 [SGld (rn v)]
  | SLit v => single_b v && stmts_b g0 [SLit (rn v)]
  | SRaw v n => single_b v && stmts_b g0 [SRaw (rn v) n]
  | SMng v k r => single_b v && single_b r && stmts_b g0 [SMng (rn v) k (rn r)]
  | SUnm v u => single_b v && single_b u && stmts_b g0 [SUnm (rn v) (rn u)]
  | SAcc m p => singp_b p && stmts_b g0 [SAcc m (rpl p)]
  | SKill w => if ob_b w then stmts_b g0 [SKill w] else stmts_b g0 (map SKill (vs w)) && forallb (fun x => negb (ob_b x)) (vs w)
  | SRet us => retrel_b 0 0 us && stmts_b g0 [SRet (flat_map vs us)]
  | SCall dsts f args => match g0 with [SCall d' f' a'] => call_b dsts f args d' f' a' | _ => false end
  | SDecl v _ => nats_b (map (fun d => match decl_of d with Some x => x | None => 0 end) g0) (vs v) &&
                 forallb (fun d => match decl_of d with Some _ => true | None => false end) g0
  | SIf a b => match g0 with [SIf a' b'] => xl a a' && xl b b' | _ => false end
  | SLoop a => match g0 with [SLoop a'] => xl a a' | _ => false end
  | SBlk a => match g0 with [SBlk a'] => xl a a' | _ => false end
  | SLab l a => match g0 with [SLab l' a'] => Nat.eqb l' l && xl a a' | _ => false end
  | SExit l => match g0 with [SExit l'] => Nat.eqb l' l | _ => false end
  end.
Fixpoint xl_b (l l':list stmt) {struct l} : bool :=
  match l with
  | [] => match l' with [] => true | _ => false end
  | s0 :: r => match data_b s0 l' with
               | Some n => gpr_b r s0 (firstn n l') && xl_b r (skipn n l')
               | None => let n := glen s0 l' in Nat.leb n (length l') && xst_b s0 (firstn n l') && gp_b s0 (firstn n l') && xl_b r (skipn n l') end
  end.

(* ---------- soundness ---------- *)
Abbreviation XSTn := (xst vs (fun _ => mv) no_ins (fun _ => False) OB (fun _ => False) P P' ti ti' (ret g) (ret g')).
Abbreviation XLn := (xl vs (fun _ => mv) no_ins (fun _ => False) OB (fun _ => False) P P' ti ti' (ret g) (ret g')).
Definition XST (s:stmt) (g0:list stmt) : Prop := forall n k, XSTn n k s g0.
Definition XL (l l':list stmt) : Prop := forall n k, XLn n k l l'.
Lemma sfx_nil_ok : forall l:list (list nat), forallb (fun s0 => nats_b s0 []) l = true -> forall s0, In s0 l -> s0 = [].
Proof. intros l H s0 I. rewrite forallb_forall in H. exact (nats_ok _ _ (H _ I)). Qed.
Lemma data_ok : forall s l n, data_b s l = Some n -> xdata vs s (firstn n l).
Proof. intros s l n H. destruct s; try discriminate H.
  - cbn [data_b] in H. destruct l as [|[] l]; try discriminate H.
    match type of H with context [if ?c then _ else _] => destruct c eqn:Q; [|discriminate H] end. injection H as <-. cbn [firstn].
    apply andb_prop in Q as [A B]. apply Nat.eqb_eq in B. subst. apply XD_put, single_ok, A.
  - cbn [data_b] in H. destruct l as [|x0 [|x1 l]]; try discriminate H; destruct x0; try discriminate H; destruct x1; try discriminate H.
    match type of H with context [if ?c then _ else _] => destruct c eqn:Q; [|discriminate H] end. injection H as <-. cbn [firstn].
    apply andb_prop in Q as [Q D]. apply andb_prop in Q as [Q C]. apply andb_prop in Q as [A B]. apply Nat.eqb_eq in C, D. subst.
    apply XD_take; apply single_ok; assumption. Qed.
Lemma list_ok : forall l, Forall (fun s => forall g0, xst_b s g0 = true -> XST s g0) l -> forall l', xl_b l l' = true -> XL l l'.
Proof. intros l H. induction H as [|s r Hs _ IH]; intros l' E nn kk; cbn [xl_b] in E.
  - destruct l'; [constructor|discriminate E].
  - destruct (data_b s l') as [n|] eqn:Q.
    + apply andb_prop in E as [G D]. rewrite <- (firstn_skipn n l'). apply xl_data; [exact (data_ok _ _ Q)|exact (gpr_ok _ _ _ G)|exact (IH _ D _ _)].
    + cbv zeta in E. apply andb_prop in E as [E D]. apply andb_prop in E as [E C]. apply andb_prop in E as [_ B].
      rewrite <- (firstn_skipn (glen s l') l'). apply xl_cons; [exact (Hs _ B _ _)|exact (gp_ok _ _ _ C)|exact (IH _ D _ _)]. Qed.
Lemma decl_tf : forall (l:list nat) (g0:list stmt), NoDup l -> map (fun d => match decl_of d with Some x => x | None => 0 end) g0 = l ->
  forallb (fun d => match decl_of d with Some _ => true | None => false end) g0 = true ->
  exists tf : nat -> ty, g0 = map (fun x => SDecl x (tf x)) l.
Proof. intros l g0. revert l. induction g0 as [|d g0 IH]; intros l N E A.
  - cbn in E. subst l. exists (fun _ => TInt). reflexivity.
  - cbn [map forallb] in E, A. apply andb_prop in A as [A1 A2]. destruct d; try discriminate A1. cbn [decl_of] in E.
    destruct l as [|x l]; [discriminate E|]. injection E as E1 E2. subst x. apply NoDup_cons_iff in N as [N1 N2].
    destruct (IH l N2 E2 A2) as (tf & Eg). exists (fun z => if Nat.eqb z v then t else tf z). cbn [map]. rewrite Nat.eqb_refl. f_equal.
    rewrite Eg. apply map_ext_in. intros z Iz. destruct (Nat.eqb_spec z v) as [->|]; [contradiction|reflexivity]. Qed.
Hypothesis vs_nodup : forall v, NoDup (vs v).
Lemma xst_ok : forall s g0, xst_b s g0 = true -> XST s g0.
Proof. apply (stmt_ind_l (fun s => forall g0, xst_b s g0 = true -> XST s g0)). intro s.
  destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v n|v k r|m p|a b|a|a|us|dsts f args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|w|v t|xl xb|xe]; intros; intros nn kk.
  all: try match goal with H : xst_b _ ?g = true |- _ => rename H into E; rename g into g0 end.
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply andb_prop in E as [E Ov]. apply Nat.eqb_eq in E. subst. apply X_obj, Ov.
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_set, singp_ok, A.
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_read, singp_ok, A.
  - cbn [xst_b] in E. apply andb_prop in E as [E C]. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ C). apply X_ref; [apply single_ok, A|apply singp_ok, B].
  - cbn [xst_b] in E. apply andb_prop in E as [E D]. apply andb_prop in E as [E C]. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ D). apply X_copy.
    + apply Nat.eqb_eq, A.
    + apply orb_true_iff in B as [B|B]; [left; apply Nat.leb_le, B|right; apply nodecay_ok, B].
    + intros a b I. rewrite forallb_forall in C. specialize (C _ I). cbn [fst snd] in C. apply andb_prop in C as [C1 C2].
      exact (sim_pair _ _ (exb_ok _ _ C2) (simb_ok _ _ C1)).
  - cbn [xst_b] in E. cbv zeta in E. apply andb_prop in E as [E F]. apply andb_prop in E as [E D]. apply andb_prop in E as [E C].
    apply andb_prop in E as [E B]. apply andb_prop in E as [A Sg].
    set (pre := match g0 with SAcc m q :: _ => [SAcc m q] | _ => [] end) in *.
    set (sfx := map (fun i => match i with SLoad _ q => sfx_of (rpl p) q | _ => [] end) (skipn (length pre) g0)) in *.
    rewrite (stmts_ok _ _ F). apply X_load.
    + apply Nat.eqb_eq, A.
    + apply singp_ok, Sg.
    + apply orb_true_iff in B as [B|B]; [left; apply nodecay_ok, B|right]. apply andb_prop in B as [B1 B2].
      split; [apply Nat.leb_le, B1|apply sfx_nil_ok, B2].
    + destruct pre as [|x [|]] eqn:Q; [left; reflexivity| |destruct x; discriminate C]. destruct x; try discriminate C. right. exists m.
      apply andb_prop in C as [C1 C2]. apply place_b_ok in C1. subst p0. auto.
    + intros x s0 I. rewrite forallb_forall in D. specialize (D _ I). cbn [fst snd] in D. apply andb_prop in D as [D1 D2].
      split; [exact (sim_pair _ _ (proj1 (simb_ok _ _ D1)) (simb_ok _ _ D2))|]. rewrite (ekd_excl _ _ (proj1 (simb_ok _ _ D1))). auto.
  - cbn [xst_b] in E. cbv zeta in E. apply andb_prop in E as [E F]. apply andb_prop in E as [E D]. apply andb_prop in E as [E C].
    apply andb_prop in E as [E B]. apply andb_prop in E as [A Sg].
    set (post := skipn (length (vs w)) g0) in *.
    set (sfx := map (fun i => match i with SStore q _ => sfx_of (rpl p) q | _ => [] end) (firstn (length (vs w)) g0)) in *.
    rewrite (stmts_ok _ _ F). apply X_store.
    + apply Nat.eqb_eq, A.
    + apply singp_ok, Sg.
    + apply orb_true_iff in B as [B|B]; [left; apply nodecay_ok, B|right]. apply andb_prop in B as [B1 B2].
      split; [apply Nat.leb_le, B1|exact (stmts_ok _ _ B2)].
    + destruct post as [|x [|]] eqn:Q; [left; reflexivity| |destruct x; discriminate C]. destruct x; try discriminate C. right. exists m.
      apply andb_prop in C as [C1 C2]. apply place_b_ok in C1. subst p0. split; [reflexivity|]. destruct m; auto; discriminate C2.
    + intros x s0 I. rewrite forallb_forall in D. specialize (D _ I). cbn [fst snd] in D. apply andb_prop in D as [D1 D2].
      exact (sim_pair _ _ (exb_ok _ _ D2) (simb_ok _ _ D1)).
  - cbn [xst_b] in E. apply andb_prop in E as [E C]. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ C). apply X_gst; [apply single_ok, A|]. apply sim_pair; [exact (exb_ok _ _ B)|repeat split].
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_gld, single_ok, A.
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_lit, single_ok, A.
  - cbn [xst_b] in E. apply andb_prop in E as [E C]. apply andb_prop in E as [A A']. rewrite (stmts_ok _ _ C).
    apply X_unm; [apply single_ok, A|apply single_ok, A'].
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_raw, single_ok, A.
  - cbn [xst_b] in E. apply andb_prop in E as [E C]. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ C). apply X_mng; apply single_ok; assumption.
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_acc, singp_ok, A.
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply andb_prop in E as [A B].
    apply X_if; [exact (list_ok H _ A _ _)|exact (list_ok H0 _ B _ _)].
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply X_loop. exact (list_ok H _ E _ _).
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply X_blk. exact (list_ok H _ E _ _).
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. rewrite (stmts_ok _ _ B). apply X_ret, retrel_ok, A.
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0 as [ | | | | | | | | | | | | | | | | | |d' f' a'| | | | | |xl xb|xe]; try discriminate E.
    unfold call_b in E. destruct (find_fn P f) as [h|] eqn:Hf; [|discriminate E]. destruct (find_fn P' f') as [h'|] eqn:Hf'; [|discriminate E].
    apply andb_prop in E as [E Bad]. apply andb_prop in E as [E Fu]. apply andb_prop in E as [E Rt]. apply andb_prop in E as [E Sm].
    apply andb_prop in E as [E Nd]. apply andb_prop in E as [E Ln]. apply andb_prop in E as [E Ar]. apply andb_prop in E as [E1 E2].
    apply nats_ok in E1, E2. subst d' a'. eapply X_call; [reflexivity|exact Hf|exact Hf'|..].
    + apply argrel_ok, Ar.
    + apply Nat.eqb_eq, Ln.
    + apply nodup_nb_ok, Nd.
    + intros v x Iv Ix. rewrite forallb_forall in Sm. specialize (Sm _ Iv). rewrite forallb_forall in Sm. destruct (simb_ok _ _ (Sm _ Ix)) as (_ & Z & _). rewrite Z. auto.
    + intros a b I. rewrite forallb_forall in Rt. specialize (Rt _ I). exact (slot_in_ok _ _ _ Rt).
    + apply Bool.eqb_prop, Fu.
    + intros F F' [T1 T2] [T1' T2'] Z.
      assert (X : forall G H l a0, fty G = fty H -> bad_of G l a0 = bad_of H l a0).
      { intros G H l a0 K. unfold bad_of. f_equal. f_equal. apply filter_ext. intro z. unfold isx, vtype. rewrite K. reflexivity. }
      change (bad_of F (combine (params h) args) args = false). change (bad_of F' (combine (params h') (flat_map vs args)) (flat_map vs args) = false) in Z.
      rewrite (X F F0) by exact T1. rewrite (X F' F0') in Z by exact T1'. rewrite Z in Bad. cbn in Bad. apply negb_true_iff in Bad. exact Bad.
    + intros; exact Logic.I.
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply andb_prop in E as [A B].
    pose proof (stmts_ok _ _ B) as Z. injection Z as ->. apply X_rset, single_ok, A.
  - cbn [xst_b] in E. cbv zeta in E. apply andb_prop in E as [E D]. apply andb_prop in E as [E C]. apply andb_prop in E as [A B].
    rewrite (stmts_ok _ _ D). apply X_rput; [apply single_ok, B|apply Nat.eqb_eq, A|]. intros x I. rewrite forallb_forall in C. rewrite (ekd_excl _ _ (exb_ok _ _ (C _ I))). auto.
  - cbn [xst_b] in E. cbv zeta in E. apply andb_prop in E as [E C]. apply andb_prop in E as [A B].
    rewrite (stmts_ok _ _ C). apply X_rtake; [apply single_ok, B|apply Nat.eqb_eq, A].
  - cbn [xst_b] in E. destruct (ob_b w) eqn:Ow; [rewrite (stmts_ok _ _ E); apply X_kill_o|]. apply andb_prop in E as [E Nx]. rewrite (stmts_ok _ _ E). apply X_kill.
    + unfold OB. rewrite Ow. discriminate.
    + intros x I Ox. rewrite forallb_forall in Nx. specialize (Nx x I). unfold OB in Ox. rewrite Ox in Nx. discriminate Nx.
  - cbn [xst_b] in E. apply andb_prop in E as [A B]. apply nats_ok in A. destruct (@decl_tf (vs v) g0 (vs_nodup v) A B) as (tf & Eg). rewrite Eg. apply X_decl. intros [].
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply andb_prop in E as [A B]. apply Nat.eqb_eq in A. subst.
    apply X_lab. exact (list_ok H _ B _ _).
  - cbn [xst_b] in E. destruct g0 as [|x0 [|x1 g1]]; try discriminate E; destruct x0; try discriminate E. apply Nat.eqb_eq in E. subst. apply X_exit. Qed.
Lemma xl_ok : forall l l', xl_b l l' = true -> XL l l'.
Proof. intros l l'. apply list_ok, Forall_forall. intros s _. exact (xst_ok s). Qed.

(* ---------- the whole premise ---------- *)
Definition pre_slots (ps':list nat) (a:slot) : list slot :=
  match a with SlP p l => map (fun q => SlP q l) (filter (fun q => Nat.eqb (mv q) p) ps') | _ => [a] end.
Definition prod_b : bool := let ps' := map fst (params g') in
  forallb (fun ab => forallb (fun a' => forallb (fun b' => slot_in a' b' (s12_routes g')) (pre_slots ps' (snd ab))) (pre_slots ps' (fst ab))) (s12_routes g).
Definition params_b : bool := nats_b (map fst (params g')) (flat_map (fun pt => vs (fst pt)) (params g)) && nodup_nb (map fst (params g')).
Definition body_b : bool := xl_b (body g) (body g').
Definition further_b : bool := Bool.eqb (further_ret (s12_routes g')) (further_ret (s12_routes g)).
Definition instance_of_b : bool := params_b && body_b && prod_b && further_b.

Definition look (l:list (nat*ty)) (u:nat) : ty := match find (fun p => Nat.eqb (fst p) u) l with Some p => snd p | None => TInt end.
Lemma look_self : forall l, NoDup (map fst l) -> l = map (fun u => (u, look l u)) (map fst l).
Proof. induction l as [|[x t] r IH]; intro N; [reflexivity|]. cbn [map fst] in *. apply NoDup_cons_iff in N as [N1 N2].
  unfold look at 1. cbn [find fst]. rewrite Nat.eqb_refl. cbn [snd]. f_equal. rewrite (IH N2) at 1. apply map_ext_in. intros u Iu.
  unfold look. cbn [find fst]. destruct (Nat.eqb_spec x u) as [->|]; [contradiction|reflexivity]. Qed.
Theorem instance_of_b_sound : instance_of_b = true -> instance_of vs mv P P' g g'.
Proof. unfold instance_of_b. intro H. apply andb_prop in H as [H Fu]. apply andb_prop in H as [H Pr]. apply andb_prop in H as [Pa Bo]. exists OB, (fun _ => False). constructor.
  - apply andb_prop in Pa as [A B]. apply nats_ok in A. apply nodup_nb_ok in B. exists (look (params g')).
    rewrite (look_self _ B) at 1. rewrite A. clear. induction (params g) as [|p r IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. reflexivity.
  - intros p _ [].
  - exact (xl_ok _ _ Bo _ _).
  - intros a b a' b' I Ea Eb Va Vb. unfold prod_b in Pr. rewrite forallb_forall in Pr. specialize (Pr _ I). cbn [fst snd] in Pr.
    assert (L : forall c c', ksl mv c' = c -> CrossRoutes.valid (map fst (params g')) c' -> In c' (pre_slots (map fst (params g')) c)).
    { intros c c' <- V0. destruct c' as [q l|l|]; cbn [ksl pre_slots]; try (left; reflexivity). apply in_map_iff. exists q. split; [reflexivity|].
      apply filter_In. split; [exact V0|apply Nat.eqb_refl]. }
    rewrite forallb_forall in Pr. specialize (Pr _ (L _ _ Ea Va)). rewrite forallb_forall in Pr. specialize (Pr _ (L _ _ Eb Vb)). exact (slot_in_ok _ _ _ Pr).
  - apply Bool.eqb_prop, Fu.
  - intros v u []. Qed.
End B.

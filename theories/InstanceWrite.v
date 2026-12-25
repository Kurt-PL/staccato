(** InstanceWrite.v -- a generic body with its type arguments written in, as a function ([ins], [write]), and its acceptance. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Ways Check Wf ModuleInline Resolve FactMaps CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk DataVars InstanceAccept.
Import ListNotations.

(* ====================== lists ====================== *)
Lemma smem_iff : forall v l, smem_ v l = true <-> In v l.
Proof. intros v l. unfold smem_. rewrite existsb_exists. split; [intros (z & I & E); apply Nat.eqb_eq in E; subst; exact I|intro I; exists v; split; [exact I|apply Nat.eqb_refl]]. Qed.
Lemma in_combine_nth : forall (A B:Type) (l:list A) (m:list B) a b, In (a,b) (combine l m) <-> exists i, nth_error l i = Some a /\ nth_error m i = Some b.
Proof. intros A B l. induction l as [|x l IH]; intros m a b.
  - split; [intros []|]. intros (i & H & _). destruct i; discriminate H.
  - destruct m as [|y m]; [split; [intros []|intros (i & _ & H); destruct i; discriminate H]|]. cbn [combine]. split.
    + intros [E|I]; [injection E as -> ->; exists 0; auto|]. apply IH in I as (i & P & Q). exists (S i). auto.
    + intros (i & P & Q). destruct i as [|i]; [injection P as ->; injection Q as ->; left; reflexivity|]. right. apply IH. exists i. auto. Qed.
Lemma nth_seq_map : forall (A:Type) (f:nat -> A) n i a, nth_error (map f (seq 0 n)) i = Some a -> i < n /\ a = f i.
Proof. intros A f n i a H. rewrite nth_error_map in H. destruct (nth_error (seq 0 n) i) as [k|] eqn:E; [|discriminate H]. injection H as <-.
  assert (L : i < n) by (assert (Q : i < length (seq 0 n)) by (apply nth_error_Some; congruence); rewrite length_seq in Q; exact Q). split; [exact L|].
  apply (nth_error_nth _ _ 0) in E. rewrite seq_nth in E by exact L. cbn in E. congruence. Qed.

Section WithTable.
Context {TB:Table}.

(** What is written for a type parameter: a type whose values hold references, given by the way to each and its type, in leaf order; or a type whose
    values hold none: such a value is one variable of the type [%] to [c], which stands for the datum *)
Inductive targ := ARefs (l:list (fpath*ty)) | AData (c:nat).
(** An instantiation.  In the generic body a value of a type parameter is one reference of an own referent type: [$mut] where the parameter is
    uncopyable, [&] where it is copyable *)
Record targs := mkTA {
  i_arg : nat -> option targ;       (* the referent types that stand for a type parameter *)
  i_ty : nat -> ty;                 (* ... and the type that is written for it *)
  i_cp : nat -> bool;               (* ... and whether it is copyable *)
  i_sig : nat -> nat;               (* a struct, with the arguments written in *)
  i_enc : nat -> nat -> nat;        (* the [i]th constituent of a variable; [i_mv], [i_ix]: back *)
  i_mv : nat -> nat; i_ix : nat -> nat;
  i_fn : nat -> nat;                (* the subroutine that a call goes to in the instance *)
  i_cm : nat -> nat -> nat;         (* the parameter of the generic callee that a parameter of that subroutine is of *)
  i_lw : Syntax.place -> bool; i_sw : Syntax.place -> bool }.  (* whether a load or a store of a whole value accesses more than its references *)
Variable N : targs.

Definition par (t:ty) : option targ := match t with TRef _ s => i_arg N s | _ => None end.
Definition isp (t:ty) : bool := match par t with Some _ => true | None => false end.
Definition tau1 (t:ty) : ty := match t with TInt => TInt | TSt s => TSt (i_sig N s) | TRef k s => TRef k (i_sig N s) end.
Definition tau (t:ty) : ty := match t with TRef _ s => match i_arg N s with Some _ => i_ty N s | None => tau1 t end | _ => tau1 t end.
(** the constituents of a value: the types of its variables, and the way and type of each in a cell *)
Definition vcs (t:ty) : list ty := match par t with Some (ARefs l) => map snd l | Some (AData c) => [TRef KR c] | None => [tau1 t] end.
Definition fcs (t:ty) : list (fpath*ty) := match par t with Some (ARefs l) => l | _ => [([], tau t)] end.
Lemma cs_len : forall t, length (fcs t) = length (vcs t).
Proof. intro t. unfold fcs, vcs. destruct (par t) as [[l|c]|]; [rewrite length_map; reflexivity|reflexivity|reflexivity]. Qed.
Lemma tau_plain : forall t, isp t = false -> tau t = tau1 t.
Proof. intros [| |k s] H; try reflexivity. unfold isp, par in H. cbn. destruct (i_arg N s); [discriminate H|reflexivity]. Qed.
Lemma vcs_plain : forall t, isp t = false -> vcs t = [tau1 t].
Proof. intros t H. unfold vcs. unfold isp in H. destruct (par t); [discriminate H|reflexivity]. Qed.
Lemma fcs_plain : forall t, isp t = false -> fcs t = [([], tau1 t)].
Proof. intros t H. unfold fcs. rewrite <- (tau_plain t H). unfold isp in H. destruct (par t); [discriminate H|reflexivity]. Qed.
(** a type of a variable: no struct; the reference that stands for a value of a type parameter has the kind that says whether it is copyable *)
Definition std (t:ty) : bool := match t with TRef k s => match i_arg N s with Some _ => kd_eqb k (if i_cp N s then KS else KX) | None => true end | TSt _ => false | TInt => true end.

(** what an instantiation is: nothing here speaks of a body *)
Record targs_ok : Prop := {
  io_refs : forall s l, i_arg N s = Some (ARefs l) -> l <> [] /\ (forall q t, In (q,t) l -> walk_path (i_ty N s) q = Some t /\ (i_cp N s = true -> excl_ty (Some t) = false)) /\
    (forall q t, In (q,t) l -> is_ref0 t = true);
  io_data : forall s c, i_arg N s = Some (AData c) -> excl_ty (Some (i_ty N s)) = false /\ carries (Some (i_ty N s)) = false;
  (* a struct with the arguments written in *)
  io_field : forall s f t, tfield s f = Some t -> tfield (i_sig N s) f = Some (tau t);
  io_int : forall s, i_sig N s = sInt <-> s = sInt;
  (* the type of a static object names no type parameter *)
  io_static : forall k p t, walk_path (stat_ty k) p = Some t -> isp t = false /\ tau t = t;
  io_mv : forall v i, i_mv N (i_enc N v i) = v;
  io_ix : forall v i, i_ix N (i_enc N v i) = i;
  io_names : forall v i, isstatn (i_enc N v i) = false }.
Hypothesis OK : targs_ok.

Lemma vcs_ne : forall t, vcs t <> [].
Proof. intro t. unfold vcs. destruct (par t) as [[l|c]|] eqn:E; try discriminate. destruct t as [| |k s]; try discriminate E.
  destruct (io_refs OK s l E) as [Nl _]. destruct l; [congruence|discriminate]. Qed.

(* ====================== the body ====================== *)
Section Body.
(** the type of each variable of the generic body *)
Variable T : nat -> ty.
(** the type that the declaration of a constituent writes: the type of the variable, or the struct whose first reference it is to hold *)
Variable dc : nat -> ty.
Definition vs (v:nat) : list nat := map (i_enc N v) (seq 0 (length (vcs (T v)))).
Definition vty (x:nat) : ty := nth (i_ix N x) (vcs (T (i_mv N x))) TInt.
Definition dat (v:nat) : option nat := match par (T v) with Some (AData c) => Some c | _ => None end.
Definition kd_of (v:nat) (k:kd) (t:ty) : kd := if isp (T v) then match t with TRef k' _ => k' | _ => k end else k.

(** the names of the objects: [T] gives them a struct type, which no variable has *)
Definition obj (o:nat) : bool := match T o with TSt _ => true | _ => false end.
Definition OB (o:nat) : Prop := obj o = true.

(** the body with the type arguments written in *)
Fixpoint ins (s:stmt) : list stmt :=
  let go := fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => ins x ++ go r end in
  match s with
  | SObj v t => [SObj v (tau t)]
  | SDecl v t => map (fun x => SDecl x (dc x)) (vs v)
  | SSetk p => [SSetk (rpl vs p)] | SRead p => [SRead (rpl vs p)] | SAcc m p => [SAcc m (rpl vs p)]
  | SRef v k p => [SRef (rn vs v) k (rpl vs p)]
  | SCopy v w => map (fun ab => SCopy (fst ab) (snd ab)) (combine (vs v) (vs w))
  | SLoad v p => match dat v with
      | Some c => [SAcc AR (rpl vs p); SRaw (rn vs v) c]
      | None => (if isp (T v) && i_lw N p then [SAcc AR (rpl vs p)] else []) ++
                map (fun xs => SLoad (fst xs) (ext (rpl vs p) (snd xs))) (combine (vs v) (map fst (fcs (T v)))) end
  | SStore p w => match dat w with
      | Some _ => [SAcc AW (rpl vs p)]
      | None => map (fun xs => SStore (ext (rpl vs p) (snd xs)) (fst xs)) (combine (vs w) (map fst (fcs (T w)))) ++
                (if isp (T w) && i_sw N p then [SAcc AW (rpl vs p)] else []) end
  | SGst w => [SGst (rn vs w)] | SGld v => [SGld (rn vs v)] | SLit v => [SLit (rn vs v)]
  | SRaw v c => [SRaw (rn vs v) (i_sig N c)]
  | SMng v k r => [SMng (rn vs v) k (rn vs r)] | SUnm v u => [SUnm (rn vs v) (rn vs u)]
  | SKill w => if obj w then [SKill w] else map SKill (vs w)
  | SRSet r q => [SRSet (rn vs r) q]
  | SRPut r q w => match dat w with
      | Some _ => [SRSet (rn vs r) q]
      | None => map (fun xq => SRPut (rn vs r) (snd xq) (fst xq)) (combine (vs w) (map (fun c => q ++ fst c) (fcs (T w)))) end
  | SRTake v k r q => match dat v with
      | Some c => [SRSet (rn vs r) q; SRaw (rn vs v) c]
      | None => map (fun xq => SRTake (fst xq) (fst (snd xq)) (rn vs r) (snd (snd xq))) (combine (vs v) (map (fun c => (kd_of v k (snd c), q ++ fst c)) (fcs (T v)))) end
  | SRet us => [SRet (flat_map vs us)]
  | SCall d f a => [SCall (flat_map vs d) (i_fn N f) (flat_map vs a)]
  | SIf a b => [SIf (go a) (go b)] | SLoop b => [SLoop (go b)] | SBlk b => [SBlk (go b)]
  | SLab l b => [SLab l (go b)] | SExit l => [SExit l]
  end.
Definition insl (l:list stmt) : list stmt := flat_map ins l.
Lemma ins_go : forall l, (fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => ins x ++ go r end) l = insl l.
Proof. induction l as [|x r IH]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma ins_if : forall a b, ins (SIf a b) = [SIf (insl a) (insl b)]. Proof. intros. cbn [ins]. rewrite !ins_go. reflexivity. Qed.
Lemma ins_loop : forall b, ins (SLoop b) = [SLoop (insl b)]. Proof. intros. cbn [ins]. rewrite !ins_go. reflexivity. Qed.
Lemma ins_blk : forall b, ins (SBlk b) = [SBlk (insl b)]. Proof. intros. cbn [ins]. rewrite !ins_go. reflexivity. Qed.

Lemma ins_lab : forall l b, ins (SLab l b) = [SLab l (insl b)]. Proof. intros. cbn [ins]. rewrite !ins_go. reflexivity. Qed.

(* ---------- the names ---------- *)
Lemma in_vs : forall v x, In x (vs v) <-> exists i, i < length (vcs (T v)) /\ x = i_enc N v i.
Proof. intros v x. unfold vs. rewrite in_map_iff. split.
  - intros (i & <- & I). apply in_seq in I. exists i. split; [lia|reflexivity].
  - intros (i & L & ->). exists i. split; [reflexivity|]. apply in_seq. lia. Qed.
Lemma vs_mv : forall v x, In x (vs v) -> i_mv N x = v.
Proof. intros v x I. apply in_vs in I as (i & _ & ->). apply (io_mv OK). Qed.
Lemma vs_nodup : forall v, NoDup (vs v).
Proof. intro v. unfold vs. apply NoDup_map_NoDup_ForallPairs; [|apply seq_NoDup]. intros i j _ _ E. rewrite <- (io_ix OK v i), E. apply (io_ix OK). Qed.
Lemma vs_ne : forall v, vs v <> [].
Proof. intros v E. apply (vcs_ne (T v)). unfold vs in E. apply map_eq_nil in E. destruct (vcs (T v)); [reflexivity|discriminate E]. Qed.
Lemma vs_len : forall v, length (vs v) = length (vcs (T v)).
Proof. intro v. unfold vs. rewrite length_map, length_seq. reflexivity. Qed.
Lemma vs_nth : forall v i x, nth_error (vs v) i = Some x -> i < length (vcs (T v)) /\ x = i_enc N v i.
Proof. intros v i x H. exact (nth_seq_map _ _ _ _ _ H). Qed.
Lemma vty_enc : forall v i, vty (i_enc N v i) = nth i (vcs (T v)) TInt.
Proof. intros. unfold vty. rewrite (io_mv OK), (io_ix OK). reflexivity. Qed.
Lemma vty_nth : forall v i x, nth_error (vs v) i = Some x -> nth_error (vcs (T v)) i = Some (vty x).
Proof. intros v i x H. apply vs_nth in H as [L ->]. rewrite vty_enc. apply nth_error_nth'. exact L. Qed.
Lemma single_plain : forall v, isp (T v) = false -> single vs v.
Proof. intros v H. unfold single, rn. unfold vs. rewrite (vcs_plain _ H). reflexivity. Qed.
Lemma rn_enc : forall v, rn vs v = i_enc N v 0.
Proof. intro v. unfold rn, vs. pose proof (vcs_ne (T v)) as H. destruct (vcs (T v)); [congruence|reflexivity]. Qed.

(* ====================== the types of the two bodies ====================== *)
Section Typed.
Variables (ti ti':tinfo).
(** the variables that the generic body declares *)
Variable vok : nat -> bool.
Hypothesis Tstd : forall v, vok v = true -> std (T v) = true.
Lemma vok_obj : forall v, vok v = true -> obj v = false.
Proof. intros v H. pose proof (Tstd v H) as S. unfold obj. destruct (T v); [reflexivity|discriminate S|reflexivity]. Qed.
(** the names of the constituents are the names of no object of the body *)
Hypothesis Ap : forall v i, obj (i_enc N v i) = false.
Lemma vs_obj : forall v x, In x (vs v) -> obj x = false.
Proof. intros v x I. apply in_vs in I as (i & _ & ->). apply Ap. Qed.
Hypothesis Tv : forall v, vok v = true -> tlookup (vars ti) v = Some (T v).
Hypothesis Tv' : forall v x, vok v = true -> In x (vs v) -> tlookup (vars ti') x = Some (vty x).
Hypothesis To : forall o t, tlookup (objs ti) o = Some t -> tlookup (objs ti') o = Some (tau t).

Definition nonop (v:nat) : bool := vok v && negb (isp (T v)).
(** a place is reached through no value of a type parameter *)
Fixpoint pok (p:Syntax.place) : bool :=
  match p with
  | PObj _ _ => true
  | PThru v _ => nonop v
  | PCell c _ => pok c && match place_ty ti c with Some t => negb (isp t) | None => false end end.
Lemma nonop_spec : forall v, nonop v = true -> vok v = true /\ isp (T v) = false.
Proof. intros v H. apply andb_prop in H as [A B]. apply negb_true_iff in B. auto. Qed.
Lemma pok_singp : forall p, pok p = true -> singp vs p.
Proof. induction p as [o q|v q|c IH q]; cbn; intro H; [exact I|apply single_plain, (nonop_spec _ H)|]. apply andb_prop in H as [H _]. exact (IH H). Qed.

Lemma walk_tau : forall p t u, walk_path t p = Some u -> (isp t = false \/ p = []) -> walk_path (tau t) p = Some (tau u).
Proof. induction p as [|f p IH]; intros t u W H; [injection W as <-; reflexivity|]. destruct H as [H|H]; [|discriminate H].
  cbn [walk_path] in W. destruct t as [|s|k s]; try discriminate W. unfold field_ty in W. destruct (tfield s f) as [w|] eqn:E; [|discriminate W].
  change (tau (TSt s)) with (TSt (i_sig N s)). cbn [walk_path]. unfold field_ty. rewrite (io_field OK _ _ _ E). apply IH; [exact W|].
  destruct p as [|g p]; [right; reflexivity|left]. cbn [walk_path] in W. destruct w; try discriminate W. reflexivity. Qed.
Lemma thru_tau : forall s p u, (if Nat.eqb s sInt then match p with [] => Some TInt | _ => None end else walk_path (TSt s) p) = Some u ->
  (if Nat.eqb (i_sig N s) sInt then match p with [] => Some TInt | _ => None end else walk_path (TSt (i_sig N s)) p) = Some (tau u).
Proof. intros s p u H. destruct (Nat.eqb_spec s sInt) as [E|E].
  - rewrite (proj2 (io_int OK s) E), Nat.eqb_refl. destruct p; [injection H as <-; reflexivity|discriminate H].
  - destruct (Nat.eqb_spec (i_sig N s) sInt) as [E'|_]; [exfalso; exact (E (proj1 (io_int OK s) E'))|]. exact (walk_tau p (TSt s) u H (or_introl eq_refl)). Qed.
Lemma place_tau : forall p t, pok p = true -> place_ty ti p = Some t -> place_ty ti' (rpl vs p) = Some (tau t).
Proof. induction p as [o q|v q|c IH q]; intros t H P; cbn [place_ty rpl] in *.
  - destruct (isstatn o).
    + rewrite P. destruct (io_static OK _ _ _ P) as [_ ->]. reflexivity.
    + destruct (tlookup (objs ti) o) as [u|] eqn:E; [|discriminate P]. rewrite (To _ _ E). apply walk_tau; [exact P|].
      destruct u as [|s|k s]; try (left; reflexivity). right. destruct q; [reflexivity|discriminate P].
  - cbn [pok] in H. apply nonop_spec in H as [V H]. rewrite (Tv v V) in P. rewrite (Tv' v (rn vs v) V (rn_in vs vs_ne v)), rn_enc, vty_enc, (vcs_plain _ H). cbn [nth].
    destruct (T v) as [|s|k s]; try discriminate P. cbn [tau1]. exact (thru_tau s q t P).
  - cbn [pok] in H. apply andb_prop in H as [H1 H2]. destruct (place_ty ti c) as [u|] eqn:E; [|discriminate P]. apply negb_true_iff in H2.
    rewrite (IH u H1 eq_refl), (tau_plain _ H2). destruct u as [|s|k s]; try discriminate P. cbn [tau1]. exact (thru_tau s q t P). Qed.
Lemma walk_app : forall p q t, walk_path t (p ++ q) = match walk_path t p with Some u => walk_path u q | None => None end.
Proof. induction p as [|f p IH]; intros q t; [reflexivity|]. cbn [app walk_path]. destruct t; try reflexivity. destruct (field_ty s f); [apply IH|reflexivity]. Qed.
Lemma place_ext : forall ty0 p q t, place_ty ty0 p = Some t -> place_ty ty0 (ext p q) = walk_path t q.
Proof. intros ty0 p q t.
  assert (Th : forall s r, (if Nat.eqb s sInt then match r with [] => Some TInt | _ => None end else walk_path (TSt s) r) = Some t ->
     (if Nat.eqb s sInt then match r ++ q with [] => Some TInt | _ => None end else walk_path (TSt s) (r ++ q)) = walk_path t q).
  { intros s r H. destruct (Nat.eqb s sInt); [|rewrite walk_app, H; reflexivity]. destruct r; [|discriminate H]. injection H as <-. destruct q; reflexivity. }
  destruct p as [o r|v r|c r]; cbn [ext place_ty]; intro H.
  - destruct (isstatn o); [rewrite walk_app, H; reflexivity|]. destruct (tlookup (objs ty0) o); [|discriminate H]. rewrite walk_app, H. reflexivity.
  - destruct (tlookup (vars ty0) v) as [[| |k s]|]; try discriminate H. exact (Th s r H).
  - destruct (place_ty ty0 c) as [[| |k s]|]; try discriminate H. exact (Th s r H). Qed.
(** the constituent [c] of a value of the type [t] in the cell [p] *)
Lemma cell_ty : forall p t i c, pok p = true -> place_ty ti p = Some t -> nth_error (fcs t) i = Some c -> place_ty ti' (ext (rpl vs p) (fst c)) = Some (snd c).
Proof. intros p t i c H P E. rewrite (place_ext _ _ _ _ (place_tau _ _ H P)). unfold fcs in E. destruct (par t) as [[l|d]|] eqn:Q.
  - destruct t as [| |k s]; try discriminate Q. cbn [par] in Q. destruct c as [q u]. unfold tau. rewrite Q. exact (proj1 (proj1 (proj2 (io_refs OK s l Q)) q u (nth_error_In _ _ E))).
  - destruct i as [|i]; [|destruct i; discriminate E]. injection E as <-. reflexivity.
  - destruct i as [|i]; [|destruct i; discriminate E]. injection E as <-. reflexivity. Qed.

(* ---------- a value of a type parameter goes to a place of its own type; any other value as in the generic body ---------- *)
Lemma std_ref : forall t a, par t = Some a -> std t = true -> exists k s, t = TRef k s /\ i_arg N s = Some a /\ k = if i_cp N s then KS else KX.
Proof. intros [| |k s] a H S; try discriminate H. cbn in H, S. rewrite H in S. exists k, s. split; [reflexivity|]. split; [exact H|]. destruct k, (i_cp N s); try discriminate S; reflexivity. Qed.
Lemma pair_same : forall t i a d, isp t = true -> std t = true -> nth_error (vcs t) i = Some a ->
  nth_error (vcs t) i = Some d \/ nth_error (map snd (fcs t)) i = Some d -> pair_ok (Some a) (Some d) (Some t) (Some t).
Proof. intros t i a d H S A D. unfold isp in H. destruct (par t) as [x|] eqn:Q; [|discriminate H]. destruct (std_ref t x Q S) as (k & s & -> & Hs & Hk). cbn [par] in Q.
  assert (Ck : carries (Some (TRef k s)) = true) by (rewrite Hk; destruct (i_cp N s); reflexivity).
  assert (Dk : dkd (Some (TRef k s)) (Some (TRef k s)) = None) by (rewrite Hk; destruct (i_cp N s); reflexivity).
  destruct x as [l|c]; unfold vcs, fcs in *; cbn [par] in *; rewrite Hs in *.
  - assert (E : d = a) by (destruct D as [D|D]; rewrite A in D; injection D as <-; reflexivity). subst d.
    rewrite nth_error_map in A. destruct (nth_error l i) as [[q u]|] eqn:E; [|discriminate A]. injection A as <-. cbn [snd] in *.
    destruct (proj1 (proj2 (io_refs OK s l Hs)) q u (nth_error_In _ _ E)) as [_ Cp]. split; [|split; [|auto]].
    + destruct (i_cp N s) eqn:Z; [unfold moves_ty; rewrite (Cp eq_refl); discriminate|]. intros _. rewrite Hk. reflexivity.
    + rewrite Dk. destruct u as [| |[] ?]; reflexivity.
  - destruct i as [|i]; [|destruct i; discriminate A]. injection A as <-. split; [discriminate|]. split; [|auto]. rewrite Dk. reflexivity. Qed.
Lemma pair_plain : forall a b, isp a = false -> isp b = false -> std b = true -> pair_ok (Some (tau1 a)) (Some (tau1 b)) (Some a) (Some b).
Proof. intros a b A B S. split; [|split].
  - destruct a as [| |[] ?], b as [| |[] ?]; cbn; auto.
  - destruct a as [| |[] ?], b as [| |[] ?]; reflexivity.
  - destruct b as [|s|[] s]; try discriminate S; cbn; auto. Qed.
(** a value of the type [a] may go where [b] is wanted *)
Definition agree (a b:ty) : bool := std a && std b && implb (isp a || isp b) (ty_eqb a b).
Lemma ty_eqb_eq : forall a b, ty_eqb a b = true -> a = b.
Proof. intros [|s|k s] [|s'|k' s'] H; try discriminate H; [reflexivity|apply Nat.eqb_eq in H; congruence|]. cbn in H. apply andb_prop in H as [A B]. apply Nat.eqb_eq in B. destruct k, k'; try discriminate A; congruence. Qed.
Lemma agree_cases : forall a b, agree a b = true -> std a = true /\ ((isp a = true /\ b = a) \/ (isp a = false /\ isp b = false /\ std b = true)).
Proof. intros a b H. apply andb_prop in H as [H E]. apply andb_prop in H as [A B]. split; [exact A|]. destruct (isp a) eqn:P; cbn in E; [left; split; [reflexivity|symmetry; apply ty_eqb_eq, E]|].
  destruct (isp b) eqn:Q; cbn in E; [apply ty_eqb_eq in E; congruence|auto]. Qed.
Lemma agree_len : forall a b, agree a b = true -> length (vcs a) = length (vcs b).
Proof. intros a b H. destruct (agree_cases _ _ H) as (_ & [[_ ->]|[A [B _]]]); [reflexivity|]. rewrite !vcs_plain by assumption. reflexivity. Qed.
Lemma agree_pair : forall a b i x d, agree a b = true -> nth_error (vcs a) i = Some x ->
  nth_error (vcs b) i = Some d \/ nth_error (map snd (fcs b)) i = Some d -> pair_ok (Some x) (Some d) (Some a) (Some b).
Proof. intros a b i x d H A D. destruct (agree_cases _ _ H) as (S & [[P ->]|[P [Q Sb]]]); [exact (pair_same a i x d P S A D)|].
  rewrite (vcs_plain _ P) in A. rewrite (vcs_plain _ Q), (fcs_plain _ Q) in D. destruct i as [|i]; [|destruct i; discriminate A]. injection A as <-.
  assert (E : d = tau1 b) by (destruct D as [D|D]; injection D as <-; reflexivity). subst d. exact (pair_plain a b P Q Sb). Qed.
Lemma agree_nodecay : forall a b, agree a b = true -> isp a = true \/ isp b = true -> nodecay (Some a) (Some b).
Proof. intros a b H P. destruct (agree_cases _ _ H) as (S & [[Q ->]|[Q [R Sb]]]); [|destruct P; congruence]. unfold isp in Q. destruct (par a) as [x|] eqn:E; [|discriminate Q].
  destruct (std_ref a x E S) as (k & s & -> & _ & ->). destruct (i_cp N s); reflexivity. Qed.
Lemma agree_short : forall a b, agree a b = true -> length (vcs a) <= 1 \/ nodecay (Some a) (Some b).
Proof. intros a b H. destruct (isp a) eqn:P; [right; apply agree_nodecay; auto|left]. rewrite (vcs_plain _ P). apply le_n. Qed.
Lemma vt_ : forall v, vok v = true -> vt ti v = Some (T v). Proof. exact Tv. Qed.
Lemma vt_' : forall v x, vok v = true -> In x (vs v) -> vt' ti' x = Some (vty x). Proof. exact Tv'. Qed.
Lemma vty_in : forall v x, In x (vs v) -> exists i, nth_error (vs v) i = Some x /\ nth_error (vcs (T v)) i = Some (vty x).
Proof. intros v x H. destruct (In_nth_error _ _ H) as (i & E). exists i. split; [exact E|exact (vty_nth _ _ _ E)]. Qed.
Lemma excl_down : forall v x, std (T v) = true -> In x (vs v) -> excl_ty (Some (vty x)) = true -> excl_ty (Some (T v)) = true.
Proof. intros v x S H E. destruct (vty_in v x H) as (i & _ & A). destruct (isp (T v)) eqn:P.
  - destruct (pair_same (T v) i _ _ P S A (or_introl A)) as (M & _). unfold isp in P. destruct (par (T v)) as [y|] eqn:Q; [|discriminate P].
    destruct (std_ref _ y Q S) as (k & s & Et & _ & Hk). rewrite Et in *. destruct (i_cp N s) eqn:Z; [|rewrite Hk; reflexivity]. exfalso. rewrite Hk in M.
    enough (moves_ty (Some (TRef KS s)) (Some (TRef KS s)) = true) by discriminate. apply M. unfold moves_ty. rewrite E. destruct (vty x) as [| |[] ?]; try discriminate E; reflexivity.
  - rewrite (vcs_plain _ P) in A. destruct i as [|i]; [|destruct i; discriminate A]. injection A as A. rewrite <- A in E. destruct (T v) as [| |k s]; exact E. Qed.

(* ====================== what is asked of the generic body ====================== *)
Variables (P P':prog) (rett rett':option ty).
(** the result type with the arguments written in has the constituents of the leaves, in order *)
Hypothesis Ret : ret_tys rett' = flat_map (fun t => map snd (fcs t)) (ret_tys rett).
Definition cpy (t:ty) : bool := isp t && negb (excl_ty (Some t)).
(** one statement: a value of a type parameter is moved whole, from and to variables, cells, parameters and results of its own type, and nothing is
    reached through it *)
Definition leaf_ok (s:stmt) : bool :=
  match s with
  | SObj v _ => obj v
  | SDecl v _ => vok v
  | SSetk p | SRead p | SAcc _ p => pok p
  | SRef v _ p => nonop v && pok p
  | SCopy v w => vok v && vok w && agree (T w) (T v)
  | SLoad v p => vok v && pok p && match place_ty ti p with Some t => agree t (T v) | None => false end
  | SStore p w => vok w && pok p && match place_ty ti p with Some t => agree (T w) t | None => false end
  | SGst w => nonop w | SGld v | SLit v | SRaw v _ => nonop v
  | SMng v _ r | SUnm v r => nonop v && nonop r
  | SKill w => obj w || (vok w && negb (cpy (T w)))
  | SRSet r _ => nonop r
  | SRPut r _ w => nonop r && vok w && std (T w)
  | SRTake v _ r _ => nonop r && vok v
  | SRet us => forallb (fun iu => vok (snd iu) && match ret_ty rett (fst iu) with Some t => agree (T (snd iu)) t | None => false end) (enum us)
  | SCall d f a => nodup_b d && forallb vok d && forallb vok a && match find_fn P f with
      | Some h => Nat.eqb (length a) (length (params h)) && forallb (fun ap => agree (T (fst ap)) (snd (snd ap))) (combine a (params h))
      | None => false end
  | _ => true end.
Fixpoint body_ok (s:stmt) : bool :=
  match s with SIf a b => forallb body_ok a && forallb body_ok b | SLoop b | SBlk b | SLab _ b => forallb body_ok b | _ => leaf_ok s end.
Definition kills (v:nat) (s:stmt) : bool := match s with SKill w => Nat.eqb w v | _ => false end.
(** the variables that a statement transfers out of *)
Definition moved (F:frame) (s:stmt) : list nat :=
  match s with SKill _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => [] | SRPut _ _ w => if excl_ty (Some (T w)) then [w] else [] | _ => filter (transfers P F s) (st_uses s) end.
(** a transfer is followed, in its block, by the emptying of its source, with no exit from the block between them *)
Fixpoint cov_s (F:frame) (s:stmt) : bool :=
  let go := fix go (l:list stmt) : bool := match l with [] => true | x::r => cov_s F x && forallb (fun v => comes_b (kills v) r) (moved F x) && go r end in
  match s with SIf a b => go a && go b | SLoop b | SBlk b | SLab _ b => go b | _ => true end.
Fixpoint cov (F:frame) (l:list stmt) : bool := match l with [] => true | x::r => cov_s F x && forallb (fun v => comes_b (kills v) r) (moved F x) && cov F r end.
Lemma cov_go : forall F l, (fix go (l:list stmt) : bool := match l with [] => true | x::r => cov_s F x && forallb (fun v => comes_b (kills v) r) (moved F x) && go r end) l = cov F l.
Proof. induction l as [|x r IH]; [reflexivity|]. rewrite IH. reflexivity. Qed.

(** the subroutine that a call goes to: its heading is that of the generic callee with the arguments written in; its parameters have names of its own *)
Definition head_ok (f:nat) : Prop := forall h, find_fn P f = Some h -> exists (h':fn) (cn:nat -> nat -> nat),
  find_fn P' (i_fn N f) = Some h' /\
  params h' = flat_map (fun pt => map (fun i => (cn (fst pt) i, nth i (vcs (snd pt)) TInt)) (seq 0 (length (vcs (snd pt))))) (params h) /\
  (forall p t i, In (p,t) (params h) -> i < length (vcs t) -> i_cm N f (cn p i) = p) /\
  (forall a b, In (a,b) (s12_routes h') -> In (ksl (i_cm N f) a, ksl (i_cm N f) b) (s12_routes h)) /\
  further_ret (s12_routes h') = further_ret (s12_routes h).

(* ---------- results and arguments ---------- *)
Lemma nth_flat : forall (A B:Type) (f:A -> list B) l i a k, nth_error l i = Some a -> k < length (f a) ->
  nth_error (flat_map f l) (length (flat_map f (firstn i l)) + k) = nth_error (f a) k.
Proof. intros A B f l. induction l as [|x l IH]; intros i a k H L; [destruct i; discriminate H|]. destruct i as [|i].
  - injection H as ->. cbn [firstn flat_map length Nat.add]. apply nth_error_app1, L.
  - cbn [firstn flat_map]. rewrite length_app, nth_error_app2 by lia. rewrite <- (IH i a k H L). f_equal. lia. Qed.
Lemma ret_rel : forall us i, (forall k u, nth_error us k = Some u -> vok u = true /\ exists t, ret_ty rett (i+k) = Some t /\ agree (T u) t = true) ->
  retrel vs ti ti' rett rett' i (length (flat_map (fun t => map snd (fcs t)) (firstn i (ret_tys rett)))) us.
Proof. induction us as [|u us IH]; intros i H; cbn [retrel]; [exact I|].
  destruct (H 0 u eq_refl) as (V & t & Et & Ag). rewrite Nat.add_0_r in Et. unfold ret_ty in Et.
  assert (Lf : length (map snd (fcs t)) = length (vcs (T u))) by (rewrite length_map, cs_len; symmetry; exact (agree_len _ _ Ag)).
  split; [|split].
  - intros k x E. rewrite (vt_' u x V (nth_error_In _ _ E)), (vt_ u V). unfold ret_ty. rewrite Et, Ret.
    pose proof (vty_nth _ _ _ E) as Ex. destruct (vs_nth _ _ _ E) as [L _].
    rewrite (nth_flat _ _ _ _ _ t k Et) by (rewrite Lf; exact L).
    destruct (nth_error (map snd (fcs t)) k) as [d|] eqn:Ed; [|apply nth_error_None in Ed; rewrite Lf in Ed; lia].
    exact (agree_pair _ _ k _ _ Ag Ex (or_intror Ed)).
  - rewrite vs_len. rewrite (vt_ u V). unfold ret_ty. rewrite Et. exact (agree_short _ _ Ag).
  - assert (Es : length (flat_map (fun t => map snd (fcs t)) (firstn i (ret_tys rett))) + length (vs u) = length (flat_map (fun t => map snd (fcs t)) (firstn (S i) (ret_tys rett)))).
    { assert (F : firstn (S i) (ret_tys rett) = firstn i (ret_tys rett) ++ [t]).
      { clear - Et. revert i Et. induction (ret_tys rett) as [|y l IH]; intros i E; [destruct i; discriminate E|]. destruct i; [injection E as ->; reflexivity|]. cbn [firstn app]. f_equal. exact (IH i E). }
      rewrite F, flat_map_app, length_app. cbn [flat_map]. rewrite app_nil_r, Lf, vs_len. reflexivity. }
    rewrite Es. apply IH. intros k w E. destruct (H (S k) w E) as (A & t' & B & C). split; [exact A|]. exists t'. split; [|exact C]. rewrite <- B. f_equal. lia. Qed.
Lemma arg_rel : forall (am:nat -> nat -> nat) n (cn:nat -> nat -> nat) ps as_, (forall p t i, In (p,t) ps -> i < length (vcs t) -> am n (cn p i) = p) -> length as_ = length ps -> forallb vok as_ = true ->
  forallb (fun ap => agree (T (fst ap)) (snd (snd ap))) (combine as_ ps) = true ->
  argrel vs am ti ti' n ps as_ (flat_map (fun pt => map (fun i => (cn (fst pt) i, nth i (vcs (snd pt)) TInt)) (seq 0 (length (vcs (snd pt))))) ps).
Proof. intros am n cn ps. induction ps as [|[p t] ps IH]; intros as_ Hn L V A; destruct as_ as [|a as_]; try discriminate L; [constructor|].
  cbn [forallb combine fst snd] in V, A. apply andb_prop in V as [V1 V2]. apply andb_prop in A as [A1 A2]. injection L as L.
  cbn [flat_map fst snd]. apply arg_cons; [| | |exact (IH as_ (fun q u i I => Hn q u i (or_intror I)) L V2 A2)].
  - rewrite length_map, length_seq, vs_len. symmetry. exact (agree_len _ _ A1).
  - rewrite vs_len, (vt_ a V1). exact (agree_short _ _ A1).
  - intros q x I. apply in_combine_nth in I as (i & Eq & Ex). apply nth_seq_map in Eq as [Li ->]. cbn [fst snd]. split; [exact (Hn p t i (or_introl eq_refl) Li)|].
    rewrite (vt_' a x V1 (nth_error_In _ _ Ex)), (vt_ a V1). apply (agree_pair _ _ i _ _ A1 (vty_nth _ _ _ Ex)). left. apply nth_error_nth', Li. Qed.

(* ---------- a variable is passed twice, or passed and moved, in the instance only where it is in the generic body ---------- *)
Lemma nodup_iff : forall l, nodup_b l = true <-> NoDup l.
Proof. induction l as [|x l IH]; [split; [constructor|reflexivity]|]. cbn [nodup_b]. rewrite andb_true_iff, IH, NoDup_cons_iff, negb_true_iff. split; intros [A B]; (split; [|exact B]).
  - intro I. apply smem_iff in I. congruence.
  - destruct (smem_ x l) eqn:E; [|reflexivity]. apply smem_iff in E. contradiction. Qed.
Abbreviation cnt := (count_occ Nat.eq_dec).
Lemma count_cnt : forall v l, count_ v l = cnt l v.
Proof. intros v l. unfold count_. induction l as [|x l IH]; [reflexivity|]. cbn [filter count_occ]. destruct (Nat.eq_dec x v) as [->|N0].
  - rewrite Nat.eqb_refl. cbn [length]. rewrite IH. reflexivity.
  - destruct (Nat.eqb_spec v x) as [E|_]; [congruence|exact IH]. Qed.
Lemma cnt_vs : forall v x, In x (vs v) -> forall as_, cnt (flat_map vs as_) x = cnt as_ v.
Proof. intros v x H as_. induction as_ as [|a as_ IH]; [reflexivity|]. cbn [flat_map]. rewrite count_occ_app, IH. cbn [count_occ]. destruct (Nat.eq_dec a v) as [->|N0].
  - rewrite (proj1 (NoDup_count_occ' Nat.eq_dec (vs v)) (vs_nodup v) x H). reflexivity.
  - rewrite (proj1 (count_occ_not_In Nat.eq_dec (vs a) x)); [reflexivity|]. intro J. apply N0. rewrite <- (vs_mv _ _ J). exact (vs_mv _ _ H). Qed.
Lemma cnt_filter : forall (A:Type) (f:A*nat -> bool) (l:list (A*nat)) x, cnt (map snd (filter f l)) x <= cnt (map snd l) x.
Proof. intros A f l x. induction l as [|[a y] l IH]; [apply le_n|]. cbn [filter map snd count_occ]. destruct (f (a,y)); cbn [map snd count_occ]; destruct (Nat.eq_dec y x); lia. Qed.
Lemma cnt_all : forall (A:Type) (f:A*nat -> bool) (l:list (A*nat)) x, (forall a, f (a,x) = true) -> cnt (map snd (filter f l)) x = cnt (map snd l) x.
Proof. intros A f l x H. induction l as [|[a y] l IH]; [reflexivity|]. cbn [filter map snd count_occ]. destruct (Nat.eq_dec y x) as [->|N0].
  - rewrite H. cbn [map snd count_occ]. destruct (Nat.eq_dec x x); [|congruence]. rewrite IH. reflexivity.
  - destruct (f (a,y)); cbn [map snd count_occ]; [destruct (Nat.eq_dec y x); [congruence|]|]; exact IH. Qed.
Lemma cnt_combine : forall (A:Type) (l:list A) m x, cnt (map snd (combine l m)) x <= cnt m x.
Proof. intros A l. induction l as [|a l IH]; intros m x; [cbn; lia|]. destruct m as [|y m]; [apply le_n|]. cbn [combine map snd count_occ]. specialize (IH m x). destruct (Nat.eq_dec y x); lia. Qed.
Lemma snd_combine : forall (A:Type) (l:list A) (m:list nat), length m = length l -> map snd (combine l m) = m.
Proof. intros A l. induction l as [|a l IH]; intros [|y m] E; try discriminate E; [reflexivity|]. cbn [combine map snd]. f_equal. apply IH. injection E as E. exact E. Qed.
Lemma dup_down : forall (F F':Rule.frame) (ps ps':list (nat*ty)) as_, typed ti rett F -> typed' ti' rett' F' -> length as_ = length ps ->
  forallb vok as_ = true -> (forall v, In v as_ -> std (T v) = true) ->
  nodup_b (map snd (filter (fun pa => isx F' (snd pa) && (Nat.ltb 1 (count_ (snd pa) (flat_map vs as_)) || moves_ty (vtype F' (snd pa)) (Some (snd (fst pa)))))
     (combine ps' (flat_map vs as_)))) = false ->
  nodup_b (map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) as_) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa)))))
     (combine ps as_))) = false.
Proof. intros F F' ps ps' as_ TF TF' L V S H. set (f' := fun pa => isx F' (snd pa) && _) in H. set (f := fun pa => isx F (snd pa) && _).
  destruct (nodup_b (map snd (filter f (combine ps as_)))) eqn:E; [|reflexivity]. exfalso. apply nodup_iff in E.
  assert (Z : NoDup (map snd (filter f' (combine ps' (flat_map vs as_))))); [|apply nodup_iff in Z; congruence].
  apply (NoDup_count_occ Nat.eq_dec). intro x. destruct (in_dec Nat.eq_dec x (map snd (filter f' (combine ps' (flat_map vs as_))))) as [I|I];
    [|rewrite (proj1 (count_occ_not_In Nat.eq_dec _ _) I); lia].
  apply in_map_iff in I as ([q y] & Ey & I). cbn [snd] in Ey. subst y. apply filter_In in I as [I Fx]. pose proof (in_combine_r _ _ _ _ I) as J.
  apply in_flat_map in J as (v & Iv & Ix). apply andb_prop in Fx as [Fx _]. cbn [snd] in Fx.
  assert (Vv : vok v = true) by (rewrite forallb_forall in V; exact (V v Iv)).
  unfold isx, vtype in Fx. rewrite (proj1 TF') in Fx. pose proof (vt_' v x Vv Ix) as Q. unfold vt' in Q. rewrite Q in Fx.
  pose proof (excl_down v x (S v Iv) Ix Fx) as Xv.
  assert (B : cnt (map snd (filter f' (combine ps' (flat_map vs as_)))) x <= cnt as_ v).
  { eapply Nat.le_trans; [apply cnt_filter|]. eapply Nat.le_trans; [apply cnt_combine|]. rewrite (cnt_vs v x Ix). apply le_n. }
  destruct (Nat.le_gt_cases (cnt as_ v) 1) as [C|C]; [lia|]. exfalso.
  pose proof (proj1 (NoDup_count_occ Nat.eq_dec _) E v) as D. rewrite cnt_all in D.
  - rewrite (snd_combine _ ps as_ L) in D. lia.
  - intro p. unfold f. cbn [snd]. apply andb_true_iff. split.
    + unfold isx, vtype. rewrite (proj1 TF), (Tv v Vv). exact Xv.
    + apply orb_true_iff. left. apply Nat.ltb_lt. rewrite count_cnt. exact C. Qed.

(* ====================== each statement and what is written for it ====================== *)
Lemma flat_nodup : forall d, NoDup d -> NoDup (flat_map vs d).
Proof. intros d. induction d as [|v d IH]; intro H; [constructor|]. apply NoDup_cons_iff in H as [A B]. cbn [flat_map]. apply NoDup_app; [apply vs_nodup|exact (IH B)|].
  intros x I J. apply in_flat_map in J as (w & Iw & J). apply A. rewrite <- (vs_mv _ _ I), (vs_mv _ _ J). exact Iw. Qed.
Lemma in_enum : forall us k u, In (k,u) (enum us) <-> nth_error us k = Some u.
Proof. intros us k u. unfold enum. rewrite in_combine_nth. split.
  - intros (i & A & B). rewrite nth_error_seq in A. destruct (Nat.ltb i (length us)); [|discriminate A]. injection A as <-. exact B.
  - intro H. exists k. split; [|exact H]. rewrite nth_error_seq. assert (L : k < length us) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L. reflexivity. Qed.
Lemma plain_flat : forall v, dat v = None -> isp (T v) = false \/ exists l, par (T v) = Some (ARefs l).
Proof. intros v H. unfold dat, isp in *. destruct (par (T v)) as [[l|c]|]; [right; eauto|discriminate H|left; reflexivity]. Qed.
Theorem leaf_rel : forall (am:nat -> nat -> nat) nev n k0 s, simp s -> leaf_ok s = true ->
  (forall d f a, s = SCall d f a -> head_ok f /\ am n = i_cm N f) ->
  xst vs am no_ins nev OB OB P P' ti ti' rett rett' n k0 s (ins s) \/ xdata vs s (ins s).
Proof.
  intros am nev n k0 s Sm L Hc. destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v c|v k r|m p|a b|a|a|us|d f a|r q|r q w|v k r q|w|v t|xl xb|xe]; try destruct Sm; cbn [leaf_ok] in L.
  - left. apply X_obj, L.
  - left. apply X_set, pok_singp, L.
  - left. apply X_read, pok_singp, L.
  - left. apply andb_prop in L as [A B]. apply X_ref; [apply single_plain, (nonop_spec _ A)|apply pok_singp, B].
  - left. apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. apply X_copy.
    + rewrite !vs_len. symmetry. exact (agree_len _ _ C).
    + rewrite vs_len, (vt_ v A), (vt_ w B), <- (agree_len _ _ C). exact (agree_short _ _ C).
    + intros x y I. apply in_combine_nth in I as (i & X & Y). rewrite (vt_ v A), (vt_ w B), (vt_' v x A (nth_error_In _ _ X)), (vt_' w y B (nth_error_In _ _ Y)).
      apply (agree_pair _ _ i _ _ C (vty_nth _ _ _ Y)). left. exact (vty_nth _ _ _ X).
  - apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. destruct (place_ty ti p) as [t|] eqn:Pt; [|discriminate C]. cbn [ins]. destruct (dat v) as [c|] eqn:D.
    + right. eapply XD_load; [exact (pok_singp _ B)| |right; reflexivity|reflexivity]. unfold single, rn, vs. unfold vcs. unfold dat in D. destruct (par (T v)) as [[l|c']|]; try discriminate D. reflexivity.
    + left. apply X_load.
      * rewrite length_map, cs_len, vs_len. reflexivity.
      * exact (pok_singp _ B).
      * rewrite Pt, (vt_ v A). destruct (isp (T v)) eqn:Q; [left; apply agree_nodecay; auto|right]. rewrite vs_len, (vcs_plain _ Q), (fcs_plain _ Q). split; [apply le_n|]. intros s [<-|[]]. reflexivity.
      * destruct (isp (T v) && i_lw N p) eqn:Q; [|left; reflexivity]. right. exists AR. split; [reflexivity|]. right. split; [reflexivity|]. apply andb_prop in Q as [Q _].
        rewrite Pt, (vt_ v A). apply agree_nodecay; auto.
      * intros x s I. apply in_combine_nth in I as (i & X & Y). rewrite nth_error_map in Y. destruct (nth_error (fcs (T v)) i) as [cc|] eqn:Ec; [|discriminate Y]. injection Y as <-.
        assert (Cv : nth_error (vcs (T v)) i = Some (snd cc)).
        { destruct (plain_flat v D) as [Q|[l Q]]; [rewrite (vcs_plain _ Q); rewrite (fcs_plain _ Q) in Ec; destruct i as [|i]; [injection Ec as <-; reflexivity|destruct i; discriminate Ec]|].
          unfold vcs, fcs in *. rewrite Q in *. rewrite nth_error_map, Ec. reflexivity. }
        assert (Ev : vty x = snd cc) by (pose proof (vty_nth _ _ _ X) as Z; congruence).
        destruct (agree_cases _ _ C) as (_ & [[Q Et]|[Q [R Sb]]]).
        -- subst t. rewrite (cell_ty p (T v) i cc B Pt Ec), Pt, (vt_ v A), (vt_' v x A (nth_error_In _ _ X)), Ev.
           split; [exact (agree_pair _ _ i _ _ C Cv (or_introl Cv))|]. pose proof (excl_down v x) as Z. rewrite Ev in Z. apply Z; [|exact (nth_error_In _ _ X)].
           exact (proj1 (agree_cases _ _ C)).
        -- rewrite (fcs_plain _ R) in Ec. destruct i as [|i]; [|destruct i; discriminate Ec]. injection Ec as <-.
           assert (Ep : place_ty ti' (ext (rpl vs p) []) = Some (tau1 t)) by (rewrite ext_nil, (place_tau _ _ B Pt), (tau_plain _ Q); reflexivity).
           cbn [fst snd] in *. rewrite Ep, Pt, (vt_ v A), (vt_' v x A (nth_error_In _ _ X)), Ev. split; [exact (pair_plain _ _ Q R Sb)|]. destruct t; auto.
  - apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. destruct (place_ty ti p) as [t|] eqn:Pt; [|discriminate C]. cbn [ins]. destruct (dat w) as [c|] eqn:D.
    + right. apply XD_store; [exact (pok_singp _ B)|right; reflexivity].
    + left. apply X_store.
      * rewrite length_map, cs_len, vs_len. reflexivity.
      * exact (pok_singp _ B).
      * rewrite Pt, (vt_ w A). destruct (isp (T w)) eqn:Q; [left; apply agree_nodecay; auto|right]. rewrite vs_len, (vcs_plain _ Q). split; [apply le_n|reflexivity].
      * destruct (isp (T w) && i_sw N p); [right; exists AW; auto|left; reflexivity].
      * intros x s I. apply in_combine_nth in I as (i & X & Y). rewrite nth_error_map in Y. destruct (nth_error (fcs (T w)) i) as [cc|] eqn:Ec; [|discriminate Y]. injection Y as <-.
        rewrite Pt, (vt_ w A), (vt_' w x A (nth_error_In _ _ X)).
        destruct (agree_cases _ _ C) as (_ & [[Q Et]|[Q [R Sb]]]).
        -- subst t. rewrite (cell_ty p (T w) i cc B Pt Ec). apply (agree_pair _ _ i _ _ C (vty_nth _ _ _ X)). right. rewrite nth_error_map, Ec. reflexivity.
        -- pose proof (vty_nth _ _ _ X) as Ex. rewrite (fcs_plain _ Q) in Ec. rewrite (vcs_plain _ Q) in Ex. destruct i as [|i]; [|destruct i; discriminate Ec]. injection Ec as <-. injection Ex as <-.
           cbn [fst]. rewrite ext_nil, (place_tau _ _ B Pt), (tau_plain _ R). exact (pair_plain _ _ Q R Sb).
  - left. destruct (nonop_spec _ L) as [A Q]. apply X_gst; [apply single_plain, Q|].
    rewrite (vt_ w A), (vt_' w (rn vs w) A (rn_in vs vs_ne w)), rn_enc, vty_enc, (vcs_plain _ Q). cbn [nth].
    split; [|split; [|auto]]; destruct (T w) as [| |[] ?]; cbn; auto.
  - left. apply X_gld, single_plain, (nonop_spec _ L).
  - left. apply X_lit, single_plain, (nonop_spec _ L).
  - left. apply andb_prop in L as [A B]. apply X_unm; apply single_plain; [apply (nonop_spec _ A)|apply (nonop_spec _ B)].
  - left. apply X_raw, single_plain, (nonop_spec _ L).
  - left. apply andb_prop in L as [A B]. apply X_mng; apply single_plain; [apply (nonop_spec _ A)|apply (nonop_spec _ B)].
  - left. apply X_acc, pok_singp, L.
  - left. cbn [ins]. pose proof (ret_rel us 0) as R. apply X_ret. apply R. intros k u E. rewrite forallb_forall in L. specialize (L (k,u) (proj2 (in_enum us k u) E)). cbn [fst snd] in L.
    apply andb_prop in L as [A B]. split; [exact A|]. cbn [Nat.add]. destruct (ret_ty rett k) as [t|]; [exists t; auto|discriminate B].
  - left. apply andb_prop in L as [L C]. apply andb_prop in L as [L B]. apply andb_prop in L as [Nd A]. destruct (Hc d f a eq_refl) as [Hf Ha].
    destruct (find_fn P f) as [h|] eqn:Eh; [|discriminate C]. apply andb_prop in C as [Ln Ag]. apply Nat.eqb_eq in Ln.
    destruct (Hf h Eh) as (h' & cn & Eh' & Ep & Hn & Rt & Fu). cbn [ins]. eapply X_call; [reflexivity|exact Eh|exact Eh'| | | | | | | |].
    + rewrite Ep. apply arg_rel; [rewrite Ha; exact Hn|exact Ln|exact B|exact Ag].
    + exact Ln.
    + apply flat_nodup, nodup_iff, Nd.
    + intros v x Iv Ix. assert (Vv : vok v = true) by (rewrite forallb_forall in A; exact (A v Iv)). rewrite (vt_ v Vv), (vt_' v x Vv Ix). intro Z.
      destruct (vty_in v x Ix) as (i & _ & E). destruct (isp (T v)) eqn:Q.
      * pose proof (Tstd v Vv) as S. unfold isp in Q. destruct (T v) as [| |k s]; try discriminate Q. unfold par in Q. unfold std in S. destruct (i_arg N s); [|discriminate Q].
        destruct k; try reflexivity. destruct (i_cp N s); discriminate S.
      * rewrite (vcs_plain _ Q) in E. destruct i as [|i]; [|destruct i; discriminate E]. injection E as E. rewrite <- E in Z. pose proof (Tstd v Vv) as S. destruct (T v) as [|s|k s]; [discriminate Z|discriminate S|destruct k; exact Z].
    + rewrite Ha. exact Rt.
    + exact Fu.
    + intros F F' TF TF' Z. apply (dup_down F F' (params h) (params h') a TF TF' Ln B); [|exact Z].
      intros v Iv. apply In_nth_error in Iv as (i & Ei). assert (Li : i < length (params h)) by (rewrite <- Ln; apply nth_error_Some; congruence).
      destruct (nth_error (params h) i) as [pt|] eqn:Ept; [|apply nth_error_None in Ept; lia]. rewrite forallb_forall in Ag.
      exact (proj1 (agree_cases _ _ (Ag (v,pt) (proj2 (in_combine_nth _ _ _ _ _ _) (ex_intro _ i (conj Ei Ept)))))).
    + intros; exact I.
  - left. apply X_rset, single_plain, (nonop_spec _ L).
  - apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. cbn [ins]. destruct (dat w) as [c|] eqn:D.
    + right. apply XD_put, single_plain, (nonop_spec _ A).
    + left. apply X_rput; [apply single_plain, (nonop_spec _ A)|rewrite length_map, cs_len, vs_len; reflexivity|].
      intros x I. rewrite (vt_ w B), (vt_' w x B I). exact (excl_down w x C I).
  - apply andb_prop in L as [A B]. cbn [ins]. destruct (dat v) as [c|] eqn:D.
    + right. apply XD_take; [apply single_plain, (nonop_spec _ A)|]. unfold single, rn, vs, vcs. unfold dat in D. destruct (par (T v)) as [[l|c']|]; try discriminate D. reflexivity.
    + left. apply X_rtake; [apply single_plain, (nonop_spec _ A)|rewrite length_map, cs_len, vs_len; reflexivity].
  - left. cbn [ins]. destruct (obj w) eqn:Ow; [apply X_kill_o|]. apply X_kill; [unfold OB; rewrite Ow; discriminate|]. intros x I. unfold OB. rewrite (vs_obj w x I). discriminate.
  - left. apply X_exit.
Qed.

(* ====================== what the group of a statement mentions, defines and empties ====================== *)
(** the names of [B] are the constituents of the names of [A] *)
Definition rel (A B:list nat) : Prop := forall v x, obj v = false -> In x (vs v) -> (In x B <-> In v A).
Lemma rel_nil : rel [] []. Proof. intros v x _ _. split; intros []. Qed.
Lemma rel_app : forall A B A' B', rel A B -> rel A' B' -> rel (A ++ A') (B ++ B').
Proof. intros A B A' B' H H' v x Ob I. rewrite !in_app_iff, (H v x Ob I), (H' v x Ob I). reflexivity. Qed.
Lemma rel_vs : forall u, rel [u] (vs u).
Proof. intros u v x _ I. split; [intro J; left; rewrite <- (vs_mv _ _ I); symmetry; exact (vs_mv _ _ J)|intros [->|[]]; exact I]. Qed.
Lemma rel_flat : forall us, rel us (flat_map vs us).
Proof. induction us as [|u us IH]; [exact rel_nil|]. change (u :: us) with ([u] ++ us). cbn [app flat_map]. apply (rel_app [u] (vs u)); [apply rel_vs|exact IH]. Qed.
Lemma rel_rn : forall u, single vs u -> rel [u] [rn vs u].
Proof. intros u S. unfold single in S. rewrite <- S. apply rel_vs. Qed.
Lemma rel_place : forall p, singp vs p -> rel (pl_vars p) (pl_vars (rpl vs p)).
Proof. induction p as [o q|v q|c IH q]; cbn; intro S; [exact rel_nil|exact (rel_rn v S)|exact (IH S)]. Qed.
Lemma ext_vars : forall p q, pl_vars (ext p q) = pl_vars p. Proof. intros [o r|v r|c r] q; reflexivity. Qed.
Lemma rel_same : forall A B B', rel A B -> (forall x, In x B' <-> In x B) -> rel A B'.
Proof. intros A B B' H E v x Ob I. rewrite E. exact (H v x Ob I). Qed.
Lemma rel_obj : forall o, obj o = true -> rel [o] [o].
Proof. intros o Oo v x Ob I. split; intros [<-|[]]; exfalso; [rewrite (vs_obj v o I) in Oo; discriminate Oo|congruence]. Qed.
Lemma combine_fst : forall (C:Type) w (m:list C) x, length m = length (vs w) -> ((exists c, In (x,c) (combine (vs w) m)) <-> In x (vs w)).
Proof. intros C w m x L. split; [intros (c & I); exact (in_combine_l _ _ _ _ I)|]. intro I. apply In_nth_error in I as (i & E).
  destruct (nth_error m i) as [c|] eqn:F; [exists c; apply in_combine_nth; exists i; auto|]. apply nth_error_None in F. assert (i < length (vs w)) by (apply nth_error_Some; congruence). lia. Qed.
(** a group with one statement for each constituent of [w]: it names the constituents, and [B] in each *)
Lemma group_names : forall (C:Type) (h:nat*C -> list nat) w (m:list C) (B:list nat) x, length m = length (vs w) ->
  (forall y c, In x (h (y,c)) <-> x = y \/ In x B) -> (In x (flat_map h (combine (vs w) m)) <-> In x (vs w ++ B)).
Proof. intros C h w m B x L H. rewrite in_flat_map, in_app_iff. split.
  - intros ([y c] & I & J). apply H in J as [->|J]; [left; exact (in_combine_l _ _ _ _ I)|right; exact J].
  - intros [I|I].
    + apply (combine_fst C w m x L) in I as (c & I). exists (x,c). split; [exact I|]. apply H. left. reflexivity.
    + destruct (vs w) as [|y l] eqn:E; [destruct (vs_ne w E)|]. destruct m as [|c m]; [discriminate L|]. exists (y,c). split; [left; reflexivity|]. apply H. right. exact I. Qed.
Lemma group_only : forall (C:Type) (h:nat*C -> list nat) w (m:list C) (B:list nat) x, length m = length (vs w) ->
  (forall y c, In x (h (y,c)) <-> In x B) -> (In x (flat_map h (combine (vs w) m)) <-> In x B).
Proof. intros C h w m B x L H. rewrite in_flat_map. split; [intros ([y c] & I & J); exact (proj1 (H y c) J)|].
  intro I. destruct (vs w) as [|y l] eqn:E; [destruct (vs_ne w E)|]. destruct m as [|c m]; [discriminate L|]. exists (y,c). split; [left; reflexivity|]. apply H, I. Qed.
Lemma flat_map_map : forall (A B C:Type) (f:B -> list C) (g:A -> B) l, flat_map f (map g l) = flat_map (fun a => f (g a)) l.
Proof. intros A B C f g l. induction l as [|a l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.
Lemma in_nilf : forall (A:Type) (l:list A) (x:nat), In x (flat_map (fun _ => []) l) <-> In x [].
Proof. intros A l x. induction l as [|a l IH]; [reflexivity|exact IH]. Qed.

Theorem defs_rel : forall s, simp s -> leaf_ok s = true -> rel (st_defs s) (flat_map st_defs (ins s)).
Proof.
  intros s Sm L. destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v c|v k r|m p|a b|a|a|us|d f a|r q|r q w|v k r q|w|v t|xl xb|xe]; try destruct Sm; cbn [leaf_ok] in L; try exact rel_nil.
  - apply andb_prop in L as [A _]. exact (rel_rn v (single_plain v (proj2 (nonop_spec _ A)))).
  - apply andb_prop in L as [_ C]. cbn [ins]. rewrite flat_map_map. eapply rel_same; [exact (rel_vs v)|]. intro x.
    rewrite (group_names _ _ v _ [] x); [rewrite app_nil_r; tauto|rewrite !vs_len; exact (agree_len _ _ C)|]. intros y c. cbn. intuition.
  - cbn [ins]. destruct (dat v) as [c|] eqn:D.
    + cbn [flat_map st_defs app]. apply rel_rn. unfold single, rn, vs, vcs. unfold dat in D. destruct (par (T v)) as [[l|c']|]; try discriminate D. reflexivity.
    + rewrite flat_map_app, flat_map_map. eapply rel_same; [exact (rel_vs v)|]. intro x. rewrite in_app_iff.
      assert (Z : In x (flat_map st_defs (if isp (T v) && i_lw N p then [SAcc AR (rpl vs p)] else [])) <-> False) by (destruct (isp (T v) && i_lw N p); cbn; tauto). rewrite Z.
      rewrite (group_names _ _ v _ [] x); [rewrite app_nil_r; tauto|rewrite length_map, cs_len, vs_len; reflexivity|]. intros y c. cbn. intuition.
  - cbn [ins]. destruct (dat w); [exact rel_nil|]. rewrite flat_map_app, flat_map_map. eapply rel_same; [exact rel_nil|]. intro x. cbn [st_defs]. rewrite in_app_iff, in_nilf.
    destruct (isp (T w) && i_sw N p); cbn; tauto.
  - exact (rel_rn v (single_plain v (proj2 (nonop_spec _ L)))).
  - exact (rel_rn v (single_plain v (proj2 (nonop_spec _ L)))).
  - apply andb_prop in L as [A _]. exact (rel_rn v (single_plain v (proj2 (nonop_spec _ A)))).
  - exact (rel_rn v (single_plain v (proj2 (nonop_spec _ L)))).
  - apply andb_prop in L as [A _]. exact (rel_rn v (single_plain v (proj2 (nonop_spec _ A)))).
  - cbn [ins flat_map st_defs]. rewrite app_nil_r. apply rel_flat.
  - cbn [ins]. destruct (dat w); [exact rel_nil|]. rewrite flat_map_map. eapply rel_same; [exact rel_nil|]. intro x. cbn [st_defs]. apply in_nilf.
  - cbn [ins]. destruct (dat v) as [c|] eqn:D.
    + cbn [flat_map st_defs app]. apply rel_rn. unfold single, rn, vs, vcs. unfold dat in D. destruct (par (T v)) as [[l|c']|]; try discriminate D. reflexivity.
    + rewrite flat_map_map. eapply rel_same; [exact (rel_vs v)|]. intro x.
      rewrite (group_names _ _ v _ [] x); [rewrite app_nil_r; tauto|rewrite length_map, cs_len, vs_len; reflexivity|]. intros y c. cbn. intuition.
  - cbn [ins]. destruct (obj w); [exact rel_nil|]. rewrite flat_map_map. eapply rel_same; [exact rel_nil|]. intro x. cbn [st_defs]. apply in_nilf.
Qed.
(** the variable of which the group does not speak: a datum stored *)
Definition unsaid (s:stmt) : list nat := match s with SStore _ w | SRPut _ _ w => match dat w with Some _ => [w] | None => [] end | _ => [] end.
Theorem uses_rel : forall s, simp s -> leaf_ok s = true -> exists A, rel A (flat_map st_uses (ins s)) /\ (forall v, In v (st_uses s) <-> In v (unsaid s) \/ In v A).
Proof.
  intros s Sm L. destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v c|v k r|m p|a b|a|a|us|d f a|r q|r q w|v k r q|w|v t|xl xb|xe]; try destruct Sm; cbn [leaf_ok] in L; cbn [unsaid];
    try (exists []; split; [exact rel_nil|intro z; cbn; tauto]).
  - exists (pl_vars p). split; [cbn [ins flat_map st_uses]; rewrite app_nil_r; exact (rel_place p (pok_singp _ L))|intro z; cbn; tauto].
  - exists (pl_vars p). split; [cbn [ins flat_map st_uses]; rewrite app_nil_r; exact (rel_place p (pok_singp _ L))|intro z; cbn; tauto].
  - apply andb_prop in L as [_ L]. exists (pl_vars p). split; [cbn [ins flat_map st_uses]; rewrite app_nil_r; exact (rel_place p (pok_singp _ L))|intro z; cbn; tauto].
  - apply andb_prop in L as [_ C]. exists [w]. split; [|intro z; cbn; tauto]. cbn [ins]. rewrite flat_map_map. eapply rel_same; [exact (rel_vs w)|]. intro x.
    cbn [st_uses]. rewrite in_flat_map. split; [intros ([y c] & I & [<-|[]]); exact (in_combine_r _ _ _ _ I)|]. intro I. apply In_nth_error in I as (i & E).
    destruct (nth_error (vs v) i) as [y|] eqn:Ey; [exists (y,x); split; [apply in_combine_nth; exists i; auto|left; reflexivity]|].
    apply nth_error_None in Ey. assert (i < length (vs w)) by (apply nth_error_Some; congruence). rewrite !vs_len in *. pose proof (agree_len _ _ C). lia.
  - apply andb_prop in L as [L _]. apply andb_prop in L as [_ L]. exists (pl_vars p). split; [|intro z; cbn; tauto]. cbn [ins]. pose proof (rel_place p (pok_singp _ L)) as R. destruct (dat v).
    + cbn [flat_map st_uses app]. rewrite app_nil_r. exact R.
    + rewrite flat_map_app, flat_map_map. eapply rel_same; [exact R|]. intro x. rewrite in_app_iff. cbn [st_uses].
      rewrite (group_only _ (fun ab => pl_vars (ext (rpl vs p) (snd ab))) v _ (pl_vars (rpl vs p)) x); [|rewrite length_map, cs_len, vs_len; reflexivity|intros y c; cbn [snd]; rewrite ext_vars; reflexivity].
      destruct (isp (T v) && i_lw N p); cbn [flat_map st_uses app]; rewrite ?app_nil_r; cbn; tauto.
  - apply andb_prop in L as [L _]. apply andb_prop in L as [_ L]. pose proof (rel_place p (pok_singp _ L)) as R. cbn [ins]. destruct (dat w).
    + exists (pl_vars p). split; [cbn [flat_map st_uses]; rewrite app_nil_r; exact R|intro z; cbn; tauto].
    + exists (w :: pl_vars p). split; [|intro z; cbn; tauto]. rewrite flat_map_app, flat_map_map. eapply rel_same; [exact (rel_app [w] _ _ _ (rel_vs w) R)|]. intro x. rewrite in_app_iff. cbn [st_uses].
      rewrite (group_names _ (fun ab => fst ab :: pl_vars (ext (rpl vs p) (snd ab))) w _ (pl_vars (rpl vs p)) x);
        [|rewrite length_map, cs_len, vs_len; reflexivity|intros y c; cbn [fst snd]; rewrite ext_vars; cbn; intuition].
      rewrite in_app_iff. destruct (isp (T w) && i_sw N p); cbn [flat_map st_uses app]; rewrite ?app_nil_r; cbn; tauto.
  - exists [w]. split; [exact (rel_rn w (single_plain w (proj2 (nonop_spec _ L))))|intro z; cbn; tauto].
  - apply andb_prop in L as [_ A]. exists [u]. split; [exact (rel_rn u (single_plain u (proj2 (nonop_spec _ A))))|intro z; cbn; tauto].
  - apply andb_prop in L as [_ A]. exists [r]. split; [exact (rel_rn r (single_plain r (proj2 (nonop_spec _ A))))|intro z; cbn; tauto].
  - exists (pl_vars p). split; [cbn [ins flat_map st_uses]; rewrite app_nil_r; exact (rel_place p (pok_singp _ L))|intro z; cbn; tauto].
  - exists us. split; [cbn [ins flat_map st_uses]; rewrite app_nil_r; apply rel_flat|intro z; cbn; tauto].
  - exists a. split; [cbn [ins flat_map st_uses]; rewrite app_nil_r; apply rel_flat|intro z; cbn; tauto].
  - exists [r]. split; [exact (rel_rn r (single_plain r (proj2 (nonop_spec _ L))))|intro z; cbn; tauto].
  - apply andb_prop in L as [L _]. apply andb_prop in L as [A _]. pose proof (rel_rn r (single_plain r (proj2 (nonop_spec _ A)))) as R. cbn [ins]. destruct (dat w).
    + exists [r]. split; [exact R|intro z; cbn; tauto].
    + exists [w; r]. split; [|intro z; cbn; tauto]. rewrite flat_map_map. eapply rel_same; [exact (rel_app [w] _ [r] _ (rel_vs w) R)|]. intro x.
      apply (group_names _ _ w _ [rn vs r] x); [rewrite length_map, cs_len, vs_len; reflexivity|]. intros y c. cbn. intuition.
  - apply andb_prop in L as [A _]. pose proof (rel_rn r (single_plain r (proj2 (nonop_spec _ A)))) as R. exists [r]. split; [|intro z; cbn; tauto]. cbn [ins]. destruct (dat v).
    + exact R.
    + rewrite flat_map_map. eapply rel_same; [exact R|]. intro x. apply (group_only _ _ v _ [rn vs r] x); [rewrite length_map, cs_len, vs_len; reflexivity|]. intros y c. reflexivity.
  - exists [w]. split; [|intro z; cbn; tauto]. cbn [ins]. destruct (obj w) eqn:Ow; [exact (rel_obj w Ow)|]. rewrite flat_map_map. eapply rel_same; [exact (rel_vs w)|]. intro x. rewrite in_flat_map. cbn. split; [intros (y & I & [<-|[]]); exact I|eauto].
Qed.

(* ---------- transfers ---------- *)
Lemma moves_excl : forall a b, moves_ty a b = true -> excl_ty a = true.
Proof. intros a b H. unfold moves_ty in H. apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. exact H. Qed.
Lemma existsb2_in : forall (A B:Type) (f:A -> B -> bool) l l', existsb2 f l l' = true <-> exists a b, In (a,b) (combine l l') /\ f a b = true.
Proof. intros A B f l. induction l as [|a l IH]; intros l'; [split; [discriminate|intros (? & ? & [] & _)]|]. destruct l' as [|b l']; [split; [discriminate|intros (? & ? & [] & _)]|].
  cbn [existsb2 combine]. rewrite orb_true_iff, IH. split.
  - intros [H|(x & y & I & H)]; [exists a, b|exists x, y]; (split; [|exact H]); [left; reflexivity|right; exact I].
  - intros (x & y & [E|I] & H); [injection E as -> ->; left; exact H|right; eauto]. Qed.
Lemma combine_swap : forall (A B:Type) (l:list A) (m:list B) a b, In (a,b) (combine l m) <-> In (b,a) (combine m l).
Proof. intros. rewrite !in_combine_nth. split; intros (i & X & Y); exists i; auto. Qed.
Lemma arg_pairs : forall am n ps as_ ps', argrel vs am ti ti' n ps as_ ps' -> forall q x, In (q,x) (combine ps' (flat_map vs as_)) ->
  exists pt a, In (pt,a) (combine ps as_) /\ In x (vs a) /\ pair_ok (vt' ti' x) (Some (snd q)) (vt ti a) (Some (snd pt)).
Proof. intros am n ps as_ ps' H. induction H as [|p t a ps as_ pvs ps' Ln Nd Q H IH]; intros q x I; [destruct I|].
  cbn [flat_map] in I. rewrite combine_app in I by exact Ln. apply in_app_iff in I as [I|I].
  - exists (p,t), a. split; [left; reflexivity|]. split; [exact (in_combine_r _ _ _ _ I)|]. exact (proj2 (Q q x I)).
  - destruct (IH q x I) as (pt & b & A & B & C). exists pt, b. split; [right; exact A|]. auto. Qed.
Lemma ret_pairs : forall us i j, retrel vs ti ti' rett rett' i j us -> forall k x, nth_error (flat_map vs us) k = Some x ->
  exists k0 u, nth_error us k0 = Some u /\ In x (vs u) /\ pair_ok (vt' ti' x) (ret_ty rett' (j+k)) (vt ti u) (ret_ty rett (i+k0)).
Proof. induction us as [|u us IH]; intros i j H k x E; [destruct k; discriminate E|]. cbn [retrel] in H. destruct H as (Q & _ & H). cbn [flat_map] in E.
  destruct (Nat.lt_ge_cases k (length (vs u))) as [L|L].
  - rewrite nth_error_app1 in E by exact L. exists 0, u. split; [reflexivity|]. split; [exact (nth_error_In _ _ E)|]. rewrite Nat.add_0_r. exact (Q k x E).
  - rewrite nth_error_app2 in E by exact L. destruct (IH _ _ H _ _ E) as (k0 & w & A & B & C). exists (S k0), w. split; [exact A|]. split; [exact B|].
    replace (j + length (vs u) + (k - length (vs u))) with (j + k) in C by lia. replace (S i + k0) with (i + S k0) in C by lia. exact C. Qed.

Variable F0 : Rule.frame.
Hypothesis TF0 : typed ti rett F0.
Lemma tr_F : forall F s v, typed ti rett F -> transfers P F s v = transfers P F0 s v.
Proof. intros F s v [A B]. destruct TF0 as [A0 B0]. unfold transfers, isx, vtype. rewrite A, B, A0, B0. reflexivity. Qed.
Definition heads (s:stmt) : Prop := forall f, In f (st_calls s) -> head_ok f.

Lemma transfers_down : forall F F' s v x m, typed ti rett F -> typed' ti' rett' F' -> simp s -> leaf_ok s = true -> heads s -> In x (vs v) ->
  In m (ins s) -> transfers P' F' m x = true -> transfers P F s v = true.
Proof.
  intros F F' s v x m TF TF' Sm L Hd Ix Im H.
  assert (V : forall u, vtype F u = vt ti u) by (intro u; unfold vtype, vt; rewrite (proj1 TF); reflexivity).
  assert (V' : forall u, vtype F' u = vt' ti' u) by (intro u; unfold vtype, vt'; rewrite (proj1 TF'); reflexivity).
  destruct s as [u t|p|p|u k p|u w|u p|p w|w|u|u|u w|u c|u k r|m0 p|a b|a|a|us|d f a|r q|r q w|u k r q|w|u t|xl xb|xe]; try destruct Sm; cbn [ins] in Im; cbn [leaf_ok] in L;
    try (destruct Im as [<-|[]]; unfold transfers in H; cbn in H; rewrite ?andb_false_r in H; discriminate H).
  - (* a copy *)
    apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. apply in_map_iff in Im as ([y z] & <- & I). cbn [fst snd] in H.
    unfold transfers in H |- *. apply andb_prop in H as [_ H]. apply andb_prop in H as [H M]. apply andb_prop in H as [E Ne]. apply Nat.eqb_eq in E. subst z.
    apply in_combine_nth in I as (i & Ey & Ez). assert (w = v) as -> by (rewrite <- (vs_mv _ _ (nth_error_In _ _ Ez)); exact (vs_mv _ _ Ix)).
    assert (Pk : pair_ok (vt' ti' x) (vt' ti' y) (vt ti v) (vt ti u)).
    { rewrite (vt_ v B), (vt_ u A), (vt_' v x B Ix), (vt_' u y A (nth_error_In _ _ Ey)). apply (agree_pair _ _ i _ _ C (vty_nth _ _ _ Ez)). left. exact (vty_nth _ _ _ Ey). }
    rewrite !V' in M. pose proof (proj1 Pk M) as M'. unfold isx. rewrite !V, (moves_excl _ _ M'), Nat.eqb_refl, M'. rewrite andb_true_r. cbn [andb].
    destruct (Nat.eqb_spec u v) as [->|]; [|reflexivity]. rewrite Ey in Ez. injection Ez as ->. rewrite Nat.eqb_refl in Ne. discriminate Ne.
  - (* a load *)
    exfalso. destruct (dat u); [destruct Im as [<-|[<-|[]]]; unfold transfers in H; rewrite andb_false_r in H; discriminate H|]. apply in_app_iff in Im as [Im|Im].
    + destruct (isp (T u) && i_lw N p); [destruct Im as [<-|[]]|destruct Im]. unfold transfers in H. rewrite andb_false_r in H. discriminate H.
    + apply in_map_iff in Im as (z & <- & _). unfold transfers in H. rewrite andb_false_r in H. discriminate H.
  - (* a store *)
    destruct (dat w) eqn:D; [destruct Im as [<-|[]]; unfold transfers in H; rewrite andb_false_r in H; discriminate H|]. apply in_app_iff in Im as [Im|Im].
    2:{ destruct (isp (T w) && i_sw N p); [destruct Im as [<-|[]]|destruct Im]. unfold transfers in H. rewrite andb_false_r in H. discriminate H. }
    pose proof L as L0. apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. destruct (place_ty ti p) as [t|] eqn:Pt; [|discriminate C].
    apply in_map_iff in Im as ([y z] & <- & I). cbn [fst snd] in H. unfold transfers in H |- *. apply andb_prop in H as [_ H]. apply andb_prop in H as [E M]. apply Nat.eqb_eq in E. subst y.
    apply in_combine_nth in I as (i & Ey & Ez). assert (w = v) as -> by (rewrite <- (vs_mv _ _ (nth_error_In _ _ Ey)); exact (vs_mv _ _ Ix)).
    rewrite nth_error_map in Ez. destruct (nth_error (fcs (T v)) i) as [cc|] eqn:Ec; [|discriminate Ez]. injection Ez as <-.
    assert (M' : moves_ty (Some (T v)) (Some t) = true).
    { rewrite V', (vt_' v x A Ix), (proj1 TF') in M. destruct (agree_cases _ _ C) as (_ & [[Q Et]|[Q [R Sb]]]).
      - subst t. rewrite (cell_ty p (T v) i cc B Pt Ec) in M. refine (proj1 (agree_pair _ _ i _ _ C (vty_nth _ _ _ Ey) _) M). right. rewrite nth_error_map, Ec. reflexivity.
      - pose proof (vty_nth _ _ _ Ey) as Ex. rewrite (fcs_plain _ Q) in Ec. rewrite (vcs_plain _ Q) in Ex. destruct i as [|i]; [|destruct i; discriminate Ec]. injection Ec as <-. injection Ex as Ex. rewrite <- Ex in M.
        cbn [fst] in M. rewrite ext_nil, (place_tau _ _ B Pt), (tau_plain _ R) in M. exact (proj1 (pair_plain _ _ Q R Sb) M). }
    unfold isx. rewrite V, (vt_ v A), (proj1 TF), Pt, Nat.eqb_refl, M', (moves_excl _ _ M'). reflexivity.
  - (* a return *)
    destruct Im as [<-|[]]. unfold transfers in H |- *. apply andb_prop in H as [_ H]. apply existsb_exists in H as ([k y] & I & H). cbn [fst snd] in H. apply andb_prop in H as [E M]. apply Nat.eqb_eq in E. subst y.
    apply in_enum in I. assert (R : retrel vs ti ti' rett rett' 0 0 us).
    { refine (ret_rel us 0 _). intros k0 u0 E. rewrite forallb_forall in L. specialize (L (k0,u0) (proj2 (in_enum us k0 u0) E)). cbn [fst snd] in L.
      apply andb_prop in L as [A B]. split; [exact A|]. cbn [Nat.add]. destruct (ret_ty rett k0) as [t|]; [exists t; auto|discriminate B]. }
    destruct (ret_pairs us 0 0 R k x I) as (k0 & u & Eu & Iu & Pk). cbn [Nat.add] in Pk. assert (u = v) as -> by (rewrite <- (vs_mv _ _ Iu); exact (vs_mv _ _ Ix)).
    rewrite V', (proj2 TF') in M. pose proof (proj1 Pk M) as M'. unfold isx. rewrite V, (moves_excl _ _ M'). cbn [andb]. apply existsb_exists. exists (k0,v). split; [apply in_enum, Eu|].
    cbn [fst snd]. rewrite Nat.eqb_refl, (proj2 TF). exact M'.
  - (* a call *)
    destruct Im as [<-|[]]. unfold transfers in H |- *. apply andb_prop in H as [_ H]. destruct (find_fn P' (i_fn N f)) as [h'|] eqn:Eh'; [|discriminate H].
    apply andb_prop in L as [L C]. apply andb_prop in L as [_ B]. destruct (find_fn P f) as [h|] eqn:Eh; [|discriminate C]. apply andb_prop in C as [Ln Ag]. apply Nat.eqb_eq in Ln.
    destruct (Hd f (or_introl eq_refl) h Eh) as (h1 & cn & Eh1 & Ep & Hn & _). rewrite Eh' in Eh1. injection Eh1 as <-.
    apply existsb2_in in H as (y & q & I & H). apply andb_prop in H as [E M]. apply Nat.eqb_eq in E. subst y. apply combine_swap in I. rewrite Ep in I.
    pose proof (arg_rel (fun _ => i_cm N f) 0 cn (params h) a Hn Ln B Ag) as R.
    destruct (arg_pairs _ _ _ _ _ R q x I) as (pt & u & Iu & Iv & Pk). assert (u = v) as -> by (rewrite <- (vs_mv _ _ Iv); exact (vs_mv _ _ Ix)).
    rewrite V' in M. pose proof (proj1 Pk M) as M'. unfold isx. rewrite V, (moves_excl _ _ M'). cbn [andb]. apply existsb2_in. exists v, pt. split; [apply combine_swap, Iu|].
    rewrite Nat.eqb_refl. exact M'.
  - (* a store through [%] *)
    exfalso. destruct (dat w); [destruct Im as [<-|[]]|apply in_map_iff in Im as (z & <- & _)]; unfold transfers in H; rewrite andb_false_r in H; discriminate H.
  - exfalso. destruct (dat u); [destruct Im as [<-|[<-|[]]]|apply in_map_iff in Im as (z & <- & _)]; unfold transfers in H; rewrite andb_false_r in H; discriminate H.
  - (* an emptying *)
    destruct (obj w) eqn:Ow.
    { destruct Im as [<-|[]]. unfold transfers in H. apply Nat.eqb_eq in H. subst x. rewrite (vs_obj v w Ix) in Ow. discriminate Ow. }
    apply in_map_iff in Im as (y & <- & I). unfold transfers in H |- *. apply Nat.eqb_eq in H. subst y. apply Nat.eqb_eq. rewrite <- (vs_mv _ _ I). exact (vs_mv _ _ Ix).
Qed.

(* ---------- the same of a statement with blocks ---------- *)
Lemma emp_ret : forall Q F us v, s5_empties Q F (SRet us) v = true. Proof. reflexivity. Qed.
(** neither a compound statement nor one that leaves *)
Definition plain (s:stmt) : Prop := match s with SRet _ | SExit _ => False | _ => simp s end.
Lemma emp_leaf : forall Q F s v, plain s -> s5_empties Q F s v = transfers Q F s v.
Proof. intros Q F s v H. unfold s5_empties. destruct s; try destruct H; cbn [leaves_by]; apply negb_involutive. Qed.
Lemma by_plain : forall t s k, plain s -> leaves_by t s k = match k with None => negb (t s) | Some _ => false end.
Proof. intros t s k H. destruct s; try destruct H; reflexivity. Qed.
Lemma defs_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_defs s ++ go r end) l = flat_map st_defs l.
Proof. induction l as [|s r IH]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma uses_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_uses s ++ go r end) l = flat_map st_uses l.
Proof. induction l as [|s r IH]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Definition names (s:stmt) : list nat := st_defs s ++ st_uses s.
Lemma mentions_iff : forall s v, mentions s v = true <-> In v (names s).
Proof. intros s v. unfold mentions, names. rewrite orb_true_iff, in_app_iff, !smem_iff. reflexivity. Qed.
Lemma in_flat_or : forall (A:Type) (f g h:A -> list nat) l v, (forall a, In a l -> (In v (h a) <-> In v (f a) \/ In v (g a))) -> (In v (flat_map f l ++ flat_map g l) <-> In v (flat_map h l)).
Proof. intros A f g h l v H. rewrite in_app_iff, !in_flat_map. split.
  - intros [(a & I & J)|(a & I & J)]; exists a; (split; [exact I|]); apply (H a I); auto.
  - intros (a & I & J). apply (H a I) in J as [J|J]; [left|right]; eauto. Qed.
Lemma names_l : forall l v, In v (flat_map st_defs l ++ flat_map st_uses l) <-> In v (flat_map names l).
Proof. intros l v. apply in_flat_or. intros a _. unfold names. apply in_app_iff. Qed.
Lemma names_if : forall a b v, In v (names (SIf a b)) <-> In v (flat_map names a) \/ In v (flat_map names b).
Proof. intros a b v. unfold names at 1. cbn [st_defs st_uses]. rewrite !defs_go, !uses_go, <- !names_l, !in_app_iff. tauto. Qed.
Lemma names_blk : forall b v, In v (names (SBlk b)) <-> In v (flat_map names b).
Proof. intros b v. unfold names at 1. cbn [st_defs st_uses]. rewrite !defs_go, !uses_go, <- !names_l. reflexivity. Qed.
Lemma names_lab : forall l b v, In v (names (SLab l b)) <-> In v (flat_map names b). Proof. intro l. exact names_blk. Qed.
Lemma names_loop : forall b v, In v (names (SLoop b)) <-> In v (flat_map names b). Proof. exact names_blk. Qed.
Lemma calls_go : forall l, (fix go (l:list stmt) : list nat := match l with [] => [] | x::r => st_calls x ++ go r end) l = flat_map st_calls l.
Proof. induction l as [|s r IH]; [reflexivity|]. rewrite IH. reflexivity. Qed.
Definition headl (l:list stmt) : Prop := forall f, In f (flat_map st_calls l) -> head_ok f.
Lemma heads_if : forall a b, heads (SIf a b) -> headl a /\ headl b.
Proof. intros a b H. unfold heads in H. cbn [st_calls] in H. rewrite !calls_go in H. split; intros f I; apply H, in_app_iff; auto. Qed.
Lemma heads_blk : forall b, heads (SBlk b) -> headl b. Proof. intros b H. unfold heads in H. cbn [st_calls] in H. rewrite !calls_go in H. exact H. Qed.
Lemma heads_lab : forall l b, heads (SLab l b) -> headl b. Proof. intro l. exact heads_blk. Qed.
Lemma heads_loop : forall b, heads (SLoop b) -> headl b. Proof. exact heads_blk. Qed.
Lemma headl_cons : forall s r, headl (s :: r) -> heads s /\ headl r.
Proof. intros s r H. split; intros f I; apply H; cbn [flat_map]; apply in_app_iff; auto. Qed.
Lemma headl_in : forall l s, headl l -> In s l -> heads s.
Proof. intros l s H I f J. apply H, in_flat_map. eauto. Qed.
Lemma leaf_of : forall s, simp s -> body_ok s = leaf_ok s. Proof. intros s H. destruct s; try destruct H; reflexivity. Qed.
Lemma simp_dec : forall s, simp s \/ (exists v t, s = SDecl v t) \/ comp s.
Proof. intro s. destruct s; try (left; exact I); try (right; right; exact I). right. left. eauto. Qed.

(** the instance mentions a constituent only where the generic body mentions the variable *)
Definition M_down (s:stmt) : Prop := body_ok s = true -> forall v x, obj v = false -> In x (vs v) -> In x (flat_map names (ins s)) -> In v (names s).
Lemma ml_down : forall l, Forall M_down l -> forallb body_ok l = true -> forall v x, obj v = false -> In x (vs v) -> In x (flat_map names (insl l)) -> In v (flat_map names l).
Proof. intros l H. induction H as [|s r Hs _ IH]; intros B v x Ob I J; [destruct J|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. unfold insl in J. cbn [flat_map] in *.
  rewrite flat_map_app in J. apply in_app_iff in J as [J|J]; apply in_app_iff; [left; exact (Hs B1 v x Ob I J)|right; exact (IH B2 v x Ob I J)]. Qed.
Lemma m_down_simp : forall s, simp s -> M_down s.
Proof. intros s Sm B v x Ob I J. rewrite (leaf_of s Sm) in B. apply names_l in J. unfold names. apply in_app_iff in J. apply in_app_iff. destruct J as [J|J].
  - left. exact (proj1 (defs_rel s Sm B v x Ob I) J).
  - right. destruct (uses_rel s Sm B) as (A & R & E). apply E. right. exact (proj1 (R v x Ob I) J). Qed.
Lemma m_down : forall s, M_down s.
Proof. apply (stmt_ind_l M_down). intro s. destruct s; try (apply m_down_simp; exact I).
  - intros Ha Hb B v x Ob I J. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. rewrite ins_if in J. cbn [flat_map] in J. rewrite app_nil_r in J. apply names_if in J. apply names_if.
    destruct J as [J|J]; [left; exact (ml_down a Ha B1 v x Ob I J)|right; exact (ml_down b Hb B2 v x Ob I J)].
  - intros Ha B v x Ob I J. cbn [body_ok] in B. rewrite ins_loop in J. cbn [flat_map] in J. rewrite app_nil_r in J. apply names_loop in J. apply names_loop. exact (ml_down b Ha B v x Ob I J).
  - intros Ha B v x Ob I J. cbn [body_ok] in B. rewrite ins_blk in J. cbn [flat_map] in J. rewrite app_nil_r in J. apply names_blk in J. apply names_blk. exact (ml_down b Ha B v x Ob I J).
  - intros B u x Ob I J. cbn [ins] in J. rewrite flat_map_map in J. apply in_nilf in J. destruct J.
  - intros Ha B v x Ob I J. cbn [body_ok] in B. rewrite ins_lab in J. cbn [flat_map] in J. rewrite app_nil_r in J. apply names_lab in J. apply names_lab. exact (ml_down b Ha B v x Ob I J). Qed.

Lemma ins_simp : forall s m, simp s -> In m (ins s) -> simp m.
Proof. intros s m Sm I. destruct s as [u t|p|p|u k p|u w|u p|p w|w|u|u|u w|u c|u k r|m0 p|a b|a|a|us|d f a|r q|r q w|u k r q|w|u t|xl xb|xe]; try destruct Sm; cbn [ins] in I;
    try (destruct I as [<-|[]]; exact Logic.I).
  - apply in_map_iff in I as (z & <- & _). exact Logic.I.
  - destruct (dat u); [destruct I as [<-|[<-|[]]]; exact Logic.I|]. apply in_app_iff in I as [I|I]; [destruct (isp (T u) && i_lw N p); [destruct I as [<-|[]]; exact Logic.I|destruct I]|].
    apply in_map_iff in I as (z & <- & _). exact Logic.I.
  - destruct (dat w); [destruct I as [<-|[]]; exact Logic.I|]. apply in_app_iff in I as [I|I]; [|destruct (isp (T w) && i_sw N p); [destruct I as [<-|[]]; exact Logic.I|destruct I]].
    apply in_map_iff in I as (z & <- & _). exact Logic.I.
  - destruct (dat w); [destruct I as [<-|[]]; exact Logic.I|]. apply in_map_iff in I as (z & <- & _). exact Logic.I.
  - destruct (dat u); [destruct I as [<-|[<-|[]]]; exact Logic.I|]. apply in_map_iff in I as (z & <- & _). exact Logic.I.
  - destruct (obj w); [destruct I as [<-|[]]; exact Logic.I|]. apply in_map_iff in I as (z & <- & _). exact Logic.I. Qed.
Lemma ins_plain : forall s m, plain s -> In m (ins s) -> plain m.
Proof. intros s m Pl I. assert (Sm : simp s) by (destruct s; try destruct Pl; exact Logic.I). pose proof (ins_simp s m Sm I) as K. destruct m; try exact K; exfalso;
  destruct s as [u t|p|p|u k p|u w|u p|p w|w|u|u|u w|u c|u k r|m0 p|a b|a|a|us|d f a|r q|r q w|u k r q|w|u t|xl xb|xe]; try destruct Pl; cbn [ins] in I;
    try (destruct I as [I|[]]; discriminate I);
    repeat (match type of I with
      | In _ (match ?y with Some _ => _ | None => _ end) => destruct y
      | In _ (_ ++ _) => apply in_app_iff in I as [I|I]
      | In _ (if ?y then _ else _) => destruct y
      | In _ (map _ _) => apply in_map_iff in I as (? & I & _); discriminate I
      | In _ [] => destruct I
      | In _ (_ :: _) => destruct I as [I|I]; [discriminate I|] end). Qed.
Lemma leaf_cases : forall s, simp s -> plain s \/ (exists us, s = SRet us) \/ (exists l, s = SExit l).
Proof. intros s H. destruct s; try destruct H; eauto; left; exact I. Qed.
(** ... and may be left with [x] as it was wherever the generic body may be left with [v] as it was *)
Definition E_down (s:stmt) : Prop := body_ok s = true -> heads s -> forall F F' v x, typed ti rett F -> typed' ti' rett' F' -> obj v = false -> In x (vs v) ->
  forall k, leaves_by (fun m => transfers P F m v) s k = true -> list_by (fun m => transfers P' F' m x) (ins s) k = true.
Lemma el_down : forall l, Forall E_down l -> forallb body_ok l = true -> headl l -> forall F F' v x, typed ti rett F -> typed' ti' rett' F' -> obj v = false -> In x (vs v) ->
  forall k, list_by (fun m => transfers P F m v) l k = true -> list_by (fun m => transfers P' F' m x) (insl l) k = true.
Proof. intros l H. induction H as [|s r Hs _ IH]; intros B Hd F F' v x TF TF' Ob I k J; [exact J|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. destruct (headl_cons _ _ Hd) as [H1 H2].
  change (insl (s :: r)) with (ins s ++ insl r). rewrite by_app. cbn [list_by] in J. apply orb_true_iff in J as [J|J]; apply orb_true_iff.
  - left. destruct k; [exact (Hs B1 H1 F F' v x TF TF' Ob I _ J)|discriminate J].
  - right. apply andb_prop in J as [J1 J2]. rewrite (Hs B1 H1 F F' v x TF TF' Ob I _ J1). exact (IH B2 H2 F F' v x TF TF' Ob I k J2). Qed.
Lemma e_down_simp : forall s, simp s -> E_down s.
Proof. intros s Sm B Hd F F' v x TF TF' Ob I k J. rewrite (leaf_of s Sm) in B. destruct (leaf_cases s Sm) as [Pl|[[us ->]|[l ->]]]; [|discriminate J|].
  - rewrite (by_plain _ _ _ Pl) in J. destruct k; [discriminate J|]. rewrite by_none. apply forallb_forall. intros m Im. rewrite (by_plain _ _ _ (ins_plain s m Pl Im)).
    destruct (transfers P' F' m x) eqn:Q; [|reflexivity]. rewrite (transfers_down F F' s v x m TF TF' Sm B Hd I Im Q) in J. discriminate J.
  - cbn [ins]. rewrite by_one. exact J. Qed.
Lemma e_down : forall s, E_down s.
Proof. apply (stmt_ind_l E_down). intro s. destruct s; try (apply e_down_simp; exact I).
  - intros Ha Hb B Hd F F' v x TF TF' Ob I k J. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. destruct (heads_if _ _ Hd) as [H1 H2]. rewrite ins_if, by_one, by_if. rewrite by_if in J.
    apply orb_true_iff in J. apply orb_true_iff. destruct J as [J|J]; [left; exact (el_down a Ha B1 H1 F F' v x TF TF' Ob I k J)|right; exact (el_down b Hb B2 H2 F F' v x TF TF' Ob I k J)].
  - intros Ha B Hd F F' v x TF TF' Ob I k J. rewrite ins_loop, by_one, by_loop. rewrite by_loop in J. destruct k; [|reflexivity]. exact (el_down b Ha B (heads_loop _ Hd) F F' v x TF TF' Ob I _ J).
  - intros Ha B Hd F F' v x TF TF' Ob I k J. rewrite ins_blk, by_one, by_blk. rewrite by_blk in J. exact (el_down b Ha B (heads_blk _ Hd) F F' v x TF TF' Ob I _ J).
  - intros B Hd F F' u x TF TF' Ob I k J. cbn [leaves_by] in J. destruct k; [discriminate J|]. cbn [ins]. rewrite by_none. apply forallb_forall. intros m Im. apply in_map_iff in Im as (z & <- & _).
    cbn [leaves_by]. unfold transfers. rewrite andb_false_r. reflexivity.
  - intros Ha B Hd F F' v x TF TF' Ob I k J. rewrite ins_lab, by_one, by_lab. rewrite by_lab in J. pose proof (el_down b Ha B (heads_lab _ _ Hd) F F' v x TF TF' Ob I) as D. destruct k.
    + apply andb_prop in J as [J1 J2]. rewrite J1. exact (D _ J2).
    + apply orb_true_iff in J. apply orb_true_iff. destruct J as [J|J]; [left|right]; exact (D _ J). Qed.

(* ---------- upwards: a transfer is followed by an emptying, and an emptying is one in the instance ---------- *)
Lemma transfers_uses : forall F s v, transfers P F s v = true -> In v (st_uses s).
Proof. intros F s v H. unfold transfers in H. destruct s; try (rewrite andb_false_r in H; discriminate H).
  - apply andb_prop in H as [_ H]. apply andb_prop in H as [H _]. apply andb_prop in H as [H _]. apply Nat.eqb_eq in H. subst. left. reflexivity.
  - apply andb_prop in H as [_ H]. apply andb_prop in H as [H _]. apply Nat.eqb_eq in H. subst. left. reflexivity.
  - apply andb_prop in H as [_ H]. apply existsb_exists in H as ([k y] & I & H). apply andb_prop in H as [H _]. apply Nat.eqb_eq in H. cbn [snd] in H. subst. apply in_enum in I. exact (nth_error_In _ _ I).
  - apply andb_prop in H as [_ H]. destruct (find_fn P f); [|discriminate H]. apply existsb2_in in H as (y & q & I & H). apply andb_prop in H as [H _]. apply Nat.eqb_eq in H. subst. exact (in_combine_l _ _ _ _ I).
  - apply Nat.eqb_eq in H. subst. left. reflexivity. Qed.
(** the instance has the exits of the generic body *)
Lemma exits_ins : forall s, flat_map exits_of (ins s) = exits_of s.
Proof. assert (L : forall l, Forall (fun s => flat_map exits_of (ins s) = exits_of s) l -> flat_map exits_of (insl l) = flat_map exits_of l).
  { intros l H. induction H as [|s r Hs _ IH]; [reflexivity|]. unfold insl. cbn [flat_map]. rewrite flat_map_app, Hs. f_equal. exact IH. }
  apply (stmt_ind_l (fun s => flat_map exits_of (ins s) = exits_of s)). intro s.
  assert (Lf : plain s -> flat_map exits_of (ins s) = exits_of s).
  { intro Pl. replace (exits_of s) with (@nil nat) by (destruct s; try destruct Pl; reflexivity).
    assert (No : forall m, In m (ins s) -> exits_of m = []) by (intros m Im; pose proof (ins_plain s m Pl Im) as Q; destruct m; try destruct Q; reflexivity).
    induction (ins s) as [|m g IH]; [reflexivity|]. cbn [flat_map]. rewrite (No m (or_introl eq_refl)). apply IH. intros z Iz. apply No. right. exact Iz. }
  destruct s; try (apply Lf; exact I); clear Lf.
  - intros Ha Hb. rewrite ins_if. cbn [flat_map exits_of]. rewrite app_nil_r, (exits_go (insl a)), (exits_go (insl b)), (exits_go a), (exits_go b), (L a Ha), (L b Hb). reflexivity.
  - intros Ha. rewrite ins_loop. cbn [flat_map exits_of]. rewrite app_nil_r, (exits_go (insl b)), (exits_go b), (L b Ha). reflexivity.
  - intros Ha. rewrite ins_blk. cbn [flat_map exits_of]. rewrite app_nil_r, (exits_go (insl b)), (exits_go b), (L b Ha). reflexivity.
  - reflexivity.
  - cbn [ins]. rewrite flat_map_map. induction (vs v) as [|z g IH]; [reflexivity|exact IH].
  - intros Ha. rewrite ins_lab. cbn [flat_map exits_of]. rewrite app_nil_r, (exits_go (insl b)), (exits_go b), (L b Ha). reflexivity.
  - reflexivity. Qed.
Lemma flat_nil : forall (A B:Type) (h:A -> list B) l, flat_map h l = [] -> forall a, In a l -> h a = [].
Proof. intros A B h l. induction l as [|b l IH]; intros E a I; [destruct I|]. cbn [flat_map] in E. apply app_eq_nil in E as [E1 E2]. destruct I as [<-|I]; [exact E1|exact (IH E2 a I)]. Qed.
Lemma kill_ins : forall r v x, comes (SKill v) r -> obj v = false -> In x (vs v) -> comes (SKill x) (insl r).
Proof. intros r v x (a & c & -> & No) Ov J. apply in_split in J as (p & q & E). exists (insl a ++ map SKill p), (map SKill q ++ insl c). split.
  - unfold insl. rewrite flat_map_app. cbn [flat_map ins]. rewrite Ov, E, map_app, <- !app_assoc. reflexivity.
  - intros m Im. apply in_app_iff in Im as [Im|Im]; [|apply in_map_iff in Im as (z & <- & _); reflexivity].
    apply in_flat_map in Im as (s & Is & Im). exact (flat_nil _ _ exits_of (ins s) (eq_trans (exits_ins s) (No s Is)) m Im). Qed.
(** the variables that stand for data *)
Definition nev (v:nat) : Prop := vok v = true /\ exists c, dat v = Some c.
Lemma cov_cons : forall s r, cov F0 (s :: r) = true -> cov_s F0 s = true /\ (forall v, In v (moved F0 s) -> comes (SKill v) r) /\ cov F0 r = true.
Proof. intros s r H. cbn [cov] in H. apply andb_prop in H as [H C]. apply andb_prop in H as [A B]. split; [exact A|]. split; [|exact C]. intros v I. rewrite forallb_forall in B. exact (comes_kill v r (B v I)). Qed.
Lemma cov_if : forall a b, cov_s F0 (SIf a b) = true -> cov F0 a = true /\ cov F0 b = true.
Proof. intros a b H. cbn [cov_s] in H. rewrite !cov_go in H. apply andb_prop in H. exact H. Qed.
Lemma cov_lab : forall l b, cov_s F0 (SLab l b) = true -> cov F0 b = true. Proof. intros l b H. cbn [cov_s] in H. rewrite cov_go in H. exact H. Qed.
Lemma cov_blk : forall b, cov_s F0 (SBlk b) = true -> cov F0 b = true. Proof. intros b H. cbn [cov_s] in H. rewrite cov_go in H. exact H. Qed.
Lemma moved_transfers : forall F s v, typed ti rett F -> simp s -> (forall w, s <> SKill w) -> transfers P F s v = true -> In v (moved F0 s).
Proof. intros F s v TF Sm Nk H. pose proof (transfers_uses F s v H) as U. rewrite (tr_F F s v TF) in H.
  destruct s; try destruct Sm; try (apply filter_In; split; assumption); [|exfalso; exact (Nk _ eq_refl)].
  unfold transfers in H. rewrite andb_false_r in H. discriminate H. Qed.
Lemma unsaid_moved : forall s v, simp s -> leaf_ok s = true -> In v (unsaid s) -> In v (moved F0 s) \/ nev v.
Proof. intros s v Sm L I. destruct s as [u t|p|p|u k p|u w|u p|p w|w|u|u|u w|u c|u k r|m0 p|a b|a|a|us|d f a|r q|r q w|u k r q|w|u t|xl xb|xe]; try destruct I; cbn [unsaid] in I.
  - destruct (dat w) as [c|] eqn:D; [|destruct I]. destruct I as [<-|[]]. cbn [leaf_ok] in L. apply andb_prop in L as [L C]. apply andb_prop in L as [A _]. destruct (place_ty ti p) as [t|] eqn:Pt; [|discriminate C].
    assert (Q : isp (T w) = true) by (unfold dat in D; unfold isp; destruct (par (T w)); [reflexivity|discriminate D]).
    destruct (excl_ty (Some (T w))) eqn:X; [left|right; split; [exact A|exists c; exact D]].
    cbn [moved]. apply filter_In. split; [left; reflexivity|]. destruct (agree_cases _ _ C) as (S & [[_ ->]|[Z _]]); [|congruence].
    unfold transfers, isx, vtype. rewrite (proj1 TF0), (Tv w A), X, Nat.eqb_refl, Pt. cbn [andb]. unfold moves_ty. rewrite X. destruct (T w) as [| |[] ?]; try discriminate X; reflexivity.
  - destruct (dat w) as [c|] eqn:D; [|destruct I]. destruct I as [<-|[]]. cbn [leaf_ok] in L. apply andb_prop in L as [L _]. apply andb_prop in L as [_ A].
    assert (Q : isp (T w) = true) by (unfold dat in D; unfold isp; destruct (par (T w)); [reflexivity|discriminate D]).
    destruct (excl_ty (Some (T w))) eqn:X; [left; cbn [moved]; rewrite X; left; reflexivity|right; split; [exact A|exists c; exact D]]. Qed.
Definition M_up (s:stmt) : Prop := comp s -> body_ok s = true -> cov_s F0 s = true -> forall v x, obj v = false -> In x (vs v) -> In v (names s) -> In x (flat_map names (ins s)) \/ nev v.
Lemma m_up_simp : forall s v x, simp s -> leaf_ok s = true -> obj v = false -> In x (vs v) -> In v (names s) -> In x (flat_map names (ins s)) \/ In v (unsaid s).
Proof. intros s v x Sm L Ob I J. unfold names in J. apply in_app_iff in J as [J|J].
  - left. apply names_l, in_app_iff. left. exact (proj2 (defs_rel s Sm L v x Ob I) J).
  - destruct (uses_rel s Sm L) as (A & R & E). destruct (proj1 (E v) J) as [K|K]; [right; exact K|left]. apply names_l, in_app_iff. right. exact (proj2 (R v x Ob I) K). Qed.
Lemma ml_up : forall l, Forall M_up l -> forallb body_ok l = true -> cov F0 l = true -> forall v x, obj v = false -> In x (vs v) -> In v (flat_map names l) -> In x (flat_map names (insl l)) \/ nev v.
Proof. intros l H. induction H as [|s r Hs _ IH]; intros B C v x Ob I J; [destruct J|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. destruct (cov_cons _ _ C) as (C1 & C2 & C3).
  unfold insl. cbn [flat_map] in J |- *. rewrite flat_map_app. apply in_app_iff in J as [J|J].
  2:{ destruct (IH B2 C3 v x Ob I J) as [K|K]; [left; apply in_app_iff; right; exact K|right; exact K]. }
  destruct (simp_dec s) as [Sm|[(u & t & ->)|Cs]].
  - rewrite (leaf_of s Sm) in B1. destruct (m_up_simp s v x Sm B1 Ob I J) as [K|K]; [left; apply in_app_iff; left; exact K|]. destruct (unsaid_moved s v Sm B1 K) as [Q|Q]; [|right; exact Q].
    left. apply in_app_iff. right. apply in_flat_map. exists (SKill x). split; [exact (comes_In (kill_ins r v x (C2 v Q) Ob I))|left; reflexivity].
  - destruct J.
  - destruct (Hs Cs B1 C1 v x Ob I J) as [K|K]; [left; apply in_app_iff; left; exact K|right; exact K]. Qed.
Lemma m_up : forall s, M_up s.
Proof. apply (stmt_ind_l M_up). intro s. destruct s; try (intros []; fail).
  - intros Ha Hb _ B C v x Ob I J. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. destruct (cov_if _ _ C) as [C1 C2]. rewrite ins_if. cbn [flat_map]. rewrite app_nil_r. apply names_if in J.
    destruct J as [J|J]; [destruct (ml_up a Ha B1 C1 v x Ob I J) as [K|K]|destruct (ml_up b Hb B2 C2 v x Ob I J) as [K|K]]; try (right; exact K); left; apply names_if; auto.
  - intros Ha _ B C v x Ob I J. cbn [body_ok] in B. rewrite ins_loop. cbn [flat_map]. rewrite app_nil_r. apply names_loop in J. destruct (ml_up b Ha B (cov_blk _ C) v x Ob I J) as [K|K]; [left; apply names_loop; exact K|right; exact K].
  - intros Ha _ B C v x Ob I J. cbn [body_ok] in B. rewrite ins_blk. cbn [flat_map]. rewrite app_nil_r. apply names_blk in J. destruct (ml_up b Ha B (cov_blk _ C) v x Ob I J) as [K|K]; [left; apply names_blk; exact K|right; exact K].
  - intros Ha _ B C v x Ob I J. cbn [body_ok] in B. rewrite ins_lab. cbn [flat_map]. rewrite app_nil_r. apply names_lab in J. destruct (ml_up b Ha B (cov_lab _ _ C) v x Ob I J) as [K|K]; [left; apply names_lab; exact K|right; exact K]. Qed.
Definition E_up (s:stmt) : Prop := comp s -> body_ok s = true -> cov_s F0 s = true -> forall F F' v x, typed ti rett F -> obj v = false -> In x (vs v) ->
  forall k, list_by (fun m => transfers P' F' m x) (ins s) k = true -> leaves_by (fun m => transfers P F m v) s k = true.
Lemma plain_out : forall t g m, (forall z, In z g -> plain z) -> list_by t g (Some m) = false.
Proof. intros t g m. induction g as [|z g IH]; intro H; [reflexivity|]. cbn [list_by]. fold (list_by t). rewrite (IH (fun y I => H y (or_intror I))), (by_plain _ _ _ (H z (or_introl eq_refl))), andb_false_r. reflexivity. Qed.
Lemma el_up : forall l, Forall E_up l -> forallb body_ok l = true -> cov F0 l = true -> forall F F' v x, typed ti rett F -> obj v = false -> In x (vs v) ->
  forall k, list_by (fun m => transfers P' F' m x) (insl l) k = true -> list_by (fun m => transfers P F m v) l k = true.
Proof. intros l H. induction H as [|s r Hs _ IH]; intros B C F F' v x TF Ob I k J; [exact J|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. destruct (cov_cons _ _ C) as (C1 & C2 & C3).
  change (insl (s :: r)) with (ins s ++ insl r) in J. rewrite by_app in J. cbn [list_by]. apply orb_true_iff in J. apply orb_true_iff.
  destruct (simp_dec s) as [Sm|[(u & t & ->)|Cs]].
  - destruct (leaf_cases s Sm) as [Pl|[[us ->]|[e ->]]].
    + destruct J as [J|J]; [destruct k; [|discriminate J]; rewrite (plain_out _ _ _ (fun z => ins_plain s z Pl)) in J; discriminate J|]. right. apply andb_prop in J as [J1 J2].
      rewrite (IH B2 C3 F F' v x TF Ob I k J2), (by_plain _ _ _ Pl), andb_true_r. destruct (transfers P F s v) eqn:Q; [exfalso|reflexivity].
      assert (D : (exists w, s = SKill w) \/ (forall w, s <> SKill w)) by (destruct s; try (right; discriminate); left; eauto). destruct D as [[w ->]|D].
      * cbn in Q. apply Nat.eqb_eq in Q. subst w. cbn [ins] in J1. rewrite Ob, by_none, forallb_forall in J1. specialize (J1 (SKill x) (in_map SKill _ _ I)). cbn in J1. rewrite Nat.eqb_refl in J1. discriminate J1.
      * rewrite (@comes_by _ (SKill x) _ k eq_refl eq_refl) in J2; [discriminate J2| |exact (kill_ins r v x (C2 v (moved_transfers F s v TF Sm D Q)) Ob I)]. cbn. apply Nat.eqb_refl.
    + destruct J as [J|J]; [destruct k|]; discriminate J.
    + destruct J as [J|J]; [|discriminate J]. left. destruct k; [|discriminate J]. cbn [ins] in J. rewrite by_one in J. exact J.
  - destruct J as [J|J].
    + destruct k; [|discriminate J]. cbn [ins] in J. induction (vs u) as [|z g IHg]; [discriminate J|]. cbn [map list_by leaves_by orb] in J. apply andb_prop in J as [_ J]. exact (IHg J).
    + right. apply andb_prop in J as [_ J]. rewrite (IH B2 C3 F F' v x TF Ob I k J). cbn [leaves_by]. unfold transfers. rewrite andb_false_r. reflexivity.
  - specialize (Hs Cs B1 C1 F F' v x TF Ob I). destruct J as [J|J]; [left; destruct k; [exact (Hs _ J)|discriminate J]|right]. apply andb_prop in J as [J1 J2]. rewrite (Hs _ J1). exact (IH B2 C3 F F' v x TF Ob I k J2). Qed.
Lemma e_up : forall s, E_up s.
Proof. apply (stmt_ind_l E_up). intro s. destruct s; try (intros []; fail).
  - intros Ha Hb _ B C F F' v x TF Ob I k J. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. destruct (cov_if _ _ C) as [C1 C2]. rewrite ins_if, by_one, by_if in J. rewrite by_if.
    apply orb_true_iff in J. apply orb_true_iff. destruct J as [J|J]; [left; exact (el_up a Ha B1 C1 F F' v x TF Ob I k J)|right; exact (el_up b Hb B2 C2 F F' v x TF Ob I k J)].
  - intros Ha _ B C F F' v x TF Ob I k J. rewrite ins_loop, by_one, by_loop in J. rewrite by_loop. destruct k; [|reflexivity]. exact (el_up b Ha B (cov_blk _ C) F F' v x TF Ob I _ J).
  - intros Ha _ B C F F' v x TF Ob I k J. rewrite ins_blk, by_one, by_blk in J. rewrite by_blk. exact (el_up b Ha B (cov_blk _ C) F F' v x TF Ob I _ J).
  - intros Ha _ B C F F' v x TF Ob I k J. rewrite ins_lab, by_one, by_lab in J. rewrite by_lab. pose proof (el_up b Ha B (cov_lab _ _ C) F F' v x TF Ob I) as D. destruct k.
    + apply andb_prop in J as [J1 J2]. rewrite J1. exact (D _ J2).
    + apply orb_true_iff in J. apply orb_true_iff. destruct J as [J|J]; [left|right]; exact (D _ J). Qed.

(* ====================== the relation of the walk ====================== *)
Lemma defs_all : forall s, body_ok s = true -> rel (st_defs s) (flat_map st_defs (ins s)).
Proof.
  assert (L : forall l, Forall (fun s => body_ok s = true -> rel (st_defs s) (flat_map st_defs (ins s))) l -> forallb body_ok l = true -> rel (flat_map st_defs l) (flat_map st_defs (insl l))).
  { intros l H. induction H as [|s r Hs _ IH]; intro B; [exact rel_nil|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. unfold insl. cbn [flat_map]. rewrite flat_map_app. exact (rel_app _ _ _ _ (Hs B1) (IH B2)). }
  apply (stmt_ind_l (fun s => body_ok s = true -> rel (st_defs s) (flat_map st_defs (ins s)))). intro s.
  destruct s; try (intro B; apply defs_rel; [exact I|exact B]).
  - intros Ha Hb B. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. rewrite ins_if. cbn [flat_map st_defs]. rewrite app_nil_r, !defs_go. exact (rel_app _ _ _ _ (L a Ha B1) (L b Hb B2)).
  - intros Ha B. cbn [body_ok] in B. rewrite ins_loop. cbn [flat_map st_defs]. rewrite app_nil_r, !defs_go. exact (L b Ha B).
  - intros Ha B. cbn [body_ok] in B. rewrite ins_blk. cbn [flat_map st_defs]. rewrite app_nil_r, !defs_go. exact (L b Ha B).
  - intros _. cbn [ins st_defs]. rewrite flat_map_map. eapply rel_same; [exact rel_nil|]. intro x. cbn [st_defs]. apply in_nilf.
  - intros Ha B. cbn [body_ok] in B. rewrite ins_lab. cbn [flat_map st_defs]. rewrite app_nil_r, !defs_go. exact (L b Ha B). Qed.
Lemma tr_defs : forall F s v, simp s -> transfers P F s v = true -> In v (st_defs s) -> exists d f a, s = SCall d f a.
Proof. intros F s v Sm H I. destruct s; try destruct Sm; try destruct I as [->|[]]; try destruct I; try (unfold transfers in H; rewrite andb_false_r in H; discriminate H); [|eauto].
  unfold transfers in H. rewrite Nat.eqb_refl in H. cbn [negb] in H. rewrite !andb_false_r in H. discriminate H. Qed.
Theorem group_ok : forall s r, body_ok s = true -> cov F0 (s :: r) = true -> heads s -> Gpr vs nev OB P P' ti ti' rett rett' r s (ins s).
Proof.
  intros s r B C Hd F F' v x TF TF' Ix Np. assert (Ob : obj v = false) by (apply not_true_is_false; exact Np). destruct (cov_cons _ _ C) as (C1 & C2 & _).
  assert (Kr : comes (SKill v) r -> existsb (fun m => mentions m v) r = true).
  { intro I0. pose proof (comes_In I0) as I. apply existsb_exists. exists (SKill v). split; [exact I|]. apply mentions_iff. left. reflexivity. }
  assert (Dn : In x (flat_map names (ins s)) -> In v (names s)) by exact (m_down s B v x Ob Ix).
  assert (Eg : forall m, In m (ins s) -> s5_empties P' F' m x = true -> s5_empties P F s v = true) 
    by (intros m Im E; unfold s5_empties in *; destruct (leaves_by _ s None) eqn:Q; [|reflexivity]; pose proof (e_down s B Hd F F' v x TF TF' Ob Ix _ Q) as K; rewrite by_none, forallb_forall in K; rewrite (K m Im) in E; discriminate E).
  assert (Nv : nev v \/ ~ nev v) by (unfold nev; destruct (vok v); [destruct (dat v) as [c|]; [left; split; [reflexivity|eauto]|right; intros [_ [c Q]]; discriminate Q]|right; intros [Q _]; discriminate Q]).
  destruct Nv as [Nv|Nv]; [left; exact Nv|right]. split; [|split].
  - destruct (mentions s v) eqn:M.
    + apply mentions_iff in M. assert (Up : In x (flat_map names (ins s)) \/ comes (SKill v) r).
      { destruct (simp_dec s) as [Sm|[(u & t & ->)|Cs]].
        - pose proof B as B'. rewrite (leaf_of s Sm) in B'. destruct (m_up_simp s v x Sm B' Ob Ix M) as [K|K]; [left; exact K|right]. destruct (unsaid_moved s v Sm B' K) as [Q|Q]; [exact (C2 v Q)|contradiction].
        - destruct M.
        - destruct (m_up s Cs B C1 v x Ob Ix M) as [K|K]; [left; exact K|contradiction]. }
      destruct Up as [K|K]; [left|right; exact (Kr K)]. symmetry. apply in_flat_map in K as (m & Im & K). apply existsb_exists. exists m. split; [exact Im|apply mentions_iff, K].
    + left. symmetry. destruct (existsb (fun m => mentions m x) (ins s)) eqn:Q; [|reflexivity]. apply existsb_exists in Q as (m & Im & Q). apply mentions_iff in Q.
      rewrite (proj2 (mentions_iff s v) (Dn (proj2 (in_flat_map _ _ _) (ex_intro _ m (conj Im Q))))) in M. discriminate M.
  - intros m Im _ E D. pose proof (Eg m Im E) as Es. split; [exact Es|]. destruct (smem_ v (st_defs s)) eqn:Q; [|reflexivity]. exfalso. apply smem_iff in Q.
    pose proof (proj2 (defs_all s B v x Ob Ix) Q) as J.
    assert (One : ins s = [m] -> False).
    { intro O. rewrite O in J. cbn [flat_map] in J. rewrite app_nil_r in J. apply smem_iff in J. congruence. }
    destruct (simp_dec s) as [Sm|[(u & t & ->)|Cs]].
    + destruct (leaf_cases s Sm) as [Pl|[[us ->]|[e ->]]]; [|destruct Q|destruct Q].
      rewrite (emp_leaf _ _ _ _ Pl) in Es. destruct (tr_defs F s v Sm Es Q) as (d & f & a & ->). destruct Im as [<-|[]]. apply One. reflexivity.
    + destruct Q.
    + destruct s; try destruct Cs; [rewrite ins_if in *|rewrite ins_loop in *|rewrite ins_blk in *|rewrite ins_lab in *]; destruct Im as [<-|[]]; apply One; reflexivity.
  - intros Nr Es Ds m Im Mm.
    assert (Dm : smem_ x (st_defs m) = false).
    { destruct (smem_ x (st_defs m)) eqn:Q; [|reflexivity]. apply smem_iff in Q. assert (J : In v (st_defs s)) by (apply (defs_all s B v x Ob Ix), in_flat_map; eauto). apply smem_iff in J. congruence. }
    split; [|exact Dm]. destruct (simp_dec s) as [Sm|[(u & t & ->)|Cs]].
    + destruct (leaf_cases s Sm) as [Pl|[[us ->]|[e ->]]]; [|destruct Im as [<-|[]]; reflexivity|destruct Im as [<-|[]]; reflexivity].
      rewrite (emp_leaf _ _ _ _ Pl) in Es. assert (D : (exists w, s = SKill w) \/ (forall w, s <> SKill w)) by (destruct s; try (right; discriminate); left; eauto). destruct D as [[w ->]|D].
      * assert (w = v) as -> by (unfold transfers in Es; apply Nat.eqb_eq, Es). cbn [ins] in Im. rewrite Ob in Im. apply in_map_iff in Im as (y & <- & Iy). apply mentions_iff in Mm. destruct Mm as [->|[]]. rewrite emp_leaf by exact Logic.I. cbn. apply Nat.eqb_refl.
      * exfalso. rewrite (Kr (C2 v (moved_transfers F s v TF Sm D Es))) in Nr. discriminate Nr.
    + unfold s5_empties in Es. cbn [leaves_by] in Es. unfold transfers in Es. rewrite andb_false_r in Es. discriminate Es.
    + assert (Em : exists m', ins s = [m']) by (destruct s; try destruct Cs; [rewrite ins_if|rewrite ins_loop|rewrite ins_blk|rewrite ins_lab]; eauto). destruct Em as (m' & Em).
      pose proof (e_up s Cs B C1 F F' v x TF Ob Ix None) as U. rewrite Em in U, Im. destruct Im as [<-|[]]. rewrite by_one in U. unfold s5_empties in *.
      destruct (leaves_by _ m' None); [rewrite (U eq_refl) in Es; discriminate Es|reflexivity].
Qed.

(** the calls of the body, in their order: the [n]th is to the [n]th of [cl] *)
Variable cl : list nat.
Definition am (n:nat) : nat -> nat := match n with 0 => i_mv N | S k => i_cm N (nth k cl 0) end.
Lemma ncs_len : forall s, ncs s = length (st_calls s).
Proof. assert (L : forall l, Forall (fun s => ncs s = length (st_calls s)) l -> ncl l = length (flat_map st_calls l)).
  { intros l H. induction H as [|s r Hs _ IH]; [reflexivity|]. cbn [ncl flat_map]. rewrite length_app, Hs, IH. reflexivity. }
  apply (stmt_ind_l (fun s => ncs s = length (st_calls s))). intro s. destruct s; try reflexivity.
  - intros Ha Hb. rewrite ncs_if, (L a Ha), (L b Hb), <- length_app. reflexivity.
  - intros Ha. rewrite ncs_loop, (L b Ha). reflexivity.
  - intros Ha. rewrite ncs_blk, (L b Ha). reflexivity.
  - intros Ha. change (ncs (SLab l b)) with (ncs (SBlk b)). rewrite ncs_blk, (L b Ha). reflexivity. Qed.
Lemma ncl_len : forall l, ncl l = length (flat_map st_calls l).
Proof. induction l as [|s r IH]; [reflexivity|]. cbn [ncl flat_map]. rewrite length_app, ncs_len, IH. reflexivity. Qed.
Abbreviation XL := (xl vs am no_ins nev OB OB P P' ti ti' rett rett').
Definition at_ (n:nat) (l:list nat) : Prop := exists a b, cl = a ++ l ++ b /\ n = S (length a).
Lemma at_app : forall n l r, at_ n (l ++ r) -> at_ n l /\ at_ (n + length l) r.
Proof. intros n l r (a & b & E & ->). split; [exists a, (r ++ b); rewrite E, <- !app_assoc; auto|]. exists (a ++ l), b. rewrite E, <- !app_assoc, length_app. split; [reflexivity|lia]. Qed.
Definition X_ok (s:stmt) : Prop := body_ok s = true -> cov_s F0 s = true -> heads s -> forall n k, at_ n (st_calls s) ->
  xst vs am no_ins nev OB OB P P' ti ti' rett rett' n k s (ins s) \/ xdata vs s (ins s).
Lemma xl_all : forall l, Forall X_ok l -> forallb body_ok l = true -> cov F0 l = true -> headl l -> forall n k, at_ n (flat_map st_calls l) -> XL n k l (insl l).
Proof. intros l H. induction H as [|s r Hs _ IH]; intros B C Hd n k A; [apply xl_nil|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. destruct (cov_cons _ _ C) as (C1 & _ & C3). destruct (headl_cons _ _ Hd) as [H1 H2].
  cbn [flat_map] in A. apply at_app in A as [A1 A2]. rewrite <- ncs_len in A2. change (insl (s :: r)) with (ins s ++ insl r).
  destruct (Hs B1 C1 H1 n k A1) as [X|X]; [apply xl_cons|apply xl_data]; [exact X| |exact (IH B2 C3 H2 _ _ A2)|exact X| |exact (IH B2 C3 H2 _ _ A2)]; exact (group_ok s r B1 C H1). Qed.
Lemma x_all : forall s, X_ok s.
Proof. apply (stmt_ind_l X_ok). intro s.
  assert (Lf : simp s -> X_ok s).
  { intros Sm B _ Hd n k A. rewrite (leaf_of s Sm) in B. apply leaf_rel; [exact Sm|exact B|]. intros d f a ->. split; [exact (Hd f (or_introl eq_refl))|].
    destruct A as (a0 & b0 & E & ->). cbn [am]. rewrite E. cbn [st_calls app]. rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity. }
  destruct s; try (apply Lf; exact I); clear Lf.
  - intros Ha Hb B C Hd n k A. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. destruct (cov_if _ _ C) as [C1 C2]. destruct (heads_if _ _ Hd) as [H1 H2].
    change (at_ n (flat_map st_calls a ++ flat_map st_calls b)) in A. apply at_app in A as [A1 A2]. rewrite <- ncl_len in A2. left. rewrite ins_if. apply X_if; [exact (xl_all a Ha B1 C1 H1 n k A1)|exact (xl_all b Hb B2 C2 H2 _ _ A2)].
  - intros Ha B C Hd n k A. cbn [body_ok] in B. change (at_ n (flat_map st_calls b)) in A. left. rewrite ins_loop. apply X_loop. exact (xl_all b Ha B (cov_blk _ C) (heads_loop _ Hd) n k A).
  - intros Ha B C Hd n k A. cbn [body_ok] in B. change (at_ n (flat_map st_calls b)) in A. left. rewrite ins_blk. apply X_blk. exact (xl_all b Ha B (cov_blk _ C) (heads_blk _ Hd) n k A).
  - intros B _ _ n k _. left. apply X_decl. unfold OB. rewrite (vok_obj v B). discriminate.
  - intros Ha B C Hd n k A. cbn [body_ok] in B. change (at_ n (flat_map st_calls b)) in A. left. rewrite ins_lab. apply X_lab. exact (xl_all b Ha B (cov_lab _ _ C) (heads_lab _ _ Hd) n k A). Qed.
Theorem written_rel : forall l, cl = flat_map st_calls l -> forallb body_ok l = true -> cov F0 l = true -> headl l -> XL 1 1 l (insl l).
Proof. intros l E B C Hd. apply xl_all; try assumption; [apply Forall_forall; intros s _; apply x_all|]. exists [], []. rewrite app_nil_r, E. auto. Qed.

(* ====================== a variable that stands for data ====================== *)
Section Data.
Variables (v c x : nat).
Hypothesis Vv : vok v = true.
Hypothesis Dv : dat v = Some c.
Hypothesis Ix : In x (vs v).
Abbreviation raw_ := (fun t:option ty => carries t = false).
Lemma dv_isp : isp (T v) = true.
Proof. unfold dat, isp in *. destruct (par (T v)); [reflexivity|discriminate Dv]. Qed.
Lemma dv_vcs : vcs (T v) = [TRef KR c].
Proof. unfold dat, vcs in *. destruct (par (T v)) as [[l|c0]|]; try discriminate Dv. injection Dv as ->. reflexivity. Qed.
Lemma dv_agree : forall t, agree (T v) t = true -> t = T v.
Proof. intros t A. destruct (agree_cases _ _ A) as (_ & [[_ E]|[E _]]); [exact E|]. rewrite dv_isp in E. discriminate E. Qed.
Lemma dv_agree' : forall t, agree t (T v) = true -> t = T v.
Proof. intros t A. destruct (agree_cases _ _ A) as (_ & [[_ E]|[_ [E _]]]); [symmetry; exact E|]. rewrite dv_isp in E. discriminate E. Qed.
Lemma dv_tau : raw_ (Some (tau (T v))).
Proof. unfold dat, tau in *. destruct (T v) as [| |k s]; try discriminate Dv. cbn [par] in Dv. destruct (i_arg N s) as [[l|c0]|] eqn:E; try discriminate Dv. exact (proj2 (io_data OK s c0 E)). Qed.
Lemma dv_own : forall u, In x (vs u) -> u = v. Proof. intros u I. rewrite <- (vs_mv _ _ I). exact (vs_mv _ _ Ix). Qed.
Lemma dv_rn : forall u, nonop u = true -> rn vs u <> x.
Proof. intros u N0 E. pose proof (rn_in vs vs_ne u) as I. rewrite E in I. apply dv_own in I. subst u. pose proof dv_isp as Q. rewrite (proj2 (nonop_spec _ N0)) in Q. discriminate Q. Qed.
Lemma dv_ty : forall u y, vok u = true -> T u = T v -> In y (vs u) -> raw_ (tlookup (vars ti') y).
Proof. intros u y Vu E I. rewrite (Tv' u y Vu I). destruct (vty_in u y I) as (i & _ & A). rewrite E, dv_vcs in A. destruct i as [|i]; [injection A as <-; reflexivity|destruct i; discriminate A]. Qed.
Lemma dv_pl : forall p, pok p = true -> ~ In x (pl_vars (rpl vs p)).
Proof. induction p as [o q|u q|d IH q]; intros H J; cbn [rpl pl_vars pok] in *; [destruct J|destruct J as [E|[]]; exact (dv_rn u H E)|]. apply andb_prop in H as [H _]. exact (IH H J). Qed.
Lemma dv_args : forall (cn:nat -> nat -> nat) ps as_, length as_ = length ps -> forallb (fun ap => agree (T (fst ap)) (snd (snd ap))) (combine as_ ps) = true ->
  forall q, In (q,x) (combine (flat_map (fun pt => map (fun i => (cn (fst pt) i, nth i (vcs (snd pt)) TInt)) (seq 0 (length (vcs (snd pt))))) ps) (flat_map vs as_)) -> raw_ (Some (snd q)).
Proof. intros cn ps. induction ps as [|[p t] ps IH]; intros as_ L A q I; destruct as_ as [|a as_]; try discriminate L; [destruct I|].
  cbn [forallb combine fst snd] in A. apply andb_prop in A as [A1 A2]. injection L as L. cbn [flat_map fst snd] in I.
  rewrite combine_app in I by (rewrite length_map, length_seq, vs_len; symmetry; exact (agree_len _ _ A1)). apply in_app_iff in I as [I|I]; [|exact (IH as_ L A2 q I)].
  pose proof (in_combine_r _ _ _ _ I) as J. apply dv_own in J. subst a. rewrite (dv_agree _ A1), dv_vcs in I. apply in_combine_l in I. cbn in I. destruct I as [<-|[]]. reflexivity. Qed.
Lemma dv_ret : forall us i, (forall k u, nth_error us k = Some u -> exists t, ret_ty rett (i+k) = Some t /\ agree (T u) t = true) ->
  forall k, nth_error (flat_map vs us) k = Some x -> raw_ (ret_ty rett' (length (flat_map (fun t => map snd (fcs t)) (firstn i (ret_tys rett))) + k)).
Proof. induction us as [|u us IH]; intros i H k E; [destruct k; discriminate E|]. destruct (H 0 u eq_refl) as (t & Et & Ag). rewrite Nat.add_0_r in Et. unfold ret_ty in Et.
  assert (Lf : length (map snd (fcs t)) = length (vs u)) by (rewrite length_map, cs_len, vs_len; symmetry; exact (agree_len _ _ Ag)).
  cbn [flat_map] in E. destruct (Nat.lt_ge_cases k (length (vs u))) as [L|L].
  - rewrite nth_error_app1 in E by exact L. pose proof (dv_own _ (nth_error_In _ _ E)) as ->. unfold ret_ty. rewrite Ret, (nth_flat _ _ _ _ _ t k Et) by (rewrite Lf; exact L).
    rewrite (dv_agree _ Ag). pose proof dv_tau as Tw. rewrite vs_len, dv_vcs in L. cbn in L. assert (k = 0) as -> by lia. unfold fcs, dat in *. destruct (par (T v)) as [[l|c0]|]; try discriminate Dv. exact Tw.
  - rewrite nth_error_app2 in E by exact L. specialize (IH (S i)).
    assert (Es : length (flat_map (fun t => map snd (fcs t)) (firstn i (ret_tys rett))) + length (vs u) = length (flat_map (fun t => map snd (fcs t)) (firstn (S i) (ret_tys rett)))).
    { assert (F : firstn (S i) (ret_tys rett) = firstn i (ret_tys rett) ++ [t]).
      { clear - Et. revert i Et. induction (ret_tys rett) as [|y l IH]; intros i E; [destruct i; discriminate E|]. destruct i; [injection E as ->; reflexivity|]. cbn [firstn app]. f_equal. exact (IH i E). }
      rewrite F, flat_map_app, length_app. cbn [flat_map]. rewrite app_nil_r, Lf. reflexivity. }
    specialize (IH ltac:(intros m w Em; destruct (H (S m) w Em) as (t' & A & B); exists t'; split; [rewrite <- A; f_equal; lia|exact B]) _ E). rewrite <- Es in IH.
    replace (length (flat_map (fun t => map snd (fcs t)) (firstn i (ret_tys rett))) + k) with (length (flat_map (fun t => map snd (fcs t)) (firstn i (ret_tys rett))) + length (vs u) + (k - length (vs u))) by lia. exact IH. Qed.
Lemma off_leaf : forall s m, simp s -> leaf_ok s = true -> heads s -> In m (ins s) -> off1 x P' ti' rett' m.
Proof. intros s m Sm L Hs Im. destruct s as [u t|p|p|u k p|u w|u p|p w|w|u|u|u w|u c0|u k r|m0 p|a b|a|a|us|d f a|r q|r q w|u k r q|w|u t|xl xb|xe]; try destruct Sm; cbn [ins] in Im; cbn [leaf_ok] in L;
    try (destruct Im as [<-|[]]; exact Logic.I).
  - destruct Im as [<-|[]]. apply andb_prop in L as [A B]. right. split; [exact (dv_rn u A)|exact (dv_pl p B)].
  - apply in_map_iff in Im as ([y z] & <- & I). apply andb_prop in L as [L C]. apply andb_prop in L as [A B]. cbn [fst snd off1]. intros ->.
    pose proof (dv_own _ (in_combine_r _ _ _ _ I)) as ->. exact (dv_ty u y A (dv_agree _ C) (in_combine_l _ _ _ _ I)).
  - apply andb_prop in L as [L _]. apply andb_prop in L as [_ B]. destruct (dat u); [destruct Im as [<-|[<-|[]]]; exact Logic.I|]. apply in_app_iff in Im as [Im|Im].
    + destruct (isp (T u) && i_lw N p); [destruct Im as [<-|[]]; exact Logic.I|destruct Im].
    + apply in_map_iff in Im as (z & <- & _). cbn [off1]. rewrite ext_vars. exact (dv_pl p B).
  - apply andb_prop in L as [L _]. apply andb_prop in L as [_ B]. destruct (dat w) eqn:D; [destruct Im as [<-|[]]; exact Logic.I|]. apply in_app_iff in Im as [Im|Im].
    + apply in_map_iff in Im as ([y z] & <- & I). cbn [off1 fst snd]. rewrite ext_vars. split; [exact (dv_pl p B)|]. intros ->. pose proof (dv_own _ (in_combine_l _ _ _ _ I)) as ->. congruence.
    + destruct (isp (T w) && i_sw N p); [destruct Im as [<-|[]]; exact Logic.I|destruct Im].
  - destruct Im as [<-|[]]. exact (dv_rn w L).
  - destruct Im as [<-|[]]. exact (dv_rn u L).
  - destruct Im as [<-|[]]. cbn [off1]. intros i I. apply in_enum in I. apply (dv_ret us 0); [|exact I]. intros k u E. rewrite forallb_forall in L. specialize (L (k,u) (proj2 (in_enum us k u) E)). cbn [fst snd] in L.
    apply andb_prop in L as [_ B]. cbn [Nat.add]. destruct (ret_ty rett k) as [t|]; [exists t; auto|discriminate B].
  - destruct Im as [<-|[]]. cbn [off1]. intros h' q Eh' I. destruct (find_fn P f) as [h|] eqn:Eh; [|rewrite andb_false_r in L; discriminate L]. apply andb_prop in L as [_ L]. apply andb_prop in L as [Ln Ag]. apply Nat.eqb_eq in Ln.
    destruct (Hs f (or_introl eq_refl) h Eh) as (h2 & cn & E2 & Ps & _). rewrite E2 in Eh'. injection Eh' as <-. rewrite Ps in I. exact (dv_args cn (params h) a Ln Ag q I).
  - destruct (dat w); [destruct Im as [<-|[]]|apply in_map_iff in Im as (z & <- & _)]; exact Logic.I.
  - destruct (dat u); [destruct Im as [<-|[<-|[]]]|apply in_map_iff in Im as (z & <- & _)]; exact Logic.I.
  - destruct (obj w); [destruct Im as [<-|[]]; exact Logic.I|]. apply in_map_iff in Im as (z & <- & _). exact Logic.I. Qed.
Theorem off_all : forall s, body_ok s = true -> heads s -> offl x P' ti' rett' (ins s).
Proof.
  assert (L : forall l, Forall (fun s => body_ok s = true -> heads s -> offl x P' ti' rett' (ins s)) l -> forallb body_ok l = true -> headl l -> offl x P' ti' rett' (insl l)).
  { intros l H. induction H as [|s r Hs _ IH]; intros B Hl; [exact Logic.I|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. destruct (headl_cons _ _ Hl) as [H1 H2]. apply (proj2 (offl_app x P' ti' rett' (ins s) (insl r))). split; [exact (Hs B1 H1)|exact (IH B2 H2)]. }
  apply (stmt_ind_l (fun s => body_ok s = true -> heads s -> offl x P' ti' rett' (ins s))). intro s.
  assert (Lf : simp s -> body_ok s = true -> heads s -> offl x P' ti' rett' (ins s)).
  { intros Sm B Hs. rewrite (leaf_of s Sm) in B. apply offl_all. intros m Im. pose proof (off_leaf s m Sm B Hs Im) as O. pose proof (ins_simp s m Sm Im) as Q. destruct m; try destruct Q; exact O. }
  destruct s; try (apply Lf; exact I); clear Lf.
  - intros Ha Hb B Hs. cbn [body_ok] in B. apply andb_prop in B as [B1 B2]. destruct (heads_if _ _ Hs) as [H1 H2]. rewrite ins_if. split; [split; [exact (L a Ha B1 H1)|exact (L b Hb B2 H2)]|exact Logic.I].
  - intros Ha B Hs. rewrite ins_loop. split; [exact (L b Ha B (heads_loop _ Hs))|exact Logic.I].
  - intros Ha B Hs. rewrite ins_blk. split; [exact (L b Ha B (heads_blk _ Hs))|exact Logic.I].
  - intros _ _. apply offl_all. intros m Im. cbn [ins] in Im. apply in_map_iff in Im as (z & <- & _). exact Logic.I.
  - intros Ha B Hs. rewrite ins_lab. split; [exact (L b Ha B (heads_lab _ _ Hs))|exact Logic.I]. Qed.
End Data.
(** no reference goes through a variable that stands for data *)
Theorem data_off : forall l, forallb body_ok l = true -> headl l -> forall v x, nev v -> In x (vs v) -> carries (tlookup (vars ti') x) = false /\ offl x P' ti' rett' (insl l).
Proof. intros l B Hl v x [Vv [c Dv]] Ix. split; [exact (dv_ty v c Dv v x Vv eq_refl Ix)|].
  induction l as [|s r IH]; [exact Logic.I|]. cbn [forallb] in B. apply andb_prop in B as [B1 B2]. destruct (headl_cons _ _ Hl) as [H1 H2]. apply (proj2 (offl_app x P' ti' rett' (ins s) (insl r))). split; [exact (off_all v c x Dv Ix s B1 H1)|exact (IH B2 H2)]. Qed.
End Typed.
End Body.

(* ====================== the names and the types of the instance ====================== *)
(** the types that the declarations of a body give, and its objects *)
Fixpoint dts (s:stmt) : list (nat*ty) :=
  match s with SDecl v t => [(v, res_ty t)] | SIf a b => flat_map dts a ++ flat_map dts b | SLoop b | SBlk b | SLab _ b => flat_map dts b | _ => [] end.
Fixpoint obs (s:stmt) : list (nat*ty) :=
  match s with SObj v t => [(v, t)] | SIf a b => flat_map obs a ++ flat_map obs b | SLoop b | SBlk b | SLab _ b => flat_map obs b | _ => [] end.
Definition keys (e:list (nat*ty)) : list nat := map fst e.
(** every variable that a statement defines is declared before it *)
Fixpoint ord (s:stmt) (seen:list nat) : bool :=
  let go := fix go (l:list stmt) (seen:list nat) : bool := match l with [] => true | x::r => ord x seen && go r (seen ++ keys (dts x)) end in
  match s with
  | SIf a b => go a seen && go b (seen ++ keys (flat_map dts a)) | SLoop b | SBlk b | SLab _ b => go b seen
  | _ => forallb (fun v => smem_ v seen) (st_defs s) end.
Fixpoint ordl (l:list stmt) (seen:list nat) : bool := match l with [] => true | x::r => ord x seen && ordl r (seen ++ keys (dts x)) end.
Lemma ord_go : forall l seen, (fix go (l:list stmt) (seen:list nat) : bool := match l with [] => true | x::r => ord x seen && go r (seen ++ keys (dts x)) end) l seen = ordl l seen.
Proof. induction l as [|x r IH]; intro seen; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma ord_if : forall a b seen, ord (SIf a b) seen = ordl a seen && ordl b (seen ++ keys (flat_map dts a)). Proof. intros. cbn [ord]. rewrite !ord_go. reflexivity. Qed.
Lemma ord_blk : forall b seen, ord (SBlk b) seen = ordl b seen. Proof. intros. cbn [ord]. rewrite !ord_go. reflexivity. Qed.
Lemma ord_loop : forall b seen, ord (SLoop b) seen = ordl b seen. Proof. exact ord_blk. Qed.

Lemma look_in : forall (e:tenv) v, In v (keys e) <-> tlookup e v <> None.
Proof. induction e as [|[a t] e IH]; intro v; [split; [intros []|intro H; exact (H eq_refl)]|]. cbn. destruct (Nat.eqb_spec a v) as [->|N0]; [split; [discriminate|auto]|]. rewrite <- IH. tauto. Qed.
Lemma tadd_old : forall e v t, In v (keys e) -> tadd e v t = e.
Proof. intros e v t H. apply look_in in H. unfold tadd. destruct (tlookup e v); [reflexivity|congruence]. Qed.
Lemma tadd_new : forall e v t, ~ In v (keys e) -> tadd e v t = e ++ [(v,t)].
Proof. intros e v t H. rewrite look_in in H. unfold tadd. destruct (tlookup e v); [exfalso; apply H; discriminate|reflexivity]. Qed.
Lemma tadd_fold : forall l e, (forall x, In x (map fst l) -> In x (keys e)) -> fold_left (fun e xt => tadd e (fst xt) (snd xt)) l e = e.
Proof. induction l as [|[x t] l IH]; intros e H; [reflexivity|]. cbn [fold_left fst snd]. rewrite tadd_old by (apply H; left; reflexivity). apply IH. intros y I. apply H. right. exact I. Qed.
Definition inferred (Q:prog) (s:stmt) : Prop := forall ti seen, ord s seen = true -> (forall v, In v seen -> In v (keys (vars ti))) -> NoDup (keys (dts s)) -> NoDup (keys (obs s)) ->
  (forall v, In v (keys (dts s)) -> ~ In v (keys (vars ti))) -> (forall v, In v (keys (obs s)) -> ~ In v (keys (objs ti))) ->
  vars (infer_s Q s ti) = vars ti ++ dts s /\ objs (infer_s Q s ti) = objs ti ++ obs s.
Lemma nodup_split : forall (A:Type) (a b:list A), NoDup (a ++ b) -> NoDup a /\ NoDup b /\ (forall x, In x a -> In x b -> False).
Proof. intros A a. induction a as [|x a IH]; intros b H; [split; [constructor|]; split; [exact H|intros ? []]|]. cbn [app] in H. apply NoDup_cons_iff in H as [H1 H2]. destruct (IH b H2) as (A1 & A2 & A3).
  split; [constructor; [intro I; apply H1, in_app_iff; left; exact I|exact A1]|]. split; [exact A2|]. intros y [<-|I] J; [apply H1, in_app_iff; right; exact J|exact (A3 y I J)]. Qed.
Lemma keys_app : forall a b, keys (a ++ b) = keys a ++ keys b. Proof. intros. apply map_app. Qed.
Lemma infer_l : forall Q l, Forall (inferred Q) l -> forall ti seen, ordl l seen = true -> (forall v, In v seen -> In v (keys (vars ti))) -> NoDup (keys (flat_map dts l)) -> NoDup (keys (flat_map obs l)) ->
  (forall v, In v (keys (flat_map dts l)) -> ~ In v (keys (vars ti))) -> (forall v, In v (keys (flat_map obs l)) -> ~ In v (keys (objs ti))) ->
  vars (infer_b Q l ti) = vars ti ++ flat_map dts l /\ objs (infer_b Q l ti) = objs ti ++ flat_map obs l.
Proof. intros Q l H. induction H as [|s r Hs _ IH]; intros ti seen O Sn N1 N2 F1 F2; [cbn; rewrite !app_nil_r; auto|]. cbn [ordl] in O. apply andb_prop in O as [O1 O2].
  cbn [flat_map infer_b] in *. rewrite keys_app in N1, N2, F1, F2. destruct (nodup_split _ _ _ N1) as (A1 & A2 & A3). destruct (nodup_split _ _ _ N2) as (B1 & B2 & B3).
  destruct (Hs ti seen O1 Sn A1 B1 (fun v I => F1 v (proj2 (in_app_iff _ _ _) (or_introl I))) (fun v I => F2 v (proj2 (in_app_iff _ _ _) (or_introl I)))) as [E1 E2].
  destruct (IH (infer_s Q s ti) (seen ++ keys (dts s)) O2) as [E3 E4]; try assumption.
  - intros v I. rewrite E1, keys_app. apply in_app_iff. apply in_app_iff in I as [I|I]; [left; exact (Sn v I)|right; exact I].
  - intros v I J. rewrite E1, keys_app in J. apply in_app_iff in J as [J|J]; [exact (F1 v (proj2 (in_app_iff _ _ _) (or_intror I)) J)|exact (A3 v J I)].
  - intros v I J. rewrite E2, keys_app in J. apply in_app_iff in J as [J|J]; [exact (F2 v (proj2 (in_app_iff _ _ _) (or_intror I)) J)|exact (B3 v J I)].
  - rewrite E3, E4, E1, E2, <- !app_assoc. auto. Qed.
Lemma infer_if : forall Q a b ti, infer_s Q (SIf a b) ti = infer_b Q b (infer_b Q a ti).
Proof. intros. cbn [infer_s]. assert (G : forall l ti, (fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo := match l with [] => ti | s::r => go r (infer_s Q s ti) end) l ti = infer_b Q l ti) by (induction l as [|s l IH]; intro ti0; [reflexivity|cbn [infer_b]; apply IH]). rewrite !G. reflexivity. Qed.
Lemma infer_blk : forall Q b ti, infer_s Q (SBlk b) ti = infer_b Q b ti.
Proof. intros. change (infer_s Q (SBlk b) ti) with (infer_s Q (SIf [] b) ti). rewrite infer_if. reflexivity. Qed.
Lemma infer_all : forall Q s, inferred Q s.
Proof. intro Q. apply (stmt_ind_l (inferred Q)). intro s.
  assert (Nil : forall ti, vars ti = vars ti ++ [] /\ objs ti = objs ti ++ []) by (intro; rewrite !app_nil_r; auto).
  assert (D : forall ti v t (o:tenv) sr, In v (keys (vars ti)) -> vars (mkTI (tadd (vars ti) v t) (objs ti) sr) = vars ti ++ [] /\ objs (mkTI (tadd (vars ti) v t) (objs ti) sr) = objs ti ++ []).
  { intros ti v t _ sr I. cbn. rewrite tadd_old by exact I. rewrite !app_nil_r. auto. }
  destruct s as [v t|p|p|v k p|v w|v p|p w|w|v|v|v u|v c|v k r|m p|a b|b|b|us|d f a|r q|r q w|v k r q|w|v t|xl xb|xe];
    try (intros ti seen O Sn _ _ _ _; cbn [infer_s infer_leaf dts obs]; first [apply Nil|cbn [ord st_defs forallb] in O; rewrite andb_true_r in O; apply smem_iff in O; apply Sn in O;
      repeat (match goal with |- context [match ?x with _ => _ end] => destruct x end); first [apply Nil|apply D; [exact []|exact O]]]; fail).
  - intros ti seen O Sn _ _ _ F2. cbn [infer_s infer_leaf dts obs vars objs]. rewrite app_nil_r. split; [reflexivity|]. apply tadd_new. apply F2. left. reflexivity.
  - intros Ha Hb ti seen O Sn N1 N2 F1 F2. rewrite ord_if in O. apply andb_prop in O as [O1 O2]. rewrite infer_if. cbn [dts obs] in *. rewrite keys_app in N1, N2, F1, F2.
    destruct (nodup_split _ _ _ N1) as (A1 & A2 & A3). destruct (nodup_split _ _ _ N2) as (B1 & B2 & B3).
    destruct (infer_l Q a Ha ti seen O1 Sn A1 B1 (fun v I => F1 v (proj2 (in_app_iff _ _ _) (or_introl I))) (fun v I => F2 v (proj2 (in_app_iff _ _ _) (or_introl I)))) as [E1 E2].
    destruct (infer_l Q b Hb (infer_b Q a ti) _ O2) as [E3 E4]; try assumption.
    + intros v I. rewrite E1, keys_app. apply in_app_iff. apply in_app_iff in I as [I|I]; [left; exact (Sn v I)|right; exact I].
    + intros v I J. rewrite E1, keys_app in J. apply in_app_iff in J as [J|J]; [exact (F1 v (proj2 (in_app_iff _ _ _) (or_intror I)) J)|exact (A3 v J I)].
    + intros v I J. rewrite E2, keys_app in J. apply in_app_iff in J as [J|J]; [exact (F2 v (proj2 (in_app_iff _ _ _) (or_intror I)) J)|exact (B3 v J I)].
    + rewrite E3, E4, E1, E2, <- !app_assoc. auto.
  - intros Hb ti seen O Sn N1 N2 F1 F2. rewrite ord_loop in O. change (infer_s Q (SLoop b) ti) with (infer_s Q (SBlk b) ti). rewrite infer_blk. exact (infer_l Q b Hb ti seen O Sn N1 N2 F1 F2).
  - intros Hb ti seen O Sn N1 N2 F1 F2. rewrite ord_blk in O. rewrite infer_blk. exact (infer_l Q b Hb ti seen O Sn N1 N2 F1 F2).
  - intros ti seen O Sn _ _ _ _. cbn [infer_s infer_leaf dts obs]. destruct d as [|v rest]; [apply Nil|]. cbn [ord st_defs forallb] in O. apply andb_prop in O as [O1 O2]. apply smem_iff in O1.
    destruct (find_fn Q f) as [h|]; [|apply Nil]. destruct (ret h) as [t|]; [|apply Nil]. cbn [vars objs]. rewrite (tadd_old _ v) by (apply Sn, O1). rewrite tadd_fold; [apply Nil|].
    intros x I. apply in_map_iff in I as ([y u] & <- & I). apply in_combine_l in I. rewrite forallb_forall in O2. apply Sn, smem_iff. exact (O2 _ I).
  - intros ti seen O Sn _ _ F1 _. cbn [infer_s infer_leaf dts obs vars objs]. rewrite app_nil_r. split; [|reflexivity]. apply tadd_new. apply F1. left. reflexivity.
  - intros Hb ti seen O Sn N1 N2 F1 F2. change (ord (SLab xl xb) seen) with (ord (SBlk xb) seen) in O. rewrite ord_blk in O. change (infer_s Q (SLab xl xb) ti) with (infer_s Q (SBlk xb) ti). rewrite infer_blk. exact (infer_l Q xb Hb ti seen O Sn N1 N2 F1 F2).
Qed.
End WithTable.

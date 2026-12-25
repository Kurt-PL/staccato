(** Wf.v -- well-formed programmes: what the type rules of the language give the IR, and nothing that the reference rule is to decide.
    Every clause answers a way in which an ill-typed IR programme is no Kurt programme. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Lower Rule.
From Staccato Require Trace.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** specification §8.1: a type that has an exclusive reference as a constituent is not the referent type of [&] or [&mut] *)
Definition excl_struct (s:nat) : bool := excl_g members trank s.
Definition is_excl (t:option ty) : bool := match t with Some (TRef k _) => kx k | _ => false end.
(** a [$] is made, and an exclusive reference is moved out, only through exclusive references: every dereference of the place is through a [$] *)
Fixpoint excl_path (ti:tinfo) (pl:place) : bool :=
  match pl with
  | PObj _ _ => true
  | PThru v _ => is_excl (tlookup (vars ti) v)
  | PCell c _ => excl_path ti c && is_excl (place_ty ti c)
  end.
(** no dereference of a [%] reference (those accesses are not expressible) *)
Fixpoint managed_path (ti:tinfo) (pl:place) : bool :=
  match pl with
  | PObj _ _ => true
  | PThru v _ => match tlookup (vars ti) v with Some t => managed t | None => false end
  | PCell c _ => managed_path ti c && match place_ty ti c with Some t => managed t | None => false end
  end.
(** a reference permits a store where its store permission ([mut]) grants it: [&mut] and [$mut]; a [&] and a [$] permit none.  [storable] is this for a
    place: the reference nearest the object permits a store; where that reference is a [$mut] stored in a cell, the object expression that yields it
    is storable too.  A multi-assignment field (field mutability, airside only) permits a store through a [&] or a [$]: the lowering
    writes [KM] or [KX] for a reference whose referent type holds such a field ([Exclusions.v]; the rule reads no [mut]). *)
Definition permits (t:option ty) : bool := match t with Some (TRef (KX|KM) _) => true | _ => false end.
Fixpoint storable (ti:tinfo) (pl:place) : bool :=
  match pl with
  | PObj _ _ => true
  | PThru v _ => permits (tlookup (vars ti) v)
  | PCell c _ => match place_ty ti c with
                 | Some (TRef KM _) => true
                 | Some (TRef KX _) => storable ti c
                 | _ => false end
  end.
(** specification §8.7: "A load through a managed reference shall transfer no value."  A load of a [$] that goes through a reference gives no
    [$] holder (a decay to [&] or [&mut] is no transfer).  By name ([PObj]) a constituent may be moved out; loads through [%] are not in the IR *)
Definition by_name (pl:place) : bool := match pl with PObj _ _ => true | _ => false end.
Definition no_transfer_through (ti:tinfo) (v:nat) (pl:place) : bool :=
  negb (moves_ty (place_ty ti pl) (tlookup (vars ti) v) && negb (by_name pl)).
(** what is reached through a copyable reference ([&], [&mut]) is reached through a copy of it, and the IR writes that copy: a place with two
    dereferences through a copyable cell is a load and a place.  So [PCell] passes only [$] cells *)
Fixpoint x_cells (ti:tinfo) (pl:place) : bool :=
  match pl with
  | PCell c _ => x_cells ti c && is_excl (place_ty ti c) && excl_path ti c
  | _ => true end.
(** no place leads to a [$] through a [&] or [&mut].  The types of Kurt have no such place, a type parameter's constituents not being known in a generic
    body (specification 8.1, 4.10) *)
Definition x_seen (ti:tinfo) (pl:place) : bool := negb (is_excl (place_ty ti pl)) || excl_path ti pl.
Definition wf_place (ti:tinfo) (pl:place) : option ty :=
  if managed_path ti pl && x_cells ti pl && x_seen ti pl then place_ty ti pl else None.
Definition asg (a b:option ty) : bool := match a, b with Some x, Some y => ty_assignable x y | _, _ => false end.
Definition ref_of (k:kd) (t:ty) : option ty :=
  match t with TSt s => Some (TRef k s) | TInt => Some (TRef k sInt) | TRef _ _ => None end.
(** what has the type itself may be stored there *)
Lemma put_ty : forall v t, match v with Some u => ty_eqb u t | None => false end = true -> asg v (Some t) = true.
Proof. intros [u|] t H; [|discriminate H]. cbn [asg]. unfold ty_assignable. rewrite H. reflexivity. Qed.
Definition wf_stmt (P:prog) (ti:tinfo) (rt:option ty) (st:stmt) : bool :=
  let v_ := fun v => tlookup (vars ti) v in
  match st with
  | SObj _ t => match t with TSt _ => true | _ => false end
  (* a declaration of a struct variable records its type ([sres]), by which its leaves are typed *)
  | SDecl v t => match t with TSt _ => match tlookup (sres ti) v with Some u => ty_eqb u t | None => false end | _ => true end
  | SSetk p => match wf_place ti p with Some t => negb (is_ref t) | None => false end && storable ti p   (* a write of a value that holds no reference *)
  | SRead p => match wf_place ti p with Some _ => true | None => false end
  | SRef v k p => match wf_place ti p with
                  | Some t => asg (ref_of k t) (v_ v) && match k with KX => excl_path ti p && storable ti p | KN => excl_path ti p | KM => storable ti p | _ => true end
                  | None => false end
  | SCopy v w => asg (v_ w) (v_ v)
  | SLoad v p => match wf_place ti p with
                 | Some t => asg (Some t) (v_ v) && no_transfer_through ti v p
                             && match t, v_ v with TRef KX _, Some (TRef KM _) => storable ti p | _, _ => true end
                 | None => false end
  | SStore p w => asg (v_ w) (wf_place ti p) && storable ti p
  | SGst w => asg (v_ w) (Some global_ty)
  | SGld v => asg (Some global_ty) (v_ v)
  | SLit v => asg (Some (TRef KS sN)) (v_ v)
  | SUnm v w => match v_ w, v_ v with Some (TRef _ _), Some (TRef KR _) => true | _, _ => false end   (* the referent type is that of the target *)
  (* data: an int, or a [%] address (which the books do not hold) *)
  | SRSet r q => match v_ r with Some (TRef KR s) => match walk_path (TSt s) q with Some t => negb (ref_nonraw t) | None => false end | _ => false end
  (* a value of the stored type: a decay is written before *)
  | SRPut r q w => match v_ r with Some (TRef KR s) => match walk_path (TSt s) q with Some (TRef k s2) => managed (TRef k s2) && match v_ w with Some t => ty_eqb t (TRef k s2) | None => false end | _ => false end | _ => false end
  | SRTake v k r q => match v_ r, v_ v with Some (TRef KR s), Some (TRef k' s') => match walk_path (TSt s) q with Some (TRef k0 s2) => managed (TRef k0 s2) && managed (TRef k s2) && kd_eqb k k' && Nat.eqb s2 s' | _ => false end | _, _ => false end
  | SRaw v s => match v_ v with Some (TRef KR s') => Nat.eqb s s' | _ => false end
  | SMng v k r => match v_ r, v_ v with Some (TRef KR s), Some (TRef k' s') => kd_eqb k k' && Nat.eqb s s' | _, _ => false end
  (* one variable per leaf of the result, in leaf order; a function without a result returns the empty list *)
  | SRet vs => Nat.eqb (length vs) (length (ret_tys rt)) && forallb (fun p => asg (v_ (fst p)) (Some (snd p))) (combine vs (ret_tys rt))
  | SCall dsts g args =>
      match find_fn P g with
      | None => false
      (* the receivers of one invocation are pairwise different: a condition on the form of the lowering ([SameReceiverCounterex.v]) *)
      | Some h => nodup_b dsts && (Nat.eqb (length args) (length (params h))
                  && forallb (fun p => asg (v_ (fst p)) (Some (snd (snd p)))) (combine args (params h))
                  && Nat.leb (length dsts) (length (ret_tys (ret h))) && forallb (fun p => asg (Some (snd p)) (v_ (fst p))) (combine dsts (ret_tys (ret h)))) end
  | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => true
  | SKill _ | SExit _ => true
  (* a whole write or transfer goes by a path that permits stores, as [SStore] does *)
  | SAcc m p => match wf_place ti p with Some _ => true | None => false end && match m with AR => true | _ => storable ti p end
  end.
Definition wf_fn (P:prog) (g:fn) : bool :=
  let ti := infer P g in
  forallb (wf_stmt P ti (ret g)) (body_all (body g)).
(** a name is declared before it is mentioned (an uninitialized object is not read: in the IR no statement mentions a name before its declaration).
    Without this a body judged alone and the same body unfolded give an undeclared name different birth places *)
Fixpoint dbu (st:stmt) (ds:list nat) : bool * list nat :=
  let go := fix go (l:list stmt) (ds:list nat) : bool * list nat :=
    match l with [] => (true, ds) | s::r => let '(a,ds) := dbu s ds in let '(b,ds) := go r ds in (a && b, ds) end in
  match st with
  | SObj v _ | SDecl v _ => (true, v :: ds)
  | SIf x y => let '(a,ds) := go x ds in let '(b,ds) := go y ds in (a && b, ds)
  | SLoop c | SBlk c | SLab _ c => go c ds
  | _ => (forallb (fun v => isstatn v || smem_ v ds) (st_names st), ds) end.
Definition declared_fn (g:fn) : bool := fst (dbu (SBlk (body g)) (map fst (params g))).
(** a run starts from an evaluation root, which is a block or an initializer; it has no name and no statement invokes it.  [entry] is that
    body; so no statement of the programme calls it (and every subroutine is judged with its routes, without exception) *)
Definition root_uncalled (P:prog) (entry:nat) : bool := forallb (fun g => negb (smem_ entry (fn_calls g))) P.
(** no place of the programme names a view ([Trace.isview]): a view is a step that only an address got through [%] can have *)
Definition vf_path (p:list nat) : bool := Trace.viewfree p.
Fixpoint vf_place (pl:place) : bool := match pl with PObj _ p | PThru _ p => vf_path p | PCell c p => vf_place c && vf_path p end.
Fixpoint vf_stmt (s:stmt) : bool :=
  match s with
  | SSetk pl | SRead pl | SRef _ _ pl | SLoad _ pl | SStore pl _ | SAcc _ pl => vf_place pl
  | SIf a b => forallb vf_stmt a && forallb vf_stmt b
  | SLoop b | SBlk b | SLab _ b => forallb vf_stmt b
  | _ => true end.
Definition vf_fn (g:fn) : bool := forallb vf_stmt (body g).
(** well-formed: a lowering ([Lower.lowered]), every body well typed in its resolved form, the root without parameters and never called *)
Definition wf (P:prog) (entry:nat) : bool :=
  lowered P && forallb (wf_fn (map resolve_fn P)) (map resolve_fn P)
  && match find_fn P entry with Some g => match params g with [] => true | _ => false end | None => false end
  && root_uncalled (map resolve_fn P) entry && forallb declared_fn (map resolve_fn P) && forallb vf_fn (map resolve_fn P).
End WithTable.

(** Sem.v -- execution semantics and the violation predicates.  A deterministic interpreter over a stream of choices; "some path" is
    "some choice stream".  Loops are not capped; choice stream default 0 = leave the loop / take the then-branch.
    The reading of a violated lease: a write in the window of a lease, to a location that overlaps the lease's referent, through a reference
    that is not derived from the lease. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax.
From Staccato Require Trace.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- assoc-list helpers ---------- *)
Fixpoint alook {A} (l:list (nat*A)) (k:nat) : option A :=
  match l with [] => None | (a,x)::r => if Nat.eqb a k then Some x else alook r k end.
Fixpoint aset {A} (l:list (nat*A)) (k:nat) (x:A) : list (nat*A) :=
  match l with [] => [(k,x)] | (a,y)::r => if Nat.eqb a k then (a,x)::r else (a,y)::aset r k x end.
Fixpoint adel {A} (l:list (nat*A)) (k:nat) : list (nat*A) :=
  match l with [] => [] | (a,y)::r => if Nat.eqb a k then r else (a,y)::adel r k end.
Fixpoint peq (p q:fpath) : bool :=
  match p,q with [],[] => true | a::p',b::q' => Nat.eqb a b && peq p' q' | _,_ => false end.
Fixpoint pprefix (p q:fpath) : bool :=   (* p is a prefix of q *)
  match p,q with [],_ => true | a::p',b::q' => Nat.eqb a b && pprefix p' q' | _,_ => false end.
Fixpoint plook {A} (l:list (fpath*A)) (k:fpath) : option A :=
  match l with [] => None | (a,x)::r => if peq a k then Some x else plook r k end.
Fixpoint pset {A} (l:list (fpath*A)) (k:fpath) (x:A) : list (fpath*A) :=
  match l with [] => [(k,x)] | (a,y)::r => if peq a k then (a,x)::r else (a,y)::pset r k x end.
Fixpoint pdel {A} (l:list (fpath*A)) (k:fpath) : list (fpath*A) :=
  match l with [] => [] | (a,y)::r => if peq a k then r else (a,y)::pdel r k end.

(* ---------- values, objects, state ---------- *)
Definition loc := (nat * fpath)%type.
(** The static objects that a name reaches are separate runtime objects.  The objects of `static` are the objects 1 .. [litid]:
    1 is the cell G of `static`, the objects 2 .. [litid]-1 are the static objects of the names (the k-th one, named [Syntax.stn k], is the object
    [stid (stn k) = 2 + k] for k < [litid] - 2), and [litid] is the immortal object of the literals (it is 2 when no name is static).  [litid] is a
    constant of the run, so the number of static objects needs no field of its own; the object ids of the frame are above [litid] ([init_stn] starts
    [nid] there).  Two places overlap only where they lie in one object: the places of two different static objects do not overlap here. *)
Definition stid (o:nat) : nat := 2 + statk o.
Definition overlap (a b:loc) : bool :=
  Nat.eqb (fst a) (fst b) && (pprefix (snd a) (snd b) || pprefix (snd b) (snd a)).
(** families: a reference made by name from the object [o] is in the family [FN o]; a managed
    reference made from `%` by [mng] starts a fresh family [FM n].  Derivation keeps the family; a cell remembers the family
    that last stored into it, and a read through another family gives a value of a fresh [FM] family. *)
Inductive fam := FN (o:nat) | FM (n:nat).
Inductive val := VDead | VRef (k:kd) (l:loc) (lam:list nat) (f:fam).
Record obj := mkObj { alive : bool; cells : list (fpath*val); mngc : nat; named : bool; sby : list (fpath*fam) }.
(** no judgement reads [lend] or [lcid] *)
Record lease := mkLease { lbirth : nat; lloc : loc; lend : nat; lfam : fam;
                          lcid : option nat }.   (* lend = 0: none.  lcid: annotation only: [Some k] = born in the body span of the call run at tick k *)
Record st := mkSt {
  clk : nat; objt : list (nat*obj); nid : nat; gid : nat; litid : nat;
  leases : list (nat*lease); nl : nat;
  uses : list (nat*list nat*bool);  (* every use of a value: time, lease set, is it exclusive?  (strict = all; weak = exclusive only) *)
  writes : list (nat*loc*list nat*fam);
  dang : bool; prem : bool; ch : list nat;
  nm : nat; dangx : bool;
  otys : list (nat*ty) }.   (* the type each object was made with (ghost but for the type that whoever makes a managed reference from `%` vouches for, [vouches]) *)   (* nm: fresh-family counter; dangx: a dereference through an M family of a named object that has ended *)
(** [eti] = the static typing ([infer]) of the running function and [ert] = its declared result type.  They only tell the
    execution which static type a value is stored under (variable, parameter, result, cell), so that the kind of a value is the kind
    of that type (see [conv]); they are not changed by any statement. *)
(** why a frame stops: a [return] with the values of the leaves of the result, or an exit of a label *)
Inductive why := WRet (vs:list val) | WExit (l:nat).
(** a declaration entry of a scope: the identifier, and what the new binding hides (specification §4.18): the variable value, the object and the
    types that the identifier had where it was declared ([None]: it was not in force).  Leaving the scope ends the object bound to the identifier and
    binds the hidden things again. *)
Record dent := mkDent { dn : nat; dsv : option val; dso : option nat; dtv : option ty; dto : option ty; dts : option ty }.
Record env := mkEnv7 { ev : list (nat*val); eo : list (nat*nat); decl : list dent; ewhy : option why; eti : tinfo; ert : option ty }.
(** the values of the leaves of the result, once a [return] has run *)
Definition eret (e:env) : option (list val) := match ewhy e with Some (WRet vs) => Some vs | _ => None end.
(** the end of a block with the label [l]: an exit of [l] goes no further *)
Definition caught (l:nat) (w:option why) : option why := match w with Some (WExit k) => if Nat.eqb k l then None else w | _ => w end.
Definition at_label (l:nat) (e:env) : env := mkEnv7 (ev e) (eo e) (decl e) (caught l (ewhy e)) (eti e) (ert e).
Lemma eret_label : forall l e, eret (at_label l e) = eret e.
Proof. intros l e. unfold eret, at_label, caught. cbn [ewhy]. destruct (ewhy e) as [[vs|k]|]; [reflexivity| |reflexivity]. destruct (Nat.eqb k l); reflexivity. Qed.
Lemma caught_ret : forall l e vs, caught l (ewhy e) = Some (WRet vs) -> eret e = Some vs.
Proof. intros l e vs H. unfold eret, caught in *. destruct (ewhy e) as [[xs|k]|]; [injection H as ->; reflexivity|destruct (Nat.eqb k l); discriminate H|discriminate H]. Qed.
Lemma caught_none : forall l e, ewhy e = None -> caught l (ewhy e) = None.
Proof. intros l e H. rewrite H. reflexivity. Qed.
End WithTable.
Notation mkEnv a b c d t r := (mkEnv7 a b c d t r) (only parsing).
Section WithTable.
Context {TB:Table}.

(* ---------- state monad; None = abort (state kept so that [dang] survives) ---------- *)
Definition M (A:Type) := st -> option A * st.
Definition mret {A} (x:A) : M A := fun s => (Some x, s).
Definition mabort {A} : M A := fun s => (None, s).
Definition mbind {A B} (m:M A) (k:A -> M B) : M B :=
  fun s => match m s with (Some x, s') => k x s' | (None, s') => (None, s') end.
End WithTable.
Notation "x <- m ;; k" := (mbind m (fun x => k)) (at level 100, right associativity, m at next level).
Section WithTable.
Context {TB:Table}.
Definition mget : M st := fun s => (Some s, s).
Definition mmod (f:st -> st) : M unit := fun s => (Some tt, f s).
Definition tick : M nat :=
  fun s => (Some (S (clk s)), {| clk := S (clk s); objt := objt s; nid := nid s; gid := gid s; litid := litid s; leases := leases s; nl := nl s;
                                 uses := uses s; writes := writes s; dang := dang s; prem := prem s; ch := ch s; nm := nm s; dangx := dangx s; otys := otys s |}).
Definition set_objt (o:list (nat*obj)) : M unit := mmod (fun s => {| s with objt := o |}).
Definition add_use (b:bool) (t:nat) (lam:list nat) : M unit := mmod (fun s => {| s with uses := (t,lam,b)::uses s |}).
Definition add_write (t:nat) (l:loc) (lam:list nat) (f:fam) : M unit := mmod (fun s => {| s with writes := writes s ++ [(t,l,lam,f)] |}).
Definition set_prem : M unit := mmod (fun s => {| s with prem := true |}).
(** choose: pop the head of the stream (default 0) modulo n *)
Definition choose (n:nat) : M nat := fun s =>
  match ch s with
  | [] => (Some 0, s)
  | c::r => (Some (c mod n), {| s with ch := r |})
  end.
(** any number (the element that a selection picks: an array has any number of elements) *)
Definition choose_any : M nat := fun s =>
  match ch s with
  | [] => (Some 0, s)
  | c::r => (Some c, {| s with ch := r |})
  end.
(** any place: the address that an unmanaged reference gets from a cast, a reinterpretation or address arithmetic.  The run takes the place [l] itself,
    or any place of any object that there is; Kurt determines which, and a statement on every run holds of the one that it determines *)
Fixpoint any_fields (n:nat) : M fpath :=
  match n with 0 => mret [] | S m => f <- choose_any ;; r <- any_fields m ;; mret (f::r) end.
Definition any_place (l:loc) : M loc :=
  c <- choose_any ;; match c with 0 => mret l | S o => n <- choose_any ;; p <- any_fields n ;; mret (o, p) end.
(** a choice succeeds and changes the stream alone *)
Definition set_ch (s:st) (c:list nat) : st := {| s with ch := c |}.
Lemma choose_any_run : forall s, exists n c, choose_any s = (Some n, set_ch s c).
Proof. intros s. unfold choose_any. destruct (ch s) as [|c r] eqn:E; [exists 0, []|exists c, r; reflexivity]. unfold set_ch. rewrite <- E. destruct s; reflexivity. Qed.
Lemma any_fields_run : forall n s, exists p c, any_fields n s = (Some p, set_ch s c).
Proof. induction n as [|n IH]; intros s; cbn [any_fields].
  - exists [], (ch s). destruct s; reflexivity.
  - unfold mbind. destruct (choose_any_run s) as (f&c&->). destruct (IH (set_ch s c)) as (p&c'&->). exists (f::p), c'. reflexivity. Qed.
Lemma any_place_run : forall l s, exists p c, any_place l s = (Some p, set_ch s c).
Proof. intros l s. unfold any_place, mbind. destruct (choose_any_run s) as (n&c&->). destruct n as [|o]; [exists l, c; reflexivity|].
  destruct (choose_any_run (set_ch s c)) as (m&c1&->). destruct (any_fields_run m (set_ch (set_ch s c) c1)) as (p&c2&->). exists (o,p), c2. reflexivity. Qed.
(** ... and every place is one that some choice takes *)
Lemma any_fields_all : forall p s r, ch s = p ++ r -> any_fields (length p) s = (Some p, set_ch s r).
Proof. induction p as [|f p IH]; intros s r E; cbn [any_fields length app] in *.
  - unfold set_ch. rewrite <- E. destruct s; reflexivity.
  - unfold mbind, choose_any. rewrite E. rewrite (IH _ r) by reflexivity. reflexivity. Qed.
Lemma any_place_all : forall l o p s r, ch s = S o :: length p :: p ++ r -> any_place l s = (Some (o,p), set_ch s r).
Proof. intros l o p s r E. unfold any_place, mbind, choose_any. rewrite E. cbn [ch]. rewrite (any_fields_all p _ r) by reflexivity. reflexivity. Qed.
(** a fresh `M` family *)
Definition freshM : M fam := fun s => (Some (FM (S (nm s))), {| s with nm := S (nm s) |}).
Definition mkobj (nmd:bool) (t:ty) : M nat := fun s =>
  let i := S (nid s) in
  (Some i, {| s with objt := aset (objt s) i (mkObj true [] 0 nmd []); nid := i; otys := aset (otys s) i t |}).
Definition newlease (l:loc) (f:fam) : M nat :=
  b <- tick ;;
  fun s => let i := S (nl s) in
    (Some i, {| s with leases := aset (leases s) i (mkLease b l 0 f None); nl := i |}).
Definition getobj (i:nat) : M obj := fun s => match alook (objt s) i with Some o => (Some o, s) | None => (None, s) end.
(** modify one object (abort if absent) *)
Definition modobj (i:nat) (f:obj -> obj) : M unit := fun s =>
  match alook (objt s) i with
  | Some o => (Some tt, {| s with objt := aset (objt s) i (f o) |})
  | None => (None, s) end.
Definition kill (i:nat) : M unit := modobj i (fun o => {| alive := false; cells := cells o; mngc := mngc o; named := named o; sby := sby o |}).
Definition bump_mng (i:nat) : M unit := modobj i (fun o => {| alive := alive o; cells := cells o; mngc := S (mngc o); named := named o; sby := sby o |}).
(** store [v] into the cell [key] of [i] through the family [f] *)
Definition store_cell (i:nat) (key:fpath) (v:val) (f:fam) : M unit :=
  modobj i (fun o => {| alive := alive o; cells := pset (cells o) key v; mngc := mngc o; named := named o; sby := pset (sby o) key f |}).
(** remove the cell [key] and its family mark *)
Definition del_cell (i:nat) (key:fpath) : M unit :=
  modobj i (fun o => {| alive := alive o; cells := pdel (cells o) key; mngc := mngc o; named := named o; sby := pdel (sby o) key |}).

(* ---------- values ---------- *)
Definition vkind (v:val) := match v with VRef k _ _ _ => Some k | VDead => None end.
Definition vloc (v:val) : loc := match v with VRef _ l _ _ => l | VDead => (0,[]) end.
Definition vlam (v:val) : list nat := match v with VRef _ _ l _ => l | VDead => [] end.
Definition isX (v:val) := match v with VRef k _ _ _ => kx k | _ => false end.
(** the value [v] is transferred into a holder of the kind [tk] *)
Definition xfer (tk:option kd) (v:val) := match v with VRef k _ _ _ => is_transfer k tk | VDead => false end.
(** reading a variable is a use of the value it holds *)
Definition rd (e:env) (v:nat) (mv:bool) : M (val * env) :=
  match alook (ev e) v with
  | None | Some VDead => mabort
  | Some x =>
    t <- tick ;;
    _ <- add_use (isX x) t (vlam x) ;;
    mret (x, if andb mv (isX x) then mkEnv7 (aset (ev e) v VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e) else e) end.
Definition in_decl (e:env) (v:nat) : bool := existsb (fun d => Nat.eqb (dn d) v) (decl e).
Definition in_force (e:env) (v:nat) : bool :=
  in_decl e v || (match alook (ev e) v with Some _ => true | None => false end) || (match alook (eo e) v with Some _ => true | None => false end).
(** the kind of a value is the kind of the static type it is stored under.  [conv tk x] changes the kind of the reference [x]
    to [tk] where that is a decay ([kd_decays], specification §8.2.3) and leaves [x] as it is otherwise; a decay to `%` carries no lease
    (as [unm]: the reference of an unmanaged tribe is derived from nothing).  The family and the referent are kept. *)
Definition conv (tk:option kd) (x:val) : val :=
  match tk, x with
  | Some k', VRef k l lam f => if kd_decays k k' then VRef k' l (match k' with KR => [] | _ => lam end) f else x
  | _, _ => x end.
(** [rdt e v tk]: read [v] and convert the value to [tk]; the variable is left unmoved where the value decays
    (the operand of a decay is neither copied nor transferred, specification §8.7), moved where the result is still exclusive *)
Definition rdt (e:env) (v:nat) (tk:option kd) : M (val * env) :=
  match alook (ev e) v with
  | None | Some VDead => mabort
  | Some x =>
    t <- tick ;;
    _ <- add_use (isX x) t (vlam x) ;;
    mret (conv tk x, if xfer tk x then mkEnv7 (aset (ev e) v VDead) (eo e) (decl e) (ewhy e) (eti e) (ert e) else e) end.
(** the kind of the static type of a variable, of a place, and of the result of the running function *)
Definition tkind (o:option ty) : option kd := match o with Some (TRef k _) => Some k | _ => None end.
Definition vtk (e:env) (v:nat) : option kd := tkind (tlookup (vars (eti e)) v).
(** a name denotes its innermost binding in force; a static name, where no local binding of it is in force, the static object (the outermost scope) *)
Fixpoint ety (e:env) (pl:place) : option ty :=
  match pl with
  | PObj o p => if in_force e o then match tlookup (objs (eti e)) o with Some t => walk_path t p | None => None end else place_ty (eti e) pl
  | PThru _ _ => place_ty (eti e) pl
  | PCell c p => match ety e c with
                 | Some (TRef _ s) => if Nat.eqb s sInt then (match p with [] => Some TInt | _ => None end) else walk_path (TSt s) p
                 | _ => None end end.
Definition ptk (e:env) (pl:place) : option kd := tkind (ety e pl).
(** what whoever makes a managed reference from `%` vouches: the object part that the reference is to has the type of the reference.  A reference
    to an int may be made to any part that holds no managed reference. *)
Definition fits (c:nat) (t:ty) : bool :=
  ty_eqb t (if Nat.eqb c sInt then TInt else TSt c) || ty_eqb t (TSt c) || (Nat.eqb c sInt && negb (is_ref t)).
(** the place that the [%] reference [r] with the fields [q] denotes (the elements chosen by the run) *)
(** the object [o] holds a managed reference in a cell that the part [p] of it spans ([2 * o] is the object in the trace) *)
Definition hits_ref (o:nat) (cs:list (fpath*val)) (p:fpath) : bool :=
  existsb (fun c => match snd c with VRef KR _ _ _ => false | VRef _ _ _ _ => Trace.overlap (2 * o, fst c) (2 * o, p) | VDead => false end) cs.
Definition raw_ty (e:env) (r:nat) (q:fpath) : option ty :=
  match tlookup (vars (eti e)) r with Some (TRef _ s) => walk_path (TSt s) q | _ => None end.
Definition raw_tk (e:env) (r:nat) (q:fpath) : option kd := match raw_ty e r q with Some (TRef k _) => Some k | _ => None end.
Definition typed_cell (s:st) (l:loc) (t:option ty) : bool :=
  match t, alook (otys s) (fst l) with
  | Some t, Some T => match walk_path T (snd l) with Some u => ty_eqb u t | None => false end
  | _, _ => false end.
Definition vouches (e:env) (r:nat) (s:st) (l:loc) : bool :=
  match tlookup (vars (eti e)) r with
  | Some (TRef _ c) => match alook (otys s) (fst l) with
                       | Some T => match walk_path T (snd l) with Some t => fits c t && negb (negb (Trace.viewfree (snd l)) && ref_nonraw t) | None => false end
                       | None => false end
  | _ => false end.
Definition rtk (e:env) (i:nat) : option kd := tkind (ret_ty (ert e) i).
(** a dereference of an object whose storage has ended (no family makes it "outside the books") *)
Definition deadderef {A} : M A := fun s => (None, {| clk := clk s; objt := objt s; nid := nid s; gid := gid s; litid := litid s; leases := leases s; nl := nl s;
                                 uses := uses s; writes := writes s; dang := true; prem := prem s; ch := ch s; nm := nm s; dangx := dangx s; otys := otys s |}).
(** the dereference of the value [q] (a reference read from a variable or from a cell) with the path [p] behind it *)
Definition thru (q:val) (p:fpath) : M (loc * list nat * fam) :=
  match q with
  | VRef KR _ _ _ | VDead => mabort
  | VRef _ (oid,p0) lam f =>
      ob <- getobj oid ;;
      if alive ob then mret ((oid, p0 ++ p), lam, f) else deadderef end.
(** place resolution: location, lease set of the writer/deriver, and the family.
    An element selection [fE] in the path stands for the element chosen by the run (the choice stream, any element, field [elf i]);
    [res_old] is the resolution of a path that has already been resolved (no marker [fE] in it), and [res] first resolves the markers. *)
Fixpoint res_old (e:env) (pl:place) : M (loc * list nat * fam) :=
  match pl with
  | PObj o p => if in_force e o then match alook (eo e) o with Some oid => mret ((oid,p),[],FN oid) | None => mabort end
                else if isstatn o then (sg <- mget ;; if Nat.ltb (stid o) (litid sg) then mret ((stid o,p),[],FN (stid o)) else mabort)
                else mabort
  | PThru v p => q_e <- rd e v false ;; thru (fst q_e) p
  (* the reference stored in a cell is dereferenced where it stands: the access goes through the references the cell was
     reached through and through the stored one; the stored value is used *)
  | PCell c p =>
      le <- res_old e c ;;
      ob <- getobj (fst (fst (fst le))) ;;
      if negb (alive ob) then deadderef else
      match plook (cells ob) (snd (fst (fst le))) with
      | None | Some VDead => mabort
      | Some q =>
          t <- tick ;; _ <- add_use (isX q) t (vlam q) ;;
          r <- thru q p ;; mret (fst (fst r), snd (fst le) ++ snd (fst r), snd r) end end.
Fixpoint elems (p:fpath) : M fpath :=
  match p with
  | [] => mret []
  | f::r => if Nat.eqb f fE then (i <- choose_any ;; r' <- elems r ;; mret ((elf i)::r'))
            else (r' <- elems r ;; mret (f::r')) end.
(** the element choices of a place: innermost cell first *)
Fixpoint elems_pl (pl:place) : M place :=
  match pl with
  | PObj o p => p' <- elems p ;; mret (PObj o p')
  | PThru v p => p' <- elems p ;; mret (PThru v p')
  | PCell c p => c' <- elems_pl c ;; p' <- elems p ;; mret (PCell c' p') end.
Lemma elems_psim : forall p s q s1, elems p s = (Some q, s1) -> psim p q.
Proof.
  induction p as [|f r IH]; intros s q s1 H; cbn [elems] in H.
  - unfold mret in H. injection H as <- <-. exact I.
  - destruct (Nat.eqb f fE) eqn:Ef.
    + unfold mbind in H. destruct (choose_any s) as [[i|] s2] eqn:Ec; [|discriminate]. destruct (elems r s2) as [[r'|] s3] eqn:Er; [|discriminate].
      unfold mret in H. injection H as <- <-. apply Nat.eqb_eq in Ef. subst f.
      split; [right; split; [reflexivity|apply is_elf_elf]|exact (IH _ _ _ Er)].
    + unfold mbind in H. destruct (elems r s) as [[r'|] s2] eqn:Er; [|discriminate]. unfold mret in H. injection H as <- <-.
      split; [left; reflexivity|exact (IH _ _ _ Er)].
Qed.
Definition raw_base (e:env) (r:nat) : option loc := match alook (ev e) r with Some (VRef KR l _ _) => Some l | _ => None end.
Definition raw_loc_ (e:env) (r:nat) (q:fpath) (b:option loc) : M loc :=
  match b with Some l => q' <- elems q ;; mret (fst l, snd l ++ q') | None => mabort end.
Definition res (e:env) (pl:place) : M (loc * list nat * fam) :=
  pl' <- elems_pl pl ;; res_old e pl'.
Definition env_set (e:env) v x : env := mkEnv7 (aset (ev e) v x) (eo e) (decl e) (ewhy e) (eti e) (ert e).
(** types per binding: [eti] is keyed by the identifier and holds the type of the binding in force; a declaration overrides it and the end of the scope restores it *)
Fixpoint tput (l:tenv) (v:nat) (o:option ty) : tenv :=
  match l with
  | [] => match o with Some t => [(v,t)] | None => [] end
  | (a,t)::r => if Nat.eqb a v then match o with Some t' => (a,t')::r | None => tput r v None end else (a,t)::tput r v o end.
Definition ti_put (ti:tinfo) (v:nat) (tv to ts:option ty) : tinfo := mkTI (tput (vars ti) v tv) (tput (objs ti) v to) (tput (sres ti) v ts).
(** the frame declares its parameters: the identifier of a parameter has the types of its binding (the resolved number) *)
Fixpoint frame_put (I ti:tinfo) (ids bs:list nat) : tinfo :=
  match ids, bs with
  | p :: r, b :: r' => frame_put I (ti_put ti p (tlookup (vars I) b) (tlookup (objs I) b) (tlookup (sres I) b)) r r'
  | _, _ => ti end.
Definition frame_ti (P:prog) (g:fn) : tinfo := let I := infer P (resolve_fn g) in frame_put I I (map fst (params g)) (map fst (rparams g)).
(** a frame declares its parameters, holding nothing until a call binds them *)
Definition env_for (P:prog) (g:fn) : env := mkEnv (map (fun p => (fst p, VDead)) (params g)) [] [] None (frame_ti P g) (ret g).
(** what the identifier [v] means in [e] *)
Definition hidden_of (e:env) (v:nat) : dent :=
  mkDent v (alook (ev e) v) (alook (eo e) v) (tlookup (vars (eti e)) v) (tlookup (objs (eti e)) v) (tlookup (sres (eti e)) v).
(** [SDecl v t]: a new binding that holds nothing; what [v] meant is hidden.  [eti] is [v : res_ty t] (and, for a struct result, its recorded result type) *)
Definition decl_var (e:env) (v:nat) (t:ty) : env :=
  mkEnv7 (adel (ev e) v) (adel (eo e) v) (decl e ++ [hidden_of e v]) (ewhy e)
         (ti_put (eti e) v (Some (res_ty t)) None (match t with TSt _ => Some t | _ => None end)) (ert e).
(** [SObj v t]: always a new binding; what [v] meant is hidden *)
Definition decl_obj (e:env) (v i:nat) (t:ty) : env :=
  mkEnv7 (adel (ev e) v) (aset (eo e) v i) (decl e ++ [hidden_of e v]) (ewhy e) (ti_put (eti e) v None (Some t) None) (ert e).
(** [restore l k o]: the entry of [k] in [l] is [o] *)
Definition restore {A} (l:list (nat*A)) (k:nat) (o:option A) : list (nat*A) := match o with Some x => aset l k x | None => adel l k end.

(** a definition only assigns; where the name is not declared it is stuck.  The value bound to a variable is converted to the kind of the variable's
    static type ([conv]) *)
Definition define (e:env) (v:nat) (x:val) : M env :=
  if in_force e v then mret (env_set e v (conv (vtk e v) x)) else mabort.

Fixpoint mfold {A B} (f:A -> B -> M B) (l:list A) (b:B) : M B :=
  match l with [] => mret b | x::r => b' <- f x b ;; mfold f r b' end.

(** the parameters take the values of the arguments *)
Definition bind_params (l:list ((nat*ty)*val)) (acc:list (nat*val)) : list (nat*val) :=
  fold_left (fun m pv => aset m (fst (fst pv)) (snd pv)) l acc.

(** the type of new raw storage: the one that the run foresees *)
Definition raw_new (c t:nat) : ty := match t with 0 => if Nat.eqb c sInt then TInt else TSt c | S s => TSt s end.

(* ---------- execution ---------- *)
(** leaving a scope: the objects of the bindings declared in it end, innermost first, and what they hid is bound again *)
Definition unbind (e:env) (d:dent) : env :=
  mkEnv7 (restore (ev e) (dn d) (dsv d)) (restore (eo e) (dn d) (dso d)) (decl e) (ewhy e) (ti_put (eti e) (dn d) (dtv d) (dto d) (dts d)) (ert e).
Definition kill_decl (e:env) (n0:nat) : M env :=
  let ents := rev (skipn n0 (decl e)) in
  e' <- mfold (fun d e =>
          match alook (eo e) (dn d) with
          | Some oid => _ <- kill oid ;; mret (unbind e d)
          | None => mret (unbind e d) end) ents e ;;
  mret (mkEnv7 (ev e') (eo e') (firstn n0 (decl e')) (ewhy e') (eti e') (ert e')).

(* early return and exits: the rest of a list is skipped once there is a reason to stop *)
(** the leaf [i] of a struct result is put in the frame that returns; the exit takes the list of the callee *)
Definition retstop (s:stmt) (e:env) : bool := match ewhy e with Some _ => true | None => false end.
Lemma going : forall s e, retstop s e = false -> ewhy e = None.
Proof. intros s e H. unfold retstop in H. destruct (ewhy e); [discriminate H|reflexivity]. Qed.
Lemma eret_none : forall e, ewhy e = None -> eret e = None.
Proof. intros e H. unfold eret. rewrite H. reflexivity. Qed.

(** [return]: the leaves are read one after the other; the [i]-th is stored under the type of the [i]-th leaf of the result *)
Fixpoint rdrets (e:env) (i:nat) (vs:list nat) : M (list val * env) :=
  match vs with
  | [] => mret ([], e)
  | v :: r => xe <- rdt e v (tkind (ret_ty (ert e) i)) ;; yr <- rdrets (snd xe) (S i) r ;; mret (fst xe :: fst yr, snd yr)
  end.
(** the end of a call: each receiver takes its leaf *)
Fixpoint recvs (e:env) (xs:list nat) (rs:list val) : M env :=
  match xs, rs with
  | x :: xr, r :: rr => e2 <- define e x r ;; recvs e2 xr rr
  | _, _ => mret e
  end.
Fixpoint exec_s (P:prog) (fu:nat) (s:stmt) (e:env) : M env :=
  match fu with 0 => mabort | S f =>
  let go := fix go (l:list stmt) (e:env) {struct l} : M env :=
      match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end in
  match s with
  | SObj v t => i <- mkobj true t ;; mret (decl_obj e v i t)
  | SDecl v t => mret (decl_var e v t)
  | SSetk pl => le <- res e pl ;; t <- tick ;; _ <- add_write t (fst (fst le)) (snd (fst le)) (snd le) ;; mret e
  | SRead pl => _ <- res e pl ;; mret e
  | SRef v k pl =>
      le <- res e pl ;;
      ob <- getobj (fst (fst (fst le))) ;;
      if negb (alive ob) then deadderef else
      lam <- (match k with KX | KN => i <- newlease (fst (fst le)) (snd le) ;; mret (snd (fst le) ++ [i]) | KR => mret [] | _ => mret (snd (fst le)) end) ;;
      define e v (VRef k (fst (fst le)) lam (snd le))
  | SCopy v w => xe <- rdt e w (vtk e v) ;; define (snd xe) v (fst xe)
  | SLoad v pl =>
      le <- res e pl ;;
      ob <- getobj (fst (fst (fst le))) ;;
      if negb (alive ob) then deadderef else
      match plook (cells ob) (snd (fst (fst le))) with
      | None | Some VDead => mabort
      | Some cell0 =>
          t <- tick ;;
          (* a cell read into a variable of a weaker kind is a decay (neither a copy nor a transfer): the cell keeps its value.  A decay is a reference
             expression, so what it makes also goes through everything the cell was reached through ([snd (fst le)]).  A transfer empties the cell and is a
             write of it, by whatever way it is reached (the writer's references are [snd (fst le)]) *)
          cell' <- (match conv (vtk e v) cell0 with
                    | VRef k cl lam cf =>
                        if xfer (vtk e v) cell0 then
                          _ <- del_cell (fst (fst (fst le))) (snd (fst (fst le))) ;;
                          _ <- add_write t (fst (fst le)) (snd (fst le)) (snd le) ;;
                          mret (VRef k cl lam cf)
                        else mret (VRef k cl (if isX cell0 && match k with KR => false | _ => true end then lam ++ snd (fst le) else lam) cf)
                    | VDead => mret VDead end) ;;
          define e v cell' end
  (* a store of data through [%]: the memory of the model (references) is not changed, provided it hits no cell that holds a managed reference; else the run
     is flagged and stops *)
  | SRSet r q =>
      l <- raw_loc_ e r q (raw_base e r) ;; ob <- getobj (fst l) ;;
      if alive ob && negb (hits_ref (fst l) (cells ob) (snd l)) then mret e else (_ <- set_prem ;; mabort)
  (* the reference goes into the cell through [%]: it is the content of a fresh family there (whoever reads it by a name or a managed reference gets a
     reference of its own, vouched for).  The cell has to be one of that reference type ([Sem.typed_at_]) *)
  | SRPut r q w =>
      l <- raw_loc_ e r q (raw_base e r) ;; xe <- rdt e w (raw_tk e r q) ;; ob <- getobj (fst l) ;; sg <- mget ;;
      if alive ob && typed_cell sg l (raw_ty e r q) && Trace.viewfree (snd l) then
        (* what the cell gets is a reference made from [%]: it depends on nothing and is of a fresh family *)
        m <- freshM ;; _ <- store_cell (fst l) (snd l) (match fst xe with VRef k cl _ _ => VRef k cl [] m | VDead => VDead end) m ;; mret (snd xe)
      else (_ <- set_prem ;; mabort)
  | SRTake v k r q =>
      l <- raw_loc_ e r q (raw_base e r) ;; ob <- getobj (fst l) ;;
      if negb (alive ob) then (_ <- set_prem ;; mabort) else
      match plook (cells ob) (snd l) with
      | Some (VRef k0 cl _ _) =>
          if match k0 with KR => true | _ => false end then mabort else
          ob2 <- getobj (fst cl) ;;
          _ <- (if negb (alive ob2) then set_prem else mret tt) ;;
          sg <- mget ;;
          _ <- (if vouches e v sg cl then mret tt else _ <- set_prem ;; mabort) ;;
          _ <- bump_mng (fst cl) ;;
          m <- freshM ;; define e v (VRef k cl [] m)
      | _ => mabort end
  (* an access to a whole place.  A write and a transfer are writes for (S2); the cells are emptied, where they are, by the leaf statements *)
  | SAcc m pl => le <- res e pl ;; match m with
                                  | AR => mret e
                                  | _ => t <- tick ;; _ <- add_write t (fst (fst le)) (snd (fst le)) (snd le) ;; mret e end
  | SStore pl w =>
      xe <- rdt e w (ptk e pl) ;;
      le <- res (snd xe) pl ;;
      t <- tick ;; _ <- add_write t (fst (fst le)) (snd (fst le)) (snd le) ;;
      _ <- store_cell (fst (fst (fst le))) (snd (fst (fst le))) (fst xe) (snd le) ;;
      mret (snd xe)
  | SGst w =>
      xe <- rdt e w (tkind (Some global_ty)) ;; sg <- mget ;;
      t <- tick ;; _ <- add_write t (gid sg, []) [] (FN (gid sg)) ;;
      _ <- store_cell (gid sg) [] (fst xe) (FN (gid sg)) ;;
      mret (snd xe)
  | SGld v =>
      sg <- mget ;; ob <- getobj (gid sg) ;;
      if negb (alive ob) then deadderef else
      match plook (cells ob) [] with
      | None | Some VDead => mabort
      | Some c0 => define e v c0 end
  | SLit v => sg <- mget ;; define e v (VRef KS (litid sg,[]) [] (FN (litid sg)))
  (* an unmanaged reference made from any reference: to the same place, or, where the address is reinterpreted or calculated, to another *)
  | SUnm v w => xe <- rd e w false ;; l <- any_place (vloc (fst xe)) ;; m <- freshM ;; define (snd xe) v (VRef KR l [] m)
  (* storage where no object of a type lies: the run takes the type that the storage is written with first, any type of the table; before that write
     nothing reads it.  Without a choice it is the referent type of the [%] reference *)
  | SRaw v c => t <- choose_any ;; i <- mkobj false (raw_new c t) ;; define e v (VRef KR (i,[]) [] (FN i))
  | SMng v k r =>
      match alook (ev e) r with
      | None | Some VDead => mabort
      | Some x =>
          let oid := fst (vloc x) in
          ob <- getobj oid ;;
          (* a managed reference made from `%` needs a live object.  The rest of its honesty (at the moment of its making nothing that is used later overlaps
             it) speaks of later uses, so it is said of the whole run: [Honest.honest] *)
          _ <- (if negb (alive ob) then set_prem else mret tt) ;;
          (* and the object there is of the type of the reference: where it is not, the run is flagged and stops (an honest run goes on) *)
          sg <- mget ;;
          _ <- (match k with KR => mret tt | _ => if vouches e r sg (vloc x) then mret tt else _ <- set_prem ;; mabort end) ;;
          _ <- bump_mng oid ;;
          m <- freshM ;;
          lam <- (match k with KX | KN => i <- newlease (vloc x) m ;; mret [i] | _ => mret [] end) ;;
          define e v (VRef k (vloc x) lam m) end
  | SKill v => match alook (ev e) v with Some _ => mret (env_set e v VDead) | None => mret e end
  | SIf a b =>
      (* a branch is a scope (specification §7.1); what it declares directly is destroyed where it ends (as SBlk) *)
      let n0 := length (decl e) in
      c <- choose 2 ;; e1 <- (if Nat.eqb c 0 then go a e else go b e) ;; kill_decl e1 n0
  | SLoop b =>
      c <- choose 2 ;;
      if Nat.eqb c 1 then
        e1 <- exec_s P f (SBlk b) e ;; if retstop (SBlk b) e1 then mret e1 else exec_s P f (SLoop b) e1
      else mret e
  | SBlk b =>
      let n0 := length (decl e) in
      e1 <- go b e ;; kill_decl e1 n0
  | SRet vs => ye <- rdrets e 0 vs ;; mret (mkEnv7 (ev (snd ye)) (eo (snd ye)) (decl (snd ye)) (Some (WRet (fst ye))) (eti (snd ye)) (ert (snd ye)))
  | SLab l b => e1 <- exec_s P f (SBlk b) e ;; mret (at_label l e1)
  (* a Kurt [loop] leaves only by an exit, so no trace of §2.4 passes the point behind it: the execution stops there, nothing is destroyed and no
     invoker goes on.  Every other exit, one of a label that nothing catches too, leaves the scopes round it *)
  | SExit l => if Nat.eqb l never_lab then mabort else mret (mkEnv7 (ev e) (eo e) (decl e) (Some (WExit l)) (eti e) (ert e))
  | SCall dsts g args =>
      match find_fn P g with None => mabort | Some callee =>
      let rdargs := fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
          match l with [] => mret ([],e)
          | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end in
      ae <- rdargs args (params callee) e ;;
      let e1 := snd ae in
      (* each argument is put into its parameter as any value is: no reference is made by the call itself (a decay is made by [rdt]) *)
      let nv := bind_params (combine (params callee) (fst ae)) [] in
      ne <- go (body callee) (mkEnv nv [] [] None (frame_ti P callee) (ret callee)) ;;
      _ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
      match dsts with
      | [] => mret e1
      | _ :: _ => match eret ne with None => mabort | Some rs => recvs e1 dsts rs end end
      end
  end end.

(* ---------- the violation (S2): one reading, no exemption ---------- *)
(** the time of the last use, in the run, of a value that depends on the exclusive reference [i] *)
Definition last_use (U:list (nat*list nat*bool)) (i:nat) : nat :=
  fold_left (fun m u => if existsb (Nat.eqb i) (snd (fst u)) then Nat.max m (fst (fst u)) else m) U 0.
(** (lease, time) of every write that falls between the making of the exclusive reference and the last use of a value depending on it, overlaps its
    referent, and whose access did not go through it or anything made from it *)
Definition viol (s:st) : list (nat*nat) :=
  flat_map (fun il =>
    let i := fst il in let L := snd il in
    flat_map (fun w =>
      let '(tw,l,lam,wf) := w in
      if Nat.ltb (lbirth L) tw && Nat.ltb tw (last_use (uses s) i) && negb (existsb (Nat.eqb i) lam) && overlap l (lloc L) then [(i,tw)] else [])
      (writes s)) (leases s).

(** the number of static objects of a programme: one more than the largest index of a static name that its statements mention (no bound) *)
Fixpoint snum_pl (pl:place) : nat := match pl with PObj o _ => if isstatn o then S (statk o) else 0 | PThru _ _ => 0 | PCell c _ => snum_pl c end.
Fixpoint snum_stmt (st:stmt) : nat :=
  let go := fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (snum_stmt x) (go r) end in
  match st with
  | SSetk p | SRead p | SRef _ _ p | SLoad _ p | SStore p _ | SAcc _ p => snum_pl p
  | SIf a b => Nat.max (go a) (go b) | SLoop b | SBlk b | SLab _ b => go b
  | _ => 0 end.
Definition snum_prog (P:prog) : nat := fold_right (fun g r => Nat.max (fold_right (fun st r' => Nat.max (snum_stmt st) r') 0 (resolve_body g)) r) 0 P.
(** the objects of the static names: the k-th has the id 2 + k *)
Definition static_objs (n:nat) : list (nat*obj) := map (fun k => (2 + k, mkObj true [] 0 true [])) (seq 0 n).
Definition init_stn (n:nat) (chs:list nat) : st :=
  (* object 1 = G (the cell of `static`), objects 2 .. 1+n = the static objects of the names, object 2+n = the immortal object that literals designate; all named *)
  {| clk := 0; objt := (1, mkObj true [] 0 true []) :: static_objs n ++ [(2 + n, mkObj true [] 0 true [])]; nid := 2 + n; gid := 1; litid := 2 + n; leases := []; nl := 0;
     uses := []; writes := []; dang := false; prem := false; ch := chs; nm := 0; dangx := false;
     otys := (1, global_ty) :: map (fun k => (2 + k, stat_ty k)) (seq 0 n) ++ [(2 + n, TSt sN)] |}.
Definition run (P:prog) (entry fuel:nat) (chs:list nat) : option env * st :=
  match find_fn P entry with
  | None => (None, init_stn (snum_prog P) chs)
  | Some m => exec_s P fuel (SBlk (body m)) (env_for P m) (init_stn (snum_prog P) chs) end.
(** (S1) is the flag [dang]: an access through a managed reference whose referent has ended.  (S2) is [viol] of the state.  [mng_alive]: every
    managed reference made from `%` was made to a live object.  [honest] and [Unsafe] are in [Honest.v].
    Both properties are read off the state after [fuel], completed or not: uses, writes and references only accumulate, so every prefix is covered. *)
Definition ViolX (P:prog) (entry fuel:nat) (chs:list nat) : Prop := viol (snd (run P entry fuel chs)) <> [].
Definition Dangling (P:prog) (entry fuel:nat) (chs:list nat) : Prop := dang (snd (run P entry fuel chs)) = true.
Definition mng_alive (P:prog) (entry fuel:nat) (chs:list nat) : Prop := prem (snd (run P entry fuel chs)) = false.
(** boolean forms for [Compute] on examples and for search *)
Definition viol_b (P:prog) entry fuel chs : bool := match viol (snd (run P entry fuel chs)) with [] => false | _ => true end.
Definition dang_b P entry fuel chs : bool := dang (snd (run P entry fuel chs)).
Definition prem_b P entry fuel chs : bool := prem (snd (run P entry fuel chs)).
End WithTable.
(** the choices of a run in a hypothesis, made *)
Ltac made H :=
  repeat match type of H with
  | context [any_place ?l ?s] => let p := fresh "pl0" in let c := fresh "c0" in let E := fresh in destruct (any_place_run l s) as (p&c&E); rewrite E in H; clear E
  | context [choose_any ?s] => let n := fresh "n0" in let c := fresh "c0" in let E := fresh in destruct (choose_any_run s) as (n&c&E); rewrite E in H; clear E
  end; cbv beta iota in H.

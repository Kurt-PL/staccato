(** Syntax.v -- the intermediate representation: types, the table of structs, places, statements, functions, binding resolution and variable
    typing.  Names are [nat]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
Import ListNotations.
(** [t = v] by evaluation in the virtual machine, once, when the proof is closed: [vm_compute. reflexivity.] evaluates in the tactic and again there *)
Ltac vm_once := lazymatch goal with |- _ = ?v => vm_cast_no_check (eq_refl v) end.
Set Implicit Arguments.
Set Warnings "-register-all".
From Stdlib Require Import Cantor.
From Staccato Require Trace.

(* ---------- types ---------- *)
(* reference kinds: X = $mut, N = $ (both exclusive; only the first permits stores), M = &mut, S = &, R = % (raw) *)
Inductive kd := KX | KM | KS | KR | KN.
Definition kd_eqb (a b:kd) : bool :=
  match a,b with KX,KX|KM,KM|KS,KS|KR,KR|KN,KN => true | _,_ => false end.
(** the exclusive kinds *)
Definition kx (k:kd) : bool := match k with KX | KN => true | _ => false end.
(** struct codes are names of the table; two are reserved: [sN] is the referent type of the cell of `static` and of literals (it has no exclusive
    constituent, [t_cell]), [sInt] is the referent of a reference to an int (it has no field, [t_int]) *)
Definition sN := 0. Definition sInt := 4.
Inductive ty := TInt | TSt (s:nat) | TRef (k:kd) (s:nat).
(** Several static objects of several types: each static object that a name reaches is a separate
    runtime object ([Sem.stid]).  A name is static iff it is 999 modulo 1000; [stn k = 1000*k + 999] names the k-th static object.  The names of the locals
    of a programme are not 999 modulo 1000.  There is no bound on the number of static objects and no window: [stn] is injective and its values are the
    static names ([stn_statk]).  The k-th static object has the type [stat_ty k], which the table gives. *)
Definition isstatn (o:nat) : bool := Nat.eqb (o mod 1000) 999.
Definition statk (o:nat) : nat := o / 1000.
Definition stn (k:nat) : nat := 1000*k+999.
Lemma stn_statk : forall o, isstatn o = true -> stn (statk o) = o.
Proof. intros o H. unfold isstatn in H. apply Nat.eqb_eq in H. unfold stn, statk. pose proof (Nat.div_mod o 1000). lia. Qed.
Lemma statk_inj : forall o o', isstatn o = true -> isstatn o' = true -> statk o = statk o' -> o = o'.
Proof. intros o o' H H' E. rewrite <- (stn_statk o H), <- (stn_statk o' H'), E. reflexivity. Qed.
(** In the sample table (TableSample.v) the static objects have the types N, [$N, &N], Sub, G, int in turn.  The second (the struct of code 5) has a `$` field: a static object may have
    one, and no transfer is made out of it (specification §8.7).  The type L is no type of Kurt (it has a `$` field behind `&mut L`) and no static object has it. *)
Definition ty_eqb (a b:ty) : bool :=
  match a,b with
  | TInt,TInt => true | TSt s,TSt t => Nat.eqb s t
  | TRef k s,TRef l t => kd_eqb k l && Nat.eqb s t | _,_ => false end.
(** element fields: an element selection [fE] in a program path stands for the element chosen when the place is resolved; a resolved path has
    the field [elf i] (the cell of the element [i]).  There is no bound on [i]: an array has any number of elements *)
Definition fE := 9.
Definition is_elf (f:nat) : bool := (fE <=? f) && Nat.odd f.
Definition elf (i:nat) : nat := fE + 2 * i.
Lemma is_elf_elf : forall i, is_elf (elf i) = true.
Proof. intro i. unfold is_elf, elf, fE. apply andb_true_intro. split; [apply Nat.leb_le; lia|]. rewrite Nat.odd_add_mul_2. reflexivity. Qed.
Lemma is_elf_fE : is_elf fE = true.
Proof. reflexivity. Qed.

(* ---------- what a table of structs gives: the leaves, and what the language allows of a type ---------- *)
Definition members_of (fld:nat->nat->option ty) (nms:nat->list nat) (s:nat) : list (nat*ty) :=
  flat_map (fun f => match fld s f with Some t => [(f,t)] | None => [] end) (nms s).
Fixpoint leaves_g (mem:nat->list (nat*ty)) (n:nat) (t:ty) : list (list nat*ty) :=
  match t with
  | TSt s => match n with
             | 0 => []
             | S k => flat_map (fun ft => map (fun pt => (fst ft :: fst pt, snd pt)) (leaves_g mem k (snd ft))) (mem s) end
  | _ => [([], t)] end.
(** a struct value nests only structs of a lower rank, so [trank s + 2] steps of fuel list every leaf *)
Definition leaves_fuel_g (rnk:nat->nat) (t:ty) : nat := match t with TSt s => S (S (rnk s)) | _ => 1 end.
Definition excl_g (mem:nat->list (nat*ty)) (rnk:nat->nat) (s:nat) : bool :=
  existsb (fun x => match snd x with TRef k _ => kx k | _ => false end) (leaves_g mem (leaves_fuel_g rnk (TSt s)) (TSt s)).
(** specification §8.1: a type that has an exclusive reference as a constituent is not the referent type of a [&] or [&mut] that the source writes or an
    expression of it forms.  An instance of a generic body has such references, made in the body over a type parameter; so neither the table nor
    [Wf.wf] asks this of a type, and [Wf.x_cells] asks what is needed: no place goes to a [$] through a [&] *)
Definition wf_ty_g (mem:nat->list (nat*ty)) (rnk:nat->nat) (t:ty) : bool :=
  match t with TRef (KM|KS) s => negb (excl_g mem rnk s) | _ => true end.

(** The table: any finite or infinite map from (struct code, field) to a type.  Recursion through references is free; by-value nesting is well founded
    ([t_nest]); the struct of the literals has no [$] constituent ([t_cell]).  [tnames s] lists the fields of the struct
    [s] (the elements of an array by the one entry [fE]); all elements of one array have one type ([t_elem]) *)
Class Table := {
  tfield : nat -> nat -> option ty;
  tnames : nat -> list nat;
  trank : nat -> nat;
  tstat : nat -> ty;
  t_names : forall s f t, tfield s f = Some t -> In (if is_elf f then fE else f) (tnames s);
  t_elem : forall s f, is_elf f = true -> tfield s f = tfield s fE;
  t_nest : forall s f c, tfield s f = Some (TSt c) -> trank c < trank s;
  t_cell : excl_g (members_of tfield tnames) trank sN = false;
  t_int : forall f, tfield sInt f = None;
  (** where each place lies in its object ([Trace.Layout]): read only where two places are compared *)
  tlay : Trace.Layout
}.
#[global] Existing Instance tlay.

Section WithTable.
Context {TB:Table}.
Definition field_ty (s f:nat) : option ty := tfield s f.
Definition stat_ty (k:nat) : ty := tstat k.
Definition members (s:nat) : list (nat*ty) := members_of tfield tnames s.
Definition leaves_n (n:nat) (t:ty) : list (list nat*ty) := leaves_g members n t.
Definition leaves_fuel (t:ty) : nat := leaves_fuel_g trank t.
Definition leaves (t:ty) : list (list nat*ty) := leaves_n (leaves_fuel t) t.
Definition wf_ty (t:ty) : bool := wf_ty_g members trank t.
(** decay (specification §8.2.3): a reference decays to each other reference kind of the same
    referent type to which a cast from it is permitted without airside: X to N, M, S, R; N to S, R; M to S, R; S to R.  Nothing decays from R
    (a cast from `%` requires airside), nothing to an exclusive kind from a shared one, and nothing gains [mut]. *)
Definition kd_decays (a b:kd) : bool :=
  match a,b with
  | KX,KN | KX,KM | KX,KS | KX,KR | KN,KS | KN,KR | KM,KS | KM,KR | KS,KR => true
  | _,_ => false end.
(** [ty_assignable a b]: a value of type [a] may be stored where [b] is asked (specification §6.8) *)
(** the kind that a value of the kind [k] has where the kind [tk] is wanted, and whether it is transferred there: an exclusive reference that does
    not decay.  A decay is a reference expression; its operand stays *)
Definition kind_to (k:kd) (tk:option kd) : kd := match tk with Some k' => if kd_decays k k' then k' else k | None => k end.
Definition is_transfer (k:kd) (tk:option kd) : bool := match k, kind_to k tk with KX, KX | KN, KN => true | _, _ => false end.
Definition ty_assignable (a b:ty) : bool :=
  ty_eqb a b || match a,b with TRef k s, TRef l t => Nat.eqb s t && kd_decays k l | _,_ => false end.
(** the global cell of `static` holds a `&mut` to an [sN] (the type [infer] gives [SGld]) *)
Definition global_ty : ty := TRef KM sN.
Definition is_ref0 (t:ty) := match t with TRef _ _ => true | _ => false end.
Definition is_ref (t:ty) := match t with TSt _ => existsb (fun x => is_ref0 (snd x)) (leaves t) | _ => is_ref0 t end.
Definition nonraw_ref (t:ty) : bool := match t with TRef KR _ => false | TRef _ _ => true | _ => false end.
Definition ref_nonraw (t:ty) : bool := match t with TSt _ => existsb (fun x => nonraw_ref (snd x)) (leaves t) | _ => nonraw_ref t end.
Lemma members_int : members sInt = [].
Proof. unfold members, members_of. induction (tnames sInt) as [|f r IH]; [reflexivity|]. cbn [flat_map]. rewrite t_int, IH. reflexivity. Qed.
Lemma is_ref_int : is_ref (TSt sInt) = false.
Proof. unfold is_ref, leaves, leaves_fuel, leaves_n, leaves_fuel_g. cbn [leaves_g]. rewrite members_int. reflexivity. Qed.
End WithTable.

Section WithTable2.
Context {TB:Table}.
(* ---------- places and statements ---------- *)
Definition fpath := list nat.
Inductive place := PObj (o:nat) (p:fpath)   (* by name *)
                 | PThru (v:nat) (p:fpath)   (* through the reference held by v *)
                 | PCell (c:place) (p:fpath). (* the referent of the reference stored in the cell [c] (nothing is moved), then the fields [p] *)
(** the three accesses that [SAcc] makes: a read, a write, a transfer *)
Inductive amode := AR | AW | AV.
Inductive stmt :=
 | SObj (v:nat) (t:ty)
 | SSetk (p:place) | SRead (p:place)
 | SRef (v:nat) (k:kd) (p:place)
 | SCopy (v w:nat)
 | SLoad (v:nat) (p:place)
 | SStore (p:place) (w:nat)
 | SGst (w:nat) | SGld (v:nat) | SLit (v:nat)
 | SUnm (v w:nat)   (* the address of the reference [w], cast, reinterpreted or calculated with: a [%] reference of any referent type to any place *)
 | SRaw (v:nat) (s:nat)   (* storage where no object lies yet *)
 | SMng (v:nat) (k:kd) (r:nat)   (* a managed reference of the kind [k] made from the [%] reference [r] *)
 | SAcc (m:amode) (p:place)   (* an access to a whole place: what an operation on a composite value does besides what it does leaf by leaf *)
 | SIf (a b:list stmt)
 | SLoop (b:list stmt) | SBlk (b:list stmt)
 | SRet (vs:list nat)   (* one variable per reference leaf of the result, in leaf order; none where the function has no result *)
 | SCall (dsts:list nat) (f:nat) (args:list nat)   (* one receiver per leaf that is taken, in leaf order; none: the result is dropped *)
 | SRSet (r:nat) (q:list nat)   (* a store of data (no reference) through the [%] reference [r], at the fields [q] *)
 | SRPut (r:nat) (q:list nat) (w:nat)   (* the managed reference held by [w] stored through [%]: it leaves the books *)
 | SRTake (v:nat) (k:kd) (r:nat) (q:list nat)   (* a managed reference loaded through [%], as one of the kind [k]: a making from [%] *)
 | SKill (v:nat)  (* the variable [v] becomes invalid (VDead) if it is bound; a partial move invalidates the outermost object (specification §8.7); the analysis ignores it *)
(** [SDecl v t]: a new binding [v] of the declared type [t] that holds nothing yet (the declaration of a variable or of a temporary; [t] is the type of the reference it
    is to hold, or the struct type of a call result whose first reference leaf it is to hold) *)
| SDecl (v:nat) (t:ty)
(** [break], [continue] and [express] to a label.  [SLab l b] is the block [b]; an exit of the label [l] goes to its end ([break]: a label round the loop; [continue]:
    round its body; [express]: the label of its block, behind the store of the value into a binding declared outside it).  [SExit l] leaves every scope up to
    the innermost block of the label [l].  Where no block round it has that label it leaves the body, as a [return] without values does: so a loop of the
    language that is left only by an exit is [SLoop b] followed by the exit of a label that nothing has *)
 | SLab (l:nat) (b:list stmt) | SExit (l:nat).
Definition block := list stmt.
(** the label that says that control never comes here: an exit of it stops the execution where it stands ([Sem.exec_s]); no block has it.  It is
    what stands behind a [loop] of Kurt, which only its exits leave, so that no trace of §2.4 passes that point *)
Definition never_lab : nat := 0.

(** route slots: (param, layer) | (RET, layer) | static *)
Inductive slot := SlP (p l:nat) | SlRet (l:nat) | SlStatic.
Definition slot_eqb (a b:slot) : bool :=
  match a,b with
  | SlP p l,SlP q m => Nat.eqb p q && Nat.eqb l m
  | SlRet l,SlRet m => Nat.eqb l m | SlStatic,SlStatic => true | _,_ => false end.
(** [eroot] marks an evaluation root (no parameter, no result of the frame is asked of it).  It is a mark of the programme
    text, not a guess from the shape of the signature; and the translation passes it on; no check reads it.
    [mkFn] is the constructor without the mark. *)
Record fn := mkFn' { fname : nat; params : list (nat*ty); ret : option ty;
                    routes : option (list (slot*slot)); body : block; eroot : bool }.
Definition mkFn (n:nat) (ps:list (nat*ty)) (r:option ty) (ro:option (list (slot*slot))) (b:block) : fn := mkFn' n ps r ro b false.
Definition prog := list fn.
Definition find_fn (P:prog) (f:nat) : option fn := find (fun g => Nat.eqb (fname g) f) P.

(* ---------- binding resolution (specification §4.18) ---------- *)
(** The number of a variable or an object in the IR is its identifier.  The analysis works on bindings: [resolve_fn] gives every binding a number of its own, following the scopes of the
    text.  [vis] maps each identifier in force to its binding (restored where a scope ends, so an inner name hides and the outer one is directly visible again); [cnt] counts, over the
    whole function, the bindings made for an identifier.  The first binding of an identifier keeps the number, so a function without re-declaration is unchanged; a later declaration of
    it is numbered [bslot m v + (m+m)*k] ([m] = a multiple of 1000 above every bound number of the function).
    One rule serves every binding, the static ones included.  The static declarations are the outermost scope, so a static identifier has one binding already when the function
    begins ([cnt_of]); every local binding of it (object, variable, parameter) is a later one, and no later binding has a static number ([bslot]): in the resolved function a static
    number means the outermost binding and nothing else.  Parameters are bindings like any other ([b_params]). *)
Definition amap := list (nat*nat).
Fixpoint aget (l:amap) (k:nat) : option nat := match l with [] => None | (a,x)::r => if Nat.eqb a k then Some x else aget r k end.
Fixpoint aput (l:amap) (k x:nat) : amap := match l with [] => [(k,x)] | (a,y)::r => if Nat.eqb a k then (a,x)::r else (a,y)::aput r k x end.
Definition cnt_of (c:amap) (v:nat) : nat := match aget c v with Some n => n | None => if isstatn v then 1 else 0 end.
(** the residue class of the later bindings of [v]: [v] itself, or, for a static identifier, a multiple of 1000 above [m] (distinct static identifiers give distinct slots) *)
Definition bslot (m v:nat) : nat := if isstatn v then m + 1000 * statk v else v.
Definition buse (vis:amap) (v:nat) : nat := match aget vis v with Some b => b | None => v end.
Fixpoint busep (vis:amap) (pl:place) : place :=
  match pl with PObj o p => PObj (buse vis o) p | PThru v p => PThru (buse vis v) p | PCell c p => PCell (busep vis c) p end.
Definition bobj (m:nat) (vis cnt:amap) (v:nat) : nat * amap * amap :=
  let k := cnt_of cnt v in let b := bslot m v + (m+m)*k in (b, aput vis v b, aput cnt v (S k)).
Definition b_list (f:stmt -> amap -> amap -> list stmt * amap * amap) := fix go (l:list stmt) (vis cnt:amap) {struct l} : list stmt * amap :=
  match l with [] => ([], cnt)
  | s::r => let '(s', vis1, cnt1) := f s vis cnt in
            let '(r', cnt2) := go r vis1 cnt1 in (s' ++ r', cnt2) end.
Fixpoint b_stmt (m:nat) (st:stmt) (vis cnt:amap) {struct st} : list stmt * amap * amap :=
  let blk := b_list (b_stmt m) in
  let def := fun (v:nat) (k:nat -> stmt) => ([k (buse vis v)], vis, cnt) in
  let keep := fun (s:stmt) => ([s], vis, cnt) in
  match st with
  | SObj v t => let '(b, vis1, cnt1) := bobj m vis cnt v in ([SObj b t], vis1, cnt1)
  | SDecl v t => let '(b, vis1, cnt1) := bobj m vis cnt v in ([SDecl b t], vis1, cnt1)
  | SSetk p => keep (SSetk (busep vis p))
  | SRead p => keep (SRead (busep vis p))
  | SRef v k p => def v (fun b => SRef b k (busep vis p))
  | SCopy v w => def v (fun b => SCopy b (buse vis w))
  | SLoad v p => def v (fun b => SLoad b (busep vis p))
  | SStore p w => keep (SStore (busep vis p) (buse vis w))
  | SGst w => keep (SGst (buse vis w))
  | SGld v => def v (fun b => SGld b)
  | SLit v => def v (fun b => SLit b)
  | SUnm v w => def v (fun b => SUnm b (buse vis w))
  | SRaw v s => def v (fun b => SRaw b s)
  | SRSet r q => keep (SRSet (buse vis r) q)
  | SRPut r q w => keep (SRPut (buse vis r) q (buse vis w))
  | SRTake v k r q => def v (fun b => SRTake b k (buse vis r) q)
  | SMng v k r => def v (fun b => SMng b k (buse vis r))
  | SAcc m p => keep (SAcc m (busep vis p))
  | SKill v => keep (SKill (buse vis v))
  | SRet vs => keep (SRet (map (buse vis) vs))
  | SIf a b => let '(a', cnt1) := blk a vis cnt in let '(b', cnt2) := blk b vis cnt1 in ([SIf a' b'], vis, cnt2)
  | SLoop b => let '(b', cnt1) := blk b vis cnt in ([SLoop b'], vis, cnt1)
  | SBlk b => let '(b', cnt1) := blk b vis cnt in ([SBlk b'], vis, cnt1)
  | SLab l b => let '(b', cnt1) := blk b vis cnt in ([SLab l b'], vis, cnt1)
  | SExit l => keep (SExit l)
  | SCall dsts f args => keep (SCall (map (buse vis) dsts) f (map (buse vis) args))
  end.
Definition b_block (m:nat) := b_list (b_stmt m).
(** the largest number of an identifier of a statement *)
Fixpoint bmx_pl (pl:place) : nat := match pl with PObj o _ => if isstatn o then 0 else o | PThru v _ => v | PCell c _ => bmx_pl c end.
Fixpoint bmx (st:stmt) : nat :=
  let go := fix go (l:list stmt) : nat := match l with [] => 0 | x::r => Nat.max (bmx x) (go r) end in
  match st with
  | SObj v _ | SDecl v _ => v | SSetk p | SRead p => bmx_pl p
  | SAcc _ p => bmx_pl p | SRef v _ p | SLoad v p => Nat.max v (bmx_pl p) | SStore p w => Nat.max (bmx_pl p) w
  | SGst w => w | SGld v | SLit v | SKill v => v
  | SRet vs => fold_right Nat.max 0 vs | SExit _ => 0
  | SCopy v w | SUnm v w => Nat.max v w
  | SRaw v _ => v | SMng v _ r => Nat.max v r
  | SRSet r _ => r | SRPut r _ w => Nat.max r w | SRTake v _ r _ => Nat.max v r
  | SIf a b => Nat.max (go a) (go b) | SLoop b | SBlk b | SLab _ b => go b
  | SCall dsts _ args => Nat.max (fold_right Nat.max 0 dsts) (fold_right Nat.max 0 args) end.
Definition bstride (g:fn) : nat :=
  1000 * S ((Nat.max (fold_right (fun p r => Nat.max (fst p) r) 0 (params g)) (fold_right (fun s r => Nat.max (bmx s) r) 0 (body g)) + 2) / 1000).
Fixpoint b_params (m:nat) (ps:list (nat*ty)) (vis cnt:amap) : list (nat*ty) * amap * amap :=
  match ps with [] => ([], vis, cnt)
  | p :: r => let '(b, vis1, cnt1) := bobj m vis cnt (fst p) in
              let '(r', vis2, cnt2) := b_params m r vis1 cnt1 in ((b, snd p) :: r', vis2, cnt2) end.
Definition rparams (g:fn) : list (nat*ty) := fst (fst (b_params (bstride g) (params g) [] [])).
Definition pvis (g:fn) : amap := snd (fst (b_params (bstride g) (params g) [] [])).
Definition pcnt (g:fn) : amap := snd (b_params (bstride g) (params g) [] []).
Definition resolve_body (g:fn) : list stmt := fst (b_block (bstride g) (body g) (pvis g) (pcnt g)).
Definition r_slot (vis:amap) (s:slot) : slot := match s with SlP p l => SlP (buse vis p) l | _ => s end.
Definition rroutes (g:fn) : option (list (slot*slot)) :=
  option_map (map (fun ab => (r_slot (pvis g) (fst ab), r_slot (pvis g) (snd ab)))) (routes g).
Definition resolve_fn (g:fn) : fn := mkFn' (fname g) (rparams g) (ret g) (rroutes g) (resolve_body g) (eroot g).

(** specification §4.18 "Two names that have the same extent, that one declaration or impl block introduces into one namespace, or that name fields of one struct type or variant, shall not have the same identifier.": a re-declaration in the same scope is a translation failure.  The parameters' extent encloses the body, so a
    declaration in the body hides a parameter.  [sc] = the identifiers declared in the current scope, [inf] = those in force, [used] = those bound anywhere before. *)
Record scst := mkSC { sc_cur : list nat; sc_inf : list nat; sc_used : list nat; sc_fresh : list nat; sc_ok : bool }.
Definition smem (v:nat) (l:list nat) : bool := existsb (Nat.eqb v) l.
Definition srm (v:nat) (l:list nat) : list nat := filter (fun x => negb (Nat.eqb x v)) l.
Definition sdecl_new (v:nat) (s:scst) : scst :=
  mkSC (v :: sc_cur s) (v :: sc_inf s) (v :: sc_used s) (if smem v (sc_used s) then srm v (sc_fresh s) else v :: sc_fresh s) (sc_ok s && negb (smem v (sc_cur s))).
(** a definition only assigns: its target is declared (in force) *)
Definition sdef (v:nat) (s:scst) : scst :=
  mkSC (sc_cur s) (sc_inf s) (sc_used s) (sc_fresh s) (sc_ok s && smem v (sc_inf s)).
Fixpoint sc_stmt (st:stmt) (s:scst) {struct st} : scst :=
  let blk := fun (l:list stmt) (s:scst) => fold_left (fun s x => sc_stmt x s) l s in
  let scope := fun (b:list stmt) (s:scst) =>
      let s1 := blk b (mkSC [] (sc_inf s) (sc_used s) (sc_fresh s) (sc_ok s)) in
      mkSC (sc_cur s) (sc_inf s) (sc_used s1) (sc_fresh s1) (sc_ok s1) in
  match st with
  | SObj v _ | SDecl v _ => sdecl_new v s
  | SRef v _ _ | SCopy v _ | SLoad v _ | SUnm v _ | SMng v _ _ | SRaw v _ | SGld v | SLit v | SRTake v _ _ _ => sdef v s
  | SCall dsts _ _ => fold_left (fun s v => sdef v s) dsts s
  | SIf a b => scope b (scope a s)
  | SLoop b | SBlk b | SLab _ b => scope b s
  | _ => s end.
Fixpoint nodupb (l:list nat) : bool := match l with [] => true | x :: r => negb (smem x r) && nodupb r end.
Definition scope_fn (g:fn) : bool :=
  let ps := map fst (params g) in
  nodupb ps && sc_ok (fold_left (fun s x => sc_stmt x s) (body g) (mkSC [] ps ps [] true)).

(* ---------- variable typing ---------- *)
Definition tenv := list (nat*ty).
Fixpoint tlookup (e:tenv) (v:nat) : option ty :=
  match e with [] => None | (a,t)::r => if Nat.eqb a v then Some t else tlookup r v end.
Definition tadd (e:tenv) v t : tenv := match tlookup e v with Some _ => e | None => e ++ [(v,t)] end.

Fixpoint walk_path (t:ty) (p:fpath) : option ty :=
  match p with [] => Some t
  | f::r => match t with TSt s => match field_ty s f with Some t' => walk_path t' r | None => None end
                         | _ => None end end.
(** [psim p q]: [q] is a resolution of the path [p] (each element marker [fE] of [p] became an element field [elf i]) *)
Fixpoint psim (p q:fpath) : Prop :=
  match p, q with
  | [], [] => True
  | f::p', g::q' => (f = g \/ (f = fE /\ is_elf g = true)) /\ psim p' q'
  | _, _ => False end.
Lemma field_ty_elem_same : forall st f g, is_elf f = true -> is_elf g = true -> field_ty st f = field_ty st g.
Proof. intros st f g H1 H2. unfold field_ty. rewrite (t_elem st f H1), (t_elem st g H2). reflexivity. Qed.
Lemma walk_path_psim : forall p q t, psim p q -> walk_path t p = walk_path t q.
Proof. induction p as [|f p IH]; intros q t H; destruct q as [|g q]; simpl in H; try contradiction; [reflexivity|].
  destruct H as [Hf Hr]. cbn [walk_path]. destruct t as [|s|k s]; try reflexivity.
  assert (Hfg : field_ty s f = field_ty s g).
  { destruct Hf as [<-|[-> Hg]]; [reflexivity|]. apply field_ty_elem_same; [reflexivity|exact Hg]. }
  rewrite Hfg. destruct (field_ty s g) as [t'|]; [apply IH; exact Hr|reflexivity]. Qed.
Example psim_ex1 : psim [fE; 1; fE] [elf 2; 1; fE] /\ ~ psim [fE; 1] [10; 1].
Proof. split; [cbn; repeat split; auto|]. cbn. intros [[H|[_ H]] _]; [discriminate|cbv in H; discriminate]. Qed.
(** [sres] = the declared result type of the call that defined a variable (a struct-valued call defines its first reference leaf variable, which has the type of that leaf; the struct is recorded here) *)
Record tinfo := mkTI { vars : tenv; objs : tenv; sres : tenv }.
(** the types of the reference leaves of a struct type, in leaf order (index 0 = the leaf that the first receiver takes) *)
Definition refl_tys (t:ty) : list ty := map snd (filter (fun x => is_ref0 (snd x)) (leaves t)).
(** the type a returned (or call-defined) value has: the first reference leaf of a struct result, the type itself otherwise *)
Definition res_ty (t:ty) : ty := match t with TSt _ => match refl_tys t with t0 :: _ => t0 | [] => t end | _ => t end.
(** the types of the leaves of a result, in leaf order: the reference leaves of a struct result (a struct without one counts as itself), the type
    itself otherwise.  The first is [res_ty] *)
Definition res_tys (t:ty) : list ty := match t with TSt _ => match refl_tys t with [] => [t] | l => l end | _ => [t] end.
Definition ret_tys (rt:option ty) : list ty := match rt with Some t => res_tys t | None => [] end.
Definition ret_ty (rt:option ty) (i:nat) : option ty := nth_error (ret_tys rt) i.
Fixpoint place_ty (ti:tinfo) (pl:place) : option ty :=
  match pl with
  | PCell c p => match place_ty ti c with
                 | Some (TRef _ s) => if Nat.eqb s sInt then (match p with [] => Some TInt | _ => None end)
                                      else walk_path (TSt s) p
                 | _ => None end
  | PObj o p => if isstatn o then walk_path (stat_ty (statk o)) p
                else match tlookup (objs ti) o with Some t => walk_path t p | None => None end
  | PThru v p => match tlookup (vars ti) v with
                 | Some (TRef _ s) => if Nat.eqb s sInt then (match p with [] => Some TInt | _ => None end)
                                      else walk_path (TSt s) p
                 | _ => None end end.
Definition infer_leaf (P:prog) (st:stmt) (ti:tinfo) : tinfo :=
  match st with
  | SObj v t => mkTI (vars ti) (tadd (objs ti) v t) (sres ti)
  | SDecl v t => mkTI (tadd (vars ti) v (res_ty t)) (objs ti) (match t with TSt _ => tadd (sres ti) v t | _ => sres ti end)
  | SRef v k pl => match place_ty ti pl with
       | Some (TSt s) => mkTI (tadd (vars ti) v (TRef k s)) (objs ti) (sres ti)
       | Some TInt => mkTI (tadd (vars ti) v (TRef k sInt)) (objs ti) (sres ti)
       | _ => ti end
  | SCopy v w => match tlookup (vars ti) w with Some t => mkTI (tadd (vars ti) v t) (objs ti) (sres ti) | None => ti end
  | SLoad v pl => match place_ty ti pl with Some t => mkTI (tadd (vars ti) v t) (objs ti) (sres ti) | None => ti end
  | SCall (v :: rest) f _ => match find_fn P f with
       | Some g => match ret g with
                   | Some t => mkTI (fold_left (fun e xt => tadd e (fst xt) (snd xt)) (combine rest (tl (res_tys t))) (tadd (vars ti) v (res_ty t))) (objs ti) (tadd (sres ti) v t)
                   | None => ti end
       | None => ti end
  | SUnm v w => match tlookup (vars ti) w with
       | Some (TRef _ s) => mkTI (tadd (vars ti) v (TRef KR s)) (objs ti) (sres ti) | _ => ti end
  | SMng v k r => match tlookup (vars ti) r with
       | Some (TRef _ s) => mkTI (tadd (vars ti) v (TRef k s)) (objs ti) (sres ti) | _ => ti end
  | SRaw v s => mkTI (tadd (vars ti) v (TRef KR s)) (objs ti) (sres ti)
  | SRTake v k r q => match tlookup (vars ti) r with
       | Some (TRef _ s) => match walk_path (TSt s) q with Some (TRef _ s2) => mkTI (tadd (vars ti) v (TRef k s2)) (objs ti) (sres ti) | _ => ti end
       | _ => ti end
  | SGld v => mkTI (tadd (vars ti) v (TRef KM sN)) (objs ti) (sres ti)
  | SLit v => mkTI (tadd (vars ti) v (TRef KS sN)) (objs ti) (sres ti)
  | _ => ti end.
Fixpoint infer_s (P:prog) (st:stmt) (ti:tinfo) {struct st} : tinfo :=
  let go := fix go (l:list stmt) (ti:tinfo) {struct l} : tinfo :=
      match l with [] => ti | s::r => go r (infer_s P s ti) end in
  match st with
  | SIf a b => go b (go a ti)
  | SLoop c | SBlk c | SLab _ c => go c ti
  | _ => infer_leaf P st ti end.
Fixpoint infer_b (P:prog) (b:list stmt) (ti:tinfo) : tinfo :=
  match b with [] => ti | st::r => infer_b P r (infer_s P st ti) end.
(** the typing is per binding: it is computed on the resolved body *)
Definition infer (P:prog) (g:fn) : tinfo := infer_b P (resolve_body g) (mkTI (params g) [] []).
End WithTable2.

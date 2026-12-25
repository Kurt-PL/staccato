(** Trace.v -- the abstract machine: tokens, places, events.  No static relation, no routes, no [Sem].
    A token is named by the time (index in the trace) of the event that made it. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Stdlib Require Cantor.
Import ListNotations.
Set Implicit Arguments.

Definition place := (nat * list nat)%type.                 (* object, field path *)
Inductive step := F (f:nat) | Dr.
Definition locus := (nat * list step)%type.                (* name, steps *)
(** the tribes: `$mut` (exclusive, permits stores), `&mut` (shared, permits stores), `&` (shared, permits none), `$` (exclusive, permits none) *)
Inductive tribe := TX | TM | TS | TN.
Definition tx (b:tribe) : bool := match b with TX | TN => true | _ => false end.
Definition tm (b:tribe) : bool := match b with TX | TM => true | _ => false end.
(** exclusive, or permits stores *)
Definition tw (b:tribe) : bool := tx b || tm b.
Inductive kind := KRead | KWrite | KXfer | KMkX | KMkM | KMkS | KMkN.
Definition mk (b:tribe) : kind := match b with TX => KMkX | TM => KMkM | TS => KMkS | TN => KMkN end.
Inductive event :=
  | EMake (dst src:locus) (b:tribe)     (* a reference expression on [src], stored into [dst] *)
  | EWild (dst:locus) (b:tribe) (p:place)(* a reference made from `%` on [p] *)
  | ECopy (src dst:locus)
  | EMove (src dst:locus)               (* transfer *)
  | EWrite (dst:locus)                  (* store of a value that is no reference *)
  | ERead (l:locus)
  | EAdopt (q:place) (b:tribe) (p:place) (via:locus) (* [via]: the locus of the load *)
                                           (* a reference loaded by another origin than stored it counts as made from `%` here ([Sem.vload]) *)
  | EPut (q:place) (b:tribe) (p:place)  (* a managed reference on [p] stored through [%] into the cell [q]: a making from [%] that is no use *)
  | ETouch (dst:locus)                  (* a write that leaves the references where they are *)
  | EEnd (o:nat).                       (* an object ends *)
Definition trace := list event.

(* ---------- memory ---------- *)
Definition mem := list (place * nat).
Fixpoint peqb (a b:list nat) : bool :=
  match a,b with [],[] => true | x::a', y::b' => Nat.eqb x y && peqb a' b' | _,_ => false end.
Definition pleqb (p q:place) : bool := Nat.eqb (fst p) (fst q) && peqb (snd p) (snd q).
Fixpoint look (m:mem) (q:place) : option nat :=
  match m with [] => None | (p,t)::r => if pleqb p q then Some t else look r q end.
Fixpoint strip (a q:list nat) : option (list nat) :=
  match a,q with [],_ => Some q | x::a', y::q' => if Nat.eqb x y then strip a' q' else None | _,[] => None end.
Definition under (a q:place) : option (list nat) := if Nat.eqb (fst a) (fst q) then strip (snd a) (snd q) else None.
Definition isunder (a q:place) : bool := match under a q with Some _ => true | None => false end.
Definition papp (p:place) (s:list nat) : place := (fst p, snd p ++ s).
Definition wipe (m:mem) (a:place) : mem := filter (fun e => negb (isunder a (fst e))) m.
(** a reference lies in exactly one cell: storing, copying and moving one replace the content of one cell *)
Definition del (m:mem) (q:place) : mem := filter (fun e => negb (pleqb q (fst e))) m.
Definition put (m:mem) (q:place) (o:option nat) : mem := match o with Some t => (q,t) :: del m q | None => del m q end.

Record state := mkS { sm : mem; dsm : nat -> place }.
Definition s0 : state := mkS [] (fun _ => (0,[])).
Fixpoint eval (s:state) (sp:list step) (p:place) (ds:list nat) : option (place * list nat) :=
  match sp with
  | [] => Some (p, ds)
  | F f :: r => eval s r (papp p [f]) ds
  | Dr :: r => match look (sm s) p with Some t => eval s r (dsm s t) (t::ds) | None => None end
  end.
(** the place of a locus and the tokens read on the way, the last one first *)
Definition evl (s:state) (l:locus) := eval s (snd l) (fst l, []) [].
Definition plc (s:state) (l:locus) : place := match evl s l with Some (p,_) => p | None => (0,[]) end.
(** the places that the way of a locus dereferences *)
Fixpoint drs (s:state) (sp:list step) (p:place) : list place :=
  match sp with
  | [] => []
  | F f :: r => drs s r (papp p [f])
  | Dr :: r => match look (sm s) p with Some t => p :: drs s r (dsm s t) | None => [] end
  end.
Definition drl (s:state) (l:locus) := drs s (snd l) (fst l, []).
Definition upd (d:nat->place) (t:nat) (p:place) : nat -> place := fun u => if Nat.eqb u t then p else d u.

Definition exec1 (i:nat) (e:event) (s:state) : state :=
  match e with
  | EMake dst src x => mkS (put (sm s) (plc s dst) (Some i)) (upd (dsm s) i (plc s src))
  | EWild dst x p => mkS (put (sm s) (plc s dst) (Some i)) (upd (dsm s) i p)
  | ECopy src dst => mkS (put (sm s) (plc s dst) (look (sm s) (plc s src))) (dsm s)
  | EMove src dst => mkS (put (del (sm s) (plc s src)) (plc s dst) (look (sm s) (plc s src))) (dsm s)
  | EWrite dst => mkS (del (sm s) (plc s dst)) (dsm s)
  | ERead _ => s
  | ETouch _ => s
  | EAdopt q x p _ => mkS (put (sm s) q (Some i)) (upd (dsm s) i p)
  | EPut q x p => mkS (put (sm s) q (Some i)) (upd (dsm s) i p)
  | EEnd o => mkS (wipe (sm s) (o,[])) (dsm s)
  end.
Fixpoint run_from (i:nat) (tr:trace) (s:state) : state :=
  match tr with [] => s | e::r => run_from (S i) r (exec1 i e s) end.
(** the state before the event [i] *)
Definition st (tr:trace) (i:nat) : state := run_from 0 (firstn i tr) s0.

(* ---------- loci of events, accesses ---------- *)
Definition main_accs (e:event) : list (locus * kind) :=
  match e with
  | EMake dst src x => [(src, mk x); (dst, KWrite)]
  | EWild dst _ _ => [(dst, KWrite)]
  | ECopy src dst => [(src, KRead); (dst, KWrite)]
  | EMove src dst => [(src, KXfer); (dst, KWrite)]
  | EWrite dst => [(dst, KWrite)]
  | ERead l => [(l, KRead)]
  | EAdopt _ _ _ _ | EPut _ _ _ => []
  | ETouch dst => [(dst, KWrite)]
  | EEnd _ => []
  end.
(** the prefixes of a locus that are followed by a deref: the intermediate loads, which are reads *)
Fixpoint dprefs (sp:list step) : list (list step) :=
  match sp with [] => [] | x::r => match x with Dr => [[]] | F _ => [] end ++ map (cons x) (dprefs r) end.
Definition expand (a:locus * kind) : list (locus * kind) :=
  a :: map (fun p => ((fst (fst a), p), KRead)) (dprefs (snd (fst a))).
Definition accs_e (e:event) : list (locus * kind) := flat_map expand (main_accs e).
Definition accs (tr:trace) (i:nat) : list (locus * kind) := match nth_error tr i with Some e => accs_e e | None => [] end.
Definition loci (tr:trace) (i:nat) : list locus := match nth_error tr i with Some e => map fst (main_accs e) | None => [] end.

(* ---------- tokens ---------- *)
Definition tok (tr:trace) (t:nat) : bool :=
  match nth_error tr t with Some (EMake _ _ _) | Some (EWild _ _ _) | Some (EAdopt _ _ _ _) | Some (EPut _ _ _) => true | _ => false end.
Definition excl (tr:trace) (t:nat) : bool :=
  match nth_error tr t with Some (EMake _ _ x) => tx x | Some (EWild _ x _) => tx x | Some (EAdopt _ x _ _) => tx x | Some (EPut _ x _) => tx x | _ => false end.
(** the token permits stores *)
Definition stor (tr:trace) (t:nat) : bool :=
  match nth_error tr t with Some (EMake _ _ x) => tm x | Some (EWild _ x _) => tm x | Some (EAdopt _ x _ _) => tm x | Some (EPut _ x _) => tm x | _ => false end.
(** exclusive, or permits stores *)
Definition wide (tr:trace) (t:nat) : bool := excl tr t || stor tr t.
Definition wild (tr:trace) (t:nat) : bool := match nth_error tr t with Some (EWild _ _ _) | Some (EAdopt _ _ _ _) | Some (EPut _ _ _) => true | _ => false end.
Definition lc (tr:trace) (t:nat) : option locus := match nth_error tr t with Some (EMake _ src _) => Some src | _ => None end.
(** the referent of a token *)
Definition des (tr:trace) (t:nat) : place := dsm (st tr (S t)) t.
Definition derefs_l (s:state) (l:locus) : list nat := match evl s l with Some (_,ds) => ds | None => [] end.
Definition via (tr:trace) (t:nat) : list nat := match lc tr t with Some l => derefs_l (st tr t) l | None => [] end.
Definition base (tr:trace) (t:nat) : option nat := hd_error (via tr t).
(** A way that is passed on in an object of its own ([TraceSem.tload]) begins there with the field 0.  Where what lies in that field is exclusive,
    the references read before belong to the same way: the reference in the field is made at [u], and the locus that the way had followed so far is
    read two events before.  [before n l i]: those references, for the locus [l] read by the event [i]; [n] bounds the objects gone through *)
Definition on_own (l:locus) : bool := Nat.odd (fst l) && match snd l with F f :: _ => Nat.eqb f 0 | _ => false end.
Fixpoint before (tr:trace) (n:nat) (l:locus) (i:nat) : list nat :=
  match n with
  | 0 => []
  | S m => if on_own l then
             match look (sm (st tr i)) (fst l, [0]) with
             | Some u => if excl tr u then match nth_error tr (u - 2) with
                                           | Some (ERead l0) => derefs_l (st tr (u - 2)) l0 ++ before tr m l0 (u - 2)
                                           | _ => [] end
                         else []
             | None => [] end
           else [] end.
(** the references that the token [t] is made from *)
Definition made (tr:trace) (t:nat) : list nat := via tr t ++ match lc tr t with Some l => before tr t l t | None => [] end.
(** the tokens read through by the event [i] *)
Definition derefs (tr:trace) (i:nat) : list nat := flat_map (derefs_l (st tr i)) (loci tr i).

Inductive anc (tr:trace) : nat -> nat -> Prop :=
  | anc_refl t : anc tr t t
  | anc_via a t u : In u (made tr t) -> anc tr a u -> anc tr a t.
(** [ch tr a t]: [a] is on the chain t, base t, base (base t), ... *)
Inductive ch (tr:trace) : nat -> nat -> Prop :=
  | ch_refl t : ch tr t t
  | ch_base a t b : base tr t = Some b -> ch tr a b -> ch tr a t.
(** [X] = further uses of values (copies, moves, arguments ...), whatever the client counts *)
Definition uses := nat -> list nat.
Definition live (tr:trace) (X:uses) (t i:nat) : Prop :=
  exists j u, i <= j /\ j < length tr /\ (In u (derefs tr j) \/ In u (X j)) /\ anc tr t u.

(* ---------- loci ---------- *)
Definition is_dr (x:step) : bool := match x with Dr => true | F _ => false end.
Definition names (sp:list step) : bool := negb (existsb is_dr sp).
Definition seqb (a b:step) : bool := match a,b with F x, F y => Nat.eqb x y | Dr,Dr => true | _,_ => false end.
Fixpoint sstrip (a b:list step) : option (list step) :=
  match a,b with [],_ => Some b | x::a', y::b' => if seqb x y then sstrip a' b' else None | _,[] => None end.
(** [a] is a prefix of [b] (same name) *)
Definition lpref (a b:locus) : bool :=
  Nat.eqb (fst a) (fst b) && match sstrip (snd a) (snd b) with Some _ => true | None => false end.
(** [a] is a prefix of [b] and what follows in [b] are fields only *)
Definition fpref (a b:locus) : bool :=
  Nat.eqb (fst a) (fst b) && match sstrip (snd a) (snd b) with Some r => names r | None => false end.
(** CELLS.  A place is an object and a path; where it lies in the object is its layout.  Storage seen at another type through [%] is one more step
    under the object that holds it, a step numbered as a view (the number is a matter of representation).  No locus of a programme has such a step
    ([T5]); only a place that [%] yields has one.  [lcells o p] is the run of cells (first cell and number of cells) that the path [p] has in the
    object [o].  A part lies within what it is a part of, and two fields of one object share no cell; nothing else is asked, and the theorems hold
    of every layout, so of the one that Kurt determines. *)
Definition isview (f:nat) : bool := Nat.leb 100 f && Nat.even f.
(** two runs have a common cell *)
Definition meets (a b:nat * nat) : bool := Nat.ltb (Nat.max (fst a) (fst b)) (Nat.min (fst a + snd a) (fst b + snd b)).
Class Layout := {
  lcells : nat -> list nat -> nat * nat;
  lcells_in : forall o p a x, meets (lcells o (p ++ a)) x = true -> meets (lcells o p) x = true;
  lcells_apart : forall o p f g a b, f <> g -> isview f = false -> isview g = false -> meets (lcells o (p ++ f :: a)) (lcells o (p ++ g :: b)) = false
}.
(** the layout in which no view has a cell *)
Definition no_layout : Layout.
Proof. refine {| lcells := fun _ _ => (0,0) |}.
  - intros _ _ _ x H. exact H.
  - intros. reflexivity.
Defined.
Section WithLayout.
Context {LY:Layout}.
(** two places overlap where one is a part of the other, or they span a common cell *)
Definition overlap (p q:place) : bool := isunder p q || isunder q p || (Nat.eqb (fst p) (fst q) && meets (lcells (fst p) (snd p)) (lcells (fst q) (snd q))).
Definition viewfree (a:list nat) : bool := forallb (fun f => negb (isview f)) a.
Definition lfree (l:locus) : bool := forallb (fun x => match x with F f => negb (isview f) | Dr => true end) (snd l).

(* ---------- D7 ---------- *)
Definition is_strong (k:kind) : bool := match k with KXfer | KMkX | KMkN => true | _ => false end.
(** what disturbs a `$`: a store, a transfer, or the making of a reference that is exclusive or permits stores *)
Definition writes (k:kind) : bool := match k with KWrite | KXfer | KMkX | KMkM | KMkN => true | _ => false end.
(** a store, a transfer, or the making of a reference that permits stores *)
Definition stores (k:kind) : bool := match k with KWrite | KXfer | KMkX | KMkM => true | _ => false end.
(** the access [(l,k)] breaks the discipline of a token made from [lt] ([x] = exclusive, [m] = exclusive or permits stores) *)
Definition breaks (x m:bool) (lt:locus) (l:locus) (k:kind) : bool :=
  (m && is_strong k && (lpref l lt || lpref lt l)) || (x && writes k && (lpref lt l || fpref l lt)).
Definition D7 (tr:trace) (X:uses) : Prop :=
  forall t i lt l k, lc tr t = Some lt -> t < i -> live tr X t i -> In (l,k) (accs tr i) -> breaks (excl tr t) (wide tr t) lt l k = false.

(* ---------- the hypotheses ---------- *)
(** every event can be executed *)
Definition Valid (tr:trace) : Prop := forall i l, In l (loci tr i) -> evl (st tr i) l <> None.
(** T1: an exclusive reference is not copied *)
Definition T1 (tr:trace) : Prop :=
  forall i src dst, nth_error tr i = Some (ECopy src dst) ->
  forall y, look (sm (st tr i)) (plc (st tr i) src) = Some y -> excl tr y = false.
(** T2: nothing exclusive is read behind a shared reference *)
Fixpoint t2_ok (x:nat->bool) (ds:list nat) : bool :=
  match ds with [] => true | y::r => (negb (x y) || forallb x r) && t2_ok x r end.
Definition T2 (tr:trace) : Prop := forall i l, In l (loci tr i) -> t2_ok (excl tr) (derefs_l (st tr i) l) = true.
(** T3: `$` is made only from a name, a `$` or a `%` *)
Definition T3 (tr:trace) : Prop := forall t b, lc tr t <> None -> excl tr t = true -> base tr t = Some b -> excl tr b = true.
(** the references on a way that a store goes by: the last permits stores, and where it is exclusive, so do those before it (specification §8.7:
    the object expression that yields it is storable) *)
Fixpoint sway (x m:nat->bool) (ds:list nat) : Prop :=
  match ds with [] => True | u::r => m u = true /\ (x u = true -> sway x m r) end.
Definition storing_way (tr:trace) (ds:list nat) : Prop := sway (excl tr) (stor tr) ds.
(** W: a store goes by such a way (in particular `&mut` and `$mut` are made only so) *)
Definition W (tr:trace) : Prop :=
  forall i l k q ds, In (l,k) (accs tr i) -> stores k = true -> evl (st tr i) l = Some (q,ds) -> storing_way tr ds.
(** T4: nothing is transferred out from behind a reference *)
Definition T4 (tr:trace) : Prop := forall i src dst, nth_error tr i = Some (EMove src dst) -> names (snd src) = true.
(** T5: no locus names a view *)
Definition T5 (tr:trace) : Prop := forall i l, In l (loci tr i) -> lfree l = true.
(** an access: the making of a reference is none *)
Definition access_kind (k:kind) : bool := match k with KRead | KWrite | KXfer => true | _ => false end.
(** H% (a): while an exclusive wild reference is used, no access by name reaches its memory *)
Definition Hname (tr:trace) (X:uses) : Prop :=
  forall w i l k, wild tr w = true -> excl tr w = true -> w < i -> live tr X w i -> In (l,k) (accs tr i) -> access_kind k = true ->
  names (snd l) = true -> overlap (plc (st tr i) l) (des tr w) = false.
(** what vouching at a load gives ([TraceSem]): an exclusive reference that lay in memory before an exclusive wild reference [w] was made, and
    lay there since, is not the one that a later load through [w] reads (it was made anew at that load) *)
Definition Hvouch (tr:trace) : Prop :=
  forall w i q y l k z ds, wild tr w = true -> excl tr w = true -> excl tr y = true -> w < i ->
  (forall j, w <= j -> j <= i -> look (sm (st tr j)) q = Some y) ->
  In (l,k) (accs tr i) -> evl (st tr i) l = Some (q, z::ds) -> ch tr w z ->
    (exists r k', In ((fst l, snd l ++ Dr :: r), k') (accs tr i)) -> False.
(** S1 of `%`: the referent of a reference made from `%` does not end (and had not ended) while the reference is used *)
Definition Hlive (tr:trace) (X:uses) : Prop :=
  forall w i, wild tr w = true -> nth_error tr i = Some (EEnd (fst (des tr w))) -> live tr X w i -> False.
(** H% (b): two roots, one of them wild, one exclusive and the other permitting stores, do not overlap *)
Definition xm (tr:trace) (a b:nat) : bool := (excl tr a && stor tr b) || (stor tr a && excl tr b).
Definition Hroot (tr:trace) (X:uses) : Prop :=
  forall a b, a < b -> tok tr a = true -> tok tr b = true -> base tr a = None -> base tr b = None ->
  wild tr a || wild tr b = true -> xm tr a b = true -> live tr X a b -> live tr X b b ->
  overlap (des tr a) (des tr b) = false.

(* ---------- the conclusions ---------- *)
Definition XOR (tr:trace) (X:uses) : Prop :=
  forall a b, a < b -> tok tr a = true -> tok tr b = true -> live tr X a b -> live tr X b b ->
  xm tr a b = true -> overlap (des tr a) (des tr b) = true -> ch tr a b.
(** a store or a transfer *)
Definition puts (k:kind) : bool := match k with KWrite | KXfer => true | _ => false end.
(** S2: a store or a transfer that overlaps the referent of a live exclusive reference goes through it *)
Definition S2 (tr:trace) (X:uses) : Prop :=
  forall t i l k q ds, tok tr t = true -> excl tr t = true -> t < i -> live tr X t i -> In (l,k) (accs tr i) -> puts k = true ->
  evl (st tr i) l = Some (q,ds) -> overlap q (des tr t) = true -> exists u r, ds = u :: r /\ ch tr t u.

(* ====================== boolean forms (for the tests and the instances) ====================== *)
(** [||], [&&], [existsb] and [forallb] are functions, so [vm_compute] computes both sides and every element.  The forms here are written with
    [if], which computes only what decides, and the checks below ask [live_b], the costly question, only where the rest does not decide.  [any_of] and [all_of] are [existsb] and [forallb] up to conversion. *)
Definition any_of {A} (f:A->bool) : list A -> bool := fix go l := match l with [] => false | a :: r => if f a then true else go r end.
Definition all_of {A} (f:A->bool) : list A -> bool := fix go l := match l with [] => true | a :: r => if f a then go r else false end.
Lemma any_of_exists : forall A (f:A->bool) l, any_of f l = true <-> exists x, In x l /\ f x = true.
Proof. exact existsb_exists. Qed.
Lemma all_of_forall : forall A (f:A->bool) l, all_of f l = true <-> forall x, In x l -> f x = true.
Proof. exact forallb_forall. Qed.
Fixpoint anc_b (tr:trace) (fuel t u:nat) : bool :=
  if Nat.eqb t u then true else match fuel with 0 => false | S f => any_of (anc_b tr f t) (made tr u) end.
Fixpoint ch_b (tr:trace) (fuel t u:nat) : bool :=
  if Nat.eqb t u then true else match fuel with 0 => false | S f => match base tr u with Some b => ch_b tr f t b | None => false end end.
Definition live_b (tr:trace) (X:uses) (t i:nat) : bool :=
  any_of (fun j => any_of (anc_b tr (length tr) t) (derefs tr j ++ X j)) (seq i (length tr - i)).
Definition all (tr:trace) := seq 0 (length tr).
Definition D7_b tr X : bool :=
  all_of (fun t => match lc tr t with None => true | Some lt =>
    all_of (fun i => if Nat.ltb t i then
      if all_of (fun a => negb (breaks (excl tr t) (wide tr t) lt (fst a) (snd a))) (accs tr i) then true else negb (live_b tr X t i)
      else true) (all tr) end) (all tr).
Definition Valid_b tr : bool :=
  forallb (fun i => forallb (fun l => match evl (st tr i) l with Some _ => true | None => false end) (loci tr i)) (all tr).
Definition T1_b tr : bool :=
  forallb (fun i => match nth_error tr i with
    | Some (ECopy src dst) => match look (sm (st tr i)) (plc (st tr i) src) with Some y => negb (excl tr y) | None => true end
    | _ => true end) (all tr).
Definition T2_b tr : bool := forallb (fun i => forallb (fun l => t2_ok (excl tr) (derefs_l (st tr i) l)) (loci tr i)) (all tr).
Definition T3_b tr : bool :=
  forallb (fun t => match lc tr t, base tr t with Some _, Some b => negb (excl tr t) || excl tr b | _, _ => true end) (all tr).
Fixpoint storing_way_b (tr:trace) (ds:list nat) : bool :=
  match ds with [] => true | u::r => stor tr u && (negb (excl tr u) || storing_way_b tr r) end.
Definition W_b tr : bool :=
  forallb (fun i => forallb (fun a => negb (stores (snd a)) ||
    match evl (st tr i) (fst a) with Some (_,ds) => storing_way_b tr ds | _ => true end) (accs tr i)) (all tr).
Definition T4_b tr : bool := forallb (fun e => match e with EMove src _ => names (snd src) | _ => true end) tr.
Definition T5_b tr : bool := forallb (fun i => forallb lfree (loci tr i)) (all tr).
Definition Hname_b tr X : bool :=
  all_of (fun w => if negb (if wild tr w then excl tr w else false) then true else
    all_of (fun i => if Nat.ltb w i then
      let s := st tr i in
      if all_of (fun a => negb (if access_kind (snd a) then if names (snd (fst a)) then overlap (plc s (fst a)) (des tr w) else false else false)) (accs tr i)
      then true else negb (live_b tr X w i) else true) (all tr)) (all tr).
Definition Hlive_b tr X : bool :=
  all_of (fun w => if negb (wild tr w) then true else
    all_of (fun i => match nth_error tr i with Some (EEnd o) => negb (if Nat.eqb o (fst (des tr w)) then live_b tr X w i else false) | _ => true end) (all tr)) (all tr).
Definition isNone {A} (o:option A) : bool := match o with None => true | Some _ => false end.
Definition Hroot_b tr X : bool :=
  all_of (fun a => all_of (fun b =>
    if negb (if Nat.ltb a b then if tok tr a then if tok tr b then if isNone (base tr a) then if isNone (base tr b)
          then if (if wild tr a then true else wild tr b) then xm tr a b
          else false else false else false else false else false else false) then true else
    if negb (overlap (des tr a) (des tr b)) then true else
    negb (if live_b tr X a b then live_b tr X b b else false)) (all tr)) (all tr).
Definition S2_b tr X : bool :=
  all_of (fun t => if negb (if tok tr t then excl tr t else false) then true else
    all_of (fun i => if Nat.ltb t i then
      let s := st tr i in
      if all_of (fun a => if negb (puts (snd a)) then true else match evl s (fst a) with
        | Some (q,ds) => if negb (overlap q (des tr t)) then true else match ds with u::_ => ch_b tr (length tr) t u | [] => false end
        | None => true end) (accs tr i) then true else negb (live_b tr X t i) else true) (all tr)) (all tr).
End WithLayout.

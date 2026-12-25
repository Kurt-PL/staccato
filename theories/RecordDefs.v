(** RecordDefs.v -- the definitions that the statement of bridge A is made of (RecordStatement.v; the theorem is [NodeAgreement.a_bridge]): when a
    locus of the trace is a static locus ([loc_is]), the cells of names, the signatures of the makings as the ghost by origins gives them
    ([sigs_of]), and which makings ask for a hold. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Trace TraceSem.
From Staccato Require OriginGhost.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition tstep (x:Trace.step) : nat := match x with Dr => star | F f => pstep f end.
Fixpoint nl_eqb (a b:list nat) : bool :=
  match a, b with [], [] => true | x::r, y::s => Nat.eqb x y && nl_eqb r s | _, _ => false end.
(** the trace's locus [l] is the static locus (b,p), under the frames [fs] and their cell maps [vms] *)
Definition loc_is (sn:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (l:locus) (b:Rule.base) (p:list nat) : bool :=
  nl_eqb (map tstep (snd l)) p &&
  match b with
  | BStat => Nat.even (fst l) && Nat.leb (fst l) (2 * (2 + sn))
  | BVar f v => existsb (fun x => Nat.eqb (fst (fst x)) f && match alook (snd x) v with Some c => Nat.eqb (fst l) (vobj c) | None => false end)
                        (combine fs vms)
  | BObj f o => existsb (fun x => Nat.eqb (fst x) f && match alook (eo (snd x)) o with Some i => Nat.eqb (fst l) (oobj i) | None => false end) fs
  end.
Definition mode_is (k:Trace.kind) (m:mode) : bool :=
  (* a write is recorded by a write, or by a transfer (which disturbs whatever a write disturbs: the [SAcc AV] of a whole place) *)
  match k, m with KWrite, MW | KWrite, MV | KXfer, MV | KMkX, MX | KMkM, MM | KMkS, MS | KMkN, MX => true | _, _ => false end.
(** Cover, for the cells of names: at an entry every non-empty variable cell is the cell of a name in scope of a live frame *)
Definition named_cell (fs:list (nat*env)) (vms:list (list (nat*nat))) (o:nat) : bool :=
  existsb (fun x => existsb (fun p => Nat.eqb o (vobj (snd p)) && match alook (ev (snd (fst x))) (fst p) with Some _ => true | None => false end) (snd x))
          (combine fs vms).

(** the signature of the k-th making of the run, as [OriginGhost] gives it (the list of the tokens' [tsig], in order) *)
Definition sigs_of (Q:prog) (entry fuel:nat) (chs:list nat) : list node :=
  match find_fn Q entry with
  | None => []
  | Some m => let s := init_stn (snum_prog Q) chs in
      let J := OriginGhost.iexec Q (fun _ _ _ _ _ => 0) fuel 0 0 1 (V HRet 0) fuel (SBlk (body m))
                 (OriginGhost.mkI (env_for Q m) s (OriginGhost.g0 (OriginGhost.init_alpha s)) None true 0) in
      map (fun k => match alook (OriginGhost.gt (OriginGhost.ig J)) k with Some T => OriginGhost.tsig T | None => V HStat 0 end) (seq 1 (OriginGhost.gn (OriginGhost.ig J)))
  end.
Definition tokb (e:event) : bool := match e with EMake _ _ _ | EWild _ _ _ | EAdopt _ _ _ _ | EPut _ _ _ => true | _ => false end.
(** a making that asks for a hold: one that is exclusive or permits stores, or one made on an object by name (not on the literals' object) *)
Definition needs_hold (lit:nat) (src:locus) (x:tribe) : bool :=
  tx x || tm x || (Nat.even (fst src) && negb (Nat.eqb (fst src) lit)).
(** a write of a bare variable cell breaks no token (every making from a variable cell goes through a dereference) *)
Definition bare_write (l:locus) (k:Trace.kind) : bool :=
  match k, snd l with KWrite, [] => Nat.odd (fst l) | _, _ => false end.
Definition kd_tr (k:kd) (x:tribe) : bool := match k, x with KX, TX | KM, TM | KS, TS | KN, TN => true | _, _ => false end.

(** a locus that starts at an object, or at the cell of a name of a live frame.  The other names (temporaries, result slots, the copy that a
    vouched load makes) end with their statement: no later access starts there, and no token made there can be broken *)
Definition rooted (vms:list (list (nat*nat))) (l:locus) : bool :=
  Nat.even (fst l) || existsb (fun m => existsb (fun p => Nat.eqb (fst l) (vobj (snd p))) m) vms.

End WithTable.

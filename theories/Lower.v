(** Lower.v -- what a lowering of a text satisfies, on the syntax and the typing alone (no checker). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** Conditions on the IR as a lowering of a text (they are what the bridge theorem between a function and its resolved form needs; no verdict of the
    checkers depends on them).  All are facts about the form of the IR; none restricts a Kurt programme:
    (1) a binding of the resolved function is used either as an object or as a variable (typing of the IR); (2) the type that a [SDecl] declares is
    the type of its variable (typing of the IR); (3) a call passes one argument for each parameter (else translation failure, specification §6.3.1). *)
Fixpoint lw_pl (pl:place) : list nat := match pl with PObj o _ => [o] | PThru v _ => [v] | PCell c _ => lw_pl c end.
Definition st_names (st:stmt) : list nat :=
  match st with
  | SObj v _ | SDecl v _ => [v] | SSetk p | SRead p | SAcc _ p => lw_pl p | SRef v _ p | SLoad v p => v :: lw_pl p
  | SStore p w => w :: lw_pl p | SGst w | SGld w | SLit w | SKill w => [w]
  | SRet vs => vs
  | SCopy v w | SUnm v w => [v; w] | SRaw v _ => [v] | SMng v _ r => [v; r]
  | SRSet r _ => [r] | SRPut r _ w => [r; w] | SRTake v _ r _ => [v; r]
  | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SExit _ => []
  | SCall dsts _ args => dsts ++ args end.
Fixpoint st_all (st:stmt) : list stmt :=
  let go := fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => st_all x ++ go r end in
  st :: match st with SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b | _ => [] end.
Definition body_all (b:list stmt) : list stmt := flat_map st_all b.
Definition arity_fn (P:prog) (g:fn) : bool :=
  forallb (fun st => match st with
     | SCall _ f args => match find_fn P f with Some h => Nat.eqb (length args) (length (params h)) | None => true end
     | _ => true end) (body_all (body g)).
Definition sep_fn (P:prog) (g:fn) : bool :=
  let ti := infer P (resolve_fn g) in forallb (fun p => match tlookup (vars ti) (fst p) with Some _ => false | None => true end) (objs ti).
Definition declty_fn (P:prog) (g:fn) : bool :=
  let ti := infer P (resolve_fn g) in
  forallb (fun st => match st with
     | SDecl v t => match tlookup (vars ti) v with Some tv => ty_eqb tv (res_ty t) | None => false end &&
                    match tlookup (sres ti) v with Some (TSt s) => ty_eqb t (TSt s) | _ => true end
     | _ => true end) (body_all (resolve_body g)).
Definition lower_fn (P:prog) (g:fn) : bool := sep_fn P g && declty_fn P g && arity_fn P g.
(** a programme as a lowering makes it: every declaration explicit and none twice in one scope ([scope_fn]), and [lower_fn] *)
Definition lowered (P:prog) : bool := forallb scope_fn P && forallb (lower_fn P) P.
End WithTable.

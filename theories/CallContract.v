(** CallContract.v -- the contract of a call as a test on the facts, and [no_dtor]. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Rule Check.
Import ListNotations.
Section WithTable.
Context {TB:Table}.
(** no subroutine is taken for a destructor: the [$mut] argument of a destructor is judged as any [$mut] expression *)
Definition no_dtor : nat -> bool := fun _ => false.
(** the body of [g] with its callees unfolded makes no dependence between things that the caller can see beyond what the routes of [g] make *)
Definition contract_b (P:prog) (dt:nat -> bool) (g:fn) : bool :=
  let '(w,A,R) := facts_of P dt true g in route_ok_b g w A R.
Definition contract_all_b (P:prog) (dt:nat -> bool) (entry:nat) : bool :=
  let Q := res_prog P in
  forallb (fun n => if Nat.eqb n entry then true else match find_fn Q n with Some g => contract_b Q dt g | None => false end) (reachable Q entry).

End WithTable.

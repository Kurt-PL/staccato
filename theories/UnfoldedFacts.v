(** UnfoldedFacts.v -- the facts that the obligations of the run speak of: the root unfolded [D] calls deep, recursion included.  [Rule.call_f] with
    [inline = true] stops at a subroutine that is already in the unfolding, so no depth of it covers a recursive run ; the facts here are those of the walk
    without that stop ([Rule.st_never]).  A run of [fuel] statements deep never stands deeper than [D = fuel] calls. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check CallContract.
Import ListNotations.
Set Implicit Arguments.
(** the walk that only the depth stops ([Rule.call_s] with [Rule.st_never]) *)
Notation call_u P dt := (call_s P dt st_never).
Section WithTable.
Context {TB:Table}.

(** [Rule.facts_of] with [call_u] to depth [D] *)
Definition facts_u (P:prog) (dt:nat -> bool) (D:nat) (g:fn) : facts :=
  let R := HRet in
  let w := open_blk None false 1 facts0 in
  let w := with_C (mkC R 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) w) in
  let F := new_fr P g 0 (Some R) [fname g] (0,0) in
  let '(F, w) := declare_params P g 0 F w in
  let A := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g)) in
  let w := fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in
                                  with_E (s3_copy (nodes (snd pa)) (vnodes F (fst pa))) w) A w in
  let '(F, w) := walk_body P dt (call_u P dt D) (body g) 0 (map fst (params g)) F w in
  close_blk 0 w.

(** (7),(8) of those facts, as a test *)
Definition ok_u_b (P:prog) (entry D:nat) : bool :=
  match find_fn (res_prog P) entry with
  | None => false
  | Some m => let w := facts_u (res_prog P) no_dtor D m in negb (fbad w) && negb (existsb (hold_bad w) (fH w)) end.
Definition ok_u (P:prog) (entry D:nat) : Prop := forall m, find_fn (res_prog P) entry = Some m -> s7_s8_ok (facts_u (res_prog P) no_dtor D m).

End WithTable.

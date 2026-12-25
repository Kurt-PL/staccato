(** LiveTokens.v -- "live in the run => still used by the rule", as a computable statement. *)
(** The instrumented run ([TokenGhost.irun]) logs for every step its
    position in the walk, the tokens it uses and the last token made.  A token [r] that is an ancestor of a token used at the step [j] was made
    at a step [i0 <= j]; if its making is a [Rule.hold], that hold must be [Rule.still_used] at the position of every step from [i0] to [j] at which the object that the making locus starts at
    still lives ([alive_at]; a hold whose object has ended can meet no access, and the rule need not keep it):
    (7) is asked of every access made meanwhile, not of the use alone.  The facts are those of [UnfoldedFacts.facts_u] at depth [fuel]. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Rule Check CallContract TokenGhost UnfoldedFacts.
From Staccato Require Import Wf.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Section Log.
  Variable use6 : bool.      (* [false]: the mutant of the rule without (6), for the tests *)
  Variable w : facts.
  Variable g : ghost.
  Definition hold_of (p:nat) (n:node) : option hold := find (fun h => Nat.eqb (hpos h) p && node_eqb (hnode h) n) (fH w).
  Notation step := (nat * list nat * nat)%type.
  Definition spos (s:step) : nat := fst (fst s).
  (** the steps from the first one after which the token [r] is made *)
  Fixpoint from (r:nat) (l:list step) : list step :=
    match l with [] => [] | s :: t => if Nat.leb r (snd s) then l else from r t end.
  (** [l]: the steps from the making of [r], [j]: how many of them up to the last use; [None]: still used at all of them *)
  Definition uses_ (r:nat) (s:step) : bool :=
    match snd (fst s) with
    | 0 :: _ => false
    | us => existsb (fun u => existsb (Nat.eqb r) (anc_of g u)) us end.
  (** the object at which the locus of the making starts is still the same one at the step [s]: no new lap of a loop around its declaration
      has begun, and the run has not left its block.  Only such a step can access that locus again (a later object of the same declaration,
      as of a parameter of a subroutine called again, is another object) *)
  Definition alive_at (h:hold) (s:step) : bool :=
    match hborn h with
    | None => true
    | Some (bo,_) =>
        match snd (fst s) with
        | 0 :: e :: _ => negb (existsb (fun lb => Nat.eqb (bs (blook w lb)) (S (spos s)) && Nat.eqb (be (blook w lb)) e && within_ w bo lb)
                                       (seq 0 (fnblk w)))
        | _ => Nat.leb (bs (blook w bo)) (spos s) && Nat.leb (spos s) (be (blook w bo)) end
    end.
  Definition is_lap (s:step) : bool := match snd (fst s) with 0 :: _ => true | _ => false end.
  Fixpoint while_alive (h:hold) (l:list step) : list step :=
    match l with [] => [] | s :: t => if alive_at h s then s :: while_alive h t else [] end.
  Fixpoint upto_last (r:nat) (l:list step) : list step :=
    match l with
    | [] => []
    | s :: t => let q := upto_last r t in match q with [] => if uses_ r s then [s] else [] | _ => s :: q end
    end.
  Record res_ := mkRes { rbad : option (nat*nat*nat); rchecks : nat; rnohold : nat }.
  Definition check_tok (log:list step) (a:res_) (r:nat) : res_ :=
    match from r log, alook (gt g) r with
    | (s0 :: t), Some R =>
        match upto_last r (s0 :: t) with
        | [] => a
        | q => match hold_of (spos s0) (tsig R) with
               | Some h => let cs := dep_covers w (hnode h) in let cb := if use6 then carried w h cs else [] in
                   match find (fun s => negb (is_lap s) && negb (used_b w h cs cb (spos s))) (while_alive h q) with
                   | Some s => mkRes (match rbad a with Some b => Some b | None => Some (spos s, spos s0, r) end) (S (rchecks a)) (rnohold a)
                   | None => mkRes (rbad a) (S (rchecks a)) (rnohold a) end
               | None => mkRes (rbad a) (rchecks a) (S (rnohold a)) end
        end
    | _, _ => a end.
  Definition check_log (log:list step) : res_ := fold_left (check_tok log) (seq 1 (gn g)) (mkRes None 0 0).
End Log.

(** (first failure: (position not covered, position of the making, token), tokens checked, used tokens whose making is no hold), and [prem] *)
Definition live_run_ (use6:bool) (P:prog) (entry fuel:nat) (chs:list nat) : res_ * bool :=
  let Q := res_prog P in
  match find_fn Q entry, irun Q entry fuel chs [] with
  | Some m, Some J => (check_log use6 (facts_u Q no_dtor fuel m) (ig J) (rev (ilog J)), prem (is_ J))
  | _, _ => (mkRes None 0 0, false)
  end.
Definition live_run := live_run_ true.
(** the positions of the run are those of the walk: the walk of the root ends at [1 + npos] *)
Definition pos_ok (P:prog) (entry D:nat) : bool :=
  let Q := res_prog P in
  match find_fn Q entry with
  | None => true
  | Some m => Nat.eqb (be (blook (facts_u Q no_dtor D m) 0)) (1 + fold_right (fun y n => npos Q D y + n) 0 (body m))
  end.


End WithTable.

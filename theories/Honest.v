(** Honest.v -- the hypothesis on a run for managed references made from `%`. *)
(** Such a reference is one made by [SMng], or a managed reference
    loaded from a cell by another origin than the one it was stored by ([TraceSem.tload]: it counts as made from `%` at that load).  Whoever
    makes it vouches at that moment: the referent does not end, and had not ended, while the reference is used ([Hlive]); nothing that is used
    later overlaps it, with one of the two exclusive and the other permitting stores: no name ([Hname]), no other managed reference ([Hroot]).
    Afterwards it is ordinary.  The same [honest] serves both halves of safety, no dangling reference and no disturbed `$`.  [Sem.v] is the run itself and knows none of this: the books of origins are
    ghost state of the trace ([RunToTrace.texec_exec]: the run is the same run).  The second half is therefore said of the trace. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Trace TraceSem.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** the trace is taken over the resolved form (every binding has a number of its own: [Syntax.resolve_fn]), which is what the rule judges and what
    [Wf] types; a lowered programme and its resolved form have the same runs ([Resolve]). *)
Definition tr_of (P:prog) (entry fuel:nat) (chs:list nat) : trace := trace_of (map resolve_fn P) entry fuel chs.
Definition xs_of (P:prog) (entry fuel:nat) (chs:list nat) : uses := vuses (tr_of P entry fuel chs).
Definition honest (P:prog) (entry fuel:nat) (chs:list nat) : Prop :=
  Hname (tr_of P entry fuel chs) (xs_of P entry fuel chs) /\ Hlive (tr_of P entry fuel chs) (xs_of P entry fuel chs)
  /\ Hroot (tr_of P entry fuel chs) (xs_of P entry fuel chs).
Definition Unsafe (P:prog) (entry:nat) : Prop :=
  exists fuel chs, honest P entry fuel chs /\ (~ S2 (tr_of P entry fuel chs) (xs_of P entry fuel chs) \/ Dangling P entry fuel chs).
Definition honest_b (P:prog) (entry fuel:nat) (chs:list nat) : bool :=
  let tr := tr_of P entry fuel chs in let X := xs_of P entry fuel chs in
  if (if Hname_b tr X then Hlive_b tr X else false) then Hroot_b tr X else false.
End WithTable.

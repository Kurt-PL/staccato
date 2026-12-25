(** Statements.v -- the main theorems and what they assume.
    [soundness]            a well-formed programme that the modular checker accepts has no unsafe honest run.
    Unsafe ([Honest.Unsafe]): an access through a managed reference whose referent has ended, or a write that overlaps the referent of a
    [`$`] still used other than through it.
    [module_below_inline]  what is accepted subroutine by subroutine is accepted unfolded.
    [call_contract]        unfolded bodies make no dependence, seen by the caller, beyond their routes.
    Assumed: [wf] (Wf.v), and [honest] (Honest.v) of a run: a reference made from [%], or loaded by another origin than stored it, is vouched
    for then.  One context: the runs ([Sem.run]) interleave nothing, so no theorem here says anything of two contexts.
    The table of structs is a parameter ([Syntax.Table]): every statement is for every table. *)
From Stdlib Require Import List Arith Bool PeanoNat.
From Staccato Require Import Syntax Sem Lower Rule Check Wf CallContract Trace TraceSem Honest DepthInduction Prefix.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** [soundness].  [Unsafe] quantifies over every fuel and every choice stream; the destructor argument is judged as any [`$`] expression
    ([no_dtor]). *)
Theorem soundness : forall P entry,
  wf P entry = true -> check_module P no_dtor entry = None -> ~ Unsafe P entry.
Proof. intros P entry W A (fuel & chs & Ho & Bad). destruct (run_safety P entry fuel chs W A Ho) as [S2_ Nd].
  destruct Bad as [B|Dg]; [exact (B S2_)|exact (Nd Dg)]. Qed.

(** module <= inline *)
Theorem module_below_inline : forall P dt entry, 
  wf P entry = true -> check_module P dt entry = None -> check_inline P dt entry = None.
Proof. exact module_le_inline. Qed.

(** the contract of a call *)
Theorem call_contract : forall P dt entry, 
  wf P entry = true -> check_module P dt entry = None -> contract_all_b P dt entry = true.
Proof. exact contract_of_call. Qed.

End WithTable.

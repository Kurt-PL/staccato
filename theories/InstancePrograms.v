(** InstancePrograms.v -- whole programmes: every subroutine is accepted by itself, or is an instance of an accepted generic body; then the
    safety theorems hold of the programme. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check Wf Sem Trace TraceSem Honest Statements NoPercent CallContract InstanceAccept InstanceAnyKind.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** [g'], a subroutine of the resolved programme [Q], is covered: accepted as it stands, or an instance of a generic body that is accepted
    (the body is judged in whatever programme [P] gives the signatures that it calls) *)
Definition covered_fn (Q:prog) (root:bool) (g':fn) : Prop :=
  frame_ok Q no_dtor false root g' \/
  (root = false /\ exists (vs:nat -> list nat) (mv:nat -> nat) (P:prog) (g:fn),
     (forall v x, In x (vs v) -> mv x = v) /\ (forall v, NoDup (vs v)) /\ (forall v, vs v <> []) /\
     instance_of vs mv P Q g g' /\ frame_ok P no_dtor false false g) \/
  (* constituents of any kind: [g'] is the [$] instance [g1] of [P1] under weaker types *)
  (root = false /\ exists (vs:nat -> list nat) (mv:nat -> nat) (P:prog) (g:fn) (P1:prog) (g1:fn),
     (forall v x, In x (vs v) -> mv x = v) /\ (forall v, NoDup (vs v)) /\ (forall v, vs v <> []) /\
     instance_of vs mv P P1 g g1 /\ weakening P1 g1 Q g' /\ frame_ok P no_dtor false false g).
Definition all_covered (P:prog) (entry:nat) : Prop :=
  forall n, In n (reachable (res_prog P) entry) ->
    exists g', find_fn (res_prog P) n = Some g' /\ covered_fn (res_prog P) (Nat.eqb n entry) g'.

Theorem instances_accepted : forall P entry, all_covered P entry -> check_module P no_dtor entry = None.
Proof. intros P entry H. apply check_module_spec. intros n I. destruct (H n I) as (g' & E & C). rewrite E.
  destruct C as [C|[(R & vs & mv & P0 & g & A & B & D & IO & F)|(R & vs & mv & P0 & g & P1 & g1 & A & B & D & IO & Wk & F)]]; [exact C| |]; rewrite R.
  - exact (instance_frame_ok A B D no_dtor IO F).
  - exact (instance_any_ok A B D no_dtor IO Wk F). Qed.
Corollary instances_sound : forall P entry, wf P entry = true -> all_covered P entry -> ~ Unsafe P entry.
Proof. intros P entry W H. exact (soundness P entry W (instances_accepted P entry H)). Qed.
End WithTable.

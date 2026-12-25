(** Whole.v -- one theorem for a programme with exits, invocations through subroutine pointers and protocol references, and generic subroutines:
    every initial part of every run of it is safe where it is vouched for ([whole_safe]).  Each subroutine that is reached is of one of four kinds:
    its body is accepted as it stands; it is written from a generic subroutine whose body is accepted ([InstanceWritten.written]); it is the
    dispatcher of a pointer type, of which only signatures are compared ([Dispatcher.target]); or it is an accepted body, of any of these kinds, with
    calls written before its loads that leave in a cell what the bytes in it stand for ([with_calls], [Fill.fill_ok]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest Prefix Statements Indirect Dispatcher InstanceWrite InstanceWritten Fill.
Import ListNotations.
Section WithTable.
Context {TB:Table}.
(** the body [g], accepted in the headings [P], with calls [w] written before its statements; the subroutines that it calls have in [Q] the headings that
    they have in [P], and those written in have no parameters and no routes *)
Definition with_calls (Q:prog) (root:bool) (h:fn) : Prop := exists (w:stmt -> list nat) (P:prog) (g:fn),
  own_b g = true /\ forallb (calls_ok P) (body g) = true /\ (lead_call P g \/ forall k, ins1 w g k = false) /\
  (forall f a, find_fn P f = Some a -> exists b, find_fn Q f = Some b /\ params b = params a /\ ret b = ret a /\ routes b = routes a) /\
  (forall s f, In f (w s) -> exists b, find_fn Q f = Some b /\ params b = [] /\ s12_routes b = []) /\
  frame_ok P no_dtor false root g /\ h = g1 w g.
Definition sound_body (Q:prog) (root:bool) (h:fn) : Prop :=
  frame_ok Q no_dtor false root h \/ (root = false /\ written Q h) \/
  (exists t:ptype, h = dispatcher t /\ forall name, In name (ptargets t) -> exists g, target t Q name g) \/ with_calls Q root h.
Definition sound_programme (P:prog) (entry:nat) : Prop := forall n, In n (reachable (res_prog P) entry) ->
  exists h, find_fn (res_prog P) n = Some h /\ sound_body (res_prog P) (Nat.eqb n entry) h.
Lemma sound_body_ok : forall Q root h, sound_body Q root h -> frame_ok Q no_dtor false root h.
Proof. intros Q root h [F|[[-> (N & P & g & nm & OK & Ge & Ap & Rw & Hd & F & ->)]|[(t & -> & T)|(w & P & g & O & C & L & Sm & Id & F & ->)]]]; [exact F| | |].
  - exact (write_ok N OK P Q g nm Ge Ap Rw Hd no_dtor F).
  - rewrite <- (resolve_dispatcher t). apply dispatcher_ok, T.
  - exact (fill_ok w P Q g C Sm Id O L no_dtor root F). Qed.
Theorem whole_accepted : forall P entry, sound_programme P entry -> check_module P no_dtor entry = None.
Proof. intros P entry H. apply check_module_spec. intros n I. destruct (H n I) as (h & E & S). rewrite E. exact (sound_body_ok _ _ _ S). Qed.
(** SAFETY.  The exits are statements of the bodies ([SLab], [SExit]) *)
Theorem whole_safe : forall P entry fuel chs n, wf P entry = true -> sound_programme P entry ->
  honest_tr (firstn n (tr_of P entry fuel chs)) -> safe_tr (firstn n (tr_of P entry fuel chs)).
Proof. intros P entry fuel chs n W S. apply prefix_soundness; [exact W|exact (whole_accepted _ _ S)]. Qed.
(** the same of a programme with invocations through pointers alone, each body judged on its own text ([Dispatcher.own_accepted]) *)
Theorem indirect_prefix_soundness : forall P D entry fuel chs n,
  wf (lower P D) entry = true -> own_accepted P D entry no_dtor -> types_ok P D ->
  honest_tr (firstn n (tr_of (lower P D) entry fuel chs)) -> safe_tr (firstn n (tr_of (lower P D) entry fuel chs)).
Proof. intros P D entry fuel chs n W O T. apply prefix_soundness; [exact W|exact (lowered_accepted O T)]. Qed.
(** ... and it is accepted with its invocations unfolded, and each invocation keeps the contract of its signature *)
Theorem whole_calls : forall P entry, wf P entry = true -> sound_programme P entry -> check_inline P no_dtor entry = None /\ contract_all_b P no_dtor entry = true.
Proof. intros P entry W S. split; [apply module_below_inline|apply call_contract]; try exact W; exact (whole_accepted P entry S). Qed.
End WithTable.

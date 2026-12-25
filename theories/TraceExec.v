(** TraceExec.v -- [texec] is [exec_s] with the events beside it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Lower Trace TraceSem.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(** [texec] runs the programme: its state and frame are those of [exec_s] *)
Theorem texec_exec : forall P fu s e g sg, fst (texec P fu s e g sg) = exec_s P fu s e sg.
Proof.
  intros P. induction fu as [|f IH]; intros s e g sg; [reflexivity|].
  assert (Go : forall l e g sg,
    fst ((fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
      match l with
      | [] => ((Some e, sg), g)
      | s :: r => match texec P f s e g sg with
                  | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                  | bad => bad end
      end) l e g sg) =
    (fix go (l:list stmt) (e:env) {struct l} : M env :=
      match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end) l e sg).
  { induction l as [|a r IHr]; intros e0 g0' sg0; [reflexivity|].
    cbn -[texec exec_s retstop]. unfold mbind. rewrite <- (IH a e0 g0' sg0). destruct (texec P f a e0 g0' sg0) as [[[e1|] sg1] g1] eqn:E; cbn [fst]; [|reflexivity].
    destruct (retstop a e1); [reflexivity|]. apply IHr. }
  destruct s;
    try (cbn [texec]; match goal with |- context [exec_s ?P0 (S f) ?s0 ?e0 ?sg0] => destruct (exec_s P0 (S f) s0 e0 sg0) as [[?|] ?] end; reflexivity).
  - (* SIf *)
    cbn [texec exec_s]. unfold mbind at 1. destruct (choose 2 sg) as [[c|] sg0]; [|reflexivity]. destruct (Nat.eqb c 0); cbv iota; unfold mbind at 1.
    + rewrite <- (Go a e g sg0). match goal with |- _ = (let (o, s') := fst ?x in _) => destruct x as [[[e1|] sg1] g1] end; cbn [fst]; [|reflexivity].
      destruct (kill_decl e1 (length (decl e)) sg1); reflexivity.
    + rewrite <- (Go b e g sg0). match goal with |- _ = (let (o, s') := fst ?x in _) => destruct x as [[[e1|] sg1] g1] end; cbn [fst]; [|reflexivity].
      destruct (kill_decl e1 (length (decl e)) sg1); reflexivity.
  - (* SLoop *)
    cbn [texec exec_s]. unfold mbind at 1. destruct (choose 2 sg) as [[c|] sg0]; [|reflexivity]. destruct (Nat.eqb c 1); [|reflexivity].
    cbv iota; unfold mbind at 1.
    rewrite <- (IH (SBlk b) e g sg0). destruct (texec P f (SBlk b) e g sg0) as [[[e1|] sg1] g1]; cbn [fst]; [|reflexivity].
    destruct (retstop (SBlk b) e1); [reflexivity|]. apply IH.
  - (* SBlk *)
    cbn [texec exec_s]. unfold mbind at 1. rewrite <- (Go b e g sg).
    match goal with |- _ = (let (o, s') := fst ?x in _) => destruct x as [[[e1|] sg1] g1] end; cbn [fst]; [|reflexivity].
    destruct (kill_decl e1 (length (decl e)) sg1); reflexivity.
  - (* SCall *)
    cbn [texec exec_s]. destruct (find_fn P f0) as [callee|]; [|reflexivity].
    destruct (targs args (params callee) e g sg []) as [g1 pm].
    match goal with |- _ = mbind ?m ?k sg =>
      change (mbind m k sg) with (match m sg with (Some x, s') => k x s' | (None, s') => (None, s') end);
      destruct (m sg) as [[ae|] sg1] end; [|reflexivity].
    cbv zeta. destruct (gfreshn (length (ret_tys (ret callee))) g1) as [rs g2].
    match goal with |- _ = mbind ?m ?k sg1 =>
      change (mbind m k sg1) with (match m sg1 with (Some x, s') => k x s' | (None, s') => (None, s') end) end.
    match goal with |- context [(?go (body callee) ?en (set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((snd ae, frame_of g) :: stk (bks g))) sg1)] => idtac end.
    rewrite <- (Go (body callee) _ (set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ((snd ae, frame_of g) :: stk (bks g))) sg1).
    match goal with |- _ = (let (o, s') := fst ?x in _) => destruct x as [[[ne|] sg2] g3] end; cbn [fst]; [|reflexivity].
    unfold mbind.
    destruct (mfold (fun (po : nat * nat) (_ : unit) => kill (snd po)) (eo ne) tt sg2) as [[u|] sg3]; [|reflexivity].
    destruct dsts as [|d0 dr]; [reflexivity|]. destruct (eret ne) as [r|]; [|reflexivity].
    destruct (recvs (snd ae) (d0 :: dr) r sg3) as [[e4|] sg4]; reflexivity.
  - (* SLab *)
    cbn [texec exec_s]. unfold mbind. rewrite <- (IH (SBlk b) e g sg). destruct (texec P f (SBlk b) e g sg) as [[[e1|] sg1] g1]; reflexivity.
Qed.
End WithTable.

(** RunExtends.v -- a longer run begins with the shorter one: with more steps allowed, the trace is the same as far as it went ([run_extends]).
    So a statement about the first events of a run does not depend on how far the run is followed. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Trace TraceSem ScopeInv RecordEventsOk Honest.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition res : Type := ((option env * Sem.st) * ghost)%type.
Definition ext (g g':ghost) : Prop := exists l, evs g' = l ++ evs g.
Lemma ext_refl : forall g, ext g g. Proof. intro g. exists []. reflexivity. Qed.
Lemma ext_trans : forall a b c, ext a b -> ext b c -> ext a c.
Proof. intros a b c [l A] [m B]. exists (m ++ l). rewrite B, A, app_assoc. reflexivity. Qed.
Lemma ext_eq : forall g g', evs g' = evs g -> ext g g'. Proof. intros g g' E. exists []. exact E. Qed.
Lemma reach_ext : forall g g', Reach g g' -> ext g g'. Proof. intros g g' (l & A & _). exists (rev l). exact A. Qed.
(** [B] goes on where [A] ran out of steps *)
Definition more (A B:res) : Prop := (fst (fst A) <> None -> B = A) /\ ext (snd A) (snd B).
Lemma more_refl : forall A, more A A. Proof. intro A. split; [reflexivity|apply ext_refl]. Qed.

Section Go.
  Variables X Y : stmt -> env -> ghost -> Sem.st -> res.
  Definition lgo (Z:stmt -> env -> ghost -> Sem.st -> res) := fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
      match l with
      | [] => ((Some e, sg), g)
      | s :: r => match Z s e g sg with
                  | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                  | bad => bad end
      end.
  #[local] Unset Implicit Arguments.
  Hypothesis XY : forall s e g sg, evenrefs (tst (bks g)) -> more (X s e g sg) (Y s e g sg).
  Hypothesis Yr : forall s e g sg, evenrefs (tst (bks g)) -> Reach g (snd (Y s e g sg)).
  Lemma lgo_reach : forall l e g sg, evenrefs (tst (bks g)) -> Reach g (snd (lgo Y l e g sg)).
  Proof. induction l as [|s r IH]; intros e g sg E; cbn [lgo]; [apply reach_refl|]. pose proof (Yr s e g sg E) as R.
    destruct (Y s e g sg) as [[[e1|] sg1] g1]; cbn [snd] in *; [|exact R]. destruct (retstop s e1); [exact R|].
    exact (reach_trans R (IH _ _ _ (reach_even R E))). Qed.
  Lemma lgo_more : forall l e g sg, evenrefs (tst (bks g)) -> more (lgo X l e g sg) (lgo Y l e g sg).
  Proof. induction l as [|s r IH]; intros e g sg E; cbn [lgo]; [apply more_refl|]. destruct (XY s e g sg E) as [A B]. pose proof (Yr s e g sg E) as R.
    destruct (X s e g sg) as [[[e1|] sg1] g1]; cbn [fst snd] in *.
    - rewrite A in * by discriminate. cbn [snd] in *. destruct (retstop s e1); [apply more_refl|]. apply IH. exact (reach_even R E).
    - split; [intro N; exfalso; apply N; reflexivity|]. cbn [snd]. eapply ext_trans; [exact B|].
      destruct (Y s e g sg) as [[[e1|] sg2] g2]; cbn [snd] in *; [|apply ext_refl]. destruct (retstop s e1); [apply ext_refl|].
      apply reach_ext, lgo_reach. exact (reach_even R E). Qed.
End Go.

Theorem texec_more : forall P f f' s e g sg, f <= f' -> evenrefs (tst (bks g)) -> more (texec P f s e g sg) (texec P f' s e g sg).
Proof.
  intros P. induction f as [|f IH]; intros f' s e g sg Le E.
  { split; [intro N; exfalso; apply N; reflexivity|]. exact (reach_ext (@texec_reach _ P f' s e g sg E)). }
  destruct f' as [|f']; [lia|]. assert (Le' : f <= f') by lia.
  assert (Go : forall l e g sg, evenrefs (tst (bks g)) -> more (lgo (texec P f) l e g sg) (lgo (texec P f') l e g sg)).
  { apply lgo_more; [intros; apply IH; assumption|intros; apply texec_reach; assumption]. }
  assert (Gr : forall l e g sg, evenrefs (tst (bks g)) -> Reach g (snd (lgo (texec P f') l e g sg))).
  { apply lgo_reach. intros; apply texec_reach; assumption. }
  assert (Kill : forall (A B:res) n0, more A B ->
    let K := fun (R:res) => match R with
        | ((Some e1, sg1), g1) => let r := kill_decl e1 n0 sg1 in (r, match r with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 n0 g1) | _ => gkill e1 n0 g1 end)
        | ((None, sg1), g1) => ((None, sg1), g1) end in more (K A) (K B)).
  { intros [[[e1|] sg1] g1] B n0 [A1 A2] K; cbn [fst snd] in *.
    - rewrite A1 by discriminate. apply more_refl.
    - split; [intro N; exfalso; apply N; reflexivity|]. eapply ext_trans; [exact A2|]. destruct B as [[[e2|] sg2] g2]; cbn [K snd]; [|apply ext_refl].
      destruct (kill_decl e2 n0 sg2) as [[e3|] sg3]; cbn [snd]; [eapply ext_trans; [apply reach_ext, reach_gkill|apply ext_eq; reflexivity]|apply reach_ext, reach_gkill]. }
  destruct s; try (match goal with |- more ?A ?B => change B with A; apply more_refl end).
  - (* SIf *)
    cbn [texec]. destruct (choose 2 sg) as [[c|] sg0]; [|apply more_refl].
    destruct (Nat.eqb c 0); [exact (Kill _ _ (length (decl e)) (Go a e g sg0 E))|exact (Kill _ _ (length (decl e)) (Go b e g sg0 E))].
  - (* SLoop *)
    cbn [texec]. destruct (choose 2 sg) as [[c|] sg0]; [|apply more_refl]. destruct (Nat.eqb c 1); [|apply more_refl].
    destruct (IH f' (SBlk b) e g sg0 Le' E) as [A B]. pose proof (@texec_reach _ P f' (SBlk b) e g sg0 E) as R.
    destruct (texec P f (SBlk b) e g sg0) as [[[e1|] sg1] g1]; cbn [fst snd] in *.
    + rewrite A in * by discriminate. cbn [snd] in R. destruct (retstop (SBlk b) e1); [apply more_refl|]. apply IH; [exact Le'|exact (reach_even R E)].
    + split; [intro N; exfalso; apply N; reflexivity|]. cbn [snd]. eapply ext_trans; [exact B|].
      destruct (texec P f' (SBlk b) e g sg0) as [[[e1|] sg2] g2]; cbn [snd] in *; [|apply ext_refl]. destruct (retstop (SBlk b) e1); [apply ext_refl|].
      apply reach_ext, texec_reach. exact (reach_even R E).
  - (* SBlk *)
    cbn [texec]. exact (Kill _ _ (length (decl e)) (Go b e g sg E)).
  - (* SCall *)
    cbn [texec]. destruct (find_fn P f0) as [callee|]; [|apply more_refl].
    pose proof (reach_targs args (params callee) e g sg []) as Rt. destruct (targs args (params callee) e g sg []) as [g1 pm]. cbn [fst] in Rt.
    match goal with |- more (match ?x with _ => _ end) _ => destruct x as [[ae|] sg1] end; [|apply more_refl].
    destruct (gfreshn (length (ret_tys (ret callee))) g1) as [rs g2] eqn:Fr.
    match goal with |- context [set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) ?k] => set (gin := set_stk (mkG (evs g2) pm [] (nv g2) rs (bks g2)) k) end.
    match goal with |- context [mkEnv ?a [] [] None ?b ?c] => set (ne0 := mkEnv a [] [] None b c) end.
    assert (Rg : Reach g gin). { eapply reach_trans; [exact Rt|]. unfold gfreshn in Fr. injection Fr as _ <-. apply reach_same; reflexivity. }
    pose proof (Go (body callee) ne0 gin sg1 (reach_even Rg E)) as [A B]. pose proof (Gr (body callee) ne0 gin sg1 (reach_even Rg E)) as R.
    unfold lgo in A, B, R.
    match type of B with ext (snd ?x) (snd ?y) => destruct x as [[[ne|] sg2] g3]; cbn [fst snd] in *; [rewrite A by discriminate; apply more_refl|destruct y as [[[ne|] sg2'] g3']] end;
      cbn [fst snd] in *; (split; [intro N; exfalso; apply N; reflexivity|]); [|exact B].
    set (g4 := emit g3' (map (fun po => EEnd (oobj (snd po))) (eo ne) ++ map (fun c => EEnd (vobj c)) (frame_cells g3'))).
    assert (R4 : ext g3' g4) by (apply reach_ext, reach_always, Forall_app; split; apply always_ends).
    set (back := set_stk (mkG (evs g4) (vm g) (vstack g) (nv g4) (rslot g) (bks g4)) (stk (bks g))).
    eapply ext_trans; [exact B|]. eapply ext_trans; [exact R4|].
    match goal with |- ext _ (snd (match ?x with _ => _ end)) => destruct x as [[e3|] sg3] end; cbn [snd]; [|apply ext_eq; reflexivity].
    eapply ext_trans; [apply (@ext_eq g4 back); reflexivity|]. apply reach_ext, reach_snap.
    eapply reach_trans; [|apply reach_always, always_ends]. destruct (eret ne); [apply reach_recvs|]; apply reach_refl.
  - (* SLab *)
    cbn [texec]. destruct (IH f' (SBlk b) e g sg Le' E) as [A B].
    destruct (texec P f (SBlk b) e g sg) as [[[e1|] sg1] g1]; cbn [fst snd] in *.
    + rewrite A by discriminate. apply more_refl.
    + split; [intro N; exfalso; apply N; reflexivity|]. cbn [snd]. destruct (texec P f' (SBlk b) e g sg) as [[[e1|] sg2] g2]; exact B.
Qed.

Theorem run_extends : forall P entry f f' chs, f <= f' -> exists l, tr_of P entry f' chs = tr_of P entry f chs ++ l.
Proof. intros P entry f f' chs Le. unfold tr_of, trace_of, trun. destruct (find_fn (map resolve_fn P) entry) as [m|]; [|exists []; reflexivity].
  destruct (@texec_more (map resolve_fn P) f f' (SBlk (body m)) (env_for (map resolve_fn P) m) (groot m) (init_stn (snum_prog (map resolve_fn P)) chs) Le) as [_ (l & E)];
    [intro u; reflexivity|]. exists (rev l). rewrite E, rev_app_distr. reflexivity. Qed.
Corollary run_prefix : forall P entry f f' chs n, f <= f' -> n <= length (tr_of P entry f chs) -> firstn n (tr_of P entry f' chs) = firstn n (tr_of P entry f chs).
Proof. intros P entry f f' chs n Le Ln. destruct (run_extends P entry chs Le) as [l ->]. rewrite firstn_app. replace (n - length (tr_of P entry f chs)) with 0 by lia.
  apply app_nil_r. Qed.
End WithTable.

(** WayRun.v -- a run leaves a statement only by a way that [Rule.leaves_by] admits. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Ways Stops.
From Staccato Require WalkCounters.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
(** no leaf of the statement counts: the ways that there are *)
Definition no_leaf : stmt -> bool := fun _ => false.

Lemma way_blk : forall P f, (forall s e st e1 st1 k, exec_s P f s e st = (Some e1, st1) -> ewhy e = None -> way_of e1 = Some k -> leaves_by no_leaf s k = true) ->
  forall l e st e1 st1 k,
  (fix go (l:list stmt) (e:env) {struct l} : M env :=
     match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end) l e st = (Some e1, st1) ->
  ewhy e = None -> way_of e1 = Some k -> list_by no_leaf l k = true.
Proof. intros P f IH. induction l as [|s r IHr]; intros e st e1 st1 k H N W.
  - unfold mret in H. injection H as <- _. unfold way_of in W. rewrite N in W. injection W as <-. reflexivity.
  - unfold mbind in H. destruct (exec_s P f s e st) as [[e'|] s1] eqn:X; [|discriminate H]. cbn [list_by]. fold (list_by no_leaf).
    unfold retstop in H. destruct (ewhy e') as [y|] eqn:Y.
    + unfold mret in H. injection H as <- _. pose proof (IH _ _ _ _ _ _ X N W) as L. destruct k as [m|]; [rewrite L; reflexivity|].
      unfold way_of in W. rewrite Y in W. destruct y; discriminate W.
    + assert (W' : way_of e' = Some None) by (unfold way_of; rewrite Y; reflexivity).
      rewrite (IH _ _ _ _ _ _ X N W'), (IHr _ _ _ _ _ H Y W). apply orb_true_r. Qed.
Theorem way_run : forall P f s e st e1 st1 k, exec_s P f s e st = (Some e1, st1) -> ewhy e = None -> way_of e1 = Some k -> leaves_by no_leaf s k = true.
Proof. intros P f. induction f as [|f IH]; intros s e st e1 st1 k H N W; [discriminate H|].
  destruct (compound s) eqn:C.
  2:{ destruct (stops s) eqn:S.
      - destruct s; try discriminate S.
        + cbn [exec_s] in H. unfold mbind in H. destruct (rdrets e 0 vs st) as [[ye|] s1]; [|discriminate H]. unfold mret in H. injection H as <- _. discriminate W.
        + cbn [exec_s] in H. destruct (Nat.eqb _ never_lab); [discriminate H|]. unfold mret in H. injection H as <- _. unfold way_of in W. cbn [ewhy] in W. injection W as <-. cbn [leaves_by]. apply Nat.eqb_refl.
      - pose proof (@step_why _ P f s e st e1 st1 C S H) as Y. unfold way_of in W. rewrite Y, N in W. injection W as <-.
        destruct s; try discriminate C; try discriminate S; reflexivity. }
  pose proof (@way_blk P f IH) as B.
  destruct s; try discriminate C; cbn [exec_s] in H.
  - (* SIf *) unfold mbind at 1 in H. destruct (choose 2 st) as [[c|] s0]; [|discriminate H]. unfold mbind at 1 in H.
    match type of H with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[x|] s2] eqn:X; [|discriminate H] end.
    apply kill_decl_why in H. assert (W' : way_of x = Some k) by (unfold way_of in *; rewrite H in W; exact W).
    rewrite by_if. destruct (Nat.eqb c 0); rewrite (B _ _ _ _ _ _ X N W'); [reflexivity|apply orb_true_r].
  - (* SLoop *) unfold mbind at 1 in H. destruct (choose 2 st) as [[c|] s0]; [|discriminate H]. rewrite by_loop.
    destruct (Nat.eqb c 1).
    2:{ unfold mret in H. injection H as <- _. unfold way_of in W. rewrite N in W. injection W as <-. reflexivity. }
    unfold mbind at 1 in H. destruct (exec_s P f (SBlk b) e s0) as [[x|] s2] eqn:X; [|discriminate H].
    unfold retstop in H. destruct (ewhy x) as [y|] eqn:Y.
    + unfold mret in H. injection H as <- _. pose proof (IH _ _ _ _ _ _ X N W) as L. destruct k as [m|]; [exact L|reflexivity].
    + pose proof (IH _ _ _ _ _ _ H Y W) as L. rewrite by_loop in L. exact L.
  - (* SBlk *) unfold mbind at 1 in H.
    match type of H with context [match ?m st with _ => _ end] => destruct (m st) as [[x|] s2] eqn:X; [|discriminate H] end.
    apply kill_decl_why in H. assert (W' : way_of x = Some k) by (unfold way_of in *; rewrite H in W; exact W).
    rewrite by_blk. exact (B _ _ _ _ _ _ X N W').
  - (* SLab *) unfold mbind in H. destruct (exec_s P f (SBlk b) e st) as [[x|] s2] eqn:X; [|discriminate H]. unfold mret in H. injection H as <- _.
    rewrite at_label_way in W. rewrite by_lab. destruct (way_of x) as [[n|]|] eqn:Wx; [| |discriminate W].
    + pose proof (IH _ _ _ _ _ _ X N Wx) as L. rewrite by_blk in L. destruct (Nat.eqb_spec n l) as [->|Ne]; injection W as <-.
      * rewrite L. apply orb_true_r.
      * rewrite L. destruct (Nat.eqb_spec n l); [contradiction|reflexivity].
    + pose proof (IH _ _ _ _ _ _ X N Wx) as L. rewrite by_blk in L. injection W as <-. rewrite L. reflexivity. Qed.
(** the same for [Rule.outs], which does not admit the exit of the label that says that control never comes here: the run stops there *)
Definition by_outs (o:bool * list nat * bool) (w:option why) : Prop :=
  let '(f, e, t) := o in match w with None => f = true | Some (WExit l) => In l e | Some (WRet _) => t = true end.
Lemma outs_go : forall l, (fix go (l:list stmt) : bool * list nat * bool := match l with [] => (true, [], false) | x::r =>
    let '(f, e, t) := outs x in if f then let '(f2, e2, t2) := go r in (f2, e ++ e2, t || t2) else (false, e, t) end) l = outsl l.
Proof. induction l as [|x r IH]; [reflexivity|]. cbn [outsl]. rewrite <- IH. reflexivity. Qed.
Lemma outs_sif : forall a b, outs (SIf a b) = let '(f, e, t) := outsl a in let '(f2, e2, t2) := outsl b in (f || f2, e ++ e2, t || t2).
Proof. intros. rewrite <- !outs_go. reflexivity. Qed.
Lemma outs_sloop : forall b, outs (SLoop b) = let '(_, e, t) := outsl b in (true, e, t).
Proof. intros. rewrite <- outs_go. reflexivity. Qed.
Lemma outs_sblk : forall b, outs (SBlk b) = outsl b.
Proof. intros. rewrite <- outs_go. reflexivity. Qed.
Lemma outs_slab : forall m b, outs (SLab m b) = let '(f, e, t) := outsl b in (f || smem_ m e, filter (fun x => negb (Nat.eqb x m)) e, t).
Proof. intros. rewrite <- outs_go. reflexivity. Qed.
Lemma by_outs_blk : forall P f, (forall s e st e1 st1, exec_s P f s e st = (Some e1, st1) -> ewhy e = None -> by_outs (outs s) (ewhy e1)) ->
  forall l e st e1 st1,
  (fix go (l:list stmt) (e:env) {struct l} : M env :=
     match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end) l e st = (Some e1, st1) ->
  ewhy e = None -> by_outs (outsl l) (ewhy e1).
Proof. intros P f IH. induction l as [|s r IHr]; intros e st e1 st1 H N.
  - unfold mret in H. injection H as <- _. rewrite N. reflexivity.
  - unfold mbind in H. destruct (exec_s P f s e st) as [[e'|] s1] eqn:X; [|discriminate H]. pose proof (IH _ _ _ _ _ X N) as L. cbn [outsl].
    unfold retstop in H. destruct (ewhy e') as [y|] eqn:Y.
    + unfold mret in H. injection H as <- _. rewrite Y. destruct (outs s) as [[b e0] t]. destruct (outsl r) as [[b2 e2] t2]. destruct b; cbn [by_outs] in L |- *;
        destruct y; try (apply in_or_app; left; exact L); try (rewrite L; reflexivity); exact L.
    + pose proof (IHr _ _ _ _ H Y) as R. destruct (outs s) as [[b e0] t]. cbn [by_outs] in L. rewrite L. destruct (outsl r) as [[b2 e2] t2]. cbn [by_outs] in R |- *.
      destruct (ewhy e1) as [[vs|k]|]; [rewrite R; apply orb_true_r|apply in_or_app; right; exact R|exact R]. Qed.
Theorem outs_run : forall P f s e st e1 st1, exec_s P f s e st = (Some e1, st1) -> ewhy e = None -> by_outs (outs s) (ewhy e1).
Proof. intros P f. induction f as [|f IH]; intros s e st e1 st1 H N; [discriminate H|].
  destruct (compound s) eqn:C.
  2:{ destruct (stops s) eqn:S.
      - destruct s; try discriminate S.
        + cbn [exec_s] in H. unfold mbind in H. destruct (rdrets e 0 vs st) as [[ye|] s1]; [|discriminate H]. unfold mret in H. injection H as <- _. reflexivity.
        + cbn [exec_s] in H. destruct (Nat.eqb l never_lab) eqn:Nv; [discriminate H|]. unfold mret in H. injection H as <- _. cbn [outs ewhy by_outs]. rewrite Nv. left. reflexivity.
      - pose proof (@step_why _ P f s e st e1 st1 C S H) as Y. rewrite Y, N. destruct s; try discriminate C; try discriminate S; reflexivity. }
  pose proof (@by_outs_blk P f IH) as B.
  destruct s; try discriminate C; cbn [exec_s] in H.
  - (* SIf *) unfold mbind at 1 in H. destruct (choose 2 st) as [[c|] s0]; [|discriminate H]. unfold mbind at 1 in H.
    match type of H with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[x|] s2] eqn:X; [|discriminate H] end.
    apply kill_decl_why in H. rewrite H, outs_sif. destruct (Nat.eqb c 0); pose proof (B _ _ _ _ _ X N) as L;
      destruct (outsl a) as [[b1 e1_] t1]; destruct (outsl b) as [[b2 e2_] t2]; cbn [by_outs] in L |- *; destruct (ewhy x) as [[vs|k]|].
    + apply orb_true_iff. left. exact L.
    + apply in_or_app. left. exact L.
    + apply orb_true_iff. left. exact L.
    + apply orb_true_iff. right. exact L.
    + apply in_or_app. right. exact L.
    + apply orb_true_iff. right. exact L.
  - (* SLoop *) unfold mbind at 1 in H. destruct (choose 2 st) as [[c|] s0]; [|discriminate H]. rewrite outs_sloop.
    destruct (Nat.eqb c 1).
    2:{ unfold mret in H. injection H as <- _. rewrite N. destruct (outsl b) as [[b1 e1_] t1]. reflexivity. }
    unfold mbind at 1 in H. destruct (exec_s P f (SBlk b) e s0) as [[x|] s2] eqn:X; [|discriminate H].
    unfold retstop in H. destruct (ewhy x) as [y|] eqn:Y.
    + unfold mret in H. injection H as <- _. pose proof (IH _ _ _ _ _ X N) as L. rewrite Y in L |- *. rewrite outs_sblk in L.
      destruct (outsl b) as [[b1 e1_] t1]. cbn [by_outs] in L |- *. destruct y; exact L.
    + pose proof (IH _ _ _ _ _ H Y) as L. rewrite outs_sloop in L. exact L.
  - (* SBlk *) unfold mbind at 1 in H.
    match type of H with context [match ?m st with _ => _ end] => destruct (m st) as [[x|] s2] eqn:X; [|discriminate H] end.
    apply kill_decl_why in H. rewrite H, outs_sblk. exact (B _ _ _ _ _ X N).
  - (* SLab *) unfold mbind in H. destruct (exec_s P f (SBlk b) e st) as [[x|] s2] eqn:X; [|discriminate H]. unfold mret in H. injection H as <- _.
    pose proof (IH _ _ _ _ _ X N) as L. rewrite outs_sblk in L. rewrite outs_slab. destruct (outsl b) as [[b1 e1_] t1].
    cbn [at_label ewhy]. unfold caught. destruct (ewhy x) as [[vs|k]|]; cbn [by_outs] in L |- *.
    + exact L.
    + destruct (Nat.eqb_spec k l) as [->|Ne]; cbn [by_outs].
      * assert (M : smem_ l e1_ = true) by (apply existsb_exists; exists l; split; [exact L|apply Nat.eqb_refl]). rewrite M. apply orb_true_r.
      * apply filter_In. split; [exact L|]. apply negb_true_iff, Nat.eqb_neq. exact Ne.
    + rewrite L. reflexivity. Qed.
(** a list that no way leaves is never run through *)
Lemma outs_stuck : forall l w, gets_out l = false -> ~ by_outs (outsl l) w.
Proof. intros l w H. unfold gets_out in H. destruct (outsl l) as [[f e] t]. apply orb_false_elim in H as [H T]. apply orb_false_elim in H as [F E].
  subst. destruct e; [|discriminate E]. destruct w as [[vs|k]|]; cbn [by_outs]; [discriminate|intros []|discriminate]. Qed.

End WithTable.

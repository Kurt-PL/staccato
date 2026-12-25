(** GhostErasure.v -- the instrumented run by origins is the run, calls walked through: wherever it has not stopped, [exec_s] gives the same frame and
    state.  (A run whose [OriginGhost.iexec] has stopped, [iok = false], says nothing here.) *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule OriginGhost RunKinds.
From Staccato Require TokenGhost.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Lemma irecv_recvs : forall fr gs xs rs i e s g, fst (irecv fr gs i xs rs e s g) = recvs e xs rs s.
Proof. intros fr gs. induction xs as [|x r IH]; intros rs i e s g; [reflexivity|]. destruct rs as [|y rr]; [reflexivity|].
  cbn [irecv recvs]. unfold mbind. destruct (define e x y s) as [[e2|] s2]; [|reflexivity].
  destruct (pass g (nth i gs None) (vkind y) (vtk e x) (V (HVar fr x) 0) (clk s)) as [g3 t]. apply IH. Qed.
Section R.
  Variable P : prog.
  Variable chk : nat -> node -> env -> st -> ghost -> nat.

  Definition agrees (fu:nat) (x:stmt) (J J':ist) : Prop := exec_s P fu x (ie J) (is_ J) = (Some (ie J'), is_ J').
  (** the statement lists of the run, as [iexec] walks them *)
  Definition igo (f fr:nat) (R:node) (dep:nat) :=
    fix go (l:list stmt) (base cn:nat) (J:ist) {struct l} : ist :=
      match l with [] => J | x::r => let J' := iexec P chk f fr base cn R dep x J in
        if negb (iok J') then J' else if retstop x (ie J') then J' else go r (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) J' end.

  Lemma leaf_agrees : forall f fr R x J,
    (match x with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ => False | _ => True end) ->
    iok (ileaf P chk fr R x J) = true -> agrees (S f) x J (ileaf P chk fr R x J).
  Proof. intros f fr R x J L H. unfold agrees.
    assert (F : exec_s P (S f) x (ie J) (is_ J) = exec_s P 1 x (ie J) (is_ J)) by (destruct x; try contradiction; reflexivity).
    rewrite F. unfold ileaf in *. destruct (exec_s P 1 x (ie J) (is_ J)) as [[e'|] s']; [|discriminate H]. reflexivity. Qed.

  (** the arguments of a call *)
  Lemma iargs_agrees : forall fr cn args ps J gp vs J1 gp1, length args = length ps ->
    iargs fr cn args ps J gp = (vs, J1, gp1) -> iok J = true -> iok J1 = true ->
    rdargs args ps (ie J) (is_ J) = (Some (vs, ie J1), is_ J1).
  Proof. intros fr cn. induction args as [|a args IH]; intros ps J gp vs J1 gp1 L H O O1.
    - destruct ps; [|discriminate L]. cbn [iargs] in H. injection H as <- <- <-. reflexivity.
    - destruct ps as [|q qs]; [discriminate L|]. cbn [length] in L. injection L as L. cbn [iargs] in H.
      cbn [rdargs hd_error option_map tl]. unfold mbind.
      destruct (rdt (ie J) a (tkind (Some (snd q))) (is_ J)) as [[xe|] s] eqn:Rd.
      2: { injection H as _ <- _. discriminate O1. }
      destruct (pass (ig J) (alook (gv (ig J)) a) (vk (ie J) a) (tkind (Some (snd q))) (V (HArg fr cn (fst q)) 0) (clk (is_ J))) as [g t].
      match type of H with context [iargs fr cn args qs ?J0 ?gp0] => destruct (iargs fr cn args qs J0 gp0) as [[vs' J2] gp2] eqn:R end.
      injection H as <- <- <-. pose proof (IH _ _ _ _ _ _ L R O O1) as A. cbn [ie is_] in A. rewrite A. reflexivity. Qed.

  (** every call of the run passes as many arguments as there are parameters *)
  Definition arity (x:stmt) : Prop := forall v g args h, In (SCall v g args) (Lower.st_all x) -> find_fn P g = Some h -> length args = length (params h).
  Definition arity_prog : Prop := forall g h x, find_fn P g = Some h -> In x (body h) -> arity x.
  Lemma arity_sub : forall x y, arity x -> (forall z, In z (Lower.st_all y) -> In z (Lower.st_all x)) -> arity y.
  Proof. intros x y H Su v g args h Iy Fg. apply (H v g args h); [apply Su, Iy|exact Fg]. Qed.

  Theorem iexec_agrees : arity_prog -> forall fu x fr base cn R dep J, arity x -> iok J = true ->
    iok (iexec P chk fu fr base cn R dep x J) = true -> agrees fu x J (iexec P chk fu fr base cn R dep x J).
  Proof.
    intros Ap. induction fu as [|f IH]; intros x fr base cn R dep J Ar O H.
    - cbn [iexec] in H. rewrite O in H. discriminate H.
    - assert (Sub : forall l, (forall y, In y l -> arity y) -> forall fr0 R0 dep0 b c J0, iok J0 = true -> iok (igo f fr0 R0 dep0 l b c J0) = true ->
                execl P f l (ie J0) (is_ J0) = (Some (ie (igo f fr0 R0 dep0 l b c J0)), is_ (igo f fr0 R0 dep0 l b c J0))).
      { induction l as [|a r IHr]; intros Al fr0 R0 dep0 b c J0 O0 H0; [reflexivity|].
        cbn [igo] in H0 |- *. cbn [execl]. unfold mbind. fold (execl P f).
        destruct (negb (iok (iexec P chk f fr0 b c R0 dep0 a J0))) eqn:N.
        + rewrite H0 in N. discriminate N.
        + apply negb_false_iff in N. pose proof (IH a fr0 b c R0 dep0 J0 (Al _ (or_introl eq_refl)) O0 N) as A. unfold agrees in A. rewrite A.
          destruct (retstop a (ie (iexec P chk f fr0 b c R0 dep0 a J0))); [reflexivity|]. apply IHr; auto. intros y Iy. apply Al. right. exact Iy. }
      assert (Inl : forall (l:list stmt) y, In y l -> forall z, In z (Lower.st_all y) -> In z (flat_map Lower.st_all l)).
      { intros l y Iy z Iz. apply in_flat_map. eauto. }
      assert (Kill : forall J1 n0, iok (ikill J1 n0) = true ->
        iok J1 = true /\ kill_decl (ie J1) n0 (is_ J1) = (Some (ie (ikill J1 n0)), is_ (ikill J1 n0))).
      { intros J1 n0 K. unfold ikill in *. destruct (iok J1) eqn:O1; [|congruence]. split; [reflexivity|].
        destruct (kill_decl (ie J1) n0 (is_ J1)) as [[e'|] s']; [reflexivity|discriminate K]. }
      cbn [iexec] in H |- *. rewrite O in H |- *. cbn [negb] in H |- *. unfold agrees.
      destruct x;
        try (match goal with |- context [ileaf P chk fr R ?y J] => exact (@leaf_agrees f fr R y J Logic.I H) end).
      + (* SIf *)
        assert (Aa : forall y, In y a -> arity y).
        { intros y Iy. eapply arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_if. right. apply in_or_app. left. exact (Inl a y Iy z Iz). }
        assert (Ab : forall y, In y b -> arity y).
        { intros y Iy. eapply arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_if. right. apply in_or_app. right. exact (Inl b y Iy z Iz). }
        unfold ichoose in *. cbn [exec_s]. unfold mbind at 1. destruct (choose 2 (is_ J)) as [[c|] s0] eqn:Ch;
          [|unfold choose in Ch; destruct (ch (is_ J)); discriminate Ch].
        set (J0 := iput J (ie J) s0) in *. fold (igo f fr R dep) in H |- *. fold (execl P f) in *.
        destruct (Kill _ _ H) as [O1 K]. unfold mbind. destruct (Nat.eqb c 0).
        * etransitivity; [|exact K]. pose proof (Sub a Aa fr R dep base cn J0 O O1) as G.
          change (ie J0) with (ie J) in G. change (is_ J0) with s0 in G. rewrite G. reflexivity.
        * etransitivity; [|exact K]. match type of O1 with iok (igo _ _ _ _ _ ?bb ?cc _) = _ => pose proof (Sub b Ab fr R dep bb cc J0 O O1) as G end.
          change (ie J0) with (ie J) in G. change (is_ J0) with s0 in G. rewrite G. reflexivity.
      + (* SLoop *)
        unfold ichoose in *. cbn [exec_s]. unfold mbind at 1.
        destruct (choose 2 (is_ J)) as [[c|] s0] eqn:Ch; [|unfold choose in Ch; destruct (ch (is_ J)); discriminate Ch].
        set (J0 := iput J (ie J) s0) in *. destruct (Nat.eqb c 1) eqn:Ec; [|reflexivity].
        assert (O0 : iok J0 = true) by exact O.
        assert (Ab : arity (SBlk b)).
        { intros v g args h Iz Fg. apply (Ar v g args h); [|exact Fg]. rewrite st_all_blk in Iz. rewrite st_all_loop.
          destruct Iz as [Iz|Iz]; [discriminate Iz|right; exact Iz]. }
        destruct (negb (iok (iexec P chk f fr base cn R dep (SBlk b) J0))) eqn:N.
        * rewrite H in N. discriminate N.
        * apply negb_false_iff in N. pose proof (IH (SBlk b) fr base cn R dep J0 Ab O0 N) as A. unfold agrees in A. cbn [ie is_ J0 iput] in A.
          unfold mbind. rewrite A. destruct (retstop (SBlk b) (ie (iexec P chk f fr base cn R dep (SBlk b) J0))); [reflexivity|].
          exact (IH (SLoop b) _ _ _ _ _ _ Ar N H).
      + (* SBlk *)
        assert (Ab : forall y, In y b -> arity y).
        { intros y Iy. eapply arity_sub; [exact Ar|]. intros z Iz. rewrite st_all_blk. right. exact (Inl b y Iy z Iz). }
        cbn [exec_s]. fold (igo f fr R dep) in H |- *. fold (execl P f). destruct (Kill _ _ H) as [O1 K]. unfold mbind. etransitivity; [|exact K].
        rewrite (Sub b Ab fr R dep base cn J O O1). reflexivity.
      + (* SCall *)
        cbn [exec_s]. fold (execl P f) rdargs. destruct (find_fn P f0) as [h|] eqn:Fg.
        2: { cbn [istop iok] in H. discriminate H. }
        destruct dep as [|d]. { cbn [istop iok] in H. discriminate H. }
        destruct (iargs fr cn args (params h) J []) as [[vs J1] gp] eqn:Ia.
        destruct (negb (iok J1)) eqn:N1. { rewrite H in N1. discriminate N1. }
        apply negb_false_iff in N1. cbv zeta in H |- *. fold (igo f (S base) (V (HRes fr cn) 0) d) in H |- *.
        assert (Ln : length args = length (params h)).
        { apply (Ar dsts f0 args h); [|exact Fg]. left; reflexivity. }
        pose proof (iargs_agrees _ _ _ _ _ _ Ln Ia O N1) as Ra. unfold mbind at 1. rewrite Ra. cbn [fst snd].
        match type of H with context [igo f (S base) ?R0 d (body h) (S base) 1 ?J0] => set (Je := J0) in *; set (J2 := igo f (S base) R0 d (body h) (S base) 1 Je) in * end.
        destruct (negb (iok J2)) eqn:N2. { rewrite H in N2. discriminate N2. }
        apply negb_false_iff in N2. assert (Oe : iok Je = true) by reflexivity.
        pose proof (Sub (body h) (fun y Iy => Ap _ _ _ Fg Iy) (S base) (V (HRes fr cn) 0) d (S base) 1 Je Oe N2) as G. fold J2 in G.
        change (ie Je) with (mkEnv (bind_params (combine (params h) vs) []) [] [] None (frame_ti P h) (ret h)) in G. change (is_ Je) with (is_ J1) in G.
        unfold mbind at 1. rewrite G. unfold mbind at 1.
        destruct (mfold (fun (po:nat*nat) (_:unit) => kill (snd po)) (eo (ie J2)) tt (is_ J2)) as [[u|] s3] eqn:Kl.
        2: { cbn [istop iok] in H. discriminate H. }
        destruct dsts as [|vv vr]; [reflexivity|].
        destruct (eret (ie J2)) as [rv|]. 2: { cbn [istop iok] in H. discriminate H. }
        unfold mbind.
        match type of H with context [irecv ?fr0 ?gs ?n ?xs ?rs ?e0 ?s0 ?g1] =>
          pose proof (@irecv_recvs fr0 gs xs rs n e0 s0 g1) as Q; destruct (irecv fr0 gs n xs rs e0 s0 g1) as [[[e2|] s4] g3] end;
          cbn [fst] in Q; [|cbn [istop iok] in H; discriminate H]. cbn [ie is_ imark]. rewrite <- Q. reflexivity.
      + (* SLab *)
        assert (Ab : arity (SBlk b)).
        { intros v g args h Iz Fg. apply (Ar v g args h); [|exact Fg]. destruct Iz as [Iz|Iz]; [discriminate Iz|right; exact Iz]. }
        cbv zeta in H |- *. destruct (negb (iok (iexec P chk f fr base cn R dep (SBlk b) J))) eqn:N; [rewrite H in N; discriminate N|].
        apply negb_false_iff in N. pose proof (IH (SBlk b) fr base cn R dep J Ab O N) as A. unfold agrees in A. cbn [exec_s]. unfold mbind. rewrite A. reflexivity. Qed.
End R.
End WithTable.

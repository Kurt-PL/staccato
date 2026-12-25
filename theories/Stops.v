(** Stops.v -- the reason for which a frame stops ([Sem.ewhy]): only a [return], an exit and the end of a block with a label change it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
(** the way in which a statement was left ([Rule.leaves_by]): [Some None], at its end; [Some (Some l)], for the label [l]; [None], by a [return] *)
Definition way_of (e:env) : option (option nat) := match ewhy e with None => Some None | Some (WExit l) => Some (Some l) | Some (WRet _) => None end.
Definition stops (s:stmt) : bool := match s with SRet _ | SExit _ => true | _ => false end.

Lemma rd_why : forall e v b s x s', rd e v b s = (Some x, s') -> ewhy (snd x) = ewhy e.
Proof. intros e v b s x s' H. unfold rd in H. destruct (alook (ev e) v) as [[|k l lam f]|]; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. injection H as <- _. cbn [snd]. match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. Qed.
Lemma rdt_why : forall e v tk s x s', rdt e v tk s = (Some x, s') -> ewhy (snd x) = ewhy e.
Proof. intros e v tk s x s' H. unfold rdt in H. destruct (alook (ev e) v) as [[|k l lam f]|]; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. injection H as <- _. cbn [snd]. match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. Qed.
Lemma define_why : forall e v x s e' s', define e v x s = (Some e', s') -> ewhy e' = ewhy e.
Proof. intros e v x s e' s' H. unfold define in H. destruct (in_force e v); [|discriminate H]. unfold mret in H. injection H as <- _. reflexivity. Qed.
Lemma recvs_why : forall xs rs e s e' s', recvs e xs rs s = (Some e', s') -> ewhy e' = ewhy e.
Proof. induction xs as [|x r IH]; intros rs e s e' s' H; [injection H as <- _; reflexivity|]. destruct rs as [|y rr]; [injection H as <- _; reflexivity|].
  cbn [recvs] in H. unfold mbind in H. destruct (define e x y s) as [[e2|] s2] eqn:D; [|discriminate H]. rewrite (IH _ _ _ _ _ H). exact (define_why _ _ _ _ D). Qed.
Lemma kill_decl_why : forall e n s e' s', kill_decl e n s = (Some e', s') -> ewhy e' = ewhy e.
Proof. intros e n s e' s' H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?f ?l e s] => assert (A : forall l0 x s0 y s1, mfold f l0 x s0 = (Some y, s1) -> ewhy y = ewhy x);
    [|destruct (mfold f l e s) as [[a|] s2] eqn:F; [|discriminate H]] end.
  { induction l0 as [|d r IH]; intros x s0 y s1 G; [injection G as <- _; reflexivity|]. cbn [mfold] in G. unfold mbind in G.
    match type of G with context [match ?m s0 with _ => _ end] => destruct (m s0) as [[x1|] s2] eqn:X; [|discriminate G] end.
    rewrite (IH _ _ _ _ G). destruct (alook (eo x) (dn d)); [destruct (kill n0 s0) as [[u|] s3]; [|discriminate X]|]; unfold mret in X; injection X as <- _; reflexivity. }
  injection H as <- _. cbn [ewhy]. exact (A _ _ _ _ _ F). Qed.
Lemma rdargs_why : forall args (ps:list (nat*ty)) e s x s',
  (fix rdargs (l:list nat) (ps:list (nat*ty)) (e:env) : M (list val * env) :=
     match l with [] => mret ([],e)
     | a::r => xe <- rdt e a (tkind (option_map snd (hd_error ps))) ;; yr <- rdargs r (tl ps) (snd xe) ;; mret (fst xe::fst yr, snd yr) end) args ps e s = (Some x, s') ->
  ewhy (snd x) = ewhy e.
Proof. induction args as [|a r IH]; intros ps e s x s' H; [injection H as <- _; reflexivity|]. unfold mbind at 1 in H.
  destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] s1] eqn:R; [|discriminate H]. unfold mbind at 1 in H.
  match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[yr|] s2] eqn:Y; [|discriminate H] end.
  injection H as <- _. cbn [snd]. rewrite (IH _ _ _ _ _ Y). exact (rdt_why _ _ _ _ R). Qed.
(** what follows the body of an invocation *)
Lemma back_why : forall (ne:env) dsts e1 s e3 s',
  (_ <- mfold (fun po (_:unit) => kill (snd po)) (eo ne) tt ;;
   match dsts with [] => mret e1 | _ :: _ => match eret ne with None => mabort | Some rs => recvs e1 dsts rs end end) s = (Some e3, s') -> ewhy e3 = ewhy e1.
Proof. intros ne dsts e1 s e3 s' H. unfold mbind in H. destruct (mfold _ _ _ _) as [[u|] s1]; [|discriminate H].
  destruct dsts; [injection H as <- _; reflexivity|]. destruct (eret ne); [exact (recvs_why _ _ _ _ H)|discriminate H]. Qed.

Theorem step_why : forall P f x e s e1 s1, compound x = false -> stops x = false -> exec_s P (S f) x e s = (Some e1, s1) -> ewhy e1 = ewhy e.
Proof.
  intros P f x e s e1 s1 C N H. destruct x; try discriminate C; try discriminate N; cbn [exec_s] in H.
  all: repeat (first
    [ match type of H with mret ?a ?s0 = (Some ?b, _) => unfold mret in H; injection H as H _; rewrite <- H; try reflexivity end
    | match type of H with define _ _ _ _ = _ => apply define_why in H; rewrite H; try reflexivity end
    | match type of H with (None, _) = _ => discriminate H end
    | match type of H with mabort _ = _ => discriminate H end
    | match type of H with deadderef _ = _ => discriminate H end
    | match type of H with mbind (rdt ?e0 ?v ?t) _ ?s0 = _ => let R := fresh "R" in unfold mbind at 1 in H; destruct (rdt e0 v t s0) as [[?|] ?] eqn:R; [apply rdt_why in R|discriminate H] end
    | match type of H with mbind (rd ?e0 ?v ?t) _ ?s0 = _ => let R := fresh "R" in unfold mbind at 1 in H; destruct (rd e0 v t s0) as [[?|] ?] eqn:R; [apply rd_why in R|discriminate H] end
    | match type of H with mbind ?m _ ?s0 = _ => unfold mbind at 1 in H; destruct (m s0) as [[?|] ?]; [|discriminate H] end
    | match type of H with (if ?c then _ else _) _ = _ => destruct c end
    | match type of H with (match ?o with _ => _ end) _ = _ => lazymatch o with find_fn _ _ => fail | _ => destruct o end end ]);
    cbn [env_set decl_obj decl_var ewhy]; try assumption; try reflexivity.
  (* SCall *)
  destruct (find_fn P f0) as [h|]; [|discriminate H]. unfold mbind at 1 in H.
  match type of H with context [match ?m s with _ => _ end] => destruct (m s) as [[ae|] s2] eqn:R; [apply rdargs_why in R|discriminate H] end.
  cbv zeta in H. unfold mbind at 1 in H.
  match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[ne|] s3]; [|discriminate H] end.
  apply back_why in H. congruence. Qed.
Lemma at_label_way : forall l e, way_of (at_label l e) = match way_of e with Some (Some k) => if Nat.eqb k l then Some None else Some (Some k) | w => w end.
Proof. intros l e. unfold way_of, at_label, caught. cbn [ewhy]. destruct (ewhy e) as [[vs|k]|]; try reflexivity. destruct (Nat.eqb k l); reflexivity. Qed.
End WithTable.

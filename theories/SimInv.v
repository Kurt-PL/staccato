(** SimInv.v -- what relates a run of [Sem] to its trace at a statement boundary: the places of the trace at which [Sem] holds values (variables,
    hidden bindings, result slots, cells), the test that a value is a token of the same tribe and referent ([val_ok]), and what a trace that grows
    keeps about older tokens. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Trace TraceProof TraceSem.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** what is held: the place of the trace, and the value of [Sem] there *)
Definition holding := (Trace.place * val)%type.
Definition vplace (c:nat) : Trace.place := (vobj c, []).
Definition h_frame (e:env) (vm:list (nat*nat)) : list holding :=
  map (fun p => (vplace (match alook vm (fst p) with Some c => c | None => 0 end), snd p)) (ev e).
Fixpoint h_hidden (ds:list dent) (st:list (option nat)) : list holding :=
  match ds, st with
  | d :: r, o :: s => match dsv d with Some x => [(vplace (match o with Some c => c | None => 0 end), x)] | None => [] end ++ h_hidden r s
  | _, _ => [] end.
(** the places of the leaves of the result in the result slot [rs]; the first is the slot itself *)
Definition rplace (rs i:nat) : Trace.place := vplace (rs + i).
Fixpoint hres (rs i:nat) (xs:list val) : list holding := match xs with [] => [] | x :: r => (rplace rs i, x) :: hres rs (S i) r end.
Definition h_cells (sg:Sem.st) : list holding :=
  flat_map (fun p => if alive (snd p) then map (fun c => ((oobj (fst p), fst c), snd c)) (cells (snd p)) else []) (objt sg).

Section Clauses.
(** [tr]: the trace up to the boundary *)
Variable tr : trace.
Let mem := sm (Trace.st tr (length tr)).
Definition tribe_ok (k:kd) (t:nat) : bool :=
  match k with
  | KX => excl tr t && stor tr t | KN => excl tr t && negb (stor tr t)
  | KM => stor tr t && negb (excl tr t) | KS => negb (stor tr t) && negb (excl tr t) | KR => false end.
Definition val_ok (h:holding) : bool :=
  match snd h with
  | VRef KR _ _ _ | VDead => isNone (look mem (fst h))
  | VRef k l _ _ => match look mem (fst h) with
                    | Some t => tok tr t && tribe_ok k t && pleqb (des tr t) (eloc l)
                    | None => false end
  end.
End Clauses.

Unset Implicit Arguments.

(* ---------- a trace that grows ---------- *)
Lemma firstn_le_app : forall (tr l:trace) i, i <= length tr -> firstn i (tr ++ l) = firstn i tr.
Proof. intros tr l i H. rewrite firstn_app. replace (i - length tr) with 0 by lia. cbn. apply app_nil_r. Qed.
Lemma st_app : forall tr l i, i <= length tr -> Trace.st (tr ++ l) i = Trace.st tr i.
Proof. intros. unfold Trace.st. rewrite firstn_le_app by assumption. reflexivity. Qed.
Section Grow.
Variables (tr l:trace).
Lemma nth_old : forall t, t < length tr -> nth_error (tr ++ l) t = nth_error tr t.
Proof. intros. apply nth_error_app1. assumption. Qed.
Lemma des_old : forall t, t < length tr -> des (tr ++ l) t = des tr t.
Proof. intros. unfold des. rewrite st_app by lia. reflexivity. Qed.
Lemma excl_old : forall t, t < length tr -> excl (tr ++ l) t = excl tr t.
Proof. intros. unfold excl. rewrite nth_old by assumption. reflexivity. Qed.
Lemma stor_old : forall t, t < length tr -> stor (tr ++ l) t = stor tr t.
Proof. intros. unfold stor. rewrite nth_old by assumption. reflexivity. Qed.
Lemma wide_old : forall t, t < length tr -> wide (tr ++ l) t = wide tr t.
Proof. intros. unfold wide. rewrite excl_old, stor_old by assumption. reflexivity. Qed.
Lemma tok_old : forall t, t < length tr -> tok (tr ++ l) t = tok tr t.
Proof. intros. unfold tok. rewrite nth_old by assumption. reflexivity. Qed.

(* ---------- events that leave the references where they are ---------- *)
Definition quiet (e:event) : bool := match e with ERead _ | ETouch _ => true | _ => false end.
Lemma run_quiet : forall (q:trace) i s, forallb quiet q = true -> run_from i q s = s.
Proof. induction q as [|e q IH]; intros i s H; [reflexivity|]. cbn in H. apply andb_prop in H as [He H].
  cbn. rewrite IH by assumption. destruct e; try discriminate; reflexivity. Qed.
Lemma mem_quiet : forallb quiet l = true -> sm (Trace.st (tr ++ l) (length (tr ++ l))) = sm (Trace.st tr (length tr)).
Proof. intros Q. unfold Trace.st. rewrite !firstn_all, run_from_app, run_quiet by assumption. reflexivity. Qed.

End Grow.

End WithTable.

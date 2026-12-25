(** PrefixExamples.v -- instances of [Prefix.prefix_soundness].
    [RawAccess.twice]: accepted; one [$] is put in a raw cell and taken out twice, and both are used.  The second use is the event 8.
    - the run as a whole is not honest, and breaks a [$]: [Statements.soundness] says nothing of it;
    - the first 8 events are honest taken by themselves (the second reference is not used in them), and the theorem gives their safety;
    - the first 9 are not honest and not safe: honesty of the events that safety is concluded of cannot be dropped.
    [NonVacuity.bad]: refused; honest, safe for its first 2 events and dangling at the third: acceptance cannot be dropped. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample RawAccess NonVacuity.
Import ListNotations.
#[local] Existing Instance table0.

(* a notation, not a definition: the kernel would otherwise try to compare the runs by lazy evaluation *)
Local Notation tr := (tr_of (main_ twice) 1 40 []).

(** the programme writes through both references *)
Example tr_uses : length tr = 14 /\ nth_error tr 5 = Some (EWild (7,[]) TX (6,[])) /\ nth_error tr 6 = Some (EWild (9,[]) TX (6,[]))
  /\ nth_error tr 7 = Some (ETouch (7,[Dr;F 0])) /\ nth_error tr 8 = Some (ETouch (9,[Dr;F 0])) /\ derefs tr 7 = [5] /\ derefs tr 8 = [6].
Proof. repeat match goal with |- _ /\ _ => split end; vm_once. Qed.

Lemma prefix_honest : honest_tr (firstn 8 tr).
Proof. split; [|split].
  - apply Hname_ok. vm_compute. reflexivity.
  - intros w i _ N _.
    assert (E : forallb (fun e => match e with EEnd _ => false | _ => true end) (firstn 8 tr) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in E. discriminate (E _ (nth_error_In _ _ N)).
  - apply Hroot_ok. vm_compute. reflexivity. Qed.

Theorem prefix_safe : safe_tr (firstn 8 tr).
Proof. pose proof prefix_honest as H. exact (prefix_soundness (main_ twice) 1 40 [] 8 (proj1 twice_accepted) (proj2 twice_accepted) H). Qed.

Lemma live_at : forall n t i j, i <= j -> j < length (firstn n tr) -> In t (derefs (firstn n tr) j) -> live (firstn n tr) (vuses (firstn n tr)) t i.
Proof. intros n t i j A B C. exists j, t. repeat split; try assumption; [left; exact C|constructor]. Qed.

(** judged over the whole run, the two references made from [%] are both wanted at once *)
Theorem whole_dishonest : ~ honest (main_ twice) 1 40 [].
Proof. intros (_ & _ & HR). unfold xs_of in HR.
  rewrite <- (firstn_all tr) in HR.
  assert (Z : overlap (des (firstn (length tr) tr) 5) (des (firstn (length tr) tr) 6) = false).
  { apply HR; [lia|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity| |].
    - apply live_at with 7; [lia|vm_compute; lia|vm_compute; auto].
    - apply live_at with 8; [lia|vm_compute; lia|vm_compute; auto]. }
  vm_compute in Z. discriminate Z. Qed.

(** one event more, and the conclusion fails *)
Theorem longer_unsafe : ~ S2 (firstn 9 tr) (vuses (firstn 9 tr)).
Proof. intro H.
  assert (L : live (firstn 9 tr) (vuses (firstn 9 tr)) 6 7) by (apply live_at with 8; [lia|vm_compute; lia|vm_compute; auto]).
  destruct (H 6 7 (7,[Dr;F 0]) KWrite (6,[0]) [5]) as (u & r & E & C);
    [vm_compute; reflexivity|vm_compute; reflexivity|lia|exact L|vm_compute; auto|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
  injection E as <- <-. inversion C as [|a t b B]; subst. vm_compute in B. discriminate B. Qed.

Corollary longer_dishonest : ~ honest_tr (firstn 9 tr).
Proof. intro H. pose proof longer_unsafe as U. exact (U (proj1 (prefix_soundness (main_ twice) 1 40 [] 9 (proj1 twice_accepted) (proj2 twice_accepted) H))). Qed.

(* ---------- acceptance ---------- *)
Local Notation tb := (tr_of bad 1 20 []).
Lemma bad_prefix_honest : honest_tr (firstn 3 tb).
Proof. split; [|split].
  - apply Hname_ok. vm_compute. reflexivity.
  - intros w i W _ _. exfalso. assert (E : forallb (fun k => negb (wild (firstn 3 tb) k)) (seq 0 3) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in E. assert (L : w < 3).
    { unfold wild in W. destruct (nth_error (firstn 3 tb) w) eqn:N; [|discriminate W].
      assert (w < length (firstn 3 tb)) by (apply nth_error_Some; congruence). rewrite length_firstn in H. lia. }
    specialize (E w ltac:(apply in_seq; lia)). rewrite W in E. discriminate E.
  - apply Hroot_ok. vm_compute. reflexivity. Qed.
Theorem refused_dangles : check_module bad no_dtor 1 <> None /\ honest_tr (firstn 3 tb) /\ ~ NoDangle (firstn 3 tb).
Proof. split; [exact bad_refused|]. split; [exact bad_prefix_honest|]. intro H.
  apply (H 1 2 0 6); [lia|vm_compute; reflexivity|vm_compute; auto|vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

(** NameAccess.v -- what [Trace.Hname] counts: the accesses by a name, and not the making of a reference to it.
      [let e = <$mut to s, reinterpreted>;  let r = &s;  r.v;  e.v = _;]
    [r] is made by the name [s] while [e] is wanted: the run is honest, and safe ([made_by_name]).
      [let e = <$mut to s, reinterpreted>;  s.v = _;  e.v = _;]
    the store is by the name: the run is not honest, and it is not safe ([stored_by_name]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest TraceTests Prefix TableSample.
Import ListNotations.
#[local] Existing Instance table0.
Definition head_ : list stmt := [SObj 1 (TSt sN); SDecl 8 (TRef KM sN); SRef 8 KM (PObj 1 []); SDecl 4 (TRef KR sN); SUnm 4 8; SDecl 3 (TRef KX sN); SMng 3 KX 4].
Definition by_ref : prog := [mkFn 1 [] None (Some []) (head_ ++ [SDecl 9 (TRef KS sN); SRef 9 KS (PObj 1 []); SRead (PThru 9 [0]); SSetk (PThru 3 [0])])].
Definition by_name : prog := [mkFn 1 [] None (Some []) (head_ ++ [SSetk (PObj 1 [0]); SSetk (PThru 3 [0])])].
Example both_accepted : map (fun P => (wf P 1, check_module P no_dtor 1)) [by_ref; by_name] = [(true, None); (true, None)].
Proof. vm_compute. reflexivity. Qed.
#[local] Abbreviation ta := (tr_of by_ref 1 40 []).
#[local] Abbreviation tb := (tr_of by_name 1 40 []).
Lemma ref_honest : honest_tr ta.
Proof. split; [|split].
  - apply Hname_ok. vm_compute. reflexivity.
  - apply Hlive_ok. vm_compute. reflexivity.
  - apply Hroot_ok. vm_compute. reflexivity. Qed.
Theorem made_by_name : safe_tr ta.
Proof. pose proof ref_honest as H. rewrite <- (firstn_all ta) in H |- *. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|exact H]. Qed.
Theorem stored_by_name : ~ honest_tr tb /\ ~ safe_tr tb.
Proof.
  assert (U : ~ safe_tr tb).
  { intros [H _].
    assert (L : live tb (vuses tb) 3 4) by (exists 5, 3; repeat split; [lia|vm_compute; lia|left; vm_compute; auto|constructor]).
    destruct (H 3 4 (6,[F 0]) KWrite (6,[0]) []) as (u & r & E & C);
      [vm_compute; reflexivity|vm_compute; reflexivity|lia|exact L|vm_compute; auto|reflexivity|vm_compute; reflexivity|vm_compute; reflexivity|].
    discriminate E. }
  split; [|exact U]. intro H. apply U. rewrite <- (firstn_all tb) in H |- *. apply prefix_soundness; [vm_compute; reflexivity|vm_compute; reflexivity|exact H]. Qed.

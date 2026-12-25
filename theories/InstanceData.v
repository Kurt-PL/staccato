(** InstanceData.v -- generic bodies that move a value of type [T] through [%], at a type [T] without references ([si4], [ui1]).  A value of such a type is
    in the instance one variable of a [%] type that stands for the datum.  The chain: the [$] instance of the generic body; its weakening to that
    [%] type (accepted, but not well-formed: [SRPut] and [SRTake] ask a managed reference); the same body with the statements on data, an instance
    of the latter with every variable standing for itself ([InstanceWalk.xdata]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Check Wf ModuleInline FactMaps InstanceFrame InstanceWalk CallContract Trace TraceSem Honest Statements InstanceAccept InstanceAnyKind
  WeakenDecide InstanceDecide InstancePrograms.
Import ListNotations.

(** data instance of an accepted body: the three steps composed *)
Theorem instance_data_ok : forall {TB:Table} (vs:nat -> list nat) (mv:nat -> nat), (forall v x, In x (vs v) -> mv x = v) -> (forall v, NoDup (vs v)) ->
  (forall v, vs v <> []) -> forall P P1 P2 P3 dt g g1 g2 g3,
  instance_of vs mv P P1 g g1 -> weakening P1 g1 P2 g2 -> instance_of (fun v => [v]) (fun v => v) P2 P3 g2 g3 ->
  frame_ok P dt false false g -> frame_ok P3 dt false false g3.
Proof. intros TB vs mv A B C P P1 P2 P3 dt g g1 g2 g3 I1 W I2 F.
  assert (M : forall v x:nat, In x [v] -> x = v) by (intros v x [<-|[]]; reflexivity).
  assert (N : forall v:nat, NoDup [v]) by (intro v; repeat constructor; intros []).
  assert (E : forall v:nat, [v] <> []) by discriminate.
  exact (instance_frame_ok M N E dt I2 (instance_any_ok A B C dt I1 W F)). Qed.

(** N = 5 {0: int}; the generic box 6 {1: $N}; the box of a datum 7 {1: %N} (a value without references: a [%] address standing for it) *)
Definition fld (s f:nat) : option ty :=
  match s, f with 5, 0 => Some TInt | 6, 1 => Some (TRef KX 5) | 7, 1 => Some (TRef KR 5) | _, _ => None end.
Lemma fld_cases : forall s f t, fld s f = Some t -> (s,f,t) = (5,0,TInt) \/ (s,f,t) = (6,1,TRef KX 5) \/ (s,f,t) = (7,1,TRef KR 5).
Proof. intros s f t H. unfold fld in H.
  do 8 (destruct s as [|s]; [do 3 (destruct f as [|f]; [try discriminate H; injection H as <-; auto|]); discriminate H|]). discriminate H. Qed.
#[local] Instance tbl : Table.
Proof. refine {| tfield := fld; tnames := fun _ => [0;1]; trank := fun _ => 0; tstat := fun _ => TInt; tlay := Trace.no_layout |}.
  - intros s f t H. apply fld_cases in H as [H|[H|H]]; injection H as -> -> ->; cbn; auto.
  - intros s f E. assert (N : forall g, is_elf g = true -> fld s g = None).
    { intros g K. destruct (fld s g) as [t|] eqn:Q; [|reflexivity]. apply fld_cases in Q as [Q|[Q|Q]]; injection Q as _ -> _; discriminate K. }
    rewrite (N f E), (N fE is_elf_fE). reflexivity.
  - intros s f c H. apply fld_cases in H as [H|[H|H]]; discriminate H.
  - vm_compute. reflexivity.
  - intros f. destruct (fld sInt f) as [t|] eqn:Q; [|exact Q]. apply fld_cases in Q as [Q|[Q|Q]]; discriminate Q.
Defined.

Definition X := TRef KX 5.
Definition W := TRef KR 5.
Definition R6 := TRef KR 6.  Definition R7 := TRef KR 7.
Definition nor : option (list (slot*slot)) := Some [].

(* the generic bodies (T judged as [$N]) *)
Definition swp : fn := mkFn 1 [(1, R6); (3, R6)] None nor
  [SDecl 4 X; SRTake 4 KX 1 [1]; SDecl 5 X; SRTake 5 KX 3 [1]; SRPut 1 [1] 5; SKill 5; SRPut 3 [1] 4; SKill 4].
Definition psh : fn := mkFn 2 [(1, R6); (4, X)] None nor [SRPut 1 [1] 4; SKill 4].
Definition pop : fn := mkFn 3 [(1, R6)] (Some X) nor [SDecl 5 X; SRTake 5 KX 1 [1]; SRet [5]; SKill 5].
(* weakened to T = a datum *)
Definition swpw : fn := mkFn 1 [(1, R7); (3, R7)] None nor
  [SDecl 4 W; SRTake 4 KX 1 [1]; SDecl 5 W; SRTake 5 KX 3 [1]; SRPut 1 [1] 5; SKill 5; SRPut 3 [1] 4; SKill 4].
Definition pshw : fn := mkFn 2 [(1, R7); (4, W)] None nor [SRPut 1 [1] 4; SKill 4].
Definition popw : fn := mkFn 3 [(1, R7)] (Some W) nor [SDecl 5 W; SRTake 5 KX 1 [1]; SRet [5]; SKill 5].
(* the statements on data: what is written for [swap[si4]] and for the raw vec at [ui1] *)
Definition swpd : fn := mkFn 1 [(1, R7); (3, R7)] None nor
  [SDecl 4 W; SRSet 1 [1]; SRaw 4 5; SDecl 5 W; SRSet 3 [1]; SRaw 5 5; SRSet 1 [1]; SKill 5; SRSet 3 [1]; SKill 4].
Definition pshd : fn := mkFn 2 [(1, R7); (4, W)] None nor [SRSet 1 [1]; SKill 4].
Definition popd : fn := mkFn 3 [(1, R7)] (Some W) nor [SDecl 5 W; SRSet 1 [1]; SRaw 5 5; SRet [5]; SKill 5].

Definition vs1 (v:nat) : list nat := [v].
Definition mv1 (v:nat) : nat := v.
Lemma vs1_mv : forall v x, In x (vs1 v) -> mv1 x = v. Proof. intros v x [<-|[]]. reflexivity. Qed.
Lemma vs1_nodup : forall v, NoDup (vs1 v). Proof. intro v. repeat constructor. intros []. Qed.
Lemma vs1_ne : forall v, vs1 v <> []. Proof. discriminate. Qed.
Lemma by_frame : forall P f, check_frame P (fun _ => false) false false f = None -> frame_ok P (fun _ => false) false false f.
Proof. intros P f H. exact (proj1 (check_frame_spec _ _ _ _ _) H). Qed.
Ltac inst := apply instance_of_b_sound; [exact vs1_mv|exact vs1_nodup|]; vm_once.
Ltac weakb := apply weakening_b_sound with (rs := [(7,6)]); vm_compute; reflexivity.

(** the three steps, for each body *)
Lemma accepted : forall g gw gd, frame_ok [g] (fun _ => false) false false g -> instance_of vs1 mv1 [g] [g] g g ->
  weakening [g] g [gw] gw -> instance_of vs1 mv1 [gw] [gd] gw gd -> frame_ok [gd] (fun _ => false) false false gd.
Proof. intros g gw gd F I1 W I2. eapply instance_data_ok; [exact vs1_mv|exact vs1_nodup|exact vs1_ne|exact I1|exact W|exact I2|exact F]. Qed.
Theorem swap_si4 : frame_ok [swpd] (fun _ => false) false false swpd.
Proof. apply (@accepted swp swpw swpd); [apply by_frame; vm_compute; reflexivity|inst|weakb|inst]. Qed.
Theorem push_ui1 : frame_ok [pshd] (fun _ => false) false false pshd.
Proof. apply (@accepted psh pshw pshd); [apply by_frame; vm_compute; reflexivity|inst|weakb|inst]. Qed.
Theorem pop_ui1 : frame_ok [popd] (fun _ => false) false false popd.
Proof. apply (@accepted pop popw popd); [apply by_frame; vm_compute; reflexivity|inst|weakb|inst]. Qed.

(** a whole programme on two boxes of an int *)
Definition root : fn := mkFn' 0 [] None (Some [])
  [SObj 1 (TSt 7); SObj 2 (TSt 7); SDecl 3 (TRef KX 7); SRef 3 KX (PObj 1 []); SDecl 4 R7; SUnm 4 3;
   SDecl 5 (TRef KX 7); SRef 5 KX (PObj 2 []); SDecl 6 R7; SUnm 6 5; SCall [] 1 [4;6]; SDecl 7 W; SCall [7] 3 [4]; SCall [] 2 [6;7]] true.
Definition Pr : prog := [swpd; pshd; popd; root].
Lemma covered_by : forall Q g gw gd, frame_ok [g] (fun _ => false) false false g -> weakening [g] g [gw] gw ->
  instance_of vs1 mv1 [gw] Q gw gd -> covered_fn Q false gd.
Proof. intros Q g gw gd F W I. right. left. split; [reflexivity|]. exists vs1, mv1, [gw], gw.
  split; [exact vs1_mv|]. split; [exact vs1_nodup|]. split; [exact vs1_ne|]. split; [exact I|]. exact (weakening_ok (fun _ => false) false W F). Qed.
Lemma as_it_stands : forall Q r h, check_frame Q no_dtor false r h = None -> covered_fn Q r h.
Proof. intros Q r h C. left. exact (proj1 (check_frame_spec _ _ _ _ _) C). Qed.
Lemma Pr_covered : all_covered Pr 0.
Proof. intros n I. assert (R : reachable (res_prog Pr) 0 = [0; 1; 3; 2]) by (vm_compute; reflexivity). rewrite R in I.
  assert (E1 : find_fn (res_prog Pr) 1 = Some swpd) by (vm_compute; reflexivity).
  assert (E2 : find_fn (res_prog Pr) 2 = Some pshd) by (vm_compute; reflexivity).
  assert (E3 : find_fn (res_prog Pr) 3 = Some popd) by (vm_compute; reflexivity).
  destruct I as [<-|[<-|[<-|[<-|[]]]]].
  - exists (resolve_fn root). split; [vm_compute; reflexivity|]. apply as_it_stands. vm_compute. reflexivity.
  - exists swpd. split; [exact E1|]. apply (@covered_by (res_prog Pr) swp swpw swpd); [apply by_frame; vm_compute; reflexivity|weakb|inst].
  - exists popd. split; [exact E3|]. apply (@covered_by (res_prog Pr) pop popw popd); [apply by_frame; vm_compute; reflexivity|weakb|inst].
  - exists pshd. split; [exact E2|]. apply (@covered_by (res_prog Pr) psh pshw pshd); [apply by_frame; vm_compute; reflexivity|weakb|inst]. Qed.
Lemma Pr_wf : wf Pr 0 = true. Proof. vm_compute. reflexivity. Qed.
Theorem Pr_safe : ~ Unsafe Pr 0.
Proof. apply instances_sound; [exact Pr_wf|exact Pr_covered]. Qed.
(** the run goes through: no datum stops it *)
Example Pr_runs : honest_b Pr 0 80 [] = true /\ fst (run Pr 0 80 []) <> None.
Proof. split; [vm_cast_no_check (eq_refl true)|vm_compute; discriminate]. Qed.

(** the run of a caller of [swap] alone is honest and complete *)
Definition root2 : fn := mkFn' 0 [] None (Some [])
  [SObj 1 (TSt 7); SObj 2 (TSt 7); SDecl 3 (TRef KX 7); SRef 3 KX (PObj 1 []); SDecl 4 R7; SUnm 4 3;
   SDecl 5 (TRef KX 7); SRef 5 KX (PObj 2 []); SDecl 6 R7; SUnm 6 5; SCall [] 1 [4;6]] true.
Definition Pr2 : prog := [swpd; root2].
Example Pr2_runs : wf Pr2 0 = true /\ check_module Pr2 no_dtor 0 = None /\ honest_b Pr2 0 80 [] = true /\ length (tr_of Pr2 0 80 []) <> 0.
Proof. split; [vm_cast_no_check (eq_refl true)|split; [vm_cast_no_check (eq_refl (@None (nat*nat)))|split; [vm_cast_no_check (eq_refl true)|vm_compute; discriminate]]]. Qed.

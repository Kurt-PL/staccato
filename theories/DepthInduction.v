(** DepthInduction.v -- the induction on the depth of unfolding, and from it the two theorems [module_le_inline] (what is accepted subroutine by
    subroutine is accepted unfolded) and [contract_of_call]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Check Wf CallContract UnfoldedFacts Renaming ModuleInline SimInstances SummaryShape WitnessSplit HoldWitness ImmortalLoci.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(** K is the judgement by signatures renumbered.  Same nodes, same edges, same interface; positions, block ids
    and access indices moved without changing their order *)
Lemma K_renames : forall P dt entry, wf P entry = true -> forall stop d n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  let '(wm,Am,Rm) := facts_at (res_prog P) dt st_sig d stack g in
  let '((wk,Ak,Rk),_) := facts_K (res_prog P) dt stop d stack g in
  Ak = Am /\ Rk = Rm /\ fE_ wk = fE_ wm /\
  exists phi beta iota, strict phi /\ strict iota /\ renamed (fun h => h) (fun b => b) phi beta iota wm wk.
Proof. intros P dt entry W stop d n g stack _ Hg. pose proof (@K_main _ P dt entry W stop d n g stack Hg) as K.
  destruct (facts_at (res_prog P) dt st_sig d stack g) as [[wm Am] Rm]. destruct (facts_K (res_prog P) dt stop d stack g) as [[[wk Ak] Rk] L].
  destruct K as (A & B & C & D & _). split; [exact A|]. split; [exact B|]. split; [exact C|exact D]. Qed.
Lemma K_accepts : forall P dt entry, wf P entry = true -> accepted P dt entry ->
  forall stop d n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  let '((wk,Ar,R),_) := facts_K (res_prog P) dt stop d stack g in s7_s8_ok wk /\ (n <> entry -> s11_routes_ok g wk Ar R).
Proof. intros P dt entry W A stop d n g stack Hn Hg.
  pose proof (@K_renames P dt entry W stop d n g stack Hn Hg) as K.
  pose proof (A n Hn) as A0. rewrite Hg in A0. unfold frame_ok in A0. rewrite facts_of_at in A0.
  rewrite (stack_free (res_prog P) dt (length (res_prog P)) d [fname g] stack g) in A0.
  destruct (facts_at (res_prog P) dt st_sig d stack g) as [[wm Am] Rm]. destruct (facts_K (res_prog P) dt stop d stack g) as [[[wk Ak] Rk] L].
  destruct K as (-> & -> & E & phi & beta & iota & Sp & Si & R). destruct A0 as [A1 A2]. split.
  - apply (@renaming_ok (fun h => h) (fun b => b) phi beta iota (fun a b e => e) (fun a b e => e) Sp Si wm wk R A1).
  - intro Ne. apply (@routes_same_edges _ g wm wk Am Rm E). apply A2. apply Nat.eqb_neq. exact Ne. Qed.
(** renumbering of a callee to its place: a callee accepted alone at depth [d] is accepted where K places it *)
Lemma placed_accepted : forall P dt entry, wf P entry = true -> accepted P dt entry ->
  forall stop d, ok_depth P dt entry stop d -> forall n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  forall x, In x (snd (facts_K (res_prog P) dt stop d stack g)) ->
  s7_s8_ok (with_pre x) /\ s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x).
Proof. intros P dt entry W _ stop d IH n g stack Hn Hg. exact (@placed_ok _ P dt entry W stop d n g stack Hn Hg IH). Qed.
(** what [wf] gives about immortal loci, for K and for the placed callees *)
Lemma judged_o3 : forall P dt entry, wf P entry = true -> forall stop d n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  forall wk Ar R L, facts_K (res_prog P) dt stop d stack g = ((wk,Ar,R),L) -> fbad wk = false -> (forall x, In x L -> fbad (iw x) = false) ->
  o3 wk /\ (forall x, In x L -> o3 (iw x)).
Proof. intros P dt entry W stop d n g stack _ Hg wk Ar R L E Bk Bx.
  destruct (@o3_of_K _ P entry W dt stop d n g stack Hg wk Ar R L E) as [A B]. split; [apply Ob_o3; assumption|].
  intros x Hx. apply Ob_o3; [exact (B x Hx)|exact (Bx x Hx)]. Qed.
(** holds: every hold of the unfolding is witnessed by itself, in K or in the callee that placed it *)
Lemma split_witnesses : forall P dt entry, wf P entry = true -> accepted P dt entry ->
  forall stop d n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  forall wi wk L, wi = fst (fst (facts_at (res_prog P) dt stop (S d) stack g)) -> wk = fst (fst (fst (facts_K (res_prog P) dt stop d stack g))) ->
  L = snd (facts_K (res_prog P) dt stop d stack g) -> split wi wk L -> s7_s8_ok wk -> (forall x, In x L -> s7_s8_ok (with_pre x)) ->
  (forall x, In x L -> s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x)) ->
  forall h, In h (fH wi) -> witness wi wk h h \/ exists x, In x L /\ witness wi (with_pre x) h h.
Proof. intros P dt entry W _ stop d n g stack Hn Hg wi wk L _ Ek EL Sp Kok Pok R11 h Hh.
  destruct (facts_K (res_prog P) dt stop d stack g) as [[[wk0 Ak] Rk] L0] eqn:E. cbn [fst snd] in Ek, EL. subst wk0 L0.
  assert (Fx : forall x, In x L -> fbad (iw x) = false) by (intros x Hx; exact (proj1 (Pok x Hx))).
  destruct (@judged_o3 P dt entry W stop d n g stack Hn Hg wk Ak Rk L E (proj1 Kok) Fx) as [O3k O3x].
  destruct (shape_K _ _ _ _ _ _ _ _ _ _ E) as (rs & w3 & HJ & Ew & _ & _). subst wk.
  exact (witnesses rs w3 L HJ wi Sp O3k O3x R11 h Hh). Qed.
(** routes: (11) of K and of the placed callees gives (11) of the unfolding *)
Lemma split_routes : forall P dt entry, wf P entry = true -> accepted P dt entry ->
  forall stop d n g stack, In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g -> n <> entry ->
  forall wi wk Ar R L, wi = fst (fst (facts_at (res_prog P) dt stop (S d) stack g)) -> ((wk,Ar,R),L) = facts_K (res_prog P) dt stop d stack g ->
  split wi wk L -> s11_routes_ok g wk Ar R -> (forall x, In x L -> s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x)) ->
  s11_routes_ok g wi Ar R.
Proof. intros P dt entry _ _ stop d n g stack _ _ _ wi wk Ar R L _ E Sp Kr R11. symmetry in E.
  destruct (shape_K _ _ _ _ _ _ _ _ _ _ E) as (rs & w3 & HJ & Ew & ER & HA). subst wk R.
  exact (routes_of_unfolding rs w3 L HJ wi Sp Ar HA R11 g Kr). Qed.

Lemma unfold_step : forall P dt entry, wf P entry = true -> accepted P dt entry ->
  forall stop d, ok_depth P dt entry stop d -> ok_depth P dt entry stop (S d).
Proof. intros P dt entry W A stop d IH n g stack Hn Hg.
  pose proof (@K_accepts P dt entry W A stop d n g stack Hn Hg) as HK.
  pose proof (@placed_accepted P dt entry W A stop d IH n g stack Hn Hg) as HP.
  destruct (@unfolding_splits _ P dt stop entry W d n g stack Hn Hg) as (Sp & EA & ER).
  pose proof (@split_witnesses P dt entry W A stop d n g stack Hn Hg) as HW.
  pose proof (@split_routes P dt entry W A stop d n g stack Hn Hg) as HR.
  destruct (facts_at (res_prog P) dt stop (S d) stack g) as [[wi Ai] Ri]. destruct (facts_K (res_prog P) dt stop d stack g) as [[[wk Ak] Rk] L].
  cbn [fst snd] in *. subst Ai Ri. destruct HK as [Kok Kr].
  assert (Pok : forall x, In x L -> s7_s8_ok (with_pre x)) by (intros x Hx; apply HP; exact Hx).
  split.
  - split.
    + rewrite (sp_bad Sp), (proj1 Kok). cbn [orb]. destruct (existsb (fun x => fbad (iw x)) L) eqn:E; [|reflexivity].
      apply existsb_exists in E as (x & Hx & Q). pose proof (proj1 (Pok x Hx)) as F. cbn [with_pre fbad] in F. congruence.
    + intros h Hh. assert (Rx : forall x, In x L -> s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x)) by (intros x Hx; apply HP; exact Hx).
      destruct (HW wi wk L eq_refl eq_refl eq_refl Sp Kok Pok Rx h Hh) as [Wi|(x & Hx & Wi)].
      * exact (witness_ok Wi Kok).
      * exact (witness_ok Wi (Pok x Hx)).
  - intro Ne. apply (HR Ne wi wk Ak Rk L eq_refl eq_refl Sp (Kr Ne)). intros x Hx. apply HP. exact Hx. Qed.

Lemma ok_0 : forall P dt entry, accepted P dt entry -> forall stop, ok_depth P dt entry stop 0.
Proof. intros P dt entry A stop n g stack Hn Hg. rewrite (facts_at_0 (res_prog P) dt stop (length (res_prog P))).
  pose proof (A n Hn) as A0. rewrite Hg in A0. unfold frame_ok in A0. rewrite facts_of_at in A0.
  assert (S0 := stack_free (res_prog P) dt (length (res_prog P)) (length (res_prog P)) stack [fname g] g).
  rewrite S0. change (if false then st_inl else st_sig) with st_sig in A0. destruct (facts_at (res_prog P) dt st_sig (length (res_prog P)) [fname g] g) as [[w Ar] R].
  destruct A0 as [A1 A2]. split; [exact A1|]. intro Ne. apply A2. apply Nat.eqb_neq. exact Ne. Qed.

(** The theorem: an accepted programme, every body reached unfolded to any depth, wherever the unfolding stops, meets (7),(8) and (11) *)
Theorem ok_all : forall P dt entry, wf P entry = true -> accepted P dt entry -> forall stop d, ok_depth P dt entry stop d.
Proof. intros P dt entry W A stop. induction d; [apply ok_0; exact A|apply unfold_step; assumption]. Qed.

(* ---------- the corollaries ---------- *)
(** Rule's inline: the unfolding stops at a subroutine that is being unfolded *)
Theorem module_le_inline : forall P dt entry, 
  wf P entry = true -> check_module P dt entry = None -> check_inline P dt entry = None.
Proof. intros P dt entry W M. apply check_module_spec in M. apply check_inline_spec. unfold accepted_inline.
  destruct (reachable_closed (res_prog P) entry) as [He Hc].
  pose proof (M entry He) as Me. destruct (find_fn (res_prog P) entry) as [m|] eqn:Em; [|contradiction]. split.
  - unfold frame_ok. rewrite facts_of_at.
    pose proof (@ok_all P dt entry W M st_inl (length (res_prog P)) entry m [fname m] He Em) as K.
    change (if true then st_inl else st_sig) with st_inl.
    destruct (facts_at (res_prog P) dt st_inl (length (res_prog P)) [fname m] m) as [[w Ar] R]. destruct K as [K _].
    split; [exact K|discriminate].
  - intros k Hk n Hn. apply M. apply (reachable_sub (res_prog P) entry k); [|exact Hn].
    apply (@kept_reached (res_prog P) entry (length P) [entry] m); [|exact Hk].
    intros x Hx. exact (Hc entry m x He Em Hx). Qed.
(** the unfolding used for the run (UnfoldedFacts.v, [ok_u]): no stop but the depth *)
Theorem module_unfolded_all_depths : forall P dt entry, 
  wf P entry = true -> check_module P dt entry = None -> forall D m, find_fn (res_prog P) entry = Some m ->
  s7_s8_ok (fst (fst (facts_at (res_prog P) dt st_never D [fname m] m))).
Proof. intros P dt entry W M D m Em. apply check_module_spec in M.
  destruct (reachable_closed (res_prog P) entry) as [He _].
  pose proof (@ok_all P dt entry W M st_never D entry m [fname m] He Em) as K.
  destruct (facts_at (res_prog P) dt st_never D [fname m] m) as [[w Ar] R]. exact (proj1 K). Qed.
(** the same in the words of UnfoldedFacts.v ([facts_u]: [call_s] that never stops) *)
Lemma facts_u_at : forall P dt D m, facts_u P dt D m = fst (fst (facts_at P dt st_never D [fname m] m)).
Proof. intros. unfold facts_u, facts_at. cbv zeta. destruct (declare_params _ _ _ _ _) as [F w]. destruct (walk_body _ _ _ _ _ _ _ _) as [F1 w1]. reflexivity. Qed.
Theorem module_ok_u : forall P entry, wf P entry = true -> check_module P no_dtor entry = None -> forall D, ok_u P entry D.
Proof. intros P entry W M D m Em. rewrite facts_u_at. exact (@module_unfolded_all_depths P no_dtor entry W M D m Em). Qed.
Theorem contract_of_call : forall P dt entry, 
  wf P entry = true -> check_module P dt entry = None -> contract_all_b P dt entry = true.
Proof. intros P dt entry W M. apply check_module_spec in M. unfold contract_all_b. cbv zeta. apply forallb_forall. intros n Hn.
  destruct (Nat.eqb n entry) eqn:En; [reflexivity|]. apply Nat.eqb_neq in En.
  pose proof (M n Hn) as Mn. destruct (find_fn (res_prog P) n) as [g|] eqn:Eg; [|contradiction].
  unfold contract_b. rewrite facts_of_at.
  pose proof (@ok_all P dt entry W M st_inl (length (res_prog P)) n g [fname g] Hn Eg) as K.
  change (if true then st_inl else st_sig) with st_inl.
  destruct (facts_at (res_prog P) dt st_inl (length (res_prog P)) [fname g] g) as [[w Ar] R]. destruct K as [_ K].
  apply route_spec. exact (K En). Qed.

(* positive and negative instances of [split] and [witness] *)
Example split_pos : split facts0 facts0 [].
Proof. constructor; try reflexivity; try (split; reflexivity); try (repeat split; reflexivity).
  - intros i a H. left. exact H.
  - intro h. split; [intros []|intros [[]|(x & [] & _)]].
  - intro c. split; [intros []|intros [[]|(x & [] & _)]].
  - intro e. split; [intros []|intros [[[] _]|(x & [] & _)]].
  - intro e. split; [intros []|intros [[[] _]|(x & [] & _)]].
  - intros x k bl [].
  - intros i o. split; [intro H; left; exact H|intros [H|(x & [] & _)]; exact H].
  - intro y. split; [intros []|intros [[]|(x & [] & _)]]. Qed.
Example split_neg : ~ split (with_bad facts0) facts0 [].
Proof. intro H. discriminate (sp_bad H). Qed.
Definition ex_h := mkH 1 BStat [] KS (V HStat 0) 0 None 0.
Definition ex_w := with_H ex_h facts0.
Example witness_pos : witness ex_w ex_w ex_h ex_h.
Proof. constructor; try reflexivity.
  - left. reflexivity.
  - repeat split.
  - intros r0 H. exact H.
  - intros i a H. destruct i; discriminate H.
  - intros (i & a & H & _). destruct i; discriminate H.
  - intros i a H. destruct i; discriminate H.
  - intros c' [[] _].
  - intros (i & a & H & _). destruct i; discriminate H. Qed.
Example witness_neg : ~ witness facts0 facts0 ex_h ex_h.
Proof. intro K. exact (wit_in K). Qed.

End WithTable.

From Staccato Require Import TableSample.
#[local] Existing Instance table0.
(* the hypotheses of the two corollaries hold of a programme with a call, and K places its callee *)
Definition ex_call : prog :=
  [mkFn 1 [] None None [SObj 101 (TSt sN); SDecl 6 (TRef KM sN); SRef 6 KM (PObj 101 []); SCall [] 2 [6]];
   mkFn 2 [(11, TRef KM sN)] None None []].
Example ex_call_ok : wf ex_call 1 = true /\ check_module ex_call no_dtor 1 = None /\
  option_map (fun m => length (snd (facts_K (res_prog ex_call) no_dtor st_never 2 [fname m] m))) (find_fn (res_prog ex_call) 1) = Some 1.
Proof. vm_compute. repeat split. Qed.


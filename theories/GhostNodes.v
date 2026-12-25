(** GhostNodes.v -- "the signatures that the ghost by origins adds in a stretch are the nodes that [MakingNodes] adds": the statement ([NA]), how it
    composes, and what one statement of one step gives. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceSem LoggedRun RecordDefs RecordStatement RecordLeaf RecordSteps ScopeInv LifetimeCover MakingNodes RecordLog RecordRun.
From Staccato Require OriginGhost TokenGhost GhostTraceRel RunKinds.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition tsl (g:OriginGhost.ghost) : list node :=
  map (fun k => match alook (OriginGhost.gt g) k with Some T => OriginGhost.tsig T | None => Rule.V HStat 0 end) (seq 1 (OriginGhost.gn g)).
Lemma tsl_len : forall g, length (tsl g) = OriginGhost.gn g.
Proof. intro g. unfold tsl. rewrite length_map, length_seq. reflexivity. Qed.
Lemma tsl_same : forall g g', OriginGhost.gn g' = OriginGhost.gn g -> OriginGhost.gt g' = OriginGhost.gt g -> tsl g' = tsl g.
Proof. intros g g' A B. unfold tsl. rewrite A, B. reflexivity. Qed.
Lemma tsl_new : forall sg via x c w g, tsl (fst (OriginGhost.new_tok sg via x c w g)) = tsl g ++ [sg].
Proof. intros. unfold OriginGhost.new_tok, tsl. cbn [fst OriginGhost.gn OriginGhost.gt]. rewrite seq_S, map_app. cbn [map Nat.add]. f_equal.
  - apply map_ext_in. intros k I. apply in_seq in I. rewrite RunKinds.alook_aset_. destruct (Nat.eqb_spec (S (OriginGhost.gn g)) k); [lia|reflexivity].
  - rewrite RunKinds.alook_aset_, Nat.eqb_refl. reflexivity. Qed.

Definition ismake (e:event) : bool := match e with EMake _ _ _ => true | _ => false end.
Definition nmake (l:list event) : nat := length (filter ismake l).
Lemma nmake_app : forall a b, nmake (a ++ b) = nmake a + nmake b.
Proof. intros. unfold nmake. rewrite filter_app, length_app. reflexivity. Qed.

Lemma mks_ntok : forall tr, length (GhostTraceRel.mks tr) = ntok tr.
Proof. induction tr as [|e tr IH] using rev_ind; [reflexivity|]. rewrite GhostTraceRel.mks_snoc, length_app, IH, ntok_app. f_equal.
  unfold Trace.tok. rewrite nth_error_app2 by apply le_n. rewrite Nat.sub_diag. cbn [nth_error]. destruct e; reflexivity. Qed.

(** at every making by a reference expression the two streams have the same node *)
Definition Ag (l:list event) (ns ts:list node) : Prop :=
  forall k d s x, nth_error (filter tokb l) k = Some (EMake d s x) -> exists n, nth_error ns k = Some n /\ nth_error ts k = Some n.
Definition NA (g g':ghost) (ns:list node) (gh gh':OriginGhost.ghost) (done:bool) : Prop :=
  exists l ts, adds g g' l /\ tsl gh' = tsl gh ++ ts /\ Ag l ns ts /\ (done = true -> length ns = ntok l /\ length ts = ntok l).

Lemma nomake_ag : forall l ns ts, nmake l = 0 -> Ag l ns ts.
Proof. intros l ns ts H k d s x E. exfalso. apply nth_error_In in E. apply filter_In in E as [E _].
  unfold nmake in H. apply length_zero_iff_nil in H. assert (J : In (EMake d s x) (filter ismake l)) by (apply filter_In; split; [exact E|reflexivity]).
  rewrite H in J. destruct J. Qed.
Lemma na_comp : forall g g1 g2 ns1 ns2 gh gh1 gh2 done, NA g g1 ns1 gh gh1 true -> NA g1 g2 ns2 gh1 gh2 done -> NA g g2 (ns1 ++ ns2) gh gh2 done.
Proof. intros g g1 g2 ns1 ns2 gh gh1 gh2 done (l1 & t1 & A1 & T1 & G1 & L1) (l2 & t2 & A2 & T2 & G2 & L2).
  destruct (L1 eq_refl) as [N1 M1]. exists (l1 ++ l2), (t1 ++ t2). split; [exact (adds_trans A1 A2)|]. split; [rewrite T2, T1, app_assoc; reflexivity|]. split.
  - intros k d s x E. rewrite filter_app in E. destruct (Nat.lt_ge_cases k (length (filter tokb l1))) as [L|L].
    + rewrite nth_error_app1 in E by exact L. destruct (G1 _ _ _ _ E) as (n & P & Q). exists n. change (length (filter tokb l1)) with (ntok l1) in L.
      rewrite !nth_error_app1 by lia. auto.
    + rewrite nth_error_app2 in E by exact L. destruct (G2 _ _ _ _ E) as (n & P & Q). exists n. change (length (filter tokb l1)) with (ntok l1) in *.
      rewrite !nth_error_app2 by lia. rewrite N1, M1. auto.
  - intro D. destruct (L2 D) as [N2 M2]. rewrite !length_app, ntok_app. lia. Qed.
Lemma na_weak : forall g g' ns gh gh' done, NA g g' ns gh gh' true -> NA g g' ns gh gh' done.
Proof. intros g g' ns gh gh' done (l & ts & A & T & G & L). exists l, ts. split; [exact A|]. split; [exact T|]. split; [exact G|]. intros _. exact (L eq_refl). Qed.
(** events that make no token *)
Lemma na_silent : forall g g' l gh gh', adds g g' l -> ntok l = 0 -> tsl gh' = tsl gh -> NA g g' [] gh gh' true.
Proof. intros g g' l gh gh' A N T. exists l, []. split; [exact A|]. split; [rewrite app_nil_r; exact T|]. split.
  - intros k d s x E. unfold ntok in N. apply length_zero_iff_nil in N. rewrite N in E. destruct k; discriminate E.
  - intros _. rewrite N. auto. Qed.
Lemma na_nil : forall g g' gh, evs g' = evs g -> NA g g' [] gh gh true.
Proof. intros g g' gh E. exact (na_silent (l:=[]) gh gh E eq_refl eq_refl). Qed.
Lemma na_quiet : forall g g' gh gh', quiet_to g g' -> tsl gh' = tsl gh -> NA g g' [] gh gh' true.
Proof. intros g g' gh gh' (_ & l & A & _ & N) T. exact (na_silent gh gh' A N T). Qed.
Lemma na_app_quiet : forall g g1 g2 ns gh gh1 gh2, NA g g1 ns gh gh1 true -> quiet_to g1 g2 -> tsl gh2 = tsl gh1 -> NA g g2 ns gh gh2 true.
Proof. intros g g1 g2 ns gh gh1 gh2 H Q T. rewrite <- (app_nil_r ns). exact (na_comp H (na_quiet gh1 gh2 Q T)). Qed.
(** where the run is stuck: no making by a reference expression after that point *)
Lemma na_stuck : forall g g' ns l gh gh' ts, adds g g' l -> nmake l = 0 -> tsl gh' = tsl gh ++ ts -> NA g g' ns gh gh' false.
Proof. intros g g' ns l gh gh' ts A N T. exists l, ts. split; [exact A|]. split; [exact T|]. split; [apply nomake_ag, N|]. discriminate. Qed.
Lemma nth_rep : forall (n:node) m k, k < m -> nth_error (repeat n m) k = Some n.
Proof. intros n m. induction m as [|m IH]; intros k H; [lia|]. destruct k; [reflexivity|]. apply IH. lia. Qed.
(** all the makings of a stretch have the same node *)
Lemma na_rep : forall g g' l n m gh gh', adds g g' l -> ntok l = m -> tsl gh' = tsl gh ++ repeat n m -> NA g g' (repeat n m) gh gh' true.
Proof. intros g g' l n m gh gh' A N T. exists l, (repeat n m). split; [exact A|]. split; [exact T|]. split.
  - intros k d s x E. exists n. assert (k < m). { rewrite <- N. unfold ntok. apply nth_error_Some. congruence. }
    split; apply nth_rep; assumption.
  - intros _. rewrite repeat_length. auto. Qed.

(* ---------- the ghost ---------- *)
Definition app_to (g g':OriginGhost.ghost) : Prop := exists a, tsl g' = tsl g ++ a.
Lemma app_refl_ : forall g g', tsl g' = tsl g -> app_to g g'. Proof. intros g g' E. exists []. rewrite app_nil_r. exact E. Qed.
Lemma app_trans_ : forall a b c, app_to a b -> app_to b c -> app_to a c.
Proof. intros a b c [x X] [y Y]. exists (x ++ y). rewrite Y, X, app_assoc. reflexivity. Qed.
Lemma tsl_pass : forall g t k to sg c, tsl (fst (OriginGhost.pass g t k to sg c)) = tsl g ++ (if OriginGhost.is_dec k to then [sg] else []).
Proof. intros. unfold OriginGhost.pass. destruct (OriginGhost.is_dec k to); [|rewrite app_nil_r; reflexivity]. cbv zeta.
  pose proof (tsl_new sg (OriginGhost.gtok g t) (OriginGhost.xto to) c (fun _ => OriginGhost.torig_of g t) g) as H.
  destruct (OriginGhost.new_tok _ _ _ _ _ _) as [g1 i]. exact H. Qed.
Lemma tsl_own : forall w x c g, app_to g (fst (OriginGhost.new_own w x c g)).
Proof. intros. unfold OriginGhost.new_own. pose proof (tsl_new (OriginGhost.alpha_w g w) [] x c OriginGhost.OW g) as H.
  destruct (OriginGhost.new_tok _ _ _ _ _ _) as [g1 i]. cbn [fst] in *. eexists. etransitivity; [|exact H]. apply tsl_same; reflexivity. Qed.
Lemma tsl_load : forall g w bk o q c, app_to g (fst (OriginGhost.load_cell g w bk o q c)).
Proof. intros. unfold OriginGhost.load_cell. destruct (OriginGhost.ctok g o q) as [t|]; [|apply app_refl_; reflexivity].
  destruct (OriginGhost.orig_eqb _ _); [apply app_refl_; reflexivity|]. cbv zeta.
  destruct (match alook (OriginGhost.gt g) t with Some T => OriginGhost.tx T | None => false end).
  - unfold OriginGhost.replace_cell. pose proof (tsl_own w true c g) as H. destruct (OriginGhost.new_own w true c g) as [g1 j]. cbn [fst] in H.
    set (g2 := OriginGhost.setco o q w (OriginGhost.setc o q (Some j) g1)). assert (H2 : app_to g g2) by (destruct H as [a H]; exists a; rewrite <- H; apply tsl_same; reflexivity).
    destruct bk; [|exact H2]. pose proof (tsl_own w true c g2) as H3. destruct (OriginGhost.new_own w true c g2) as [g3 j2]. exact (app_trans_ H2 H3).
  - pose proof (tsl_own w false c g) as H. destruct (OriginGhost.new_own w false c g) as [g1 j]. exact H. Qed.
Lemma tsl_way : forall e pl g s, app_to g (fst (fst (OriginGhost.way g e pl s))).
Proof. intros e pl g s. induction pl as [o p|v p|c IH p]; cbn [OriginGhost.way]; [apply app_refl_; reflexivity..|].
  destruct (OriginGhost.way g e c s) as [[g1 w] via] eqn:E. cbn [fst] in IH. destruct (OriginGhost.locate e c s) as [[o q]|]; [|exact IH].
  pose proof (tsl_load g1 w (OriginGhost.passed (snd via) o q) o q (clk s)) as H. destruct (OriginGhost.load_cell g1 w (OriginGhost.passed (snd via) o q) o q (clk s)) as [g2 t]. exact (app_trans_ IH H). Qed.

(* ---------- the events of a statement: the makings by a reference expression are the last tokens ---------- *)
(** [l1] has no making by a reference expression, the tokens of [l2] are such makings *)
Definition Split (l1 l2:list event) : Prop := nmake l1 = 0 /\ filter tokb l2 = filter ismake l2.
Lemma move_toks : forall src dst k tk, filter tokb (move_ev src dst k tk) = filter ismake (move_ev src dst k tk)
  /\ ntok (move_ev src dst k tk) = (if OriginGhost.is_dec (Some k) tk then 1 else 0).
Proof. intros src dst k tk. unfold move_ev, OriginGhost.is_dec. destruct tk as [[]|]; destruct k; split; reflexivity. Qed.
Lemma silent_nmake : forall l, Forall silent l -> nmake l = 0.
Proof. intros l H. induction H as [|x r [_ N] _ IH]; [reflexivity|]. unfold nmake in *. cbn [filter].
  destruct x; cbn [ismake]; try exact IH. exfalso. eapply N. reflexivity. Qed.
Lemma dec_decays : forall k k', OriginGhost.is_dec (Some k) (Some k') = true -> kd_decays k k' = true.
Proof. intros [] [] H; try discriminate H; reflexivity. Qed.
Lemma def_toks : forall g v k tk (mk:locus -> list event) (x:locus -> event), (forall d, mk d = [x d]) ->
  exists d rest, adds g (def_new g v k tk mk) (x d :: rest) /\ filter tokb rest = filter ismake rest
    /\ ntok rest = (if OriginGhost.is_dec (Some k) tk then 1 else 0).
Proof. intros g v k tk mk x M.
  assert (Plain : OriginGhost.is_dec (Some k) tk = false -> exists d rest, adds g (emit g (mk (vloc_ (vc g v)))) (x d :: rest) /\
            filter tokb rest = filter ismake rest /\ ntok rest = (if OriginGhost.is_dec (Some k) tk then 1 else 0)).
  { intro D. exists (vloc_ (vc g v)), []. rewrite M, D. repeat split. }
  unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k') eqn:D|].
  - cbn [gfresh]. exists (vloc_ (nv g)). eexists. split; [|apply move_toks]. rewrite M. unfold adds, emit. reflexivity.
  - apply Plain. destruct (OriginGhost.is_dec (Some k) (Some k')) eqn:E; [|reflexivity]. rewrite (dec_decays _ _ E) in D. discriminate D.
  - apply Plain. destruct k; reflexivity. Qed.

(** what one statement of one step gives *)
Definition SN (g g':ghost) (gh gh':OriginGhost.ghost) (n:node) : Prop :=
  exists l1 l2 a m, adds g g' (l1 ++ l2) /\ Split l1 l2 /\ tsl gh' = tsl gh ++ a ++ repeat n m /\ ntok l2 <= m.

Lemma sn_none : forall g g' l gh gh' n, adds g g' l -> nmake l = 0 -> app_to gh gh' -> SN g g' gh gh' n.
Proof. intros g g' l gh gh' n A N [a T]. exists l, [], a, 0. rewrite app_nil_r. cbn [repeat]. rewrite app_nil_r.
  split; [exact A|]. split; [split; [exact N|reflexivity]|]. split; [exact T|apply le_n]. Qed.
(** the way, then [l2]; the ghost: adoptions, then [m] makings with the node [n] *)
Lemma sn_after : forall g g1 g' pre l1 l2 gh gh1 gh' n m, adds g g1 pre -> nmake pre = 0 -> adds g1 g' (l1 ++ l2) -> Split l1 l2 ->
  app_to gh gh1 -> tsl gh' = tsl gh1 ++ repeat n m -> ntok l2 <= m -> SN g g' gh gh' n.
Proof. intros g g1 g' pre l1 l2 gh gh1 gh' n m A N B [S1 S2] [a T] T' L. exists (pre ++ l1), l2, a, m.
  split; [rewrite <- app_assoc; exact (adds_trans A B)|]. split; [split; [rewrite nmake_app; lia|exact S2]|].
  split; [rewrite T', T, app_assoc; reflexivity|exact L]. Qed.

Lemma tsl_setv : forall v t g, tsl (OriginGhost.setv v t g) = tsl g. Proof. intros. apply tsl_same; reflexivity. Qed.
Lemma tsl_setc : forall o p t g, tsl (OriginGhost.setc o p t g) = tsl g. Proof. intros. apply tsl_same; reflexivity. Qed.
Lemma tsl_setco : forall o p t g, tsl (OriginGhost.setco o p t g) = tsl g. Proof. intros. apply tsl_same; reflexivity. Qed.
Lemma tsl_setl : forall j n g, tsl (OriginGhost.setl j n g) = tsl g. Proof. intros. apply tsl_same; reflexivity. Qed.
Lemma dec_rep : forall (b:bool) (n:node), (if b then [n] else []) = repeat n (if b then 1 else 0).
Proof. intros [] n; reflexivity. Qed.

(** a value moves (events [move_ev]), the ghost passes its token *)
Lemma sn_move : forall g g1 g' pre src dst k0 tk gh gh1 gh' t sg n c, adds g g1 pre -> nmake pre = 0 ->
  adds g1 g' (move_ev src dst k0 tk) -> app_to gh gh1 -> tsl gh' = tsl (fst (OriginGhost.pass gh1 t (Some k0) tk sg c)) -> sg = n ->
  SN g g' gh gh' n.
Proof. intros g g1 g' pre src dst k0 tk gh gh1 gh' t sg n c A N B Ap T ->.
  destruct (move_toks src dst k0 tk) as [M1 M2].
  eapply sn_after with (l1 := []) (l2 := move_ev src dst k0 tk) (gh1 := gh1) (m := if OriginGhost.is_dec (Some k0) tk then 1 else 0);
    try eassumption; [split; [reflexivity|exact M1]| |rewrite M2; apply le_n].
  rewrite T, tsl_pass, dec_rep. reflexivity. Qed.

Lemma vk_vkd : forall e v k, vkd e v = Some k -> OriginGhost.vk e v = Some k.
Proof. intros e v k H. unfold vkd in H. unfold OriginGhost.vk. destruct (alook (ev e) v) as [[|k0 l lam f]|]; try discriminate H.
  injection H as <-. reflexivity. Qed.

(** the way of a place that resolves *)
Lemma way_res : forall e pl s r s1 g, res e pl s = (Some r, s1) ->
  exists q s2 g1 lc pre, elems_pl pl s = (Some q, s2) /\ res_old e q s2 = (Some r, s1) /\
    tplace e g pl s = (g1, lc, Some (fst (fst r), snd r), s2) /\ adds g g1 pre /\ nmake pre = 0.
Proof. intros e pl s r s1 g H. unfold res, mbind in H. destruct (elems_pl pl s) as [[q|] s2] eqn:E; [|discriminate H].
  destruct (@ScopeInv.tres_res e q s2 r s1 H g s2) as (g1 & lc & T); [repeat split|].
  exists q, s2, g1, lc. destruct (tres_quiet _ _ _ _ T) as (pre & A & S). exists pre.
  split; [reflexivity|]. split; [exact H|]. split.
  - unfold tplace, chosen. rewrite E. exact T.
  - split; [exact A|exact (silent_nmake S)]. Qed.

End WithTable.
Ltac mb X := unfold mbind at 1 in X;
  match type of X with context [match ?m ?st with _ => _ end] => let E := fresh "M" in destruct (m st) as [[?|] ?] eqn:E; [|discriminate X] end.
Section WithTable.
Context {TB:Table}.

Lemma cell_res : forall e r s1 q s2 ob c0, res_old e q s2 = (Some r, s1) -> alook (objt s1) (fst (fst (fst r))) = Some ob ->
  alive ob = true -> plook (cells ob) (snd (fst (fst r))) = Some c0 ->
  cellv s2 (fst (fst r)) = Some c0 /\ OriginGhost.locate e q s2 = Some (fst (fst r)).
Proof. intros e r s1 q s2 ob c0 R Ob Al Pl. split.
  - unfold cellv. rewrite <- (proj1 (RunKinds.res_old_hsame _ _ _ R)), Ob, Al. exact Pl.
  - unfold OriginGhost.locate. rewrite R. reflexivity. Qed.

(** the makings of one statement of one step *)
Lemma rets_na : forall (R:node) vs i e s g gh ts p s1, rdrets e i vs s = (Some p, s1) ->
  exists l, adds g (ret_evs e g i vs s) l /\ filter tokb l = filter ismake l /\ tsl (OriginGhost.rghost R i vs e s gh ts) = tsl gh ++ repeat R (ntok l).
Proof. intros R. induction vs as [|w r IH]; intros i e s g gh ts p s1 X.
  - exists []. split; [apply adds_refl|]. split; [reflexivity|]. cbn. rewrite app_nil_r. apply tsl_same; reflexivity.
  - cbn [rdrets] in X. change (tkind (ret_ty (ert e) i)) with (rtk e i) in X. unfold mbind at 1 in X. destruct (rdt e w (rtk e i) s) as [[xe|] s2] eqn:M; [|discriminate X].
    unfold mbind at 1 in X. destruct (rdrets (snd xe) (S i) r s2) as [[q|] s3] eqn:R2; [|discriminate X].
    destruct (@LifetimeCover.rdt_mod _ _ _ _ _ _ M) as (x0 & Hx & Nd & _).
    cbn [ret_evs OriginGhost.rghost]. change (tkind (ret_ty (ert e) i)) with (rtk e i). rewrite M.
    destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) w) (OriginGhost.vk e w) (rtk e i) R (clk s)) as [g3 t] eqn:Ps.
    destruct (IH (S i) (snd xe) s2 (emit g (mv_var e g w (rloc (rslot g) i) (rtk e i))) g3 (ts ++ [t]) q s3 R2) as (l & Al & T1 & T2).
    assert (A : exists m, adds g (emit g (mv_var e g w (rloc (rslot g) i) (rtk e i))) m /\ filter tokb m = filter ismake m /\ tsl g3 = tsl gh ++ repeat R (ntok m)).
    { exists (mv_var e g w (rloc (rslot g) i) (rtk e i)). split; [apply adds_emit|].
      pose proof (f_equal (fun z => tsl (fst z)) Ps) as E. cbn [fst] in E. rewrite tsl_pass in E.
      unfold mv_var. destruct (vkd e w) as [k0|] eqn:Vk.
      - rewrite (vk_vkd _ _ Vk) in E. destruct (move_toks (vloc_ (vc g w)) (rloc (rslot g) i) k0 (rtk e i)) as [M1 M2].
        split; [exact M1|]. rewrite M2, <- dec_rep. symmetry. exact E.
      - assert (V0 : OriginGhost.vk e w = None).
        { unfold OriginGhost.vk. unfold vkd in Vk. rewrite Hx in *. destruct x0; [congruence|discriminate Vk]. }
        rewrite V0 in E. split; [reflexivity|]. symmetry. exact E. }
    destruct A as (m & Am & M1 & M2). exists (m ++ l). split; [exact (adds_trans Am Al)|]. split; [rewrite !filter_app, M1, T1; reflexivity|].
    rewrite T2, M2, ntok_app, repeat_app, app_assoc. reflexivity. Qed.

Theorem leaf_nodes : forall P f fr (R:node) x e sg e1 s1 (g:ghost) gh I rt, RunKinds.leaf x = true -> wf_stmt P I rt x = true ->
  exec_s P (S f) x e sg = (Some e1, s1) ->
  SN g (atom x e g sg e1 s1) gh (OriginGhost.gstep fr R x e sg gh) (node_of fr R x).
Proof. intros P f fr R x e sg e1 s1 g gh I rt Lf Wf0 X.
  destruct x; try discriminate Lf; try (cbn in Wf0; discriminate Wf0); cbn [exec_s] in X; cbn [atom OriginGhost.gstep node_of].
  - (* SObj *) eapply sn_none with (l := []); [reflexivity|reflexivity|apply app_refl_, tsl_same; reflexivity].
  - (* SSetk *)
    mb X. destruct (@way_res e p sg _ _ g M) as (q & s2 & g1 & lc & pre & El & Ro & Tp & A & N). rewrite Tp, El.
    eapply sn_none with (l := pre ++ [ETouch lc]).
    + exact (adds_trans A (adds_emit g1 [ETouch lc])).
    + rewrite nmake_app, N. reflexivity.
    + pose proof (tsl_way e q gh s2) as H. exact H.
  - (* SRead *)
    mb X. destruct (@way_res e p sg _ _ g M) as (q & s2 & g1 & lc & pre & El & Ro & Tp & A & N). rewrite Tp, El.
    eapply sn_none with (l := pre ++ [ERead lc]).
    + exact (adds_trans A (adds_emit g1 [ERead lc])).
    + rewrite nmake_app, N. reflexivity.
    + exact (tsl_way e q gh s2).
  - (* SRef *)
    mb X. destruct (@way_res e p sg _ _ g M) as (q & s2 & g1 & lc & pre & El & Ro & Tp & A & N). rewrite Tp. rewrite El.
    pose proof (tsl_way e q gh s2) as Wy.
    destruct (OriginGhost.way gh e q s2) as [[gh1 wo] via]. cbn [fst] in Wy.
    set (g2 := if kx k then add_lease g1 (S (nl sg)) (tn (bks g1)) else g1).
    assert (E2 : evs g2 = evs g1) by (destruct k; reflexivity).
    destruct (kd_eqb k KR) eqn:Kr.
    { assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity). unfold g2.
      eapply sn_none with (l := pre ++ [ERead lc; EWrite (vloc_ (vc g1 v))]).
      - exact (adds_trans A (adds_emit g1 _)).
      - rewrite nmake_app, N. reflexivity.
      - destruct Wy as [a Wy]. exists a. rewrite tsl_setv. exact Wy. }
    assert (Gq : (match k with KR => OriginGhost.setv v None gh1 | _ =>
                    let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) (fst via) (kx k) (clk sg) (fun _ => wo) gh1 in
                    let '(g4, t) := OriginGhost.pass g3 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg) in OriginGhost.setv v t g4 end) =
                 (let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) (fst via) (kx k) (clk sg) (fun _ => wo) gh1 in
                    let '(g4, t) := OriginGhost.pass g3 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg) in OriginGhost.setv v t g4))
      by (destruct k; try reflexivity; discriminate Kr).
    assert (Aq : (match k with KR => emit g1 [ERead lc; EWrite (vloc_ (vc g1 v))]
                   | KX | KN => def_new (add_lease g1 (S (nl sg)) (tn (bks g1))) v k (vtk e v) (fun d => [EMake d lc (tribe_of k)])
                   | _ => def_new g1 v k (vtk e v) (fun d => [EMake d lc (tribe_of k)]) end) =
                 def_new g2 v k (vtk e v) (fun d => [EMake d lc (tribe_of k)])) by (unfold g2; destruct k; try reflexivity; discriminate Kr).
    match goal with |- SN _ ?a0 _ ?b0 _ => replace a0 with (def_new g2 v k (vtk e v) (fun d => [EMake d lc (tribe_of k)])) by (symmetry; exact Aq);
      replace b0 with (let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) (fst via) (kx k) (clk sg) (fun _ => wo) gh1 in
                    let '(g4, t) := OriginGhost.pass g3 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg) in OriginGhost.setv v t g4) by (symmetry; exact Gq) end.
    pose proof (tsl_new (Rule.V (HVar fr v) 0) (fst via) (kx k) (clk sg) (fun _ => wo) gh1) as Nt.
    destruct (OriginGhost.new_tok _ _ _ _ _ _) as [g3 i]. cbn [fst] in Nt.
    pose proof (tsl_pass g3 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg)) as Ps.
    destruct (OriginGhost.pass g3 (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg)) as [g4 t]. cbn [fst] in Ps.
    destruct (def_toks g2 v k (vtk e v) (fun d => [EMake d lc (tribe_of k)]) (fun d => EMake d lc (tribe_of k)) (fun d => eq_refl)) as (d & rs & Ad & T1 & T2).
    eapply sn_after with (pre := pre) (g1 := g1) (l1 := []) (l2 := EMake d lc (tribe_of k) :: rs) (gh1 := gh1) (m := S (if OriginGhost.is_dec (Some k) (vtk e v) then 1 else 0)); try eassumption.
    + unfold adds in *. rewrite Ad, E2. reflexivity.
    + split; [reflexivity|]. cbn [filter tokb ismake]. f_equal. exact T1.
    + rewrite tsl_setv, Ps, Nt, dec_rep, <- app_assoc. reflexivity.
    + change (ntok (EMake d lc (tribe_of k) :: rs)) with (S (ntok rs)). rewrite T2. apply le_n.
  - (* SCopy *)
    mb X. destruct (@LifetimeCover.rdt_mod _ _ _ _ _ _ M) as (x0 & Hx & Nd & _).
    unfold mv_var. destruct (vkd e w) as [k0|] eqn:Vk.
    + rewrite (vk_vkd _ _ Vk).
      destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) w) (Some k0) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg)) as [g3 t] eqn:Ps.
      eapply sn_move with (g1 := g) (pre := []) (k0 := k0) (tk := vtk e v) (gh1 := gh) (sg := Rule.V (HVar fr v) 0) (c := clk sg) (t := alook (OriginGhost.gv gh) w).
      * apply adds_refl. * reflexivity. * apply adds_emit. * apply app_refl_; reflexivity.
      * rewrite tsl_setv, Ps. reflexivity. * reflexivity.
    + assert (E : OriginGhost.vk e w = None).
      { unfold OriginGhost.vk. unfold vkd in Vk. rewrite Hx in *. destruct x0; [congruence|discriminate Vk]. }
      rewrite E. unfold OriginGhost.pass, OriginGhost.is_dec. eapply sn_none with (l := []); [reflexivity|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity].
  - (* SLoad *)
    mb X. destruct (@way_res e p sg _ _ g M) as (q & s2 & g1 & lc & pre & El & Ro & Tp & A & N). rewrite Tp, El.
    unfold mbind at 1, getobj in X. destruct (alk (objt s) (fst (fst (fst p0)))) as [ob|] eqn:Ob; [|discriminate X].
    destruct (negb (alive ob)) eqn:Al; [discriminate X|]. apply negb_false_iff in Al.
    destruct (plook (cells ob) (snd (fst (fst p0)))) as [c0|] eqn:Pl; [|discriminate X].
    destruct c0 as [|k0 l0 lam0 f0]; [discriminate X|].
    destruct (@cell_res e p0 s q s2 ob _ Ro Ob Al Pl) as (Cv & Lc).
    pose proof (tsl_way e q gh s2) as Wy.
    destruct (OriginGhost.way gh e q s2) as [[gh1 wo] via]. cbn [fst] in Wy. rewrite Lc.
    assert (Os : alk (objt s2) (fst (fst (fst p0))) = Some ob) by (rewrite <- (proj1 (RunKinds.res_old_hsame _ _ _ Ro)); exact Ob).
    destruct (fst (fst p0)) as [o oq] eqn:Loc. cbn [fst snd] in Pl, Os |- *. rewrite Os, Pl. cbn [vkind].
    destruct (tload g1 lc) as [g2 lc2] eqn:Tl. destruct (tload_quiet _ _ Tl) as (pre2 & A2 & S2).
    rewrite Cv.
    set (gz := load_ev g2 lc2 v k0 (vtk e v)).
    assert (Gz' : evs (if is_transfer k0 (vtk e v) then add_w gz else gz) = evs gz) by (destruct (is_transfer k0 (vtk e v)); reflexivity).
    assert (Az : exists l2, adds g2 gz l2 /\ filter tokb l2 = filter ismake l2 /\ ntok l2 = (if OriginGhost.is_dec (Some k0) (vtk e v) then 1 else 0)).
    { assert (Plain : exists l2, adds g2 (emit g2 (move_ev lc2 (vloc_ (vc g2 v)) k0 (vtk e v))) l2 /\ filter tokb l2 = filter ismake l2
                        /\ ntok l2 = (if OriginGhost.is_dec (Some k0) (vtk e v) then 1 else 0)).
      { eexists. split; [apply adds_emit|apply move_toks]. }
      unfold gz, load_ev. destruct k0; try exact Plain. destruct (vtk e v) as [[]|]; try exact Plain. cbn [gfresh].
      eexists. split; [unfold adds, emit; cbn [evs]; reflexivity|]. split; reflexivity. }
    destruct Az as (l2 & Al2 & T1 & T2).
    assert (All : forall a0, evs a0 = evs gz -> adds g a0 ((pre ++ pre2) ++ l2)).
    { intros a0 E. unfold adds. rewrite E. exact (adds_trans (adds_trans A A2) Al2). }
    assert (N0 : nmake (pre ++ pre2) = 0) by (rewrite nmake_app, N, (silent_nmake S2); reflexivity).
    match goal with |- SN _ ?a0 _ ?b0 _ => assert (Ea : evs a0 = evs gz) by exact Gz' end.
    destruct k0 eqn:K0.
    all: try match goal with |- context [OriginGhost.load_cell ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] =>
           let Ld := fresh "Ld" in pose proof (tsl_load a1 a2 a3 a4 a5 a6) as Ld; let gh2 := fresh "gh2" in let t := fresh "t" in
           destruct (OriginGhost.load_cell a1 a2 a3 a4 a5 a6) as [gh2 t]; cbn [fst] in Ld; assert (app_to gh gh2) by exact (app_trans_ Wy Ld) end.
    4:{ eapply sn_after with (pre := pre ++ pre2) (g1 := g2) (l1 := []) (l2 := l2) (gh1 := gh1) (m := 0); try eassumption; try exact (adds_trans A A2); try exact Al2;
          try (split; [reflexivity|exact T1]).
        all: try (rewrite tsl_setv, app_nil_r; reflexivity). all: rewrite T2; unfold OriginGhost.is_dec; apply le_n. }
    all: destruct (OriginGhost.is_dec (Some _) (vtk e v)) eqn:Dc.
    all: try (match goal with |- context [OriginGhost.new_tok ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] =>
                let Nt := fresh "Nt" in pose proof (tsl_new a1 a2 a3 a4 a5 a6) as Nt; let gh3 := fresh "gh3" in let i := fresh "i" in
                destruct (OriginGhost.new_tok a1 a2 a3 a4 a5 a6) as [gh3 i]; cbn [fst] in Nt end).
    all: eapply sn_after with (pre := pre ++ pre2) (g1 := g2) (l1 := []) (l2 := l2); try eassumption; try exact (adds_trans A A2); try exact Al2;
         try (split; [reflexivity|exact T1]).
    all: try (instantiate (1 := 1); rewrite tsl_setv; eassumption).
    all: try (instantiate (1 := 0); rewrite tsl_setv, app_nil_r; reflexivity).
    all: try (rewrite T2; apply le_n).
    all: unfold adds; cbn [app]; rewrite Gz'; exact Al2.
  - (* SStore *)
    mb X. destruct p0 as [x1 e2].
    mb X. cbn [snd] in M0. destruct (@way_res e2 p s _ _ g M0) as (q & s2 & g1 & lc & pre & El & Ro & Tp & A & N). cbn [snd]. rewrite Tp, El.
    pose proof (tsl_way e2 q gh s2) as Wy.
    destruct (OriginGhost.way gh e2 q s2) as [[gh1 wo] via]. cbn [fst] in Wy.
    assert (Lc : OriginGhost.locate e2 q s2 = Some (fst (fst p0))) by (unfold OriginGhost.locate; rewrite Ro; reflexivity). rewrite Lc.
    destruct (fst (fst p0)) as [o oq].
    change (add_w ?a0) with (with_books a0 (fun b => mkB (tst b) (tn b) (torig b) (marks b) (lm b) (wm b ++ [pred (tn b)]) (stk b) (snaps b))).
    unfold mv_var. destruct (vkd e w) as [k0|] eqn:Vk.
    + rewrite (vk_vkd _ _ Vk).
      destruct (OriginGhost.pass gh1 (alook (OriginGhost.gv gh1) w) (Some k0) (ptk e p) (put_node (OriginGhost.rcont_of fr p)) (clk sg)) as [gh2 t] eqn:Ps.
      eapply sn_move with (g1 := g1) (pre := pre) (k0 := k0) (tk := ptk e p) (gh1 := gh1) (sg := put_node (OriginGhost.rcont_of fr p)) (c := clk sg) (t := alook (OriginGhost.gv gh1) w).
      * exact A. * exact N. * apply adds_emit. * exact Wy.
      * rewrite tsl_setco, tsl_setc, Ps. reflexivity. * reflexivity.
    + destruct (@LifetimeCover.rdt_mod _ _ _ _ _ _ M) as (x0 & Hx & Nd & _).
      assert (E : OriginGhost.vk e w = None).
      { unfold OriginGhost.vk. unfold vkd in Vk. rewrite Hx in *. destruct x0; [congruence|discriminate Vk]. }
      rewrite E. unfold OriginGhost.pass, OriginGhost.is_dec.
      eapply sn_none with (l := pre); [exact A|exact N|]. destruct Wy as [a Wy]. exists a. rewrite tsl_setco, tsl_setc. exact Wy.
  - (* SGst *)
    mb X. destruct (@LifetimeCover.rdt_mod _ _ _ _ _ _ M) as (x0 & Hx & Nd & _).
    change (add_w ?a0) with (with_books a0 (fun b => mkB (tst b) (tn b) (torig b) (marks b) (lm b) (wm b ++ [pred (tn b)]) (stk b) (snaps b))).
    change (tkind (Some global_ty)) with (Some KM).
    unfold mv_var. destruct (vkd e w) as [k0|] eqn:Vk.
    + rewrite (vk_vkd _ _ Vk).
      destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) w) (Some k0) (Some KM) (Rule.V HStat 0) (clk sg)) as [gh2 t] eqn:Ps.
      eapply sn_move with (g1 := g) (pre := []) (k0 := k0) (tk := Some KM) (gh1 := gh) (sg := Rule.V HStat 0) (c := clk sg) (t := alook (OriginGhost.gv gh) w).
      * apply adds_refl. * reflexivity. * apply adds_emit. * apply app_refl_; reflexivity.
      * rewrite tsl_setco, tsl_setc, Ps. reflexivity. * reflexivity.
    + assert (E : OriginGhost.vk e w = None).
      { unfold OriginGhost.vk. unfold vkd in Vk. rewrite Hx in *. destruct x0; [congruence|discriminate Vk]. }
      rewrite E. unfold OriginGhost.pass, OriginGhost.is_dec.
      eapply sn_none with (l := []); [reflexivity|reflexivity|apply app_refl_; rewrite tsl_setco, tsl_setc; reflexivity].
  - (* SGld *)
    unfold mbind at 1, mget in X. unfold mbind at 1, getobj in X. destruct (alook (objt sg) (gid sg)) as [ob|] eqn:Ob; [|discriminate X].
    destruct (negb (alive ob)) eqn:Al; [discriminate X|]. apply negb_false_iff in Al.
    destruct (plook (cells ob) []) as [c0|] eqn:Pl; [|discriminate X]. destruct c0 as [|k0 l0 lam0 f0]; [discriminate X|].
    assert (Cv : cellv sg (gid sg, []) = Some (VRef k0 l0 lam0 f0)) by (unfold cellv; cbn [fst snd]; rewrite Ob, Al; exact Pl).
    destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. destruct (tload_quiet _ _ Tl) as (pre2 & A2 & S2). rewrite Cv. cbn [vkind].
    pose proof (tsl_load gh (OriginGhost.ON (gid sg)) false (gid sg) [] (clk sg)) as Ld.
    destruct (OriginGhost.load_cell gh (OriginGhost.ON (gid sg)) false (gid sg) [] (clk sg)) as [gh1 t]. cbn [fst] in Ld.
    destruct (OriginGhost.pass gh1 t (Some k0) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg)) as [gh2 t2] eqn:Ps.
    assert (Az : exists l2, adds g2 (load_ev g2 lc2 v k0 (vtk e v)) l2 /\ filter tokb l2 = filter ismake l2 /\ ntok l2 = (if OriginGhost.is_dec (Some k0) (vtk e v) then 1 else 0)).
    { assert (Plain : exists l2, adds g2 (emit g2 (move_ev lc2 (vloc_ (vc g2 v)) k0 (vtk e v))) l2 /\ filter tokb l2 = filter ismake l2
                        /\ ntok l2 = (if OriginGhost.is_dec (Some k0) (vtk e v) then 1 else 0)).
      { eexists. split; [apply adds_emit|apply move_toks]. }
      unfold load_ev. destruct k0; try exact Plain. destruct (vtk e v) as [[]|]; try exact Plain. cbn [gfresh].
      eexists. split; [unfold adds, emit; cbn [evs]; reflexivity|]. split; reflexivity. }
    destruct Az as (l2 & Al2 & T1 & T2).
    eapply sn_after with (pre := pre2) (g1 := g2) (l1 := []) (l2 := l2) (gh1 := gh1) (m := if OriginGhost.is_dec (Some k0) (vtk e v) then 1 else 0); try eassumption.
    + exact (silent_nmake S2).
    + split; [reflexivity|exact T1].
    + rewrite tsl_setv. replace gh2 with (fst (OriginGhost.pass gh1 t (Some k0) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg))) by (rewrite Ps; reflexivity).
      rewrite tsl_pass, dec_rep. reflexivity.
    + rewrite T2. apply le_n.
  - (* SLit *)
    pose proof (tsl_new (Rule.V (HVar fr v) 0) [] false (clk sg) OriginGhost.OW gh) as Nt.
    destruct (OriginGhost.new_tok _ _ _ _ _ _) as [gh1 i]. cbn [fst] in Nt.
    destruct (def_toks g v KS (vtk e v) (fun d => [EMake d (oobj (litid sg), []) TS]) (fun d => EMake d (oobj (litid sg), []) TS) (fun d => eq_refl)) as (d & rs & Ad & T1 & T2).
    assert (D0 : OriginGhost.is_dec (Some KS) (vtk e v) = false) by reflexivity.
    eapply sn_after with (pre := []) (g1 := g) (l1 := []) (l2 := EMake d (oobj (litid sg), []) TS :: rs) (gh1 := gh) (m := 1);
      [apply adds_refl|reflexivity|exact Ad| |apply app_refl_; reflexivity| |].
    + split; [reflexivity|]. cbn [filter tokb ismake]. f_equal. exact T1.
    + rewrite tsl_setv, tsl_setl. exact Nt.
    + change (ntok (EMake d (oobj (litid sg), []) TS :: rs)) with (S (ntok rs)). rewrite T2, D0. apply le_n.
  - (* SUnm *)
    eapply sn_none with (l := [ERead (vloc_ (vc g w)); EWrite (vloc_ (vc g v))]); [apply adds_emit|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity].
  - (* SRaw *)
    eapply sn_none with (l := [EWrite (vloc_ (vc g v))]); [apply adds_emit|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity].
  - (* SMng *)
    destruct (alook (ev e) r) as [[|k1 l1 lm1 f1]|] eqn:Er; try discriminate X.
    destruct (kd_eqb k KR) eqn:Kr.
    { assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity).
      eapply sn_none with (l := [EWrite (vloc_ (vc g v))]); [apply adds_emit|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity]. }
    set (g2 := if kx k then add_lease g (S (nl sg)) (tn (bks g)) else g).
    assert (E2 : evs g2 = evs g) by (destruct k; reflexivity).
    set (mk0 := fun d => [EWild d (tribe_of k) (eloc l1)]).
    assert (Aq : (match k with KR => emit g [EWrite (vloc_ (vc g v))]
                   | KX | KN => def_new (add_lease g (S (nl sg)) (tn (bks g))) v k (vtk e v) mk0
                   | _ => def_new g v k (vtk e v) mk0 end) = def_new g2 v k (vtk e v) mk0) by (unfold g2; destruct k; try reflexivity; discriminate Kr).
    assert (Gq : (match k with KR => OriginGhost.setv v None gh | _ =>
                    let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) [] (kx k) (clk sg) OriginGhost.OW gh in
                    let '(g4, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g3) (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg) in OriginGhost.setv v t g4 end) =
                 (let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) [] (kx k) (clk sg) OriginGhost.OW gh in
                    let '(g4, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g3) (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg) in OriginGhost.setv v t g4))
      by (destruct k; try reflexivity; discriminate Kr).
    match goal with |- SN _ ?a0 _ ?b0 _ => replace a0 with (def_new g2 v k (vtk e v) mk0) by (symmetry; exact Aq);
      replace b0 with (let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v) 0) [] (kx k) (clk sg) OriginGhost.OW gh in
                    let '(g4, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g3) (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg) in OriginGhost.setv v t g4)
        by (symmetry; exact Gq) end.
    pose proof (tsl_new (Rule.V (HVar fr v) 0) [] (kx k) (clk sg) OriginGhost.OW gh) as Nt.
    destruct (OriginGhost.new_tok _ _ _ _ _ _) as [g3 i]. cbn [fst] in Nt.
    pose proof (tsl_pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g3) (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg)) as Ps.
    destruct (OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v) 1) g3) (Some i) (Some k) (vtk e v) (Rule.V (HVar fr v) 0) (clk sg)) as [g4 t]. cbn [fst] in Ps.
    destruct (def_toks g2 v k (vtk e v) mk0 (fun d => EWild d (tribe_of k) (eloc l1)) (fun d => eq_refl)) as (d & rs & Ad & T1 & T2).
    eapply sn_after with (pre := []) (g1 := g) (l1 := [EWild d (tribe_of k) (eloc l1)]) (l2 := rs) (gh1 := gh) (m := S (if OriginGhost.is_dec (Some k) (vtk e v) then 1 else 0));
      [apply adds_refl|reflexivity| |split; [reflexivity|exact T1]|apply app_refl_; reflexivity| |].
    + unfold adds in *. rewrite Ad, E2. reflexivity.
    + rewrite tsl_setv, Ps, tsl_setl, Nt, dec_rep, <- app_assoc. reflexivity.
    + rewrite T2. apply le_S, le_n.
  - (* SAcc: the events of [SRead], or of [SSetk] *)
    mb X. destruct (@way_res e p sg _ _ g M) as (q & s2 & g1 & lc & pre & El & Ro & Tp & A & N). rewrite Tp, El.
    match goal with |- context [match ?md with AR => _ | _ => _ end] => destruct md end.
    + eapply sn_none with (l := pre ++ [ERead lc]);
        [exact (adds_trans A (adds_emit g1 [ERead lc]))|rewrite nmake_app, N; reflexivity|exact (tsl_way e q gh s2)].
    + eapply sn_none with (l := pre ++ [ETouch lc]);
        [exact (adds_trans A (adds_emit g1 [ETouch lc]))|rewrite nmake_app, N; reflexivity|exact (tsl_way e q gh s2)].
    + eapply sn_none with (l := pre ++ [ETouch lc]);
        [exact (adds_trans A (adds_emit g1 [ETouch lc]))|rewrite nmake_app, N; reflexivity|exact (tsl_way e q gh s2)].
  - (* SRet: the leaves one after the other *)
    mb X. destruct p as [ys en]. unfold mret in X. injection X as <- <-.
    destruct (@rets_na R _ _ _ _ g gh [] _ _ M) as (l & Al & T1 & T2) || destruct (rets_na R _ _ _ _ g gh [] M) as (l & Al & T1 & T2).
    eapply sn_after with (pre := []) (g1 := g) (l1 := []) (l2 := l) (gh1 := gh) (m := ntok l);
      [apply adds_refl|reflexivity|exact Al|split; [reflexivity|exact T1]|apply app_refl_; reflexivity|exact T2|apply le_n].
  - (* SRSet *) eapply sn_none with (l := []); [apply adds_refl|reflexivity|apply app_refl_; reflexivity].
  - (* SRPut *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s7] eqn:Lc0 end;
      [|eapply sn_none with (l := []); [apply adds_refl|reflexivity|apply app_refl_; reflexivity]].
    match goal with |- context [rdt ?a ?b ?c s7] => destruct (rdt a b c s7) as [[xe|] s8] end;
      [|eapply sn_none with (l := []); [apply adds_refl|reflexivity|apply app_refl_; reflexivity]].
    destruct (fst xe) as [|k0 l0 lam0 fm0]; cbn [vkind]; [eapply sn_none with (l := []); [apply adds_refl|reflexivity|apply app_refl_; reflexivity]|].
    assert (Ap : forall x, app_to gh (let '(g1, i) := OriginGhost.new_tok (Rule.V HStat 2) [] x (clk sg) OriginGhost.OW gh in
                   OriginGhost.setco (fst cl) (snd cl) (OriginGhost.OW i) (OriginGhost.setc (fst cl) (snd cl) (Some i) (OriginGhost.setl i (Rule.V HStat 2) g1)))).
    { intro x. exists [Rule.V HStat 2]. pose proof (tsl_new (Rule.V HStat 2) [] x (clk sg) OriginGhost.OW gh) as Nt.
      destruct (OriginGhost.new_tok _ _ _ _ _ _) as [g1 i]. cbn [fst] in Nt. rewrite tsl_setco, tsl_setc, tsl_setl. exact Nt. }
    destruct (kd_eqb k0 KR) eqn:Kr.
    { assert (k0 = KR) as -> by (destruct k0; try discriminate Kr; reflexivity).
      eapply sn_none with (l := [EWrite (oobj (fst cl), fields (snd cl))]); [apply adds_emit|reflexivity|apply app_refl_; reflexivity]. }
    destruct k0; try discriminate Kr; (match goal with |- context [if ?c then _ else _] => destruct c end;
      [eapply sn_none; [exact (adds_trans (adds_trans (adds_emit g _) (adds_emit _ _)) (adds_emit _ _))|reflexivity|apply Ap]
      |eapply sn_none; [exact (adds_trans (adds_emit g _) (adds_emit _ _))|reflexivity|apply Ap]]).
  - (* SRTake, as SMng *)
    match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s7] eqn:Lc0 end;
      [|eapply sn_none with (l := []); [apply adds_refl|reflexivity|apply app_refl_; reflexivity]].
    unfold mbind at 1 in X. rewrite Lc0 in X.
    unfold mbind at 1, getobj in X. destruct (alook (objt s7) (fst cl)) as [ob|] eqn:Ob; [|discriminate X].
    destruct (negb (alive ob)) eqn:Al; [unfold mbind, set_prem, mmod, mabort in X; discriminate X|].
    destruct (plook (cells ob) (snd cl)) as [[|k2 l1 lam2 cf]|] eqn:Pl2; try (unfold mabort in X; discriminate X).
    assert (Cv : cellv sg cl = Some (VRef k2 l1 lam2 cf)).
    { unfold cellv. rewrite <- (SimpleStmts.raw_loc_objt _ _ _ _ _ _ _ Lc0), Ob. apply negb_false_iff in Al. rewrite Al. exact Pl2. }
    rewrite Cv.
    match goal with |- context [tribe_of ?kk] => set (k9 := kk) end.
    destruct (kd_eqb k9 KR) eqn:Kr.
    { assert (Q : k9 = KR) by (destruct k9; try discriminate Kr; reflexivity). rewrite Q.
      eapply sn_none with (l := [EWrite (vloc_ (vc g _))]); [apply adds_emit|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity]. }
    match goal with |- context [def_new g ?vv k9] => set (v9 := vv) in * end.
    set (g2 := if kx k9 then add_lease g (S (nl sg)) (tn (bks g)) else g).
    assert (E2 : evs g2 = evs g) by (destruct k9; reflexivity).
    set (mk0 := fun d => [EWild d (tribe_of k9) (eloc l1)]).
    assert (Aq : (match k9 with KR => emit g [EWrite (vloc_ (vc g v9))]
                   | KX | KN => def_new (add_lease g (S (nl sg)) (tn (bks g))) v9 k9 (vtk e v9) mk0
                   | _ => def_new g v9 k9 (vtk e v9) mk0 end) = def_new g2 v9 k9 (vtk e v9) mk0) by (unfold g2; destruct k9; try reflexivity; discriminate Kr).
    assert (Gq : (match k9 with KR => OriginGhost.setv v9 None gh | _ =>
                    let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v9) 0) [] (kx k9) (clk sg) OriginGhost.OW gh in
                    let '(g4, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v9) 1) g3) (Some i) (Some k9) (vtk e v9) (Rule.V (HVar fr v9) 0) (clk sg) in OriginGhost.setv v9 t g4 end) =
                 (let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v9) 0) [] (kx k9) (clk sg) OriginGhost.OW gh in
                    let '(g4, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v9) 1) g3) (Some i) (Some k9) (vtk e v9) (Rule.V (HVar fr v9) 0) (clk sg) in OriginGhost.setv v9 t g4))
      by (destruct k9; try reflexivity; discriminate Kr).
    match goal with |- SN _ ?a0 _ ?b0 _ => replace a0 with (def_new g2 v9 k9 (vtk e v9) mk0) by (symmetry; exact Aq);
      replace b0 with (let '(g3, i) := OriginGhost.new_tok (Rule.V (HVar fr v9) 0) [] (kx k9) (clk sg) OriginGhost.OW gh in
                    let '(g4, t) := OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v9) 1) g3) (Some i) (Some k9) (vtk e v9) (Rule.V (HVar fr v9) 0) (clk sg) in OriginGhost.setv v9 t g4)
        by (symmetry; exact Gq) end.
    pose proof (tsl_new (Rule.V (HVar fr v9) 0) [] (kx k9) (clk sg) OriginGhost.OW gh) as Nt.
    destruct (OriginGhost.new_tok _ _ _ _ _ _) as [g3 i]. cbn [fst] in Nt.
    pose proof (tsl_pass (OriginGhost.setl i (Rule.V (HVar fr v9) 1) g3) (Some i) (Some k9) (vtk e v9) (Rule.V (HVar fr v9) 0) (clk sg)) as Ps.
    destruct (OriginGhost.pass (OriginGhost.setl i (Rule.V (HVar fr v9) 1) g3) (Some i) (Some k9) (vtk e v9) (Rule.V (HVar fr v9) 0) (clk sg)) as [g4 t]. cbn [fst] in Ps.
    destruct (def_toks g2 v9 k9 (vtk e v9) mk0 (fun d => EWild d (tribe_of k9) (eloc l1)) (fun d => eq_refl)) as (d & rs & Ad & T1 & T2).
    eapply sn_after with (pre := []) (g1 := g) (l1 := [EWild d (tribe_of k9) (eloc l1)]) (l2 := rs) (gh1 := gh) (m := S (if OriginGhost.is_dec (Some k9) (vtk e v9) then 1 else 0));
      [apply adds_refl|reflexivity| |split; [reflexivity|exact T1]|apply app_refl_; reflexivity| |].
    + unfold adds in *. rewrite Ad, E2. reflexivity.
    + rewrite tsl_setv, Ps, tsl_setl, Nt, dec_rep, <- app_assoc. reflexivity.
    + rewrite T2. apply le_S, le_n.
  - (* SKill *)
    destruct (alook (ev e) v) as [[|]|].
    2:{ eapply sn_none with (l := [EWrite (vloc_ (vc g v))]); [apply adds_emit|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity]. }
    all: eapply sn_none with (l := []); [reflexivity|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity].
  - (* SDecl *)
    cbn [gfresh]. eapply sn_none with (l := []); [reflexivity|reflexivity|apply app_refl_; rewrite tsl_setv; reflexivity].
  - (* SExit *)
    eapply sn_none with (l := []); [reflexivity|reflexivity|apply app_refl_; reflexivity].
Qed.

(* ---------- the node stream of the statements that are a step, of calls ---------- *)
Lemma usigs_leaf : forall P f p fr base cn d K R x e g sg, RunKinds.leaf x = true ->
  usigs P (S f) p fr base cn d K R x e g sg =
  match exec_s P (S f) x e sg with
  | (Some e1, sg1) => repeat (node_of fr R x) (way_toks g (snapshot e1 sg1 (gtemps (nv g) (atom x e g sg e1 sg1))))
  | _ => [] end.
Proof. intros P f p fr base cn d K R x e g sg L. destruct x; try discriminate L; cbn [usigs uexec];
  match goal with |- context [exec_s ?a ?b ?c ?d0 ?sg0] => destruct (exec_s a b c d0 sg0) as [[?|] ?] end; reflexivity. Qed.
Lemma ugo_tgo : forall P f fr d K l p base e g sg L, fst (LifetimeCover.ugo P f fr d K l p base e g sg L) =
  (fix go (l:list stmt) (e:env) (g:ghost) (sg:Sem.st) {struct l} : (option env * Sem.st) * ghost :=
     match l with
     | [] => ((Some e, sg), g)
     | s :: r => match texec P f s e g sg with
                 | ((Some e1, sg1), g1) => if retstop s e1 then ((Some e1, sg1), g1) else go r e1 g1 sg1
                 | bad => bad end
     end) l e g sg.
Proof. intros P f fr d K. induction l as [|a r IH]; intros p base e g sg L; [reflexivity|]. cbn [LifetimeCover.ugo].
  rewrite <- (uexec_texec P f p fr base d K a e g sg L). destruct (uexec P f p fr base d K a e g sg L) as [[[[e1|] sg1] g1] L1]; cbn [fst]; [|reflexivity].
  destruct (retstop a e1); [reflexivity|]. apply IH. Qed.

Lemma tstuck_nomake : forall x e g sg, exists l, adds g (tstuck x e g sg) l /\ nmake l = 0.
Proof. intros x e g sg.
  assert (R : forall g1 ls pre, adds g g1 pre -> nmake pre = 0 ->
            exists l, adds g (emit g1 (map (read_of (tstate g1)) ls)) l /\ nmake l = 0).
  { intros g1 ls pre A N. exists (pre ++ map (read_of (tstate g1)) ls). split; [exact (adds_trans A (adds_emit _ _))|].
    rewrite nmake_app, N. induction ls as [|y r IH]; [reflexivity|exact IH]. }
  assert (W : forall pl g1 lc r s1, tplace e g pl sg = (g1, lc, r, s1) -> exists pre, adds g g1 pre /\ nmake pre = 0).
  { intros pl g1 lc r s1 T. destruct (tres_quiet _ _ _ _ T) as (pre & A & S). exists pre. split; [exact A|exact (silent_nmake S)]. }
  assert (Z : exists l, adds g (emit g (map (read_of (tstate g)) [])) l /\ nmake l = 0) by (apply (R g [] []); reflexivity).
  unfold tstuck, stuck_loci. destruct x;
    try (destruct (tplace e g p sg) as [[[g1 lc] wy] s1] eqn:T; destruct (W _ _ _ _ _ T) as (pre & A & N); exact (R _ _ _ A N));
    apply (R g _ []); reflexivity. Qed.

Lemma usigs_call : forall P f p fr base cn d K R v gn args callee e g sg, find_fn P gn = Some callee ->
  usigs P (S f) p fr base cn (S d) K R (SCall v gn args) e g sg =
  argsigs fr cn args (params callee) e g sg ++
  match RunKinds.rdargs args (params callee) e sg with
  | (None, _) => []
  | (Some ae, sg1) =>
      let g1 := fst (targs args (params callee) e g sg []) in
      let pm := snd (targs args (params callee) e g sg []) in
      let gin := set_stk (mkG (evs g1) pm [] (Nat.max 1 (length (ret_tys (ret callee))) + nv g1) (nv g1) (bks g1)) ((snd ae, frame_of g) :: stk (bks g)) in
      let ne0 := mkEnv (bind_params (combine (params callee) (fst ae)) []) [] [] None (frame_ti P callee) (ret callee) in
      ulist P f (S base) d ((fr, snd ae) :: K) (Rule.V (HRes fr cn) 0) (body callee) (S p) (S base) 1 ne0 gin sg1 ++
      let x := LifetimeCover.ugo P f (S base) d ((fr, snd ae) :: K) (body callee) (S p) (S base) ne0 gin sg1 [] in
      match fst (fst (fst x)) with
      | Some ne => match eret ne with Some vals => rsigs fr (snd ae) 0 v vals | None => [] end
      | None => [] end
  end.
Proof. intros P f p fr base cn d K R v gn args callee e g sg Fg. cbn [usigs]. rewrite Fg. cbv zeta.
  destruct (targs args (params callee) e g sg []) as [g1 pm]. cbn [fst snd]. f_equal.
  change (RunKinds.rdargs args (params callee) e sg) with
    ((fix rdargs (l : list nat) (ps : list (nat * ty)) (e2 : env) {struct l} : M (list val * env) :=
        match l with
        | [] => mret ([], e2)
        | a :: r => xe <- rdt e2 a (tkind (option_map snd (hd_error ps)));; yr <- rdargs r (tl ps) (snd xe);; mret (fst xe :: fst yr, snd yr)
        end) args (params callee) e sg).
  match goal with |- match ?m with _ => _ end = _ => destruct m as [[ae|] sg1] end; [|reflexivity].
  unfold gfreshn. cbn [pred evs nv bks].
  rewrite (goc_eq P f (S base) d ((fr, snd ae) :: K) (Rule.V (HRes fr cn) 0) (body callee) (S p) (S base) 1) with (L := []).
  cbn [fst snd]. reflexivity. Qed.

(* ---------- the arguments ---------- *)
Lemma args_na : forall fr cn args ps e sg gh bad n gp g acc ae s1, length args = length ps -> RunKinds.rdargs args ps e sg = (Some ae, s1) ->
  NA g (fst (targs args ps e g sg acc)) (argsigs fr cn args ps e g sg) gh (OriginGhost.ig (snd (fst (OriginGhost.iargs fr cn args ps (OriginGhost.mkI e sg gh bad true n) gp)))) true.
Proof. intros fr cn. induction args as [|a args IH]; intros ps e sg gh bad n gp g acc ae s1 Ln H.
  - cbn [targs argsigs OriginGhost.iargs fst snd OriginGhost.ig]. exact (na_nil g g gh eq_refl).
  - destruct ps as [|q ps]; [discriminate Ln|]. cbn [length] in Ln. injection Ln as Ln.
    cbn [RunKinds.rdargs hd_error option_map tl] in H. unfold mbind in H.
    cbn [targs argsigs OriginGhost.iargs OriginGhost.ie OriginGhost.is_ OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps]. cbn [gfresh].
    set (tk := tkind (Some (snd q))) in *.
    destruct (rdt e a tk sg) as [[xe|] s0] eqn:Er; [|discriminate H].
    destruct (RunKinds.rdargs args ps (snd xe) s0) as [[yr|] s2] eqn:Rr; [|discriminate H].
    destruct (@LifetimeCover.rdt_mod _ _ _ _ _ _ Er) as (x0 & Hx & Nd & _).
    match goal with |- context [emit ?g1 (mv_var e g a ?c tk)] => set (ga := g1); set (mv := mv_var e g a c tk); set (g2 := emit ga mv) end.
    change (OriginGhost.vk e a) with (match alook (ev e) a with Some x => vkind x | None => None end).
    destruct (OriginGhost.pass gh (alook (OriginGhost.gv gh) a) (match alook (ev e) a with Some x => vkind x | None => None end) tk (Rule.V (HArg fr cn (fst q)) 0) (clk sg)) as [gh1 t] eqn:Ps.
    assert (A2 : adds g g2 mv) by reflexivity.
    assert (One : ntok mv = (if OriginGhost.is_dec (OriginGhost.vk e a) tk then 1 else 0)).
    { unfold mv, mv_var. destruct (vkd e a) as [k0|] eqn:Vk.
      - rewrite (vk_vkd _ _ Vk). apply move_toks.
      - assert (E : OriginGhost.vk e a = None). { unfold OriginGhost.vk. unfold vkd in Vk. rewrite Hx in *. destruct x0; [congruence|discriminate Vk]. }
        rewrite E. reflexivity. }
    assert (N1 : NA g g2 (repeat (Rule.V (HArg fr cn (fst q)) 0) (way_toks g g2)) gh gh1 true).
    { rewrite (way_toks_eq 0 A2). apply (na_rep _ gh gh1 A2 eq_refl). rewrite One, <- dec_rep.
      replace gh1 with (fst (OriginGhost.pass gh (alook (OriginGhost.gv gh) a) (OriginGhost.vk e a) tk (Rule.V (HArg fr cn (fst q)) 0) (clk sg))).
      - apply tsl_pass.
      - unfold OriginGhost.vk. rewrite Ps. reflexivity. }
    specialize (IH ps (snd xe) s0 gh1 bad n (match t with Some i => aset gp (fst q) i | None => gp end) g2 (aset acc (fst q) (nv g)) _ _ Ln Rr).
    destruct (OriginGhost.iargs fr cn args ps (OriginGhost.mkI (snd xe) s0 gh1 bad true n) _) as [[vs J1] gp'] eqn:Ia. cbn [fst snd] in IH |- *.
    exact (na_comp N1 IH). Qed.
Lemma args_app : forall fr cn args ps J gp, app_to (OriginGhost.ig J) (OriginGhost.ig (snd (fst (OriginGhost.iargs fr cn args ps J gp)))).
Proof. intros fr cn. induction args as [|a args IH]; intros ps J gp; [apply app_refl_; reflexivity|].
  destruct ps as [|q ps]; [apply app_refl_; reflexivity|]. cbn [OriginGhost.iargs].
  destruct (rdt (OriginGhost.ie J) a (tkind (Some (snd q))) (OriginGhost.is_ J)) as [[xe|] s]; [|apply app_refl_; reflexivity].
  match goal with |- context [OriginGhost.pass ?a1 ?a2 ?a3 ?a4 ?a5 ?a6] => pose proof (tsl_pass a1 a2 a3 a4 a5 a6) as Ps; destruct (OriginGhost.pass a1 a2 a3 a4 a5 a6) as [g t] end.
  cbn [fst] in Ps.
  match goal with |- context [OriginGhost.iargs fr cn args ps ?J0 ?g0] => specialize (IH ps J0 g0); destruct (OriginGhost.iargs fr cn args ps J0 g0) as [[vs J'] gp'] end.
  cbn [fst snd OriginGhost.ig] in *. eapply app_trans_; [|exact IH]. eexists. exact Ps. Qed.

(* ---------- one statement of one step ---------- *)
Lemma leaf_na : forall P f fr (R:node) x e sg e1 s1 (g:ghost) gh I rt, RunKinds.leaf x = true -> wf_stmt P I rt x = true ->
  exec_s P (S f) x e sg = (Some e1, s1) ->
  let a := atom x e g sg e1 s1 in let g1 := snapshot e1 s1 (gtemps (nv g) a) in let gh' := OriginGhost.gstep fr R x e sg gh in
  (forall l, adds g g1 l -> length (tsl gh') = length (tsl gh) + ntok l) ->
  NA g g1 (repeat (node_of fr R x) (way_toks g g1)) gh gh' true.
Proof. intros P f fr R x e sg e1 s1 g gh I rt Lf Wf0 X a g1 gh' Cnt.
  destruct (@leaf_nodes P f fr R x e sg e1 s1 g gh I rt Lf Wf0 X) as (l1 & l2 & ad & m & A & [S1 S2] & T & Le). fold a in A. fold gh' in T.
  assert (Qt : quiet_to a g1) by (eapply qt_trans; [apply qt_gtemps|apply qt_snap]).
  destruct Qt as (_ & le & Ae & Se & Ne).
  assert (Al : adds g g1 ((l1 ++ l2) ++ le)) by exact (adds_trans A Ae).
  assert (Nl : ntok ((l1 ++ l2) ++ le) = ntok l1 + ntok l2) by (rewrite !ntok_app; lia).
  specialize (Cnt _ Al). rewrite T, length_app, Nl in Cnt.
  exists ((l1 ++ l2) ++ le), (ad ++ repeat (node_of fr R x) m). split; [exact Al|]. split; [exact T|].
  rewrite (way_toks_eq 0 Al), Nl.
  assert (Lt : length (ad ++ repeat (node_of fr R x) m) = ntok l1 + ntok l2) by lia.
  split; [|intros _; rewrite repeat_length; lia].
  intros k d s y E. exists (node_of fr R x).
  assert (Ek : k < ntok l1 + ntok l2). { rewrite <- Nl. unfold ntok. apply nth_error_Some. congruence. }
  assert (Lo : ntok l1 <= k).
  { destruct (Nat.lt_ge_cases k (ntok l1)) as [L|L]; [exfalso|exact L]. rewrite !filter_app, <- app_assoc in E.
    rewrite nth_error_app1 in E by exact L. apply nth_error_In in E. apply filter_In in E as [E _].
    unfold nmake in S1. apply length_zero_iff_nil in S1.
    assert (J : In (EMake d s y) (filter ismake l1)) by (apply filter_In; split; [exact E|reflexivity]). rewrite S1 in J. destruct J. }
  split; [apply nth_rep; exact Ek|].
  rewrite length_app, repeat_length in Lt. rewrite nth_error_app2 by lia. apply nth_rep. lia. Qed.

(* ---------- the composite statements ---------- *)
Lemma na_evs : forall g g' g'' ns gh gh' done, evs g'' = evs g' -> NA g g' ns gh gh' done -> NA g g'' ns gh gh' done.
Proof. intros g g' g'' ns gh gh' done E (l & ts & A & R0). exists l, ts. split; [|exact R0]. unfold adds in *. congruence. Qed.
Lemma na_ghost : forall g g' ns gh0 gh gh' done, tsl gh0 = tsl gh -> NA g g' ns gh0 gh' done -> NA g g' ns gh gh' done.
Proof. intros g g' ns gh0 gh gh' done E (l & ts & A & T & R0). exists l, ts. split; [exact A|]. split; [congruence|exact R0]. Qed.

Lemma ulist_cons : forall P f fr d K R x r p base cn e g sg r1 s1 g1, texec P f x e g sg = ((r1,s1),g1) ->
  ulist P f fr d K R (x :: r) p base cn e g sg =
  usigs P f p fr base cn d K R x e g sg ++
  match r1 with
  | Some e1 => if retstop x e1 then [] else ulist P f fr d K R r (p + TokenGhost.npos P d x) (base + TokenGhost.nframes P d x) (cn + TokenGhost.ncalls P x) e1 g1 s1
  | None => [] end.
Proof. intros P f fr d K R x r p base cn e g sg r1 s1 g1 T. cbn [ulist]. f_equal.
  pose proof (uexec_texec P f p fr base d K x e g sg []) as U. rewrite T in U.
  destruct (uexec P f p fr base d K x e g sg []) as [[[ro sg2] g2] L]. cbn [fst] in U. injection U as -> -> ->. destruct r1; reflexivity. Qed.
Lemma usigs_loop : forall P f p fr base cn d K R b e g sg c sg0 r1 s1 g1, choose 2 sg = (Some c, sg0) ->
  texec P f (SBlk b) e g sg0 = ((r1,s1),g1) ->
  usigs P (S f) p fr base cn d K R (SLoop b) e g sg =
  if Nat.eqb c 1 then usigs P f p fr base cn d K R (SBlk b) e g sg0 ++
     match r1 with Some e1 => if retstop (SBlk b) e1 then [] else usigs P f p fr base cn d K R (SLoop b) e1 g1 s1 | None => [] end
  else [].
Proof. intros P f p fr base cn d K R b e g sg c sg0 r1 s1 g1 C T.
  change (usigs P (S f) p fr base cn d K R (SLoop b) e g sg) with
    (match choose 2 sg with
     | (Some c, sg0) => if Nat.eqb c 1 then usigs P f p fr base cn d K R (SBlk b) e g sg0 ++
            match uexec P f p fr base d K (SBlk b) e g sg0 [] with
            | ((Some e1, sg1), g1, _) => if retstop (SBlk b) e1 then [] else usigs P f p fr base cn d K R (SLoop b) e1 g1 sg1
            | _ => [] end else []
     | (None, _) => [] end).
  rewrite C. destruct (Nat.eqb c 1); [|reflexivity]. f_equal.
  pose proof (uexec_texec P f p fr base d K (SBlk b) e g sg0 []) as U. rewrite T in U.
  destruct (uexec P f p fr base d K (SBlk b) e g sg0 []) as [[[ro sg2] g2] L]. cbn [fst] in U. injection U as -> -> ->. destruct r1; reflexivity. Qed.
Lemma usigs_if : forall P f p fr base cn d K R a b e g sg c sg0, choose 2 sg = (Some c, sg0) ->
  usigs P (S f) p fr base cn d K R (SIf a b) e g sg =
  if Nat.eqb c 0 then ulist P f fr d K R a p base cn e g sg0
  else ulist P f fr d K R b (p + pl_ P d a + 1) (base + fl_ P d a) (cn + list_sum (map (TokenGhost.ncalls P) a)) e g sg0.
Proof. intros P f p fr base cn d K R a b e g sg c sg0 C. cbn [usigs]. rewrite C. destruct (Nat.eqb c 0); apply ulist_go. Qed.
End WithTable.

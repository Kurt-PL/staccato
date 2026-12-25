(** LockstepRun.v -- the lockstep along the whole run: leaves, the ends of scopes, lists, [if], loops, blocks, calls. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Resolve Trace TraceProof TraceSem CoreInv PlaceLemma TraceExec FrameWalk RunKinds DanglingTrace TypedPlace TypedStmts RunWalk GhostTraceRel LockstepBase LockstepWay LockstepLeaves LockstepStmts.
From Staccato Require OriginGhost OriginInvPlaces OriginInvRun.
From Staccato Require LoggedRun MakingNodes RecordRun GhostNodes.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** The induction hypothesis.  [LockstepBase.Sim] with what the walk carries besides it: the books ([Bc]), the typing of the trace ([TY]) and
    that every declaration makes a name that is not in force ([OriginInvRun.Sc]: the programme is a resolved one) *)
(** [chk] passes every boundary that satisfies the relation: so "no boundary failed it" says that the relation holds at every boundary reached *)
Definition passes (chk:nat -> node -> env -> Sem.st -> OriginGhost.ghost -> nat) : Prop :=
  forall fr R e s gh, (exists tr vm_ rs, Rel tr vm_ rs gh e s) -> chk fr R e s gh = 0.
Definition LS (P:prog) (fu:nat) (x:stmt) : Prop :=
  forall Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O H K gh bad n,
    fu <= dep -> texec P fu x e g sg = ((r,sg'),g') -> body_ok P I rt x -> TyE Ot I rt e -> TyH Ot sg -> disj I ->
    Wr g tr e sg O -> Frc I e g -> Alv tr sg e H -> TY g -> Bc g tr ->
    OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (Resolve.dnums x) -> NoDup (Resolve.dnums x) ->
    grel tr g gh e sg -> Kept tr gh K -> Away g K -> passes chk ->
    let J := OriginGhost.iexec P chk fu fr base cn R dep x (OriginGhost.mkI e sg gh bad true n) in
    (OriginGhost.ibad J = bad /\
    match r with
    | Some e' => OriginGhost.is_ J = sg' /\ OriginGhost.ie J = e' /\ OriginGhost.iok J = true /\ grel (rev (evs g')) g' (OriginGhost.ig J) e' sg' /\ Kept (rev (evs g')) (OriginGhost.ig J) K
                 /\ Bc g' (rev (evs g')) /\ OriginInvRun.after Pm (Resolve.dnums x) e e'
    | None => OriginGhost.iok J = false
    end) /\
    (forall p Ks, GhostNodes.NA g g' (MakingNodes.usigs P fu p fr base cn dep Ks R x e g sg) gh (OriginGhost.ig J) (match r with Some _ => true | None => false end)).

(* ====================== the leaves ====================== *)
Lemma leaf_fuel : forall P f x e s, leaf x = true -> exec_s P (S f) x e s = exec_s P 1 x e s.
Proof. intros P f x e s L. destruct x; try discriminate L; reflexivity. Qed.

(** SRet keeps the bindings too *)
Lemma lsim_SRet : forall w, LSim (SRet w).
Proof. intros w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw H Ty Sub g'.
  destruct (@sim_SRet _ w P f fr R e s e' s' g gh tr O K W Rn Rsl Cb Rl Kp Aw Sub H Ty) as (l & E & C & Rl' & Kp'). exists l. split; [exact E|]. split; [exact C|].
  assert (Q : vm g' = vm g /\ rslot g' = rslot g).
  { assert (Z : forall vs i e0 g0 s0, vm (ret_evs e0 g0 i vs s0) = vm g0 /\ rslot (ret_evs e0 g0 i vs s0) = rslot g0).
    { induction vs as [|v r IH]; intros i e0 g0 s0; cbn [ret_evs]; [auto|]. destruct (rdt e0 v (tkind (ret_ty (ert e0) i)) s0) as [[xe|] s1]; [|split; reflexivity].
      destruct (IH (S i) (snd xe) (emit g0 (mv_var e0 g0 v (rloc (rslot g0) i) (tkind (ret_ty (ert e0) i)))) s1) as [A B]. rewrite A, B. split; reflexivity. }
    exact (Z w 0 e g s). }
  destruct Q as [-> ->]. split; assumption. Qed.

Lemma leaf_sim : forall P f x, leaf x = true -> forall fr R e s e' s' g gh tr O K Ot I rt,
  Wk g tr e s O -> Slots g e -> rslot g < nv g -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Away g K ->
  exec_s P (S f) x e s = (Some e', s') -> body_ok P I rt x -> TyE Ot I rt e -> TyH Ot s -> disj I -> Frc I e g -> TY g ->
  let g' := gtemps (nv g) (atom x e g s e' s') in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g') (rslot g') (OriginGhost.gstep fr R x e s gh) e' s' /\ Kept (tr ++ l) (OriginGhost.gstep fr R x e s gh) K.
Proof. intros P f x Lf fr R e s e' s' g gh tr O K Ot I rt W Rn Rsl Cb Rl Kp Aw H Bo E Hp Dj F Ty g'.
  assert (Ty_ : Typ P x e s g) by (exists Ot, I, rt; auto).
  destruct (Bo x (st_self x)) as (Wx & _).
  assert (Sub : forall ts v, targets x = Some ts -> In v ts -> In v (map fst (vm g)) \/ (x = SKill v /\ alook (ev e) v = None)).
  { intros ts v T I0. destruct (targets_in P f x Ot I rt e g s e' s' ts Wx E Dj F (w_keys _ _ _ _ _ _ W) T H) as [A|(u & -> & N)]; [left; exact (A _ I0)|].
    cbn [targets] in T. injection T as <-. destruct I0 as [<-|[]]. right. auto. }
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|am pl|a b|b|b|vs|cv gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    try discriminate Lf; cbn [wf_stmt] in Wx; try discriminate Wx;
    try (assert (Sub' : forall ts v0, targets (SKill 0) = targets (SKill 0) -> True) by auto).
  all: try (clear Sub').
  1: apply (@lsim_SObj _ v t P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T; discriminate T.
  1: apply (@lsim_of_asim _ (SSetk pl) [] eq_refl eq_refl (@sim_SSetk _ pl) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_of_asim _ (SRead pl) [] eq_refl eq_refl (@sim_SRead _ pl) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_of_asim _ (SRef v k pl) [v] eq_refl eq_refl (@sim_SRef _ v k pl) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_of_asim _ (SCopy v w) [v;w] eq_refl eq_refl (@asim_SCopy _ v w) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SLoad _ v pl P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_of_asim _ (SStore pl w) [w] eq_refl eq_refl (@sim_SStore _ pl w) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_of_asim _ (SGst w) [w] eq_refl eq_refl (@sim_SGst _ w) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: { apply (@lsim_SGld _ v P f fr R e s e' s' g gh tr O K); auto.
       destruct (asg_some _ _ Wx) as (a & b & _ & Tv & _). cbn [exec_s] in H. unfold mbind, mget, getobj in H.
       destruct (alook (objt s) (gid s)) as [ob|]; [|discriminate H]. destruct (alive ob); cbn [negb] in H; [|unfold deadderef in H; discriminate H].
       destruct (plook (cells ob) []) as [[|k0 l lam f0]|]; try discriminate H. pose proof (define_force _ _ _ _ _ _ H) as Fc.
       exact (force_in _ _ _ _ _ _ _ E Dj F (w_keys _ _ _ _ _ _ W) Tv Fc). }
  1: apply (@lsim_SLit _ v P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SUnm _ v w P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SRaw _ v n P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SMng _ v k r P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_of_asim _ (SAcc am pl) [] eq_refl eq_refl (@sim_SAcc _ am pl) P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SRet vs P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T; discriminate T.
  1: apply (@lsim_SRSet _ rsr rsq P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SRPut _ rpr rpq rpw P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SRTake _ rtv rtk rtr rtq P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T I0; destruct (Sub _ _ T I0) as [A|(Q & _)]; [exact A|discriminate Q].
  1: apply (@lsim_SKill _ v P f fr R e s e' s' g gh tr O K); auto.
  1: apply (@lsim_SDecl _ v t P f fr R e s e' s' g gh tr O K); auto; intros ts v0 T; discriminate T.
  apply (@lsim_SExit _ xe P f fr R e s e' s' g gh tr O K); auto. Qed.

Theorem ls_leaf : forall P f x, leaf x = true -> LS P (S f) x.
Proof. intros P f x Lf Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa J.
  assert (A : texec P (S f) x e g sg = match exec_s P (S f) x e sg with
                  | (Some e1, sg1) => ((Some e1, sg1), snapshot e1 sg1 (gtemps (nv g) (atom x e g sg e1 sg1)))
                  | (None, sg1) => ((None, sg1), tstuck x e g sg) end) by (destruct x; try discriminate Lf; reflexivity).
  rewrite A in Tx.
  assert (Jq : J = OriginGhost.ileaf P chk fr R x (OriginGhost.mkI e sg gh bad true n)) by (unfold J; destruct x; try discriminate Lf; reflexivity).
  rewrite Jq. unfold OriginGhost.ileaf. cbn [OriginGhost.ie OriginGhost.is_ OriginGhost.ig OriginGhost.ibad OriginGhost.isteps]. rewrite <- (@leaf_fuel P f x e sg Lf).
  destruct (exec_s P (S f) x e sg) as [[e1|] s1] eqn:X; injection Tx as <- <- <-.
  2:{ split; [split; reflexivity|]. intros p Ks. rewrite (@GhostNodes.usigs_leaf _ P f p fr base cn dep Ks R x e g sg Lf), X.
      destruct (GhostNodes.tstuck_nomake x e g sg) as (l & A0 & N0). cbn [OriginGhost.ig].
      eapply GhostNodes.na_stuck; [exact A0|exact N0|]. symmetry. apply app_nil_r. }
  unfold OriginGhost.imark. cbn [OriginGhost.ie OriginGhost.is_ OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps].
  destruct Wr0 as [W S].
  assert (Sl : LockstepBase.Slots g e).
  { split; [exact (rs_lt _ _ _ S)|]. split; [exact (rs_objs _ _ _ S)|]. intros ys Ey. exact (proj2 (rs_live _ _ _ S _ Ey)). }
  destruct (@leaf_sim P f x Lf fr R e sg e1 s1 g gh tr (hret e g ++ O) K Ot I rt W Sl (LockstepBase.slots_lt Sl) Cb Rl Kp Aw X Bo E Hp Dj F Ty)
    as (l & Ev & C & Rl' & Kp').
  change (rev (evs (snapshot e1 s1 (gtemps (nv g) (atom x e g sg e1 s1))))) with (rev (evs (gtemps (nv g) (atom x e g sg e1 s1)))).
  rewrite (Pa fr R e1 s1 (OriginGhost.gstep fr R x e sg gh)) by (eexists _, _, _; exact Rl'). cbn [Nat.eqb].
  split.
  2:{ intros p Ks. rewrite (@GhostNodes.usigs_leaf _ P f p fr base cn dep Ks R x e g sg Lf), X.
      destruct (Bo x (st_self x)) as (Wx & _).
      refine (@GhostNodes.leaf_na _ P f fr R x e sg e1 s1 g gh I rt Lf Wx X _). intros l0 A0.
      assert (l0 = l) as ->.
      { apply (app_inv_head tr). rewrite <- Ev. pose proof (wr_trace _ _ _ _ _ (conj W S : Wr g tr e sg O)) as Wt. rewrite <- Wt. symmetry. exact (RecordLog.tr_adds A0). }
      rewrite !GhostNodes.tsl_len. pose proof (tb_n (rl_tab Rl)) as T1. pose proof (tb_n (rl_tab Rl')) as T2.
      rewrite GhostNodes.mks_ntok in T1, T2. rewrite RecordLog.ntok_app in T2. lia. }
  split; [destruct bad; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  rewrite Ev. split; [exact Rl'|]. split; [exact Kp'|]. split; [exact C|].
  destruct (Bo x (st_self x)) as (Wx & _). apply (@OriginInvRun.leaf_after _ P I rt Pm x e sg e1 s1 Lf Wx); [rewrite <- (@leaf_fuel P f x e sg Lf); exact X|exact Sc|exact Ah]. Qed.

(* ====================== the end of a scope ====================== *)
(** events that make nothing and leave the memory alone where a holder is *)
Lemma rel_keep : forall l tr vm_ rs gh e s K,
  Rel tr vm_ rs gh e s -> Kept tr gh K -> Tab (tr ++ l) gh ->
  (forall u c x y, alook (ev e) u = Some x -> OriginGhost.managedv x = Some y -> alook vm_ u = Some c -> look (tmem (tr ++ l)) (vobj c, []) = look (tmem tr) (vobj c, [])) ->
  (forall o ob q x y, alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some y ->
       look (tmem (tr ++ l)) (oobj o, q) = look (tmem tr) (oobj o, q)) ->
  (forall xs i x y, eret e = Some xs -> nth_error xs i = Some x -> OriginGhost.managedv x = Some y -> look (tmem (tr ++ l)) (vobj (rs + i), []) = look (tmem tr) (vobj (rs + i), [])) ->
  (forall q k, In (q,k) K -> look (tmem (tr ++ l)) q = look (tmem tr) q) ->
  (forall q, mlook (marks (books_of (tr ++ l))) q = mlook (marks (books_of tr)) q) ->
  Rel (tr ++ l) vm_ rs gh e s /\ Kept (tr ++ l) gh K.
Proof. intros l tr vm_ rs gh e s K Rl Kp Tb' Mv Mc Mr Mk Mm. pose proof (rl_tab Rl) as Tb.
  assert (G : Grows tr gh (tr ++ l) gh) by (apply grows_of; [exact Tb|lia]).
  split.
  - constructor.
    + exact Tb'.
    + intros u x y Hu M. destruct (rl_var Rl _ Hu M) as (c & Vc & H). exists c. split; [exact Vc|].
      apply (holds_grows G); [|exact H]. exact (Mv _ _ _ _ Hu M Vc).
    + intros o ob q x y Ho Al Hq M. destruct (rl_cell Rl _ _ Ho Al Hq M) as (H & Im & Rg). split; [|split; [|exact Rg]].
      * apply (holds_grows G); [|exact H]. exact (Mc _ _ _ _ _ Ho Al Hq M).
      * rewrite (@image_app tr l gh _ Tb Rg), Mm. exact Im.
    + apply (@origs_same tr l gh gh e e s s Tb (le_n _) (rl_org Rl)); auto.
      apply (@otok_app _ tr l gh gh Tb eq_refl eq_refl). exact (og_tok (rl_org Rl)).
    + intros xs i x y Hx Ni M. apply (holds_grows G); [|exact (rl_res Rl i Hx Ni M)]. exact (Mr _ _ _ _ Hx Ni M).
  - intros q k I. apply (holds_grows G); [|exact (Kp _ _ I)]. exact (Mk _ _ I). Qed.

(** [EEnd o]: what lies under [o] is wiped *)
Lemma end_ev : forall tr o gh, Tab tr gh ->
  Tab (tr ++ [EEnd o]) gh /\
  (forall q, fst q <> o -> look (tmem (tr ++ [EEnd o])) q = look (tmem tr) q) /\
  (forall q, mlook (marks (books_of (tr ++ [EEnd o]))) q = mlook (marks (books_of tr)) q).
Proof. intros tr o gh Tb. split; [apply tab_quiet with gh; [reflexivity|split; reflexivity|exact Tb]|]. split.
  - intros q N. unfold tmem. rewrite state_snoc. cbn [exec1 sm]. rewrite look_wipe. destruct (isunder (o, []) q) eqn:U; [|reflexivity].
    exfalso. unfold isunder, under in U. cbn [fst] in U. destruct (Nat.eqb_spec o (fst q)); [congruence|discriminate U].
  - intro q. rewrite books_snoc. reflexivity. Qed.
Lemma ends_ev : forall (L:list nat) tr gh, Tab tr gh ->
  Tab (tr ++ map EEnd L) gh /\
  (forall q, ~ In (fst q) L -> look (tmem (tr ++ map EEnd L)) q = look (tmem tr) q) /\
  (forall q, mlook (marks (books_of (tr ++ map EEnd L))) q = mlook (marks (books_of tr)) q).
Proof. induction L as [|o L IH]; intros tr gh Tb.
  - cbn [map]. rewrite app_nil_r. split; [exact Tb|]. split; intros; reflexivity.
  - cbn [map]. change (EEnd o :: map EEnd L) with ([EEnd o] ++ map EEnd L). rewrite app_assoc.
    destruct (@end_ev tr o gh Tb) as (T1 & M1 & K1). destruct (IH _ _ T1) as (T2 & M2 & K2). split; [exact T2|]. split.
    + intros q N. rewrite M2, M1; [reflexivity| |]; intro Q; apply N; [left; symmetry; exact Q|right; exact Q].
    + intro q. rewrite K2, K1. reflexivity. Qed.

(** the suspended holders lie at binding cells that are none of the running frame *)
Definition Aside (g:TraceSem.ghost) (K:list (Trace.place * nat)) : Prop :=
  forall q k, In (q,k) K -> exists c, q = (vobj c, []) /\ c < nv g /\ ~ In c (objs g) /\ c < rslot g.
Lemma aside_grow : forall g g' K, Away g K -> grow g g' -> Away g' K.
Proof. intros g g' K A (R & N & Ob) q k I. destruct (A _ _ I) as (c & Q & L & No & Nr). exists c. split; [exact Q|]. split; [lia|].
  split; [|rewrite R; exact Nr]. intro J. destruct (Ob _ J) as [J'|J']; [exact (No J')|lia]. Qed.

Lemma objs_gunbind : forall g v os o, vstack g = os ++ [o] -> incl (objs (gunbind g v)) (objs g) /\ rslot (gunbind g v) = rslot g /\ nv (gunbind g v) = nv g.
Proof. intros g v os o Vs. assert (Gu : gunbind g v = gset g (restore (vm g) v o) os).
  { unfold gunbind. rewrite Vs, rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. }
  rewrite Gu. split; [|split; reflexivity]. intros c I. unfold objs in *. cbn [gset vm vstack] in I. rewrite Vs, somes_app.
  apply in_app_or in I as [I|I]; [|apply in_or_app; right; apply in_or_app; left; exact I].
  destruct o as [c0|]; cbn [restore] in I.
  - destruct (in_snd_aset _ _ _ _ I) as [->|J]; [|apply in_or_app; left; exact J].
    apply in_or_app. right. apply in_or_app. right. left. reflexivity.
  - apply in_or_app. left. apply in_map_iff in I as (p & <- & J). apply in_map_iff. exists p. split; [reflexivity|exact (@in_adel_ _ _ _ _ J)]. Qed.

(** one declaration undone *)
Lemma end_step : forall g tr gh e ds d sg e2 s2 O os o K,
  Wc g tr e (ds ++ [d]) sg O -> vstack g = os ++ [o] -> length ds = length os -> kstep d e sg = (Some e2, s2) ->
  Rel tr (vm g) (rslot g) gh e sg -> Kept tr gh K -> Aside g K -> Slots g e -> Bc g tr ->
  dsv d = None -> dso d = None -> NoDup (OriginInvRun.keys (eo e)) ->
  exists g' l, gstep (e,g) d = (e2,g') /\ Wc g' (tr ++ l) e2 ds s2 O /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g') (rslot g') gh e2 s2 /\ Kept (tr ++ l) gh K /\ Aside g' K /\ Slots g' e2 /\ rslot g' = rslot g /\
    eret e2 = eret e /\ NoDup (OriginInvRun.keys (eo e2)) /\ (TY g -> TY g') /\ vstack g' = os.
Proof.
  intros g tr gh e ds d sg e2 s2 O os o K W Vs Len Ks Rl Kp As Rn Cb Sv So No.
  (* what the run does *)
  assert (Ru : e2 = unbind e d /\ sub_heap sg s2 /\ litid s2 = litid sg /\ nid s2 = nid sg /\
               (forall oid, alook (eo e) (dn d) = Some oid -> forall ob, alook (objt s2) oid = Some ob -> alive ob = false)).
  { unfold kstep in Ks. destruct (alook (eo e) (dn d)) as [oid|] eqn:Eo.
    - unfold mbind in Ks. destruct (kill oid sg) as [[[]|] s1] eqn:Kl; [|discriminate Ks]. unfold mret in Ks. injection Ks as <- <-.
      split; [reflexivity|]. unfold kill in Kl. destruct (sub_mod _ _ _ Kl) as (Sb & L & N). { intros ob q x _ A _. discriminate A. }
      split; [exact Sb|]. split; [exact L|]. split; [exact N|]. intros oid0 Q ob Ho. injection Q as <-. unfold modobj in Kl.
      destruct (alook (objt sg) oid) as [ob0|]; [|discriminate Kl]. injection Kl as <-. cbn [objt] in Ho. rewrite alook_aset_, Nat.eqb_refl in Ho.
      injection Ho as <-. reflexivity.
    - unfold mret in Ks. injection Ks as <- <-. split; [reflexivity|]. split; [apply sub_same; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      intros oid Q. discriminate Q. }
  destruct Ru as (Ee & Sb & Li & Ni & Dead).
  (* the Frames step *)
  assert (Mf : mfold kstep (rev [d]) e sg = (Some e2, s2)) by (cbn [rev app mfold]; unfold mbind; rewrite Ks; reflexivity).
  assert (Lb : length ds <= length (vstack g)) by (rewrite Vs, app_length; lia).
  assert (Pre : firstn (length ds) (vstack g) = os) by (rewrite Vs, Len, firstn_app, Nat.sub_diag, firstn_all; cbn; apply app_nil_r).
  destruct (scope_exit [d] ds [o] g tr e sg O e2 s2 W Lb ltac:(rewrite Pre; exact Vs) eq_refl Mf) as (g' & l0 & Fo & W' & _ & _ & _ & _ & Er).
  cbn [rev app fold_left] in Fo. change (gstep (e,g) d = (e2,g')) in Fo.
  (* the events *)
  set (o1 := match alook (eo e) (dn d) with Some oid => [oobj oid] | None => [] end).
  set (o2 := match alook (vm g) (dn d) with Some c => [vobj c] | None => [] end).
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (Gq : g' = gunbind g3 (dn d)).
  { unfold gstep in Fo. cbv zeta in Fo. fold g2 in Fo. fold g3 in Fo. injection Fo as _ <-. reflexivity. }
  assert (V2 : vm g2 = vm g) by (unfold g2; destruct (alook (eo e) (dn d)); reflexivity).
  assert (G3 : g3 = emit g (map EEnd (o1 ++ o2))).
  { unfold g3, o2. rewrite V2. unfold g2, o1. destruct (alook (eo e) (dn d)), (alook (vm g) (dn d)); cbn [app map];
      rewrite ?emit_app; try reflexivity. symmetry. apply emit_none. }
  set (l := map EEnd (o1 ++ o2)) in *.
  assert (B3 : books g3 (tr ++ l)) by (rewrite G3; exact (books_emit g l tr (w_books _ _ _ _ _ _ W))).
  assert (C3 : Bc g3 (tr ++ l)) by (rewrite G3; exact (bc_emit l (w_books _ _ _ _ _ _ W) Cb)).
  assert (Vs3 : vstack g3 = os ++ [o]) by (rewrite G3; exact Vs).
  assert (V3 : vm g3 = vm g /\ rslot g3 = rslot g /\ nv g3 = nv g /\ objs g3 = objs g) by (rewrite G3; repeat split).
  destruct V3 as (V3 & R3 & N3 & O3).
  destruct (@objs_gunbind g3 (dn d) os o Vs3) as (Inc & Rs' & Nv').
  assert (Vm' : vm g' = restore (vm g) (dn d) o).
  { rewrite Gq. unfold gunbind. rewrite Vs3, rev_app_distr. cbn [rev app gset vm]. rewrite V3. reflexivity. }
  assert (Ev' : evs g' = evs g3 /\ bks g' = bks g3).
  { rewrite Gq. unfold gunbind. destruct (rev (vstack g3)); split; reflexivity. }
  destruct Ev' as (Ev' & Bk').
  assert (Tr' : tr ++ l0 = tr ++ l).
  { pose proof (proj1 (w_books _ _ _ _ _ _ W')) as A. rewrite Ev' in A. rewrite (proj1 B3) in A. exact (eq_sym A). }
  rewrite Tr' in W'.
  exists g', l. split; [exact Fo|]. split; [exact W'|]. split; [unfold Bc; rewrite Bk'; exact C3|].
  (* the relation: the name goes, the memory under what ended is wiped, the frame has its former names *)
  assert (Nd : NoDup (OriginInvRun.keys (ev e))) by exact (w_ev _ _ _ _ _ _ W).
  assert (Ev2 : forall u, alook (ev e2) u = if Nat.eqb (dn d) u then None else alook (ev e) u).
  { intro u. rewrite Ee. unfold unbind. cbn [ev]. rewrite Sv. cbn [restore]. apply alook_adel. exact Nd. }
  assert (Er2 : eret e2 = eret e) by (rewrite Ee; reflexivity).
  set (eh := mkEnv7 (adel (ev e) (dn d)) (eo e) (decl e) (ewhy e) (eti e) (ert e)).
  assert (R1 : Rel tr (vm g) (rslot g) gh eh sg).
  { apply (@rel_rebind tr (vm g) (vm g) (rslot g) gh gh e eh sg sg (dn d) Rl); try reflexivity.
    - cbn [eh ev]. rewrite alook_adel by exact Nd. rewrite Nat.eqb_refl. reflexivity.
    - intros u N. cbn [eh ev]. rewrite alook_adel by exact Nd. destruct (Nat.eqb_spec (dn d) u); [congruence|reflexivity].
    - apply sub_same. reflexivity.
    - intros u oid Hu. left. exact Hu. }
  assert (R2 : Rel tr (vm g) (rslot g) gh eh s2) by (exact (rel_heap Sb Li ltac:(lia) R1)).
  destruct (ends_ev (o1 ++ o2) (rl_tab Rl)) as (Tb2 & Mem & Mk). fold l in Tb2, Mem, Mk.
  assert (In1 : forall z, In z (o1 ++ o2) -> (exists oid, alook (eo e) (dn d) = Some oid /\ z = oobj oid) \/ (exists c, alook (vm g) (dn d) = Some c /\ z = vobj c)).
  { intros z I. apply in_app_or in I as [I|I].
    - unfold o1 in I. destruct (alook (eo e) (dn d)) as [oid|]; [|destruct I]. destruct I as [<-|[]]. left. eauto.
    - unfold o2 in I. destruct (alook (vm g) (dn d)) as [c|]; [|destruct I]. destruct I as [<-|[]]. right. eauto. }
  assert (Cell : forall c, (forall c0, alook (vm g) (dn d) = Some c0 -> c <> c0) -> look (tmem (tr ++ l)) (vobj c, []) = look (tmem tr) (vobj c, [])).
  { intros c N. apply Mem. intro I. cbn [fst] in I. destruct (In1 _ I) as [(oid & _ & Q)|(c0 & Q & Q2)].
    - unfold oobj, vobj in Q. lia.
    - apply (N c0 Q). unfold vobj in Q2. lia. }
  assert (InV : forall c0, alook (vm g) (dn d) = Some c0 -> In c0 (objs g)).
  { intros c0 Q. unfold objs. apply in_or_app. left. apply alook_some_in in Q. apply in_map_iff. exists (dn d, c0). auto. }
  destruct (@rel_keep l tr (vm g) (rslot g) gh eh s2 K R2 Kp Tb2) as [R4 K4].
  { intros u c x y Hu M Vc. apply Cell. intros c0 Q ->. cbn [eh ev] in Hu. rewrite alook_adel in Hu by exact Nd.
    destruct (Nat.eqb_spec (dn d) u) as [|N]; [discriminate Hu|]. apply N.
    pose proof (w_objs _ _ _ _ _ _ W) as No_. apply nodup_app_l in No_ as (Ns & _ & _).
    exact (snd_inj (vm g) (dn d) u c0 (w_vm _ _ _ _ _ _ W) Ns Q Vc). }
  { intros o0 ob q x y Ho Al _ _. apply Mem. intro I. cbn [fst] in I. destruct (In1 _ I) as [(oid & Q & Q2)|(c0 & _ & Q2)].
    - assert (o0 = oid) by (unfold oobj in Q2; lia). subst o0. rewrite (Dead _ Q _ Ho) in Al. discriminate Al.
    - unfold oobj, vobj in Q2. lia. }
  { intros xs i x y Ex Hn _. apply Cell. intros c0 Q E. destruct Rn as (_ & Hs & Ln). apply (Hs (rslot g + i)).
    - specialize (Ln _ Ex). assert (i < length xs) by (apply nth_error_Some; congruence). lia.
    - rewrite E. exact (InV _ Q). }
  { intros q k I. destruct (As _ _ I) as (c & -> & _ & Nc & _). apply Cell. intros c0 Q ->. exact (Nc (InV _ Q)). }
  { exact Mk. }
  assert (R5 : Rel (tr ++ l) (restore (vm g) (dn d) o) (rslot g) gh e2 s2).
  { apply (@rel_rebind (tr ++ l) (vm g) (restore (vm g) (dn d) o) (rslot g) gh gh eh e2 s2 s2 (dn d) R4); try reflexivity.
    - rewrite Ev2, Nat.eqb_refl. reflexivity.
    - intros u N. rewrite Ev2. cbn [eh ev]. rewrite alook_adel by exact Nd. reflexivity.
    - intros u N. destruct o as [c|]; cbn [restore].
      + rewrite alook_aset_. destruct (Nat.eqb_spec (dn d) u); [congruence|reflexivity].
      + rewrite alook_adel by exact (w_vm _ _ _ _ _ _ W). destruct (Nat.eqb_spec (dn d) u); [congruence|reflexivity].
    - exact Er2.
    - apply sub_same. reflexivity.
    - intros u oid Hu. left. rewrite Ee in Hu. unfold unbind in Hu. cbn [eo] in Hu. rewrite So in Hu. cbn [restore] in Hu. exact (@in_adel_ _ _ _ _ Hu). }
  rewrite Vm'. replace (rslot g') with (rslot g) by (rewrite Gq, Rs', R3; reflexivity).
  split; [exact R5|]. split; [exact K4|]. split.
  { intros q k I. destruct (As _ _ I) as (c & Q & L & Nc & Nr). exists c. split; [exact Q|]. rewrite Gq. split; [rewrite Nv', N3; exact L|].
    split; [intro J; apply Nc; rewrite <- O3; exact (Inc _ J)|rewrite Rs', R3; exact Nr]. }
  split.
  { destruct Rn as (Lt & Hs & Ln).
    assert (Ne2 : RunWalk.nres e2 = RunWalk.nres e) by (rewrite Ee; reflexivity).
    assert (Rg' : rslot g' = rslot g) by (rewrite Gq, Rs', R3; reflexivity).
    assert (Nv2 : nv g' = nv g) by (rewrite Gq, Nv', N3; reflexivity).
    split; [rewrite Ne2, Rg', Nv2; exact Lt|]. split; [|rewrite Ne2, Er2; exact Ln].
    intros c Hc J. rewrite Ne2, Rg' in Hc. apply (Hs c Hc). rewrite Gq in J. rewrite <- O3. exact (Inc _ J). }
  split; [reflexivity|]. split; [exact Er2|]. split.
  { rewrite Ee. unfold unbind. cbn [eo]. rewrite So. cbn [restore]. exact (@OriginInvPlaces.nodup_adel nat (eo e) (dn d) No). }
  split; [|rewrite Gq; unfold gunbind; rewrite Vs3, rev_app_distr; cbn [rev app gset vstack]; apply rev_involutive].
  intro T. rewrite Gq. apply ty_gunbind. rewrite G3. apply ty_emit; [exact T|]. intros e0 I. apply in_map_iff in I as (z & <- & _). reflexivity. Qed.

Lemma ends_all : forall ents base pre os g tr gh e sg O ef sf K,
  Wc g tr e (base ++ ents) sg O -> vstack g = pre ++ os -> length pre = length base -> length os = length ents ->
  mfold kstep (rev ents) e sg = (Some ef, sf) -> Rel tr (vm g) (rslot g) gh e sg -> Kept tr gh K -> Aside g K -> Slots g e -> Bc g tr ->
  (forall d, In d ents -> dsv d = None /\ dso d = None) -> NoDup (OriginInvRun.keys (eo e)) ->
  exists g' l, fold_left gstep (rev ents) (e,g) = (ef,g') /\ books g' (tr ++ l) /\ Bc g' (tr ++ l) /\
    Rel (tr ++ l) (vm g') (rslot g') gh ef sf /\ Kept (tr ++ l) gh K /\ rslot g' = rslot g /\ eret ef = eret e /\ (TY g -> TY g').
Proof.
  induction ents as [|d es IH] using rev_ind; intros base pre os g tr gh e sg O ef sf K W Vs Lp Lo M Rl Kp As Rn Cb Hid No.
  - cbn [rev mfold] in M. unfold mret in M. injection M as <- <-. exists g, []. rewrite app_nil_r. cbn [rev fold_left].
    split; [reflexivity|]. split; [exact (w_books _ _ _ _ _ _ W)|]. split; [exact Cb|]. split; [exact Rl|]. split; [exact Kp|]. auto.
  - rewrite rev_app_distr in M |- *. cbn [rev app] in M |- *. rewrite app_length in Lo. cbn in Lo.
    assert (exists os' o, os = os' ++ [o]) as (os'&o&->).
    { destruct os as [|a os] using rev_ind; [cbn in Lo; lia|]. eauto. }
    rewrite app_length in Lo. cbn in Lo. assert (Lo' : length os' = length es) by lia.
    cbn [mfold] in M. unfold mbind in M. destruct (kstep d e sg) as [[e2|] s2] eqn:Ks; [|discriminate M].
    rewrite app_assoc in W. rewrite app_assoc in Vs.
    destruct (Hid d) as (Sv & So). { apply in_or_app. right. left. reflexivity. }
    destruct (@end_step g tr gh e (base ++ es) d sg e2 s2 O (pre ++ os') o K W Vs ltac:(rewrite !app_length; lia) Ks Rl Kp As Rn Cb Sv So No)
      as (g1 & l1 & Gs & W1 & C1 & R1 & K1 & A1 & N1 & Rs1 & Er1 & No1 & T1 & V1).
    cbn [fold_left]. rewrite Gs.
    destruct (IH base pre os' g1 (tr ++ l1) gh e2 s2 O ef sf K W1 V1 Lp Lo' M R1 K1 A1 N1 C1) as (g' & l2 & Fo & B2 & C2 & R2 & K2 & Rs2 & Er2 & T2).
    { intros d0 I0. apply Hid. apply in_or_app. left. exact I0. } { exact No1. }
    exists g', (l1 ++ l2). rewrite app_assoc. split; [exact Fo|]. split; [exact B2|]. split; [exact C2|]. split; [exact R2|]. split; [exact K2|].
    split; [congruence|]. split; [congruence|]. auto. Qed.

(** the end of a scope, after the statements of its body *)
Lemma scope_sim : forall g g1 tr gh e e1 sg1 ents olds O K Pm D e2 sg2,
  Wr g1 tr e1 sg1 O -> Ext g e g1 e1 ents olds -> grow g g1 ->
  OriginInvRun.Sc Pm e -> OriginInvRun.after Pm D e e1 -> kill_decl e1 (length (decl e)) sg1 = (Some e2, sg2) ->
  Rel tr (vm g1) (rslot g1) gh e1 sg1 -> Kept tr gh K -> Away g K -> Bc g1 tr -> TY g1 ->
  let g' := snapshot e2 sg2 (gkill e1 (length (decl e)) g1) in
  exists l, rev (evs g') = tr ++ l /\ Bc g' (tr ++ l) /\ Rel (tr ++ l) (vm g') (rslot g') gh e2 sg2 /\ Kept (tr ++ l) gh K /\ TY g'.
Proof.
  intros g g1 tr gh e e1 sg1 ents olds O K Pm D e2 sg2 [W1 S1] [Dq Vq Lc Vm] Gr Sc Af Kl Rl Kp Aw Cb Ty g'.
  assert (Sk : skipn (length (decl e)) (decl e1) = ents). { rewrite Dq, skipn_app, Nat.sub_diag, skipn_all. reflexivity. }
  pose proof Kl as Kl0. rewrite kill_decl_eq, Sk in Kl. destruct (mfold kstep (rev ents) e1 sg1) as [[ef|] sf] eqn:M; [|discriminate Kl]. injection Kl as <- <-.
  unfold Wk in W1. rewrite Dq in W1.
  assert (Ld : length (decl e) = length (vstack g)).
  { pose proof (w_al _ _ _ _ _ _ W1) as A. apply Forall2_length in A. rewrite Vq, !app_length in A. lia. }
  destruct Af as (S_ & _).
  assert (Hid : forall d, In d ents -> dsv d = None /\ dso d = None).
  { intros d I. apply (OriginInvRun.sc_hid S_). rewrite Dq. apply in_or_app. right. exact I. }
  assert (As : Aside g1 K).
  { intros q k I. destruct (aside_grow Aw Gr q k I) as (c & Q & L & No & Nr). exists c. auto. }
  assert (Rn1 : LockstepBase.Slots g1 e1).
  { split; [exact (rs_lt _ _ _ S1)|]. split; [exact (rs_objs _ _ _ S1)|]. intros ys Ey. exact (proj2 (rs_live _ _ _ S1 _ Ey)). }
  destruct (@ends_all ents (decl e) (vstack g) olds g1 tr gh e1 sg1 (hret e1 g1 ++ O) ef sf K W1 Vq (eq_sym Ld) (eq_sym Lc) M Rl Kp As Rn1 Cb Hid
              (OriginInvRun.sc_eo S_)) as (g2 & l & Fo & B2 & C2 & R2 & K2 & Rs2 & Er2 & T2).
  assert (Gk : gkill e1 (length (decl e)) g1 = g2). { rewrite gkill_eq, Sk, Fo. reflexivity. }
  exists l. unfold g'. rewrite Gk. split; [exact (proj1 B2)|]. split; [exact C2|].
  change (vm (snapshot _ sf g2)) with (vm g2). change (rslot (snapshot _ sf g2)) with (rslot g2). split; [|split; [exact K2|]].
  2:{ apply (ty_evs g2 (snapshot _ sf g2) eq_refl eq_refl eq_refl eq_refl eq_refl). exact (T2 Ty). }
  set (ee := mkEnv7 (ev ef) (eo ef) (firstn (length (decl e)) (decl ef)) (ewhy ef) (eti ef) (ert ef)).
  destruct R2 as [Tb Rv Rc [Ot Oc Ol Oe] Rr]. constructor; [exact Tb|exact Rv|exact Rc|constructor; assumption|exact Rr]. Qed.

(* ====================== lists ====================== *)
Definition igo (P:prog) (chk:nat -> node -> env -> Sem.st -> OriginGhost.ghost -> nat) (f fr:nat) (R:node) (dep:nat) (x_:unit) :=
  fix go (l:list stmt) (base cn:nat) (J:OriginGhost.ist) {struct l} : OriginGhost.ist :=
    match l with
    | [] => J
    | x::r => let J' := OriginGhost.iexec P chk f fr base cn R dep x J in
        if negb (OriginGhost.iok J') then J' else if retstop x (OriginGhost.ie J') then J' else go r (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) J'
    end.

Definition LL (P:prog) (f:nat) (l:list stmt) : Prop :=
  forall Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O H K gh bad n,
    f <= dep -> tgo P f l e g sg = ((r,sg'),g') -> Forall (body_ok P I rt) l -> TyE Ot I rt e -> TyH Ot sg -> disj I ->
    Wr g tr e sg O -> Frc I e g -> Alv tr sg e H -> TY g -> Bc g tr ->
    OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (flat_map Resolve.dnums l) -> NoDup (flat_map Resolve.dnums l) ->
    grel tr g gh e sg -> Kept tr gh K -> Away g K -> passes chk ->
    let J := igo P chk f fr R dep tt l base cn (OriginGhost.mkI e sg gh bad true n) in
    (OriginGhost.ibad J = bad /\
    match r with
    | Some e' => OriginGhost.is_ J = sg' /\ OriginGhost.ie J = e' /\ OriginGhost.iok J = true /\ grel (rev (evs g')) g' (OriginGhost.ig J) e' sg' /\ Kept (rev (evs g')) (OriginGhost.ig J) K
                 /\ Bc g' (rev (evs g')) /\ OriginInvRun.after Pm (flat_map Resolve.dnums l) e e'
    | None => OriginGhost.iok J = false
    end) /\
    (forall p Ks, GhostNodes.NA g g' (RecordRun.ulist P f fr dep Ks R l p base cn e g sg) gh (OriginGhost.ig J) (match r with Some _ => true | None => false end)).

Lemma sc_ahead_step : forall Pm D D' e e1, OriginInvRun.after Pm D e e1 -> OriginInvRun.ahead Pm e D' -> (forall v, In v D' -> ~ In v D) ->
  OriginInvRun.ahead Pm e1 D'.
Proof. intros Pm D D' e e1 (_ & l & Dq & Il) A N v I. destruct (A v I) as [A1 A2]. split; [|exact A2].
  unfold OriginInvRun.dns. rewrite Dq, map_app. intro J. apply in_app_or in J as [J|J]; [exact (A1 J)|]. exact (N v I (Il _ J)). Qed.
Lemma after_trans : forall Pm D1 D2 e e1 e2, OriginInvRun.after Pm D1 e e1 -> OriginInvRun.after Pm D2 e1 e2 -> OriginInvRun.after Pm (D1 ++ D2) e e2.
Proof. intros Pm D1 D2 e e1 e2 (_ & l1 & Q1 & I1) (S2 & l2 & Q2 & I2). split; [exact S2|]. exists (l1 ++ l2).
  split; [rewrite Q2, Q1, app_assoc; reflexivity|]. rewrite map_app. intros v J. apply in_or_app. apply in_app_or in J as [J|J]; [left; auto|right; auto]. Qed.
Lemma after_incl : forall Pm D D' e e1, OriginInvRun.after Pm D e e1 -> incl D D' -> OriginInvRun.after Pm D' e e1.
Proof. intros Pm D D' e e1 (S & l & Q & I) J. split; [exact S|]. exists l. split; [exact Q|exact (incl_tran I J)]. Qed.

Lemma nodup_disj : forall (a b:list nat) x, NoDup (a ++ b) -> In x a -> ~ In x b.
Proof. intros a b x N I J. destruct (nodup_app_l _ _ N) as (_ & _ & D). exact (D _ I J). Qed.
Lemma ls_list : forall P, prog_ok P -> facts P -> forall f, (forall x, LS P f x) -> forall l, LL P f l.
Proof. intros P Po Fx f IH. induction l as [|x l IHl];
  intros Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Fa E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa J.
  - cbn [tgo] in Tx. injection Tx as <- <- <-. unfold J. cbn [igo OriginGhost.is_ OriginGhost.ie OriginGhost.iok OriginGhost.ig OriginGhost.ibad].
    split; [|intros p Ks; exact (GhostNodes.na_nil g g gh eq_refl)].
    rewrite (wr_trace _ _ _ _ _ Wr0). split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Rl|]. split; [exact Kp|].
    split; [exact Cb|]. apply OriginInvRun.after_refl. exact Sc.
  - inversion Fa as [|? ? Bx Fl]; subst. cbn [tgo] in Tx. pose proof (texec_exec P f x e g sg) as Ex.
    cbn [flat_map] in Ah, Nd |- *.
    assert (Ah1 : OriginInvRun.ahead Pm e (Resolve.dnums x)) by (intros v Iv; apply Ah, in_or_app; left; exact Iv).
    assert (Nd1 : NoDup (Resolve.dnums x)) by exact (NoDup_app_remove_r _ _ Nd).
    destruct (texec P f x e g sg) as [[r1 s1] g1] eqn:T1. cbn [fst] in Ex.
    pose proof (IH x Pm chk fr base cn R dep Ot I rt e g sg r1 s1 g1 tr O Hh K gh bad n Fd T1 Bx E Hp Dj Wr0 F Av Ty Cb Sc Ah1 Nd1 Rl Kp Aw Pa) as S1.
    cbv zeta in S1. destruct S1 as [S1 NS1].
    pose proof (fun p Ks => @GhostNodes.ulist_cons _ P f fr dep Ks R x l p base cn e g sg r1 s1 g1 T1) as Uc.
    destruct (@walk2 _ P Po Fx f x Ot I rt e g sg r1 s1 g1 tr O Hh T1 Bx E Hp Dj Wr0 F Av) as [[_ Ty1] [P1 Av1]].
    unfold J. cbn [igo]. set (J1 := OriginGhost.iexec P chk f fr base cn R dep x (OriginGhost.mkI e sg gh bad true n)) in *.
    destruct r1 as [e1|].
    2:{ injection Tx as <- <- <-. destruct S1 as [A B]. rewrite B. cbn [negb]. split; [split; [exact A|exact B]|].
        intros p Ks. rewrite Uc; cbv iota; rewrite app_nil_r. apply NS1. }
    destruct S1 as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7). rewrite A3. cbn [negb]. rewrite A2.
    destruct (retstop x e1) eqn:Rs_.
    { injection Tx as <- <-  <-. split; [|intros p Ks; rewrite Uc; cbv iota; try rewrite Rs_; rewrite app_nil_r; apply NS1]. split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
      split; [exact A6|]. apply (after_incl A7). apply incl_appl, incl_refl. }
    destruct (P1 e1 eq_refl) as (tr1 & a & oa & W1 & X1 & Gr1 & F1). symmetry in Ex. cbn [DA] in Av1. rewrite (wr_trace _ _ _ _ _ W1) in Av1.
    destruct (@kinds_exec _ P Po f x Ot I rt e sg e1 s1 Bx E Hp Ex) as (O1 & _ & E1 & Hp1).
    rewrite (wr_trace _ _ _ _ _ W1) in A4, A5, A6.
    assert (Ah2 : OriginInvRun.ahead Pm e1 (flat_map Resolve.dnums l)).
    { apply (@sc_ahead_step Pm (Resolve.dnums x) _ e e1 A7); [intros v Iv; apply Ah, in_or_app; right; exact Iv|].
      intros v Iv Iv'. exact (@nodup_disj _ _ v Nd Iv' Iv). }
    assert (J1q : J1 = OriginGhost.mkI e1 s1 (OriginGhost.ig J1) (OriginGhost.ibad J1) true (OriginGhost.isteps J1)).
    { destruct J1. cbn in A1, A2, A3. subst. reflexivity. }
    rewrite J1q.
    destruct (IHl Pm chk fr (base + TokenGhost.nframes P dep x) (cn + TokenGhost.ncalls P x) R dep O1 I rt e1 g1 s1 r sg' g' (tr ++ tr1) O Hh K
                (OriginGhost.ig J1) (OriginGhost.ibad J1) (OriginGhost.isteps J1) Fd Tx Fl E1 Hp1 Dj W1 F1 Av1 (Ty1 Ty) A6 (proj1 A7) Ah2
                (NoDup_app_remove_l _ _ Nd) A4 A5 (aside_grow Aw Gr1) Pa) as [[B1_ B2] NL].
    split.
    2:{ intros p Ks. rewrite Uc; cbv iota; try rewrite Rs_. exact (GhostNodes.na_comp (NS1 p Ks) (NL _ Ks)). }
    split; [rewrite B1_; exact A0|]. destruct r as [e'|]; [|exact B2]. destruct B2 as (C0 & C1 & C2 & C3 & C4 & C5 & C6).
    split; [exact C0|]. split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. exact (after_trans A7 C6). Qed.

(* ====================== the end of a scope, in lockstep ====================== *)
Lemma scope_lock : forall P, prog_ok P -> facts P -> forall f l, (forall x, LS P f x) ->
  forall Pm chk fr base cn R dep Ot I rt e g sg0 r1 s1 g1 tr O Hh K gh bad n D r sg' g',
  f <= dep -> tgo P f l e g sg0 = ((r1,s1),g1) -> Forall (body_ok P I rt) l -> TyE Ot I rt e -> TyH Ot sg0 -> disj I ->
  Wr g tr e sg0 O -> Frc I e g -> Alv tr sg0 e Hh -> TY g -> Bc g tr ->
  OriginInvRun.Sc Pm e -> OriginInvRun.ahead Pm e (flat_map Resolve.dnums l) -> NoDup (flat_map Resolve.dnums l) -> incl (flat_map Resolve.dnums l) D ->
  grel tr g gh e sg0 -> Kept tr gh K -> Away g K -> passes chk ->
  match r1 with
  | Some e1 => let r0 := kill_decl e1 (length (decl e)) s1 in
       (r0, match r0 with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end)
  | None => ((None, s1), g1) end = ((r,sg'),g') ->
  let J := OriginGhost.ikill (igo P chk f fr R dep tt l base cn (OriginGhost.mkI e sg0 gh bad true n)) (length (decl e)) in
  (OriginGhost.ibad J = bad /\
  match r with
  | Some e' => OriginGhost.is_ J = sg' /\ OriginGhost.ie J = e' /\ OriginGhost.iok J = true /\ grel (rev (evs g')) g' (OriginGhost.ig J) e' sg' /\ Kept (rev (evs g')) (OriginGhost.ig J) K
               /\ Bc g' (rev (evs g')) /\ OriginInvRun.after Pm D e e'
  | None => OriginGhost.iok J = false
  end) /\
  (forall p Ks, GhostNodes.NA g g' (RecordRun.ulist P f fr dep Ks R l p base cn e g sg0) gh (OriginGhost.ig J) (match r with Some _ => true | None => false end)).
Proof.
  intros P Po Fx f l IH Pm chk fr base cn R dep Ot I rt e g sg0 r1 s1 g1 tr O Hh K gh bad n D r sg' g'
         Fd T Fa E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Inc Rl Kp Aw Pa Q J.
  pose proof (@ls_list P Po Fx f IH l Pm chk fr base cn R dep Ot I rt e g sg0 r1 s1 g1 tr O Hh K gh bad n Fd T Fa E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa) as S1.
  cbv zeta in S1. set (J1 := igo P chk f fr R dep tt l base cn (OriginGhost.mkI e sg0 gh bad true n)) in *. destruct S1 as [S1 NS1].
  destruct (@walk_list _ P Po f (@walk2 _ P Po Fx f) l Ot I rt e g sg0 r1 s1 g1 tr O Hh T Fa E Hp Dj Wr0 F Av) as [[_ Ty1] [P1 Av1]].
  unfold J, OriginGhost.ikill. destruct r1 as [e1|].
  2:{ injection Q as <- <- <-. destruct S1 as [A B]. rewrite B. split; [split; [exact A|exact B]|exact NS1]. }
  destruct S1 as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7). rewrite A3, A2, A1. cbv zeta in Q.
  destruct (P1 e1 eq_refl) as (tr1 & a & oa & W1 & X1 & Gr1 & F1). rewrite (wr_trace _ _ _ _ _ W1) in A4, A5, A6.
  destruct (kill_decl e1 (length (decl e)) s1) as [[e2|] s2] eqn:Kl; injection Q as <- <- <-.
  2:{ cbn [OriginGhost.iok OriginGhost.ibad OriginGhost.ig]. split; [split; [exact A0|reflexivity]|].
      intros p Ks. apply GhostNodes.na_weak. eapply GhostNodes.na_app_quiet; [exact (NS1 p Ks)|apply RecordRun.qt_gkill|reflexivity]. }
  cbn [OriginGhost.iput OriginGhost.is_ OriginGhost.ie OriginGhost.iok OriginGhost.ig OriginGhost.ibad]. split.
  2:{ intros p Ks. eapply GhostNodes.na_app_quiet; [exact (NS1 p Ks)|eapply RecordRun.qt_trans; [apply RecordRun.qt_gkill|apply RecordRun.qt_snap]|reflexivity]. }
  split; [exact A0|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact A3|].
  destruct (@scope_sim g g1 (tr ++ tr1) (OriginGhost.ig J1) e e1 s1 a oa O K Pm (flat_map Resolve.dnums l) e2 s2 W1 X1 Gr1 Sc A7 Kl A4 A5 Aw A6 (Ty1 Ty))
    as (l2 & Ev & C & Rl2 & Kp2 & _).
  rewrite Ev. split; [exact Rl2|]. split; [exact Kp2|]. split; [exact C|].
  destruct (@OriginInvRun.end_scope Pm (flat_map Resolve.dnums l) e e1 (length (decl e)) s1 e2 s2 Sc A7 eq_refl Kl) as [Sc2 Dq].
  split; [exact Sc2|]. exists []. rewrite app_nil_r. split; [exact Dq|intros v []]. Qed.

Theorem ls_blk : forall P, prog_ok P -> facts P -> forall f, (forall x, LS P f x) -> forall b, LS P (S f) (SBlk b).
Proof.
  intros P Po Fx f IH b Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa J.
  pose proof (body_ok_blk Bo) as Fb. cbn [texec] in Tx. fold (tgo P f) in Tx.
  cbn [Resolve.dnums] in Ah, Nd |- *. rewrite !RunKinds.dnums_go in Ah, Nd |- *.
  unfold J. change (OriginGhost.iexec P chk (S f) fr base cn R dep (SBlk b) (OriginGhost.mkI e sg gh bad true n))
    with (OriginGhost.ikill (igo P chk f fr R dep tt b base cn (OriginGhost.mkI e sg gh bad true n)) (length (decl e))).
  destruct (tgo P f b e g sg) as [[r1 s1] g1] eqn:T.
  destruct (@scope_lock P Po Fx f b IH Pm chk fr base cn R dep Ot I rt e g sg r1 s1 g1 tr O Hh K gh bad n (flat_map Resolve.dnums b) r sg' g'
           ltac:(lia) T Fb E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd (incl_refl _) Rl Kp Aw Pa) as [Aa NS].
  { destruct r1; exact Tx. }
  split; [exact Aa|]. intros p Ks. rewrite (@RecordRun.usigs_blk _ P). apply NS. Qed.

(* ====================== if, loop ====================== *)
Lemma choose_two : forall s o s0, choose 2 s = (o,s0) -> exists c, o = Some c /\ objt s0 = objt s /\ litid s0 = litid s /\ nid s0 = nid s /\ hsame s s0 /\ Rl s s0.
Proof. intros s o s0 Q. assert (R : Rl s s0) by (unfold choose in Q; destruct (Sem.ch s); injection Q as _ <-; apply Rl_same; reflexivity).
  destruct (choose_same _ _ _ _ Q) as [M K].
  assert (E : exists c, o = Some c) by (unfold choose in Q; destruct (Sem.ch s); injection Q as <- _; eauto).
  destruct E as (c & E). exists c. pose proof K as (_ & N & _ & L & _). auto 8. Qed.

Theorem ls_if : forall P, prog_ok P -> facts P -> forall f, (forall x, LS P f x) -> forall a b, LS P (S f) (SIf a b).
Proof.
  intros P Po Fx f IH a b Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl0 Kp Aw Pa J.
  destruct (body_ok_if Bo) as (Fa & Fb). cbn [texec] in Tx. fold (tgo P f) in Tx.
  cbn [Resolve.dnums] in Ah, Nd |- *. rewrite !RunKinds.dnums_go in Ah, Nd |- *.
  destruct (choose 2 sg) as [o sg0] eqn:Ch. destruct (choose_two _ Ch) as (c & -> & M0 & Ml & Mn & K0 & Rc).
  pose proof (wr_heap _ _ _ _ _ _ M0 Wr0) as W0. pose proof (TyH_hsame K0 Hp) as Hp0.
  assert (Av0 : Alv tr sg0 e Hh).
  { destruct Av as [A N]. pose proof (al_Rl _ [] _ _ _ A Rc) as A0. rewrite app_nil_r in A0. split; [exact A0|exact N]. }
  assert (Rl1 : grel tr g gh e sg0) by exact (@rel_state tr (vm g) (rslot g) gh e sg sg0 M0 Ml Mn Rl0).
  unfold J.
  set (tf := fix tf (l:list stmt) : nat := match l with [] => 0 | y::r0 => TokenGhost.nframes P dep y + tf r0 end).
  set (tc := fix tc (l:list stmt) : nat := match l with [] => 0 | y::r0 => TokenGhost.ncalls P y + tc r0 end).
  change (OriginGhost.iexec P chk (S f) fr base cn R dep (SIf a b) (OriginGhost.mkI e sg gh bad true n)) with
    (let '(c0, J0) := OriginGhost.ichoose (OriginGhost.mkI e sg gh bad true n) 2 in
     OriginGhost.ikill (if Nat.eqb c0 0 then igo P chk f fr R dep tt a base cn J0 else igo P chk f fr R dep tt b (base + tf a) (cn + tc a) J0) (length (decl e))).
  unfold OriginGhost.ichoose, OriginGhost.iput. cbn [OriginGhost.is_ OriginGhost.ie OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps]. rewrite Ch.
  assert (Br : forall l base0 cn0, Forall (body_ok P I rt) l -> OriginInvRun.ahead Pm e (flat_map Resolve.dnums l) -> NoDup (flat_map Resolve.dnums l) ->
     incl (flat_map Resolve.dnums l) (flat_map Resolve.dnums a ++ flat_map Resolve.dnums b) ->
     forall r1 s1 g1, tgo P f l e g sg0 = ((r1,s1),g1) ->
     match r1 with
     | Some e1 => let r0 := kill_decl e1 (length (decl e)) s1 in
          (r0, match r0 with (Some e2, sg2) => snapshot e2 sg2 (gkill e1 (length (decl e)) g1) | _ => gkill e1 (length (decl e)) g1 end)
     | None => ((None, s1), g1) end = ((r,sg'),g') ->
     let J := OriginGhost.ikill (igo P chk f fr R dep tt l base0 cn0 (OriginGhost.mkI e sg0 gh bad true n)) (length (decl e)) in
     (OriginGhost.ibad J = bad /\
     match r with
     | Some e' => OriginGhost.is_ J = sg' /\ OriginGhost.ie J = e' /\ OriginGhost.iok J = true /\ grel (rev (evs g')) g' (OriginGhost.ig J) e' sg' /\ Kept (rev (evs g')) (OriginGhost.ig J) K
                  /\ Bc g' (rev (evs g')) /\ OriginInvRun.after Pm (flat_map Resolve.dnums a ++ flat_map Resolve.dnums b) e e'
     | None => OriginGhost.iok J = false
     end) /\
     (forall p Ks, GhostNodes.NA g g' (RecordRun.ulist P f fr dep Ks R l p base0 cn0 e g sg0) gh (OriginGhost.ig J) (match r with Some _ => true | None => false end))).
  { intros l base0 cn0 Fl Ahl Ndl Inc r1 s1 g1 T Q.
    exact (@scope_lock P Po Fx f l IH Pm chk fr base0 cn0 R dep Ot I rt e g sg0 r1 s1 g1 tr O Hh K gh bad n _ r sg' g'
             ltac:(lia) T Fl E Hp0 Dj W0 F Av0 Ty Cb Sc Ahl Ndl Inc Rl1 Kp Aw Pa Q). }
  assert (Aha : OriginInvRun.ahead Pm e (flat_map Resolve.dnums a)) by (intros v Iv; apply Ah, in_or_app; left; exact Iv).
  assert (Ahb : OriginInvRun.ahead Pm e (flat_map Resolve.dnums b)) by (intros v Iv; apply Ah, in_or_app; right; exact Iv).
  assert (Tfl : tf a = LoggedRun.fl_ P dep a).
  { unfold tf. clear. induction a as [|y r0 IHa]; [reflexivity|]. change (LoggedRun.fl_ P dep (y :: r0)) with (TokenGhost.nframes P dep y + LoggedRun.fl_ P dep r0). rewrite <- IHa. reflexivity. }
  assert (Tcl : tc a = list_sum (map (TokenGhost.ncalls P) a)).
  { unfold tc. clear. induction a as [|y r0 IHa]; [reflexivity|]. change (list_sum (map (TokenGhost.ncalls P) (y :: r0))) with (TokenGhost.ncalls P y + list_sum (map (TokenGhost.ncalls P) r0)). rewrite <- IHa. reflexivity. }
  destruct (Nat.eqb c 0) eqn:C0.
  - destruct (tgo P f a e g sg0) as [[r1 s1] g1] eqn:T.
    destruct (Br a base cn Fa Aha (NoDup_app_remove_r _ _ Nd) (incl_appl _ (incl_refl _)) r1 s1 g1 T) as [Aa NS]. { destruct r1; exact Tx. }
    split; [exact Aa|]. intros p Ks. rewrite (@GhostNodes.usigs_if _ P f p fr base cn dep Ks R a b e g sg c sg0 Ch), C0. apply NS.
  - destruct (tgo P f b e g sg0) as [[r1 s1] g1] eqn:T.
    destruct (Br b (base + tf a) (cn + tc a) Fb Ahb (NoDup_app_remove_l _ _ Nd) (incl_appr _ (incl_refl _)) r1 s1 g1 T) as [Aa NS]. { destruct r1; exact Tx. }
    split; [exact Aa|]. intros p Ks. rewrite (@GhostNodes.usigs_if _ P f p fr base cn dep Ks R a b e g sg c sg0 Ch), C0, <- Tfl, <- Tcl. apply NS. Qed.

(** a block ends with the declarations it began with *)
Lemma kstep_decl : forall es e s e' s', mfold kstep es e s = (Some e', s') -> decl e' = decl e.
Proof. induction es as [|d es IH]; intros e s e' s' H; cbn [mfold] in H; [unfold mret in H; injection H as <- _; reflexivity|].
  unfold mbind in H. destruct (kstep d e s) as [[e1|] s1] eqn:Ks; [|discriminate H]. rewrite (IH _ _ _ _ H).
  unfold kstep in Ks. destruct (alook (eo e) (dn d)).
  - unfold mbind in Ks. destruct (kill n s) as [[u|] s2]; [|discriminate Ks]. unfold mret in Ks. injection Ks as <- _. reflexivity.
  - unfold mret in Ks. injection Ks as <- _. reflexivity. Qed.

Lemma blk_decl : forall P, prog_ok P -> facts P -> forall f b Ot I rt e g sg e1 s1 g1 tr O Hh,
  texec P f (SBlk b) e g sg = ((Some e1,s1),g1) -> body_ok P I rt (SBlk b) -> TyE Ot I rt e -> TyH Ot sg -> disj I ->
  Wr g tr e sg O -> Frc I e g -> Alv tr sg e Hh -> decl e1 = decl e.
Proof. intros P Po Fx [|f] b Ot I rt e g sg e1 s1 g1 tr O Hh Tx Bo E Hp Dj Wr0 F Av; [discriminate Tx|].
  pose proof (body_ok_blk Bo) as Fb. cbn [texec] in Tx. fold (tgo P f) in Tx.
  destruct (tgo P f b e g sg) as [[[e2|] s2] g2] eqn:T; [|discriminate Tx].
  destruct (@walk_list _ P Po f (@walk2 _ P Po Fx f) b Ot I rt e g sg _ _ _ tr O Hh T Fb E Hp Dj Wr0 F Av) as [_ [P1 _]].
  destruct (P1 e2 eq_refl) as (tr1 & a & oa & _ & [Dq _ _ _] & _).
  destruct (kill_decl e2 (length (decl e)) s2) as [[e3|] s3] eqn:Kl; [|discriminate Tx]. injection Tx as <- _ _.
  rewrite kill_decl_eq in Kl. match type of Kl with context [mfold ?ff ?es e2 s2] => destruct (mfold ff es e2 s2) as [[ef|] sf] eqn:M; [|discriminate Kl] end.
  injection Kl as <- _. cbn [decl]. rewrite (kstep_decl _ _ _ M), Dq, firstn_app, Nat.sub_diag, firstn_all. cbn. apply app_nil_r. Qed.

Theorem ls_loop : forall P, prog_ok P -> facts P -> forall f, (forall x, LS P f x) -> forall b, LS P (S f) (SLoop b).
Proof.
  intros P Po Fx f IH b Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl0 Kp Aw Pa J.
  destruct (body_ok_loop Bo) as (_ & Bb). cbn [texec] in Tx.
  destruct (choose 2 sg) as [o sg0] eqn:Ch. destruct (choose_two _ Ch) as (c & -> & M0 & Ml & Mn & K0 & Rc).
  pose proof (wr_heap _ _ _ _ _ _ M0 Wr0) as W0. pose proof (TyH_hsame K0 Hp) as Hp0.
  assert (Av0 : Alv tr sg0 e Hh).
  { destruct Av as [A N]. pose proof (al_Rl _ [] _ _ _ A Rc) as A0. rewrite app_nil_r in A0. split; [exact A0|exact N]. }
  assert (Rl1 : grel tr g gh e sg0) by exact (@rel_state tr (vm g) (rslot g) gh e sg sg0 M0 Ml Mn Rl0).
  unfold J.
  change (OriginGhost.iexec P chk (S f) fr base cn R dep (SLoop b) (OriginGhost.mkI e sg gh bad true n)) with
    (let '(c0, J0) := OriginGhost.ichoose (OriginGhost.mkI e sg gh bad true n) 2 in
     if Nat.eqb c0 1 then let J1 := OriginGhost.iexec P chk f fr base cn R dep (SBlk b) J0 in
       if negb (OriginGhost.iok J1) then J1 else if retstop (SBlk b) (OriginGhost.ie J1) then J1 else OriginGhost.iexec P chk f fr base cn R dep (SLoop b) J1
     else J0).
  unfold OriginGhost.ichoose, OriginGhost.iput. cbn [OriginGhost.is_ OriginGhost.ie OriginGhost.ig OriginGhost.ibad OriginGhost.iok OriginGhost.isteps]. rewrite Ch.
  destruct (Nat.eqb c 1) eqn:Cq.
  2:{ injection Tx as <- <- <-. cbn [OriginGhost.is_ OriginGhost.ie OriginGhost.iok OriginGhost.ig OriginGhost.ibad].
      split.
      2:{ intros p Ks. destruct (texec P f (SBlk b) e g sg0) as [[r9 s9] g9] eqn:T9.
          rewrite (@GhostNodes.usigs_loop _ P f p fr base cn dep Ks R b e g sg c sg0 r9 s9 g9 Ch T9).
          rewrite Cq. exact (GhostNodes.na_nil g g gh eq_refl). }
      rewrite (wr_trace _ _ _ _ _ Wr0).
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Rl1|]. split; [exact Kp|]. split; [exact Cb|].
      apply OriginInvRun.after_refl. exact Sc. }
  pose proof (texec_exec P f (SBlk b) e g sg0) as Ex.
  destruct (texec P f (SBlk b) e g sg0) as [[r1 s1] g1] eqn:T1. cbn [fst] in Ex.
  pose proof (fun p Ks => @GhostNodes.usigs_loop _ P f p fr base cn dep Ks R b e g sg c sg0 r1 s1 g1 Ch T1) as Uc.
  pose proof (IH (SBlk b) Pm chk fr base cn R dep Ot I rt e g sg0 r1 s1 g1 tr O Hh K gh bad n ltac:(lia) T1 Bb E Hp0 Dj W0 F Av0 Ty Cb Sc Ah Nd Rl1 Kp Aw Pa) as S1.
  cbv zeta in S1. destruct S1 as [S1 NS1].
  destruct (@walk2 _ P Po Fx f (SBlk b) Ot I rt e g sg0 r1 s1 g1 tr O Hh T1 Bb E Hp0 Dj W0 F Av0) as [[_ Ty1] [P1 Av1]].
  set (J1 := OriginGhost.iexec P chk f fr base cn R dep (SBlk b) (OriginGhost.mkI e sg0 gh bad true n)) in *. cbv zeta.
  destruct r1 as [e1|].
  2:{ injection Tx as <- <- <-. destruct S1 as [A B]. rewrite B. cbn [negb]. split; [split; [exact A|exact B]|].
      intros p Ks. rewrite Uc; cbv iota; rewrite app_nil_r. try rewrite Cq. apply NS1. }
  destruct S1 as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7). rewrite A3. cbn [negb]. rewrite A2.
  destruct (retstop (SBlk b) e1) eqn:Rs_.
  { injection Tx as <- <- <-. split.
    2:{ intros p Ks. rewrite Uc; cbv iota; try rewrite Rs_; rewrite app_nil_r. try rewrite Cq. apply NS1. }
    split; [exact A0|]. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|]. split; [exact A6|exact A7]. }
  destruct (P1 e1 eq_refl) as (tr1 & a & oa & W1 & X1 & Gr1 & F1). symmetry in Ex. cbn [DA] in Av1. rewrite (wr_trace _ _ _ _ _ W1) in Av1.
  destruct (@kinds_exec _ P Po f (SBlk b) Ot I rt e sg0 e1 s1 Bb E Hp0 Ex) as (O1 & _ & E1 & Hp1).
  rewrite (wr_trace _ _ _ _ _ W1) in A4, A5, A6.
  assert (Dq : decl e1 = decl e) by exact (@blk_decl P Po Fx f b Ot I rt e g sg0 e1 s1 g1 tr O Hh T1 Bb E Hp0 Dj W0 F Av0).
  assert (Ah1 : OriginInvRun.ahead Pm e1 (Resolve.dnums (SLoop b))). { intros v Iv. unfold OriginInvRun.dns. rewrite Dq. exact (Ah v Iv). }
  assert (J1q : J1 = OriginGhost.mkI e1 s1 (OriginGhost.ig J1) (OriginGhost.ibad J1) true (OriginGhost.isteps J1)).
  { destruct J1. cbn in A1, A2, A3. subst. reflexivity. }
  rewrite J1q.
  destruct (IH (SLoop b) Pm chk fr base cn R dep O1 I rt e1 g1 s1 r sg' g' (tr ++ tr1) O Hh K (OriginGhost.ig J1) (OriginGhost.ibad J1) (OriginGhost.isteps J1)
              ltac:(lia) Tx Bo E1 Hp1 Dj W1 F1 Av1 (Ty1 Ty) A6 (proj1 A7) Ah1 Nd A4 A5 (aside_grow Aw Gr1) Pa) as [[B1_ B2] NL].
  split.
  2:{ intros p Ks. rewrite Uc; cbv iota; try rewrite Rs_. try rewrite Cq. exact (GhostNodes.na_comp (NS1 p Ks) (NL p Ks)). }
  split; [rewrite B1_; exact A0|]. destruct r as [e'|]; [|exact B2]. destruct B2 as (C0 & C1 & C2 & C3 & C4 & C5 & C6).
  split; [exact C0|]. split; [exact C1|]. split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|].
  destruct A7 as (S1_ & l1 & Q1 & I1). destruct C6 as (S2 & l2 & Q2 & I2). split; [exact S2|]. exists l2. split; [rewrite Q2, Dq; reflexivity|exact I2]. Qed.
Theorem ls_lab : forall P f, (forall x, LS P f x) -> forall l b, LS P (S f) (SLab l b).
Proof.
  intros P f IH l b Pm chk fr base cn R dep Ot I rt e g sg r sg' g' tr O Hh K gh bad n Fd Tx Bo E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa J.
  cbn [texec] in Tx. destruct (texec P f (SBlk b) e g sg) as [[r1 s1] g1] eqn:T1.
  pose proof (IH (SBlk b) Pm chk fr base cn R dep Ot I rt e g sg r1 s1 g1 tr O Hh K gh bad n ltac:(lia) T1 (body_ok_lab Bo) E Hp Dj Wr0 F Av Ty Cb Sc Ah Nd Rl Kp Aw Pa) as S1.
  cbv zeta in S1. destruct S1 as [S1 NS1]. unfold J.
  change (OriginGhost.iexec P chk (S f) fr base cn R dep (SLab l b) (OriginGhost.mkI e sg gh bad true n)) with
    (let J1 := OriginGhost.iexec P chk f fr base cn R dep (SBlk b) (OriginGhost.mkI e sg gh bad true n) in
     if negb (OriginGhost.iok J1) then J1 else OriginGhost.iput J1 (at_label l (OriginGhost.ie J1)) (OriginGhost.is_ J1)).
  set (J1 := OriginGhost.iexec P chk f fr base cn R dep (SBlk b) (OriginGhost.mkI e sg gh bad true n)) in *. cbv zeta.
  destruct r1 as [e1|]; injection Tx as <- <- <-.
  2:{ destruct S1 as [A B]. rewrite B. cbn [negb]. split; [split; [exact A|exact B]|exact NS1]. }
  destruct S1 as (A0 & A1 & A2 & A3 & A4 & A5 & A6 & A7). rewrite A3. cbn [negb]. split; [|exact NS1].
  cbn [OriginGhost.iput OriginGhost.is_ OriginGhost.ie OriginGhost.iok OriginGhost.ig OriginGhost.ibad].
  split; [exact A0|]. split; [exact A1|]. split; [rewrite A2; reflexivity|]. split; [exact A3|].
  split; [apply rel_why; [apply caught_ret|exact A4]|]. split; [exact A5|]. split; [exact A6|].
  destruct A7 as (S2 & l2 & Q2 & I2). split; [destruct S2; constructor; assumption|]. exists l2. split; [exact Q2|exact I2]. Qed.
End WithTable.

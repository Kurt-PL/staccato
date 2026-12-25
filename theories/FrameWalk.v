(** FrameWalk.v -- the invariant along the walk of a frame, the steps of the walk that concern scopes and declarations, and the initial state.  The walk
    itself is [RunWalk.walk2]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Permutation.
From Staccato Require Import Syntax Sem Trace TraceProof TraceSem SimInv CoreInv PlaceLemma SimpleStmts.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition objs (g:ghost) : list nat := map snd (vm g) ++ somes (vstack g).
(** a hidden value has the object it lies at *)
Definition al (d:dent) (o:option nat) : Prop := forall x, dsv d = Some x -> exists c, o = Some c.
Definition rest_ok (g:ghost) (O:list holding) : Prop := forall h, In h O -> exists c, fst h = vplace c /\ c < nv g /\ ~ In c (objs g).
(** [ds]: the declarations still to be undone *)
Record Wc (g:ghost) (tr:trace) (e:env) (ds:list dent) (sg:Sem.st) (O:list holding) : Prop := {
  w_books : books g tr; w_good : Good tr; w_rep : Rep tr (h_frame e (vm g) ++ h_hidden ds (vstack g) ++ h_cells sg ++ O);
  w_heap : heap_ok sg; w_al : Forall2 al ds (vstack g);
  w_keys : forall v, In v (map fst (ev e)) -> In v (map fst (vm g));
  w_ev : NoDup (map fst (ev e)); w_vm : NoDup (map fst (vm g)); w_objs : NoDup (objs g);
  w_lt : forall c, In c (objs g) -> c < nv g; w_pos : 0 < nv g; w_rest : rest_ok g O; w_full : FullC tr sg }.
Definition Wk (g:ghost) (tr:trace) (e:env) (sg:Sem.st) (O:list holding) : Prop := Wc g tr e (decl e) sg O.

(* ---------- lists ---------- *)
Lemma rep_incl : forall tr H H', Rep tr H -> (forall h, In h H' -> In h H) -> Rep tr H'.
Proof. intros tr H H' R S h I. apply R, S, I. Qed.
Lemma alook_key : forall (l:list (nat*nat)) v, In v (map fst l) -> exists c, alook l v = Some c.
Proof. induction l as [|[a c] r IH]; intros v I; [destruct I|]. cbn. destruct (Nat.eqb a v) eqn:E; [eauto|]. destruct I as [I|I]; [cbn in I; subst; rewrite Nat.eqb_refl in E; discriminate|auto]. Qed.
Lemma key_alook : forall {A} (l:list (nat*A)) v x, alook l v = Some x -> In v (map fst l).
Proof. intros A l v x H. apply alook_some_in in H. apply in_map_iff. exists (v,x). auto. Qed.
Lemma vc_in : forall vm v, In v (map fst vm) -> In (vc_ vm v) (map snd vm) /\ alook vm v = Some (vc_ vm v).
Proof. intros vm v I. destruct (alook_key _ _ I) as [c E]. unfold vc_. rewrite E. split; [|reflexivity]. apply alook_some_in in E. apply in_map_iff. exists (v,c). auto. Qed.
Lemma snd_inj : forall (vm:list (nat*nat)) u v c, NoDup (map fst vm) -> NoDup (map snd vm) -> alook vm u = Some c -> alook vm v = Some c -> u = v.
Proof. induction vm as [|[a x] r IH]; intros u v c Nf Ns Hu Hv; [discriminate|]. cbn in *. inversion Nf as [|? ? Fa Fr]; inversion Ns as [|? ? Sa Sr]; subst.
  destruct (Nat.eqb a u) eqn:Eu, (Nat.eqb a v) eqn:Ev.
  - apply Nat.eqb_eq in Eu, Ev. congruence.
  - injection Hu as ->. exfalso. apply Sa. apply alook_some_in in Hv. apply in_map_iff. exists (v,c). auto.
  - injection Hv as ->. exfalso. apply Sa. apply alook_some_in in Hu. apply in_map_iff. exists (u,c). auto.
  - eapply IH; eauto. Qed.
Lemma nodup_app_l : forall {A} (a b:list A), NoDup (a ++ b) -> NoDup a /\ NoDup b /\ (forall x, In x a -> ~ In x b).
Proof. induction a as [|x a IH]; intros b N; cbn in N; [repeat split; [constructor|exact N|intros ? []]|]. inversion N as [|? ? Nx Nr]; subst.
  destruct (IH _ Nr) as (A1&A2&A3). split; [constructor; [intros I; apply Nx; apply in_or_app; auto|exact A1]|]. split; [exact A2|].
  intros y [<-|I]; [intros J; apply Nx; apply in_or_app; auto|auto]. Qed.
Lemma in_somes : forall l c, In c (somes l) <-> In (Some c) l.
Proof. intros. unfold somes. rewrite in_flat_map. split; [intros [[a|] [I J]]; [destruct J as [J|[]]; subst; exact I|destruct J]|intros I; exists (Some c); split; [exact I|left; reflexivity]]. Qed.
Lemma in_hidden : forall ds st h, Forall2 al ds st -> In h (h_hidden ds st) -> exists d c x, In d ds /\ In (Some c) st /\ dsv d = Some x /\ h = (vplace c, x).
Proof. intros ds st h F. induction F as [|d o ds st A F IH]; intros I; [destruct I|]. cbn [h_hidden] in I. apply in_app_or in I. destruct I as [I|I].
  - destruct (dsv d) as [x|] eqn:E; [|destruct I]. destruct I as [<-|[]]. destruct (A _ E) as [c ->]. exists d, c, x. repeat split; auto; left; auto.
  - destruct (IH I) as (d'&c&x&D&S&Ex&Q). exists d', c, x. repeat split; auto; right; auto. Qed.

(* ---------- from the walk to a step and back ---------- *)
Lemma wc_fr : forall g tr e sg O, Wk g tr e sg O -> Fr g tr e sg (h_hidden (decl e) (vstack g) ++ O) (map fst (vm g)).
Proof.
  intros g tr e sg O W. destruct W as [w_books0 w_good0 w_rep0 w_heap0 w_al0 w_keys0 w_ev0 w_vm0 w_objs0 w_lt0 w_pos0 w_rest0 w_full0]. destruct (nodup_app_l _ _ w_objs0) as (Ns&Nh&Dis).
  assert (Kin : forall v, In v (keys e (map fst (vm g))) -> In v (map fst (vm g))).
  { intros v I. unfold keys in I. apply in_app_or in I. destruct I; auto. }
  assert (Lt : forall v, In v (keys e (map fst (vm g))) -> vc_ (vm g) v < nv g).
  { intros v I. apply w_lt0. apply in_or_app. left. apply vc_in. auto. }
  assert (Hid : forall h, In h (h_hidden (decl e) (vstack g)) -> exists c, fst h = vplace c /\ In c (somes (vstack g))).
  { intros h I. destruct (in_hidden _ _ _ w_al0 I) as (d&c&x&_&S&_&->). exists c. split; [reflexivity|]. apply in_somes. exact S. }
  assert (Sub : forall h, In h (Hall e g sg (h_hidden (decl e) (vstack g) ++ O)) -> In h (h_frame e (vm g) ++ h_hidden (decl e) (vstack g) ++ h_cells sg ++ O)).
  { intros h I. unfold Hall in I. rewrite !in_app_iff in *. tauto. }
  constructor; auto.
  - eapply rep_incl; [exact w_rep0|exact Sub].
  - intros h c I Le E. apply Sub in I. rewrite !in_app_iff in I. destruct I as [I|[I|[I|I]]].
    + apply in_frame in I. destruct I as (v&x&J&->). unfold vp, vplace, vobj in E. cbn [fst] in E.
      assert (In v (keys e (map fst (vm g)))) by (apply in_or_app; right; apply in_map_iff; exists (v,x); auto). pose proof (Lt _ H). lia.
    + destruct (Hid _ I) as (c'&Q&S). rewrite Q in E. unfold vplace, vobj in E. cbn [fst] in E.
      pose proof (w_lt0 c' ltac:(apply in_or_app; right; exact S)). lia.
    + apply in_cells in I. destruct I as (o&ob&k&x&_&_&_&->). unfold oobj, vobj in E. cbn [fst] in E. lia.
    + destruct (w_rest0 _ I) as (c'&Q&L&_). rewrite Q in E. unfold vplace, vobj in E. cbn [fst] in E. lia.
  - split; [exact w_ev0|]. split.
    + intros u v Iu Iv E. apply Kin in Iu, Iv. unfold vp, vplace, vobj in E. injection E as E.
      destruct (vc_in _ _ Iu) as [_ A1], (vc_in _ _ Iv) as [_ A2]. assert (Q : vc_ (vm g) u = vc_ (vm g) v) by lia. rewrite <- Q in A2.
      exact (snd_inj _ _ _ _ w_vm0 Ns A1 A2).
    + intros h v I Iv E. apply Kin in Iv. apply in_app_or in I. destruct I as [I|I].
      * destruct (Hid _ I) as (c'&Q&S). rewrite Q in E. unfold vp, vplace, vobj in E. injection E as E.
        assert (c' = vc_ (vm g) v) by lia. subst c'. apply (Dis (vc_ (vm g) v)); [apply vc_in; exact Iv|exact S].
      * destruct (w_rest0 _ I) as (c'&Q&_&N). rewrite Q in E. unfold vp, vplace, vobj in E. injection E as E.
        assert (c' = vc_ (vm g) v) by lia. subst c'. apply N. apply in_or_app. left. apply vc_in; exact Iv.
  - intros h I. apply in_app_or in I. destruct I as [I|I]; [destruct (Hid _ I) as (c&Q&_); eauto|destruct (w_rest0 _ I) as (c&Q&_); eauto].
Qed.

(* ---------- what an atomic statement leaves of the ghost and of the environment ---------- *)
Definition gsame (g g':ghost) : Prop := vm g' = vm g /\ vstack g' = vstack g /\ nv g <= nv g'.
Lemma gs_refl : forall g, gsame g g. Proof. intros. repeat split; auto. Qed.
Lemma gs_trans : forall a b c, gsame a b -> gsame b c -> gsame a c.
Proof. intros a b c (A&B&C) (D&E&F). repeat split; try congruence. lia. Qed.
Lemma gs_emit : forall g l, gsame g (emit g l). Proof. intros. repeat split; cbn; auto. Qed.
Lemma gs_adopt : forall g q x p o, gsame g (adopt g q x p o). Proof. intros. repeat split; cbn; auto. Qed.
Lemma gs_ld : forall g a v k tk, gsame g (load_ev g a v k tk).
Proof. intros. rewrite load_ev_eq; unfold ld_g. destruct k, tk as [[]|]; repeat split; cbn; auto. Qed.
Lemma gs_tload : forall g lc0 g2 lc2, tload g lc0 = (g2,lc2) -> gsame g g2.
Proof. intros g lc0 g2 lc2 E. unfold tload in E. destruct (evl (tst (bks g)) lc0) as [[q ?]|]; [|injection E as <- _; apply gs_refl].
  destruct (look (sm (tst (bks g))) q); [|injection E as <- _; apply gs_refl].
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc0) | None => false end); [injection E as <- _; apply gs_refl|].
  match type of E with (if ?c then _ else _) = _ => destruct c end; [injection E as <- _; apply gs_adopt|].
  cbn [gfresh] in E. unfold gfresh in E. injection E as <- _. repeat split; cbn; auto. Qed.
Lemma gs_tres : forall e pl g sg g' l r s, tres e g pl sg = (g', l, r, s) -> gsame g g'.
Proof. intros e pl. induction pl as [o p|v p|c IH p]; intros g sg g' l r s E; cbn [tres] in E.
  - injection E as <- _ _ _. apply gs_refl.
  - injection E as <- _ _ _. apply gs_refl.
  - destruct (tres e g c sg) as [[[g1 lc1] r1] s1] eqn:T. destruct r1 as [[l1 o1]|]; [|injection E as <- _ _ _; eapply IH; eauto].
    destruct (cellv s1 l1) as [[|k0 [o0 q0] lam0 f0]|]; try (injection E as <- _ _ _; eapply IH; eauto; fail).
    destruct k0; try (injection E as <- _ _ _; eapply IH; eauto; fail);
    (destruct (tload g1 lc1) as [g2 lc2] eqn:Tl; injection E as <- _ _ _; eapply gs_trans; [eapply IH; eauto|eapply gs_tload; eauto]). Qed.
Lemma gs_tplace : forall e g pl sg g' l r s, tplace e g pl sg = (g', l, r, s) -> gsame g g'.
Proof. intros. eapply gs_tres. exact H. Qed.
Lemma gs_defnew : forall g v k tk mk, gsame g (def_new g v k tk mk).
Proof. intros. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try apply gs_emit. repeat split; cbn; auto. Qed.
(** the statements of a frame that declare nothing and call nothing, and the variables they need to be bound *)
Definition targets (s:stmt) : option (list nat) :=
  match s with
  | SRead _ | SSetk _ => Some []
  | SRef v _ _ | SLit v | SRaw v _ | SKill v | SLoad v _ => Some [v]
  | SCopy v w | SUnm v w => Some [v; w]
  | SMng v _ _ => Some [v]
  | SRSet _ _ => Some []
  | SRPut _ _ w => Some [w]
  | SRTake v _ _ _ => Some [v]
  | SAcc _ _ => Some []
  | SStore _ w | SGst w => Some [w]
  | _ => None end.
Lemma gs_atom : forall s ts e g sg e' sg', targets s = Some ts -> gsame g (atom s e g sg e' sg').
Proof.
  intros s ts e g sg e' sg' T. destruct s as [ov ot|pp|pp|vv kk pp|vv ww|vv pp|pp ww|ww|vv|vv|vv ww|vv ss|vv kk rr|md pp|aa bb|bb|bb|wws|oo gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|vv|dv dt|xl xb|xe]; try discriminate; cbn [atom].
  - destruct (tplace e g pp sg) as [[[g1 lc0] r] s1] eqn:P. eapply gs_trans; [eapply gs_tplace; eauto|]. repeat split; cbn; auto.
  - destruct (tplace e g pp sg) as [[[g1 lc0] r] s1] eqn:P. eapply gs_trans; [eapply gs_tplace; eauto|apply gs_emit].
  - destruct (tplace e g pp sg) as [[[g1 lc0] r] s1] eqn:P. eapply gs_trans; [eapply gs_tplace; eauto|].
    destruct kk; try apply gs_emit; try apply gs_defnew; (eapply gs_trans; [|apply gs_defnew]; repeat split; cbn; auto).
  - apply gs_emit.
  - destruct (tplace e g pp sg) as [[[g1 lc0] r] s1] eqn:P. pose proof (gs_tplace _ _ _ _ _ _ _ _ P) as G1. destruct r as [[l o]|]; [|exact G1].
    destruct (tload g1 lc0) as [g2 lc2] eqn:Tl. pose proof (gs_trans _ _ _ G1 (gs_tload _ _ _ _ Tl)) as G2.
    destruct (cellv s1 l) as [[|k0]|]; try exact G2.
    assert (G3 : gsame g (load_ev g2 lc2 vv k0 (vtk e vv))) by (eapply gs_trans; [exact G2|apply gs_ld]).
    match goal with |- context [if ?c then _ else _] => destruct c end; exact G3.
  - destruct (rdt e ww (ptk e pp) sg) as [[xe|] s1]; [|apply gs_refl].
    destruct (tplace (snd xe) g pp s1) as [[[g1 lc0] r] s2] eqn:P. eapply gs_trans; [eapply gs_tplace; eauto|]. repeat split; cbn; auto.
  - repeat split; cbn; auto.
  - apply gs_defnew.
  - apply gs_emit.
  - apply gs_emit.
  - destruct (alook (ev e) rr) as [[|k0 l lam f]|]; try apply gs_refl.
    destruct kk; try apply gs_emit; try apply gs_defnew; (eapply gs_trans; [|apply gs_defnew]; repeat split; cbn; auto).
  - destruct (tplace e g pp sg) as [[[g1 lc0] r] s1] eqn:P. eapply gs_trans; [eapply gs_tplace; eauto|]. destruct md; repeat split; cbn; auto.
  - (* SRSet *) apply gs_refl.
  - (* SRPut *) match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|apply gs_refl].
    match goal with |- context [rdt ?a ?b ?c s1] => destruct (rdt a b c s1) as [[xe|] s2] end; [|apply gs_refl].
    destruct (fst xe) as [|k l lam f]; [apply gs_refl|].
    match goal with |- context [if ?c then _ else _] => destruct c end; destruct k; repeat split; cbn; auto.
  - (* SRTake *) match goal with |- context [raw_loc_ ?a ?b ?c ?d sg] => destruct (raw_loc_ a b c d sg) as [[cl|] s1] end; [|apply gs_refl].
    destruct (cellv sg cl) as [[|k0 l lam f]|]; try apply gs_refl.
    match goal with |- context [match ?k with KX => _ | KM => _ | KS => _ | KR => _ | KN => _ end] => destruct k end; try apply gs_refl; try apply gs_defnew; try apply gs_emit;
    (eapply gs_trans; [|apply gs_defnew]; repeat split; cbn; auto).
  - destruct (alook (ev e) vv) as [[|]|]; first [apply gs_refl|apply gs_emit].
Qed.
(** the environment after it: the same declarations, no new name except a target *)
Definition envx (ts:list nat) (e e':env) : Prop :=
  decl e' = decl e /\ eret e' = eret e /\ forall v, In v (map fst (ev e')) -> In v ts \/ In v (map fst (ev e)).
Lemma ex_same : forall ts e, envx ts e e. Proof. intros. repeat split; auto. Qed.
Lemma ex_set : forall ts e v x, In v ts -> envx ts e (env_set e v x).
Proof. intros ts e v x I. split; [reflexivity|]. split; [reflexivity|]. intros u J. cbn [env_set ev] in J. apply in_map_iff in J. destruct J as [[a b] [<- J]]. cbn [fst].
  assert (G : forall (l:list (nat*val)), In (a,b) (aset l v x) -> a = v \/ In a (map fst l)).
  { induction l as [|[c d] r IH]; cbn; intros A; [destruct A as [A|[]]; injection A as <- _; auto|].
    destruct (Nat.eqb c v) eqn:Q; cbn in A; destruct A as [A|A]; [injection A as <- _; apply Nat.eqb_eq in Q; auto|right; right; apply in_map_iff; exists (a,b); auto
      |injection A as <- _; auto|destruct (IH A); auto]. }
  destruct (G _ J) as [->|K]; auto. Qed.
Lemma ex_trans : forall ts a b c, envx ts a b -> envx ts b c -> envx ts a c.
Proof. intros ts a b c (D1&R1&K1) (D2&R2&K2). split; [congruence|]. split; [congruence|]. intros v J. destruct (K2 _ J) as [?|J2]; auto. Qed.
Lemma ex_define : forall ts e v x s e' s', In v ts -> define e v x s = (Some e', s') -> envx ts e e'.
Proof. intros ts e v x s e' s' I H. destruct (define_spec _ _ _ _ _ _ H) as [-> _]. apply ex_set. exact I. Qed.
Lemma ex_rdt : forall ts e w tk s xe s', In w ts -> rdt e w tk s = (Some xe, s') -> envx ts e (snd xe).
Proof. intros ts e w tk s xe s' I H. destruct (rdt_spec _ _ _ _ _ _ H) as (x&_&_&_&->). destruct (xfer tk x); [apply ex_set; exact I|apply ex_same]. Qed.
Lemma exec_env : forall P f s ts e sg e' sg', targets s = Some ts -> exec_s P (S f) s e sg = (Some e', sg') -> envx ts e e'.
Proof.
  intros P f s ts e sg e' sg' T H. destruct s as [ov ot|pp|pp|vv kk pp|vv ww|vv pp|pp ww|ww|vv|vv|vv ww|vv ss|vv kk rr|md pp|aa bb|bb|bb|wws|oo gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|vv|dv dt|xl xb|xe]; try discriminate; cbn [targets] in T; injection T as <-; cbn [exec_s] in H; unfold mbind in H.
  - destruct (res e pp sg) as [[r|] s1]; [|discriminate]. unfold tick, add_write, mmod, mret in H. cbv beta iota in H. injection H as <- _. apply ex_same.
  - destruct (res e pp sg) as [[r|] s1]; [|discriminate]. unfold mret in H. injection H as <- _. apply ex_same.
  - destruct (res e pp sg) as [[r|] s1]; [|discriminate]. destruct (getobj (fst (fst (fst r))) s1) as [[ob|] s2]; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|].
    match type of H with context [match ?m s2 with _ => _ end] => destruct (m s2) as [[lam|] s3]; [|discriminate] end.
    eapply ex_define; [left; reflexivity|exact H].
  - destruct (rdt e ww (vtk e vv) sg) as [[xe|] s1] eqn:Er; [|discriminate]. eapply ex_trans; [eapply ex_rdt; [right; left; reflexivity|exact Er]|eapply ex_define; [left; reflexivity|exact H]].
  - destruct (res e pp sg) as [[r|] s1]; [|discriminate]. destruct (getobj (fst (fst (fst r))) s1) as [[ob|] s2]; [|discriminate].
    destruct (negb (alive ob)); [unfold deadderef in H; discriminate|].
    destruct (plook (cells ob) (snd (fst (fst r)))) as [[|k l lam fm]|]; try (unfold mabort in H; discriminate).
    unfold tick in H. cbv beta iota in H.
    match type of H with context [match ?m ?s3 with _ => _ end] => destruct (m s3) as [[c|] s4]; [|discriminate] end.
    eapply ex_define; [left; reflexivity|exact H].
  - destruct (rdt e ww (ptk e pp) sg) as [[xe|] s1] eqn:Er; [|discriminate]. destruct (res (snd xe) pp s1) as [[r|] s2]; [|discriminate].
    unfold tick, add_write, mmod in H. cbv beta iota in H.
    match type of H with context [store_cell ?i ?k ?v ?fm ?s3] => destruct (store_cell i k v fm s3) as [[u|] s4]; [|discriminate] end.
    unfold mret in H. injection H as <- _. eapply ex_rdt; [left; reflexivity|exact Er].
  - destruct (rdt e ww (tkind (Some global_ty)) sg) as [[xe|] s1] eqn:Er; [|discriminate]. unfold mget, tick, add_write, mmod in H. cbv beta iota in H.
    match type of H with context [store_cell ?i ?k ?v ?fm ?s3] => destruct (store_cell i k v fm s3) as [[u|] s4]; [|discriminate] end.
    unfold mret in H. injection H as <- _. eapply ex_rdt; [left; reflexivity|exact Er].
  - unfold mget in H. eapply ex_define; [left; reflexivity|exact H].
  - destruct (rd e ww false sg) as [[xe|] s1] eqn:Er; [|discriminate]. made H. unfold freshM in H. cbv beta iota in H.
    assert (Q : snd xe = e). { unfold rd in Er. destruct (alook (ev e) ww) as [[|]|]; try (unfold mabort in Er; discriminate).
      unfold mbind, tick, add_use, mmod, mret in Er. cbv beta iota zeta delta [andb] in Er. injection Er. intros. subst. reflexivity. }
    rewrite Q in H. eapply ex_define; [left; reflexivity|exact H].
  - made H. unfold mkobj in H. cbv beta iota in H. eapply ex_define; [left; reflexivity|exact H].
  - destruct (alook (ev e) rr) as [[|k0 l lam fm]|]; try (unfold mabort in H; discriminate).
    destruct (getobj (fst (vloc (VRef k0 l lam fm))) sg) as [[ob|] s1]; [|discriminate].
    match type of H with context [match ?m s1 with _ => _ end] => destruct (m s1) as [[u|] s2]; [|discriminate] end.
    unfold mget in H. cbv beta iota in H.
    match type of H with context [let (_, _) := ?m s2 in _] => destruct (m s2) as [[uv|] sv]; [|discriminate] end.
    destruct (bump_mng (fst (vloc (VRef k0 l lam fm))) sv) as [[u2|] s3]; [|discriminate]. unfold freshM in H. cbv beta iota in H.
    match type of H with context [match ?m ?s4 with _ => _ end] => destruct (m s4) as [[lam'|] s5]; [|discriminate] end.
    eapply ex_define; [left; reflexivity|exact H].
  - (* SAcc *) destruct (res e pp sg) as [[r|] s1]; [|discriminate]. destruct md; unfold tick, add_write, mmod, mret in H; cbv beta iota in H;
      injection H as <- _; apply ex_same.
  - (* SRSet *) destruct (raw_loc_ e rsr rsq (raw_base e rsr) sg) as [[lc|] s1]; [|discriminate]. destruct (getobj (fst lc) s1) as [[ob|] s2]; [|discriminate].
    destruct (alive ob && negb (hits_ref (fst lc) (cells ob) (snd lc))); [unfold mret in H; injection H as <- _; apply ex_same|unfold set_prem, mmod, mabort in H; discriminate].
  - (* SRPut *) destruct (raw_loc_ e rpr rpq (raw_base e rpr) sg) as [[lc|] s1]; [|discriminate].
    destruct (rdt e rpw (raw_tk e rpr rpq) s1) as [[xe|] s2] eqn:Er; [|discriminate]. destruct (getobj (fst lc) s2) as [[ob|] s3]; [|discriminate].
    unfold mget in H. cbv beta iota in H.
    destruct (alive ob && typed_cell s3 lc (raw_ty e rpr rpq) && Trace.viewfree (snd lc)); [|unfold set_prem, mmod, mabort in H; discriminate].
    unfold freshM in H. cbv beta iota in H.
    match type of H with context [store_cell ?i ?k ?v ?fm ?s3] => destruct (store_cell i k v fm s3) as [[u|] s4]; [|discriminate] end.
    unfold mret in H. injection H as <- _. eapply ex_rdt; [left; reflexivity|exact Er].
  - (* SRTake *) destruct (raw_loc_ e rtr rtq (raw_base e rtr) sg) as [[lc|] s1]; [|discriminate]. destruct (getobj (fst lc) s1) as [[ob|] s2]; [|discriminate].
    destruct (negb (alive ob)); [unfold set_prem, mmod, mabort in H; discriminate|].
    destruct (plook (cells ob) (snd lc)) as [[|k0 cl lam cf]|]; try (unfold mabort in H; discriminate).
    destruct (match k0 with KR => true | _ => false end); [unfold mabort in H; discriminate|].
    destruct (getobj (fst cl) s2) as [[ob2|] s3]; [|discriminate].
    match type of H with context [match ?m s3 with _ => _ end] => destruct (m s3) as [[u|] s4]; [|discriminate] end.
    unfold mget in H. cbv beta iota in H.
    match type of H with context [let (_, _) := ?m s4 in _] => destruct (m s4) as [[uv|] sv]; [|discriminate] end.
    destruct (bump_mng (fst cl) sv) as [[u2|] s5]; [|discriminate]. unfold freshM in H. cbv beta iota in H.
    eapply ex_define; [left; reflexivity|exact H].
  - destruct (alook (ev e) vv); unfold mret in H; injection H as <- _; [apply ex_set; left; reflexivity|apply ex_same].
Qed.

(** an access to a whole place: the events of [SRead], or of [SSetk] *)
Theorem step_SAcc : forall P f md pl e e' g sg sg' tr O vs, Fr g tr e sg O vs -> exec_s P (S f) (SAcc md pl) e sg = (Some e', sg') ->
  exists tr', Fr (atom (SAcc md pl) e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f md pl e e' g sg sg' tr O vs F H. destruct md.
  - cbn [exec_s] in H. assert (H' : exec_s P (S f) (SRead pl) e sg = (Some e', sg')).
    { cbn [exec_s]. exact H. }
    change (atom (SAcc AR pl) e g sg e' sg') with (atom (SRead pl) e g sg e' sg').
    destruct (step_SRead _ _ _ _ _ _ _ _ _ _ _ F H') as (tr'&_&F'). eauto.
  - assert (H' : exec_s P (S f) (SSetk pl) e sg = (Some e', sg')) by exact H.
    change (atom (SAcc AW pl) e g sg e' sg') with (atom (SSetk pl) e g sg e' sg').
    destruct (step_SSetk _ _ _ _ _ _ _ _ _ _ _ F H') as (tr'&_&F'). eauto.
  - assert (H' : exec_s P (S f) (SSetk pl) e sg = (Some e', sg')) by exact H.
    change (atom (SAcc AV pl) e g sg e' sg') with (atom (SSetk pl) e g sg e' sg').
    destruct (step_SSetk _ _ _ _ _ _ _ _ _ _ _ F H') as (tr'&_&F'). eauto. Qed.

(** the step theorems of [SimpleStmts.v], as one *)
Lemma atom_step : forall P f s ts e e' g sg sg' tr O vs, targets s = Some ts -> (forall v, In v ts -> In v vs) ->
  Fr g tr e sg O vs -> exec_s P (S f) s e sg = (Some e', sg') -> (forall o ob, In (o,ob) (objt sg) -> o <= nid sg) -> lives e sg ->
  (forall v pl r s1 ob k l lam f0, s = SLoad v pl -> res e pl sg = (Some r, s1) -> alook (objt s1) (fst (fst (fst r))) = Some ob ->
     plook (cells ob) (snd (fst (fst r))) = Some (VRef k l lam f0) -> is_transfer k (vtk e v) = true -> exists o p, pl = PObj o p) ->
  exists tr', Fr (atom s e g sg e' sg') (tr ++ tr') e' sg' O vs.
Proof.
  intros P f s ts e e' g sg sg' tr O vs T Sub F H Hn Lv Nt. destruct s as [ov ot|pp|pp|vv kk pp|vv ww|vv pp|pp ww|ww|vv|vv|vv ww|vv ss|vv kk rr|md pp|aa bb|bb|bb|wws|oo gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|vv|dv dt|xl xb|xe]; try discriminate; cbn [targets] in T; injection T as <-.
  - destruct (step_SSetk _ _ _ _ _ _ _ _ _ _ _ F H) as (tr'&_&F'). eauto.
  - destruct (step_SRead _ _ _ _ _ _ _ _ _ _ _ F H) as (tr'&_&F'). eauto.
  - eapply step_SRef; eauto. apply Sub; left; reflexivity.
  - eapply step_SCopy; eauto; apply Sub; [left|right; left]; reflexivity.
  - eapply step_SLoad; [exact F|apply Sub; left; reflexivity|exact H|intros; eapply Nt; eauto].
  - eapply step_SStore; [exact F|apply Sub; left; reflexivity|exact H|exact Lv].
  - eapply step_SGst; [exact F|apply Sub; left; reflexivity|exact H|exact Lv].
  - eapply step_SLit; eauto. apply Sub; left; reflexivity.
  - eapply step_SUnm; eauto. apply Sub; left; reflexivity.
  - eapply step_SRaw; [exact F|apply Sub; left; reflexivity|exact H|exact Hn].
  - eapply step_SMng; eauto. apply Sub; left; reflexivity.
  - eapply step_SAcc; eauto.
  - (* SRSet *) exists []. exact (step_SRSet _ _ _ _ _ _ _ _ _ _ _ _ F H).
  - (* SRPut *) exact (step_SRPut _ _ _ _ _ _ _ _ _ _ _ _ _ F (Sub _ (or_introl eq_refl)) H).
  - (* SRTake *) exact (step_SRTake _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (Sub _ (or_introl eq_refl)) H).
  - eapply step_SKill; eauto. apply Sub; left; reflexivity.
Qed.

(* ---------- declarations ---------- *)
Lemma in_adel : forall (l:list (nat*val)) k u x, NoDup (map fst l) -> In (u,x) (adel l k) -> u <> k /\ In (u,x) l.
Proof. induction l as [|[a y] r IH]; intros k u x N I; cbn in I; [destruct I|]. cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. subst a. split; [|right; exact I]. intros ->. apply Na. apply in_map_iff. exists (k,x). auto.
  - apply Nat.eqb_neq in E. destruct I as [I|I]; [injection I as <- <-; split; [exact E|left; reflexivity]|].
    destruct (IH _ _ _ Nr I). split; [assumption|right; assumption]. Qed.
Lemma nodup_adel : forall {A} (l:list (nat*A)) k, NoDup (map fst l) -> NoDup (map fst (adel l k)) /\ (forall u, In u (map fst (adel l k)) -> u <> k /\ In u (map fst l)).
Proof. induction l as [|[a y] r IH]; intros k N; cbn; [split; [constructor|intros ? []]|]. cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. subst a. split; [exact Nr|]. intros u I. split; [intros ->; contradiction|right; exact I].
  - apply Nat.eqb_neq in E. destruct (IH k Nr) as [A1 A2]. split.
    + cbn. constructor; [intros I; apply A2 in I; tauto|exact A1].
    + intros u [<-|I]; [split; [exact E|left; reflexivity]|destruct (A2 _ I); split; auto]. Qed.
Lemma alook_adel : forall {A} (l:list (nat*A)) k u, NoDup (map fst l) -> alook (adel l k) u = if Nat.eqb k u then None else alook l u.
Proof. induction l as [|[a y] r IH]; intros k u N; cbn; [destruct (Nat.eqb k u); reflexivity|]. cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb a k) eqn:E.
  - apply Nat.eqb_eq in E. subst a. destruct (Nat.eqb k u) eqn:F; [|reflexivity]. apply Nat.eqb_eq in F. subst u.
    destruct (alook r k) eqn:G; [exfalso; apply Na; eapply key_alook; exact G|reflexivity].
  - cbn. rewrite IH by exact Nr. destruct (Nat.eqb a u) eqn:F, (Nat.eqb k u) eqn:G; try reflexivity. apply Nat.eqb_eq in F, G. apply Nat.eqb_neq in E. congruence. Qed.
Lemma alook_aset : forall {A} (l:list (nat*A)) k x u, alook (aset l k x) u = if Nat.eqb k u then Some x else alook l u.
Proof. induction l as [|[a y] r IH]; intros k x u; cbn; [reflexivity|]. destruct (Nat.eqb a k) eqn:E; cbn.
  - apply Nat.eqb_eq in E. subst a. destruct (Nat.eqb k u); reflexivity.
  - rewrite IH. destruct (Nat.eqb a u) eqn:F, (Nat.eqb k u) eqn:G; try reflexivity. apply Nat.eqb_eq in F, G. apply Nat.eqb_neq in E. congruence. Qed.
(** the objects of the bindings when one is taken out of [vm] *)
Lemma perm_take : forall (vm:list (nat*nat)) v c, NoDup (map fst vm) -> alook vm v = Some c -> Permutation (c :: map snd (adel vm v)) (map snd vm).
Proof. induction vm as [|[a y] r IH]; intros v c N H; [discriminate|]. cbn in *. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb a v) eqn:E.
  - injection H as ->. reflexivity.
  - cbn. eapply perm_trans; [apply perm_swap|]. apply perm_skip. apply IH; assumption. Qed.
Lemma adel_none : forall {A} (l:list (nat*A)) v, alook l v = None -> adel l v = l.
Proof. induction l as [|[a y] r IH]; intros v H; [reflexivity|]. cbn in *. destruct (Nat.eqb a v); [discriminate|]. rewrite IH by exact H. reflexivity. Qed.
Lemma perm_set : forall (vm:list (nat*nat)) v c, NoDup (map fst vm) ->
  Permutation (map snd (aset vm v c) ++ somes [alook vm v]) (c :: map snd vm).
Proof. induction vm as [|[a y] r IH]; intros v c N; cbn; [reflexivity|]. cbn in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb a v) eqn:E; cbn.
  - apply perm_skip. rewrite Permutation_app_comm. reflexivity.
  - eapply perm_trans; [apply perm_skip; apply IH; exact Nr|]. apply perm_swap. Qed.
Lemma somes_app : forall a b, somes (a ++ b) = somes a ++ somes b.
Proof. intros. unfold somes. apply flat_map_app. Qed.
Lemma hidden_app : forall ds st d o, Forall2 al ds st -> h_hidden (ds ++ [d]) (st ++ [o]) = h_hidden ds st ++ match dsv d with Some x => [(vplace (match o with Some c => c | None => 0 end), x)] | None => [] end.
Proof. intros ds st d o F. induction F as [|d0 o0 ds st A F IH]; cbn [app h_hidden]; [rewrite app_nil_r; reflexivity|]. rewrite IH, app_assoc. reflexivity. Qed.
Lemma keys_aset_in : forall {A} (l:list (nat*A)) k x u, In u (map fst (aset l k x)) <-> u = k \/ In u (map fst l).
Proof. induction l as [|[a y] r IH]; intros k x u; cbn; [split; intros [H|H]; auto; contradiction|]. destruct (Nat.eqb a k) eqn:E; cbn.
  - apply Nat.eqb_eq in E. subst. split; [tauto|intros [->|H]; auto].
  - rewrite IH. tauto. Qed.
Lemma nodup_perm : forall (a b:list nat), Permutation a b -> NoDup b -> NoDup a.
Proof. intros a b P N. eapply Permutation_NoDup; [apply Permutation_sym; exact P|exact N]. Qed.

Theorem walk_SDecl : forall g tr e sg O v t, Wk g tr e sg O ->
  Wk (atom (SDecl v t) e g sg (decl_var e v t) sg) tr (decl_var e v t) sg O /\ nv g <= nv (atom (SDecl v t) e g sg (decl_var e v t) sg)
  /\ vm (atom (SDecl v t) e g sg (decl_var e v t) sg) = aset (vm g) v (nv g)
  /\ vstack (atom (SDecl v t) e g sg (decl_var e v t) sg) = vstack g ++ [alook (vm g) v].
Proof.
  intros g tr e sg O v t W. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull].
  cbn [atom gfresh]. unfold gfresh. cbv beta iota. split; [|split; [cbn; lia|split; reflexivity]].
  assert (P : Permutation (objs (gset (mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) (aset (vm g) v (nv g)) (vstack g ++ [alook (vm g) v]))) (nv g :: objs g)).
  { unfold objs. cbn [gset vm vstack]. rewrite somes_app.
    eapply perm_trans; [apply Permutation_app_head; apply Permutation_app_comm|]. rewrite app_assoc.
    eapply perm_trans; [apply Permutation_app_tail; apply perm_set; exact Wvm|]. reflexivity. }
  assert (Fresh : ~ In (nv g) (objs g)) by (intros I; apply Wlt in I; lia).
  unfold Wk. cbn [decl_var decl]. constructor.
  - exact Wb.
  - exact Wg.
  - eapply rep_incl; [exact Wr|]. intros h I. cbn [gset vm vstack decl_var decl] in I |- *. rewrite (hidden_app _ _ _ _ Wal) in I.
    apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]; [apply in_app_or in I; destruct I as [I|I]|]].
    + apply in_or_app. left. apply in_frame in I. destruct I as (u&x&J&->). cbn [ev] in J. destruct (in_adel _ _ _ _ Wev J) as [Ne K].
      apply in_frame. exists u, x. split; [exact K|]. unfold vp, vc_. rewrite alook_aset. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity.
    + apply in_or_app. right. apply in_or_app. left. exact I.
    + apply in_or_app. left. unfold hidden_of in I. cbn [dsv] in I. destruct (alook (ev e) v) as [x|] eqn:E; [|destruct I]. destruct I as [<-|[]].
      apply in_frame. exists v, x. split; [apply alook_some_in; exact E|]. unfold vp, vc_. destruct (vc_in _ _ (Wkeys _ (key_alook _ _ _ E))) as [_ A]. rewrite A. reflexivity.
    + apply in_or_app. right. apply in_or_app. right. exact I.
  - exact Wh.
  - cbn [gset vstack]. apply Forall2_app; [exact Wal|]. constructor; [|constructor]. intros x E. unfold hidden_of in E. cbn [dsv] in E.
    destruct (vc_in _ _ (Wkeys _ (key_alook _ _ _ E))) as [_ A]. eauto.
  - intros u I. cbn [gset vm ev] in *. apply keys_aset_in. destruct (nodup_adel (ev e) v Wev) as [_ K]. right. apply Wkeys. apply K. exact I.
  - cbn [ev]. apply nodup_adel. exact Wev.
  - cbn [gset vm]. apply nodup_aset. exact Wvm.
  - apply (nodup_perm _ _ P). constructor; assumption.
  - intros c I. apply (Permutation_in _ P) in I. cbn [gset nv]. destruct I as [<-|I]; [lia|]. apply Wlt in I. lia.
  - cbn [gset nv]. lia.
  - intros h I. destruct (Wrest _ I) as (c&Q&L&N). exists c. split; [exact Q|]. split; [cbn [gset nv]; lia|].
    intros J. apply (Permutation_in _ P) in J. destruct J as [J|J]; [lia|contradiction].
  - exact Wfull.
Qed.

Theorem walk_SObj : forall g tr e sg sg' O v t i, Wk g tr e sg O -> mkobj true t sg = (Some i, sg') ->
  (forall o ob, In (o,ob) (objt sg) -> o <= nid sg) ->
  let g' := atom (SObj v t) e g sg (decl_obj e v i t) sg' in
  Wk g' tr (decl_obj e v i t) sg' O /\ nv g <= nv g' /\ vm g' = adel (vm g) v /\ vstack g' = vstack g ++ [alook (vm g) v].
Proof.
  intros g tr e sg sg' O v t i W M Hn g'. unfold g'. cbn [atom]. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull].
  split; [|split; [cbn; lia|split; reflexivity]].
  unfold mkobj in M. injection M as <- <-.
  assert (P : Permutation (objs (gset g (adel (vm g) v) (vstack g ++ [alook (vm g) v]))) (objs g)).
  { unfold objs. cbn [gset vm vstack]. rewrite somes_app. destruct (alook (vm g) v) as [c|] eqn:E.
    - cbn [somes flat_map app]. eapply perm_trans; [apply Permutation_app_head; apply Permutation_app_comm|]. cbn [app].
      eapply perm_trans; [apply Permutation_sym; apply Permutation_middle|].
      change (c :: map snd (adel (vm g) v) ++ somes (vstack g)) with ((c :: map snd (adel (vm g) v)) ++ somes (vstack g)).
      apply Permutation_app_tail. apply perm_take; assumption.
    - cbn [somes flat_map app]. rewrite app_nil_r, (adel_none _ _ E). reflexivity. }
  assert (Sub : forall h, In h (h_cells {| clk := clk sg; objt := aset (objt sg) (S (nid sg)) (mkObj true [] 0 true []); nid := S (nid sg); gid := gid sg; litid := litid sg;
      leases := leases sg; nl := nl sg; Sem.uses := Sem.uses sg; Sem.writes := Sem.writes sg; dang := dang sg; prem := prem sg; Sem.ch := Sem.ch sg; nm := nm sg; dangx := dangx sg; otys := aset (otys sg) (S (nid sg)) t |}) -> In h (h_cells sg)).
  { intros h I. apply in_cells in I. destruct I as (o&ob&ky&x&J&A&K&->). cbn [objt] in J. destruct Wh as [N _].
    destruct (in_aset _ _ _ _ _ N J) as [[_ ->]|[_ J']]; [destruct K|]. apply in_cells. exists o, ob, ky, x. auto. }
  unfold Wk. cbn [decl_obj decl]. constructor.
  - exact Wb.
  - exact Wg.
  - eapply rep_incl; [exact Wr|]. intros h I. cbn [gset vm vstack decl_obj decl] in I |- *. rewrite (hidden_app _ _ _ _ Wal) in I.
    apply in_app_or in I. destruct I as [I|I]; [|apply in_app_or in I; destruct I as [I|I]; [apply in_app_or in I; destruct I as [I|I]|apply in_app_or in I; destruct I as [I|I]]].
    + apply in_or_app. left. apply in_frame in I. destruct I as (u&x&J&->). cbn [ev] in J. destruct (in_adel _ _ _ _ Wev J) as [Ne K].
      apply in_frame. exists u, x. split; [exact K|]. unfold vp, vc_. rewrite alook_adel by exact Wvm. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity.
    + apply in_or_app. right. apply in_or_app. left. exact I.
    + apply in_or_app. left. unfold hidden_of in I. cbn [dsv] in I. destruct (alook (ev e) v) as [x|] eqn:E; [|destruct I]. destruct I as [<-|[]].
      apply in_frame. exists v, x. split; [apply alook_some_in; exact E|]. unfold vp, vc_. destruct (vc_in _ _ (Wkeys _ (key_alook _ _ _ E))) as [_ A]. rewrite A. reflexivity.
    + apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. apply Sub. exact I.
    + apply in_or_app. right. apply in_or_app. right. apply in_or_app. right. exact I.
  - destruct Wh as [N C]. split; cbn [objt]; [apply nodup_aset; exact N|]. intros o ob J. destruct (in_aset _ _ _ _ _ N J) as [[_ ->]|[_ J']]; [constructor|eauto].
  - cbn [gset vstack]. apply Forall2_app; [exact Wal|]. constructor; [|constructor]. intros x E. unfold hidden_of in E. cbn [dsv] in E.
    destruct (vc_in _ _ (Wkeys _ (key_alook _ _ _ E))) as [_ A]. eauto.
  - intros u I. cbn [gset vm ev] in *. destruct (nodup_adel (ev e) v Wev) as [_ K]. destruct (K _ I) as [Ne J].
    destruct (vc_in _ _ (Wkeys _ J)) as [_ A]. eapply key_alook. rewrite alook_adel by exact Wvm. rewrite (proj2 (Nat.eqb_neq _ _)) by congruence. exact A.
  - cbn [ev]. apply nodup_adel. exact Wev.
  - cbn [gset vm]. apply nodup_adel. exact Wvm.
  - exact (nodup_perm _ _ P Wobjs).
  - intros c I. apply (Permutation_in _ P) in I. cbn [gset nv]. apply Wlt. exact I.
  - exact Wpos.
  - intros h I. destruct (Wrest _ I) as (c&Q&L&N). exists c. split; [exact Q|]. split; [exact L|]. intros J. apply (Permutation_in _ P) in J. contradiction.
  - intros q w Ev L. pose proof (Wfull q w Ev L) as I. apply cp_out in I as (o&ob&k&x&J&A&K&->). apply cp_in with ob x; [|exact A|exact K].
    cbn [objt]. apply in_aset_keeps; [exact J|]. pose proof (Hn _ _ J). lia.
Qed.

(* ---------- the end of an object ---------- *)
Lemma killed : forall i s s', heap_ok s -> kill i s = (Some tt, s') -> heap_ok s' /\ (forall h, In h (h_cells s') -> In h (h_cells s) /\ fst (fst h) <> oobj i).
Proof.
  intros i s s' H K. split; [unfold kill in K; eapply heap_mod; eauto|]. intros h I. destruct H as [N C]. unfold kill, modobj in K.
  destruct (alook (objt s) i) as [ob|] eqn:E; [|discriminate]. injection K as <-. apply in_cells in I. destruct I as (o&ob'&ky&x&J&A&K'&->). cbn [objt] in J.
  destruct (in_aset _ _ _ _ _ N J) as [[_ ->]|[Ne J']]; [discriminate A|]. split; [apply in_cells; exists o, ob', ky, x; auto|]. cbn [fst]. unfold oobj. lia. Qed.
(** the objects of the bindings when one declaration is undone *)
Lemma perm_unbind : forall (m:list (nat*nat)) v o os, NoDup (map fst m) ->
  Permutation (somes [alook m v] ++ map snd (restore m v o) ++ somes os) (map snd m ++ somes (os ++ [o])).
Proof.
  intros m v o os N. rewrite somes_app. destruct o as [c|]; cbn [restore].
  - rewrite app_assoc. eapply perm_trans; [apply Permutation_app_tail; apply Permutation_app_comm|].
    eapply perm_trans; [apply Permutation_app_tail; apply perm_set; exact N|]. cbn [somes flat_map app].
    eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head. rewrite Permutation_app_comm. reflexivity.
  - cbn [somes flat_map app]. rewrite !app_nil_r. destruct (alook m v) as [c0|] eqn:A.
    + cbn [app]. change (c0 :: map snd (adel m v) ++ somes os) with ((c0 :: map snd (adel m v)) ++ somes os). apply Permutation_app_tail. apply perm_take; assumption.
    + rewrite (adel_none _ _ A). reflexivity.
Qed.
Lemma emit_two : forall g a b, emit (emit g a) b = emit g (a ++ b).
Proof. intros. unfold emit. cbn [evs vm vstack nv rslot bks]. rewrite rev_app_distr, app_assoc, fold_left_app. reflexivity. Qed.
Lemma emit_none : forall g, emit g [] = g.
Proof. intros g. destruct g. reflexivity. Qed.
Lemma gunbind_emit : forall g l v, gunbind (emit g l) v = emit (gunbind g v) l.
Proof. intros. unfold gunbind. change (vstack (emit g l)) with (vstack g). destruct (rev (vstack g)); reflexivity. Qed.
(** the cells of bindings that are no longer held end *)
Lemma var_end : forall g tr e ds sg O c, Wc g tr e ds sg O -> ~ In c (objs g) -> (forall h, In h O -> fst h <> vplace c) ->
  Wc (emit g [EEnd (vobj c)]) (tr ++ [EEnd (vobj c)]) e ds sg O.
Proof.
  intros g tr e ds sg O c W Nc No. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull].
  assert (Ne : forall c0, c0 <> c -> fst (vplace c0) <> vobj c) by (intros c0 D E; unfold vplace, vobj in E; cbn in E; lia).
  destruct (end_rep tr (vobj c) (h_frame e (vm g) ++ h_hidden ds (vstack g) ++ h_cells sg ++ O) (h_frame e (vm g) ++ h_hidden ds (vstack g) ++ h_cells sg ++ O) Wg Wr) as [G' R'].
  { intros h I. split; [exact I|]. rewrite !in_app_iff in I. destruct I as [I|[I|[I|I]]].
    - apply in_frame in I. destruct I as (u&x&J&->). cbn [fst vp vplace]. apply (Ne (vc_ (vm g) u)). intros Q. apply Nc. rewrite <- Q.
      unfold objs. apply in_or_app. left. apply vc_in. apply Wkeys. apply in_map_iff. exists (u,x). auto.
    - destruct (in_hidden _ _ _ Wal I) as (d&c0&x&_&S&_&->). cbn [fst]. apply Ne. intros Q. apply Nc. rewrite <- Q.
      unfold objs. apply in_or_app. right. apply in_somes. exact S.
    - apply in_cells in I. destruct I as (o&ob&k&x&_&_&_&->). cbn [fst eloc]. unfold oobj, vobj. lia.
    - destruct (Wrest _ I) as (c0&Q&_). rewrite Q. apply Ne. intros E. apply (No _ I). rewrite Q, E. reflexivity. }
  constructor; auto. apply books_emit. exact Wb.
  apply fc_keep with sg; [exact Wfull|apply ek_end|auto].
Qed.
Lemma var_ends : forall L g tr e ds sg O, Wc g tr e ds sg O -> (forall c, In c L -> ~ In c (objs g) /\ (forall h, In h O -> fst h <> vplace c)) ->
  Wc (emit g (map (fun c => EEnd (vobj c)) L)) (tr ++ map (fun c => EEnd (vobj c)) L) e ds sg O.
Proof.
  induction L as [|c L IH]; intros g tr e ds sg O W H.
  - cbn [map]. rewrite app_nil_r, emit_none. exact W.
  - cbn [map]. destruct (H c (or_introl eq_refl)) as [Nc No]. pose proof (var_end _ _ _ _ _ _ _ W Nc No) as W1.
    pose proof (IH _ _ _ _ _ _ W1 (fun c0 I => H c0 (or_intror I))) as W2. rewrite emit_two, <- app_assoc in W2. exact W2.
Qed.

(** the end of one object: events, books, everything kept *)
Lemma end_object : forall g tr e ds sg sg' O oid, Wc g tr e ds sg O -> kill oid sg = (Some tt, sg') ->
  Wc (emit g [EEnd (oobj oid)]) (tr ++ [EEnd (oobj oid)]) e ds sg' O.
Proof.
  intros g tr e ds sg sg' O oid W K. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull].
  destruct (killed _ _ _ Wh K) as [Wh' Sub].
  destruct (end_rep tr (oobj oid) (h_frame e (vm g) ++ h_hidden ds (vstack g) ++ h_cells sg ++ O) (h_frame e (vm g) ++ h_hidden ds (vstack g) ++ h_cells sg' ++ O) Wg Wr) as [G' R'].
  { assert (Odd : forall c, fst (vplace c) <> oobj oid) by (intros c E; unfold vplace, vobj, oobj in E; cbn in E; lia).
    intros h I. rewrite !in_app_iff in I |- *. destruct I as [I|[I|[I|I]]].
    - split; [left; exact I|]. apply in_frame in I. destruct I as (u&x&_&->). apply Odd.
    - split; [right; left; exact I|]. destruct (in_hidden _ _ _ Wal I) as (d&c&x&_&_&_&->). apply Odd.
    - destruct (Sub _ I) as [J N]. split; [right; right; left; exact J|exact N].
    - split; [right; right; right; exact I|]. destruct (Wrest _ I) as (c&Q&_). rewrite Q. apply Odd. }
  constructor; auto. apply books_emit. exact Wb.
  intros q w Ev L. pose proof (ek_end _ _ q w Ev L) as L0. apply (killed_places _ _ _ (proj1 Wh) K q (Wfull q w Ev L0)).
  intros Q. rewrite mem_snoc in L. cbn [exec1 sm] in L. rewrite look_wipe in L.
  replace (isunder (oobj oid, []) q) with true in L; [discriminate L|]. unfold isunder, under. cbn [fst]. rewrite <- Q, Nat.eqb_refl. reflexivity.
Qed.

(* ---------- leaving a scope ---------- *)
Definition undo (m:list (nat*nat)) (ds:list dent) (os:list (option nat)) : list (nat*nat) :=
  fold_right (fun p acc => restore acc (dn (fst p)) (snd p)) m (combine ds os).
Definition leq (a b:list (nat*nat)) : Prop := forall v, alook a v = alook b v.
(** one declaration undone *)
Lemma unbind_one : forall g tr e1 ds d sg O os o,
  Wc g tr e1 (ds ++ [d]) sg O -> vstack g = os ++ [o] -> length ds = length os ->
  Wc (gunbind g (dn d)) tr (unbind e1 d) ds sg O /\ vm (gunbind g (dn d)) = restore (vm g) (dn d) o /\ vstack (gunbind g (dn d)) = os /\ nv (gunbind g (dn d)) = nv g.
Proof.
  intros g tr e1 ds d sg O os o W Vs Len. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull].
  assert (Gu : gunbind g (dn d) = gset g (restore (vm g) (dn d) o) os).
  { unfold gunbind. rewrite Vs, rev_app_distr. cbn [rev app]. rewrite rev_involutive. reflexivity. }
  rewrite Gu. split; [|split; [reflexivity|split; reflexivity]].
  rewrite Vs in Wal. assert (Al : Forall2 al ds os /\ al d o).
  { apply Forall2_app_inv_l in Wal. destruct Wal as (s1&s2&A&B&Q). inversion B as [|? ? ? ? B1 B2]; subst. inversion B2; subst.
    apply app_inj_tail in Q. destruct Q as [-> ->]. auto. }
  destruct Al as [Al Ad].
  assert (Hid : h_hidden (ds ++ [d]) (vstack g) = h_hidden ds os ++ match dsv d with Some x => [(vplace (match o with Some c => c | None => 0 end), x)] | None => [] end).
  { rewrite Vs. apply hidden_app. exact Al. }
  assert (Perm : exists dropped, Permutation (dropped ++ (map snd (restore (vm g) (dn d) o) ++ somes os)) (objs g)).
  { unfold objs. rewrite Vs, somes_app. destruct o as [c|]; cbn [restore].
    - exists (somes [alook (vm g) (dn d)]).
      eapply perm_trans; [apply Permutation_app_comm|]. rewrite <- app_assoc.
      eapply perm_trans; [apply Permutation_app_head; apply Permutation_app_comm|]. rewrite app_assoc.
      eapply perm_trans; [apply Permutation_app_tail; apply perm_set; exact Wvm|].
      cbn [somes flat_map app]. eapply perm_trans; [|apply Permutation_app_head; apply Permutation_app_comm]. cbn [app]. apply Permutation_middle.
    - destruct (alook (vm g) (dn d)) as [c0|] eqn:E.
      + exists [c0]. cbn [somes flat_map app]. rewrite app_nil_r.
        change (c0 :: map snd (adel (vm g) (dn d)) ++ somes os) with ((c0 :: map snd (adel (vm g) (dn d))) ++ somes os).
        apply Permutation_app_tail. apply perm_take; assumption.
      + exists []. cbn [somes flat_map app]. rewrite app_nil_r, (adel_none _ _ E). reflexivity. }
  destruct Perm as [dr P].
  assert (Sub : forall c, In c (map snd (restore (vm g) (dn d) o) ++ somes os) -> In c (objs g)).
  { intros c I. eapply Permutation_in; [exact P|]. apply in_or_app. right. exact I. }
  assert (Lk : forall u, alook (restore (vm g) (dn d) o) u = if Nat.eqb (dn d) u then o else alook (vm g) u).
  { intros u. destruct o as [c|]; cbn [restore]; [apply alook_aset|apply alook_adel; exact Wvm]. }
  assert (Ev : forall u x, In (u,x) (ev (unbind e1 d)) -> (u = dn d /\ dsv d = Some x) \/ (u <> dn d /\ In (u,x) (ev e1))).
  { intros u x I. unfold unbind in I. cbn [ev] in I. destruct (dsv d) as [y|]; cbn [restore] in I.
    - destruct (in_aset _ _ _ _ _ Wev I) as [[-> ->]|[N J]]; auto.
    - destruct (in_adel _ _ _ _ Wev I); auto. }
  assert (Kv : forall u, In u (map fst (ev (unbind e1 d))) -> In u (map fst (restore (vm g) (dn d) o))).
  { intros u I. apply in_map_iff in I. destruct I as [[a x] [<- I]]. cbn [fst]. destruct (Ev _ _ I) as [[-> E]|[N J]].
    - destruct (Ad _ E) as [c Q]. eapply key_alook. rewrite Lk, Nat.eqb_refl. exact Q.
    - destruct (vc_in (vm g) a) as [_ A]; [apply Wkeys; apply in_map_iff; exists (a,x); auto|].
      eapply key_alook. rewrite Lk, (proj2 (Nat.eqb_neq _ _)) by congruence. exact A. }
  constructor.
  - exact Wb.
  - exact Wg.
  - eapply rep_incl; [exact Wr|]. intros h I. cbn [gset vm vstack] in I. rewrite Hid. apply in_app_or in I. destruct I as [I|I].
    + apply in_frame in I. destruct I as (u&x&J&->). destruct (Ev _ _ J) as [[-> E]|[N K]].
      * apply in_or_app. right. apply in_or_app. left. apply in_or_app. right. rewrite E. left.
        unfold vp, vc_. rewrite Lk, Nat.eqb_refl. reflexivity.
      * apply in_or_app. left. apply in_frame. exists u, x. split; [exact K|]. unfold vp, vc_. rewrite Lk, (proj2 (Nat.eqb_neq _ _)) by congruence. reflexivity.
    + apply in_or_app. right. apply in_app_or in I. apply in_or_app. destruct I as [I|I]; [left; apply in_or_app; left; exact I|right; exact I].
  - exact Wh.
  - cbn [gset vstack]. exact Al.
  - exact Kv.
  - unfold unbind. cbn [ev]. destruct (dsv d); cbn [restore]; [apply nodup_aset; exact Wev|apply nodup_adel; exact Wev].
  - cbn [gset vm]. destruct o; cbn [restore]; [apply nodup_aset; exact Wvm|apply nodup_adel; exact Wvm].
  - unfold objs. cbn [gset vm vstack]. assert (N : NoDup (dr ++ (map snd (restore (vm g) (dn d) o) ++ somes os))) by (eapply nodup_perm; [exact P|exact Wobjs]).
    apply nodup_app_l in N. tauto.
  - intros c I. apply Wlt, Sub. exact I.
  - exact Wpos.
  - intros h I. destruct (Wrest _ I) as (c&Q&L&N). exists c. split; [exact Q|]. split; [exact L|]. intros J. apply N, Sub. exact J.
  - exact Wfull.
Qed.

(** the two folds of a scope exit, the run's and the trace's *)
Definition kstep (d:dent) (e:env) : M env :=
  match alook (eo e) (dn d) with Some oid => _ <- kill oid ;; mret (unbind e d) | None => mret (unbind e d) end.
Definition gstep (a:env*ghost) (d:dent) : env*ghost :=
  let '(e1,g1) := a in
  let g2 := match alook (eo e1) (dn d) with Some oid => emit g1 [EEnd (oobj oid)] | None => g1 end in
  let g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end in
  (unbind e1 d, gunbind g3 (dn d)).
Lemma leq_restore : forall a b v o, NoDup (map fst a) -> NoDup (map fst b) -> leq a b -> leq (restore a v o) (restore b v o).
Proof. intros a b v o Na Nb L u. destruct o; cbn [restore]; [rewrite !alook_aset; destruct (Nat.eqb v u); auto|rewrite !alook_adel by assumption; destruct (Nat.eqb v u); auto]. Qed.
Lemma nodup_restore : forall (a:list (nat*nat)) v o, NoDup (map fst a) -> NoDup (map fst (restore a v o)).
Proof. intros a v o N. destruct o; cbn [restore]; [apply nodup_aset; exact N|apply nodup_adel; exact N]. Qed.
Lemma undo_snoc : forall m ds d os o, length ds = length os -> undo m (ds ++ [d]) (os ++ [o]) = undo (restore m (dn d) o) ds os.
Proof. intros m ds d os o L. unfold undo. assert (C : combine (ds ++ [d]) (os ++ [o]) = combine ds os ++ [(d,o)]).
  { revert os L. induction ds as [|x ds IH]; intros [|y os] L; try discriminate; [reflexivity|]. cbn. f_equal. apply IH. injection L. auto. }
  rewrite C, fold_right_app. reflexivity. Qed.
Theorem scope_exit : forall ents base os g tr e1 sg O ef sf,
  Wc g tr e1 (base ++ ents) sg O -> length base <= length (vstack g) -> vstack g = firstn (length base) (vstack g) ++ os -> length os = length ents ->
  mfold kstep (rev ents) e1 sg = (Some ef, sf) ->
  exists g' tr', fold_left gstep (rev ents) (e1, g) = (ef, g') /\ Wc g' (tr ++ tr') ef base sf O /\ vm g' = undo (vm g) ents os
    /\ vstack g' = firstn (length base) (vstack g) /\ nv g' = nv g /\ decl ef = decl e1 /\ eret ef = eret e1.
Proof.
  induction ents as [|d es IH] using rev_ind; intros base os g tr e1 sg O ef sf W Lb Vs Lo H.
  - destruct os; [|discriminate]. cbn [rev mfold] in H. unfold mret in H. injection H as <- <-. rewrite app_nil_r in W, Vs.
    exists g, []. rewrite app_nil_r. cbn [rev fold_left]. split; [reflexivity|]. split; [exact W|].
    split; [reflexivity|]. split; [exact Vs|repeat split].
  - rewrite rev_app_distr in H |- *. cbn [rev app] in H |- *. rewrite app_length in Lo. cbn in Lo.
    assert (exists os' o, os = os' ++ [o]) as (os'&o&->).
    { destruct os as [|a os] using rev_ind; [cbn in Lo; lia|]. eauto. }
    rewrite app_length in Lo. cbn in Lo. assert (Lo' : length os' = length es) by lia.
    set (pre := firstn (length base) (vstack g)) in *.
    assert (Lp : length pre = length base) by (unfold pre; apply firstn_length_le; exact Lb).
    cbn [mfold] in H. unfold mbind in H. destruct (kstep d e1 sg) as [[e2|] s2] eqn:K; [|discriminate].
    rewrite app_assoc in W.
    assert (V1 : vstack g = (pre ++ os') ++ [o]) by (rewrite <- app_assoc; exact Vs).
    assert (L1 : length (base ++ es) = length (pre ++ os')) by (rewrite !app_length; lia).
    assert (St : exists g2 tr2, Wc g2 (tr ++ tr2) e1 ((base ++ es) ++ [d]) s2 O /\ e2 = unbind e1 d /\ vm g2 = vm g /\ vstack g2 = vstack g /\ nv g2 = nv g
                /\ match alook (eo e1) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end = g2).
    { unfold kstep in K. destruct (alook (eo e1) (dn d)) as [oid|].
      - unfold mbind in K. destruct (kill oid sg) as [[[]|] s1] eqn:Kl; [|discriminate]. unfold mret in K. injection K as <- <-.
        exists (emit g [EEnd (oobj oid)]), [EEnd (oobj oid)]. split; [apply (end_object _ _ _ _ _ _ _ _ W Kl)|]. repeat split; reflexivity.
      - unfold mret in K. injection K as <- <-. exists g, []. rewrite app_nil_r. split; [exact W|]. repeat split; reflexivity. }
    destruct St as (g2&tr2&W2&->&Vm2&Vs2&Nv2&G2eq).
    destruct (unbind_one g2 (tr ++ tr2) e1 (base ++ es) d s2 O (pre ++ os') o W2 ltac:(rewrite Vs2; exact V1) L1) as (W3&Vm3&Vs3&Nv3).
    assert (St2 : exists g4 tr4, Wc g4 ((tr ++ tr2) ++ tr4) (unbind e1 d) (base ++ es) s2 O /\ vm g4 = vm (gunbind g2 (dn d)) /\ vstack g4 = vstack (gunbind g2 (dn d))
                 /\ nv g4 = nv (gunbind g2 (dn d)) /\ gstep (e1,g) d = (unbind e1 d, g4)).
    { assert (Q2 : gstep (e1,g) d = (unbind e1 d, gunbind (match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end) (dn d))).
      { unfold gstep. cbv zeta. rewrite G2eq. reflexivity. }
      destruct (alook (vm g2) (dn d)) as [c|] eqn:Ac.
      2:{ exists (gunbind g2 (dn d)), []. rewrite app_nil_r. auto. }
      assert (Nn : ~ In c (objs (gunbind g2 (dn d)))).
      { pose proof (w_objs _ _ _ _ _ _ W2) as Nd. unfold objs in Nd. rewrite Vs2, V1 in Nd.
        pose proof (perm_unbind (vm g2) (dn d) o (pre ++ os') (w_vm _ _ _ _ _ _ W2)) as P. rewrite Ac in P.
        apply Permutation_sym in P. pose proof (Permutation_NoDup P Nd) as Nd'. cbn [somes flat_map app] in Nd'. inversion Nd' as [|? ? N1 _]; subst.
        unfold objs. rewrite Vm3, Vs3. exact N1. }
      exists (emit (gunbind g2 (dn d)) [EEnd (vobj c)]), [EEnd (vobj c)]. split.
      { apply var_end; [exact W3|exact Nn|]. intros h I E. destruct (w_rest _ _ _ _ _ _ W2 _ I) as (c'&Qc&_&N'). rewrite Qc in E. unfold vplace, vobj in E. injection E as E.
        assert (c' = c) by lia. subst c'. apply N'. unfold objs. apply in_or_app. left. apply alook_some_in in Ac. apply in_map_iff. exists (dn d, c). auto. }
      repeat (split; [reflexivity|]). rewrite Q2, gunbind_emit. reflexivity. }
    destruct St2 as (g4&tr4&W4_&Vm4_&Vs4_&Nv4_&Gs2).
    cbn [fold_left]. rewrite Gs2.
    assert (Vs3' : vstack g4 = pre ++ os') by congruence.
    assert (Lb3 : length base <= length (vstack g4)) by (rewrite Vs3', app_length; lia).
    assert (Pre3 : firstn (length base) (vstack g4) = pre). { rewrite Vs3', <- Lp, firstn_app, Nat.sub_diag, firstn_all. cbn. apply app_nil_r. }
    destruct (IH base os' g4 ((tr ++ tr2) ++ tr4) (unbind e1 d) s2 O ef sf W4_ Lb3 ltac:(rewrite Pre3; exact Vs3') Lo' H) as (g'&tr3&F&W4&Vm4&Vs4&Nv4&D4&R4).
    exists g', (tr2 ++ tr4 ++ tr3). rewrite !app_assoc. split; [exact F|]. split; [rewrite <- ?app_assoc in W4 |- *; exact W4|]. split.
    { rewrite Vm4, Vm4_, Vm3, Vm2. symmetry. apply undo_snoc. lia. }
    split; [rewrite Vs4, Pre3; reflexivity|]. split; [congruence|]. split; [exact D4|exact R4].
Qed.

Record Ext (g:ghost) (e:env) (g':ghost) (e':env) (ents:list dent) (olds:list (option nat)) : Prop := {
  x_decl : decl e' = decl e ++ ents; x_stack : vstack g' = vstack g ++ olds; x_len : length ents = length olds;
  x_vm : leq (undo (vm g') ents olds) (vm g) }.

Lemma wk_heap : forall g tr e sg sg' O, objt sg' = objt sg -> Wk g tr e sg O -> Wk g tr e sg' O.
Proof. intros g tr e sg sg' O E W. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull]. constructor; auto.
  - rewrite (cells_same _ _ E). exact Wr.
  - eapply heap_same; eauto.
  - apply fc_heap with sg; [exact Wfull|exact E]. Qed.
Lemma wk_snap : forall g tr e sg O e1 s1, Wk g tr e sg O -> Wk (snapshot e1 s1 g) tr e sg O.
Proof. intros g tr e sg O e1 s1 W. destruct W as [Wb Wg Wr Wh Wal Wkeys Wev Wvm Wobjs Wlt Wpos Wrest Wfull]. constructor; auto. Qed.
Lemma undo_app : forall m a b oa ob, length a = length oa -> undo m (a ++ b) (oa ++ ob) = undo (undo m b ob) a oa.
Proof. intros m a b oa ob L. unfold undo. assert (C : combine (a ++ b) (oa ++ ob) = combine a oa ++ combine b ob).
  { revert oa L. induction a as [|x a IH]; intros [|y oa] L; try discriminate; [reflexivity|]. cbn. f_equal. apply IH. injection L. auto. }
  rewrite C, fold_right_app. reflexivity. Qed.
Lemma undo_nodup : forall ds os m, NoDup (map fst m) -> NoDup (map fst (undo m ds os)).
Proof. intros ds os m N. unfold undo. induction (combine ds os) as [|p l IH]; cbn; [exact N|]. apply nodup_restore. exact IH. Qed.
Lemma undo_leq : forall ds os a b, NoDup (map fst a) -> NoDup (map fst b) -> leq a b -> leq (undo a ds os) (undo b ds os).
Proof. intros ds os a b Na Nb L. unfold undo. induction (combine ds os) as [|p l IH]; cbn; [exact L|].
  apply leq_restore; [exact (undo_nodup _ _ _ Na) || idtac|exact (undo_nodup _ _ _ Nb) || idtac|exact IH].
  - clear IH. induction l as [|q l IHl]; cbn; [exact Na|apply nodup_restore; exact IHl].
  - clear IH. induction l as [|q l IHl]; cbn; [exact Nb|apply nodup_restore; exact IHl]. Qed.
Lemma ext_refl : forall g e g' e', decl e' = decl e -> vstack g' = vstack g -> leq (vm g') (vm g) -> Ext g e g' e' [] [].
Proof. intros g e g' e' D V L. constructor; [rewrite app_nil_r; exact D|rewrite app_nil_r; exact V|reflexivity|exact L]. Qed.
Lemma ext_trans : forall g e g1 e1 g2 e2 a oa b ob, Ext g e g1 e1 a oa -> Ext g1 e1 g2 e2 b ob -> NoDup (map fst (vm g1)) -> NoDup (map fst (vm g2)) ->
  Ext g e g2 e2 (a ++ b) (oa ++ ob).
Proof. intros g e g1 e1 g2 e2 a oa b ob [D1 V1 L1 M1] [D2 V2 L2 M2] N1 N2. constructor.
  - rewrite D2, D1, app_assoc. reflexivity.
  - rewrite V2, V1, app_assoc. reflexivity.
  - rewrite !app_length. lia.
  - rewrite undo_app by exact L1. intros v. rewrite (undo_leq a oa (undo (vm g2) b ob) (vm g1) (undo_nodup _ _ _ N2) N1 M2 v). apply M1. Qed.
Lemma wk_len : forall g tr e sg O, Wk g tr e sg O -> length (decl e) = length (vstack g).
Proof. intros g tr e sg O W. exact (Forall2_length (w_al _ _ _ _ _ _ W)). Qed.
Lemma leq_keys : forall a b v, leq a b -> In v (map fst b) -> In v (map fst a).
Proof. intros a b v L I. destruct (alook_key _ _ I) as [c E]. rewrite <- (L v) in E. eapply key_alook; eauto. Qed.
Lemma kill_decl_eq : forall e n0 s, kill_decl e n0 s =
  match mfold kstep (rev (skipn n0 (decl e))) e s with
  | (Some ef, sf) => (Some (mkEnv7 (ev ef) (eo ef) (firstn n0 (decl ef)) (ewhy ef) (eti ef) (ert ef)), sf)
  | (None, sf) => (None, sf) end.
Proof. reflexivity. Qed.
Lemma gkill_eq : forall e n0 g, gkill e n0 g = snd (fold_left gstep (rev (skipn n0 (decl e))) (e,g)).
Proof. reflexivity. Qed.

(* ---------- what is recorded stays valid, whatever happens ---------- *)
Definition GoodExt (g:ghost) (tr:trace) (g':ghost) : Prop := exists tr', books g' (tr ++ tr') /\ Good (tr ++ tr').
Lemma ge_refl : forall g tr, books g tr -> Good tr -> GoodExt g tr g.
Proof. intros g tr B G. exists []. rewrite app_nil_r. auto. Qed.
Lemma ge_trans : forall g tr g1 tr1 g2, GoodExt g1 (tr ++ tr1) g2 -> GoodExt g tr g2.
Proof. intros g tr g1 tr1 g2 (t&B&G). exists (tr1 ++ t). rewrite app_assoc. auto. Qed.
Lemma ge_wk : forall g tr e sg O tr1, Wk g (tr ++ tr1) e sg O -> GoodExt g tr g.
Proof. intros g tr e sg O tr1 W. exists tr1. split; [exact (w_books _ _ _ _ _ _ W)|exact (w_good _ _ _ _ _ _ W)]. Qed.
Lemma good_adopt : forall g tr q x p o, books g tr -> Good tr -> books (adopt g q x p o) (tr ++ [EAdopt q x p o]) /\ Good (tr ++ [EAdopt q x p o]).
Proof. intros g tr q x p o B G. split; [apply (books_adopt g q x p o tr B)|]. apply good_snoc; [exact G| |discriminate]. cbn. intros lc0 []. Qed.
(** a load records only valid events, whether or not anything is held where it loads *)
Lemma good_tload : forall g tr lc0 g2 lc2, tload g lc0 = (g2,lc2) -> books g tr -> Good tr -> GoodExt g tr g2.
Proof.
  intros g tr lc0 g2 lc2 E B G. unfold tload in E. destruct (evl (tst (bks g)) lc0) as [[q ds]|] eqn:Ev; [|injection E as <- _; apply ge_refl; assumption].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection E as <- _; apply ge_refl; assumption].
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc0) | None => false end); [injection E as <- _; apply ge_refl; assumption|].
  match type of E with (if ?c then _ else _) = _ => destruct c end.
  - injection E as <- _. match goal with |- GoodExt _ _ (adopt ?gg ?qq ?x ?p ?o) => destruct (good_adopt gg tr qq x p o B G) end. eexists; split; eassumption.
  - unfold gfresh in E. injection E as <- _. set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) in *.
    set (x := match nth_error (rev (evs g)) y with Some (EMake _ _ x) | Some (EWild _ x _) | Some (EAdopt _ x _ _) | Some (EPut _ x _) => x | _ => TS end) in *.
    assert (B1 : books g1 tr) by exact B. pose proof (books_emit g1 (cut_evs lc0 q x (dsm (tst (bks g)) y)) tr B1) as B2.
    assert (G2 : Good (tr ++ cut_evs lc0 q x (dsm (tst (bks g)) y))).
    { assert (Gr : Good (tr ++ [ERead lc0])); [|unfold cut_evs; destruct (tx x); [|exact Gr]; rewrite <- (app_assoc tr [ERead lc0] [EPut _ _ _]) || change (ERead lc0 :: ?l) with ([ERead lc0] ++ l); rewrite app_assoc; apply good_snoc; [exact Gr|intros l []|discriminate]].
      apply good_snoc; [exact G| |discriminate]. cbn. intros l [<-|[]]. destruct B as (_&S&_). rewrite <- S, Ev. discriminate. }
    match goal with |- GoodExt _ _ (adopt ?gg ?qq ?x ?p ?o) => destruct (good_adopt gg _ qq x p o B2 G2) as [B3 G3] end.
    match type of G3 with Good ((_ ++ ?a) ++ ?b) => exists (a ++ b) end. rewrite app_assoc. split; assumption.
Qed.
Lemma good_tres : forall e pl g sg g' l r s tr, tres e g pl sg = (g', l, r, s) -> books g tr -> Good tr -> GoodExt g tr g'.
Proof.
  intros e pl. induction pl as [o p|v p|c IH p]; intros g sg g' l r s tr E B G; cbn [tres] in E.
  - injection E as <- _ _ _. apply ge_refl; assumption.
  - injection E as <- _ _ _. apply ge_refl; assumption.
  - destruct (tres e g c sg) as [[[g1 lc1] r1] s1] eqn:T. destruct (IH _ _ _ _ _ _ _ T B G) as (t1&B1&G1).
    destruct r1 as [[l1 o1]|]; [|injection E as <- _ _ _; exists t1; auto].
    destruct (cellv s1 l1) as [[|k0 [o0 q0] lam0 f0]|]; try (injection E as <- _ _ _; exists t1; auto; fail).
    destruct k0; try (injection E as <- _ _ _; exists t1; auto; fail);
    (destruct (tload g1 lc1) as [g2 lc2] eqn:Tl; injection E as <- _ _ _; destruct (good_tload _ _ _ _ _ Tl B1 G1) as (t2&B2&G2);
     exists (t1 ++ t2); rewrite app_assoc; auto).
Qed.
Lemma evl_longest : forall s o sp k, evl s (longest s o sp k) <> None.
Proof. intros s o sp. induction k as [|k IH]; cbn [longest]; [discriminate|]. destruct (evl s (o, firstn (S k) sp)) eqn:E; [rewrite E; discriminate|exact IH]. Qed.
Lemma good_reads : forall s ls tr, Good tr -> s = Trace.st tr (length tr) -> Good (tr ++ map (read_of s) ls).
Proof.
  intros s ls. induction ls as [|l0 ls IH]; intros tr G E; cbn [map]; [rewrite app_nil_r; exact G|].
  change (read_of s l0 :: map (read_of s) ls) with ([read_of s l0] ++ map (read_of s) ls). rewrite app_assoc. apply IH.
  - apply good_snoc; [exact G| |discriminate]. unfold read_of. cbn. intros l [<-|[]]. rewrite <- E. apply evl_longest.
  - rewrite state_snoc, <- E. reflexivity.
Qed.
Lemma good_tstuck : forall s e g sg tr, books g tr -> Good tr -> GoodExt g tr (tstuck s e g sg).
Proof.
  intros s e g sg tr B G. unfold tstuck. destruct (stuck_loci s e g sg) as [g1 ls] eqn:L.
  assert (P : GoodExt g tr g1).
  { assert (Q : forall pl g1' lc0 r s1, tplace e g pl sg = (g1', lc0, r, s1) -> GoodExt g tr g1').
    { intros pl g1' lc0 r s1 T. exact (good_tres _ _ _ _ _ _ _ _ _ T B G). }
    destruct s; cbn [stuck_loci] in L; try (injection L as <- _; apply ge_refl; assumption);
      match type of L with context [tplace e g ?pl sg] => destruct (tplace e g pl sg) as [[[g1' lc0] r] s1] eqn:T; injection L as <- _; exact (Q _ _ _ _ _ T) end. }
  destruct P as (t1&B1&G1). exists (t1 ++ map (read_of (tstate g1)) ls). rewrite app_assoc. split; [apply books_emit; exact B1|].
  apply good_reads; [exact G1|]. unfold tstate. destruct B1 as (_&S&_). exact S.
Qed.
Lemma good_gstep : forall ents g e tr, books g tr -> Good tr -> GoodExt g tr (snd (fold_left gstep ents (e,g))).
Proof.
  induction ents as [|d ents IH]; intros g e tr B G; cbn [fold_left snd]; [apply ge_refl; assumption|].
  unfold gstep at 2.
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  assert (P : exists t, books g2 (tr ++ t) /\ Good (tr ++ t)).
  { unfold g2. destruct (alook (eo e) (dn d)) as [oid|]; [|exists []; rewrite app_nil_r; auto].
    exists [EEnd (oobj oid)]. split; [apply books_emit; exact B|]. apply good_snoc; [exact G| |discriminate]. cbn. intros l []. }
  destruct P as (t&B2&G2).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (P3 : exists t3, books g3 ((tr ++ t) ++ t3) /\ Good ((tr ++ t) ++ t3)).
  { unfold g3. destruct (alook (vm g2) (dn d)) as [c|]; [|exists []; rewrite app_nil_r; auto].
    exists [EEnd (vobj c)]. split; [apply books_emit; exact B2|]. apply good_snoc; [exact G2| |discriminate]. cbn. intros l []. }
  destruct P3 as (t3&B3&G3).
  assert (B4_ : books (gunbind g3 (dn d)) ((tr ++ t) ++ t3)). { unfold gunbind. destruct (rev (vstack g3)); exact B3. }
  destruct (IH (gunbind g3 (dn d)) (unbind e d) ((tr ++ t) ++ t3) B4_ G3) as (t2&B4&G4). exists (t ++ t3 ++ t2). rewrite !app_assoc. auto.
Qed.
Lemma good_gkill : forall e n0 g tr, books g tr -> Good tr -> GoodExt g tr (gkill e n0 g).
Proof. intros. rewrite gkill_eq. apply good_gstep; assumption. Qed.

(* ---------- a whole run ---------- *)
Lemma init_heap : forall n chs, heap_ok (init_stn n chs).
Proof.
  intros n chs. unfold init_stn, heap_ok, static_objs. cbn [objt]. split.
  - cbn [map fst]. rewrite map_app, map_map. cbn [fst map]. constructor.
    + rewrite in_app_iff. intros [I|[I|[]]]; [apply in_map_iff in I; destruct I as (k&E&_); discriminate|discriminate].
    + assert (N : NoDup (map (fun k => S (S k)) (seq 0 (S n)))).
      { generalize 0. induction (S n) as [|k IHk]; intros a; cbn [seq map]; [constructor|]. constructor; [|apply IHk]. intros I. apply in_map_iff in I. destruct I as (j&E&J). apply in_seq in J. lia. }
      rewrite seq_S, map_app in N. exact N.
  - intros o ob [I|I]; [injection I as _ <-; constructor|]. apply in_app_or in I. destruct I as [I|[I|[]]].
    + apply in_map_iff in I. destruct I as (k&E&_). injection E as _ <-. constructor.
    + injection I as _ <-. constructor.
Qed.
Lemma init_cells : forall n chs, h_cells (init_stn n chs) = [].
Proof.
  intros n chs. destruct (h_cells (init_stn n chs)) as [|h r] eqn:E; [reflexivity|].
  assert (I : In h (h_cells (init_stn n chs))) by (rewrite E; left; reflexivity).
  apply in_cells in I. destruct I as (o&ob&k&x&J&_&K&_). exfalso. unfold init_stn, static_objs in J. cbn [objt] in J.
  destruct J as [J|J]; [injection J as _ <-; destruct K|]. apply in_app_or in J. destruct J as [J|[J|[]]].
  - apply in_map_iff in J. destruct J as (i&Q&_). injection Q as _ <-. destruct K.
  - injection J as _ <-. destruct K.
Qed.
Lemma init_wk : forall P m n chs, params m = [] -> Wk (groot m) [] (env_for P m) (init_stn n chs) [].
Proof.
  intros P m n chs Np. unfold Wk, env_for. rewrite Np. cbn [map decl]. constructor.
  - repeat split.
  - split; [intros i l I; unfold loci in I; destruct i; destruct I|intros i src dst E; destruct i; discriminate].
  - intros h I. rewrite init_cells in I. destruct I.
  - apply init_heap.
  - constructor.
  - intros v [].
  - constructor.
  - constructor.
  - constructor.
  - intros c [].
  - unfold groot. cbn [nv]. lia.
  - intros h [].
  - intros q w _ L. discriminate L.
Qed.
End WithTable.

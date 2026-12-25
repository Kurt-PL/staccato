(** NamedLoci.v -- the loci of the events of one statement: each starts at a cell of a variable or of a temporary, at a static object, or at an
    object that the statement names; a store through a [%] ([SRPut]) starts at the object it reaches, and reads nothing on its way ([AV]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Resolve.
From Staccato Require Import Syntax Sem Rule Trace TraceSem LoggedRun.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.
Lemma rdt_same : forall e w tk s xe s', rdt e w tk s = (Some xe, s') -> eo (snd xe) = eo e /\ (forall o, in_force (snd xe) o = in_force e o) /\ litid s' = litid s.
Proof. intros e w tk s xe s' H. unfold rdt in H. destruct (alook (ev e) w) as [[|k l lam f]|] eqn:Hw; try discriminate H.
  unfold mbind, tick, add_use, mmod, mret in H. cbn in H. injection H as <- <-. cbn [snd litid].
  match goal with |- eo (if ?c then _ else _) = _ /\ _ => destruct c end; [|repeat split]. split; [reflexivity|]. split; [|reflexivity].
  intro o. unfold in_force, in_decl. cbn [ev eo decl]. rewrite Resolve.alook_aset. destruct (Nat.eqb_spec w o) as [<-|_]; [rewrite Hw|]; reflexivity. Qed.
Variable R : nat -> Prop.
Definition okl (l:locus) : Prop := Nat.odd (fst l) = true \/ R (fst l).
Definition AV (ev:event) : Prop := (exists d, ev = EWrite d /\ Trace.names (snd d) = true) \/ Forall (fun x => okl (fst x)) (main_accs ev).
Definition Gd (g g':ghost) : Prop := exists l, evs g' = rev l ++ evs g /\ Forall AV l.
Ltac fa := repeat (apply Forall_cons || apply Forall_nil).
Lemma gd_refl : forall g, Gd g g. Proof. intro g. exists []. split; [reflexivity|constructor]. Qed.
Lemma gd_same : forall g g', evs g' = evs g -> Gd g g'. Proof. intros g g' E. exists []. split; [exact E|constructor]. Qed.
Lemma gd_trans : forall a b c, Gd a b -> Gd b c -> Gd a c.
Proof. intros a b c (l & E & F) (l' & E' & F'). exists (l ++ l'). split; [rewrite E', E, rev_app_distr, app_assoc; reflexivity|apply Forall_app; auto]. Qed.
Lemma gd_emit : forall g h l, Gd g h -> Forall AV l -> Gd g (emit h l).
Proof. intros g h l H F. apply (gd_trans H). exists l. split; [reflexivity|exact F]. Qed.
Lemma ok_vloc : forall c, okl (vloc_ c). Proof. intro c. left. unfold vloc_, vobj. cbn [fst]. rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul. reflexivity. Qed.
Lemma ok_vobj : forall c sp, okl (vobj c, sp). Proof. intros c sp. exact (ok_vloc c). Qed.
Lemma av_all : forall ev, Forall (fun x => okl (fst x)) (main_accs ev) -> AV ev. Proof. intros. right. assumption. Qed.
Lemma move_av : forall a b sk tk, okl a -> okl b -> Forall AV (move_ev a b sk tk).
Proof. intros a b sk tk A B. assert (A' : okl (fst a, snd a ++ [Dr])) by exact A. unfold move_ev.
  destruct sk, tk as [[]|]; cbn; fa; apply av_all; cbn [main_accs]; fa; assumption. Qed.
Lemma mv_av : forall e g w d tk, okl d -> Forall AV (mv_var e g w d tk).
Proof. intros. unfold mv_var. destruct (vkd e w); [|constructor]. apply move_av; [apply ok_vloc|assumption]. Qed.
Lemma cut_av : forall lc q x p, okl lc -> Forall AV (cut_evs lc q x p).
Proof. intros lc q x p L. unfold cut_evs. constructor; [apply av_all; fa; exact L|]. destruct (tx x); fa. apply av_all. constructor. Qed.
Lemma adopt_gd : forall g h q x p v, Gd g h -> Gd g (adopt h q x p v).
Proof. intros. unfold adopt. apply gd_emit; [assumption|]. fa. apply av_all. constructor. Qed.
Lemma tload_gd : forall g0 g lc g2 lc2, Gd g0 g -> okl lc -> tload g lc = (g2, lc2) -> Gd g0 g2 /\ okl lc2.
Proof. intros g0 g lc g2 lc2 G L H. unfold tload in H. cbv zeta in H. cbn [gfresh] in H.
  destruct (evl (tst (bks g)) lc) as [[q ds]|]; [|injection H as <- <-; auto].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection H as <- <-; auto].
  match type of H with (if ?c then _ else _) = _ => destruct c end; [injection H as <- <-; auto|].
  match type of H with (if ?c then _ else _) = _ => destruct c end; injection H as <- <-.
  - split; [apply adopt_gd; exact G|exact L].
  - split; [|apply ok_vobj]. apply adopt_gd. apply gd_emit; [exact G|]. apply cut_av. exact L. Qed.
(** the objects that the place names are fine *)
Definition okp (e:env) (sg:Sem.st) (pl:Syntax.place) : Prop := forall o, In o (pl_objs pl) ->
  R (oobj (if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid sg) then stid o else 0)).
Lemma tres_gd : forall e g0 pl g sg g1 lc r sg1, Gd g0 g -> okp e sg pl -> tres e g pl sg = (g1, lc, r, sg1) -> Gd g0 g1 /\ okl lc.
Proof. intros e g0 pl. induction pl as [o p|v p|c IH p]; intros g sg g1 lc r sg1 G V H; cbn [tres] in *.
  - injection H as <- <- <- <-. split; [exact G|]. right. exact (V o (or_introl eq_refl)).
  - injection H as <- <- <- <-. split; [exact G|]. apply ok_vobj.
  - destruct (tres e g c sg) as [[[g2 lc0] r0] sg0] eqn:E. destruct (IH _ _ _ _ _ _ G V E) as [G2 L2].
    destruct r0 as [[l orig]|]; [|injection H as <- <- <- <-; auto].
    destruct (cellv sg0 l) as [[|[] [o p0] lam f]|]; try (injection H as <- <- <- <-; auto; fail).
    all: destruct (tload g2 lc0) as [g3 lc3] eqn:T; destruct (@tload_gd _ _ _ _ _ G2 L2 T) as [G3 L3]; injection H as <- <- <- <-; split; [exact G3|exact L3]. Qed.
Lemma elems_objs : forall pl s q s1, elems_pl pl s = (Some q, s1) -> pl_objs q = pl_objs pl.
Proof. induction pl as [o p|v p|c IH p]; intros s q s1 H; cbn [elems_pl] in H; unfold mbind, mret in H.
  - destruct (elems p s) as [[p'|] s2]; [|discriminate]. injection H as <- _. reflexivity.
  - destruct (elems p s) as [[p'|] s2]; [|discriminate]. injection H as <- _. reflexivity.
  - destruct (elems_pl c s) as [[c'|] s2] eqn:Ec; [|discriminate]. destruct (elems p s2) as [[p'|] s3]; [|discriminate]. injection H as <- _. exact (IH _ _ _ Ec). Qed.
Lemma elems_lit : forall p s, litid (snd (elems p s)) = litid s.
Proof. induction p as [|f r IH]; intro s; cbn [elems]; [reflexivity|]. unfold mbind. destruct (Nat.eqb f fE).
  - unfold choose_any. destruct (Sem.ch s) as [|c0 cs]; match goal with |- context [elems r ?z] => pose proof (IH z) as X; destruct (elems r z) as [[?|] ?] end; exact X.
  - pose proof (IH s) as X. destruct (elems r s) as [[?|] ?]; exact X. Qed.
Lemma elems_pl_lit : forall pl s, litid (snd (elems_pl pl s)) = litid s.
Proof. induction pl as [o p|v p|c IH p]; intro s; cbn [elems_pl]; unfold mbind.
  - pose proof (elems_lit p s) as X. destruct (elems p s) as [[?|] ?]; exact X.
  - pose proof (elems_lit p s) as X. destruct (elems p s) as [[?|] ?]; exact X.
  - pose proof (IH s) as Y. destruct (elems_pl c s) as [[?|] s2]; [|exact Y]. pose proof (elems_lit p s2) as X. destruct (elems p s2) as [[?|] ?]; exact (eq_trans X Y). Qed.
Lemma tplace_gd : forall e g0 pl g sg g1 lc r sg1, Gd g0 g -> okp e sg pl -> tplace e g pl sg = (g1, lc, r, sg1) -> Gd g0 g1 /\ okl lc.
Proof. intros e g0 pl g sg g1 lc r sg1 G V H. unfold tplace in H. refine (@tres_gd _ _ _ _ _ _ _ _ _ G _ H).
  pose proof (elems_pl_lit pl sg) as Lt. unfold okp, chosen in *. destruct (elems_pl pl sg) as [[q|] s1] eqn:E; cbn [snd] in Lt; rewrite Lt; [rewrite (elems_objs _ _ E)|]; exact V. Qed.
Lemma def_gd : forall g0 g v k tk mk, Gd g0 g -> (forall d, okl d -> Forall AV (mk d)) -> Gd g0 (def_new g v k tk mk).
Proof. intros g0 g v k tk mk G M. unfold def_new. destruct tk as [k'|]; [destruct (kd_decays k k')|]; try (apply gd_emit; [exact G|apply M, ok_vloc]).
  cbn [gfresh]. apply gd_emit; [exact G|]. apply Forall_app. split; [apply M, ok_vloc|apply move_av; apply ok_vloc]. Qed.
Lemma load_gd : forall g0 g lc v k tk, Gd g0 g -> okl lc -> Gd g0 (load_ev g lc v k tk).
Proof. intros g0 g lc v k tk G L. unfold load_ev. assert (D : Gd g0 (emit g (move_ev lc (vloc_ (vc g v)) k tk))) by (apply gd_emit; [exact G|apply move_av; [exact L|apply ok_vloc]]).
  destruct k; try exact D. destruct tk as [[]|]; try exact D. cbn [gfresh]. apply gd_emit; [exact G|].
  constructor; [apply av_all; fa; [exact L|apply ok_vloc]|apply move_av; apply ok_vloc]. Qed.
Lemma ret_gd : forall g0 vs e g i sg, Gd g0 g -> Gd g0 (ret_evs e g i vs sg).
Proof. induction vs as [|v r IH]; intros e g i sg G; cbn [ret_evs]; [exact G|]. cbv zeta.
  assert (G1 : Gd g0 (emit g (mv_var e g v (rloc (rslot g) i) (tkind (ret_ty (ert e) i))))) by (apply gd_emit; [exact G|apply mv_av, ok_vloc]).
  destruct (rdt e v (tkind (ret_ty (ert e) i)) sg) as [[xe|] sg1]; [apply IH; exact G1|exact G1]. Qed.
Lemma recv_gd : forall g0 xs vals back e1 rs i, Gd g0 back -> Gd g0 (recv_evs back e1 rs i xs vals).
Proof. induction xs as [|x xr IH]; intros vals back e1 rs i G; cbn [recv_evs]; [exact G|]. destruct vals as [|r rr]; [exact G|]. cbv zeta. apply IH.
  destruct r; [exact G|]. apply gd_emit; [exact G|apply move_av; apply ok_vloc]. Qed.
Lemma targs_gd : forall g0 l ps e g sg acc g1 pm, Gd g0 g -> targs l ps e g sg acc = (g1, pm) -> Gd g0 g1.
Proof. induction l as [|a r IH]; intros ps e g sg acc g1 pm G H; destruct ps as [|p q]; cbn [targs] in H; try (injection H as <- <-; exact G).
  cbv zeta in H. cbn [gfresh] in H.
  match type of H with context [emit ?h (mv_var e g a ?c ?tk)] => assert (G2 : Gd g0 (emit h (mv_var e g a c tk))) by (apply gd_emit; [exact G|apply mv_av, ok_vloc]) end.
  destruct (rdt e a (tkind (Some (snd p))) sg) as [[xe|] sg1]; [exact (IH _ _ _ _ _ _ _ G2 H)|injection H as <- <-; exact G2]. Qed.
Lemma ends_av : forall (A:Type) (f:A -> nat) l, Forall AV (map (fun c => EEnd (f c)) l).
Proof. intros. apply Forall_forall. intros x I. apply in_map_iff in I as (c & <- & _). apply av_all. constructor. Qed.
Lemma gtemps_gd : forall g0 n g, Gd g0 g -> Gd g0 (gtemps n g).
Proof. intros. unfold gtemps. apply gd_emit; [assumption|apply (ends_av vobj)]. Qed.
Lemma gkill_gd : forall g0 e n g, Gd g0 g -> Gd g0 (gkill e n g).
Proof. intros g0 e n g G. unfold gkill. cbv zeta. generalize (rev (skipn n (decl e))). intros l. revert e g G.
  induction l as [|d l IH]; intros e g G; cbn [fold_left]; [exact G|]. apply IH.
  assert (E1 : forall o, Forall AV [EEnd o]) by (intro o; fa; apply av_all; constructor).
  unfold gunbind.
  match goal with |- Gd g0 (match rev (vstack ?h) with _ => _ end) => assert (Gh : Gd g0 h) end.
  2:{ match goal with |- Gd g0 (match ?x with _ => _ end) => destruct x end; exact Gh. }
  assert (G2 : Gd g0 (match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end))
    by (destruct (alook (eo e) (dn d)); [apply gd_emit; [exact G|apply E1]|exact G]).
  match goal with |- context [alook (vm ?x) (dn d)] => destruct (alook (vm x) (dn d)) end; [apply gd_emit; [exact G2|apply E1]|exact G2]. Qed.
Lemma longest_fst : forall s o sp k, fst (longest s o sp k) = o.
Proof. intros s o sp. induction k as [|k IH]; [reflexivity|]. cbn [longest]. destruct (evl s (o, firstn (S k) sp)); [reflexivity|exact IH]. Qed.
Lemma read_av : forall s l, Forall okl l -> Forall AV (map (read_of s) l).
Proof. intros s l H. induction H as [|x l Hx _ IH]; [constructor|]. cbn [map]. constructor; [|exact IH]. apply av_all. unfold read_of. cbn [main_accs]. fa.
  unfold okl. cbn [fst]. rewrite longest_fst. exact Hx. Qed.
Lemma tstuck_gd : forall g0 s e g sg, Gd g0 g -> (forall pl, In pl (match s with SSetk p | SRead p | SRef _ _ p | SLoad _ p | SAcc _ p | SStore p _ => [p] | _ => [] end) -> okp e sg pl) ->
  Gd g0 (tstuck s e g sg).
Proof. intros g0 s e g sg G V. unfold tstuck. destruct (stuck_loci s e g sg) as [g1 l] eqn:E.
  assert (Gd g0 g1 /\ Forall okl l) as [A B]; [|apply gd_emit; [exact A|apply read_av; exact B]].
  assert (M : forall (vs:list nat), Forall okl (map (fun w => vloc_ (vc g w)) vs)).
  { intros vs. induction vs; constructor; [apply ok_vloc|auto]. }
  destruct s; cbn [stuck_loci] in E; try (injection E as <- <-; split; [exact G|]; try constructor; try apply ok_vloc; auto; fail).
  all: destruct (tplace e g p sg) as [[[g2 lc] r] sg2] eqn:T; destruct (@tplace_gd _ _ _ _ _ _ _ _ _ G (V p (or_introl eq_refl)) T) as [G2 L2]; injection E as <- <-;
    (split; [exact G2|]); fa; try exact L2; apply ok_vloc. Qed.
Lemma fields_names : forall p, Trace.names (fields p) = true.
Proof. induction p as [|f p IH]; [reflexivity|exact IH]. Qed.
Lemma atom_gd : forall P f g0 s e g sg e1 sg1, Gd g0 g ->
  (forall pl e' s', In pl (match s with SSetk p | SRead p | SRef _ _ p | SLoad _ p | SAcc _ p | SStore p _ => [p] | _ => [] end) ->
     eo e' = eo e -> (forall o, in_force e' o = in_force e o) -> litid s' = litid sg -> okp e' s' pl) ->
  R (oobj (gid sg)) -> R (oobj (litid sg)) ->
  exec_s P (S f) s e sg = (Some e1, sg1) -> Gd g0 (atom s e g sg e1 sg1).
Proof. intros P f g0 s e g sg e1 sg1 G V Rg Rl X.
  assert (V0 : forall pl, In pl (match s with SSetk p | SRead p | SRef _ _ p | SLoad _ p | SAcc _ p | SStore p _ => [p] | _ => [] end) -> okp e sg pl) by (intros pl I; exact (V pl e sg I eq_refl (fun _ => eq_refl) eq_refl)).
  assert (One : forall ev, Forall (fun x => okl (fst x)) (main_accs ev) -> Forall AV [ev]) by (intros ev H; fa; apply av_all, H).
  assert (Vw : forall c, Forall AV [EWrite (vloc_ c)]) by (intro c; apply One; fa; apply ok_vloc).
  destruct s; cbn [atom] in *; try exact G.
  all: try (destruct (tplace e g p sg) as [[[g1 lc] r] sg2] eqn:T; destruct (@tplace_gd _ _ _ _ _ _ _ _ _ G (V0 p (or_introl eq_refl)) T) as [G1 L1]).
  - (* SSetk *) apply (gd_trans (b := emit g1 [ETouch lc])); [|apply gd_same; reflexivity]. apply gd_emit; [exact G1|]. apply One. fa. exact L1.
  - apply gd_emit; [exact G1|]. apply One. fa. exact L1.
  - (* SRef *) assert (Mk : forall g9, Gd g0 g9 -> forall k9 x9, Gd g0 (def_new g9 v k9 (vtk e v) (fun d => [EMake d lc x9]))).
    { intros g9 G9 k9 x9. apply def_gd; [exact G9|]. intros d Ld. apply One. fa; assumption. }
    destruct k; try (apply Mk; exact G1). apply gd_emit; [exact G1|]. constructor; [apply av_all; fa; exact L1|apply Vw].
  - (* SCopy *) apply gd_emit; [exact G|apply mv_av, ok_vloc].
  - (* SLoad *) destruct r as [[l orig]|]; [|exact G1]. destruct (tload g1 lc) as [g2 lc2] eqn:Tl. destruct (@tload_gd _ _ _ _ _ G1 L1 Tl) as [G2 L2].
    destruct (cellv sg2 l) as [[|k l0 lam fm]|]; try exact G2. cbv zeta. destruct (is_transfer k (vtk e v)); apply load_gd; assumption.
  - (* SStore *) destruct (rdt e w (ptk e p) sg) as [[xe|] s1] eqn:Rd; [|exact G].
    assert (K : eo (snd xe) = eo e /\ (forall o, in_force (snd xe) o = in_force e o) /\ litid s1 = litid sg).
    { exact (rdt_same _ _ _ _ Rd). }
    destruct K as (K1 & K2 & K3).
    destruct (tplace (snd xe) g p s1) as [[[g9 lc9] r9] sg9] eqn:T9. destruct (@tplace_gd _ _ _ _ _ _ _ _ _ G (V p (snd xe) s1 (or_introl eq_refl) K1 K2 K3) T9) as [G9 L9].
    apply (gd_trans (b := emit g9 (mv_var e g9 w lc9 (ptk e p)))); [|apply gd_same; reflexivity]. apply gd_emit; [exact G9|apply mv_av; exact L9].
  - (* SGst *) apply (gd_trans (b := emit g (mv_var e g w (oobj (gid sg), []) (tkind (Some global_ty))))); [|apply gd_same; reflexivity]. apply gd_emit; [exact G|apply mv_av; right; exact Rg].
  - (* SGld *) destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl. destruct (@tload_gd _ _ (oobj (gid sg), []) _ _ G (or_intror Rg : okl (oobj (gid sg), [])) Tl) as [G2 L2].
    destruct (cellv sg (gid sg, [])) as [[|k l0 lam fm]|]; try exact G2. apply load_gd; assumption.
  - (* SLit *) apply def_gd; [exact G|intros d Ld; apply One; fa; [right; exact Rl|exact Ld]].
  - (* SUnm *) apply gd_emit; [exact G|]. constructor; [apply av_all; fa; apply ok_vloc|apply Vw].
  - (* SRaw *) apply gd_emit; [exact G|apply Vw].
  - (* SMng *) assert (Mk : forall g9, Gd g0 g9 -> forall k9 x9 q9, Gd g0 (def_new g9 v k9 (vtk e v) (fun d => [EWild d x9 q9]))).
    { intros g9 G9 k9 x9 q9. apply def_gd; [exact G9|]. intros d Ld. apply One. fa; assumption. }
    match goal with |- context [alook (ev e) ?rr] => destruct (alook (ev e) rr) as [[|kk l lam fm]|] end; try exact G. destruct k; try (apply Mk; exact G).
    apply gd_emit; [exact G|apply Vw].
  - (* SAcc *) destruct m; [apply gd_emit; [exact G1|apply One; fa; exact L1]| |];
      (apply (gd_trans (b := emit g1 [ETouch lc])); [|apply gd_same; reflexivity]; apply gd_emit; [exact G1|apply One; fa; exact L1]).
  - (* SRet *) apply ret_gd. exact G.
  - (* SRPut *) match goal with |- context [raw_loc_ e ?rr ?qq (raw_base e ?rr) sg] => destruct (raw_loc_ e rr qq (raw_base e rr) sg) as [[c|] s1]; [|exact G] end.
    match goal with |- context [rdt e ?ww ?tk s1] => destruct (rdt e ww tk s1) as [[xe|] s2]; [|exact G] end. destruct (fst xe) as [|k l lam fm]; [exact G|].
    assert (Put : Gd g0 (emit (emit g [ERead (vloc_ (vc g w))]) [EPut (eloc c) (tribe_of k) (eloc l)])) by (apply gd_emit; [apply gd_emit; [exact G|apply One; fa; apply ok_vloc]|apply One; constructor]).
    destruct k; cbv zeta;
      try (match goal with |- Gd g0 (if ?b then _ else _) => destruct b end; [apply gd_emit; [exact Put|apply Vw]|exact Put]).
    apply gd_emit; [exact G|]. fa. left. eexists. split; [reflexivity|]. cbn [snd]. apply fields_names.
  - (* SRTake *) assert (Mk : forall g9, Gd g0 g9 -> forall k9 x9 q9, Gd g0 (def_new g9 v k9 (vtk e v) (fun d => [EWild d x9 q9]))).
    { intros g9 G9 k9 x9 q9. apply def_gd; [exact G9|]. intros d Ld. apply One. fa; assumption. }
    match goal with |- context [raw_loc_ e ?rr ?qq (raw_base e ?rr) sg] => destruct (raw_loc_ e rr qq (raw_base e rr) sg) as [[c|] s1]; [|exact G] end.
    destruct (cellv sg c) as [[|kk l lam fm]|]; try exact G. destruct k; try (apply Mk; exact G). apply gd_emit; [exact G|apply Vw].
  - (* SKill *) destruct (alook (ev e) v) as [[]|]; try exact G; (apply gd_emit; [exact G|apply Vw]).
  Qed.
End WithTable.

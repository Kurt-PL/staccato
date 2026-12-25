(** LeafRecordKinds.v -- from the static records of [WalkRecords] ([MoveRec], [DecayRec], by the declared types) to what [RecordSteps] asks for
    ([SrcRec], [LoadRec], by the kinds of the run), by [TyE] and [wf]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceSem RunKinds RecordDefs RecordPlaces RecordStatement RecordLeaf RecordSteps WalkRecords.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** the kind of a variable's value is that of its declared type *)
Lemma vkd_ty : forall O I rt e u k0, TyE O I rt e -> vkd e u = Some k0 -> exists s, tlookup (vars I) u = Some (TRef k0 s).
Proof. intros O I rt e u k0 E H. unfold vkd in H. destruct (alook (ev e) u) as [[|k l lam f]|] eqn:A; try discriminate H.
  injection H as <-. pose proof (te_ev E _ _ (alook_In _ _ A)) as K. destruct K as (s & Q & _). eauto. Qed.
(** what is assigned from a reference type is a reference of the same referent and of a kind that the first decays to *)
Lemma asg_ref : forall k0 s d, asg (Some (TRef k0 s)) d = true -> exists k', d = Some (TRef k' s) /\ (k' = k0 \/ kd_decays k0 k' = true).
Proof. intros k0 s d H. destruct d as [y|]; [|discriminate H]. cbn [asg] in H. unfold ty_assignable in H. apply orb_true_iff in H as [H|H].
  - apply ty_eqb_eq in H. subst y. eauto.
  - destruct y as [| |k' s']; try discriminate H. apply andb_prop in H as [S0 D]. apply Nat.eqb_eq in S0. subst s'. eauto. Qed.
Lemma arrives_ref : forall k0 k', k' = k0 \/ kd_decays k0 k' = true -> arrives k0 (Some k') = k'.
Proof. intros k0 k' [->|H]; unfold arrives; [unfold kind_to; destruct (kd_decays k0 k0); reflexivity|unfold kind_to; rewrite H; reflexivity]. Qed.

Section C.
  Variables (F:Rule.frame) (w W:facts) (q m:nat) (sig:nat -> node) (u i:nat) (n:node) (d:option ty) (k0 k':kd) (s:nat).
  Hypothesis Vu : vtype F u = Some (TRef k0 s).
  Hypothesis Dt : d = Some (TRef k' s).
  Hypothesis As : k' = k0 \/ kd_decays k0 k' = true.
  Hypothesis Mv : MoveRec F W q m u d.
  Hypothesis Dc : DecayRec F w W q m u d n.
  Hypothesis Bo : BornOk W q (Some (born_var F w u)).
  Hypothesis Sg : is_decay k0 (Some k') = true -> kx k0 = true -> sig i = n.
  Lemma src_change : SrcRec F W q sig m i u k0 (Some k').
  Proof. split.
    - intro X. apply Mv. rewrite Vu, Dt. clear -X As. destruct As as [->|A9]; [|destruct k0; destruct k'; discriminate X || discriminate A9].
      destruct k0; discriminate X || reflexivity.
    - intros Dk K0. rewrite (Sg Dk K0), (arrives_ref As). apply Dc; [|exact Bo].
      exists k0, s, s. rewrite Vu, Dt. repeat (split; [first [reflexivity|exact K0]|]). split; [|intro Q; rewrite Q in Dk; destruct k0; discriminate Dk].
      destruct As as [Q|Q]; [|exact Q]. rewrite Q in Dk. destruct k0; discriminate Dk. Qed.
End C.

(** the four statements that move a variable's value: the premises that the walk side gives, the kinds of the run that [RecordSteps] wants *)
Lemma move_change : forall O I rt e F w W q m sig u i n d k0 tk,
  TyE O I rt e -> fty F = I -> vkd e u = Some k0 -> asg (tlookup (vars I) u) d = true -> tk = tkind d ->
  MoveRec F W q m u d -> DecayRec F w W q m u d n -> BornOk W q (Some (born_var F w u)) -> (is_decay k0 tk = true -> kx k0 = true -> sig i = n) ->
  SrcRec F W q sig m i u k0 tk.
Proof. intros O I rt e F w W q m sig u i n d k0 tk E Fi Vk Wa Tk Mv Dc Bo Sg.
  destruct (vkd_ty _ E Vk) as (s & Vu). rewrite Vu in Wa. destruct (asg_ref _ _ _ Wa) as (k' & Dt & As).
  assert (Vf : vtype F u = Some (TRef k0 s)) by (unfold vtype; rewrite Fi; exact Vu).
  rewrite Tk, Dt in Sg. cbn [tkind] in Sg. rewrite Tk, Dt. cbn [tkind]. eapply src_change; eassumption. Qed.

Lemma vtk_vars : forall O I rt e v, TyE O I rt e -> vtk e v = tkind (tlookup (vars I) v).
Proof. intros. unfold vtk. rewrite (te_vars H). reflexivity. Qed.

(** a load: [k0] is the kind of the cell's value, which the typing of the heap gives to be that of the place *)
Lemma load_change : forall O I rt e F W q m sig b p i v n pl k0 s,
  TyE O I rt e -> fty F = I -> place_ty (fty F) pl = Some (TRef k0 s) -> asg (place_ty (fty F) pl) (vtype F v) = true ->
  (forall kk, decays (place_ty (fty F) pl) (vtype F v) kk -> sig i = n) ->
  (forall kk, decays (place_ty (fty F) pl) (vtype F v) kk ->
     Holds W q m b (p ++ [star]) n kk /\ (exists j, Has W q m j b (p ++ [star]) (md_of kk))) ->
  (moves_ty (place_ty (fty F) pl) (vtype F v) = true -> exists j, Has W q m j b p MV) ->
  LoadRec W q sig m b p i k0 (vtk e v).
Proof. intros O I rt e F W q m sig b p i v n pl k0 s E Fi Pt Wa Sg Dc Mv.
  rewrite Pt in Wa. destruct (asg_ref _ _ _ Wa) as (k' & Vt & As).
  assert (Tk : vtk e v = Some k'). { rewrite (vtk_vars _ E), <- Fi. fold (vtype F v). rewrite Vt. reflexivity. }
  rewrite Tk. split.
  - intro X. apply Mv. rewrite Pt, Vt. clear -X As. destruct As as [->|A9]; [|destruct k0; destruct k'; discriminate X || discriminate A9].
    destruct k0; discriminate X || reflexivity.
  - intros Dk K0. rewrite (arrives_ref As).
    assert (D0 : decays (place_ty (fty F) pl) (vtype F v) k').
    { exists k0, s, s. rewrite Pt, Vt. repeat (split; [first [reflexivity|exact K0]|]). split; [|intro Q; rewrite Q in Dk; destruct k0; discriminate Dk].
      destruct As as [Q|Q]; [|exact Q]. rewrite Q in Dk. destruct k0; discriminate Dk. }
    rewrite (Sg k' D0). exact (Dc k' D0). Qed.

(** ([RecordSteps] covers [def_new] only where the variable has the kind of the value.)  Where it wants a weaker kind the value is made into a
    binding of its own first: the making is [x], and the move out of that temporary asks for no record *)
Section Dec.
  Variables (W:facts) (lit sn q:nat) (fs:list (nat*env)) (vms:list (list (nat*nat))) (sig:nat -> node).
  Lemma free_from_temp : forall c c' k k', rooted vms (vobj c, [Dr]) = false -> rooted vms (vloc_ c) = false ->
    Forall (free lit vms) (move_ev (vloc_ c) (vloc_ c') k (Some k')).
  Proof. intros c c' k k' U1 U0.
    assert (Ua : forall l kk, rooted vms l = false -> asks vms (l, kk) = false).
    { intros l kk H. unfold asks. cbn [fst]. rewrite H, andb_false_r. reflexivity. }
    assert (Rd : forall l, free lit vms (ERead l)) by (intro; apply silent_free, reads_silent).
    assert (Wr : free lit vms (EWrite (vloc_ c'))).
    { split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I.
      destruct I as [<-|I]; [apply asks_bare|]. apply in_map_iff in I as (? & <- & _). reflexivity. }
    assert (Two : forall l kk, rooted vms l = false -> forall a, In a (expand (l,kk) ++ expand (vloc_ c', KWrite)) -> asks vms a = false).
    { intros l kk H a I. apply in_app_or in I. destruct I as [[<-|I]|[<-|I]]; try (apply in_map_iff in I as (? & <- & _); reflexivity);
        [apply Ua, H|apply asks_bare]. }
    assert (Mk : forall b, free lit vms (EMake (vloc_ c') (fst (vloc_ c), snd (vloc_ c) ++ [Dr]) b)).
    { intro b. cbn [vloc_ fst snd app]. split.
      - intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I. exact (Two _ _ U1 a I).
      - intros d s x E. injection E as <- <- <-. rewrite U1, andb_false_r. reflexivity. }
    assert (Cp : free lit vms (ECopy (vloc_ c) (vloc_ c'))).
    { split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I. exact (Two _ _ U0 a I). }
    assert (Mv : free lit vms (EMove (vloc_ c) (vloc_ c'))).
    { split; [|discriminate]. intros a I. unfold accs_e in I. cbn [main_accs flat_map] in I. rewrite app_nil_r in I. exact (Two _ _ U0 a I). }
    unfold move_ev. destruct (kd_decays k k'); destruct k; try destruct k'; repeat (apply Forall_cons); try apply Forall_nil;
      try apply Rd; try apply Wr; try apply Mk; try apply Cp; apply Mv. Qed.

  Lemma def_dec : forall g g1 g2 v kk k' mk0 x pre k m, below (nv g) vms -> adds g g1 pre -> Forall (free lit vms) pre ->
    evs g2 = evs g1 -> nv g <= nv g2 -> kd_decays kk k' = true -> mk0 (vloc_ (nv g2)) = [x] ->
    ev_rec W lit sn q fs vms sig (k + ntok pre) 0 m x ->
    Jd W lit sn q fs vms sig g (def_new g2 v kk (Some k') mk0) k.
  Proof. intros g g1 g2 v kk k' mk0 x pre k m Bl A Fr E N Dk Mk R. unfold def_new. rewrite Dk. cbn [gfresh]. rewrite Mk.
    match goal with |- Jd _ _ _ _ _ _ _ _ (emit ?g3 ([x] ++ ?post)) _ => set (ga := g3); set (po := post) end.
    eapply jd_one with (g1 := g1) (pre := pre) (x := x) (g2 := emit ga [x]) (post := po) (m := m).
    - exact A.
    - exact Fr.
    - unfold adds, emit. cbn [evs rev app ga]. rewrite E. reflexivity.
    - unfold adds, emit. cbn [evs]. rewrite rev_app_distr, <- app_assoc. reflexivity.
    - unfold po. assert (U : forall sp, rooted vms (vobj (nv g2), sp) = false) by (intro; apply (@fresh_unrooted vms (nv g)); assumption).
      apply free_from_temp; apply U.
    - exact R. Qed.
End Dec.
End WithTable.

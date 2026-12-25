(** ResultCellsEmpty.v -- the result cells are empty at statement boundaries ([H_settled]).  [St g e]: the result slots of the live frames are numbers below
    [nv], no name's cell is one of them; those of the suspended frames are empty; that of the running frame is empty while it has not returned.
    The lemmas: preservation by a statement without sub-statement, by the end of a block, into a call and out of it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceSem LoggedRun RunKinds LifetimeCover ScopeInv RecordEventsOk LifetimeCoverRun Temporaries.
From Staccato Require CellNames RecordLog.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Definition is_ret (s:stmt) : bool := match s with SRet _ => true | _ => false end.
Definition atom_grow_nr := atom_grow.

(** the result objects of the suspended frames; [rslots g e] = those of the running frame, then these *)
Definition susp (g:ghost) : list nat := flat_map (fun x => sblock (fst x) (f_rslot (snd x))) (stk (bks g)).
Lemma sblock_ert : forall e e' r, ert e' = ert e -> sblock e' r = sblock e r.
Proof. intros e e' r H. unfold sblock, nslots. rewrite H. reflexivity. Qed.
Lemma rslots_split : forall g e, rslots g e = sblock e (rslot g) ++ susp g.
Proof. reflexivity. Qed.
Lemma rslots_keep : forall g g' e e', rslot g' = rslot g -> stk (bks g') = stk (bks g) -> ert e' = ert e -> rslots g' e' = rslots g e.
Proof. intros g g' e e' R K T. unfold rslots, sblock, nslots. rewrite R, K, T. reflexivity. Qed.
Definition empty (g:ghost) (r:nat) : Prop := ~ filled (GT g) (vobj r).
Record RS (g:ghost) (e:env) : Prop := {
  rs_lt : forall r, In r (rslots g e) -> r < nv g;
  rs_vm : forall r v c, In r (rslots g e) -> In (v,c) (vm g) -> c <> r;
  rs_vs : forall r c, In r (rslots g e) -> In (Some c) (vstack g) -> c <> r;
  rs_dj : forall r, In r (sblock e (rslot g)) -> ~ In r (susp g) }.
(** no making from a result cell of a live frame; the cells made from are below [nv] *)
Definition Ns (g:ghost) (e:env) : Prop :=
  (forall x r, In x (evs g) -> In r (rslots g e) -> ~ mkc x r) /\ (forall x c, In x (evs g) -> mkc x c -> c < nv g).
Lemma ns_step : forall g g1 e e1 l, Ns g e -> evs g1 = rev l ++ evs g -> nv g <= nv g1 ->
  (forall r, In r (rslots g1 e1) -> In r (rslots g e)) -> (forall x c, In x l -> mkc x c -> c < nv g1 /\ ~ In c (rslots g1 e1)) -> Ns g1 e1.
Proof. intros g g1 e e1 l [A B] E N R M. split.
  - intros x r Ix Ir Mk. rewrite E in Ix. apply in_app_or in Ix as [Ix|Ix].
    + apply in_rev in Ix. exact (proj2 (M _ _ Ix Mk) Ir).
    + exact (A x r Ix (R _ Ir) Mk).
  - intros x c Ix Mk. rewrite E in Ix. apply in_app_or in Ix as [Ix|Ix].
    + apply in_rev in Ix. exact (proj1 (M _ _ Ix Mk)).
    + pose proof (B x c Ix Mk). lia. Qed.
Lemma no_mk_end : forall o c, ~ mkc (EEnd o) c.
Proof. intros o c (d & s & b & E & _). discriminate E. Qed.
(** no name is hidden *)
Definition Vn (g:ghost) : Prop := forall c, ~ In (Some c) (vstack g).
Record St (g:ghost) (e:env) : Prop := {
  st_vn : Vn g;
  st_ns : Ns g e;
  st_rs : RS g e;
  st_susp : forall r, In r (susp g) -> empty g r;
  st_run : eret e = None -> forall r, In r (sblock e (rslot g)) -> empty g r }.
#[global] Arguments rs_lt [g e].
#[global] Arguments rs_vm [g e].
#[global] Arguments rs_vs [g e].
#[global] Arguments rs_dj [g e].
Lemma st_label : forall l g e, St g e -> St g (at_label l e).
Proof. intros l g e [A B C D E]. constructor; try assumption; [destruct C; constructor; assumption|]. rewrite eret_label. exact E. Qed.
Lemma st_all_empty : forall g e, St g e -> eret e = None -> forall r, In r (rslots g e) -> empty g r.
Proof. intros g e H R r I. rewrite rslots_split in I. apply in_app_or in I as [I|I]; [exact (st_run H R _ I)|exact (st_susp H _ I)]. Qed.

(** events whose bare destinations miss [r] do not fill it *)
Lemma keeps_empty : forall g g' l r, Reach g g' -> Reach g0 g -> evs g' = rev l ++ evs g ->
  (forall x, In x l -> ~ In (vobj r) (bare_dst x)) -> empty g r -> empty g' r.
Proof. intros g g' l r R R0 El N E F. assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul; reflexivity).
  destruct (@reach_fill g g' l R R0 El _ Od F) as [[F0 _]|(x & Ix & Bx)]; [exact (E F0)|exact (N x Ix Bx)]. Qed.

(* ---------- a statement without a sub-statement ---------- *)
Lemma st_leaf : forall (Q:prog) I rt f sc O s e g sg e1 sg1, Inv I sc g e -> TyE O I rt e -> body_ok Q I rt s -> leafp s ->
  exec_s Q (S f) s e sg = (Some e1, sg1) -> LifetimeCover.Mod e e1 (st_defs s) ->
  St g e -> (is_ret s = false -> eret e1 = None -> eret e = None) -> (is_ret s = true -> eret e1 <> None) -> Bd (vmv g) g e ->
  St (snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1))) e1.
Proof. intros Q I rt f sc O s e g sg e1 sg1 V Ty Bo Pl X Mo H Er1 Er2 Bdg.
  destruct (Bo s (st_self s)) as [Wf0 _].
  destruct (@atom_temp _ Q I rt f s e g sg e1 sg1 Pl Wf0 X Bdg) as (lt_ & Elt & _ & Glt).
  destruct (@leaf_bnd _ Q I rt f s e sg e1 sg1 Pl Wf0 X) as [_ Bd].
  pose proof (@atom_grow_nr Q I rt f s e g sg e1 sg1 Pl Wf0 X) as G.
  set (a := atom s e g sg e1 sg1) in *.
  assert (Ra : Reach g a) by (apply (@atom_reach _ Q (S f) s e g sg e1 sg1 X), sync_even, (iv_sync V)).
  set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
  assert (Eg : gtemps (nv g) a = emit a ends) by reflexivity.
  assert (Re : Reach a (emit a ends)) by (apply reach_always, always_ends).
  set (g1 := snapshot e1 sg1 (gtemps (nv g) a)).
  destruct G as [Gv Gs Gr Gk Gn (l & El & Fl)].
  assert (K1 : stk (bks g1) = stk (bks g)).
  { change (stk (bks g1)) with (stk (bks (gtemps (nv g) a))). rewrite Eg, LifetimeCoverRun.stk_emit. exact Gk. }
  assert (V1 : vm g1 = vm g) by exact Gv. assert (S1 : vstack g1 = vstack g) by exact Gs.
  assert (R1 : rslot g1 = rslot g) by exact Gr. assert (N1 : nv g <= nv g1) by exact Gn.
  assert (Sp : susp g1 = susp g) by (unfold susp; rewrite K1; reflexivity).
  assert (Te1 : ert e1 = ert e) by exact (TypedStmts.ert_exec _ _ _ _ _ _ _ X).
  assert (Rl : rslots g1 e1 = rslots g e) by exact (@rslots_keep _ _ _ _ R1 K1 Te1).
  pose proof (st_rs H) as Rs.
  assert (Keep : forall r, In r (rslots g e) -> (is_ret s = true -> ~ In r (sblock e (rslot g))) -> empty g r -> empty g1 r).
  { intros r Ir Nr E.
    assert (Ea : empty a r).
    { apply (@keeps_empty g a l r Ra (iv_sync V) El); [|exact E]. intros x Ix Bx.
      rewrite Forall_forall in Fl. assert (Od : Nat.odd (vobj r) = true) by (unfold vobj; rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul; reflexivity).
      pose proof (rs_lt Rs _ Ir) as Lt.
      destruct (proj1 (Fl x Ix) _ Bx Od) as [(c & Q0 & Lc)|[(v & Iv & Q0)|(l0 & j & Es & Lj & Q0)]].
      - unfold vobj in Q0. lia.
      - assert (F1 : in_force e1 v = true).
        { unfold in_force. pose proof (Bd v Iv) as B. unfold bnd in B. destruct (alook (ev e1) v); [|congruence]. rewrite orb_true_r. reflexivity. }
        pose proof (LifetimeCover.m_force Mo _ F1) as F0.
        assert (No : alook (eo e) v = None).
        { destruct (alook (eo e) v) eqn:Eo; [|reflexivity]. exfalso. apply (@def_typed _ Q I rt s v Bo Iv). apply (iv_objs V). congruence. }
        destruct (iv_has V _ F0 No) as (c & Hc). unfold vc in Q0. rewrite Hc in Q0.
        assert (c = r) by (unfold vobj in Q0; lia). subst c. exact (rs_vm Rs _ _ _ Ir (alook_In _ _ Hc) eq_refl).
      - assert (Q1 : r = rslot g + j) by (unfold vobj in Q0; lia). apply Nr; [rewrite Es; reflexivity|]. unfold sblock, nslots. apply in_seq.
        subst s. cbn [wf_stmt] in Wf0. apply andb_prop in Wf0 as [Ln _]. apply Nat.eqb_eq in Ln. rewrite (te_ert Ty). lia. }
    assert (Sa : Reach g0 a) by exact (reach_trans (iv_sync V) Ra).
    change (empty g1 r) with (empty (emit a ends) r).
    apply (@keeps_empty a (emit a ends) ends r Re Sa eq_refl); [|exact Ea].
    intros x Ix. unfold ends in Ix. apply in_map_iff in Ix as (c & <- & _). intros []. }
  constructor.
  { intros c I0. rewrite S1 in I0. exact (st_vn H c I0). }
  { apply (@ns_step g g1 e e1 (lt_ ++ ends) (st_ns H)).
    - change (evs g1) with (evs (emit a ends)). cbn [emit evs]. rewrite Elt, rev_app_distr, app_assoc. reflexivity.
    - exact N1.
    - rewrite Rl. auto.
    - intros x c Ix Mk. rewrite Rl. apply in_app_or in Ix as [Ix|Ix].
      2:{ unfold ends in Ix. apply in_map_iff in Ix as (y & <- & _). destruct (no_mk_end Mk). }
      destruct Glt as [F _]. rewrite Forall_forall in F. destruct (F x Ix c (or_intror Mk)) as [A B]. split; [exact A|]. intro J.
      pose proof (rs_lt Rs _ J) as Lt. destruct B as [B|B]; [|lia]. apply in_map_iff in B as ((v,c') & Q0 & B). cbn [snd] in Q0. subst c'.
      exact (rs_vm Rs _ _ _ J B eq_refl). }
  - constructor.
    + rewrite Rl. intros r Ir. pose proof (rs_lt Rs _ Ir). lia.
    + rewrite Rl, V1. exact (rs_vm Rs).
    + rewrite Rl, S1. exact (rs_vs Rs).
    + rewrite R1, Sp, (@sblock_ert _ _ _ Te1). exact (rs_dj Rs).
  - rewrite Sp. intros r Ir. apply Keep; [rewrite rslots_split; apply in_or_app; right; exact Ir| |exact (st_susp H _ Ir)].
    intros _ J. exact (rs_dj Rs r J Ir).
  - intros En r Ir0. rewrite R1, (@sblock_ert _ _ _ Te1) in Ir0. destruct (is_ret s) eqn:Ir.
    + exfalso. exact (Er2 eq_refl En).
    + apply Keep; [rewrite rslots_split; apply in_or_app; left; exact Ir0|intro C; discriminate C|]. apply (st_run H); [|exact Ir0]. exact (Er1 eq_refl En).
Qed.

(* ---------- what a statement does to [eret] ---------- *)
Lemma ret_leaf : forall (Q:prog) f s e sg e1 sg1, exec_s Q (S f) s e sg = (Some e1, sg1) -> is_ret s = true -> eret e1 <> None.
Proof. intros Q f s e sg e1 sg1 H Ir. destruct s; try discriminate Ir. cbn [exec_s] in H. unfold mbind at 1 in H.
  destruct (rdrets e 0 vs sg) as [[ye|] s1]; [|discriminate H]. unfold mret in H. injection H as <- _. discriminate. Qed.

(* ---------- ends and names only ---------- *)
Lemma st_ends : forall g g1 e e1 l, Reach g g1 -> Reach g0 g -> evs g1 = rev l ++ evs g -> (forall x, In x l -> bare_dst x = []) ->
  stk (bks g1) = stk (bks g) -> rslot g1 = rslot g -> nv g <= nv g1 ->
  (forall v c, In (v,c) (vm g1) -> (exists u, In (u,c) (vm g)) \/ In (Some c) (vstack g) \/ nv g <= c) ->
  (forall c, In (Some c) (vstack g1) -> In (Some c) (vstack g)) ->
  (eret e1 = None -> eret e = None) -> mkless l -> St g e -> ert e1 = ert e -> St g1 e1.
Proof. intros g g1 e e1 l R R0 El Nd K Rs Nv Vm Vs Er Ml H Te. pose proof (st_rs H) as Q.
  assert (Sp : susp g1 = susp g) by (unfold susp; rewrite K; reflexivity).
  assert (Rl : rslots g1 e1 = rslots g e) by exact (@rslots_keep _ _ _ _ Rs K Te).
  assert (Keep : forall r, empty g r -> empty g1 r).
  { intros r E. apply (@keeps_empty g g1 l r R R0 El); [|exact E]. intros x Ix. rewrite (Nd x Ix). intros []. }
  constructor.
  { intros c I0. exact (st_vn H c (Vs c I0)). }
  { apply (@ns_step g g1 e e1 l (st_ns H) El Nv); [rewrite Rl; auto|]. intros x c Ix Mk. exfalso. exact (Ml x c Ix Mk). }
  - constructor.
    + rewrite Rl. intros r Ir. pose proof (rs_lt Q _ Ir). lia.
    + rewrite Rl. intros r v c Ir A ->. destruct (Vm v r A) as [(u & B)|[B|B]]; [exact (rs_vm Q _ _ _ Ir B eq_refl)|exact (rs_vs Q _ _ Ir B eq_refl)|]. pose proof (rs_lt Q _ Ir). lia.
    + rewrite Rl. intros r c Ir A ->. exact (rs_vs Q _ _ Ir (Vs r A) eq_refl).
    + rewrite Rs, Sp, (@sblock_ert _ _ _ Te). exact (rs_dj Q).
  - rewrite Sp. intros r Ir. apply Keep, (st_susp H _ Ir).
  - intros En r Ir. rewrite Rs, (@sblock_ert _ _ _ Te) in Ir. apply Keep, (st_run H); [apply Er, En|exact Ir]. Qed.

(** a cell that holds something has a number below [nv] *)
Lemma filled_lt : forall I sc g e c, Inv I sc g e -> RS g e -> filled (GT g) (vobj c) -> c < nv g.
Proof. intros I sc g e c V Q F. assert (Od : Nat.odd (vobj c) = true) by (unfold vobj; rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul; reflexivity).
  destruct (iv_cov V Od F) as [(v & c' & E & A & _)|[(x & Ix & (v & c' & E & A & _))|H]].
  - assert (c = c') by (unfold vobj in E; lia). subst c'. exact (iv_lt V _ A).
  - assert (c = c') by (unfold vobj in E; lia). subst c'. apply alook_In in A. exact (iv_deep V _ _ _ Ix A).
  - apply in_map_iff in H as (r & E & I0). assert (c = r) by (unfold vobj in E; lia). subst r. exact (rs_lt Q _ I0). Qed.

(* ---------- into a call ---------- *)
Lemma st_in : forall I sc g e g1 pm ne (bo:books), Inv I sc g e -> St g e -> eret e = None -> Reach g g1 ->
  rslot g1 = rslot g -> stk (bks g1) = stk (bks g) -> nv g <= nv g1 -> eret ne = None ->
  (forall u c, alook pm u = Some c -> nv g <= c < nv g1) -> NoDup (map fst pm) ->
  (forall o, Nat.odd o = true -> filled (GT g1) o -> filled (GT g) o \/ exists u c, o = vobj c /\ alook pm u = Some c) ->
  forall la, evs g1 = rev la ++ evs g -> mkv (vmv g) la ->
  forall e1, ert e1 = ert e -> St (set_stk (mkG (evs g1) pm [] (nslots ne + nv g1) (nv g1) (bks g1)) ((e1, frame_of g) :: stk (bks g))) ne.
Proof. intros I sc g e g1 pm ne bo V H Er R Rs K Nv En Pm Np Tf la Ela Mk e1 Te.
  set (gin := set_stk _ _). pose proof (st_rs H) as Q.
  assert (Nn : 1 <= nslots ne) by (unfold nslots; lia).
  assert (Sp : susp gin = rslots g e).
  { change (susp gin) with (sblock e1 (rslot g) ++ flat_map (fun x => sblock (fst x) (f_rslot (snd x))) (stk (bks g))). rewrite (@sblock_ert _ _ _ Te). reflexivity. }
  assert (Rg : rslot gin = nv g1) by reflexivity.
  assert (Ng : nv gin = nslots ne + nv g1) by reflexivity.
  assert (Rl : rslots gin ne = sblock ne (nv g1) ++ rslots g e) by (rewrite rslots_split, Sp, Rg; reflexivity).
  assert (Low : forall r, In r (rslots g e) -> r < nv g) by (exact (rs_lt Q)).
  assert (Own : forall r, In r (sblock ne (nv g1)) -> nv g1 <= r < nslots ne + nv g1) by (intros r Ir; apply in_seq in Ir; lia).
  assert (Od : forall r, Nat.odd (vobj r) = true) by (intro r; unfold vobj; rewrite Nat.add_1_r, Nat.odd_succ, Nat.even_mul; reflexivity).
  assert (Old : forall r, In r (rslots g e) -> empty gin r).
  { intros r Ir F. change (GT gin) with (GT g1) in F. destruct (Tf _ (Od r) F) as [F0|(u & c & E & A)].
    - exact (st_all_empty H Er _ Ir F0).
    - assert (r = c) by (unfold vobj in E; lia). subst c. pose proof (Pm _ _ A). pose proof (Low _ Ir). lia. }
  assert (Vl : forall c, In c (vmv g) -> c < nv g /\ ~ In c (rslots g e)).
  { intros c I0. apply in_map_iff in I0 as ((v,c') & Q0 & I0). cbn [snd] in Q0. subst c'. split.
    - exact (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) I0)).
    - intro J. exact (rs_vm Q _ _ _ J I0 eq_refl). }
  constructor.
  { intros c []. }
  { destruct (st_ns H) as [A B]. change (evs g1 = rev la ++ evs g) in Ela. split.
    - intros x r Ix Ir Mr. change (evs gin) with (evs g1) in Ix. rewrite Ela in Ix. rewrite Rl in Ir. apply in_app_or in Ix as [Ix|Ix].
      + apply in_rev in Ix. destruct (Vl _ (Mk _ _ Ix Mr)) as [Lt Nr]. apply in_app_or in Ir as [Ir|Ir]; [pose proof (Own _ Ir); lia|exact (Nr Ir)].
      + apply in_app_or in Ir as [Ir|Ir]; [pose proof (B _ _ Ix Mr); pose proof (Own _ Ir); lia|exact (A _ _ Ix Ir Mr)].
    - intros x c Ix Mc. change (evs gin) with (evs g1) in Ix. rewrite Ng. rewrite Ela in Ix. apply in_app_or in Ix as [Ix|Ix].
      + apply in_rev in Ix. destruct (Vl _ (Mk _ _ Ix Mc)) as [Lt _]. lia.
      + pose proof (B _ _ Ix Mc). lia. }
  - constructor.
    + rewrite Rl. intros r Ir. rewrite Ng. apply in_app_or in Ir as [Ir|Ir]; [pose proof (Own _ Ir); lia|pose proof (Low _ Ir); lia].
    + rewrite Rl. intros r v c Ir A. change (vm gin) with pm in A. pose proof (Pm _ _ (@alook_In_nd _ pm v c Np A)). apply in_app_or in Ir as [Ir|Ir]; [pose proof (Own _ Ir); lia|pose proof (Low _ Ir); lia].
    + intros r c _ [].
    + rewrite Rg, Sp. intros r Ir J. pose proof (Own _ Ir). pose proof (Low _ J). lia.
  - rewrite Sp. exact Old.
  - intros _ r Ir. rewrite Rg in Ir. pose proof (Own _ Ir) as O_. intro F. change (GT gin) with (GT g1) in F. destruct (Tf _ (Od r) F) as [F0|(u & c & E & A)].
    + pose proof (@filled_lt I sc g e r V Q F0). lia.
    + assert (r = c) by (unfold vobj in E; lia). subst c. pose proof (Pm _ _ A). lia. Qed.

(* ---------- out of a call ---------- *)
Lemma st_out : forall g e g3 g7 e3 ne l, St g e -> eret e = None -> St g3 ne -> Reach g3 g7 -> Reach g0 g3 ->
  evs g7 = rev l ++ evs g3 -> (forall x r, In x l -> In r (rslots g e) -> ~ In (vobj r) (bare_dst x)) ->
  susp g3 = rslots g e -> vm g7 = vm g -> vstack g7 = vstack g -> rslot g7 = rslot g -> stk (bks g7) = stk (bks g) -> nv g3 <= nv g7 ->
  (forall x c, In x l -> mkc x c -> c < nv g7 /\ ~ In c (rslots g e)) -> ert e3 = ert e -> St g7 e3.
Proof. intros g e g3 g7 e3 ne l H Er H3 R R0 El Nd Sp Vm Vs Rs K Nv Mk Te. pose proof (st_rs H) as Q.
  assert (Sp7 : susp g7 = susp g) by (unfold susp; rewrite K; reflexivity).
  assert (Rl : rslots g7 e3 = rslots g e) by exact (@rslots_keep _ _ _ _ Rs K Te).
  assert (In3 : forall r, In r (rslots g e) -> In r (rslots g3 ne)) by (intros r Ir; rewrite rslots_split, Sp; apply in_or_app; right; exact Ir).
  assert (Keep : forall r, In r (rslots g e) -> empty g7 r).
  { intros r Ir. apply (@keeps_empty g3 g7 l r R R0 El); [intros x Ix; exact (Nd x r Ix Ir)|]. apply (st_susp H3). rewrite Sp. exact Ir. }
  constructor.
  { intros c I0. rewrite Vs in I0. exact (st_vn H c I0). }
  { apply (@ns_step g3 g7 ne e3 l (st_ns H3) El Nv).
    - intros r Ir. rewrite Rl in Ir. exact (In3 _ Ir).
    - intros x c Ix Mc. rewrite Rl. exact (Mk x c Ix Mc). }
  - constructor.
    + rewrite Rl. intros r Ir. pose proof (rs_lt (st_rs H3) _ (In3 _ Ir)). lia.
    + rewrite Rl, Vm. exact (rs_vm Q).
    + rewrite Rl, Vs. exact (rs_vs Q).
    + rewrite Rs, Sp7, (@sblock_ert _ _ _ Te). exact (rs_dj Q).
  - rewrite Sp7. intros r Ir. apply Keep. rewrite rslots_split. apply in_or_app. right. exact Ir.
  - intros _ r Ir. rewrite Rs, (@sblock_ert _ _ _ Te) in Ir. apply Keep. rewrite rslots_split. apply in_or_app. left. exact Ir. Qed.

(* ---------- the end of a block ---------- *)
Lemma st_emit_end : forall g e o, Reach g0 g -> St g e -> Reach g0 (emit g [EEnd o]) /\ St (emit g [EEnd o]) e.
Proof. intros g e o R0 H.
  assert (R : Reach g (emit g [EEnd o])). { apply reach_always. constructor; [intro; exact Logic.I|constructor]. }
  split; [exact (reach_trans R0 R)|].
  apply (@st_ends g (emit g [EEnd o]) e e [EEnd o] R R0 eq_refl).
  - intros x [<-|[]]. reflexivity.
  - apply LifetimeCoverRun.stk_emit.
  - reflexivity.
  - apply le_n.
  - intros v c A. left. exists v. exact A.
  - intros c A. exact A.
  - auto.
  - intros x c [<-|[]] Mk. exact (no_mk_end Mk).
  - exact H.
  - reflexivity. Qed.
Lemma st_unbind : forall g e v, Reach g0 g -> St g e -> Reach g0 (gunbind g v) /\ St (gunbind g v) e.
Proof. intros g e v R0 H. unfold gunbind. destruct (rev (vstack g)) as [|o r] eqn:E; [split; assumption|].
  set (g1 := gset g (restore (vm g) v o) (rev r)).
  assert (R : Reach g g1) by (apply reach_same; reflexivity). split; [exact (reach_trans R0 R)|].
  assert (Vs : vstack g = rev r ++ [o]). { rewrite <- (rev_involutive (vstack g)), E. reflexivity. }
  apply (@st_ends g g1 e e [] R R0 eq_refl).
  - intros x [].
  - reflexivity.
  - reflexivity.
  - apply le_n.
  - intros u c A. change (vm g1) with (restore (vm g) v o) in A. destruct o as [y|]; cbn [restore] in A.
    + exfalso. apply (st_vn H y). rewrite Vs. apply in_or_app. right. left. reflexivity.
    + left. exists u. exact (CellNames.in_adel _ _ _ A).
  - intros c A. change (vstack g1) with (rev r) in A. rewrite Vs. apply in_or_app. left. exact A.
  - auto.
  - intros x c [].
  - exact H.
  - reflexivity. Qed.

Lemma st_gkill : forall e e0 n0 g, Reach g0 g -> St g e0 -> Reach g0 (gkill e n0 g) /\ St (gkill e n0 g) e0.
Proof. intros e e0 n0 g R0 H. rewrite CellNames.gkill_pop. generalize (rev (skipn n0 (decl e))) as l. intro l. revert e g R0 H.
  induction l as [|d l IH]; intros e g R0 H; cbn [fold_left]; [split; assumption|].
  unfold CellNames.pop1 at 2 4. cbv zeta.
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  assert (A2 : Reach g0 g2 /\ St g2 e0).
  { unfold g2. destruct (alook (eo e) (dn d)); [exact (st_emit_end _ R0 H)|split; assumption]. }
  destruct A2 as [R2 H2].
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (A3 : Reach g0 g3 /\ St g3 e0).
  { unfold g3. destruct (alook (vm g2) (dn d)); [exact (st_emit_end _ R2 H2)|split; assumption]. }
  destruct A3 as [R3 H3]. destruct (st_unbind (dn d) R3 H3) as [R4 H4]. apply IH; assumption. Qed.

Lemma kill_eret : forall e n0 sg e2 sg2, kill_decl e n0 sg = (Some e2, sg2) -> eret e2 = eret e.
Proof. intros e n0 sg e2 sg2 H. unfold kill_decl in H. unfold mbind at 1 in H.
  match type of H with context [mfold ?f ?l e sg] => assert (A : forall l0 x s0 y s1, mfold f l0 x s0 = (Some y, s1) -> eret y = eret x);
    [|destruct (mfold f l e sg) as [[e'|] s1] eqn:M; [|discriminate H]; apply A in M] end.
  { induction l0 as [|d l0 IH]; intros x s0 y s1 M; [unfold mfold, mret in M; injection M as <- _; reflexivity|].
    cbn [mfold] in M. unfold mbind at 1 in M.
    destruct (alook (eo x) (dn d)) as [oid|].
    - unfold mbind at 1 in M. destruct (kill oid s0) as [[u|] s2]; [|discriminate M]. unfold mret in M. rewrite (IH _ _ _ _ M). reflexivity.
    - unfold mret at 1 in M. rewrite (IH _ _ _ _ M). reflexivity. }
  unfold mret in H. injection H as <- _. cbn [eret ewhy]. exact M. Qed.

Lemma st_scope : forall e n0 sg e2 sg2 g, Reach g0 g -> St g e -> kill_decl e n0 sg = (Some e2, sg2) -> St (snapshot e2 sg2 (gkill e n0 g)) e2.
Proof. intros e n0 sg e2 sg2 g R0 H K. destruct (st_gkill e n0 R0 H) as [R [Vv Nn Q Sp Ru]]. constructor.
  - exact Vv.
  - pose proof (TypedStmts.ert_kill_decl _ _ _ _ _ K) as Te. destruct Nn as [N1 N2]. split; [|exact N2]. intros x r Ix Ir. apply (N1 x r Ix).
    unfold rslots, sblock, nslots in *. rewrite <- Te. exact Ir.
  - pose proof (TypedStmts.ert_kill_decl _ _ _ _ _ K) as Te. destruct Q as [A B C D]. constructor; unfold rslots, sblock, nslots in *; cbn [snapshot vm vstack nv rslot]; rewrite ?Te; assumption.
  - exact Sp.
  - intros E r Ir. apply Ru; [rewrite <- (@kill_eret _ _ _ _ _ K); exact E|]. rewrite <- (@sblock_ert _ _ _ (TypedStmts.ert_kill_decl _ _ _ _ _ K)). exact Ir. Qed.

(* ---------- declarations, and [eret] over a whole statement ---------- *)
Lemma st_decl : forall e v t g sg, Reach g0 g -> St g e -> alook (vm g) v = None ->
  let e1 := decl_var e v t in let g1 := snapshot e1 sg (gtemps (nv g) (atom (SDecl v t) e g sg e1 sg)) in Reach g0 g1 /\ St g1 e1.
Proof. intros e v t g sg R0 H Fv e1 g1.
  assert (Ra : Reach g (atom (SDecl v t) e g sg e1 sg)) by (apply reach_same; reflexivity).
  set (a := atom (SDecl v t) e g sg e1 sg) in *.
  set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
  assert (Re : Reach a (emit a ends)) by (apply reach_always, always_ends).
  assert (R1 : Reach g g1).
  { eapply reach_trans; [exact Ra|]. eapply reach_trans; [exact Re|]. apply reach_same; reflexivity. }
  split; [exact (reach_trans R0 R1)|].
  apply (@st_ends g g1 e e1 ends R1 R0).
  - reflexivity.
  - intros x I0. unfold ends in I0. apply in_map_iff in I0 as (c & <- & _). reflexivity.
  - change (stk (bks g1)) with (stk (bks (emit a ends))). rewrite LifetimeCoverRun.stk_emit. reflexivity.
  - reflexivity.
  - change (nv g1) with (S (nv g)). lia.
  - intros u c A. change (vm g1) with (aset (vm g) v (nv g)) in A. apply CellNames.in_aset in A as [A|A].
    + injection A as -> ->. right. right. apply le_n.
    + left. exists u. exact A.
  - intros c A. change (vstack g1) with (vstack g ++ [alook (vm g) v]) in A. rewrite Fv in A. apply in_app_or in A as [A|[A|[]]]; [exact A|discriminate A].
  - auto.
  - intros x c Ix (d0 & s0 & b0 & E0 & _). unfold ends in Ix. apply in_map_iff in Ix as (y & <- & _). discriminate E0.
  - exact H.
  - reflexivity. Qed.

Lemma st_obj : forall e v t i g sg, Reach g0 g -> St g e ->
  let e1 := decl_obj e v i t in let g1 := snapshot e1 sg (gtemps (nv g) (atom (SObj v t) e g sg e1 sg)) in
  alook (vm g) v = None -> Reach g0 g1 /\ St g1 e1.
Proof. intros e v t i g sg R0 H e1 g1 Fv.
  assert (Ra : Reach g (atom (SObj v t) e g sg e1 sg)) by (apply reach_same; reflexivity).
  set (a := atom (SObj v t) e g sg e1 sg) in *.
  set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
  assert (Re : Reach a (emit a ends)) by (apply reach_always, always_ends).
  assert (R1 : Reach g g1).
  { eapply reach_trans; [exact Ra|]. eapply reach_trans; [exact Re|]. apply reach_same; reflexivity. }
  split; [exact (reach_trans R0 R1)|].
  apply (@st_ends g g1 e e1 ends R1 R0).
  - reflexivity.
  - intros x I0. unfold ends in I0. apply in_map_iff in I0 as (c & <- & _). reflexivity.
  - change (stk (bks g1)) with (stk (bks (emit a ends))). rewrite LifetimeCoverRun.stk_emit. reflexivity.
  - reflexivity.
  - change (nv g1) with (nv g). apply le_n.
  - intros u c A. change (vm g1) with (adel (vm g) v) in A. left. exists u. exact (CellNames.in_adel _ _ _ A).
  - intros c A. change (vstack g1) with (vstack g ++ [alook (vm g) v]) in A. rewrite Fv in A. apply in_app_or in A as [A|[A|[]]]; [exact A|discriminate A].
  - auto.
  - intros x c Ix (d0 & s0 & b0 & E0 & _). unfold ends in Ix. apply in_map_iff in Ix as (y & <- & _). discriminate E0.
  - exact H.
  - reflexivity. Qed.

(** a statement without sub-statement, [SObj] included *)
Lemma st_step : forall (Q:prog) I rt f sc O s e g sg e1 sg1, Inv I sc g e -> TyE O I rt e -> body_ok Q I rt s ->
  match s with SDecl _ _ | SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end ->
  exec_s Q (S f) s e sg = (Some e1, sg1) -> St g e -> eret e = None -> (forall v t, s = SObj v t -> alook (vm g) v = None) ->
  Reach g0 (snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1))) /\ St (snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1))) e1.
Proof. intros Q I rt f sc O s e g sg e1 sg1 V Ty Bo Sh X H Er Fo.
  destruct (Bo s (st_self s)) as [Wf0 _].
  destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
  - destruct s; try discriminate So. cbn [exec_s] in X. unfold mbind, mkobj, mret in X. injection X as <- <-.
    exact (@st_obj e v t (S (nid sg)) g _ (iv_sync V) H (Fo v t eq_refl)).
  - assert (Pl : leafp s). { destruct s; try discriminate So; try (destruct Sh); exact Logic.I. }
    assert (Ra : Reach g (atom s e g sg e1 sg1)) by (apply (@atom_reach _ Q (S f) s e g sg e1 sg1 X), sync_even, (iv_sync V)).
    split.
    { eapply reach_trans; [exact (iv_sync V)|]. eapply reach_trans; [exact Ra|].
      eapply reach_trans; [apply reach_always, always_ends|]. apply reach_same; reflexivity. }
    set (F := mkFr 0 I rt [] [] [] None [] 1 (0,0)).
    assert (Pp : plain s) by (destruct s; try exact Pl; exact Logic.I).
    destruct (@LifetimeCover.leaf_env _ Q f s e sg e1 sg1 O F Pp Wf0 Ty X) as [Mo _].
    assert (M : LifetimeCover.Mod e e1 (st_defs s)) by (destruct s; try exact Mo; destruct Pl).
    exact (@st_leaf Q I rt f sc O s e g sg e1 sg1 V Ty Bo Pl X M H (fun _ _ => Er) (@ret_leaf Q f s e sg e1 sg1 X) (bd_of V Ty)). Qed.

(* ---------- what the log asks of the ghost's cells ---------- *)
Lemma exists_last_split : forall (a b l1:list event) x1 l2 x2 l3, a ++ b = l1 ++ x1 :: l2 ++ x2 :: l3 -> ~ In x2 b ->
  exists m3, a = l1 ++ x1 :: l2 ++ x2 :: m3.
Proof. induction a as [|y a IH]; intros b l1 x1 l2 x2 l3 E N.
  - exfalso. apply N. cbn [app] in E. rewrite E. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
  - destruct l1 as [|z l1]; cbn [app] in *.
    + injection E as -> E. revert l2 E. clear IH. intro l2. revert a. induction l2 as [|w l2 IH2]; intros a E; cbn [app] in *.
      * destruct a as [|w a]; cbn [app] in E; [exfalso; apply N; rewrite E; left; reflexivity|]. injection E as -> E. exists a. reflexivity.
      * destruct a as [|w' a]; cbn [app] in E.
        { exfalso. apply N. rewrite E. right. apply in_or_app. right. left. reflexivity. }
        injection E as -> E. destruct (IH2 a E) as (m3 & Em). exists m3. injection Em as Em. rewrite Em. reflexivity.
    + injection E as -> E. destruct (IH b l1 x1 l2 x2 l3 E N) as (m3 & Em). exists m3. rewrite Em. reflexivity. Qed.
Lemma cells_low : forall I sc g e, Inv I sc g e -> forall c, In c (RecordLog.gcells g) -> c < nv g.
Proof. intros I sc g e V c H. unfold RecordLog.gcells, RecordLog.cv in H. apply in_flat_map in H as (m & Im & Ic). apply in_map_iff in Ic as ((v,c') & E & Ic). cbn [snd] in E. subst c'.
  destruct Im as [<-|Im].
  - exact (iv_lt V _ (alook_In_nd _ _ _ (iv_vnd V) Ic)).
  - unfold RecordLog.vks in Im. apply in_map_iff in Im as (x & <- & Ix). exact (iv_deep V _ _ _ Ix Ic). Qed.
Lemma cells_vm : forall g c, In c (vmv g) -> In c (RecordLog.gcells g).
Proof. intros g c H. unfold RecordLog.gcells, RecordLog.cv. cbn [flat_map]. apply in_or_app. left. exact H. Qed.
Lemma cells_sub : forall g g1, incl (vmv g1) (vmv g) -> stk (bks g1) = stk (bks g) -> incl (RecordLog.gcells g1) (RecordLog.gcells g).
Proof. intros g g1 H K c I0. unfold RecordLog.gcells, RecordLog.cv, RecordLog.vks in *. rewrite K in I0. cbn [flat_map] in *.
  apply in_app_or in I0 as [I0|I0]; apply in_or_app; [left; exact (H c I0)|right; exact I0]. Qed.
Lemma cstep_sub : forall g g1, (forall c, In c (RecordLog.gcells g) -> c < nv g) -> nv g <= nv g1 -> incl (RecordLog.gcells g1) (RecordLog.gcells g) -> RecordLog.cstep g g1.
Proof. intros g g1 L N H. split; [exact N|]. intros c I0. pose proof (H c I0) as J. pose proof (L c J). split; [lia|left; exact J]. Qed.
Lemma NM_incl : forall V V' l, incl V V' -> NM V l -> NM V' l.
Proof. intros V V' l H N l1 e1 l2 e2 l3 c E M Ho. apply H. exact (N _ _ _ _ _ _ E M Ho). Qed.

(** a statement without sub-statement, for the log *)
Lemma tp_step : forall (Q:prog) I rt f sc O s e g sg e1 sg1, Inv I sc g e -> TyE O I rt e -> body_ok Q I rt s ->
  match s with SDecl _ _ | SCall _ _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => False | _ => True end ->
  exec_s Q (S f) s e sg = (Some e1, sg1) ->
  let g1 := snapshot e1 sg1 (gtemps (nv g) (atom s e g sg e1 sg1)) in
  forall l, evs g1 = rev l ++ evs g -> RecordLog.TP g g1 l.
Proof. intros Q I rt f sc O s e g sg e1 sg1 V Ty Bo Sh X g1 l El.
  destruct (Bo s (st_self s)) as [Wf0 _].
  set (a := atom s e g sg e1 sg1) in *.
  set (ends := map (fun c => EEnd (vobj c)) (filter (fun c => negb (existsb (Nat.eqb c) (frame_cells a))) (seq (nv g) (nv a - nv g)))).
  assert (Core : exists la, evs a = rev la ++ evs g /\ nv g <= nv a /\ good (vmv g) (nv g) (nv a) la /\ incl (vmv a) (vmv g) /\
                 (forall c, In c (vmv g) -> In c (vmv a) \/ (exists v t, s = SObj v t)) /\ stk (bks a) = stk (bks g)).
  { destruct (match s with SObj _ _ => true | _ => false end) eqn:So.
    - destruct s; try discriminate So. exists []. split; [reflexivity|]. split; [apply le_n|]. split; [apply good_nil|].
      split; [|split; [intros; right; eauto|reflexivity]]. intros c I0. change (vmv a) with (map snd (adel (vm g) v)) in I0.
      apply in_map_iff in I0 as (p & Ec & I0). apply in_map_iff. exists p. split; [exact Ec|exact (CellNames.in_adel _ _ _ I0)].
    - assert (Pl : leafp s). { destruct s; try discriminate So; try (destruct Sh); exact Logic.I. }
      destruct (@atom_temp _ Q I rt f s e g sg e1 sg1 Pl Wf0 X (bd_of V Ty)) as (la & Ela & Na & Gd). fold a in Ela, Na, Gd.
      destruct (@atom_grow _ Q I rt f s e g sg e1 sg1 Pl Wf0 X) as [Gv _ _ Gk _ _]. fold a in Gv, Gk.
      assert (Vm : vmv a = vmv g) by (unfold vmv; rewrite Gv; reflexivity).
      exists la. split; [exact Ela|]. split; [exact Na|]. split; [exact Gd|]. rewrite Vm. split; [apply incl_refl|]. split; [intros c I0; left; exact I0|exact Gk]. }
  destruct Core as (la & Ela & Na & [Gf Gn] & Inc & Back & Ka).
  assert (Vm1 : vm g1 = vm a) by reflexivity.
  assert (K1 : stk (bks g1) = stk (bks g)).
  { change (stk (bks g1)) with (stk (bks (emit a ends))). rewrite LifetimeCoverRun.stk_emit. exact Ka. }
  assert (N1 : nv g1 = nv a) by reflexivity.
  assert (Ev : l = la ++ ends).
  { change (evs g1) with (rev ends ++ evs a) in El. rewrite Ela, app_assoc, <- rev_app_distr in El.
    apply app_inv_tail in El. apply (f_equal (@rev event)) in El. rewrite !rev_involutive in El. symmetry. exact El. }
  assert (Cs : RecordLog.cstep g g1).
  { apply cstep_sub; [exact (cells_low V)|lia|]. apply cells_sub; [|exact K1]. unfold vmv at 1. rewrite Vm1. exact Inc. }
  assert (Mke : mkless ends).
  { intros x c I0 (d & s0 & b & E & _). unfold ends in I0. apply in_map_iff in I0 as (y & <- & _). discriminate E. }
  assert (Nhe : forall x c, In x ends -> ~ hotc x c).
  { intros x c I0 (y & Iy & _). unfold ends in I0. apply in_map_iff in I0 as (z & <- & _). destruct Iy. }
  (* a cell of the names before, that a statement mentions, is one after: an object declaration makes no event of its own *)
  assert (Inn : forall c, (exists x, In x la /\ (hotc x c \/ mkc x c)) -> In c (vmv g) -> In c (vmv a)).
  { intros c (x & Ix & _) I0. destruct (Back c I0) as [K|(v & t & Es)]; [exact K|].
    exfalso. subst a. rewrite Es in Ela. cbn [atom gset evs] in Ela. destruct la as [|y r]; [destruct Ix|].
    apply (f_equal (@length event)) in Ela. rewrite length_app, length_rev in Ela. cbn [length] in Ela. lia. }
  split; [exact Cs|]. rewrite Ev. split.
  - intros x c Ix Hm. apply in_app_or in Ix as [Ix|Ix].
    2:{ exfalso. destruct Hm as [Hm|Hm]; [exact (Nhe _ _ Ix Hm)|exact (Mke _ _ Ix Hm)]. }
    rewrite Forall_forall in Gf. destruct (Gf x Ix c Hm) as [Lt B]. split; [lia|]. destruct B as [B|B]; [left|right; left; exact B].
    apply cells_vm. unfold vmv. rewrite Vm1. apply Inn; [eauto|exact B].
  - intros l1 x1 l2 x2 l3 c E Mk Ho.
    assert (I2 : In x2 la /\ In x1 la).
    { assert (I1 : In x1 (la ++ ends)) by (rewrite E; apply in_or_app; right; left; reflexivity).
      assert (I2 : In x2 (la ++ ends)). { rewrite E. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity. }
      apply in_app_or in I1 as [I1|I1]; [|destruct (Mke _ _ I1 Mk)]. apply in_app_or in I2 as [I2|I2]; [auto|destruct (Nhe _ _ I2 Ho)]. }
    apply cells_vm. unfold vmv. rewrite Vm1. apply Inn; [exists x1; split; [exact (proj2 I2)|right; exact Mk]|].
    assert (Mka : mkless ends) by exact Mke.
    destruct (@exists_last_split la ends l1 x1 l2 x2 l3 E) as (m3 & Ela2); [intro J; exact (Nhe _ _ J Ho)|].
    exact (Gn _ _ _ _ _ _ Ela2 Mk Ho). Qed.

Lemma li_low : forall W sn sig g L, RecordLog.LI W sn sig g L -> forall c, In c (RecordLog.gcells g) -> c < nv g.
Proof. intros W sn sig g L (_ & _ & n & _ & _ & C) c I0. exact (proj1 (C c I0)). Qed.
Lemma gkill_sub : forall e n0 g, Vn g -> incl (vmv (gkill e n0 g)) (vmv g) /\ nv (gkill e n0 g) = nv g /\ stk (bks (gkill e n0 g)) = stk (bks g).
Proof. intros e n0 g. rewrite CellNames.gkill_pop. generalize (rev (skipn n0 (decl e))) as l. intro l. revert e g.
  induction l as [|d l IH]; intros e g V; cbn [fold_left snd]; [split; [apply incl_refl|split; reflexivity]|].
  destruct (CellNames.pop1 (e,g) d) as [e_ g_] eqn:P1. unfold CellNames.pop1 in P1. injection P1 as <- <-.
  set (g2 := match alook (eo e) (dn d) with Some oid => emit g [EEnd (oobj oid)] | None => g end).
  set (g3 := match alook (vm g2) (dn d) with Some c => emit g2 [EEnd (vobj c)] | None => g2 end).
  assert (S2 : CellNames.same_ g g2) by (unfold g2; destruct (alook (eo e) (dn d)); [apply CellNames.emit_same|repeat split]).
  assert (S3 : CellNames.same_ g2 g3) by (unfold g3; destruct (alook (vm g2) (dn d)); [apply CellNames.emit_same|repeat split]).
  destruct S2 as (V2 & T2 & N2 & K2). destruct S3 as (V3 & T3 & N3 & K3).
  set (g4 := gunbind g3 (dn d)).
  assert (A : incl (vmv g4) (vmv g) /\ Vn g4 /\ nv g4 = nv g /\ stk (bks g4) = stk (bks g)).
  { unfold g4, gunbind. destruct (rev (vstack g3)) as [|o r] eqn:E.
    - split; [unfold vmv; rewrite V3, V2; apply incl_refl|]. split; [intros c; rewrite T3, T2; apply V|]. split; congruence.
    - assert (Vs : vstack g3 = rev r ++ [o]). { rewrite <- (rev_involutive (vstack g3)), E. reflexivity. }
      assert (On : o = None).
      { destruct o as [y|]; [|reflexivity]. exfalso. apply (V y). rewrite <- T2, <- T3, Vs. apply in_or_app. right. left. reflexivity. }
      subst o. split; [|split; [|split; cbn [gset nv bks]; congruence]].
      + intros c I0. unfold vmv in *. cbn [gset vm restore] in I0. apply in_map_iff in I0 as (p & Ec & I0). apply CellNames.in_adel in I0.
        rewrite V3, V2 in I0. apply in_map_iff. eauto.
      + intros c I0. cbn [gset vstack] in I0. apply (V c). rewrite <- T2, <- T3, Vs. apply in_or_app. left. exact I0. }
  destruct A as (A1 & A2 & A3 & A4). destruct (IH (unbind e d) g4 A2) as (B1 & B2 & B3).
  split; [eapply incl_tran; eassumption|]. split; congruence. Qed.
End WithTable.

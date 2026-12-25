(** TypedStmts.v -- every event that a statement records, finished or stuck, is typed ([Typed]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Wf Trace TraceSem SimInv CoreInv PlaceLemma SimpleStmts RunKinds TypedTrace VouchedEvents TypedPlace.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

Definition TY (g:ghost) : Prop := let tr := rev (evs g) in Typed tr /\ Vouched tr /\ BK g /\ books g tr.
Lemma ty_of : forall g tr, books g tr -> TY g -> Typed tr /\ Vouched tr /\ BK g.
Proof. intros g tr (E&_) H. unfold TY in H. rewrite E in H. tauto. Qed.
Lemma ty_to : forall g tr, books g tr -> BK g -> Typed tr -> Vouched tr -> TY g.
Proof. intros g tr B K T V. pose proof B as (E&_). unfold TY. rewrite E. auto. Qed.
Lemma ty_app : forall g tr l, books g tr -> BK g -> Typed (tr ++ l) -> Vouched (tr ++ l) -> TY (emit g l).
Proof. intros g tr l B K T V. apply (ty_to _ (tr ++ l)); [apply books_emit; exact B|eapply bk_emit; eauto|exact T|exact V]. Qed.
Lemma ty_evs : forall g g', evs g' = evs g -> torig (bks g') = torig (bks g) -> marks (bks g') = marks (bks g) ->
  tst (bks g') = tst (bks g) -> tn (bks g') = tn (bks g) -> TY g -> TY g'.
Proof. intros g g' E A B C D (T&V&K&(Bk1&Bk2&Bk3)). unfold TY. rewrite E. split; [exact T|]. split; [exact V|]. split; [exact (bk_same g g' E A B K)|].
  unfold books. rewrite E, C, D. auto. Qed.
Lemma names_fields : forall p, names (fields p) = true.
Proof. induction p as [|f r IH]; [reflexivity|]. exact IH. Qed.
Lemma vfree_nev : forall e, vfree e = true -> nev e.
Proof. intros e H l I. destruct e; try discriminate H; cbn [main_accs map fst] in I; destruct I as [<-|[]] || destruct I; exact H. Qed.
(** events that read through nothing *)
Lemma emit_app_ : forall g a b, emit (emit g a) b = emit g (a ++ b).
Proof. intros. unfold emit. cbn [evs vm vstack nv rslot bks]. rewrite rev_app_distr, app_assoc, fold_left_app. reflexivity. Qed.
Lemma ty_emit : forall g l, TY g -> (forall e, In e l -> vfree e = true) -> TY (emit g l).
Proof. intros g l (T&V&K&B) N. apply (ty_app g _ l B K); [apply typed_names; [exact T|intros e I; apply vfree_nev, N, I]|apply vouched_free; assumption]. Qed.
End WithTable.
Ltac nv := let e := fresh in let I := fresh in intros e I; cbn [In] in I;
  repeat (destruct I as [I|I]; [subst e; cbn [vfree snd]; first [reflexivity | apply names_fields]|]); destruct I.
Section WithTable.
Context {TB:Table}.

(* ---------- a movement out of a variable (or a result slot, or a parameter slot) ---------- *)
Lemma var_move : forall tr c sk l lam f tk H b pb dsb, Typed tr -> Vouched tr -> Rep tr H -> In (vplace c, VRef sk l lam f) H ->
  evl (now tr) b = Some (pb,dsb) -> t2_ok (excl tr) dsb = true -> hd_stor tr dsb ->
  vlw tr b -> names (snd b) = true \/ Nat.even (fst pb) = true ->
  (Nat.odd (fst pb) = true -> snd pb = []) ->
  Typed (tr ++ move_ev (vloc_ c) b sk tk) /\ Vouched (tr ++ move_ev (vloc_ c) b sk tk).
Proof.
  intros tr c sk l lam f tk H b pb dsb T V R I Eb Tb Wb Vb Nb Wp.
  assert (Tok : sk <> KR -> exists t, look (sm (now tr)) (vplace c) = Some t /\ tribe_ok tr sk t = true).
  { intros NK. destruct (val_at _ _ _ _ _ _ (R _ I) NK) as (t&Lt&_&Ot&_). exists t. split; [exact Lt|exact Ot]. }
  split.
  - eapply (typed_move tr (vloc_ c) b sk tk (vplace c) [] pb dsb T); auto; try reflexivity; try (intros; apply hd_nil).
  - eapply (vmove tr (vloc_ c) b sk tk (vplace c) [] pb dsb V); try reflexivity; try exact Eb; try exact Vb.
    all: try (apply vlw_names; reflexivity).
    + intros NK. destruct (Tok NK) as (t&Lt&Ot). exists t. split; [exact Lt|exact (proj1 (tribe_facts _ _ _ Ot NK))].
    + intros _ Ev. unfold vplace in Ev. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate.
    + intros _. destruct Nb as [Nb|Nb]; [left; exact Nb|right]. intros Q. rewrite <- Q in Nb. unfold vplace in Nb. cbn [fst] in Nb. rewrite vobj_odd in Nb. discriminate.
    + exact Wp.
Qed.
Lemma ty_mv_var : forall g tr e w b tk pb dsb H, books g tr -> TY g -> Rep tr H -> (forall x, alook (ev e) w = Some x -> x <> VDead -> In (vp (vm g) w, x) H) ->
  evl (now tr) b = Some (pb,dsb) -> t2_ok (excl tr) dsb = true -> hd_stor tr dsb ->
  vlw tr b -> names (snd b) = true \/ Nat.even (fst pb) = true ->
  (Nat.odd (fst pb) = true -> snd pb = []) -> TY (emit g (mv_var e g w b tk)).
Proof.
  intros g tr e w b tk pb dsb H B Ty R Hw Eb Tb Wb Vb Nb Wp. destruct (ty_of _ _ B Ty) as (T&V&K).
  unfold mv_var, vkd. destruct (alook (ev e) w) as [[|k l lam f]|] eqn:A; try (apply ty_emit; [exact Ty|intros ? []]).
  destruct (var_move tr (vc g w) k l lam f tk H b pb dsb T V R) as [T' V']; auto.
  { apply Hw; [reflexivity|discriminate]. }
  exact (ty_app g tr _ B K T' V').
Qed.

(* ---------- a load into a binding ---------- *)
Lemma ld_typed : forall tr g a v k l lam f tk H pa ds, Typed tr -> Vouched tr -> Good tr -> Rep tr H -> (k <> KR -> In (pa, VRef k l lam f) H) ->
  evl (now tr) a = Some (pa,ds) -> t2_ok (excl tr) ds = true -> vlw tr a ->
  (kx k = true -> forallb (excl tr) ds = true) -> (k = KX -> kind_to k tk = KM -> hd_stor tr ds) -> (k <> KR -> marked tr pa ds) -> (is_transfer k tk = true -> names (snd a) = true) ->
  (k = KM -> pa <> vplace (nv g)) ->
  Typed (tr ++ ld_evs g a v k tk) /\ Vouched (tr ++ ld_evs g a v k tk).
Proof.
  intros tr g a v k l lam f tk H pa ds T V G R Hd Ev T2_ Va Xd Hm Mk Nx Pc.
  assert (Tok : k <> KR -> exists t, look (sm (now tr)) pa = Some t /\ tribe_ok tr k t = true).
  { intros NK. destruct (val_at _ _ _ _ _ _ (R _ (Hd NK)) NK) as (t&Lt&_&Ot&_). exists t. split; [exact Lt|exact Ot]. }
  assert (Plain : forall b tk0 pb, evl (now tr) b = Some (pb,[]) -> names (snd b) = true -> (is_transfer k tk0 = true -> names (snd a) = true) ->
     (k = KX -> kind_to k tk0 = KM -> hd_stor tr ds) -> snd pb = [] -> Typed (tr ++ move_ev a b k tk0) /\ Vouched (tr ++ move_ev a b k tk0)).
  { intros b tk0 pb Eb Nb Nx0 Hm0 Wp0. split.
    - apply (typed_move tr a b k tk0 pa ds pb [] T Ev T2_ Eb eq_refl (hd_nil tr) Tok Xd Nx0 Hm0).
    - apply (vmove tr a b k tk0 pa ds pb [] V Ev Va Eb (vlw_names _ _ Nb)).
      + intros NK. destruct (Tok NK) as (t&Lt&Ot). exists t. split; [exact Lt|exact (proj1 (tribe_facts _ _ _ Ot NK))].
      + intros NK Ev0. destruct (Tok NK) as (t&Lt&_). exact (Mk NK t Lt Ev0).
      + intros _. left. exact Nb.
      + intros _. exact Wp0. }
  assert (Ld : (k = KM /\ tk = Some KS) \/ ld_evs g a v k tk = move_ev a (vloc_ (vc g v)) k tk) by (unfold ld_evs; destruct k, tk as [[]|]; auto).
  destruct Ld as [[Km Ks]|E].
  2:{ rewrite E. apply (Plain (vloc_ (vc g v)) tk (vplace (vc g v))); [reflexivity|reflexivity|exact Nx|exact Hm|reflexivity]. }
  set (c := nv g).
  assert (E : ld_evs g a v k tk = move_ev a (vloc_ c) KM None ++ move_ev (vloc_ c) (vloc_ (vc g v)) KM (Some KS)).
  { unfold ld_evs. rewrite Km, Ks. reflexivity. }
  assert (NK : k <> KR) by (rewrite Km; discriminate).
  destruct (fun Nx0 Hm0 => Plain (vloc_ c) None (vplace c) eq_refl eq_refl Nx0 Hm0 eq_refl) as [T1 V1].
  { rewrite Km. discriminate. }
  { rewrite Km. discriminate. }
  rewrite Km in T1, V1.
  assert (C1 : Good (tr ++ move_ev a (vloc_ c) KM None) /\ Rep (tr ++ move_ev a (vloc_ c) KM None) [(vplace c, VRef KM l lam f)]).
  { apply (move_rep tr a (vloc_ c) pa (vplace c) KM l lam f None [(pa, VRef KM l lam f)] _ G).
    - intros h [<-|[]]. apply R. rewrite <- Km. apply Hd. exact NK.
    - exists ds. exact Ev.
    - apply runs_var.
    - left. reflexivity.
    - discriminate.
    - intros h [<-|[]]. right. left. reflexivity. }
  destruct C1 as [G4 R4]. rewrite E, !app_assoc.
  apply (var_move _ c KM l lam f (Some KS) [(vplace c, VRef KM l lam f)] (vloc_ (vc g v)) (vplace (vc g v)) [] T1 V1 R4 (or_introl eq_refl));
    [reflexivity|reflexivity|apply hd_nil|apply vlw_names; reflexivity|left; reflexivity|intros _; reflexivity].
Qed.

(* ---------- a new reference into a binding ---------- *)
Lemma def_new_typed : forall g v k tk mk tr, books g tr -> TY g -> Good tr -> k <> KR ->
  (forall c, Typed (tr ++ mk (vloc_ c)) /\ Vouched (tr ++ mk (vloc_ c)) /\
     exists t, look (mem_of (tr ++ mk (vloc_ c))) (vplace c) = Some t /\ tribe_ok (tr ++ mk (vloc_ c)) k t = true) ->
  TY (def_new g v k tk mk).
Proof.
  intros g v k tk mk tr B Ty G NK Mk. unfold def_new. destruct (ty_of _ _ B Ty) as (_&_&K).
  assert (D : TY (emit g (mk (vloc_ (vc g v))))).
  { destruct (Mk (vc g v)) as (T1&V1&_). exact (ty_app g tr _ B K T1 V1). }
  destruct tk as [k'|]; [|exact D]. destruct (kd_decays k k'); [|exact D].
  unfold gfresh. set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)).
  assert (B1 : books g1 tr) by exact B. assert (K1 : BK g1) by exact K. destruct (Mk (nv g)) as (T1&V1&t&L&O).
  change (vc g1 v) with (vc g v).
  apply (ty_app g1 tr _ B1 K1); rewrite app_assoc.
  - eapply (typed_move _ (vloc_ (nv g)) (vloc_ (vc g v)) k (Some k') (vplace (nv g)) [] (vplace (vc g v)) [] T1);
      [reflexivity|reflexivity|reflexivity|reflexivity|apply hd_nil| |reflexivity|reflexivity|intros _ _; apply hd_nil].
    intros _. exists t. split; [exact L|exact O].
  - eapply (vmove _ (vloc_ (nv g)) (vloc_ (vc g v)) k (Some k') (vplace (nv g)) [] (vplace (vc g v)) [] V1); try reflexivity.
    all: try (apply vlw_names; reflexivity). all: try (intros _; left; reflexivity).
    + intros _. exists t. split; [exact L|exact (proj1 (tribe_facts _ _ _ O NK))].
    + intros _ Ev. unfold vplace in Ev. cbn [fst] in Ev. rewrite vobj_odd in Ev. discriminate.
Qed.
(** the reference that a reference expression makes *)
Lemma make_typed : forall tr ps ds k l src c, Typed tr -> Vouched tr -> Good tr -> evl (now tr) src = Some (ps,ds) -> ps = eloc l -> k <> KR ->
  t2_ok (excl tr) ds = true -> (mk_ k = true -> hd_stor tr ds) -> (kx k = true -> forallb (excl tr) ds = true) ->
  vlw tr src ->
  Typed (tr ++ [EMake (vloc_ c) src (tribe_of k)]) /\ Vouched (tr ++ [EMake (vloc_ c) src (tribe_of k)]) /\
  exists t, look (mem_of (tr ++ [EMake (vloc_ c) src (tribe_of k)])) (vplace c) = Some t /\ tribe_ok (tr ++ [EMake (vloc_ c) src (tribe_of k)]) k t = true.
Proof.
  intros tr ps ds k l src c T V G Es Ps NK T2_ W X Vs. split; [|split].
  - apply typed_snoc; [exact T|]. eapply (evok_make tr (vloc_ c) (vplace c) src ps ds (tribe_of k)); try reflexivity; try assumption.
    + intros M. apply W. destruct k; try discriminate M; try reflexivity; congruence.
    + intros M. apply X. destruct k; try discriminate M; try reflexivity; congruence.
  - apply vouched_snoc; [exact V|]. eapply vnow_two; [reflexivity|exact Vs|apply vlw_names; reflexivity| |exact Logic.I|intros _; reflexivity|exact Logic.I].
    cbn [reven]. unfold plc. rewrite Es, Ps. apply eloc_even.
  - assert (R0 : Rep tr []) by (intros h []).
    destruct (make_rep tr (vloc_ c) src (vplace c) ps k l [] (FN 0) [] [(vplace c, VRef k l [] (FN 0))] G R0 (runs_var _ _)) as [_ R]; auto.
    { exists ds. exact Es. }
    { intros h [<-|[]]. right. reflexivity. }
    destruct (val_at _ _ _ _ _ _ (R _ (or_introl eq_refl)) NK) as (t&Lt&_&Ot&_). eauto.
Qed.
Lemma put_typed : forall g tr x c l, books g tr -> TY g -> TY (emit g [EPut (eloc c) x (eloc l)]).
Proof.
  intros g tr x c l B Ty. destruct (ty_of _ _ B Ty) as (T&V&K). apply (ty_app g tr _ B K).
  - apply typed_names; [exact T|]. intros e [<-|[]]. apply nev_quiet. reflexivity.
  - apply vouched_snoc; [exact V|]. split; [split; [intros y []|exact Logic.I]|]. split; [apply eloc_even|]. split; [exact Logic.I|].
    cbn [wpath]. intro O. rewrite <- Nat.negb_even, eloc_even in O. discriminate O.
Qed.

Lemma wild_typed : forall tr k l c, Typed tr -> Vouched tr -> Good tr -> k <> KR ->
  Typed (tr ++ [EWild (vloc_ c) (tribe_of k) (eloc l)]) /\ Vouched (tr ++ [EWild (vloc_ c) (tribe_of k) (eloc l)]) /\
  exists t, look (mem_of (tr ++ [EWild (vloc_ c) (tribe_of k) (eloc l)])) (vplace c) = Some t /\ tribe_ok (tr ++ [EWild (vloc_ c) (tribe_of k) (eloc l)]) k t = true.
Proof.
  intros tr k l c T V G NK. split; [|split].
  - apply typed_names; [exact T|]. intros e [<-|[]] x [<-|[]]. reflexivity.
  - apply vouched_snoc; [exact V|]. eapply vnow_one; [reflexivity|apply vlw_names; reflexivity|apply eloc_even|exact Logic.I|intros _; reflexivity|exact Logic.I].
  - assert (R0 : Rep tr []) by (intros h []).
    destruct (wild_rep tr (vloc_ c) (vplace c) k l [] (FN 0) [] [(vplace c, VRef k l [] (FN 0))] G R0 (runs_var _ _) NK) as [_ R].
    { intros h [<-|[]]. right. reflexivity. }
    destruct (val_at _ _ _ _ _ _ (R _ (or_introl eq_refl)) NK) as (t&Lt&_&Ot&_). eauto.
Qed.

(* ---------- the way to a place, from a frame ---------- *)
Lemma wf_place_spec : forall ti pl t, wf_place ti pl = Some t -> managed_path ti pl = true /\ place_ty ti pl = Some t.
Proof. intros ti pl t H. unfold wf_place in H. destruct (managed_path ti pl); [|discriminate H]. destruct (x_cells ti pl && x_seen ti pl) eqn:E; cbn [andb] in H; rewrite E in H; [auto|discriminate H]. Qed.
Lemma wf_place_cells : forall ti pl t, wf_place ti pl = Some t -> x_cells ti pl = true /\ x_seen ti pl = true.
Proof. intros ti pl t H. unfold wf_place in H. destruct (managed_path ti pl); [|discriminate H]. destruct (x_cells ti pl), (x_seen ti pl); try discriminate H. auto. Qed.
(** the way of a statement, whether it gets through or not *)
Lemma way_typed : forall O I rt e pl g sg g' lc r sg1 t tr H, TyE O I rt e -> TyH O sg -> wf_place I pl = Some t ->
  tplace e g pl sg = (g', lc, r, sg1) -> books g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H -> Typed tr -> BK g -> Vouched tr ->
  exists s2, sg1 = s2 /\ same_mem sg s2 /\ typed_at O I H g tr (chosen pl sg) t g' lc r.
Proof.
  intros O I rt e pl g sg g' lc r sg1 t tr H E Hp W T B G R U HV HC Ty Bk Vd. pose proof (proj1 (wf_place_cells _ _ _ W)) as Xs. apply wf_place_spec in W as [M P].
  unfold tplace in T. set (s2 := match elems_pl pl sg with (_, s) => s end) in *.
  assert (Ms : same_mem sg s2). { unfold s2. destruct (elems_pl pl sg) as [r0 s0] eqn:El. exact (elems_mem _ _ _ _ El). }
  assert (Hp2 : TyH O s2). { apply (TyH_hsame (s:=sg)); [|exact Hp]. destruct Ms as (A&_&_&B0&C&D0&_&Ot). repeat split; assumption. }
  assert (HC2 : cells_held s2 H). { intros l x C. apply HC. unfold cellv in *. destruct Ms as (A&_). rewrite A in C. exact C. }
  destruct (chosen_static I pl sg) as (C1&_&_&C4).
  destruct (tres_typed O I rt e E (chosen pl sg) g s2 g' lc r sg1 t tr H T Hp2 ltac:(rewrite C1; exact M) ltac:(rewrite chosen_cells; exact Xs) ltac:(rewrite C4; exact P) B G R U HV HC2 Ty Bk Vd) as [-> Q].
  exists s2. auto.
Qed.
(** ... and when it gets through *)
Lemma place_step : forall O I rt g tr e sg Or vs pl t r s1, Fr g tr e sg Or vs -> TyE O I rt e -> TyH O sg -> wf_place I pl = Some t ->
  res e pl sg = (Some r, s1) -> TY g ->
  let l := fst (fst r) in
  exists g' lc0 orig s2 tr1 ds, tplace e g pl sg = (g', lc0, Some (l,orig), s2) /\ books g' (tr ++ tr1) /\ same_frame g g' /\ Good (tr ++ tr1)
    /\ Rep (tr ++ tr1) (Hall e g sg Or) /\ Typed (tr ++ tr1) /\ evl (now (tr ++ tr1)) lc0 = Some (eloc l, ds) /\ t2_ok (excl (tr ++ tr1)) ds = true
    /\ at_ty O l t /\ (excl_path I pl = true -> forallb (excl (tr ++ tr1)) ds = true) /\ (storable I pl = true -> hd_stor (tr ++ tr1) ds)
    /\ same_mem sg s2 /\ objt s1 = objt sg
    /\ BK g' /\ Vouched (tr ++ tr1) /\ vlw (tr ++ tr1) lc0.
Proof.
  intros O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty l.
  destruct (resolve_fr e pl g sg r s1 tr (Hall e g sg Or) Rs (fr_books _ _ _ _ _ _ F) (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F)
    (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) (fr_cells g e sg sg Or eq_refl)) as (g'&lc0&orig&s2&tr1&T&B&S&G&R&Ru&Ms&M1).
  destruct (way_typed O I rt e pl g sg g' lc0 (Some (fst (fst r), orig)) s2 t tr (Hall e g sg Or) E Hp W T (fr_books _ _ _ _ _ _ F)
    (fr_good _ _ _ _ _ _ F) (fr_rep _ _ _ _ _ _ F) (fr_unused _ _ _ _ _ _ F) (fr_vars _ _ _ _ _ _ F) (fr_cells g e sg sg Or eq_refl)
    (proj1 (ty_of _ _ (fr_books _ _ _ _ _ _ F) Ty)) (proj2 (proj2 (ty_of _ _ (fr_books _ _ _ _ _ _ F) Ty))) (proj1 (proj2 (ty_of _ _ (fr_books _ _ _ _ _ _ F) Ty))))
    as (s3&_&_&(tr2&p&ds&B2&_&_&_&Ty2&Ev&T2_&Fn&Bk2&Vd2&Vl2)).
  assert (tr2 = tr1) as -> by (destruct B as (A1&_), B2 as (A2&_); apply (app_inv_head tr); congruence).
  destruct (Fn _ _ eq_refl) as (-> & At & Xc & Sc). destruct (chosen_static I pl sg) as (_&C2&C3&_).
  exists g', lc0, orig, s2, tr1, ds. rewrite C2 in Xc. rewrite C3 in Sc.
  repeat (split; [assumption|]). split; [destruct M1 as ((A&_)&_); exact A|]. repeat (split; [assumption|]). assumption.
Qed.

Lemma tload_loc : forall g lc g2 lc2, tload g lc = (g2,lc2) -> lc2 = lc \/ exists c, lc2 = own_l c.
Proof. intros g lc g2 lc2 T. unfold tload in T.
  destruct (evl (tst (bks g)) lc) as [[q ds]|]; [|injection T as <- <-; auto].
  destruct (look (sm (tst (bks g))) q) as [y|]; [|injection T as <- <-; auto].
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc) | None => false end); [injection T as <- <-; auto|].
  match type of T with (if ?c then _ else _) = _ => destruct c end; [injection T as <- <-; auto|].
  unfold gfresh in T. injection T as <- <-. right. eauto. Qed.

(* ---------- moving the value of a variable to a place that is no variable of the frame (a result slot, a parameter slot) ---------- *)
Lemma move_out : forall tr e m vs Y w k l lam f tk b pb, Good tr -> Rep tr (h_frame e m ++ Y) -> separate e m vs Y -> In w vs ->
  alook (ev e) w = Some (VRef k l lam f) -> runs_at tr b pb -> (forall v, In v (keys e vs) -> vp m v <> pb) ->
  Good (tr ++ move_ev (vloc_ (vc_ m w)) b k tk) /\
  forall H', (forall h, In h H' -> h = (pb, conv tk (VRef k l lam f)) \/ (In h (h_frame (env_moved e w k tk) m ++ Y) /\ fst h <> pb)) ->
    Rep (tr ++ move_ev (vloc_ (vc_ m w)) b k tk) H'.
Proof.
  intros tr e m vs Y w k l lam f tk b pb G R Sp Iw Ex Rb Npb.
  set (e1 := env_moved e w k tk). set (x := VRef k l lam f). set (H := h_frame e m ++ Y).
  assert (A : runs_at tr (vloc_ (vc_ m w)) (vp m w)) by apply runs_var.
  assert (Src : In (vp m w, x) H) by (apply held_var; exact Ex).
  assert (Nw : vp m w <> pb) by (apply Npb; apply in_or_app; left; exact Iw).
  assert (Sh : forall h, In h (h_frame e1 m ++ Y) ->
     (In h H /\ (is_transfer k tk = true -> fst h <> vp m w)) \/ (is_transfer k tk = true /\ fst h = vp m w /\ managed_val (snd h) = false)).
  { intros h I. unfold e1, env_moved in I. destruct (is_transfer k tk).
    - destruct (in_set e m vs Y w VDead h Sp Iw I) as [->|[J N]]; [right; repeat split|left; split; [exact J|intros _; exact N]].
    - left. split; [exact I|discriminate]. }
  assert (Base : forall H', (forall h, In h H' -> h = (pb, conv tk x) \/ (In h (h_frame e1 m ++ Y) /\ fst h <> pb)) ->
     Good (tr ++ move_ev (vloc_ (vc_ m w)) b k tk) /\ Rep (tr ++ move_ev (vloc_ (vc_ m w)) b k tk) H').
  { intros H' S. destruct (kd_eqb k KR) eqn:Kr.
    - assert (k = KR) by (destruct k; try discriminate; reflexivity). subst k. unfold x, move_ev.
      assert (Ev : match tk with Some k' => if kd_decays KR k' then k' else KR | None => KR end = KR) by (destruct tk as [[]|]; reflexivity).
      apply (move_raw tr _ b (vp m w) pb H H' G R A Rb).
      intros h I. destruct (S _ I) as [->|[J N]].
      + right. split; [reflexivity|]. cbn [snd]. apply conv_raw. unfold kind_to. destruct tk as [[]|]; reflexivity.
      + left. split; [|exact N]. destruct (Sh _ J) as [[K _]|[T _]]; [exact K|unfold is_transfer in T; discriminate].
    - assert (NK : k <> KR) by (intros ->; discriminate).
      apply (move_rep tr _ b (vp m w) pb k l lam f tk H H' G R A Rb Src NK).
      intros h I. destruct (S _ I) as [->|[J N]]; [right; left; reflexivity|].
      destruct (Sh _ J) as [[K1 K2]|(T&Q&V)]; [left; auto|right; right; auto]. }
  split; [apply (Base []); intros h []|]. intros H' S. exact (proj2 (Base H' S)).
Qed.

(* ---------- [return]: the leaves move to their slots one after the other ---------- *)
Lemma emit_nil_ : forall g, emit g [] = g.
Proof. intros []. reflexivity. Qed.
Lemma rep_incl_ : forall tr H H', Rep tr H -> (forall h, In h H' -> In h H) -> Rep tr H'.
Proof. intros tr H H' R S h I. apply R, S, I. Qed.
Lemma keys_aset_ : forall (l:list (nat*val)) w x u, In u (map fst (aset l w x)) -> u = w \/ In u (map fst l).
Proof. induction l as [|[a y] r IH]; intros w x u H; cbn [aset] in H.
  - destruct H as [H|[]]; left; symmetry; exact H.
  - destruct (Nat.eqb a w) eqn:Q; cbn [map fst] in H |- *; destruct H as [H|H].
    + apply Nat.eqb_eq in Q. left. congruence.
    + right. right. exact H.
    + right. left. exact H.
    + destruct (IH _ _ _ H); [left; assumption|right; right; assumption]. Qed.
Lemma rets_walk : forall W rs vs i e g sg tr Y en xs sg', books g tr -> Good tr -> Rep tr (h_frame e (vm g) ++ Y) ->
  separate e (vm g) W Y -> (forall v, In v (map fst (ev e)) -> In v W) -> rslot g = rs ->
  (forall h j, In h Y -> i <= j < i + length vs -> fst h <> rplace rs j) -> (forall v j, In v W -> i <= j < i + length vs -> vc_ (vm g) v <> rs + j) ->
  rdrets e i vs sg = (Some (xs,en), sg') ->
  exists l, ret_evs e g i vs sg = emit g l /\ Good (tr ++ l) /\ Rep (tr ++ l) (h_frame en (vm g) ++ hres rs i xs ++ Y) /\ (TY g -> TY (emit g l))
    /\ separate en (vm g) W (hres rs i xs ++ Y) /\ decl en = decl e /\ eo en = eo e /\ (forall v, In v (map fst (ev en)) -> In v W) /\ Forall (fun x => x <> VDead) xs
    /\ ekeep tr l /\ objt sg' = objt sg /\ length xs = length vs.
Proof.
  intros W rs vs. induction vs as [|w r IH]; intros i e g sg tr Y en xs sg' B G R Sp Ke Rs Fy Fv H; cbn [rdrets] in H.
  - unfold mret in H. injection H as <- <- <-. exists []. cbn [ret_evs hres app]. rewrite emit_nil_, app_nil_r. repeat (split; [first [reflexivity|assumption|intro; assumption]|]). split; [constructor|]. split; [apply ek_nil|split; reflexivity].
  - unfold mbind at 1 in H. destruct (rdt e w (tkind (ret_ty (ert e) i)) sg) as [[xe|] s1] eqn:Rd; [|discriminate H].
    unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- <- <-.
    cbn [ret_evs]. set (tk := tkind (ret_ty (ert e) i)) in *.
    destruct (rdt_spec _ _ _ _ _ _ Rd) as (y&Ey&Nd&Fy_&Sy). destruct y as [|k l lam fm]; [congruence|].
    assert (E1 : snd xe = env_moved e w k tk) by (rewrite Sy, isX_conv; reflexivity).
    assert (Iw : In w W) by (apply Ke; apply (in_map fst (ev e) (w, VRef k l lam fm)); apply alook_some_in; exact Ey).
    assert (Mv : mv_var e g w (rloc (rslot g) i) tk = move_ev (vloc_ (vc_ (vm g) w)) (vloc_ (rs + i)) k tk) by (unfold mv_var, vkd, rloc; rewrite Ey, Rs; reflexivity).
    set (mv := move_ev (vloc_ (vc_ (vm g) w)) (vloc_ (rs + i)) k tk) in *.
    assert (Npb : forall u, In u (keys e W) -> vp (vm g) u <> rplace rs i).
    { intros u J Q. assert (Iu : In u W). { apply in_app_or in J. destruct J as [J|J]; [exact J|exact (Ke _ J)]. }
      unfold vp, rplace in Q. unfold vplace, vobj in Q. injection Q as Q. apply (Fv u i Iu); [cbn [length]; lia|lia]. }
    destruct (move_out tr e (vm g) W Y w k l lam fm tk (vloc_ (rs + i)) (rplace rs i) G R Sp Iw Ey (runs_var _ _) Npb) as [G1 R1].
    fold mv in G1, R1.
    set (x := conv tk (VRef k l lam fm)) in *.
    assert (Xe : fst xe = x) by exact Fy_.
    assert (R1' : Rep (tr ++ mv) (h_frame (env_moved e w k tk) (vm g) ++ (rplace rs i, x) :: Y)).
    { apply R1. intros h J. apply in_app_or in J. destruct J as [J|[<-|J]]; [right|left; reflexivity|right].
      - split; [apply in_or_app; left; exact J|]. apply in_frame in J. destruct J as (u&z&J&->). cbn [fst]. apply Npb. apply in_or_app. right.
        rewrite <- E1 in J. rewrite Sy in J. match type of J with context [if ?c then _ else _] => destruct c end; [|apply in_map_iff; exists (u,z); split; [reflexivity|exact J]].
        cbn [env_set ev] in J. assert (In u (map fst (aset (ev e) w VDead))) as K by (apply in_map_iff; exists (u,z); split; [reflexivity|exact J]).
        apply keys_aset_ in K. destruct K as [->|K]; [apply (in_map fst (ev e) (w, VRef k l lam fm)); apply alook_some_in; exact Ey|exact K].
      - split; [apply in_or_app; right; exact J|]. apply (Fy _ i J). cbn [length]. lia. }
    assert (Ty1 : TY g -> TY (emit g mv)).
    { intros Ty. rewrite <- Mv. apply (ty_mv_var g tr e w (rloc (rslot g) i) tk (rplace rs i) [] (h_frame e (vm g) ++ Y) B Ty R).
      - intros z Az _. apply (held_var e (vm g) Y w z Az).
      - rewrite Rs. reflexivity.
      - reflexivity.
      - apply hd_nil.
      - apply vlw_names. reflexivity.
      - left. reflexivity.
      - intros _. reflexivity. }
    assert (Kev : forall v, In v (map fst (ev (snd xe))) -> In v (map fst (ev e))).
    { intros v J. rewrite E1 in J. unfold env_moved in J. destruct (is_transfer k tk); [|exact J]. cbn [env_set ev] in J.
      apply keys_aset_ in J. destruct J as [->|J]; [apply (in_map fst (ev e) (w, VRef k l lam fm)); apply alook_some_in; exact Ey|exact J]. }
    assert (D1 : decl (snd xe) = decl e /\ eo (snd xe) = eo e /\ ert (snd xe) = ert e).
    { rewrite E1. unfold env_moved. destruct (is_transfer k tk); repeat split. }
    assert (Sp1 : separate (snd xe) (vm g) W ((rplace rs i, x) :: Y)).
    { destruct Sp as (N & Inj & Dis). split; [|split].
      - rewrite E1. unfold env_moved. destruct (is_transfer k tk); [apply nodup_aset|]; exact N.
      - intros u v J1 J2 Q. apply Inj; [| |exact Q]; apply in_or_app; [apply in_app_or in J1; destruct J1 as [J1|J1]|apply in_app_or in J2; destruct J2 as [J2|J2]]; auto.
      - intros h v J J2. assert (Iv : In v (W ++ map fst (ev e))).
        { apply in_app_or in J2. destruct J2 as [J2|J2]; apply in_or_app; auto. }
        destruct J as [<-|J]; [|exact (Dis _ _ J Iv)]. cbn [fst]. intros Q. apply (Npb v Iv). symmetry. exact Q. }
    assert (B1 : books (emit g mv) (tr ++ mv)) by (apply books_emit; exact B).
    rewrite Mv, Rd. 
    destruct (IH (S i) (snd xe) (emit g mv) s1 (tr ++ mv) ((rplace rs i, x) :: Y) (snd yr) (fst yr) s2 B1 G1) as (l2 & E2 & G2 & R2' & Ty2 & Sp2 & D2 & O2 & K2 & N2 & Ek2 & Ob2 & Ln2).
    + change (vm (emit g mv)) with (vm g). rewrite E1. exact R1'.
    + exact Sp1.
    + intros v J. exact (Ke _ (Kev _ J)).
    + exact Rs.
    + intros h j [<-|J] Lj; [|apply (Fy _ j J); cbn [length]; lia]. cbn [fst]. unfold rplace, vplace, vobj. intros Q. injection Q as Q. lia.
    + intros v j Iv Lj. apply (Fv v j Iv). cbn [length]. lia.
    + rewrite R2. destruct yr; reflexivity.
    + change (vm (emit g mv)) with (vm g) in R2', Sp2.
      assert (Pm : forall h, In h (hres rs i (fst xe :: fst yr) ++ Y) -> In h (hres rs (S i) (fst yr) ++ (rplace rs i, x) :: Y)).
      { intros h J. cbn [hres app] in J. rewrite Xe in J. destruct J as [<-|J]; [apply in_or_app; right; left; reflexivity|].
        apply in_app_or in J. destruct J as [J|J]; apply in_or_app; [left; exact J|right; right; exact J]. }
      exists (mv ++ l2). rewrite <- emit_app_, app_assoc. cbn [fst snd]. split; [exact E2|]. split; [exact G2|]. split.
      { intros h J. apply R2'. apply in_app_or in J. apply in_or_app. destruct J as [J|J]; [left; exact J|right; exact (Pm _ J)]. }
      split; [intros Ty; exact (Ty2 (Ty1 Ty))|]. split.
      { destruct Sp2 as (N & Inj & Dis). split; [exact N|]. split; [exact Inj|]. intros h v J J2. exact (Dis h v (Pm _ J) J2). }
      split; [rewrite D2; apply D1|]. split; [rewrite O2; apply D1|]. split; [exact K2|].
      assert (Ek1 : ekeep tr mv) by (apply (ek_move tr _ _ (vplace (rs + i))); [apply runs_var|apply vplace_odd]).
      split; [|split; [exact (ek_app _ _ _ Ek1 Ek2)|split; [rewrite Ob2; destruct (rdt_mem _ _ _ _ _ _ Rd) as (Mo & _); exact Mo|cbn [length]; rewrite Ln2; reflexivity]]].
      constructor; [|exact N2].
      rewrite Xe. unfold x. intros Q. apply (f_equal (fun v => match v with VDead => true | _ => false end)) in Q.
      unfold conv in Q. destruct tk as [k'|]; [destruct (kd_decays k k')|]; discriminate Q.
Qed.

(* ---------- the receivers of a call take the leaves out of the slots ---------- *)
Lemma recvs_walk : forall W rs vm0 xs vals i e g tr Y e0 s e' s', books g tr -> Good tr -> vm g = vm0 ->
  Rep tr (h_frame e vm0 ++ hres rs i vals ++ Y) -> separate e vm0 W Y -> (forall v, In v (map fst (ev e)) -> In v W) ->
  (forall x, In x xs -> in_force e x = true -> In x W) -> Forall (fun x => x <> VDead) vals ->
  (forall h j, In h Y -> i <= j < i + length vals -> fst h <> rplace rs j) -> (forall v j, In v W -> i <= j < i + length vals -> vc_ vm0 v <> rs + j) ->
  (forall v, vtk e0 v = vtk e v) ->
  recvs e xs vals s = (Some e', s') ->
  exists l, recv_evs g e0 rs i xs vals = emit g l /\ Good (tr ++ l) /\ Rep (tr ++ l) (h_frame e' vm0 ++ Y) /\ (TY g -> TY (emit g l))
    /\ separate e' vm0 W Y /\ ekeep tr l /\ decl e' = decl e /\ eo e' = eo e /\ eret e' = eret e /\ (forall v, In v (map fst (ev e')) -> In v W) /\ s' = s.
Proof.
  intros W rs vm0 xs. induction xs as [|x r IH]; intros vals i e g tr Y e0 s e' s' B G Vm R Sp Ke Kf Nd Fy Fv Vt H; subst vm0.
  - cbn [recvs] in H. unfold mret in H. injection H as <- <-. exists []. cbn [recv_evs]. rewrite emit_nil_, app_nil_r.
    split; [reflexivity|]. split; [exact G|]. split. { intros h J. apply R. apply in_app_or in J. apply in_or_app. destruct J; [left; assumption|right; apply in_or_app; right; assumption]. }
    split; [auto|]. split; [exact Sp|]. split; [apply ek_nil|]. auto 8.
  - destruct vals as [|y rr]; cbn [recvs] in H.
    + unfold mret in H. injection H as <- <-. exists []. cbn [recv_evs]. rewrite emit_nil_, app_nil_r.
      split; [reflexivity|]. split; [exact G|]. split. { intros h J. apply R. exact J. }
      split; [auto|]. split; [exact Sp|]. split; [apply ek_nil|]. auto 8.
    + unfold mbind in H. destruct (define e x y s) as [[e2|] s2] eqn:Df; [|discriminate H].
      assert (Fc : in_force e x = true) by (unfold define in Df; destruct (in_force e x); [reflexivity|discriminate Df]). destruct (define_spec _ _ _ _ _ _ Df) as [Qe ->].
      assert (Iv : In x W) by exact (Kf x (or_introl eq_refl) Fc).
      pose proof (Forall_inv Nd) as Ny. pose proof (Forall_inv_tail Nd) as Nr. destruct y as [|k l lam fm]; [congruence|].
      set (tk := vtk e x) in *. set (x2 := conv tk (VRef k l lam fm)) in *.
      set (pb := vp (vm g) x). set (pa := rplace rs i).
      set (Hs := h_frame e (vm g) ++ hres rs i (VRef k l lam fm :: rr) ++ Y) in *.
      assert (Src : In (pa, VRef k l lam fm) Hs) by (apply in_or_app; right; left; reflexivity).
      set (mv := move_ev (vloc_ (rs + i)) (vloc_ (vc_ (vm g) x)) k tk).
      assert (Npb : pa <> pb).
      { unfold pa, pb, vp, rplace, vplace, vobj. intros Q. injection Q as Q. apply (Fv x i Iv); [cbn [length]; lia|lia]. }
      assert (Slot : forall h, In h (hres rs (S i) rr) -> exists j, S i <= j < S i + length rr /\ fst h = rplace rs j).
      { clear. generalize (S i). induction rr as [|z zz IHz]; intros n h J; [destruct J|]. cbn [hres] in J. destruct J as [<-|J].
        - exists n. cbn [length fst]. split; [lia|reflexivity].
        - destruct (IHz (S n) h J) as (j & L & Q). exists j. cbn [length]. split; [lia|exact Q]. }
      assert (Sh : forall h, In h (h_frame (env_set e x x2) (vm g) ++ hres rs (S i) rr ++ Y) -> h = (pb, x2) \/ (In h Hs /\ fst h <> pb /\ fst h <> pa)).
      { set (Y2 := hres rs (S i) rr ++ Y).
        assert (SpY : separate e (vm g) W Y2).
        { destruct Sp as (N & Inj & Dis). split; [exact N|]. split; [exact Inj|]. intros h v J J2. apply in_app_or in J. destruct J as [J|J]; [|exact (Dis h v J J2)].
          destruct (Slot _ J) as (j & L & ->). unfold vp, rplace, vplace, vobj. intros Q. injection Q as Q.
          apply (Fv v j); [apply in_app_or in J2; destruct J2 as [J2|J2]; [exact J2|exact (Ke _ J2)]|cbn [length]; lia|lia]. }
        assert (Inside : forall h, In h (h_frame e (vm g) ++ Y2) -> In h Hs /\ fst h <> pa).
        { intros h J. split.
          - unfold Hs, Y2 in *. cbn [hres]. apply in_app_or in J. destruct J as [J|J]; apply in_or_app; [left; exact J|right; right; exact J].
          - apply in_app_or in J. destruct J as [J|J].
            + apply in_frame in J. destruct J as (u&z&J&->). cbn [fst]. unfold pa, vp, rplace, vplace, vobj. intros Q. injection Q as Q.
              apply (Fv u i); [apply Ke; apply in_map_iff; exists (u,z); auto|cbn [length]; lia|lia].
            + unfold Y2 in J. apply in_app_or in J. destruct J as [J|J].
              * destruct (Slot _ J) as (j & L & ->). unfold pa, rplace, vplace, vobj. intros Q. injection Q as Q. lia.
              * apply (Fy h i J). cbn [length]. lia. }
        intros h J. assert (J' : In h (H_of (env_set e x x2) (vm g) Y2)) by exact J.
        destruct (in_set e (vm g) W Y2 x x2 h SpY Iv J') as [->|[J2 N]]; [left; reflexivity|right].
        destruct (Inside _ J2) as [A1 A2]. auto. }
      assert (Mv : Good (tr ++ mv) /\ Rep (tr ++ mv) (h_frame (env_set e x x2) (vm g) ++ hres rs (S i) rr ++ Y)).
      { destruct (kd_eqb k KR) eqn:Kr.
        - assert (k = KR) by (destruct k; try discriminate; reflexivity). subst k. unfold mv, move_ev.
          assert (Ev : match tk with Some k' => if kd_decays KR k' then k' else KR | None => KR end = KR) by (destruct tk as [[]|]; reflexivity).
          apply (move_raw _ (vloc_ (rs + i)) (vloc_ (vc_ (vm g) x)) pa pb Hs _ G R (runs_var _ _) (runs_var _ _)).
          intros h J. destruct (Sh _ J) as [->|(J2&N&_)].
          + right. split; [reflexivity|]. cbn [snd]. apply conv_raw. unfold kind_to. destruct tk as [[]|]; reflexivity.
          + left. auto.
        - assert (NK : k <> KR) by (intros ->; discriminate).
          apply (move_rep _ (vloc_ (rs + i)) (vloc_ (vc_ (vm g) x)) pa pb k l lam fm tk Hs _ G R (runs_var _ _) (runs_var _ _) Src NK).
          intros h J. destruct (Sh _ J) as [->|(J2&N&N2)]; [right; left; reflexivity|left; auto]. }
      destruct Mv as [G1 R1].
      assert (Ty1 : TY g -> TY (emit g mv)).
      { intros T. destruct (ty_of _ _ B T) as (T4&V4&K4).
        destruct (var_move _ (rs + i) k l lam fm tk Hs (vloc_ (vc_ (vm g) x)) pb [] T4 V4 R Src) as [T5 V5];
          [reflexivity|reflexivity|apply hd_nil|apply vlw_names; reflexivity|left; reflexivity|intros _; reflexivity|].
        exact (ty_app g _ _ B K4 T5 V5). }
      assert (B1 : books (emit g mv) (tr ++ mv)) by (apply books_emit; exact B).
      assert (E2 : e2 = env_set e x x2) by exact Qe.
      assert (Sp1 : separate e2 (vm g) W Y).
      { destruct Sp as (N & Inj & Dis). rewrite E2.
        assert (Q1 : forall u, In u (W ++ map fst (ev (env_set e x x2))) -> In u (W ++ map fst (ev e))).
        { intros u J. apply in_app_or in J. apply in_or_app. destruct J as [J|J]; [left; exact J|]. cbn [env_set ev] in J. apply keys_aset_ in J.
          destruct J as [->|J]; [left; exact Iv|right; exact J]. }
        split; [cbn [env_set ev]; apply nodup_aset; exact N|]. split.
        - intros u v J1 J2 Q. apply Inj; [exact (Q1 _ J1)|exact (Q1 _ J2)|exact Q].
        - intros h v J J2. exact (Dis h v J (Q1 _ J2)). }
      assert (Ke1 : forall v, In v (map fst (ev e2)) -> In v W).
      { intros v J. rewrite E2 in J. cbn [env_set ev] in J. apply keys_aset_ in J. destruct J as [->|J]; [exact Iv|exact (Ke _ J)]. }
      assert (Kf1 : forall z, In z r -> in_force e2 z = true -> In z W).
      { intros z J Q. apply (Kf z (or_intror J)). rewrite E2 in Q. rewrite (@in_force_set_ e x x2 z Fc) in Q. exact Q. }
      cbn [recv_evs]. change (vc g x) with (vc_ (vm g) x). rewrite (Vt x). fold tk. fold mv. change (move_ev (rloc rs i) (vloc_ (vc_ (vm g) x)) k tk) with mv.
      destruct (IH rr (S i) e2 (emit g mv) (tr ++ mv) Y e0 s e' s' B1 G1) as (l2 & E3 & G2 & R2 & Ty2 & Sp2 & Ek2 & D2 & O2 & Er2 & K2 & Es).
      * reflexivity.
      * change (vm (emit g mv)) with (vm g). rewrite E2. exact R1.
      * exact Sp1.
      * exact Ke1.
      * exact Kf1.
      * exact Nr.
      * intros h j J L. apply (Fy h j J). cbn [length]. lia.
      * intros v j Jv L. apply (Fv v j Jv). cbn [length]. lia.
      * intros v. rewrite E2. exact (Vt v).
      * exact H.
      * exists (mv ++ l2). rewrite <- emit_app_, app_assoc. split; [exact E3|]. split; [exact G2|]. split; [exact R2|].
        split; [intros T; exact (Ty2 (Ty1 T))|]. split; [exact Sp2|].
        split. { apply ek_app; [|exact Ek2]. apply (ek_move tr _ _ pb); [apply runs_var|apply vplace_odd]. }
        split; [rewrite D2, E2; reflexivity|]. split; [rewrite O2, E2; reflexivity|]. split; [rewrite Er2, E2; reflexivity|]. auto.
Qed.

(** what [return] needs of the slots of the result: they are no binding's object and nothing is held there *)
Definition Rslots (x:stmt) (g:ghost) (e:env) (sg:Sem.st) (Or:list holding) (vs:list nat) : Prop :=
  match x with
  | SRet l => exists Y, (forall h, In h Y -> In h Or) /\
      forall j, j < length l -> (forall h, In h (h_cells sg ++ Y) -> fst h <> rplace (rslot g) j) /\ (forall v, In v (keys e vs) -> vc_ (vm g) v <> rslot g + j)
  | _ => True end.
(* ---------- a finished statement ---------- *)

Theorem atom_typed : forall P f x O I rt e g sg e' sg' tr Or vs, leaf x = true -> wf_stmt P I rt x = true -> TyE O I rt e -> TyH O sg ->
  Fr g tr e sg Or vs -> exec_s P (S f) x e sg = (Some e', sg') -> TY g -> Rslots x g e sg Or vs -> TY (atom x e g sg e' sg').
Proof.
  intros P f x O I rt e g sg e' sg' tr Or vs Lf Wx E Hp F H Ty Rsl.
  pose proof (fr_books _ _ _ _ _ _ F) as B. pose proof (fr_good _ _ _ _ _ _ F) as G. pose proof (fr_rep _ _ _ _ _ _ F) as R.
  destruct (ty_of _ _ B Ty) as (T&Vd&Bk).
  assert (HV : forall v y, alook (ev e) v = Some y -> y <> VDead -> In (vp (vm g) v, y) (Hall e g sg Or)) by exact (fr_vars _ _ _ _ _ _ F).
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|rvs|dsts gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    try discriminate Lf; cbn [wf_stmt] in Wx; try discriminate Wx.
  - (* SObj *) exact (ty_evs g _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty).
  - (* SSetk *)
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. apply andb_prop in Wx as [_ St]. cbn [exec_s] in H. unfold mbind at 1 in H.
    destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
    destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&_&_&_&Ty1&Ev&T2_&_&_&Sc&_&_&Bk1&Vd1&Vl1).
    cbn [atom]. rewrite Tp.
    assert (Q : TY (emit g' [ETouch lc0])).
    { apply (ty_app g' (tr ++ tr1) _ B1 Bk1).
      - apply typed_snoc; [exact Ty1|]. exact (evok_touch _ _ _ _ Ev T2_ (Sc St)).
      - apply vouched_snoc; [exact Vd1|]. eapply vnow_one; [reflexivity|exact Vl1|exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I]. }
    revert Q. apply ty_evs; reflexivity.
  - (* SRead *)
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. cbn [exec_s] in H. unfold mbind at 1 in H.
    destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
    destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&_&_&_&Ty1&Ev&T2_&_&_&_&_&_&Bk1&Vd1&Vl1).
    cbn [atom]. rewrite Tp. apply (ty_app g' (tr ++ tr1) _ B1 Bk1).
    + apply typed_snoc; [exact Ty1|]. exact (evok_read _ _ _ _ Ev T2_).
    + apply vouched_snoc; [exact Vd1|]. eapply vnow_one; [reflexivity|exact Vl1|exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I].
  - (* SRef *)
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. apply andb_prop in Wx as [_ Pm]. cbn [exec_s] in H. unfold mbind at 1 in H.
    destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
    destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&_&G1&_&Ty1&Ev&T2_&_&Xc&Sc&_&_&Bk1&Vd1&Vl1).
    assert (Ty1g : TY g') by (exact (ty_to _ _ B1 Bk1 Ty1 Vd1)).
    cbn [atom]. rewrite Tp.
    assert (Mk : forall k0, k0 <> KR -> (mk_ k0 = true -> storable I pl = true) -> (kx k0 = true -> excl_path I pl = true) ->
      forall gx, books gx (tr ++ tr1) -> TY gx -> TY (def_new gx v k0 (vtk e v) (fun d => [EMake d lc0 (tribe_of k0)]))).
    { intros k0 NK Sm Xm gx Bx Tx. apply (def_new_typed gx v k0 _ _ (tr ++ tr1) Bx Tx G1 NK). intros c.
      apply (make_typed (tr ++ tr1) (eloc (fst (fst r))) ds k0 (fst (fst r)) lc0 c Ty1 Vd1 G1 Ev eq_refl NK T2_); [| |exact Vl1].
      - intros M. apply Sc, Sm, M.
      - intros M. apply Xc, Xm, M. }
    destruct k.
    + apply andb_prop in Pm as [Xp Sp]. apply Mk; [discriminate|auto|auto|exact B1|exact (ty_evs _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty1g)].
    + apply Mk; [discriminate|auto|discriminate|exact B1|exact Ty1g].
    + apply Mk; [discriminate|discriminate|discriminate|exact B1|exact Ty1g].
    + assert (R1_ : TY (emit g' [ERead lc0])).
      { apply (ty_app g' (tr ++ tr1) _ B1 Bk1).
        - apply typed_snoc; [exact Ty1|exact (evok_read _ _ _ _ Ev T2_)].
        - apply vouched_snoc; [exact Vd1|]. eapply vnow_one; [reflexivity|exact Vl1|exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I]. }
      change [ERead lc0; EWrite (vloc_ (vc g' v))] with ([ERead lc0] ++ [EWrite (vloc_ (vc g' v))]). rewrite <- emit_app_.
      apply ty_emit; [exact R1_|]. nv.
    + apply Mk; [discriminate|discriminate|auto|exact B1|exact (ty_evs _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty1g)].
  - (* SCopy *)
    cbn [atom]. apply (ty_mv_var g tr e w (vloc_ (vc g v)) (vtk e v) (vp (vm g) v) [] (Hall e g sg Or) B Ty R (HV w));
      [reflexivity|reflexivity|apply hd_nil|apply vlw_names; reflexivity|left; reflexivity|intros _; reflexivity].
  - (* SLoad *)
    destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. apply andb_prop in Wx as [Wx Sm]. apply andb_prop in Wx as [As Nt].
    cbn [exec_s] in H. unfold mbind at 1 in H. destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
    destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&S1&G1&R1&Ty1&Ev&T2_&At&Xc&Sc&Ms&Os1&Bk1&Vd1&Vl1).
    set (l := fst (fst r)) in *.
    (* the run gets through: a reference lies in the cell *)
    assert (Cl : exists k cl lam fm, cellv sg l = Some (VRef k cl lam fm)).
    { unfold mbind, getobj in H. destruct (alook (objt s1) (fst l)) as [ob|] eqn:Ob; [|discriminate].
      destruct (alive ob) eqn:Al; cbn [negb] in H; [|unfold deadderef in H; discriminate].
      destruct (plook (cells ob) (snd l)) as [[|k cl lam fm]|] eqn:Pl; try (unfold mabort in H; discriminate).
      exists k, cl, lam, fm. unfold cellv. rewrite <- Os1, Ob, Al. exact Pl. }
    destruct Cl as (k&cl&lam&fm&Cv0). clear H.
    assert (Tt : exists s0, t = TRef k s0).
    { destruct At as (T0&t'&A&Bw&Cs). unfold cellv in Cv0. destruct (alook (objt sg) (fst l)) as [ob|] eqn:Ob; [|discriminate]. destruct (alive ob); [|discriminate].
      destruct (th_cell Hp Ob (plook_In _ _ Cv0)) as (T1&B1'&B2'). assert (T1 = T0) by congruence. subst T1. rewrite Bw in B2'.
      destruct B2' as (s0&Z&_). injection Z as ->. exists s0. destruct Cs as [Cs|[_ Cs]]; [symmetry; exact Cs|discriminate]. }
    destruct Tt as [s0 Tt]. rewrite Tt in At.
    assert (Os2 : objt s2 = objt sg) by (destruct Ms as (A&_); exact A).
    assert (Cv : cellv s2 l = Some (VRef k cl lam fm)) by (unfold cellv in *; rewrite Os2; exact Cv0).
    cbn [atom]. rewrite Tp. destruct (tload g' lc0) as [g2 lc2] eqn:Tl. rewrite Cv.
    assert (U1 : unused g' (Hall e g sg Or)) by (eapply unused_mono; [exact S1|exact (fr_unused _ _ _ _ _ _ F)]).
    destruct (tload_any g' lc0 g2 lc2 (tr ++ tr1) (Hall e g sg Or) (eloc l) ds Tl B1 G1 R1 U1 Ty1 Ev T2_) as (tr2&p2&ds2&B2&S2&G2&R2&Ty2&Ev2&T22).
    destruct (tload_vouched g' lc0 g2 lc2 (tr ++ tr1) (eloc l) ds Tl B1 Bk1 Vd1 Ev Vl1 (eloc_even l)) as (tr4&pa4&ds4&B4&Bk4&Vd4&Ev4&Vl4&Mk4).
    assert (tr4 = tr2) as -> by (destruct B4 as (A1&_), B2 as (A2&_); apply (app_inv_head (tr ++ tr1)); congruence).
    assert (pa4 = p2) as -> by congruence. assert (ds4 = ds2) as -> by congruence.
    assert (M3 : TY (load_ev g2 lc2 v k (vtk e v))).
    { assert (Hd : In (eloc l, VRef k cl lam fm) (Hall e g sg Or)) by (apply (fr_cells g e sg sg Or eq_refl); exact Cv0).
      assert (Tk : k <> KR -> exists z, look (sm (now ((tr ++ tr1) ++ tr2))) p2 = Some z /\ tribe_ok ((tr ++ tr1) ++ tr2) k z = true).
      { intros NK. assert (Ru : runs_at (tr ++ tr1) lc0 (eloc l)) by (exists ds; exact Ev).
        destruct (tload_ok g' _ g2 lc2 (tr ++ tr1) (Hall e g sg Or) _ k cl lam fm Tl B1 G1 R1 U1 Ru Hd NK) as (tr3&pa&B3&_&_&R3&Ru3&_&_).
        assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head (tr ++ tr1)); congruence).
        assert (pa = p2) as -> by (destruct Ru3 as [d3 Ru3]; unfold now in Ev2; congruence).
        destruct (val_at _ _ _ _ _ _ (R3 _ (or_introl eq_refl)) NK) as (z&Lz&_&Oz&_). exists z. split; [exact Lz|exact Oz]. }
      assert (Sh : k <> KR -> map (trb ((tr ++ tr1) ++ tr2)) ds2 = map (trb (tr ++ tr1)) ds \/ ds2 = []).
      { intros NK. destruct (val_at _ _ _ _ _ _ (R1 _ Hd) NK) as (y&Ly&Tok&_&_).
        destruct (tload_typed g' lc0 g2 lc2 (tr ++ tr1) (eloc l) ds y Tl B1 Ty1 Ev T2_ Ly Tok) as (tr3&pa&ds3&B3&_&Ev3&Sh).
        assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head (tr ++ tr1)); congruence).
        assert (ds3 = ds2) as -> by congruence. exact Sh. }
      assert (Xd : kx k = true -> forallb (excl ((tr ++ tr1) ++ tr2)) ds2 = true).
      { intros Kx. destruct (Sh ltac:(intros ->; discriminate Kx)) as [Q| ->]; [|reflexivity]. destruct (map_trb _ _ _ _ Q) as (A1&_). rewrite A1. apply Xc.
        rewrite Tt in W. pose proof (proj2 (wf_place_cells _ _ _ W)) as Se. unfold x_seen in Se. rewrite (proj2 (wf_place_spec _ _ _ W)) in Se. cbn [is_excl] in Se. rewrite Kx in Se. exact Se. }
      assert (Hs : k = KX -> kind_to k (vtk e v) = KM -> hd_stor ((tr ++ tr1) ++ tr2) ds2).
      { intros Kx Tm. destruct (Sh ltac:(intros Q; rewrite Q in Kx; discriminate Kx)) as [Q| ->]; [|apply hd_nil]. destruct (map_trb _ _ _ _ Q) as (_&_&A1).
        apply A1, Sc. rewrite Tt, Kx in Sm. rewrite Kx in Tm. unfold vtk in Tm. rewrite (te_vars E) in Tm.
        destruct (tlookup (vars I) v) as [[|n|[] n]|]; try discriminate Tm; exact Sm. }
      assert (Nx : is_transfer k (vtk e v) = true -> names (snd lc2) = true).
      { intros Tr. assert (Kx : kx k = true) by (unfold is_transfer in Tr; destruct k; try discriminate; reflexivity).
        destruct (asg_some _ _ As) as (a0&b0&Qa&Tv&Ab). injection Qa as <-.
        assert (Vk : vtk e v = tkind (Some b0)) by (unfold vtk; rewrite (te_vars E), Tv; reflexivity).
        assert (Mv : Rule.moves_ty (Some t) (tlookup (vars I) v) = true).
        { rewrite Tv, Tt. rewrite Vk in Tr. rewrite Tt in Ab. unfold ty_assignable in Ab. destruct b0 as [|n|kb sb]; [destruct k; discriminate Ab|destruct k; discriminate Ab|].
          destruct k; try discriminate Kx; destruct kb; try discriminate Tr; try reflexivity; cbn in Ab; rewrite ?andb_false_r in Ab; discriminate Ab. }
        assert (Pn : by_name pl = true).
        { unfold no_transfer_through in Nt. destruct (wf_place_spec _ _ _ W) as [_ Pt]. rewrite Pt, Mv in Nt. cbn [andb] in Nt.
          apply negb_true_iff, negb_false_iff in Nt. exact Nt. }
        destruct pl as [o p| |]; try discriminate Pn.
        assert (N0 : names (snd lc0) = true).
        { unfold tplace, chosen in Tp. cbn [elems_pl] in Tp. unfold mbind in Tp. destruct (elems p sg) as [[p'|] s9]; unfold mret in Tp; cbn [tres] in Tp; injection Tp as _ <- _ _; apply names_fields. }
        destruct (tload_loc _ _ _ _ Tl) as [->|(c&->)]; [exact N0|reflexivity]. }
      assert (Bl : books (ld_g g2 k (vtk e v)) ((tr ++ tr1) ++ tr2)) by (unfold ld_g; destruct k, (vtk e v) as [[]|]; exact B2).
      assert (Kl : BK (ld_g g2 k (vtk e v))) by (unfold ld_g; destruct k, (vtk e v) as [[]|]; exact Bk4).
      destruct (ld_typed ((tr ++ tr1) ++ tr2) g2 lc2 v k cl lam fm (vtk e v) ((p2, VRef k cl lam fm) :: Hall e g sg Or) p2 ds2 Ty2 Vd4 G2) as [T5 V5].
      - destruct (kd_eqb k KR) eqn:Kr.
        + assert (Kk : k = KR) by (destruct k; try discriminate; reflexivity). intros h [<-|I0]; [|apply R2; exact I0].
          unfold val_ok. cbn [fst snd]. rewrite Kk.
          assert (L0 : look (mem_of (tr ++ tr1)) (eloc l) = None).
          { pose proof (R1 _ Hd) as V0. unfold val_ok in V0. cbn [fst snd] in V0. rewrite Kk in V0. unfold mem_of.
            destruct (look (sm (Trace.st (tr ++ tr1) (length (tr ++ tr1)))) (eloc l)); [discriminate|reflexivity]. }
          assert (Ru : runs_at (tr ++ tr1) lc0 (eloc l)) by (exists ds; exact Ev).
          rewrite (tload_none g' lc0 (tr ++ tr1) (eloc l) B1 Ru L0) in Tl. injection Tl as Qg Ql.
          assert (tr2 = []) as Q2. { destruct B2 as (A2&_), B1 as (A1&_). apply (app_inv_head (tr ++ tr1)). rewrite app_nil_r. congruence. }
          rewrite Q2, app_nil_r in Ev2 |- *. rewrite <- Ql, Ev in Ev2. injection Ev2 as <- _. unfold mem_of in L0. rewrite L0. reflexivity.
        + assert (NK : k <> KR) by (intros Z; rewrite Z in Kr; discriminate).
          assert (Ru : runs_at (tr ++ tr1) lc0 (eloc l)) by (exists ds; exact Ev).
          destruct (tload_ok g' _ g2 lc2 (tr ++ tr1) (Hall e g sg Or) _ k cl lam fm Tl B1 G1 R1 U1 Ru Hd NK) as (tr3&pa&B3&_&_&R3&Ru3&_&_).
          assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head (tr ++ tr1)); congruence).
          assert (pa = p2) as -> by (destruct Ru3 as [d3 Ru3]; unfold now in Ev2; congruence). exact R3.
      - intros _. left. reflexivity.
      - exact Ev2.
      - exact T22.
      - exact Vl4.
      - exact Xd.
      - exact Hs.
      - intros _. exact Mk4.
      - exact Nx.
      - intros Kk. destruct (tload_ok g' _ g2 lc2 (tr ++ tr1) (Hall e g sg Or) _ k cl lam fm Tl B1 G1 R1 U1 ltac:(exists ds; exact Ev) Hd ltac:(rewrite Kk; discriminate))
          as (tr3&pa&B3&_&_&_&Ru3&Alt&_).
        assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head (tr ++ tr1)); congruence).
        assert (pa = p2) as -> by (destruct Ru3 as [d3 Ru3]; unfold now in Ev2; congruence).
        destruct Alt as [->|(c0&->&_&L0)]; [intros Z; symmetry in Z; exact (var_not_cell _ _ Z)|intros Z; discriminate Z].
      - rewrite load_ev_eq. apply (ty_app (ld_g g2 k (vtk e v)) ((tr ++ tr1) ++ tr2) _ Bl Kl T5 V5). }
    match goal with |- context [if ?c then _ else _] => destruct c end; [|exact M3]. revert M3; apply ty_evs; reflexivity.
  - (* SStore *)
    apply andb_prop in Wx as [As St]. destruct (asg_some _ _ As) as (a&t&_&W&_).
    cbn [exec_s] in H. unfold mbind at 1 in H. destruct (rdt e w (ptk e pl) sg) as [[xe|] s0] eqn:Er; [|discriminate].
    destruct (rdt_spec _ _ _ _ _ _ Er) as (x&Ex&Nd&Fx&Sx). pose proof (rdt_mem _ _ _ _ _ _ Er) as M0. pose proof M0 as (Mo0&_).
    destruct x as [|k l0 lam fm]; [congruence|].
    destruct (rdt_typed E Er) as (_&_&_&_&_&E1&K1).
    unfold mbind at 1 in H. destruct (res (snd xe) pl s0) as [[r|] s1] eqn:Rs; [|discriminate].
    assert (E2 : snd xe = env_moved e w k (ptk e pl)) by (rewrite Sx, isX_conv; reflexivity).
    assert (HV1 : vars_held (snd xe) g (Hall e g sg Or)).
    { intros v y Hy Dy. rewrite E2 in Hy. apply HV; [|exact Dy]. eapply env_moved_vars; eauto. exact (proj1 (fr_sep _ _ _ _ _ _ F)). }
    destruct (resolve_fr (snd xe) pl g s0 r s1 tr (Hall e g sg Or) Rs B G R (fr_unused _ _ _ _ _ _ F) HV1 (fr_cells g e sg s0 Or Mo0))
      as (g'&lc0&orig&s2&tr1&Tp&B1&S1&G1&R1&_&_&_).
    destruct (way_typed O I rt (snd xe) pl g s0 g' lc0 (Some (fst (fst r), orig)) s2 t tr (Hall e g sg Or) E1 (TyH_hsame K1 Hp) W Tp B G R
      (fr_unused _ _ _ _ _ _ F) HV1 (fr_cells g e sg s0 Or Mo0) T Bk Vd) as (s3&_&_&(tr2&p&ds&B2&_&_&_&Ty2&Ev&T2_&Fn&Bk2&Vd2&Vl2)).
    assert (tr2 = tr1) as -> by (destruct B1 as (A1&_), B2 as (A2&_); apply (app_inv_head tr); congruence).
    destruct (Fn _ _ eq_refl) as (-> & _ & _ & Sc). destruct (chosen_static I pl s0) as (_&_&C3&_). rewrite C3 in Sc.
    cbn [atom]. rewrite Er, Tp.
    assert (V : vm g' = vm g) by exact (proj1 S1).
    assert (Q : TY (emit g' (mv_var e g' w lc0 (ptk e pl)))).
    { apply (ty_mv_var g' (tr ++ tr1) e w lc0 (ptk e pl) (eloc (fst (fst r))) ds (Hall e g sg Or) B1 (ty_to _ _ B1 Bk2 Ty2 Vd2) R1); auto.
      - intros y A N. rewrite V. apply HV; assumption.
      - right. apply eloc_even.
      - apply eloc_wq. }
    revert Q. apply ty_evs; reflexivity.
  - (* SGst *)
    cbn [atom].
    assert (Q : TY (emit g (mv_var e g w (oobj (gid sg), []) (tkind (Some global_ty))))).
    { apply (ty_mv_var g tr e w (oobj (gid sg), []) _ (oobj (gid sg), []) [] (Hall e g sg Or) B Ty R (HV w));
        [reflexivity|reflexivity|apply hd_nil|apply vlw_names; reflexivity|left; reflexivity|intros _; reflexivity]. }
    revert Q. apply ty_evs; reflexivity.
  - (* SGld *)
    cbn [atom]. destruct (tload g (oobj (gid sg), [])) as [g2 lc2] eqn:Tl.
    assert (Ev : evl (now tr) (oobj (gid sg), []) = Some (eloc (gid sg, []), [])) by reflexivity.
    destruct (tload_any g _ g2 lc2 tr (Hall e g sg Or) (eloc (gid sg, [])) [] Tl B G R (fr_unused _ _ _ _ _ _ F) T Ev eq_refl)
      as (tr2&p2&ds2&B2&S2&G2&R2&Ty2&Ev2&T22).
    destruct (tload_vouched g _ g2 lc2 tr (eloc (gid sg, [])) [] Tl B Bk Vd Ev (vlw_names _ (oobj (gid sg), []) eq_refl) (eloc_even (gid sg, [])))
      as (tr4&pa4&ds4&B4&Bk4&Vd4&Ev4&Vl4&Mk4).
    assert (tr4 = tr2) as -> by (destruct B4 as (A1&_), B2 as (A2&_); apply (app_inv_head tr); congruence).
    assert (pa4 = p2) as -> by congruence. assert (ds4 = ds2) as -> by congruence.
    destruct (cellv sg (gid sg, [])) as [[|k cl lam fm]|] eqn:Cv; try exact (ty_to _ _ B2 Bk4 Ty2 Vd4).
    assert (N : names (snd lc2) = true) by (destruct (tload_loc _ _ _ _ Tl) as [->|(c&->)]; reflexivity).
    assert (ds2 = []) as ->. { rewrite <- (derefs_names (now (tr ++ tr2)) lc2 N). unfold derefs_l. rewrite Ev2. reflexivity. }
    assert (Tk : k <> KR -> exists z, look (sm (now (tr ++ tr2))) p2 = Some z /\ tribe_ok (tr ++ tr2) k z = true).
    { intros NK. assert (Hd : In (eloc (gid sg, []), VRef k cl lam fm) (Hall e g sg Or)) by (apply (fr_cells g e sg sg Or eq_refl); exact Cv).
      assert (Ru : runs_at tr (oobj (gid sg), []) (eloc (gid sg, []))) by (exists []; exact Ev).
      destruct (tload_ok g _ g2 lc2 tr (Hall e g sg Or) _ k cl lam fm Tl B G R (fr_unused _ _ _ _ _ _ F) Ru Hd NK) as (tr3&pa&B3&_&_&R3&Ru3&_&_).
      assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head tr); congruence).
      assert (pa = p2) as -> by (destruct Ru3 as [d3 Ru3]; unfold now in Ev2; congruence).
      destruct (val_at _ _ _ _ _ _ (R3 _ (or_introl eq_refl)) NK) as (z&Lz&_&Oz&_). exists z. split; [exact Lz|exact Oz]. }
    assert (NX : kx k = false).
    { destruct (kx k) eqn:Kx; [exfalso|reflexivity]. assert (At : at_ty O (gid sg, []) global_ty).
      { exists global_ty, global_ty. split; [exact (th_gid Hp)|]. split; [reflexivity|left; reflexivity]. }
      destruct (cell_typed O sg (gid sg, []) k cl lam fm sN KM Hp At Cv) as [Q _]. rewrite Q in Kx. discriminate Kx. }
    assert (Bl : books (ld_g g2 k (vtk e v)) (tr ++ tr2)) by (unfold ld_g; destruct k, (vtk e v) as [[]|]; exact B2).
    assert (Kl : BK (ld_g g2 k (vtk e v))) by (unfold ld_g; destruct k, (vtk e v) as [[]|]; exact Bk4).
    assert (Hd : In (eloc (gid sg, []), VRef k cl lam fm) (Hall e g sg Or)) by (apply (fr_cells g e sg sg Or eq_refl); exact Cv).
    assert (Ru : runs_at tr (oobj (gid sg), []) (eloc (gid sg, []))) by (exists []; exact Ev).
    assert (Ev2' : evl (now (tr ++ tr2)) lc2 = Some (p2, [])) by exact Ev2.
    destruct (ld_typed (tr ++ tr2) g2 lc2 v k cl lam fm (vtk e v) ((p2, VRef k cl lam fm) :: Hall e g sg Or) p2 [] Ty2 Vd4 G2) as [T5 V5].
    + destruct (kd_eqb k KR) eqn:Kr.
      * assert (Kk : k = KR) by (destruct k; try discriminate; reflexivity). intros h [<-|I0]; [|apply R2; exact I0].
        assert (L0 : look (mem_of tr) (eloc (gid sg, [])) = None).
        { pose proof (R _ Hd) as V0. unfold val_ok in V0. cbn [fst snd] in V0. rewrite Kk in V0. unfold mem_of.
          destruct (look (sm (Trace.st tr (length tr))) (eloc (gid sg, []))); [discriminate|reflexivity]. }
        rewrite (tload_none g _ tr _ B Ru L0) in Tl. injection Tl as Qg Ql.
        assert (tr2 = []) as Q2. { destruct B2 as (A2&_), B as (A1&_). apply (app_inv_head tr). rewrite app_nil_r. congruence. }
        unfold val_ok. cbn [fst snd]. rewrite Kk. rewrite Q2, app_nil_r in Ev2 |- *. rewrite <- Ql, Ev in Ev2. injection Ev2 as <-.
        unfold mem_of in L0. rewrite L0. reflexivity.
      * assert (NK : k <> KR) by (intros Z; rewrite Z in Kr; discriminate).
        destruct (tload_ok g _ g2 lc2 tr (Hall e g sg Or) _ k cl lam fm Tl B G R (fr_unused _ _ _ _ _ _ F) Ru Hd NK) as (tr3&pa&B3&_&_&R3&Ru3&_&_).
        assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head tr); congruence).
        assert (pa = p2) as -> by (destruct Ru3 as [d3 Ru3]; unfold now in Ev2; congruence). exact R3.
    + intros _. left. reflexivity.
    + exact Ev2'.
    + reflexivity.
    + exact Vl4.
    + intros Kx. rewrite NX in Kx. discriminate Kx.
    + intros Kx _. rewrite Kx in NX. discriminate NX.
    + intros _. exact Mk4.
    + unfold is_transfer. destruct k; try discriminate; discriminate NX.
    + intros Kk. destruct (tload_ok g _ g2 lc2 tr (Hall e g sg Or) _ k cl lam fm Tl B G R (fr_unused _ _ _ _ _ _ F) Ru Hd ltac:(rewrite Kk; discriminate))
        as (tr3&pa&B3&_&_&_&Ru3&Alt&_).
      assert (tr3 = tr2) as -> by (destruct B3 as (A1&_), B2 as (A2&_); apply (app_inv_head tr); congruence).
      assert (pa = p2) as -> by (destruct Ru3 as [d3 Ru3]; unfold now in Ev2; congruence).
      destruct Alt as [->|(c0&->&_&L0)]; [intros Z; symmetry in Z; exact (var_not_cell _ _ Z)|intros Z; discriminate Z].
    + rewrite load_ev_eq. apply (ty_app (ld_g g2 k (vtk e v)) (tr ++ tr2) _ Bl Kl T5 V5).
  - (* SLit *)
    cbn [atom]. apply (def_new_typed g v KS _ _ tr B Ty G); [discriminate|]. intros c.
    apply (make_typed tr (eloc (litid sg, [])) [] KS (litid sg, []) (oobj (litid sg), []) c T Vd G);
      try reflexivity; try discriminate; try (intros _; apply hd_nil). all: try (apply vlw_names; reflexivity).
  - (* SUnm *)
    cbn [atom]. apply ty_emit; [exact Ty|]. nv.
  - (* SRaw *)
    cbn [atom]. apply ty_emit; [exact Ty|]. nv.
  - (* SMng *)
    cbn [atom]. destruct (alook (ev e) r) as [[|k0 l lam fm]|]; try exact Ty.
    assert (Mk : forall k1, k1 <> KR -> forall gx, books gx tr -> TY gx ->
      TY (def_new gx v k1 (vtk e v) (fun d => [EWild d (tribe_of k1) (eloc l)]))).
    { intros k1 NK gx Bx Tx. apply (def_new_typed gx v k1 _ _ tr Bx Tx G NK). intros c. apply wild_typed; assumption. }
    destruct k.
    + apply Mk; [discriminate|exact B|exact (ty_evs _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty)].
    + apply Mk; [discriminate|exact B|exact Ty].
    + apply Mk; [discriminate|exact B|exact Ty].
    + apply ty_emit; [exact Ty|]. nv.
    + apply Mk; [discriminate|exact B|exact (ty_evs _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty)].
  - (* SAcc: the events of [SRead], or of [SSetk] *)
    destruct md.
    + destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. cbn [exec_s] in H. unfold mbind at 1 in H.
      destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
      destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&_&_&_&Ty1&Ev&T2_&_&_&_&_&_&Bk1&Vd1&Vl1).
      cbn [atom]. rewrite Tp. apply (ty_app g' (tr ++ tr1) _ B1 Bk1).
      * apply typed_snoc; [exact Ty1|]. exact (evok_read _ _ _ _ Ev T2_).
      * apply vouched_snoc; [exact Vd1|]. eapply vnow_one; [reflexivity|exact Vl1|exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I].
    + destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. rename Wx into St. cbn [andb] in St. cbn [exec_s] in H. unfold mbind at 1 in H.
      destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
      destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&_&_&_&Ty1&Ev&T2_&_&_&Sc&_&_&Bk1&Vd1&Vl1).
      cbn [atom]. rewrite Tp.
      assert (Q : TY (emit g' [ETouch lc0])).
      { apply (ty_app g' (tr ++ tr1) _ B1 Bk1).
        - apply typed_snoc; [exact Ty1|]. exact (evok_touch _ _ _ _ Ev T2_ (Sc St)).
        - apply vouched_snoc; [exact Vd1|]. eapply vnow_one; [reflexivity|exact Vl1|exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I]. }
      revert Q. apply ty_evs; reflexivity.
    + destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. rename Wx into St. cbn [andb] in St. cbn [exec_s] in H. unfold mbind at 1 in H.
      destruct (res e pl sg) as [[r|] s1] eqn:Rs; [|discriminate].
      destruct (place_step O I rt g tr e sg Or vs pl t r s1 F E Hp W Rs Ty) as (g'&lc0&orig&s2&tr1&ds&Tp&B1&_&_&_&Ty1&Ev&T2_&_&_&Sc&_&_&Bk1&Vd1&Vl1).
      cbn [atom]. rewrite Tp.
      assert (Q : TY (emit g' [ETouch lc0])).
      { apply (ty_app g' (tr ++ tr1) _ B1 Bk1).
        - apply typed_snoc; [exact Ty1|]. exact (evok_touch _ _ _ _ Ev T2_ (Sc St)).
        - apply vouched_snoc; [exact Vd1|]. eapply vnow_one; [reflexivity|exact Vl1|exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I]. }
      revert Q. apply ty_evs; reflexivity.
  - (* SRet *)
    cbn [atom]. cbn [exec_s] in H. unfold mbind at 1 in H. destruct (rdrets e 0 rvs sg) as [[ye|] s1] eqn:Rd; [|discriminate H]. destruct ye as [xs en].
    destruct Rsl as (Y & Inc & Rsl).
    assert (Sp : separate e (vm g) (keys e vs) (h_cells sg ++ Y)).
    { destruct (sep_cells _ _ _ _ sg (fr_sep _ _ _ _ _ _ F)) as (N & Inj & Dis). split; [exact N|]. split.
      - intros u v J1 J2 Q. apply Inj; [| |exact Q]; [apply in_app_or in J1; destruct J1 as [J1|J1]|apply in_app_or in J2; destruct J2 as [J2|J2]]; auto; apply in_or_app; auto.
      - intros h v J J2. apply (Dis h v).
        + apply in_app_or in J. apply in_or_app. destruct J as [J|J]; [left; exact J|right; exact (Inc _ J)].
        + apply in_app_or in J2; destruct J2 as [J2|J2]; auto; apply in_or_app; auto. }
    destruct (@rets_walk (keys e vs) (rslot g) rvs 0 e g sg tr (h_cells sg ++ Y) en xs s1) as (l2 & E2 & _ & _ & Ty2 & _); try assumption; try reflexivity.
    + eapply rep_incl_; [exact R|]. intros h J. unfold Hall. apply in_app_or in J. apply in_or_app. destruct J as [J|J]; [left; exact J|right].
      apply in_app_or in J. apply in_or_app. destruct J as [J|J]; [left; exact J|right; exact (Inc _ J)].
    + intros v J. apply in_or_app. right. exact J.
    + intros h j J Lj. exact (proj1 (Rsl j (proj2 Lj)) h J).
    + intros v j Iv Lj. exact (proj2 (Rsl j (proj2 Lj)) v Iv).
    + rewrite E2. exact (Ty2 Ty).
  - (* SRSet *) cbn [atom]. exact Ty.
  - (* SRPut *)
    cbn [atom]. destruct (raw_loc_ e rpr rpq (raw_base e rpr) sg) as [[c|] s1]; [|exact Ty].
    destruct (rdt e rpw (raw_tk e rpr rpq) s1) as [[xe|] s2]; [|exact Ty]. destruct (fst xe) as [|k l lam fm]; [exact Ty|].
    destruct (kd_eqb k KR) eqn:Kr.
    + assert (k = KR) as -> by (destruct k; try discriminate Kr; reflexivity). apply ty_emit; [exact Ty|]. nv.
    + assert (Q : TY (emit (emit g [ERead (vloc_ (vc g rpw))]) [EPut (eloc c) (tribe_of k) (eloc l)])).
      { apply (@put_typed _ (tr ++ [ERead (vloc_ (vc g rpw))])); [apply books_emit; exact B|]. apply ty_emit; [exact Ty|]. nv. }
      destruct k; try discriminate Kr; cbv zeta; (match goal with |- context [if ?c then _ else _] => destruct c end; [apply ty_emit; [exact Q|]; nv|exact Q]).
  - (* SRTake *)
    cbn [atom]. destruct (raw_loc_ e rtr rtq (raw_base e rtr) sg) as [[c|] s1]; [|exact Ty].
    destruct (cellv sg c) as [[|k0 l lam fm]|]; [exact Ty| |exact Ty].
    assert (Mk : forall k1, k1 <> KR -> forall gx, books gx tr -> TY gx ->
      TY (def_new gx rtv k1 (vtk e rtv) (fun d => [EWild d (tribe_of k1) (eloc l)]))).
    { intros k1 NK gx Bx Tx. apply (def_new_typed gx rtv k1 _ _ tr Bx Tx G NK). intros c0. apply wild_typed; assumption. }
    destruct rtk.
    + apply Mk; [discriminate|exact B|exact (ty_evs _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty)].
    + apply Mk; [discriminate|exact B|exact Ty].
    + apply Mk; [discriminate|exact B|exact Ty].
    + apply ty_emit; [exact Ty|]. nv.
    + apply Mk; [discriminate|exact B|exact (ty_evs _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty)].
  - (* SKill *)
    cbn [atom]. destruct (alook (ev e) v) as [[|]|]; [exact Ty|apply ty_emit; [exact Ty|]; nv|exact Ty].
  - (* SDecl *) exact (ty_evs g _ eq_refl eq_refl eq_refl eq_refl eq_refl Ty).
  - (* SExit *) exact Ty.
Qed.

(* ---------- a statement that gets stuck ---------- *)
Lemma ty_reads : forall g1 tr l, books g1 tr -> BK g1 -> Typed tr -> Vouched tr ->
  (forall x, In x l -> snd x = [] \/ exists p ds, evl (now tr) x = Some (p,ds) /\ t2_ok (excl tr) ds = true /\ vlw tr x) ->
  TY (emit g1 (map (read_of (tstate g1)) l)).
Proof.
  intros g1 tr l B K T V H.
  assert (S : tstate g1 = now tr) by (destruct B as (_&S&_); exact S). rewrite S.
  assert (G : forall l tr0, Typed tr0 -> Vouched tr0 -> now tr0 = now tr -> tor tr0 = tor tr -> mrk tr0 = mrk tr ->
    (forall u, (exists q, look (sm (now tr)) q = Some u) -> excl tr0 u = excl tr u) ->
    (forall x, In x l -> snd x = [] \/ exists p ds, evl (now tr) x = Some (p,ds) /\ t2_ok (excl tr) ds = true /\ vlw tr x) ->
    Typed (tr0 ++ map (read_of (now tr)) l) /\ Vouched (tr0 ++ map (read_of (now tr)) l)).
  { clear. induction l as [|x l IH]; intros tr0 T V Q Qt Qm Ex H; cbn [map]; [rewrite app_nil_r; auto|].
    change (read_of (now tr) x :: map (read_of (now tr)) l) with ([read_of (now tr) x] ++ map (read_of (now tr)) l). rewrite app_assoc.
    assert (Ev : evok (now tr0) (excl tr0) (stor tr0) (read_of (now tr) x) /\ vnow tr0 (read_of (now tr) x)).
    { unfold read_of. destruct (H x (or_introl eq_refl)) as [N|(p&ds&Ev&T2_&Vx)].
      - rewrite N. cbn [length longest]. split; [apply evok_names; intros y [<-|[]]; reflexivity|apply vfree_now; reflexivity].
      - assert (L : longest (now tr) (fst x) (snd x) (length (snd x)) = x).
        { destruct x as [o sp]. cbn [fst snd]. destruct (length sp) eqn:Ln.
          - destruct sp; [reflexivity|discriminate].
          - cbn [longest]. rewrite <- Ln, firstn_all. unfold evl in Ev. unfold evl. cbn [fst snd] in Ev |- *. rewrite Ev. reflexivity. }
        rewrite L. split.
        + apply (evok_read tr0 x p ds); [rewrite Q; exact Ev|].
          rewrite (proj1 (t2_ext (excl tr) (excl tr0) ds ltac:(intros u Iu;
            assert (J : In u (derefs_l (now tr) x)) by (rewrite (derefs_at _ _ _ _ Ev); exact Iu);
            destruct (derefs_toks _ _ _ J) as [q Lq]; apply Ex; exists q; exact Lq))). exact T2_.
        + eapply vnow_one; [reflexivity| |exact Logic.I|exact Logic.I|exact Logic.I|exact Logic.I]. unfold vlw. rewrite Q, Qt, Qm. exact Vx. }
    destruct Ev as [E1 E2]. apply IH.
    - apply typed_snoc; assumption.
    - apply vouched_snoc; assumption.
    - rewrite now_snoc. unfold read_of. cbn [exec1]. exact Q.
    - unfold tor. rewrite obk_snoc. unfold read_of. cbn [book torig]. exact Qt.
    - unfold mrk. rewrite obk_snoc. unfold read_of. cbn [book marks]. exact Qm.
    - intros u [q Lq]. rewrite excl_old; [apply Ex; eauto|]. rewrite <- Q in Lq. exact (proj1 (tok_in_mem _ _ _ Lq)).
    - intros y J. apply H. right. exact J. }
  destruct (G l tr T V eq_refl eq_refl eq_refl ltac:(auto) H) as [T' V']. exact (ty_app g1 tr _ B K T' V').
Qed.
Lemma tstuck_typed : forall P x O I rt e g sg tr H, wf_stmt P I rt x = true -> TyE O I rt e -> TyH O sg ->
  books g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H -> TY g -> TY (tstuck x e g sg).
Proof.
  intros P x O I rt e g sg tr H Wx E Hp B G R U HV HC Ty. destruct (ty_of _ _ B Ty) as (T&Vd&Bk).
  assert (Names : forall l, (forall y, In y l -> snd y = []) -> TY (emit g (map (read_of (tstate g)) l))).
  { intros l N. apply (ty_reads g tr l B Bk T Vd). intros y J. left. exact (N y J). }
  assert (Way : forall pl t, wf_place I pl = Some t -> forall g1 lc r s1, tplace e g pl sg = (g1,lc,r,s1) ->
     exists tr1 p ds, books g1 (tr ++ tr1) /\ BK g1 /\ Typed (tr ++ tr1) /\ Vouched (tr ++ tr1) /\ evl (now (tr ++ tr1)) lc = Some (p,ds) /\ t2_ok (excl (tr ++ tr1)) ds = true
        /\ vlw (tr ++ tr1) lc).
  { intros pl t W g1 lc r s1 Tp.
    destruct (way_typed O I rt e pl g sg g1 lc r s1 t tr H E Hp W Tp B G R U HV HC T Bk Vd) as (s2&_&_&(tr1&p&ds&B1&_&_&_&T1&Ev&T2_&_&Bk1&Vd1&Vl1)).
    exists tr1, p, ds. repeat (split; [assumption|]). assumption. }
  assert (One : forall pl t, wf_place I pl = Some t -> TY (let '(g1, lc, _, _) := tplace e g pl sg in emit g1 (map (read_of (tstate g1)) [lc]))).
  { intros pl t W. destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:Tp. destruct (Way _ _ W _ _ _ _ Tp) as (tr1&p&ds&B1&Bk1&T1&Vd1&Ev&T2_&Vl1).
    apply (ty_reads g1 (tr ++ tr1) [lc] B1 Bk1 T1 Vd1). intros y [<-|[]]. right. exists p, ds. auto. }
  unfold tstuck.
  destruct x as [v t|pl|pl|v k pl|v w|v pl|pl w|w|v|v|v w|v n|v k r|md pl|a b|b|b|rvs|dsts gn args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v|v t|xl xb|xe];
    cbn [wf_stmt] in Wx; try discriminate Wx; cbn [stuck_loci]; try (apply Names; intros y J; cbn [In] in J;
      repeat (destruct J as [<-|J]; [reflexivity|]); destruct J; fail).
  - destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. specialize (One pl t W). destruct (tplace e g pl sg) as [[[g1 lc] r] s1]. exact One.
  - destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. specialize (One pl t W). destruct (tplace e g pl sg) as [[[g1 lc] r] s1]. exact One.
  - destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. specialize (One pl t W). destruct (tplace e g pl sg) as [[[g1 lc] r] s1]. exact One.
  - destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. specialize (One pl t W). destruct (tplace e g pl sg) as [[[g1 lc] r] s1]. exact One.
  - apply andb_prop in Wx as [As _]. destruct (asg_some _ _ As) as (a&t&_&W&_).
    destruct (tplace e g pl sg) as [[[g1 lc] r] s1] eqn:Tp. destruct (Way _ _ W _ _ _ _ Tp) as (tr1&p&ds&B1&Bk1&T1&Vd1&Ev&T2_&Vl1).
    apply (ty_reads g1 (tr ++ tr1) [vloc_ (vc g1 w); lc] B1 Bk1 T1 Vd1). intros y [<-|[<-|[]]]; [left; reflexivity|right; exists p, ds; auto].
  - (* SAcc *) destruct (wf_place I pl) as [t|] eqn:W; [|discriminate]. specialize (One pl t W). destruct (tplace e g pl sg) as [[[g1 lc] r] s1]. exact One.
  - (* SRet *)
    apply Names. intros y J. apply in_map_iff in J. destruct J as (a&<-&_). reflexivity.
  - (* SCall *)
    apply Names. intros y J. apply in_map_iff in J. destruct J as (a&<-&_). reflexivity.
Qed.

(* ---------- no statement changes the type of the result that the frame owes ---------- *)
Lemma ert_rdt : forall e w tk s xe s', rdt e w tk s = (Some xe, s') -> ert (snd xe) = ert e.
Proof. intros e w tk s xe s' H. destruct (rdt_spec _ _ _ _ _ _ H) as (y&_&_&_&->). destruct (xfer tk y); reflexivity. Qed.
Lemma ert_define : forall e v x s e' s', define e v x s = (Some e', s') -> ert e' = ert e.
Proof. intros e v x s e' s' H. destruct (define_spec _ _ _ _ _ _ H) as [-> _]. reflexivity. Qed.
Lemma ert_rd : forall e w b s xe s', rd e w b s = (Some xe, s') -> ert (snd xe) = ert e.
Proof. intros e w b s xe s' H. unfold rd in H. destruct (alook (ev e) w) as [[|k l lam f]|]; try (unfold mabort in H; discriminate H).
  unfold mbind, tick, add_use, mmod, mret in H; cbv beta iota zeta in H; injection H as <- _. cbn [snd].
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity. Qed.
Lemma ert_rdrets : forall vs i e s ys s', rdrets e i vs s = (Some ys, s') -> ert (snd ys) = ert e.
Proof. induction vs as [|w r IH]; intros i e s ys s' H; cbn [rdrets] in H; [unfold mret in H; injection H as <- _; reflexivity|].
  unfold mbind at 1 in H. destruct (rdt e w (tkind (ret_ty (ert e) i)) s) as [[xe|] s1] eqn:R; [|discriminate H].
  unfold mbind at 1 in H. destruct (rdrets (snd xe) (S i) r s1) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
  rewrite (IH _ _ _ _ _ R2). exact (ert_rdt _ _ _ _ _ _ R). Qed.
Lemma ert_recvs : forall xs rs e s e' s', recvs e xs rs s = (Some e', s') -> ert e' = ert e.
Proof. induction xs as [|x r IH]; intros rs e s e' s' H; [cbn [recvs] in H; unfold mret in H; injection H as <- _; reflexivity|].
  destruct rs as [|y rr]; cbn [recvs] in H; [unfold mret in H; injection H as <- _; reflexivity|].
  unfold mbind in H. destruct (define e x y s) as [[e2|] s2] eqn:D; [|discriminate H]. rewrite (IH _ _ _ _ _ H). exact (ert_define _ _ _ _ _ _ D). Qed.
Lemma ert_kills : forall ents e s e' s',
  mfold (fun d e => match alook (eo e) (dn d) with
                    | Some oid => _ <- kill oid ;; mret (unbind e d)
                    | None => mret (unbind e d) end) ents e s = (Some e', s') -> ert e' = ert e.
Proof. induction ents as [|d r IH]; intros e s e' s' H; cbn [mfold] in H; [unfold mret in H; injection H as <- _; reflexivity|].
  unfold mbind at 1 in H. destruct (alook (eo e) (dn d)) as [oid|].
  - unfold mbind at 1 in H. destruct (kill oid s) as [[u|] s1]; [|discriminate H]. unfold mret at 1 in H. rewrite (IH _ _ _ _ H). reflexivity.
  - unfold mret at 1 in H. rewrite (IH _ _ _ _ H). reflexivity. Qed.
Lemma ert_kill_decl : forall e n s e' s', kill_decl e n s = (Some e', s') -> ert e' = ert e.
Proof. intros e n s e' s' H. unfold kill_decl, mbind in H.
  match type of H with context [mfold ?f ?l e s] => destruct (mfold f l e s) as [[e1|] s1] eqn:F; [|discriminate H] end.
  unfold mret in H. injection H as <- _. cbn [ert]. exact (ert_kills _ _ _ _ _ F). Qed.
Lemma ert_rdargs : forall l ps e s ae s', RunKinds.rdargs l ps e s = (Some ae, s') -> ert (snd ae) = ert e.
Proof. induction l as [|a r IH]; intros ps e s ae s' H; cbn [RunKinds.rdargs] in H; [unfold mret in H; injection H as <- _; reflexivity|].
  unfold mbind at 1 in H. destruct (rdt e a (tkind (option_map snd (hd_error ps))) s) as [[xe|] s1] eqn:R; [|discriminate H].
  unfold mbind at 1 in H. destruct (RunKinds.rdargs r (tl ps) (snd xe) s1) as [[yr|] s2] eqn:R2; [|discriminate H]. unfold mret in H. injection H as <- _. cbn [snd].
  rewrite (IH _ _ _ _ _ R2). exact (ert_rdt _ _ _ _ _ _ R). Qed.
End WithTable.
Ltac ert_go H :=
  match type of H with
  | mbind ?m ?k ?s = _ => unfold mbind at 1 in H; let a := fresh "a" in let s1 := fresh "s1" in let R := fresh "R" in
      destruct (m s) as [[a|] s1] eqn:R; [ert_go H|discriminate H]
  | mret _ _ = _ => unfold mret in H; injection H; clear H; intros; subst
  | mabort _ = _ => unfold mabort in H; discriminate H
  | deadderef _ = _ => unfold deadderef in H; discriminate H
  | (match ?y with _ => _ end) _ = _ => destruct y; ert_go H
  | match ?y with _ => _ end = _ => destruct y; ert_go H
  | (let _ := _ in _) _ = _ => cbv zeta in H; ert_go H
  | _ => idtac
  end.
Ltac ert_use := repeat match goal with
  | R : rdt _ _ _ _ = (Some _, _) |- _ => apply ert_rdt in R
  | R : define _ _ _ _ = (Some _, _) |- _ => apply ert_define in R
  | R : rd _ _ _ _ = (Some _, _) |- _ => apply ert_rd in R
  | R : rdrets _ _ _ _ = (Some _, _) |- _ => apply ert_rdrets in R
  | R : recvs _ _ _ _ = (Some _, _) |- _ => apply ert_recvs in R
  | R : kill_decl _ _ _ = (Some _, _) |- _ => apply ert_kill_decl in R
  end.
Section WithTable.
Context {TB:Table}.
Lemma ert_exec : forall P fu x e s e' s', exec_s P fu x e s = (Some e', s') -> ert e' = ert e.
Proof. intros P. induction fu as [|f IH]; intros x e s e' s' H; [discriminate H|].
  assert (Go : forall l e0 s0 e1 s1,
     (fix go (l:list stmt) (e:env) {struct l} : M env :=
        match l with [] => mret e | s::r => e' <- exec_s P f s e ;; if retstop s e' then mret e' else go r e' end) l e0 s0 = (Some e1, s1) -> ert e1 = ert e0).
  { induction l as [|a r IHr]; intros e0 s0 e1 s1 G; [unfold mret in G; injection G as <- _; reflexivity|].
    unfold mbind at 1 in G. destruct (exec_s P f a e0 s0) as [[e2|] s2] eqn:X; [|discriminate G]. apply IH in X.
    destruct (retstop a e2); [unfold mret in G; injection G as <- _; exact X|]. rewrite (IHr _ _ _ _ G). exact X. }
  destruct x; cbn [exec_s] in H; fold RunKinds.rdargs in H; ert_go H;
    repeat match goal with R : (if ?c then _ else _) _ = (Some _, _) |- _ => destruct c end;
    repeat match goal with R : RunKinds.rdargs _ _ _ _ = (Some _, _) |- _ => apply ert_rdargs in R end; ert_use;
    repeat match goal with G : _ = (Some _, _) |- _ => first [apply Go in G | apply IH in G] end;
    cbn [ert env_set decl_var decl_obj at_label snd fst] in *; try congruence. Qed.
End WithTable.

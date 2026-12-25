(** TypedPlace.v -- the typed place lemma: the way to a place records typed events, and the tokens read on the way obey the static types:
    whatever [tres] finds, T2 holds on the way; where it finds a referent, an [excl_path] is read through [$] only and a [storable] place
    ends in a reference that permits a store.  No success of the run is assumed (a stuck statement reads too). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Wf Trace TraceProof TraceSem SimInv CoreInv PlaceLemma SimpleStmts RunKinds TypeReach TypedTrace VouchedEvents.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(* ---------- static facts ---------- *)
(** the choice of the elements changes none of them *)
Lemma elems_static : forall I pl s q s1, elems_pl pl s = (Some q, s1) ->
  managed_path I q = managed_path I pl /\ excl_path I q = excl_path I pl /\ storable I q = storable I pl /\ place_ty I q = place_ty I pl.
Proof.
  intros I. induction pl as [o p|v p|c IH p]; intros s q s1 H; pose proof (proj2 (place_ty_elems I _ _ H)) as P;
    cbn [elems_pl] in H; unfold mbind in H.
  - destruct (elems p s) as [[p'|] s2]; [|discriminate]. unfold mret in H. injection H as <- _. repeat split. exact P.
  - destruct (elems p s) as [[p'|] s2]; [|discriminate]. unfold mret in H. injection H as <- _. repeat split. exact P.
  - destruct (elems_pl c s) as [[c'|] s2] eqn:E; [|discriminate]. destruct (elems p s2) as [[p'|] s3]; [|discriminate]. unfold mret in H. injection H as <- _.
    destruct (IH _ _ _ E) as (A&B&C&F). cbn [managed_path excl_path storable]. rewrite A, B, C, F. repeat split. exact P.
Qed.
Lemma chosen_static : forall I pl sg,
  managed_path I (chosen pl sg) = managed_path I pl /\ excl_path I (chosen pl sg) = excl_path I pl /\ storable I (chosen pl sg) = storable I pl
  /\ place_ty I (chosen pl sg) = place_ty I pl.
Proof. intros. unfold chosen. destruct (elems_pl pl sg) as [[q|] s1] eqn:E; [exact (elems_static I _ _ _ _ E)|auto]. Qed.

Lemma x_cells_elems : forall I pl s q s1, elems_pl pl s = (Some q, s1) -> x_cells I q = x_cells I pl.
Proof.
  intros I. induction pl as [o p|v p|c IH p]; intros s q s1 H; cbn [elems_pl] in H; unfold mbind in H.
  - destruct (elems p s) as [[p'|] s2]; [|discriminate]. unfold mret in H. injection H as <- _. reflexivity.
  - destruct (elems p s) as [[p'|] s2]; [|discriminate]. unfold mret in H. injection H as <- _. reflexivity.
  - destruct (elems_pl c s) as [[c'|] s2] eqn:E; [|discriminate]. destruct (elems p s2) as [[p'|] s3]; [|discriminate]. unfold mret in H. injection H as <- _.
    destruct (elems_static I _ _ _ _ E) as (_&B&_&F). cbn [x_cells]. rewrite (IH _ _ _ E), B, F. reflexivity. Qed.
Lemma chosen_cells : forall I pl sg, x_cells I (chosen pl sg) = x_cells I pl.
Proof. intros. unfold chosen. destruct (elems_pl pl sg) as [[q|] s1] eqn:E; [exact (x_cells_elems I _ _ _ _ E)|reflexivity]. Qed.

(* ---------- one load ---------- *)
Definition trb (tr:trace) (u:nat) : bool*bool := (excl tr u, stor tr u).
Lemma map_trb : forall tr tr' ds ds', map (trb tr') ds' = map (trb tr) ds ->
  forallb (excl tr') ds' = forallb (excl tr) ds /\ t2_ok (excl tr') ds' = t2_ok (excl tr) ds /\ (hd_stor tr ds -> hd_stor tr' ds').
Proof.
  intros tr tr'. induction ds as [|a r IH]; intros [|b r'] H; try discriminate; [repeat split; auto|]. cbn [map] in H.
  pose proof (f_equal (fun l => match l with x::_ => fst x | [] => true end) H) as X.
  pose proof (f_equal (fun l => match l with x::_ => snd x | [] => true end) H) as S.
  pose proof (f_equal (@tl _) H) as R. cbn [trb fst snd tl] in X, S, R. destruct (IH _ R) as (A&B&C). cbn [forallb t2_ok]. rewrite X, A, B. split; [reflexivity|]. split; [reflexivity|].
  unfold hd_stor, storing_way in *. cbn [sway]. intros [H1 H2]. split; [congruence|]. intros Xb. apply C, H2. congruence.
Qed.
(** the same reference made anew where it lies: the way reads tokens of the same tribes *)
Lemma eval_retoken : forall tr q y b via_ sp p d d' r ds, look (sm (now tr)) q = Some y -> excl tr y = tx b -> stor tr y = tm b ->
  let tr' := tr ++ [EAdopt q b (des tr y) via_] in
  map (trb tr') d' = map (trb tr) d -> (forall u, In u d -> u < length tr) -> eval (now tr) sp p d = Some (r,ds) ->
  exists ds', eval (now tr') sp p d' = Some (r,ds') /\ map (trb tr') ds' = map (trb tr) ds.
Proof.
  intros tr q y b via_ sp p d d' r ds L X S tr'. subst tr'. set (tr' := tr ++ [EAdopt q b (des tr y) via_]).
  assert (Ly : y < length tr) by exact (proj1 (tok_in_mem _ _ _ L)).
  assert (Q : now tr' = mkS (put (sm (now tr)) q (Some (length tr))) (upd (dsm (now tr)) (length tr) (des tr y))) by (unfold tr'; rewrite now_snoc; reflexivity).
  rewrite Q. revert p d d' r ds. induction sp as [|x sp IH]; intros p d d' r ds M Lt H; cbn [eval] in *.
  - injection H as <- <-. eauto.
  - destruct x; [eapply IH; eauto|]. destruct (look (sm (now tr)) p) as [t|] eqn:Lp; [|discriminate].
    assert (Lt_ : t < length tr) by exact (proj1 (tok_in_mem _ _ _ Lp)). cbn [sm dsm]. rewrite look_put.
    destruct (pleqb q p) eqn:E.
    + apply pleqb_eq in E. subst p. rewrite L in Lp. injection Lp as <-.
      replace (upd (dsm (now tr)) (length tr) (des tr y) (length tr)) with (des tr y) by (unfold upd; rewrite Nat.eqb_refl; reflexivity).
      replace (dsm (now tr) y) with (des tr y) in H by (symmetry; unfold now; apply dsm_des; exact Ly).
      eapply IH; [| |exact H].
      * cbn [map]. f_equal; [|exact M]. unfold trb, excl at 1, stor at 1, tr'. rewrite nth_new. cbn. congruence.
      * intros u [<-|I]; [exact Ly|exact (Lt u I)].
    + rewrite Lp. replace (upd (dsm (now tr)) (length tr) (des tr y) t) with (dsm (now tr) t) by (unfold upd; rewrite (proj2 (Nat.eqb_neq _ _)) by lia; reflexivity).
      eapply IH; [| |exact H].
      * cbn [map]. f_equal; [|exact M]. unfold trb, tr'. rewrite excl_old, stor_old by exact Lt_. reflexivity.
      * intros u [<-|I]; [exact Lt_|exact (Lt u I)].
Qed.
Lemma tload_typed : forall g lc g2 lc2 tr q ds y, tload g lc = (g2,lc2) -> books g tr -> Typed tr ->
  evl (now tr) lc = Some (q,ds) -> t2_ok (excl tr) ds = true -> look (mem_of tr) q = Some y -> tok tr y = true ->
  exists tr' pa ds2, books g2 (tr ++ tr') /\ Typed (tr ++ tr') /\ evl (now (tr ++ tr')) lc2 = Some (pa,ds2)
    /\ (map (trb (tr ++ tr')) ds2 = map (trb tr) ds \/ ds2 = []).
Proof.
  intros g lc g2 lc2 tr q ds y T B Ty Ev T2_ Ly Tk. pose proof B as (Evs & St & Tn). unfold tload in T.
  change (Trace.st tr (length tr)) with (now tr) in St. rewrite St, Ev in T. change (mem_of tr) with (sm (now tr)) in Ly. rewrite Ly in T.
  assert (Same : (g,lc) = (g2,lc2) -> exists tr' pa ds2, books g2 (tr ++ tr') /\ Typed (tr ++ tr') /\ evl (now (tr ++ tr')) lc2 = Some (pa,ds2)
    /\ (map (trb (tr ++ tr')) ds2 = map (trb tr) ds \/ ds2 = [])).
  { intros E. injection E as <- <-. exists [], q, ds. rewrite app_nil_r. split; [exact B|split; [exact Ty|split; [exact Ev|left; reflexivity]]]. }
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc) | None => false end); [exact (Same T)|].
  destruct (tok_tribe _ _ Tk) as (b & Bt & Xb & Sb). rewrite (Bt g Evs) in T.
  assert (Ly_ : y < length tr) by exact (proj1 (tok_in_mem _ _ _ Ly)).
  assert (P : dsm (now tr) y = des tr y) by (unfold now; apply dsm_des; exact Ly_).
  rewrite P in T. match type of T with (if ?c then _ else _) = _ => destruct c end.
  - injection T as <- <-.
    destruct (books_adopt g q b (des tr y) lc tr B) as [B1 _].
    destruct (eval_retoken tr q y b lc (snd lc) (fst lc, []) [] [] q ds Ly Xb Sb eq_refl ltac:(intros u []) Ev) as (ds'&E'&M).
    exists [EAdopt q b (des tr y) lc], q, ds'. split; [exact B1|]. split.
    { apply typed_snoc; [exact Ty|]. apply evok_names. apply nev_quiet. reflexivity. }
    split; [exact E'|left; exact M].
  - destruct (gfresh g) as [c g1] eqn:F. unfold gfresh in F. injection F as <- <-.
    set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) in *.
    injection T as <- <-.
    assert (B1 : books g1 tr) by exact B.
    set (cut := cut_evs lc q b (des tr y)) in *. pose proof (books_emit g1 cut tr B1) as B2.
    set (vb := if tx b then own_l (nv g) else lc) in *.
    destruct (books_adopt (emit g1 cut) (own_p (nv g)) b (des tr y) vb _ B2) as [B3 _].
    exists (cut ++ [EAdopt (own_p (nv g)) b (des tr y) vb]), (own_p (nv g)), []. rewrite app_assoc. split; [exact B3|]. split.
    { apply typed_snoc; [|apply evok_names; apply nev_quiet; reflexivity].
      assert (Tr : Typed (tr ++ [ERead lc])) by (apply typed_snoc; [exact Ty|exact (evok_read _ _ _ _ Ev T2_)]).
      unfold cut, cut_evs. destruct (tx b); [|exact Tr].
      change [ERead lc; EAdopt q b (des tr y) lc] with ([ERead lc] ++ [EAdopt q b (des tr y) lc]). rewrite app_assoc.
      apply typed_snoc; [exact Tr|]. apply evok_names. apply nev_quiet. reflexivity. }
    split; [reflexivity|]. right. reflexivity.
Qed.

(** a load keeps the facts of the boundary whatever lies where it loads *)
Lemma tload_any : forall g lc g2 lc2 tr H q ds, tload g lc = (g2,lc2) -> books g tr -> Good tr -> Rep tr H -> unused g H -> Typed tr ->
  evl (now tr) lc = Some (q,ds) -> t2_ok (excl tr) ds = true ->
  exists tr' p2 ds2, books g2 (tr ++ tr') /\ same_frame g g2 /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H /\ Typed (tr ++ tr')
    /\ evl (now (tr ++ tr')) lc2 = Some (p2,ds2) /\ t2_ok (excl (tr ++ tr')) ds2 = true.
Proof.
  intros g lc g2 lc2 tr H q ds T B G R U Ty Ev T2_.
  destruct (look (mem_of tr) q) as [y|] eqn:Ly.
  2:{ assert (Ru : runs_at tr lc q) by (exists ds; exact Ev). rewrite (tload_none g lc tr q B Ru Ly) in T. injection T as <- <-.
      exists [], q, ds. rewrite app_nil_r. split; [exact B|split; [apply same_refl|split; [exact G|split; [exact R|split; [exact Ty|split; [exact Ev|exact T2_]]]]]]. }
  pose proof (proj2 (tok_in_mem _ _ _ Ly)) as Tk.
  destruct (tload_typed _ _ _ _ _ _ _ _ T B Ty Ev T2_ Ly Tk) as (tr'&pa&ds2&B2&Ty2&Ev2&Sh).
  assert (T22 : t2_ok (excl (tr ++ tr')) ds2 = true).
  { destruct Sh as [Sh| ->]; [|reflexivity]. destruct (map_trb _ _ _ _ Sh) as (_&A&_). rewrite A. exact T2_. }
  assert (K : same_frame g g2 /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H).
  2:{ destruct K as (S2&G2&R2). exists tr', pa, ds2. repeat (split; [assumption|]). assumption. }
  pose proof B as (Evs&St&Tn). unfold tload in T. change (Trace.st tr (length tr)) with (now tr) in St. rewrite St, Ev in T.
  change (mem_of tr) with (sm (now tr)) in Ly. rewrite Ly in T.
  assert (Same : (g,lc) = (g2,lc2) -> same_frame g g2 /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H).
  { intros E. injection E as <- <-. destruct B2 as (A2&_). assert (tr' = []) as ->.
    { apply (app_inv_head tr). rewrite app_nil_r. congruence. } rewrite app_nil_r. split; [apply same_refl|auto]. }
  destruct (match mlook (marks (bks g)) q with Some m => orig_eqb m (path_orig (bks g) lc) | None => false end); [exact (Same T)|].
  destruct (tok_tribe _ _ Tk) as (b & Bt & Xb & Sb). rewrite (Bt g Evs) in T.
  assert (P : dsm (now tr) y = des tr y) by (unfold now; apply dsm_des; exact (proj1 (tok_in_mem _ _ _ Ly))).
  rewrite P in T. match type of T with (if ?c then _ else _) = _ => destruct c end.
  - injection T as <- <-.
    destruct (books_adopt g q b (des tr y) lc tr B) as [B1 S1].
    destruct (retoken tr q y (EAdopt q b (des tr y) lc) H G R Ly Tk b Xb Sb (or_intror (ex_intro _ lc eq_refl))) as [G1 R1].
    assert (tr' = [EAdopt q b (des tr y) lc]) as ->. { destruct B1 as (A1&_), B2 as (A2&_). apply (app_inv_head tr). congruence. }
    auto.
  - destruct (gfresh g) as [c g1] eqn:F. unfold gfresh in F. injection F as <- <-.
    set (g1 := mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) in *.
    injection T as <- <-.
    assert (Sf1 : same_frame g g1) by (repeat split; cbn; auto).
    assert (B1 : books g1 tr) by exact B.
    set (cut := cut_evs lc q b (des tr y)) in *. pose proof (books_emit g1 cut tr B1) as B1'.
    destruct (cut_rep tr lc q y b ds H G R Ev Ly Tk Xb Sb) as [G1 R1]. fold cut in G1, R1.
    assert (Sf2 : same_frame g1 (emit g1 cut)) by (repeat split; cbn; auto).
    set (vb := if tx b then own_l (nv g) else lc) in *.
    destruct (books_adopt (emit g1 cut) (own_p (nv g)) b (des tr y) vb _ B1') as [B3 S3].
    set (e := EAdopt (own_p (nv g)) b (des tr y) vb) in *.
    assert (Q : tr' = cut ++ [e]).
    { destruct B3 as (A3&_), B2 as (A2&_). apply (app_inv_head tr). rewrite app_assoc. congruence. }
    split; [exact (same_trans _ _ _ Sf1 (same_trans _ _ _ Sf2 S3))|].
    subst tr'. rewrite app_assoc.
    split.
    + apply good_snoc; [exact G1| |discriminate]. subst e. cbn. intros lc0 [].
    + apply step_general with H; [exact R1|]. intros h J. left. split; [exact J|].
      rewrite mem_snoc. subst e. cbn [exec1 sm]. rewrite look_put. destruct (pleqb (own_p (nv g)) (fst h)) eqn:E; [|reflexivity].
      apply pleqb_eq in E. exfalso. apply (U h (nv g) J); [lia|rewrite <- E; reflexivity].
Qed.

(* ---------- what a value refers to ---------- *)
Lemma refers_at : forall O o p0 s0 p t, refers O (o,p0) s0 ->
  (if Nat.eqb s0 sInt then match p with [] => Some TInt | _ => None end else walk_path (TSt s0) p) = Some t -> at_ty O (o, p0 ++ p) t.
Proof.
  intros O o p0 s0 p t (T&t0&A&B&C) W. cbn [fst snd] in *. unfold at_ty. cbn [fst snd]. exists T. unfold tyfits, ref_ty in C.
  destruct (Nat.eqb_spec s0 sInt) as [->|N].
  - destruct p; [|discriminate]. injection W as <-. rewrite app_nil_r. exists t0. split; [exact A|]. split; [exact B|].
    destruct C as [->|[->|[_ C]]]; [left; reflexivity|right; split; [reflexivity|exact is_ref_int]|right; auto].
  - assert (t0 = TSt s0) by (destruct C as [C|[C|[C _]]]; [exact C|exact C|contradiction]). subst t0. exists t. rewrite walk_app, B. split; [exact A|]. split; [exact W|left; reflexivity].
Qed.
Lemma cell_typed : forall O sg l k cl lam f s0 k0, TyH O sg -> at_ty O l (TRef k0 s0) -> cellv sg l = Some (VRef k cl lam f) ->
  k = k0 /\ krefers O k cl s0.
Proof.
  intros O sg l k cl lam f s0 k0 Hp (T&t'&A&B&C) Cv. assert (t' = TRef k0 s0) by (destruct C as [C|[C _]]; [exact C|discriminate]). subst t'.
  unfold cellv in Cv. destruct (alook (objt sg) (fst l)) as [ob|] eqn:Ob; [|discriminate]. destruct (alive ob); [|discriminate].
  destruct (th_cell Hp Ob (plook_In _ _ Cv)) as (T1&B1&B2). assert (T1 = T) by congruence. subst T1. rewrite B in B2.
  destruct B2 as (s&Q&R). injection Q as <- <-. auto.
Qed.

(* ---------- the place lemma ---------- *)
Definition fine (O:oty) (I:tinfo) (tr:trace) (pl:Syntax.place) (t:ty) (r:option (loc*fam)) (p:Trace.place) (ds:list nat) : Prop :=
  forall l orig, r = Some (l,orig) -> p = eloc l /\ at_ty O l t /\ (excl_path I pl = true -> forallb (excl tr) ds = true)
    /\ (storable I pl = true -> hd_stor tr ds).
Definition typed_at (O:oty) (I:tinfo) (H:list holding) (g:ghost) (tr:trace) (pl:Syntax.place) (t:ty) (g':ghost) (lc:locus) (r:option (loc*fam)) : Prop :=
  exists tr' p ds, books g' (tr ++ tr') /\ same_frame g g' /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H /\ Typed (tr ++ tr')
    /\ evl (now (tr ++ tr')) lc = Some (p,ds) /\ t2_ok (excl (tr ++ tr')) ds = true /\ fine O I (tr ++ tr') pl t r p ds
    /\ BK g' /\ Vouched (tr ++ tr') /\ vlw (tr ++ tr') lc.

Theorem tres_typed : forall O I rt e, TyE O I rt e -> forall pl g sg g' lc r sg1 t tr H,
  tres e g pl sg = (g', lc, r, sg1) -> TyH O sg -> managed_path I pl = true -> x_cells I pl = true -> place_ty I pl = Some t ->
  books g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H -> Typed tr -> BK g -> Vouched tr ->
  sg1 = sg /\ typed_at O I H g tr pl t g' lc r.
Proof.
  intros O I rt e E. induction pl as [o p|v p|c IH p]; intros g sg g' lc r sg1 t tr H Tr Hp M Xs Pt B G R U HV HC Ty Bk Vd.
  - cbn [tres] in Tr. set (i := if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid sg) then stid o else 0) in *.
    injection Tr as <- <- <- <-. split; [reflexivity|]. exists [], (oobj i, p), []. rewrite app_nil_r.
    split; [exact B|]. split; [apply same_refl|]. split; [exact G|]. split; [exact R|]. split; [exact Ty|].
    split; [unfold evl, fields; cbn [fst snd]; rewrite eval_F; reflexivity|]. split; [reflexivity|].
    assert (Vl : vlw tr (oobj i, fields p)) by (apply vch_F).
    split; [|split; [exact Bk|split; [exact Vd|exact Vl]]].
    intros l orig Q. split.
    { match type of Q with (if ?c then _ else _) = _ => destruct c; [|discriminate] end. injection Q as <- _. reflexivity. }
    split; [|split; [reflexivity|intros _; apply hd_nil]].
    cbn [place_ty] in Pt. unfold i in Q. destruct (in_force e o) eqn:F.
    + destruct (alook (eo e) o) as [oid|] eqn:A; [|discriminate]. injection Q as <- _.
      assert (Ns : isstatn o = false). { destruct (isstatn o) eqn:Z; [|reflexivity]. rewrite (te_static E _ Z) in F. discriminate. }
      rewrite Ns in Pt. destruct (te_eo E _ _ (alook_In _ _ A)) as (T&A1&A2). rewrite A1 in Pt.
      exists T, t. cbn [fst snd]. split; [exact A2|]. split; [exact Pt|left; reflexivity].
    + destruct (isstatn o && Nat.ltb (stid o) (litid sg)) eqn:Z; [|discriminate]. injection Q as <- _.
      apply andb_prop in Z as [Z L]. rewrite Z in Pt. subst i. rewrite ?Z. apply Nat.ltb_lt in L.
      exists (stat_ty (statk o)), t. cbn [fst snd]. split; [exact (th_static Hp L)|]. split; [exact Pt|left; reflexivity].
  - cbn [tres] in Tr.
    set (r0 := match alook (ev e) v with Some (VRef KR _ _ _) => None | Some (VRef _ (o,p0) _ f) => Some ((o, p0 ++ p), f) | _ => None end) in *.
    injection Tr as <- <- <- <-. split; [reflexivity|].
    assert (Nothing : r0 = None -> typed_at O I H g tr (PThru v p) t g (vobj (vc g v), match r0 with Some _ => Dr :: fields p | None => [] end) r0).
    { intros ->. exists [], (vplace (vc g v)), []. rewrite app_nil_r. split; [exact B|]. split; [apply same_refl|]. split; [exact G|].
      split; [exact R|]. split; [exact Ty|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros l orig Q; discriminate|].
      split; [exact Bk|]. split; [exact Vd|]. apply vlw_names; reflexivity. }
    destruct r0 as [[l0 f0]|] eqn:R0; [clear Nothing|exact (Nothing eq_refl)].
    unfold r0 in R0. destruct (alook (ev e) v) as [[|k [o p0] lam f]|] eqn:A; try discriminate.
    assert (NK : k <> KR) by (intros ->; discriminate).
    assert (Q0 : l0 = (o, p0 ++ p)) by (destruct k; try congruence; injection R0 as <- _; reflexivity). subst l0.
    assert (Hd : In (vp (vm g) v, VRef k (o,p0) lam f) H) by (apply HV; [exact A|discriminate]).
    destruct (val_at _ _ _ _ _ _ (R _ Hd) NK) as (y&Ly&Tk&Ob&Dy).
    destruct (tribe_facts _ _ _ Ob NK) as [Xy Sy].
    assert (Ev : evl (now tr) (vobj (vc g v), Dr :: fields p) = Some (eloc (o, p0 ++ p), [y])).
    { unfold evl. cbn [fst snd eval]. change (vobj (vc g v), []) with (vp (vm g) v). change (sm (now tr)) with (mem_of tr). rewrite Ly.
      change (dsm (now tr) y) with (dsm (Trace.st tr (length tr)) y). rewrite dsm_des by exact (proj1 (tok_in_mem _ _ _ Ly)).
      rewrite Dy. unfold fields. rewrite eval_F. reflexivity. }
    exists [], (eloc (o, p0 ++ p)), [y]. rewrite app_nil_r. split; [exact B|]. split; [apply same_refl|]. split; [exact G|].
    split; [exact R|]. split; [exact Ty|]. split; [exact Ev|].
    split; [cbn [t2_ok forallb]; rewrite orb_true_r; reflexivity|].
    assert (Vl : vlw tr (vobj (vc g v), Dr :: fields p)).
    { unfold vlw, vl. cbn [fst snd vch]. change (vobj (vc g v), []) with (vp (vm g) v). change (sm (now tr)) with (mem_of tr). rewrite Ly.
      split; [|apply vch_F]. unfold vp, vplace. cbn [fst]. rewrite vobj_odd. discriminate. }
    split; [|split; [exact Bk|split; [exact Vd|exact Vl]]].
    intros l orig Q. injection Q as <- _. split; [reflexivity|].
    cbn [place_ty] in Pt. destruct (tlookup (vars I) v) as [[|n|k0 s0]|] eqn:Tv; try discriminate.
    pose proof (te_ev E _ _ (alook_In _ _ A)) as K. rewrite Tv in K. destruct K as (s&Z&Rf). injection Z as -> ->.
    assert (Rf' : refers O (o,p0) s) by (cbn [managed_path] in M; rewrite Tv in M; destruct k; try exact Rf; discriminate M). clear Rf. rename Rf' into Rf.
    split; [exact (refers_at _ _ _ _ _ _ Rf Pt)|]. cbn [excl_path storable]. rewrite Tv. split.
    + intros X. cbn [forallb]. rewrite Xy. destruct k; try discriminate X; reflexivity.
    + intros X. split; [rewrite Sy; destruct k; try discriminate X; reflexivity|intros _; exact Logic.I].
  - cbn [tres] in Tr. cbn [managed_path] in M. apply andb_prop in M as [Mc Mt]. cbn [x_cells] in Xs. apply andb_prop in Xs as [Xs Xp0]. apply andb_prop in Xs as [Xc0 _]. cbn [place_ty] in Pt.
    destruct (place_ty I c) as [[|n|k0 s0]|] eqn:Tc; try discriminate.
    destruct (tres e g c sg) as [[[g1 lc1] r1] s1] eqn:T1.
    destruct (IH _ _ _ _ _ _ _ _ _ T1 Hp Mc Xc0 eq_refl B G R U HV HC Ty Bk Vd) as [-> (tr1&p1&ds1&B1&S1&G1&R1&Ty1&Ev1&T21&F1&Bk1&Vd1&Vl1)].
    destruct r1 as [[l1 o1]|].
    2:{ injection Tr as <- <- <- <-. split; [reflexivity|]. exists tr1, p1, ds1. repeat (split; [assumption|]). split; [intros l orig Q; discriminate|].
        repeat (split; [assumption|]). assumption. }
    assert (NoGo : (g1, lc1, @None (loc*fam), sg) = (g', lc, r, sg1) -> sg1 = sg /\ typed_at O I H g tr (PCell c p) t g' lc r).
    { intros Q. injection Q as <- <- <- <-. split; [reflexivity|]. exists tr1, p1, ds1. repeat (split; [assumption|]). split; [intros l orig Q; discriminate|].
      repeat (split; [assumption|]). assumption. }
    destruct (cellv sg l1) as [[|k [o p0] lam f]|] eqn:Cv; [exact (NoGo Tr)| |exact (NoGo Tr)].
    assert (Kc : k = KR \/ k <> KR) by (destruct k; auto; right; discriminate).
    destruct Kc as [Kr|Kr]; [subst k; exact (NoGo Tr)|].
    assert (Tr' : (let '(g2, lc2) := tload g1 lc1 in (g2, (fst lc2, snd lc2 ++ Dr :: fields p), Some ((o, p0 ++ p), f), sg)) = (g', lc, r, sg1))
      by (destruct k; try exact Tr; congruence).
    clear Tr NoGo. destruct (tload g1 lc1) as [g2 lc2] eqn:Tl. injection Tr' as <- <- <- <-. split; [reflexivity|].
    destruct (F1 _ _ eq_refl) as (-> & At1 & Xc & Sc).
    assert (U1 : unused g1 H) by (eapply unused_mono; eauto).
    assert (Ev1' : evl (now (tr ++ tr1)) lc1 = Some (eloc l1, ds1)) by exact Ev1.
    pose proof (tload_vouched g1 lc1 g2 lc2 (tr ++ tr1) (eloc l1) ds1 Tl B1 Bk1 Vd1 Ev1' Vl1 (eloc_even l1)) as Ld.
    assert (NK : k <> KR).
      { intros ->. destruct (cell_typed _ _ _ _ _ _ _ _ _ Hp At1 Cv) as [Q _]. subst k0. discriminate Mt. }
      destruct (cell_typed _ _ _ _ _ _ _ _ _ Hp At1 Cv) as [Q Rf]. subst k0.
      match type of Rf with krefers _ ?kk ?cl ?ss => assert (Rf' : refers O cl ss) by (destruct kk; try exact Rf; discriminate Mt) end. clear Rf. rename Rf' into Rf.
      assert (Hd : In (eloc l1, VRef k (o,p0) lam f) H) by (apply HC; exact Cv).
      assert (Ru : runs_at (tr ++ tr1) lc1 (eloc l1)) by (exists ds1; exact Ev1).
      destruct (val_at _ _ _ _ _ _ (R1 _ Hd) NK) as (y&Ly&Tk&Ob&Dy). destruct (tribe_facts _ _ _ Ob NK) as [Xy Sy].
      destruct (tload_ok g1 lc1 g2 lc2 (tr ++ tr1) H (eloc l1) k (o,p0) lam f Tl B1 G1 R1 U1 Ru Hd NK)
        as (tr2&pa&B2&S2&G2&R2&Ru2&_&_).
      destruct (tload_typed g1 lc1 g2 lc2 (tr ++ tr1) (eloc l1) ds1 y Tl B1 Ty1 Ev1 T21 Ly Tk) as (tr3&pa'&ds2&B3&Ty3&Ev3&Sh).
      assert (tr3 = tr2) as ->. { destruct B2 as (A2&_), B3 as (A3&_). apply (app_inv_head (tr ++ tr1)). congruence. }
      assert (pa' = pa) as ->. { destruct Ru2 as [d2 Ru2]. unfold now in Ev3. congruence. }
      assert (Y2 : excl ((tr ++ tr1) ++ tr2) y = xk k /\ stor ((tr ++ tr1) ++ tr2) y = mk_ k).
      { pose proof (proj1 (tok_in_mem _ _ _ Ly)). rewrite excl_old, stor_old by assumption. auto. }
      (* the reference that now lies at [pa] *)
      destruct (val_at _ _ _ _ _ _ (R2 _ (or_introl eq_refl)) NK) as (z&Lz&Tz&Oz&Dz). destruct (tribe_facts _ _ _ Oz NK) as [Xz Sz].
      destruct Ld as (tr4&pa4&ds4&B4&Bk4&Vd4&Ev4&Vl4&Mk4).
      assert (tr4 = tr2) as -> by (destruct B4 as (A1&_), B2 as (A2&_); apply (app_inv_head (tr ++ tr1)); congruence).
      assert (pa4 = pa) as -> by congruence. assert (ds4 = ds2) as -> by congruence.
      assert (Ev : evl (now ((tr ++ tr1) ++ tr2)) (fst lc2, snd lc2 ++ Dr :: fields p) = Some (eloc (o, p0 ++ p), z :: ds2)).
      { unfold evl in *. cbn [fst snd]. rewrite eval_app, Ev3. cbn [eval]. change (sm (now ((tr ++ tr1) ++ tr2))) with (mem_of ((tr ++ tr1) ++ tr2)). rewrite Lz.
        change (dsm (now ((tr ++ tr1) ++ tr2)) z) with (dsm (Trace.st ((tr ++ tr1) ++ tr2) (length ((tr ++ tr1) ++ tr2))) z).
        rewrite dsm_des by exact (proj1 (tok_in_mem _ _ _ Lz)). rewrite Dz. unfold fields. rewrite eval_F. reflexivity. }
      assert (Ds : t2_ok (excl ((tr ++ tr1) ++ tr2)) ds2 = true /\ (excl_path I c = true -> kx k = true -> forallb (excl ((tr ++ tr1) ++ tr2)) ds2 = true)).
      { destruct Sh as [Sh| ->]; [|auto]. destruct (map_trb _ _ _ _ Sh) as (A1&A2&_). rewrite A1, A2. split; [exact T21|]. intros X _. exact (Xc X). }
      destruct Ds as [Ds Dx].
      exists (tr1 ++ tr2), (eloc (o, p0 ++ p)), (z :: ds2). rewrite app_assoc.
      split; [exact B2|]. split; [exact (same_trans _ _ _ S1 S2)|]. split; [exact G2|]. split; [intros h J; apply R2; right; exact J|].
      split; [exact Ty3|]. split; [exact Ev|].
      assert (Xpath : kx k = true -> forallb (excl ((tr ++ tr1) ++ tr2)) ds2 = true).
      { intros Kx. apply Dx; [|exact Kx]. exact Xp0. }
      split.
      { cbn [t2_ok]. rewrite Ds, andb_true_r, Xz. destruct k; cbn [xk negb orb]; auto. }
      assert (Vl : vlw ((tr ++ tr1) ++ tr2) (fst lc2, snd lc2 ++ Dr :: fields p)).
      { apply (vlw_snoc _ lc2 pa ds2 z p Ev3 Vl4).
        - change (sm (now ((tr ++ tr1) ++ tr2))) with (mem_of ((tr ++ tr1) ++ tr2)). exact Lz.
        - intros Ev0. exact (Mk4 z Lz Ev0). }
      split; [|split; [exact Bk4|split; [exact Vd4|exact Vl]]].
      intros l orig Q. injection Q as <- _. split; [reflexivity|]. split; [exact (refers_at _ _ _ _ _ _ Rf Pt)|].
      cbn [excl_path storable]. rewrite Tc. split.
      * intros X. apply andb_prop in X as [X1 X2]. assert (Kx : kx k = true) by exact X2.
        cbn [forallb]. rewrite Xz. unfold xk. rewrite Kx. exact (Xpath Kx).
      * intros X. split; [cbn beta; rewrite Sz; destruct k; try discriminate X; reflexivity|]. cbn beta. rewrite Xz. intros Xk.
        destruct k; try discriminate Xk; try discriminate X. destruct Sh as [Sh| ->]; [|exact Logic.I].
        destruct (map_trb _ _ _ _ Sh) as (_&_&C9). apply C9. exact (Sc X).
Qed.
End WithTable.

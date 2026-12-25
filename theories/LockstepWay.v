(** LockstepWay.v -- the way to a place in the two runs ([TraceSem.tres]/[tload] against [OriginGhost.way]/[load_cell]) as one lemma ([way_sim]): the
    relation survives the loads, and the trace's locus is read through tokens of the ghost's [via] only, by the image of the ghost's origin. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf Trace TraceProof TraceSem SimInv CoreInv PlaceLemma RunKinds TypeReach GhostTraceRel LockstepBase.
From Staccato Require OriginGhost OriginInvPlaces TypedTrace VouchedEvents.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================== the books of the trace's ghost are those of its events ====================== *)
Definition Bc (g:TraceSem.ghost) (tr:trace) : Prop :=
  TraceSem.torig (bks g) = TraceSem.torig (books_of tr) /\ marks (bks g) = marks (books_of tr).
Definition core (b:TraceSem.books) := (tst b, tn b, TraceSem.torig b, marks b).
Lemma core_book : forall b b' e, core b = core b' -> core (book b e) = core (book b' e).
Proof. intros b b' e H. unfold core in H. injection H as A B C D.
  assert (P : forall l, path_orig b l = path_orig b' l) by (intro l; unfold path_orig; rewrite A, C; reflexivity).
  destruct e; unfold book, core; cbn [tst tn TraceSem.torig marks]; rewrite ?A, ?B, ?C, ?D, ?P; reflexivity. Qed.
Lemma core_fold : forall l b b', core b = core b' -> core (fold_left book l b) = core (fold_left book l b').
Proof. induction l as [|e l IH]; intros b b' H; [exact H|]. cbn [fold_left]. apply IH, core_book, H. Qed.
Lemma bc_core : forall g tr, books g tr -> Bc g tr -> core (bks g) = core (books_of tr).
Proof. intros g tr (_ & S & N) [O M]. unfold core. rewrite S, N, O, M, tst_books, tn_books. reflexivity. Qed.
Lemma bc_emit : forall g tr l, books g tr -> Bc g tr -> Bc (emit g l) (tr ++ l).
Proof. intros g tr l B C. assert (Q : core (bks (emit g l)) = core (books_of (tr ++ l))).
  { cbn [emit bks]. unfold books_of. rewrite fold_left_app. apply core_fold. exact (bc_core B C). }
  unfold core in Q. injection Q as _ _ A D. split; assumption. Qed.
Lemma bc_path : forall g tr lc, books g tr -> Bc g tr -> path_orig (bks g) lc = path_orig (books_of tr) lc.
Proof. intros g tr lc B [O _]. unfold path_orig. destruct B as (_ & S & _). rewrite S, O, tst_books. reflexivity. Qed.

(* ====================== small facts of the table ====================== *)
Lemma tab_gkeep : forall tr g g', gkeep g g' -> Tab tr g -> Tab tr g'.
Proof. intros tr g g' [N T] [A B]. constructor; [congruence|]. intros k Rk. rewrite N in Rk. destruct (B k Rk) as (X & L & E).
  exists X. rewrite T. split; [exact L|]. destruct E as [e1 e2 e3 e4 e5 e6]. constructor; rewrite ?N; assumption. Qed.
(** the token's origin, in the books *)
Lemma orig_tok : forall tr g k, Tab tr g -> 1 <= k <= OriginGhost.gn g ->
  image tr (OriginGhost.torig_of g (Some k)) = alook (TraceSem.torig (books_of tr)) (mk tr k).
Proof. intros tr g k Tb Rk. destruct (tb_tok Tb Rk) as (T & L & En).
  assert (Q : OriginGhost.torig_of g (Some k) = OriginGhost.torig T) by (unfold OriginGhost.torig_of; rewrite L; reflexivity). rewrite Q. exact (e_orig En). Qed.
Lemma orig_range : forall tr g k, Tab tr g -> 1 <= k <= OriginGhost.gn g -> forall j, OriginGhost.torig_of g (Some k) = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn g.
Proof. intros tr g k Tb Rk j Q. destruct (tb_tok Tb Rk) as (T & L & En).
  assert (E : OriginGhost.torig_of g (Some k) = OriginGhost.torig T) by (unfold OriginGhost.torig_of; rewrite L; reflexivity). rewrite E in Q. exact (e_w En Q). Qed.
(** ... is sound, or the token is a literal's reference *)
Lemma sound_tok : forall L tr g k, Tab tr g -> Otok L tr g -> 1 <= k <= OriginGhost.gn g ->
  osound L tr g (OriginGhost.torig_of g (Some k)) \/ lit_ok L tr (OriginGhost.torig_of g (Some k)) (mk tr k).
Proof. intros L tr g k Tb O Rk. destruct (tb_tok Tb Rk) as (T & Lt & _).
  assert (Q : OriginGhost.torig_of g (Some k) = OriginGhost.torig T) by (unfold OriginGhost.torig_of; rewrite Lt; reflexivity). rewrite Q. exact (O k T Rk Lt). Qed.
(** images are injective on the sound origins, and no other origin has the image of one (a literal's included) *)
Lemma image_inj : forall L tr g a b, Tab tr g -> osound L tr g a -> osound L tr g b \/ image tr b = Some (TraceSem.ON (oobj L)) ->
  image tr a = image tr b -> a = b.
Proof. intros L tr g a b Tb Wa [Wb|Lb] H.
  - destruct a as [x|i], b as [y|j].
    + cbn in H. injection H as H. unfold oobj in H. f_equal. lia.
    + destruct Wb as [_ Q]. rewrite Q in H. discriminate H.
    + destruct Wa as [_ Q]. rewrite Q in H. discriminate H.
    + destruct Wa as [Ri Qi], Wb as [Rj Qj]. rewrite Qi, Qj in H. injection H as H.
      f_equal. apply (@mk_inj tr); rewrite ?(tb_n Tb); assumption.
  - rewrite Lb in H. destruct a as [x|i].
    + cbn in H, Wa. injection H as H. unfold oobj in H. exfalso. apply Wa. lia.
    + destruct Wa as [_ Q]. rewrite Q in H. discriminate H. Qed.

(** the literals' object holds no [$]: its type is [sN], under which no [$] field is reached *)
Definition lit_noX (s:Sem.st) : Prop := forall ob q k l lam f, kx k = true ->
  alook (objt s) (litid s) = Some ob -> plook (cells ob) q = Some (VRef k l lam f) -> False.
(** reading a locus through [Dr] after it: what the way goes on by *)
Lemma evl_deref : forall tr lc q ds y p, evl (Trace.st tr (length tr)) lc = Some (q, ds) -> look (tmem tr) q = Some y ->
  evl (Trace.st tr (length tr)) (fst lc, snd lc ++ Dr :: fields p) = Some (papp (des tr y) p, y :: ds).
Proof. intros tr lc q ds y p E L. unfold evl in *. cbn [fst snd]. rewrite eval_app, E. cbn [eval]. unfold tmem in L. rewrite L.
  rewrite dsm_des by exact (proj1 (mem_tok _ _ _ _ L)). unfold fields. apply eval_F. Qed.

Lemma drl_deref : forall s lc q ds y p, evl s lc = Some (q, ds) -> look (sm s) q = Some y -> drl s (fst lc, snd lc ++ Dr :: fields p) = drl s lc ++ [q].
Proof. intros s lc q ds y p E L. unfold drl. cbn [fst snd]. rewrite (VouchedEvents.drs_app _ _ _ _ _ _ _ E). f_equal. cbn [drs]. rewrite L.
  f_equal. unfold fields. generalize (dsm s y). induction p as [|f r IH]; intro z; [reflexivity|]. apply IH. Qed.
(** a cell's token made anew where it lies: a locus leads where it led, through the same tokens or the new one *)
Lemma retoken_derefs : forall tr q y b via_ lc0 p ds, look (tmem tr) q = Some y -> evl (Trace.st tr (length tr)) lc0 = Some (p, ds) ->
  exists ds', evl (Trace.st (tr ++ [EAdopt q b (des tr y) via_]) (length (tr ++ [EAdopt q b (des tr y) via_]))) lc0 = Some (p, ds')
              /\ forall u, In u ds' -> In u ds \/ u = length tr.
Proof.
  intros tr q y b via_ lc0 p ds L E. unfold evl in *. rewrite state_snoc. cbn [exec1]. unfold tmem in L.
  set (s0_ := Trace.st tr (length tr)) in *.
  assert (Y : dsm s0_ y = des tr y) by (apply dsm_des; exact (proj1 (mem_tok _ _ _ _ L))).
  set (s1 := mkS (put (sm s0_) q (Some (length tr))) (upd (dsm s0_) (length tr) (des tr y))).
  assert (G : forall sp pl d d' r ds0, eval s0_ sp pl d = Some (r, ds0) -> (forall u, In u d' -> In u d \/ u = length tr) ->
              exists ds1, eval s1 sp pl d' = Some (r, ds1) /\ forall u, In u ds1 -> In u ds0 \/ u = length tr).
  { induction sp as [|x sp IH]; intros pl d d' r ds0 H Sub; cbn [eval] in *.
    - injection H as -> <-. eauto.
    - destruct x; [eapply IH; eauto|]. destruct (look (sm s0_) pl) as [t|] eqn:Lt; [|discriminate H]. unfold s1. cbn [sm dsm].
      rewrite look_put. destruct (pleqb q pl) eqn:Q.
      + apply pleqb_eq in Q. subst pl. rewrite L in Lt. injection Lt as <-.
        replace (upd (dsm s0_) (length tr) (des tr y) (length tr)) with (des tr y) by (unfold upd; rewrite Nat.eqb_refl; reflexivity).
        rewrite Y in H. change (exists ds1, eval s1 sp (des tr y) (length tr :: d') = Some (r, ds1) /\ (forall u, In u ds1 -> In u ds0 \/ u = length tr)).
        apply (IH _ (y::d) _ _ _ H). intros u [<-|I]; [right; reflexivity|]. destruct (Sub u I); [left; right; assumption|right; assumption].
      + rewrite Lt. replace (upd (dsm s0_) (length tr) (des tr y) t) with (dsm s0_ t).
        * change (exists ds1, eval s1 sp (dsm s0_ t) (t :: d') = Some (r, ds1) /\ (forall u, In u ds1 -> In u ds0 \/ u = length tr)).
          apply (IH _ (t::d) _ _ _ H). intros u [<-|I]; [left; left; reflexivity|]. destruct (Sub u I); [left; right; assumption|right; assumption].
        * unfold upd. rewrite (proj2 (Nat.eqb_neq _ _)); [reflexivity|]. pose proof (proj1 (mem_tok _ _ _ _ Lt)). lia. }
  apply (G _ _ [] [] _ _ E). intros u []. Qed.

Lemma orig_refl : forall a, orig_eqb a a = true. Proof. intros [x|x]; cbn; apply Nat.eqb_refl. Qed.
Lemma orig_eq : forall a b, orig_eqb a b = true -> a = b.
Proof. intros [x|x] [y|y] H; cbn in H; try discriminate H; apply Nat.eqb_eq in H; congruence. Qed.
Lemma ogh_refl : forall a, OriginGhost.orig_eqb a a = true. Proof. intros [x|x]; cbn; apply Nat.eqb_refl. Qed.

(** the referent of the literals has no [$] constituent ([t_cell]) *)
Lemma walk_noX : forall q k s, kx k = true -> walk_path (TSt sN) q = Some (TRef k s) -> False.
Proof. intros q k s Kx H. pose proof (excl_reach _ _ _ _ H Kx) as X. assert (C : excl_struct sN = false) by (exact t_cell). congruence. Qed.
Lemma lit_noX_ty : forall O s, TyH O s -> lit_noX s.
Proof. intros O s H ob q k l lam f Kx Ho Hq. destruct (th_cell H Ho (plook_in _ _ _ Hq)) as (T & OT & Kd).
  rewrite (th_lit H) in OT. injection OT as <-. destruct Kd as (c & E & _). exact (walk_noX _ Kx E). Qed.
Lemma lit_noX_same : forall s s', objt s' = objt s -> litid s' = litid s -> lit_noX s -> lit_noX s'.
Proof. intros s s' A B L ob q k l lam f Kx Ho Hq. rewrite A, B in Ho. exact (L ob q k l lam f Kx Ho Hq). Qed.

(** what [K] holds lies at binding cells made before (the suspended frames; also an operand read before the way) *)
Definition Olds (g:TraceSem.ghost) (K:list (Trace.place * nat)) : Prop := forall q k, In (q,k) K -> exists c, q = (vobj c, []) /\ c < nv g.
Lemma away_olds : forall g K, Away g K -> Olds g K.
Proof. intros g K A q k I. destruct (A q k I) as (c & Q & L & _). exists c. auto. Qed.
Lemma olds_same : forall g g' K, same_frame g g' -> Olds g K -> Olds g' K.
Proof. intros g g' K (_ & _ & _ & L) A q k I. destruct (A q k I) as (c & Q & Lc). exists c. split; [exact Q|lia]. Qed.
(* ====================== one load ====================== *)
(** no holder of the relation lies at a binding cell that is still to come *)
Definition Low (g:TraceSem.ghost) (e:env) : Prop := (forall u c, alook (vm g) u = Some c -> c < nv g) /\ rslot g < nv g
  /\ (forall ys, eret e = Some ys -> rslot g + length ys <= nv g).
(** the tokens read on the way are among the ghost's [via] *)
Definition among (tr:trace) (gh:OriginGhost.ghost) (via_:list nat) (ds:list nat) : Prop :=
  (forall j, In j via_ -> 1 <= j <= OriginGhost.gn gh) /\ (forall u, In u ds -> exists j, In j via_ /\ u = mk tr j).
(** ... and so are those read before, where the way [lc] goes on from an object of its own *)
Definition within (tr:trace) (gh:OriginGhost.ghost) (via_:list nat) (lc:locus) (ds:list nat) : Prop :=
  among tr gh via_ ds /\ (forall n u, In u (before tr n lc (length tr)) -> exists j, In j via_ /\ u = mk tr j).
Lemma within_off : forall tr gh via_ lc ds, on_own lc = false -> among tr gh via_ ds -> within tr gh via_ lc ds.
Proof. intros tr gh via_ lc ds O A. split; [exact A|]. intros n u I. rewrite before_off in I by exact O. destruct I. Qed.
Definition same_ghost (g g':OriginGhost.ghost) : Prop :=
  OriginGhost.gv g' = OriginGhost.gv g /\ OriginGhost.gr g' = OriginGhost.gr g /\ OriginGhost.ga g' = OriginGhost.ga g.
(** what a step of the way gives to the books, the relation and the table *)
Record Step (g:TraceSem.ghost) (tr:trace) (gh:OriginGhost.ghost) (e:env) (s:Sem.st) (K:list (Trace.place * nat))
            (g':TraceSem.ghost) (tr':list event) (gh':OriginGhost.ghost) : Prop := {
  st_books : books g' (tr ++ tr'); st_bc : Bc g' (tr ++ tr'); st_same : same_frame g g';
  st_rel : Rel (tr ++ tr') (vm g) (rslot g) gh' e s; st_kept : Kept (tr ++ tr') gh' K;
  st_grows : Grows tr gh (tr ++ tr') gh'; st_ghost : same_ghost gh gh' }.

Lemma step_refl : forall g tr gh e s K, books g tr -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K ->
  Step g tr gh e s K g [] gh.
Proof. intros. constructor; rewrite ?app_nil_r; try assumption; try apply same_refl; [split; [apply le_n|reflexivity]|repeat split]. Qed.
Lemma step_trans : forall g tr gh e s K g1 tr1 gh1 g2 tr2 gh2,
  Step g tr gh e s K g1 tr1 gh1 -> Step g1 (tr ++ tr1) gh1 e s K g2 tr2 gh2 -> Step g tr gh e s K g2 (tr1 ++ tr2) gh2.
Proof. intros g tr gh e s K g1 tr1 gh1 g2 tr2 gh2 [A1 A2 A3 A4 A5 A6 A7] [B1_ B2 B3 B4 B5 B6 B7].
  pose proof A3 as (V & _ & R & _). rewrite V, R in B4. rewrite <- app_assoc in B1_, B2, B4, B5, B6. constructor; auto.
  - exact (same_trans _ _ _ A3 B3).
  - destruct A6 as [L1 M1], B6 as [L2 M2]. split; [lia|]. intros k Rk. rewrite M2 by lia. apply M1, Rk.
  - destruct A7 as (a & b & c), B7 as (d & f & h). repeat split; congruence. Qed.

Lemma cell_token_tribe : forall tr gh k (g:TraceSem.ghost), Tab tr gh -> 1 <= k <= OriginGhost.gn gh -> rev (evs g) = tr ->
  exists b, match nth_error (rev (evs g)) (mk tr k) with Some (EMake _ _ x) | Some (EWild _ x _) | Some (EAdopt _ x _ _) | Some (EPut _ x _) => x | _ => TS end = b
            /\ tx b = excl tr (mk tr k).
Proof. intros tr gh k g Tb Rk ->. destruct (@mk_in tr k) as [_ T]; [rewrite (tb_n Tb); exact Rk|].
  destruct (tok_tribe _ _ T) as (b & Bt & X & _). exists b. unfold excl in *. unfold tok in T.
  destruct (nth_error tr (mk tr k)) as [[]|] eqn:E; try discriminate T; (split; [|first [exact X|symmetry; exact X]]);
    (assert (Q : rev (evs (TraceSem.mkG (rev tr) [] [] 0 0 TraceSem.b0)) = tr) by (apply rev_involutive)); specialize (Bt _ Q); rewrite Q, E in Bt; exact Bt. Qed.

(** the marked cell.  The store of a reference through [%]: one making, [EPut], whose origin no way has; the ghost's token is at a node of the
    deepest layer.  The cell satisfies the relation as every other cell does, and every load of it adopts *)
Lemma raw_put : forall tr gh e s s' b p x0 c i gh1 (cl:loc) K vm_ rs,
  Rel tr vm_ rs gh e s -> Kept tr gh K -> (forall q0 k0, In (q0,k0) K -> exists c0, q0 = (vobj c0, [])) -> x0 = tx b ->
  OriginGhost.new_tok (Rule.V HStat 2) [] x0 c OriginGhost.OW gh = (gh1, i) ->
  (forall o ob' q0 x, alook (objt s') o = Some ob' -> alive ob' = true -> plook (cells ob') q0 = Some x ->
     (o = fst cl /\ peq (snd cl) q0 = true) \/
     ((o <> fst cl \/ peq (snd cl) q0 = false) /\ exists ob0, alook (objt s) o = Some ob0 /\ alive ob0 = true /\ plook (cells ob0) q0 = Some x)) ->
  litid s' = litid s -> nid s <= nid s' ->
  let ev_ := EPut (eloc cl) b p in
  let gh' := OriginGhost.setco (fst cl) (snd cl) (OriginGhost.OW i) (OriginGhost.setc (fst cl) (snd cl) (Some i) (OriginGhost.setl i (Rule.V HStat 2) gh1)) in
  Rel (tr ++ [ev_]) vm_ rs gh' e s' /\ Kept (tr ++ [ev_]) gh' K.
Proof.
  intros tr gh e s s' b p x0 c i gh1 cl K vm_ rs Rl Kp Aw Nk Nt Cells Li Ni ev_ gh'.
  pose proof (rl_tab Rl) as Tb. set (tr' := tr ++ [ev_]).
  assert (Gn : i = S (OriginGhost.gn gh) /\ OriginGhost.gn gh1 = i /\ OriginGhost.gv gh1 = OriginGhost.gv gh /\ OriginGhost.gr gh1 = OriginGhost.gr gh /\
               OriginGhost.gc gh1 = OriginGhost.gc gh /\ OriginGhost.gco gh1 = OriginGhost.gco gh).
  { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. }
  destruct Gn as (Ei & Gn & Gv & Gr & Gc & Gco).
  assert (Tk : tok tr' (length tr) = true). { unfold tok, tr'. rewrite nth_new. reflexivity. }
  assert (Mi : mk tr' i = length tr).
  { unfold mk, tr'. rewrite Ei. cbn [pred]. rewrite mks_snoc. unfold tr' in Tk. rewrite Tk, <- (tb_n Tb), app_nth2, Nat.sub_diag by lia. reflexivity. }
  assert (Img : alook (TraceSem.torig (books_of tr')) (length tr) = Some (TraceSem.OW (length tr))).
  { unfold tr'. rewrite books_snoc. unfold ev_. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
  assert (Io : image tr' (OriginGhost.OW i) = Some (TraceSem.OW (mk tr' i))).
  { unfold image. rewrite Mi. exact Img. }
  assert (T1 : Tab tr' gh1).
  { refine (proj1 (tab_make ev_ Tb Nt eq_refl _ _ _ _ _)).
    - unfold excl. rewrite nth_new. exact Nk.
    - intros j [].
    - intros u Hu. unfold Trace.made, via, Trace.lc in Hu. rewrite nth_new in Hu. destruct Hu.
    - cbn beta. fold tr'. rewrite <- ?Ei. unfold image. rewrite Mi. reflexivity.
    - intros j Q. cbn beta in Q. injection Q as <-. rewrite <- ?Ei. lia. }
  fold tr' in T1.
  assert (Tb' : Tab tr' gh') by (apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact T1]).
  assert (Gn' : OriginGhost.gn gh' = i) by exact Gn.
  assert (G : Grows tr gh tr' gh') by (unfold tr'; apply grows_of; [exact Tb|lia]).
  assert (M : forall q', look (tmem tr') q' = if pleqb (eloc cl) q' then Some (length tr) else look (tmem tr) q').
  { intro q'. unfold tmem, tr'. rewrite state_snoc. unfold ev_. cbn [exec1 sm]. rewrite look_put. reflexivity. }
  assert (Mks : forall q', mlook (marks (books_of tr')) q' = if pleqb (eloc cl) q' then Some (TraceSem.OW (length tr)) else mlook (marks (books_of tr)) q').
  { intro q'. unfold tr'. rewrite books_snoc. unfold ev_. cbn [book marks]. rewrite mlook_cons, tn_books. reflexivity. }
  assert (Var : forall c0, pleqb (eloc cl) (vobj c0, []) = false).
  { intro c0. apply pleqb_neq. intro Q. exact (var_not_cell c0 cl (eq_sym Q)). }
  assert (Ot : Otok (litid s) tr' gh').
  { assert (O1 : Otok (litid s) tr' gh1).
    { apply (otok_new ev_ Tb Nt (og_tok (rl_org Rl))). left. fold tr'. split; [lia|exact Io]. }
    exact O1. }
  split.
  - constructor.
    + exact Tb'.
    + intros u x z Hu Mz. destruct (rl_var Rl _ Hu Mz) as (c0 & Vc & H). exists c0. split; [exact Vc|].
      change (OriginGhost.gv gh') with (OriginGhost.gv gh1). rewrite Gv. apply (holds_grows (gh':=gh') (tr':=tr') G); [|exact H]. rewrite M, Var. reflexivity.
    + intros o ob' q0 x z Ho Al Hq Mz. destruct (Cells _ _ _ _ Ho Al Hq) as [(-> & Pq)|(Ne & ob0 & Ho0 & Al0 & Hq0)].
      * apply OriginInvPlaces.peq_eq in Pq. subst q0.
        assert (C : OriginGhost.corig gh' (fst cl) (snd cl) = OriginGhost.OW i).
        { unfold gh'. rewrite OriginInvPlaces.corig_set, Nat.eqb_refl, (OriginInvPlaces.peq_refl_ _). reflexivity. }
        assert (Ct : OriginGhost.ctok gh' (fst cl) (snd cl) = Some i).
        { unfold gh'. exact (OriginInvPlaces.ctok_setc_same (OriginGhost.setl i (Rule.V HStat 2) gh1) (fst cl) (snd cl) i). }
        rewrite C, Ct. change (oobj (fst cl), snd cl) with (eloc cl). split; [|split].
        -- exists i. split; [reflexivity|]. split; [rewrite Gn'; lia|]. rewrite M, pleqb_refl, Mi. reflexivity.
        -- rewrite Io, Mks, pleqb_refl, Mi. reflexivity.
        -- intros j Q. injection Q as <-. rewrite Gn'. lia.
      * destruct (rl_cell Rl _ _ Ho0 Al0 Hq0 Mz) as (H & Im & Rg).
        assert (C : OriginGhost.corig gh' o q0 = OriginGhost.corig gh o q0).
        { unfold gh'. rewrite OriginInvPlaces.corig_set.
          assert (Z : Nat.eqb (fst cl) o && peq (snd cl) q0 = false).
          { destruct Ne as [Ne|Ne]; [destruct (Nat.eqb_spec (fst cl) o); [congruence|reflexivity]|rewrite Ne; apply andb_false_r]. }
          rewrite Z. unfold OriginGhost.corig, OriginGhost.setc, OriginGhost.setl. cbn [OriginGhost.gco]. rewrite Gco. reflexivity. }
        assert (Ct : OriginGhost.ctok gh' o q0 = OriginGhost.ctok gh o q0).
        { unfold gh'. change (OriginGhost.ctok (OriginGhost.setco (fst cl) (snd cl) (OriginGhost.OW i) ?z) o q0) with (OriginGhost.ctok z o q0).
          rewrite OriginInvPlaces.ctok_setc_other by (destruct Ne as [Ne|Ne]; [left; congruence|right; exact Ne]).
          unfold OriginGhost.ctok, OriginGhost.cells_of, OriginGhost.setl. cbn [OriginGhost.gc]. rewrite Gc. reflexivity. }
        assert (Pn : pleqb (eloc cl) (oobj o, q0) = false).
        { apply pleqb_neq. intro Q. unfold eloc in Q. injection Q as Qo Qq. destruct Ne as [Ne|Ne]; [apply Ne; unfold oobj in Qo; lia|].
          subst q0. rewrite OriginInvPlaces.peq_refl_ in Ne. discriminate Ne. }
        rewrite C, Ct. split; [|split].
        -- apply (holds_grows (gh':=gh') (tr':=tr') G); [|exact H]. rewrite M, Pn. reflexivity.
        -- unfold tr'. rewrite (@image_app tr [ev_] gh _ Tb Rg). fold tr'. rewrite Mks, Pn. exact Im.
        -- intros j Q. specialize (Rg j Q). rewrite Gn'. lia.
    + apply (@origs_keep tr [ev_] gh gh' e e s s' Tb); [rewrite Gn'; lia|exact (rl_org Rl)|exact Ot| |exact Li|exact Ni|auto].
      intros o ob' q0 x y Ho Al Hq My. destruct (Cells _ _ _ _ Ho Al Hq) as [(-> & Pq)|(Ne & ob0 & Ho0 & Al0 & Hq0)].
      * right. apply OriginInvPlaces.peq_eq in Pq. subst q0.
        assert (C : OriginGhost.corig gh' (fst cl) (snd cl) = OriginGhost.OW i).
        { unfold gh'. rewrite OriginInvPlaces.corig_set, Nat.eqb_refl, (OriginInvPlaces.peq_refl_ _). reflexivity. }
        rewrite C. fold tr'. split; [rewrite Gn'; lia|exact Io].
      * left. split; [|eauto]. unfold gh'. rewrite OriginInvPlaces.corig_set.
        assert (Z : Nat.eqb (fst cl) o && peq (snd cl) q0 = false).
        { destruct Ne as [Ne|Ne]; [destruct (Nat.eqb_spec (fst cl) o); [congruence|reflexivity]|rewrite Ne; apply andb_false_r]. }
        rewrite Z. unfold OriginGhost.corig, OriginGhost.setc, OriginGhost.setl. cbn [OriginGhost.gco]. rewrite Gco. reflexivity.
    + intros xs j x z Hx Nx Mz. change (OriginGhost.gr gh') with (OriginGhost.gr gh1). rewrite Gr.
      apply (holds_grows (gh':=gh') (tr':=tr') G); [|exact (rl_res Rl j Hx Nx Mz)]. rewrite M, Var. reflexivity.
  - intros q0 k0 I. apply (holds_grows (gh':=gh') (tr':=tr') G); [|exact (Kp _ _ I)].
    destruct (Aw _ _ I) as (c0 & ->). rewrite M, Var. reflexivity. Qed.

(** a read changes nothing that the relation speaks of *)
Lemma rel_read : forall tr gh e s K vm_ rs l, Rel tr vm_ rs gh e s -> Kept tr gh K -> (forall q0 k0, In (q0,k0) K -> exists c0, q0 = (vobj c0, [])) ->
  Rel (tr ++ [ERead l]) vm_ rs gh e s /\ Kept (tr ++ [ERead l]) gh K /\ Grows tr gh (tr ++ [ERead l]) gh.
Proof.
  intros tr gh e s K vm_ rs l Rl Kp Vars. pose proof (rl_tab Rl) as Tb.
  assert (Tb' : Tab (tr ++ [ERead l]) gh) by (apply (@tab_quiet tr (ERead l) gh gh); [reflexivity|split; reflexivity|exact Tb]).
  assert (G : Grows tr gh (tr ++ [ERead l]) gh) by (apply grows_of; [exact Tb|apply le_n]).
  assert (M : forall q', look (tmem (tr ++ [ERead l])) q' = look (tmem tr) q') by (intro q'; unfold tmem; rewrite state_snoc; reflexivity).
  split; [|split; [|exact G]].
  - constructor.
    + exact Tb'.
    + intros u x y Hu Mg. destruct (rl_var Rl _ Hu Mg) as (c & Vc & H). exists c. split; [exact Vc|]. exact (holds_grows G (M _) H).
    + intros o ob q x y Ho Al Hq Mg. destruct (rl_cell Rl _ _ Ho Al Hq Mg) as (H & Im & Rg). split; [exact (holds_grows G (M _) H)|]. split; [|exact Rg].
      rewrite (@image_app tr [ERead l] gh _ Tb Rg), books_snoc. exact Im.
    + apply (@origs_same tr [ERead l] gh gh e e s s Tb (le_n _) (rl_org Rl)); auto.
      exact (@otok_app _ tr [ERead l] gh gh Tb eq_refl eq_refl (og_tok (rl_org Rl))).
    + intros xs i x y Hx N Mg. exact (holds_grows G (M _) (rl_res Rl i Hx N Mg)).
  - intros q0 k0 I. exact (holds_grows G (M _) (Kp _ _ I)).
Qed.

(** a new reference in an object [c0] of its own, which nothing of the relation lies at *)
Lemma own_sim : forall g tr gh e s K c0 sig b p vb c gh1 j,
  books g tr -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K ->
  (forall u c1, alook (vm g) u = Some c1 -> c1 < c0) -> (forall ys, eret e = Some ys -> rslot g + length ys <= c0) ->
  (forall q0 k0, In (q0,k0) K -> exists c1, q0 = (vobj c1, []) /\ c1 < c0) -> c0 < nv g ->
  OriginGhost.new_tok sig [] (tx b) c OriginGhost.OW gh = (gh1, j) ->
  let ev := EAdopt (own_p c0) b p vb in
  (forall sl, Step g tr gh e s K (adopt g (own_p c0) b p vb) [ev] (OriginGhost.setl j sl gh1)) /\ 1 <= j <= OriginGhost.gn gh1 /\
  look (tmem (tr ++ [ev])) (own_p c0) = Some (mk (tr ++ [ev]) j) /\
  (wide (tr ++ [ev]) (length tr) = tw b /\ mk (tr ++ [ev]) j = length tr).
Proof.
  intros g tr gh e s K c0 sig b p vb c gh1 j Bk Cb Rl Kp Lv Lr Lk_ Ln Nt ev. pose proof (rl_tab Rl) as Tb. pose proof (rl_org Rl) as Og.
  assert (Gn : OriginGhost.gn gh1 = j /\ j = S (OriginGhost.gn gh) /\ same_ghost gh gh1 /\ OriginGhost.gc gh1 = OriginGhost.gc gh /\ OriginGhost.gco gh1 = OriginGhost.gco gh).
  { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. }
  destruct Gn as (Gn & Ej & Sg & Gc & Gco).
  assert (Tk : tok (tr ++ [ev]) (length tr) = true) by (unfold tok; rewrite nth_new; reflexivity).
  assert (Mj : mk (tr ++ [ev]) j = length tr).
  { rewrite Ej. unfold mk. cbn [pred]. rewrite mks_snoc, Tk, <- (tb_n Tb), app_nth2, Nat.sub_diag by lia. reflexivity. }
  assert (Img : alook (TraceSem.torig (books_of (tr ++ [ev]))) (length tr) = Some (OW (length tr))).
  { rewrite books_snoc. unfold ev. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
  assert (Tb1 : Tab (tr ++ [ev]) gh1).
  { refine (proj1 (tab_make ev Tb Nt eq_refl _ _ _ _ _)).
    - unfold excl. rewrite nth_new. reflexivity.
    - intros i [].
    - intros u I. unfold made, via, lc in I. rewrite nth_new in I. destruct I.
    - cbn beta. unfold image. rewrite Mj. reflexivity.
    - intros i Q. injection Q as <-. lia. }
  assert (Mem : forall q', look (tmem (tr ++ [ev])) q' = if pleqb (own_p c0) q' then Some (length tr) else look (tmem tr) q').
  { intro q'. unfold tmem. rewrite state_snoc. unfold ev. cbn [exec1 sm]. apply look_put. }
  assert (Ot1 : Otok (litid s) (tr ++ [ev]) gh1).
  { apply (otok_new ev Tb Nt (og_tok Og)). left. split; [lia|]. unfold image. rewrite Mj. exact Img. }
  split; [|split; [lia|split; [rewrite Mem, pleqb_refl, Mj; reflexivity|split; [unfold wide, excl, stor; rewrite nth_new; reflexivity|exact Mj]]]].
  intro sl. set (gh3 := OriginGhost.setl j sl gh1).
  assert (Tb3 : Tab (tr ++ [ev]) gh3) by (apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb1]).
  assert (G : Grows tr gh (tr ++ [ev]) gh3) by (apply grows_of; [exact Tb|change (OriginGhost.gn gh3) with (OriginGhost.gn gh1); lia]).
  assert (Mks : forall o' q', mlook (marks (books_of (tr ++ [ev]))) (oobj o', q') = mlook (marks (books_of tr)) (oobj o', q')).
  { intros o' q'. rewrite books_snoc. unfold ev. cbn [book marks]. destruct (tx b); [|reflexivity]. cbn [mlook].
    rewrite pleqb_neq; [reflexivity|]. intro Q. injection Q as Q _. unfold oobj, vobj in Q. lia. }
  assert (Kp3 : forall q' k', q' <> own_p c0 -> holds tr gh q' (Some k') -> holds (tr ++ [ev]) gh3 q' (Some k')).
  { intros q' k' Lc H. apply (holds_grows G); [|exact H]. rewrite Mem.
    destruct (pleqb (own_p c0) q') eqn:Q; [|reflexivity]. apply pleqb_eq in Q. congruence. }
  constructor.
  - exact (proj1 (books_adopt g _ _ _ _ _ Bk)).
  - exact (bc_emit [ev] Bk Cb).
  - exact (proj2 (books_adopt g _ _ _ _ _ Bk)).
  - constructor.
    + exact Tb3.
    + intros u y l0 Hu M. destruct (rl_var Rl _ Hu M) as (c1 & Vc & (k' & Q & H)). exists c1. split; [exact Vc|].
      change (OriginGhost.gv gh3) with (OriginGhost.gv gh1). rewrite (proj1 Sg), Q. apply Kp3; [|exists k'; split; [reflexivity|exact H]].
      discriminate.
    + intros o' ob' q' y l0 Ho' Al' Hq' M. destruct (rl_cell Rl _ _ Ho' Al' Hq' M) as (H & Im' & Rg').
      assert (Co : OriginGhost.corig gh3 o' q' = OriginGhost.corig gh o' q') by (unfold OriginGhost.corig; cbn [gh3 OriginGhost.setl OriginGhost.gco]; rewrite Gco; reflexivity).
      assert (Ct' : OriginGhost.ctok gh3 o' q' = OriginGhost.ctok gh o' q') by (unfold OriginGhost.ctok, OriginGhost.cells_of; cbn [gh3 OriginGhost.setl OriginGhost.gc]; rewrite Gc; reflexivity).
      rewrite Co, Ct'. split; [|split].
      * destruct H as (k' & Q & H). rewrite Q. apply Kp3; [|exists k'; split; [reflexivity|exact H]].
        intro E. injection E as E _. unfold oobj, vobj in E. lia.
      * rewrite (@image_app tr [ev] gh _ Tb Rg'), Mks. exact Im'.
      * intros i Q. specialize (Rg' i Q). change (OriginGhost.gn gh3) with (OriginGhost.gn gh1). lia.
    + apply (@origs_keep tr [ev] gh gh3 e e s s Tb); [change (OriginGhost.gn gh3) with (OriginGhost.gn gh1); lia|exact Og| | |reflexivity|apply le_n|auto].
      * pose proof (@otok_app (litid s) (tr ++ [ev]) [] gh1 gh3 Tb1 eq_refl eq_refl Ot1) as X. rewrite app_nil_r in X. exact X.
      * intros o' ob' q' y l0 Ho' Al' Hq' M. left. split; [|eauto]. unfold OriginGhost.corig. cbn [gh3 OriginGhost.setl OriginGhost.gco]. rewrite Gco. reflexivity.
    + intros ys i0 y l0 Hy Ny M. change (OriginGhost.gr gh3) with (OriginGhost.gr gh1). rewrite (proj1 (proj2 Sg)).
      destruct (rl_res Rl i0 Hy Ny M) as (k' & Q & H). rewrite Q. apply Kp3; [|exists k'; split; [reflexivity|exact H]].
      discriminate.
  - intros q' k' I. destruct (Lk_ _ _ I) as (c1 & -> & Lc). apply Kp3; [|exact (Kp _ _ I)].
    discriminate.
  - exact G.
  - exact Sg.
Qed.

(** an exclusive reference loaded by another origin than it was stored by: made anew in its cell *)
Lemma replace_sim : forall g tr gh e s K lc1 o q ob x l w ds c k b gh3 j,
  books g tr -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Olds g K ->
  alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some l ->
  evl (Trace.st tr (length tr)) lc1 = Some ((oobj o, q), ds) -> Some (path_orig (books_of tr) lc1) = image tr w -> osound (litid s) tr gh w ->
  1 <= k <= OriginGhost.gn gh -> look (tmem tr) (oobj o, q) = Some (mk tr k) -> tx b = true ->
  OriginGhost.replace_cell o q w c gh = (gh3, j) ->
  let p := des tr (mk tr k) in let ev := EAdopt (oobj o, q) b p lc1 in
  Step g tr gh e s K (adopt g (oobj o, q) b p lc1) [ev] gh3 /\ 1 <= j <= OriginGhost.gn gh3 /\ mk (tr ++ [ev]) j = length tr /\
  (forall q', look (tmem (tr ++ [ev])) q' = if pleqb (oobj o, q) q' then Some (length tr) else look (tmem tr) q').
Proof.
    intros g tr gh e s K lc1 o q ob x l w ds c k b ghx jx Bk Cb Rl Kp Aw Ho Al Hq Mx Ev Po Ws Rk Lk TX_ Rc p ev. pose proof (rl_tab Rl) as Tb. pose proof (rl_org Rl) as Og.
    unfold OriginGhost.replace_cell, OriginGhost.new_own in Rc.
    destruct (OriginGhost.new_tok (OriginGhost.alpha_w gh w) [] true c OriginGhost.OW gh) as [gh1 j] eqn:Nt.
    set (sl := Rule.V (Rule.nh (OriginGhost.alpha_w gh w)) (Nat.min (Rule.nd (OriginGhost.alpha_w gh w) + 1) 2)) in *.
    assert (Gn : OriginGhost.gn gh1 = j /\ j = S (OriginGhost.gn gh) /\ same_ghost gh gh1 /\ OriginGhost.gc gh1 = OriginGhost.gc gh /\ OriginGhost.gco gh1 = OriginGhost.gco gh /\
                 OriginGhost.torig_of gh1 (Some j) = OriginGhost.OW j).
    { unfold OriginGhost.new_tok in Nt. injection Nt as <- <-. repeat split. unfold OriginGhost.torig_of. cbn [OriginGhost.gt]. rewrite alook_aset_, Nat.eqb_refl. reflexivity. }
    destruct Gn as (Gn & Ej & Sg & Gc & Gco & Toj).
    assert (Make : forall tr0 ev0, Tab tr0 gh -> not_making ev0 = false -> made (tr0 ++ [ev0]) (length tr0) = [] ->
              excl (tr0 ++ [ev0]) (length tr0) = tx b -> alook (TraceSem.torig (books_of (tr0 ++ [ev0]))) (length tr0) = Some (OW (length tr0)) ->
              Tab (tr0 ++ [ev0]) gh1 /\ mk (tr0 ++ [ev0]) j = length tr0).
    { intros tr0 ev0 Tb0 Nm Vi Ex To.
      assert (M : mk (tr0 ++ [ev0]) j = length tr0).
      { rewrite Ej. unfold mk. cbn [pred]. rewrite mks_snoc.
        assert (Tk : tok (tr0 ++ [ev0]) (length tr0) = true).
        { unfold tok. rewrite nth_new. destruct ev0; try reflexivity; discriminate Nm. }
        rewrite Tk, <- (tb_n Tb0), app_nth2, Nat.sub_diag by lia. reflexivity. }
      assert (Img : image (tr0 ++ [ev0]) (OriginGhost.OW j) = Some (OW (length tr0))) by (unfold image; rewrite M; exact To).
      split; [|exact M]. refine (proj1 (tab_make ev0 Tb0 Nt Nm _ _ _ _ _)).
      - rewrite Ex. symmetry. exact TX_.
      - intros i [].
      - intros u I. rewrite Vi in I. destruct I.
      - rewrite To. exact Img.
      - intros i Q. injection Q as <-. lia. }
    assert (Gr : OriginGhost.gn gh <= OriginGhost.gn gh1) by lia.
    injection Rc as <- <-.
    set (gh3 := OriginGhost.setco o q w (OriginGhost.setc o q (Some j) (OriginGhost.setl j sl gh1))) in *.
    assert (Bk2 : books (adopt g (oobj o, q) b p lc1) (tr ++ [ev])) by exact (proj1 (books_adopt g _ _ _ _ _ Bk)).
    assert (Vi : made (tr ++ [ev]) (length tr) = []) by (unfold made, via, lc; rewrite nth_new; reflexivity).
    destruct (Make tr ev Tb eq_refl Vi) as [Tb1 Mj].
    { unfold excl. rewrite nth_new. reflexivity. }
    { rewrite books_snoc. unfold ev. cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
    assert (Tb3 : Tab (tr ++ [ev]) gh3) by (apply (tab_gkeep (g:=gh1)); [split; reflexivity|exact Tb1]).
    assert (Dn : des (tr ++ [ev]) (length tr) = p) by (rewrite des_new; unfold ev; cbn [exec1 dsm]; unfold upd; rewrite Nat.eqb_refl; reflexivity).
    assert (Ot1 : Otok (litid s) (tr ++ [ev]) gh1).
    { apply (otok_new ev Tb Nt (og_tok Og)). left. split; [lia|]. unfold image. rewrite Mj. rewrite books_snoc. unfold ev.
      cbn [book TraceSem.torig alook]. rewrite tn_books, Nat.eqb_refl. reflexivity. }
    assert (G : Grows tr gh (tr ++ [ev]) gh3) by (apply grows_of; [exact Tb|exact Gr]).
    assert (Mem : forall q', look (tmem (tr ++ [ev])) q' = if pleqb (oobj o, q) q' then Some (length tr) else look (tmem tr) q').
    { intro q'. unfold tmem. rewrite state_snoc. unfold ev. cbn [exec1 sm]. apply look_put. }
    assert (Mks : forall q', mlook (marks (books_of (tr ++ [ev]))) q' =
                             if pleqb (oobj o, q) q' then Some (path_orig (books_of tr) lc1) else mlook (marks (books_of tr)) q').
    { intro q'. rewrite books_snoc. unfold ev. cbn [book marks]. rewrite TX_. reflexivity. }
    assert (Cell : forall o' q', pleqb (oobj o, q) (oobj o', q') = Nat.eqb o o' && peq q q').
    { intros o' q'. unfold pleqb. cbn [fst snd]. change (peqb q q') with (peq q q'). f_equal.
      unfold oobj. destruct (Nat.eqb_spec o o') as [->|N]; [apply Nat.eqb_refl|apply Nat.eqb_neq; lia]. }
    assert (Kp3 : forall q' k', (exists c0, q' = (vobj c0, [])) -> holds tr gh q' (Some k') -> holds (tr ++ [ev]) gh3 q' (Some k')).
    { intros q' k' (c0 & ->) H. apply (holds_grows G); [|exact H]. rewrite Mem.
      destruct (pleqb (oobj o, q) (vobj c0, [])) eqn:Q; [|reflexivity]. apply pleqb_eq in Q. injection Q as Q _. unfold oobj, vobj in Q. lia. }
    assert (Ww3 : osound (litid s) (tr ++ [ev]) gh3 w) by exact (@osound_app _ tr [ev] gh gh3 w Tb Gr Ws).
    assert (Im3 : forall w0, (forall j0, w0 = OriginGhost.OW j0 -> 1 <= j0 <= OriginGhost.gn gh) -> image (tr ++ [ev]) w0 = image tr w0).
    { intros w0 H. exact (@image_app tr [ev] gh w0 Tb H). }
    assert (Rgw : forall j0, w = OriginGhost.OW j0 -> 1 <= j0 <= OriginGhost.gn gh).
    { intros j0 Q. rewrite Q in Ws. exact (proj1 Ws). }
    assert (Rl3 : Rel (tr ++ [ev]) (vm g) (rslot g) gh3 e s).
    { constructor.
      - exact Tb3.
      - intros u y l0 Hu M. destruct (rl_var Rl _ Hu M) as (c0 & Vc & H). exists c0. split; [exact Vc|].
        change (OriginGhost.gv gh3) with (OriginGhost.gv gh1). rewrite (proj1 Sg). destruct H as (k' & Q & H). rewrite Q. apply Kp3; [eauto|]. exists k'. split; [reflexivity|exact H].
      - intros o' ob' q' y l0 Ho' Al' Hq' M. destruct (rl_cell Rl _ _ Ho' Al' Hq' M) as (H & Im' & Rg').
        assert (Cr := OriginInvPlaces.corig_set (OriginGhost.setc o q (Some j) (OriginGhost.setl j sl gh1)) o q w o' q').
        fold gh3 in Cr. destruct (Nat.eqb o o' && peq q q') eqn:Same.
        + apply andb_prop in Same as [So Sq]. apply Nat.eqb_eq in So. apply OriginInvPlaces.peq_eq in Sq. subst o' q'. rewrite Cr.
          assert (Ctj : OriginGhost.ctok gh3 o q = Some j) by exact (OriginInvPlaces.ctok_setc_same (OriginGhost.setl j sl gh1) o q j).
          rewrite Ctj. split; [|split].
          * exists j. split; [reflexivity|]. split; [change (OriginGhost.gn gh3) with (OriginGhost.gn gh1); lia|].
            rewrite Mem, Cell, Nat.eqb_refl, OriginInvPlaces.peq_refl_. cbn [andb]. rewrite Mj. reflexivity.
          * rewrite Mks, Cell, Nat.eqb_refl, OriginInvPlaces.peq_refl_. cbn [andb]. rewrite (Im3 w Rgw). symmetry. exact Po.
          * intros i Q. rewrite Q in Ww3. exact (proj1 Ww3).
        + rewrite Cr.
          assert (Co : OriginGhost.corig (OriginGhost.setc o q (Some j) (OriginGhost.setl j sl gh1)) o' q' = OriginGhost.corig gh o' q')
            by (unfold OriginGhost.corig; cbn [OriginGhost.setc OriginGhost.setl OriginGhost.gco]; rewrite Gco; reflexivity).
          assert (Ct' : OriginGhost.ctok gh3 o' q' = OriginGhost.ctok gh o' q').
          { change (OriginGhost.ctok gh3 o' q') with (OriginGhost.ctok (OriginGhost.setc o q (Some j) (OriginGhost.setl j sl gh1)) o' q').
            rewrite OriginInvPlaces.ctok_setc_other.
            - unfold OriginGhost.ctok, OriginGhost.cells_of. cbn [OriginGhost.setl OriginGhost.gc]. rewrite Gc. reflexivity.
            - destruct (Nat.eq_dec o o') as [<-|N]; [right|left; exact N]. rewrite Nat.eqb_refl in Same. exact Same. }
          rewrite Co, Ct'. split; [|split].
          * apply (holds_grows G); [|exact H]. rewrite Mem, Cell, Same. reflexivity.
          * rewrite (Im3 _ Rg'), Mks, Cell, Same. exact Im'.
          * intros i Q. specialize (Rg' i Q). change (OriginGhost.gn gh3) with (OriginGhost.gn gh1). lia.
      - apply (@origs_keep tr [ev] gh gh3 e e s s Tb Gr Og).
        + pose proof (@otok_app (litid s) (tr ++ [ev]) [] gh1 gh3 Tb1 eq_refl eq_refl Ot1) as X. rewrite app_nil_r in X. exact X.
        + intros o' ob' q' y l0 Ho' Al' Hq' M. assert (Cr := OriginInvPlaces.corig_set (OriginGhost.setc o q (Some j) (OriginGhost.setl j sl gh1)) o q w o' q').
          fold gh3 in Cr. destruct (Nat.eqb o o' && peq q q') eqn:Same.
          * right. rewrite Cr. exact Ww3.
          * left. split; [|eauto]. rewrite Cr. unfold OriginGhost.corig. cbn [OriginGhost.setc OriginGhost.setl OriginGhost.gco]. rewrite Gco. reflexivity.
        + reflexivity.
        + apply le_n.
        + auto.
      - intros ys i0 y l0 Hy Ny M. change (OriginGhost.gr gh3) with (OriginGhost.gr gh1). rewrite (proj1 (proj2 Sg)).
        destruct (rl_res Rl i0 Hy Ny M) as (k' & Q & H). rewrite Q. apply Kp3; [eauto|]. exists k'. split; [reflexivity|exact H]. }
    split; [constructor; [exact Bk2|exact (bc_emit [ev] Bk Cb)|exact (proj2 (books_adopt g _ _ _ _ _ Bk))|exact Rl3| |exact G|exact Sg]|].
    { intros q' k' I. destruct (Aw _ _ I) as (c0 & -> & _). apply Kp3; [eauto|exact (Kp _ _ I)]. }
    split; [change (OriginGhost.gn gh3) with (OriginGhost.gn gh1); lia|]. split; [exact Mj|exact Mem].
Qed.

(** the load: the cell ([o],[q]) holds a managed reference; [lc1] reaches it, by the origin [w], through [via_] *)
Theorem load_sim : forall g tr gh e s K lc1 o q ob x l w via_ ds c g2 lc2 gh2 t vis_,
  books g tr -> Bc g tr -> Rel tr (vm g) (rslot g) gh e s -> Kept tr gh K -> Low g e -> Olds g K ->
  alook (objt s) o = Some ob -> alive ob = true -> plook (cells ob) q = Some x -> OriginGhost.managedv x = Some l ->
  evl (Trace.st tr (length tr)) lc1 = Some ((oobj o, q), ds) ->
  Some (path_orig (books_of tr) lc1) = image tr w ->
  osound (litid s) tr gh w \/ (image tr w = Some (TraceSem.ON (oobj (litid s))) /\ o = litid s) ->
  (o = litid s -> forall u, look (tmem tr) (oobj o, q) = Some u -> excl tr u = false) -> within tr gh via_ lc1 ds ->
  tload g lc1 = (g2, lc2) -> OriginGhost.load_cell gh w (OriginGhost.passed vis_ o q) o q c = (gh2, t) ->
  (forall o' q', In (oobj o', q') (drl (Trace.st tr (length tr)) lc1) <-> In (o', q') vis_) ->
  exists tr' j q2 ds2, Step g tr gh e s K g2 tr' gh2 /\ t = Some j /\ 1 <= j <= OriginGhost.gn gh2 /\
    evl (Trace.st (tr ++ tr') (length (tr ++ tr'))) lc2 = Some (q2, ds2) /\ look (tmem (tr ++ tr')) q2 = Some (mk (tr ++ tr') j) /\
    within (tr ++ tr') gh2 (via_ ++ [j]) lc2 ds2 /\
    (q2 = (oobj o, q) \/ exists c0, q2 = own_p c0 /\ nv g <= c0 /\ c0 < nv g2) /\
    (forall y, look (tmem tr) (oobj o, q) = Some y -> wide (tr ++ tr') (mk (tr ++ tr') j) = wide tr y) /\
    ((lc2 = lc1 /\ q2 = (oobj o, q) /\ OriginGhost.vis_on gh w vis_ o q = (o, q) :: vis_ /\
        drl (Trace.st (tr ++ tr') (length (tr ++ tr'))) lc1 = drl (Trace.st tr (length tr)) lc1)
     \/ ((exists c0, lc2 = own_l c0) /\ OriginGhost.vis_on gh w vis_ o q = [])).
Proof.
  intros g tr gh e s K lc1 o q ob x l w via_ ds c g2 lc2 gh2 t vis_ Bk Cb Rl Kp Lw Aw Ho Al Hq Mx Ev Po Ww Nx [[Vr Vd] Vb] Tl Ld Hv.
  pose proof (rl_tab Rl) as Tb. destruct (rl_cell Rl _ _ Ho Al Hq Mx) as ((k & Ct & Rk & Lk) & Im & Rg).
  pose proof (rl_org Rl) as Og. pose proof (og_cell Og _ _ Ho Al Hq Mx) as Sc_.
  unfold tload in Tl. unfold OriginGhost.load_cell in Ld. unfold OriginGhost.vis_on. rewrite Ct in Ld |- *.
  destruct Bk as (Ee & Es & En). rewrite Es, Ev in Tl. unfold tmem in Lk. rewrite Lk in Tl.
  assert (Bk : books g tr) by (repeat split; assumption).
  rewrite (bc_path lc1 Bk Cb), (proj2 Cb), <- Im in Tl.
  assert (Test : (match image tr (OriginGhost.corig gh o q) with Some m => orig_eqb m (path_orig (books_of tr) lc1) | None => false end)
                 = OriginGhost.orig_eqb (OriginGhost.corig gh o q) w).
  { destruct (OriginGhost.orig_eqb (OriginGhost.corig gh o q) w) eqn:Q.
    - apply OriginInvPlaces.orig_eqb_eq in Q. rewrite Q, <- Po. apply orig_refl.
    - destruct (image tr (OriginGhost.corig gh o q)) as [m|] eqn:I; [|reflexivity]. destruct (orig_eqb m (path_orig (books_of tr) lc1)) eqn:R; [|reflexivity].
      apply orig_eq in R. subst m. rewrite Po in I.
      assert (Ww' : osound (litid s) tr gh w \/ image tr w = Some (TraceSem.ON (oobj (litid s)))) by (destruct Ww as [W|[W _]]; auto).
      apply (@image_inj _ _ _ _ _ Tb Sc_ Ww') in I. rewrite I in Q.
      rewrite ogh_refl in Q. discriminate Q. }
  rewrite Test in Tl. destruct (OriginGhost.orig_eqb (OriginGhost.corig gh o q) w) eqn:Eq.
  - (* as it is *)
    injection Tl as <- <-. injection Ld as <- <-.
    exists [], k, (oobj o, q), ds. rewrite !app_nil_r. split; [apply step_refl; assumption|]. split; [reflexivity|]. split; [exact Rk|].
    split; [exact Ev|]. split; [exact Lk|]. split; [|split; [left; reflexivity|split; [|left; repeat split; reflexivity]]].
    + split; [split; [intros j I; apply in_app_iff in I as [I|[<-|[]]]; [exact (Vr j I)|exact Rk]|]|].
      * intros u I. destruct (Vd u I) as (j & J & Q). exists j. split; [apply in_app_iff; left; exact J|exact Q].
      * intros n u I. destruct (Vb n u I) as (j & J & Q). exists j. split; [apply in_app_iff; left; exact J|exact Q].
    + intros y Ly. assert (y = mk tr k) by (unfold tmem in Ly; congruence). subst y. reflexivity.
  - (* vouched: a new token *)
    destruct (tb_tok Tb Rk) as (T & Lt & Ent).
    rewrite Lt in Ld |- *.
    destruct (cell_token_tribe g Tb Rk Ee) as (b & Bt & Xb). rewrite Bt in Tl.
    assert (Xt : tx b = OriginGhost.tx T) by (rewrite (e_x Ent); exact Xb).
    assert (Ds : dsm (Trace.st tr (length tr)) (mk tr k) = des tr (mk tr k)) by (apply dsm_des; exact (proj1 (mem_tok _ _ _ _ Lk))).
    rewrite Ds in Tl.
    set (p := des tr (mk tr k)) in *. rewrite <- Xt in Ld |- *.
    assert (Bk_ : existsb (pleqb (oobj o, q)) (drl (Trace.st tr (length tr)) lc1) = OriginGhost.passed vis_ o q).
    { apply eq_true_iff_eq. unfold OriginGhost.passed. rewrite !existsb_exists. split.
      - intros (z & Iz & Q). apply pleqb_eq in Q. subst z. exists (o, q). split; [apply Hv; exact Iz|]. cbn [fst snd]. rewrite Nat.eqb_refl. apply OriginInvPlaces.peq_refl_.
      - intros ([o9 q9] & Iz & Q). cbn [fst snd] in Q. apply andb_prop in Q as [Q1 Q2]. apply Nat.eqb_eq in Q1. apply OriginInvPlaces.peq_eq in Q2. subst o9 q9.
        exists (oobj o, q). split; [apply Hv; exact Iz|apply pleqb_refl]. }
    rewrite <- Bk_ in Ld |- *. set (bk := existsb (pleqb (oobj o, q)) (drl (Trace.st tr (length tr)) lc1)) in *.
    assert (Stor : forall y, look (tmem tr) (oobj o, q) = Some y -> tw b = wide tr y).
    { intros y Ly. assert (y = mk tr k) by (unfold tmem in Ly; congruence). subst y.
      destruct (@mk_in tr k) as [_ Tk_]; [rewrite (tb_n Tb); exact Rk|]. destruct (tok_tribe _ _ Tk_) as (b' & Bt' & X' & S').
      specialize (Bt' g Ee). rewrite Bt in Bt'. subst b'. unfold wide, tw. rewrite X', S'. reflexivity. }
    destruct (tx b && negb bk) eqn:Br.
    + (* a `$` of a cell that the way did not pass: made anew in its cell *)
      apply andb_prop in Br as [TX_ Nb]. apply negb_true_iff in Nb. rewrite TX_, Nb in Ld. cbn [andb negb] in Ld.
      destruct (OriginGhost.replace_cell o q w c gh) as [gh3 j] eqn:Rc.
      assert (Ws : osound (litid s) tr gh w).
      { destruct Ww as [W|[_ Qo]]; [exact W|]. exfalso. pose proof (Nx Qo _ Lk) as Ne.
        assert (X : excl tr (mk tr k) = true) by (rewrite <- Xb; exact TX_). rewrite X in Ne. discriminate Ne. }
      destruct (@replace_sim g tr gh e s K lc1 o q ob x l w ds c k b gh3 j Bk Cb Rl Kp Aw Ho Al Hq Mx Ev Po Ws Rk Lk TX_ Rc) as (Se & Rj & Mj & Mem).
      injection Tl as <- <-. injection Ld as <- <-. fold p in Se, Mj, Mem.
      set (ev := EAdopt (oobj o, q) b p lc1) in *. pose proof (st_grows Se) as G.
      destruct (@retoken_derefs tr (oobj o, q) (mk tr k) b lc1 lc1 (oobj o, q) ds Lk Ev) as (ds' & Ev' & Sub). fold p in Ev'. fold ev in Ev'.
      exists [ev], j, (oobj o, q), ds'. split; [exact Se|]. split; [reflexivity|]. split; [exact Rj|]. split; [exact Ev'|]. split.
      { rewrite Mem, pleqb_refl, Mj. reflexivity. }
      split; [split; [split|]|split; [left; reflexivity|]].
      { intros i I. pose proof (proj1 G). apply in_app_iff in I as [I|[<-|[]]]; [specialize (Vr i I); lia|lia]. }
      { intros u I. destruct (Sub u I) as [I0| ->].
        - destruct (Vd u I0) as (i & J & Q). exists i. split; [apply in_app_iff; left; exact J|].
          rewrite (proj2 G i (Vr i J)). exact Q.
        - exists j. split; [apply in_app_iff; right; left; reflexivity|]. symmetry. exact Mj. }
      { intros n u I. destruct (on_own lc1) eqn:Oo; [|rewrite before_off in I by exact Oo; destruct I].
        assert (Od : Nat.odd (fst lc1) = true) by (unfold on_own in Oo; apply andb_prop in Oo as [Oo _]; exact Oo).
        assert (Same_ : look (sm (Trace.st (tr ++ [ev]) (length (tr ++ [ev])))) (fst lc1, [0]) = look (sm (Trace.st (tr ++ [ev]) (length tr))) (fst lc1, [0])).
        { replace (Trace.st (tr ++ [ev]) (length tr)) with (Trace.st tr (length tr)) by (symmetry; apply SimInv.st_app, le_n). fold (tmem (tr ++ [ev])) (tmem tr). rewrite Mem, pleqb_neq; [reflexivity|]. intro Q. apply (f_equal fst) in Q.
          cbn [fst] in Q. rewrite <- Q in Od. unfold oobj in Od. rewrite Nat.odd_mul in Od. discriminate Od. }
        rewrite (@before_at _ n lc1 _ _ Same_), before_app in I by apply le_n.
        destruct (Vb n u I) as (i & J & Q). exists i. split; [apply in_app_iff; left; exact J|]. rewrite (proj2 G i (Vr i J)). exact Q. }
      split.
      { intros y Ly. rewrite Mj. unfold wide, excl, stor at 1. rewrite nth_new. exact (Stor y Ly). }
      left. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      assert (NI : ~ In (oobj o, q) (drl (Trace.st tr (length tr)) lc1)).
      { intro I9. unfold bk in Nb. rewrite (proj2 (existsb_exists _ _)) in Nb; [discriminate Nb|]. exists (oobj o, q). split; [exact I9|apply pleqb_refl]. }
      destruct (@VouchedEvents.vch_ext (Trace.st tr (length tr)) (Trace.st (tr ++ [ev]) (length (tr ++ [ev]))) [] [] [] [] (fun u => u < length tr) (snd lc1) (fst lc1, []) [] _ ds Ev)
        as (_ & Dq & _).
      { intros u I9. assert (J : In u (derefs_l (Trace.st tr (length tr)) lc1)) by (unfold derefs_l; rewrite Ev; exact I9).
        destruct (TypedTrace.derefs_toks _ _ _ J) as [q9 L9]. exact (proj1 (tok_in_mem _ _ _ L9)). }
      { intros u Lu. split; [reflexivity|]. rewrite state_snoc. unfold ev. cbn [exec1 dsm]. unfold upd. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity. }
      { intros r9 I9. split; [|reflexivity]. fold (tmem (tr ++ [ev])) (tmem tr). rewrite Mem, pleqb_neq; [reflexivity|]. intros <-. exact (NI I9). }
      exact Dq.
    + (* the statement goes on from an object of its own *)
      set (gh0 := if tx b then fst (OriginGhost.replace_cell o q w c gh) else gh) in *.
      destruct (gfresh g) as [cc g1] eqn:F. unfold gfresh in F. injection F as <- <-.
      set (g1 := TraceSem.mkG (evs g) (vm g) (vstack g) (S (nv g)) (rslot g) (bks g)) in *.
      injection Tl as <- <-.
      set (cut := cut_evs lc1 (oobj o, q) b p) in *. set (vb := if tx b then own_l (nv g) else lc1) in *.
      assert (Vars : forall q0 k0, In (q0,k0) K -> exists c0, q0 = (vobj c0, [])) by (intros q0 k0 I; destruct (Aw _ _ I) as (c0 & Q & _); eauto).
      assert (Sc : Step g tr gh e s K (emit g1 cut) cut gh0).
      { destruct (rel_read lc1 Rl Kp Vars) as (Rr & Kr & Gr).
        assert (Sr : Step g tr gh e s K (emit g1 [ERead lc1]) [ERead lc1] gh).
        { constructor; [apply books_emit; exact Bk|apply bc_emit; [exact Bk|exact Cb]|repeat split; cbn; auto|exact Rr|exact Kr|exact Gr|repeat split]. }
        unfold gh0, cut, cut_evs. destruct (tx b) eqn:TX_; [|exact Sr].
        assert (Ws : osound (litid s) tr gh w).
        { destruct Ww as [W|[_ Qo]]; [exact W|]. exfalso. pose proof (Nx Qo _ Lk) as Ne.
          assert (X : excl tr (mk tr k) = true) by (rewrite <- Xb; reflexivity). rewrite X in Ne. discriminate Ne. }
        assert (Lt_ : mk tr k < length tr) by exact (proj1 (mem_tok _ _ _ _ Lk)).
        assert (Ds1 : des (tr ++ [ERead lc1]) (mk (tr ++ [ERead lc1]) k) = p) by (rewrite (proj2 Gr k Rk); exact (@des_old tr [ERead lc1] _ Lt_)).
        destruct (OriginGhost.replace_cell o q w c gh) as [gh3 j3] eqn:Rc. cbn [fst].
        destruct (@replace_sim (emit g1 [ERead lc1]) (tr ++ [ERead lc1]) gh e s K lc1 o q ob x l w ds c k b gh3 j3
                    (st_books Sr) (st_bc Sr) Rr Kr ltac:(intros q0 k0 I; destruct (Aw _ _ I) as (c0 & Q & L); exists c0; split; [exact Q|cbn; lia])
                    Ho Al Hq Mx) as (Se & _); try eassumption.
        - rewrite state_snoc. exact Ev.
        - rewrite books_snoc. cbn [book]. rewrite (@image_app tr [ERead lc1] gh w Tb); [exact Po|]. intros j0 Q. rewrite Q in Ws. exact (proj1 Ws).
        - exact (@osound_app _ tr [ERead lc1] gh gh w Tb (le_n _) Ws).
        - rewrite (proj2 Gr k Rk). unfold tmem. rewrite state_snoc. exact Lk.
        - rewrite Ds1 in Se. exact (step_trans Sr Se). }
      assert (Nt0 : exists g9 j9, OriginGhost.new_own w (tx b) c gh0 = (g9, j9) /\ (g9, Some j9) = (gh2, t)).
      { unfold gh0. destruct (tx b) eqn:TX_.
        - cbn [andb] in Br. apply negb_false_iff in Br. rewrite Br in Ld. destruct (OriginGhost.replace_cell o q w c gh) as [gh3 j3]. cbn [fst].
          destruct (OriginGhost.new_own w true c gh3) as [g9 j9]. exists g9, j9. split; [reflexivity|exact Ld].
        - destruct (OriginGhost.new_own w false c gh) as [g9 j9]. exists g9, j9. split; [reflexivity|exact Ld]. }
      clear Ld. destruct Nt0 as (g9 & j & Nt & Ld). unfold OriginGhost.new_own in Nt.
      destruct (OriginGhost.new_tok (OriginGhost.alpha_w gh0 w) [] (tx b) c OriginGhost.OW gh0) as [gh1 j_] eqn:Nt_.
      injection Nt as <- ->. injection Ld as <- <-. rename Nt_ into Nt.
      assert (Lw1 : forall u c0, alook (vm (emit g1 cut)) u = Some c0 -> c0 < nv g) by exact (proj1 Lw).
      assert (Lr1 : forall ys, eret e = Some ys -> rslot (emit g1 cut) + length ys <= nv g) by exact (proj2 (proj2 Lw)).
      assert (Aw1 : forall q0 k0, In (q0,k0) K -> exists c0, q0 = (vobj c0, []) /\ c0 < nv g) by exact Aw.
      destruct (@own_sim (emit g1 cut) (tr ++ cut) gh0 e s K (nv g) (OriginGhost.alpha_w gh0 w) b p vb c gh1 j
                  (st_books Sc) (st_bc Sc) (st_rel Sc) (st_kept Sc) Lw1 Lr1 Aw1 ltac:(cbn; lia) Nt) as (Se & Rj & Lj & Sj).
      set (ev := EAdopt (own_p (nv g)) b p vb) in *.
      match goal with |- context [OriginGhost.setl j ?a gh1] => set (gh3 := OriginGhost.setl j a gh1) in *; specialize (Se a) end. fold gh3 in Se.
      pose proof (step_trans Sc Se) as St.
      exists (cut ++ [ev]), j, (own_p (nv g)), []. split; [exact St|]. split; [reflexivity|]. split; [exact Rj|].
      split; [reflexivity|]. rewrite !app_assoc. split; [exact Lj|]. split.
      { split; [split; [|intros u []]|].
        2:{ intros [|n] u I; [destruct I|]. cbn [before] in I. change (on_own (own_l (nv g))) with (Nat.odd (vobj (nv g)) && true) in I. rewrite <- Nat.negb_even, vobj_odd in I. cbn [negb andb own_l fst] in I.
            pose proof Lj as Lk_. unfold tmem, own_p in Lk_. rewrite Lk_, (proj2 Sj) in I. unfold excl in I. rewrite nth_new in I. unfold ev at 1 in I. cbn iota in I.
            unfold cut, cut_evs in I. destruct (tx b) eqn:TX_; [|destruct I].
            rewrite length_app in I. cbn [length] in I. replace (length tr + 2 - 2) with (length tr) in I by lia.
            rewrite <- app_assoc in I. rewrite nth_error_app2 in I by lia. rewrite Nat.sub_diag in I. cbn [app nth_error] in I.
            rewrite SimInv.st_app in I by lia. rewrite before_app in I by lia.
            assert (Ups : forall i, In i via_ -> u = mk tr i -> exists j9, In j9 (via_ ++ [j]) /\ u = mk ((tr ++ cut) ++ [ev]) j9).
            { intros i J Q. exists i. split; [apply in_app_iff; left; exact J|]. pose proof (proj2 (st_grows St) i (Vr i J)) as Z.
              rewrite app_assoc in Z. rewrite Z. exact Q. }
            apply in_app_iff in I as [I|I].
            - unfold derefs_l in I. rewrite Ev in I. destruct (Vd u I) as (i & J & Q). exact (Ups i J Q).
            - destruct (Vb n u I) as (i & J & Q). exact (Ups i J Q). }
        intros i I. pose proof (st_grows Sc) as [G0 _]. apply in_app_iff in I as [I|[<-|[]]]; [specialize (Vr i I); pose proof (st_grows Se) as [G1 _]; lia|exact Rj]. }
      split; [right; exists (nv g); split; [reflexivity|split; [apply le_n|cbn; lia]]|]. split.
      { intros y Ly. rewrite (proj2 Sj), (proj1 Sj). exact (Stor y Ly). }
      right. split; [eauto|reflexivity].
Qed.

(* ====================== the way ====================== *)
Lemma low_same : forall g g' e, same_frame g g' -> Low g e -> Low g' e.
Proof. intros g g' e (V & _ & R & L) (A & B & C). split; [intros u c H; rewrite V in H; specialize (A u c H); lia|]. rewrite R. split; [lia|]. intros ys Q. specialize (C ys Q). lia. Qed.

Theorem way_sim : forall e pl g sg r s1 tr gh K H,
  res_old e pl sg = (Some r, s1) -> books g tr -> Bc g tr -> Good tr -> Rep tr H -> unused g H -> vars_held e g H -> cells_held sg H ->
  Rel tr (vm g) (rslot g) gh e sg -> Kept tr gh K -> Low g e -> Olds g K -> lit_noX sg ->
  exists g' lc0 orig tr' ds gh' wo via_,
    tres e g pl sg = (g', lc0, Some (fst (fst r), orig), sg) /\ OriginGhost.way gh e pl sg = (gh', wo, via_) /\
    Step g tr gh e sg K g' tr' gh' /\ Good (tr ++ tr') /\ Rep (tr ++ tr') H /\
    evl (Trace.st (tr ++ tr') (length (tr ++ tr'))) lc0 = Some (eloc (fst (fst r)), ds) /\
    (forall o' q', In (oobj o', q') (drl (Trace.st (tr ++ tr') (length (tr ++ tr'))) lc0) <-> In (o', q') (snd via_)) /\
    within (tr ++ tr') gh' (fst via_) lc0 ds /\ Some (path_orig (books_of (tr ++ tr')) lc0) = image (tr ++ tr') wo /\
    (* the origin of the way is sound; else it is a literal's: the way ends in the literals' object, and the last reference read permits no store *)
    (osound (litid sg) (tr ++ tr') gh' wo \/
       (image (tr ++ tr') wo = Some (TraceSem.ON (oobj (litid sg))) /\ fst (fst (fst r)) = litid sg /\
        exists u ds0, ds = u :: ds0 /\ wide (tr ++ tr') u = false)) /\
    (forall j, wo = OriginGhost.OW j -> 1 <= j <= OriginGhost.gn gh').
Proof.
  intros e pl. induction pl as [o p|v p|c IH p]; intros g sg r s1 tr gh K H Hr Bk Cb Gd Rp Un HV HC Rl Kp Lw Aw Lx;
    destruct (place_ok e _ g sg r s1 tr H Hr Bk Gd Rp Un HV HC) as (gp & lcp & origp & trp & Tp & Bp & Sp & Gp & Rpp & [dsp Ep] & _).
  - (* by name *)
    assert (T0 : trp = [] /\ gp = g /\ lcp = (oobj (if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid sg) then stid o else 0), fields p)).
    { cbn [tres] in Tp. injection Tp as <- <- _. split; [|split; reflexivity].
      destruct Bp as (E & _), Bk as (E0 & _). rewrite E0 in E. apply (f_equal (@length event)) in E. rewrite length_app in E.
      destruct trp; [reflexivity|cbn in E; lia]. }
    destruct T0 as (-> & -> & ->). rewrite app_nil_r in *.
    set (i := if in_force e o then match alook (eo e) o with Some i => i | None => 0 end else if isstatn o && Nat.ltb (stid o) (litid sg) then stid o else 0) in *.
    assert (Ev : evl (Trace.st tr (length tr)) (oobj i, fields p) = Some (papp (oobj i, []) p, [])) by (unfold evl, fields; apply eval_F).
    assert (dsp = []) by congruence. subst dsp.
    exists g, (oobj i, fields p), origp, [], [], gh, (OriginGhost.ON i), ([],[]). rewrite app_nil_r.
    split; [exact Tp|]. split; [reflexivity|]. split; [apply step_refl; assumption|]. split; [exact Gp|]. split; [exact Rpp|]. split; [exact Ep|].
    split; [intros o' q'; unfold fields; rewrite drl_names by (apply names_F); split; intros []|].
    split; [apply within_off; [unfold on_own, oobj; cbn [fst snd]; rewrite Nat.odd_mul; reflexivity|split; [intros j []|intros u []]]|]. split; [unfold path_orig; rewrite tst_books, Ev; reflexivity|].
    assert (NL : i <> litid sg).
    { cbn [res_old] in Hr. unfold i. destruct (in_force e o).
      - destruct (alook (eo e) o) as [oid|] eqn:Eo; [|discriminate Hr]. pose proof (og_eo (rl_org Rl) _ _ (alook_some_in _ _ _ Eo)). lia.
      - destruct (isstatn o); [|discriminate Hr]. unfold mbind, mget in Hr. destruct (Nat.ltb_spec (stid o) (litid sg)); [cbn [andb]; lia|discriminate Hr]. }
    assert (Fi : fst (fst (fst r)) = i).
    { cbn [res_old] in Hr. unfold i. destruct (in_force e o).
      - destruct (alook (eo e) o); [|discriminate Hr]. unfold mret in Hr. injection Hr as <- _. reflexivity.
      - destruct (isstatn o); [|discriminate Hr]. unfold mbind, mget in Hr. destruct (Nat.ltb (stid o) (litid sg)); [|discriminate Hr].
        unfold mret in Hr. injection Hr as <- _. reflexivity. }
    split; [left; exact NL|intros j Q; discriminate Q].
  - (* through a variable *)
    pose proof Hr as Hr0. cbn [res_old] in Hr0. unfold mbind in Hr0. destruct (rd e v false sg) as [[[x e1]|] s2] eqn:R; [|discriminate Hr0].
    destruct (rd_spec _ _ _ _ _ _ R) as (Ex & _ & _). cbn [fst] in Hr0. destruct (thru_spec _ _ _ _ _ Hr0) as (k & oid & p0 & lam & f & Qx & NK & Lc & _).
    assert (Mx : OriginGhost.managedv x = Some (oid, p0)) by (rewrite Qx; destruct k; try reflexivity; congruence).
    destruct (rl_var Rl _ Ex Mx) as (c & Vc & (j & Gj & Rj & Lj)).
    assert (Vg : vc g v = c) by (unfold vc; rewrite Vc; reflexivity).
    assert (T0 : trp = [] /\ gp = g /\ lcp = (vobj c, Dr :: fields p)).
    { pose proof Tp as T. cbn [tres] in T. rewrite Ex, Qx, Vg in T.
      assert (gp = g /\ lcp = (vobj c, Dr :: fields p)) as [-> ->]. { destruct k; try congruence; injection T as <- <- _; split; reflexivity. }
      split; [|split; reflexivity]. destruct Bp as (E & _), Bk as (E0 & _). rewrite E0 in E. apply (f_equal (@length event)) in E. rewrite length_app in E.
      destruct trp; [reflexivity|cbn in E; lia]. }
    destruct T0 as (-> & -> & ->). rewrite app_nil_r in *.
    assert (Ev0 : evl (Trace.st tr (length tr)) (vobj c, []) = Some ((vobj c, []), [])) by reflexivity.
    pose proof (@evl_deref _ _ _ _ _ p Ev0 Lj) as Ev. cbn [fst snd app] in Ev.
    assert (dsp = [mk tr j]) by congruence. subst dsp.
    pose proof (orig_tok (rl_tab Rl) Rj) as Io. pose proof (sound_tok (rl_tab Rl) (og_tok (rl_org Rl)) Rj) as Wo.
    assert (InQ : inL (litid sg) tr (mk tr j) -> fst (fst (fst r)) = litid sg).
    { assert (Q : papp (des tr (mk tr j)) p = eloc (fst (fst r))) by congruence.
      apply (f_equal fst) in Q. cbn [papp fst eloc] in Q. unfold inL. rewrite Q. unfold oobj. lia. }
    exists g, (vobj c, Dr :: fields p), origp, [], [mk tr j], gh, (OriginGhost.torig_of gh (Some j)), ([j],[]). rewrite app_nil_r.
    split; [exact Tp|]. split.
    { cbn [OriginGhost.way]. rewrite Gj. reflexivity. }
    split; [apply step_refl; assumption|]. split; [exact Gp|]. split; [exact Rpp|]. split; [exact Ep|]. split.
    { intros o' q'. pose proof (drl_deref _ _ p Ev0 Lj) as Dq. cbn [fst snd app] in Dq. rewrite Dq, drl_names by reflexivity. split; [intros [Q|[]]; injection Q as Q _; unfold oobj, vobj in Q; lia|intros []]. }
    split.
    + apply within_off; [apply on_own_dr|]. split; [intros i [<-|[]]; exact Rj|]. intros u [<-|[]]. exists j. split; [left; reflexivity|reflexivity].
    + split; [|split].
      * rewrite Io. unfold path_orig. rewrite tst_books, Ev.
        pose proof (torig_tok tr (mk tr j) (proj2 (mem_tok _ _ _ _ Lj))) as N. destruct (alook (TraceSem.torig (books_of tr)) (mk tr j)); [reflexivity|congruence].
      * destruct Wo as [Wo|(Im & Il & St)]; [left; exact Wo|right]. split; [exact Im|]. split; [exact (InQ Il)|]. eauto.
      * exact (orig_range (rl_tab Rl) Rj).
  - (* through a cell *)
    pose proof Hr as Hr0. cbn [res_old] in Hr0. unfold mbind in Hr0. destruct (res_old e c sg) as [[le|] s2] eqn:E; [|discriminate Hr0].
    pose proof (res_old_mem _ _ _ _ _ E) as M. destruct M as (Mo & _).
    unfold getobj in Hr0. destruct (alook (objt s2) (fst (fst (fst le)))) as [ob|] eqn:Ob; [|discriminate Hr0].
    destruct (alive ob) eqn:Al; cbn [negb] in Hr0; [|unfold deadderef in Hr0; discriminate Hr0].
    destruct (plook (cells ob) (snd (fst (fst le)))) as [[|k l lam f]|] eqn:Pl; try (unfold mabort in Hr0; discriminate Hr0).
    unfold mbind, tick, add_use, mmod, mret in Hr0. cbv beta iota in Hr0.
    match type of Hr0 with context [thru ?q p ?st_] => destruct (thru q p st_) as [[r0|] s3] eqn:T; [|discriminate Hr0] end.
    destruct (thru_spec _ _ _ _ _ T) as (k' & oid & p0 & lam' & f' & Q & NK & Lc & _). injection Q as Qk Ql Qm Qf. subst k' l lam' f'.
    injection Hr0 as <- _. cbn [fst] in *. rewrite Lc in *.
    set (o1 := fst (fst (fst le))) in *. set (q1 := snd (fst (fst le))) in *.
    set (x := VRef k (oid, p0) lam f) in *.
    assert (Ob' : alook (objt sg) o1 = Some ob) by (rewrite <- Mo; exact Ob).
    assert (Mx : OriginGhost.managedv x = Some (oid, p0)) by (unfold x; destruct k; try reflexivity; congruence).
    destruct (IH g sg le s2 tr gh K H E Bk Cb Gd Rp Un HV HC Rl Kp Lw Aw Lx)
      as (g1 & lc1 & orig1 & tr1 & ds1 & gh1 & w1 & via1 & T1 & W1 & S1 & G1 & R1 & E1 & Vi1 & In1 & Po1 & Wo1n & _).
    assert (Cv : cellv sg (fst (fst le)) = Some x).
    { unfold cellv. fold o1 q1. rewrite Ob', Al. exact Pl. }
    destruct (tload g1 lc1) as [g2 lc2] eqn:Tl.
    destruct (OriginGhost.load_cell gh1 w1 (OriginGhost.passed (snd via1) o1 q1) o1 q1 (clk sg)) as [gh2 t] eqn:Ld.
    pose proof (st_same S1) as Sf1. pose proof Sf1 as (V1 & _ & Rs1 & _).
    assert (Rl1 : Rel (tr ++ tr1) (vm g1) (rslot g1) gh1 e sg) by (rewrite V1, Rs1; exact (st_rel S1)).
    assert (E1' : evl (Trace.st (tr ++ tr1) (length (tr ++ tr1))) lc1 = Some ((oobj o1, q1), ds1)) by exact E1.
    assert (Wo1 : osound (litid sg) (tr ++ tr1) gh1 w1 \/ (image (tr ++ tr1) w1 = Some (TraceSem.ON (oobj (litid sg))) /\ o1 = litid sg)).
    { destruct Wo1n as [W|(Im & Qo & _)]; [left; exact W|right; split; [exact Im|exact Qo]]. }
    assert (Nx1 : o1 = litid sg -> forall u, look (tmem (tr ++ tr1)) (oobj o1, q1) = Some u -> excl (tr ++ tr1) u = false).
    { intros Qo u Lu.
      assert (I : In (eloc (fst (fst le)), x) H) by exact (HC _ _ Cv).
      destruct (val_at _ _ _ _ _ _ (R1 _ I) NK) as (t0 & Lt0 & _ & Tr0 & _).
      change (mem_of (tr ++ tr1)) with (tmem (tr ++ tr1)) in Lt0. change (eloc (fst (fst le))) with (oobj o1, q1) in Lt0.
      assert (t0 = u) by congruence. subst t0. unfold tribe_ok in Tr0. destruct (kx k) eqn:Kx.
      { exfalso. apply (Lx ob q1 k (oid, p0) lam f Kx); [rewrite <- Qo; exact Ob'|exact Pl]. }
      destruct k; try discriminate Kx; [| |congruence]; (apply andb_prop in Tr0 as [_ X]; apply negb_true_iff in X; exact X). }
    destruct (@load_sim g1 (tr ++ tr1) gh1 e sg K lc1 o1 q1 ob x (oid, p0) w1 (fst via1) ds1 (clk sg) g2 lc2 gh2 t (snd via1)
                (st_books S1) (st_bc S1) Rl1 (st_kept S1) (low_same Sf1 Lw) (olds_same Sf1 Aw) Ob' Al Pl Mx E1' Po1 Wo1 Nx1 In1 Tl Ld Vi1)
      as (tr2 & j & q2 & ds2 & S2 & -> & Rj & E2 & L2 & In2 & _ & _ & Vi2).
    assert (Loc : OriginGhost.locate e c sg = Some (o1, q1)) by (unfold OriginGhost.locate; rewrite E; unfold o1, q1; destruct le as [[[a b] l0] f0]; reflexivity).
    set (tr12 := (tr ++ tr1) ++ tr2) in *.
    assert (Tres : tres e g (PCell c p) sg = (g2, (fst lc2, snd lc2 ++ Dr :: fields p), Some ((oid, p0 ++ p), f), sg)).
    { cbn [tres]. rewrite T1. change (fst (fst le)) with (fst (fst le)) in Cv. rewrite Cv. unfold x. destruct k; try congruence; rewrite Tl; reflexivity. }
    assert (Same : gp = g2 /\ lcp = (fst lc2, snd lc2 ++ Dr :: fields p) /\ tr ++ trp = tr12).
    { rewrite Tres in Tp. injection Tp as <- <- _. split; [reflexivity|]. split; [reflexivity|].
      pose proof (st_books S2) as (B2 & _). destruct Bp as (B3 & _). fold tr12 in B2. congruence. }
    destruct Same as (-> & -> & Et).
    pose proof (orig_tok (rl_tab (st_rel S2)) Rj) as Io. pose proof (sound_tok (rl_tab (st_rel S2)) (og_tok (rl_org (st_rel S2))) Rj) as Wo.
    fold tr12 in Wo, Io, E2, L2, In2.
    pose proof (@evl_deref _ _ _ _ _ p E2 L2) as Ev.
    exists g2, (fst lc2, snd lc2 ++ Dr :: fields p), f, (tr1 ++ tr2), (mk tr12 j :: ds2), gh2,
      (OriginGhost.torig_of gh2 (Some j)), (fst via1 ++ [j], OriginGhost.vis_on gh1 w1 (snd via1) o1 q1).
    rewrite !app_assoc. fold tr12. split; [exact Tres|]. split.
    { cbn [OriginGhost.way]. rewrite W1, Loc, Ld. reflexivity. }
    split; [exact (step_trans S1 S2)|]. rewrite Et in Gp, Rpp, Ep. split; [exact Gp|]. split; [exact Rpp|]. split.
    { rewrite Ev. rewrite Ev in Ep. congruence. }
    split.
    { intros o' q'. cbn [snd]. rewrite (drl_deref _ _ p E2 L2), in_app_iff. destruct Vi2 as [(-> & -> & -> & Dq)|((c9 & ->) & ->)].
      - fold tr12 in Dq. rewrite Dq, Vi1. cbn [In]. split.
        + intros [I|[I|[]]]; [right; exact I|left]. injection I as I Iq. unfold oobj in I. f_equal; [lia|exact Iq].
        + intros [I|I]; [right; left; injection I as -> ->; reflexivity|left; exact I].
      - rewrite drl_names by reflexivity. assert (q2 = own_p c9) as -> by (unfold evl, own_l in E2; cbn [fst snd eval] in E2; injection E2 as <- _; reflexivity).
        split; [intros [[]|[Q|[]]]; unfold own_p, oobj, vobj in Q; injection Q as Q _; lia|intros []]. }
    split.
    { destruct In2 as [[I1 I2] I3]. split; [split; [exact I1|]|].
      2:{ intros n u I. rewrite before_deref, <- surjective_pairing in I. exact (I3 n u I). }
      intros u [<-|I].
      - exists j. split; [apply in_app_iff; right; left; reflexivity|reflexivity].
      - exact (I2 u I). }
    assert (InQ : inL (litid sg) tr12 (mk tr12 j) -> oid = litid sg).
    { assert (Q : papp (des tr12 (mk tr12 j)) p = eloc (oid, p0 ++ p)) by congruence.
      apply (f_equal fst) in Q. cbn [papp fst eloc] in Q. unfold inL. rewrite Q. unfold oobj. lia. }
    split; [|split].
    + rewrite Io. unfold path_orig. rewrite tst_books, Ev.
      pose proof (torig_tok tr12 (mk tr12 j) (proj2 (mem_tok _ _ _ _ L2))) as N.
      destruct (alook (TraceSem.torig (books_of tr12)) (mk tr12 j)); [reflexivity|congruence].
    + destruct Wo as [Wo|(Im & Il & St)]; [left; exact Wo|right]. split; [exact Im|]. split; [exact (InQ Il)|]. eauto.
    + exact (orig_range (rl_tab (st_rel S2)) Rj).
Qed.
End WithTable.

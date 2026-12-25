(** OriginInvPlaces.v -- the place lemma with adoption, and every leaf statement and the end of a scope keep [OriginInv.Inv]. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Sem Rule Check Wf OriginGhost OriginInvEdges OriginInv RunKinds.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ---------- lists ---------- *)
Lemma peq_refl_ : forall p, peq p p = true. Proof. induction p as [|a r IH]; [reflexivity|]. cbn. rewrite Nat.eqb_refl. exact IH. Qed.
Lemma peq_eq : forall p q, peq p q = true -> p = q.
Proof. induction p as [|a r IH]; intros [|b t] H; cbn in H; try discriminate H; [reflexivity|]. apply andb_prop in H as [A B].
  apply Nat.eqb_eq in A. rewrite A, (IH t B). reflexivity. Qed.
Lemma plook_pset_same : forall (A:Type) (l:list (fpath*A)) k x, plook (pset l k x) k = Some x.
Proof. intros. induction l as [|[a z] r IH]; cbn [pset plook]; [rewrite peq_refl_; reflexivity|].
  destruct (peq a k) eqn:Q; cbn [plook]; rewrite Q; [reflexivity|exact IH]. Qed.
Lemma plook_pset_other : forall (A:Type) (l:list (fpath*A)) k x j, peq k j = false -> plook (pset l k x) j = plook l j.
Proof. intros A l k x j H. induction l as [|[a z] r IH]; cbn [pset plook]; [rewrite H; reflexivity|].
  destruct (peq a k) eqn:Q; cbn [plook].
  - apply peq_eq in Q. subst a. rewrite H. reflexivity.
  - destruct (peq a j); [reflexivity|exact IH]. Qed.
Lemma plook_pdel_other : forall (A:Type) (l:list (fpath*A)) k j, peq k j = false -> plook (pdel l k) j = plook l j.
Proof. intros A l k j H. induction l as [|[a z] r IH]; cbn [pdel plook]; [reflexivity|].
  destruct (peq a k) eqn:Q; cbn [plook].
  - apply peq_eq in Q. subst a. rewrite H. reflexivity.
  - destruct (peq a j); [reflexivity|exact IH]. Qed.
Lemma in_keys_pset : forall (A:Type) (l:list (fpath*A)) k x a, In a (map fst (pset l k x)) -> a = k \/ In a (map fst l).
Proof. intros A l k x a H. apply in_map_iff in H as ([j y] & <- & H). apply In_pset in H as [[-> ->]|H]; [left; reflexivity|].
  right. apply in_map_iff. exists (j,y). auto. Qed.
Lemma nodup_pset : forall (A:Type) (l:list (fpath*A)) k x, NoDup (map fst l) -> NoDup (map fst (pset l k x)).
Proof. induction l as [|[a z] r IH]; intros k x N; cbn [pset map fst]; [constructor; [intros []|constructor]|].
  cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst. destruct (peq a k) eqn:Q; cbn [map fst]; constructor; auto.
  intro H. apply in_keys_pset in H as [->|H]; [rewrite peq_refl_ in Q; discriminate Q|contradiction]. Qed.
Lemma pdel_look : forall (A:Type) (l:list (fpath*A)) k j y, NoDup (map fst l) -> plook (pdel l k) j = Some y -> plook l j = Some y.
Proof. intros A l k j y N H. destruct (peq k j) eqn:Q; [|rewrite plook_pdel_other in H by exact Q; exact H].
  apply peq_eq in Q. subst j. exfalso. apply plook_In in H. induction l as [|[a z] r IH]; cbn [pdel] in H; [destruct H|].
  cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst. destruct (peq a k) eqn:P.
  - apply peq_eq in P. subst a. apply Na. apply in_map_iff. exists (k,y). auto.
  - destruct H as [H|H]; [injection H as -> ->; rewrite peq_refl_ in P; discriminate P|auto]. Qed.
Lemma nodup_pdel : forall (A:Type) (l:list (fpath*A)) k, NoDup (map fst l) -> NoDup (map fst (pdel l k)).
Proof. induction l as [|[a z] r IH]; intros k N; cbn [pdel]; [constructor|]. cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst.
  destruct (peq a k); [exact Nr|]. cbn [map fst]. constructor; auto. intro H. apply Na. apply in_map_iff in H as (y & <- & H).
  apply in_map. exact (In_pdel _ _ _ H). Qed.
Lemma adel_none : forall (A:Type) (l:list (nat*A)) k, alook l k = None -> adel l k = l.
Proof. induction l as [|[a z] r IH]; intros k H; [reflexivity|]. cbn [alook adel] in *. destruct (Nat.eqb a k); [discriminate H|]. rewrite IH by exact H. reflexivity. Qed.
Lemma in_keys_aset : forall (A:Type) (l:list (nat*A)) k x a, In a (map fst (aset l k x)) -> a = k \/ In a (map fst l).
Proof. intros A l k x a H. apply in_map_iff in H as ([j y] & <- & H). apply In_aset in H as [[-> ->]|H]; [left; reflexivity|].
  right. apply in_map_iff. exists (j,y). auto. Qed.
Lemma nodup_aset : forall (A:Type) (l:list (nat*A)) k x, NoDup (map fst l) -> NoDup (map fst (aset l k x)).
Proof. induction l as [|[a z] r IH]; intros k x N; cbn [aset map fst]; [constructor; [intros []|constructor]|].
  cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb_spec a k) as [->|M]; cbn [map fst]; constructor; auto.
  intro H. apply in_keys_aset in H as [->|H]; [contradiction|contradiction]. Qed.
Lemma nodup_adel : forall (A:Type) (l:list (nat*A)) k, NoDup (map fst l) -> NoDup (map fst (adel l k)).
Proof. induction l as [|[a z] r IH]; intros k N; cbn [adel]; [constructor|]. cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst.
  destruct (Nat.eqb a k); [exact Nr|]. cbn [map fst]. constructor; auto. intro H. apply Na. apply in_map_iff in H as (y & <- & H).
  apply in_map. exact (In_adel _ _ _ H). Qed.
Lemma adel_look : forall (A:Type) (l:list (nat*A)) k j y, NoDup (map fst l) -> alook (adel l k) j = Some y -> alook l j = Some y.
Proof. intros A l k j y N H. destruct (Nat.eq_dec k j) as [<-|M]; [|rewrite alook_adel_ne in H by exact M; exact H].
  exfalso. apply alook_In in H. induction l as [|[a z] r IH]; cbn [adel] in H; [destruct H|].
  cbn [map fst] in N. inversion N as [|? ? Na Nr]; subst. destruct (Nat.eqb_spec a k) as [->|P].
  - apply Na. apply in_map_iff. exists (k,y). auto.
  - destruct H as [H|H]; [injection H as -> ->; contradiction|auto]. Qed.

Lemma managed_conv : forall tk y l, managedv (conv tk y) = Some l -> managedv y = Some l.
Proof. intros tk y l H. destruct tk as [k'|]; [|exact H]. destruct y as [|k p lam f]; [exact H|]. cbn [conv] in H.
  destruct (kd_decays k k') eqn:D; [|exact H]. destruct k', k; cbn in *; try discriminate; exact H. Qed.
(** a managed value in a holder of the type [t] carries dependence *)
Lemma carries_val : forall O t x l, kinded O t x -> managedv x = Some l -> carries t = true.
Proof. intros O t [|k p lam f] l H M; [discriminate M|]. destruct H as (s & -> & _). destruct k; try reflexivity. discriminate M. Qed.

Section S.
  Variable E : list edge.
  Variable fr : nat.
  Variable Rn : node.
  Notation Inv := (Inv E fr Rn).
  Notation good := (good E).
  Notation carried := (carried E).

  Lemma torig_old : forall e s g t, Inv e s g -> old_w g s (torig_of g t).
  Proof. intros e s g [i|] I; cbn [torig_of]; [|cbn; lia]. destruct (alook (gt g) i) as [T|] eqn:Q; [|cbn; lia].
    exact (proj2 (proj2 (ifr I _ Q))). Qed.

  (* ---------- cells only go away ---------- *)
  Definition csubO (s s':st) : Prop :=
    nid s' = nid s /\ gid s' = gid s /\ litid s' = litid s /\
    forall o ob', alook (objt s') o = Some ob' -> exists ob, alook (objt s) o = Some ob /\ named ob' = named ob /\
      (NoDup (map fst (cells ob)) -> NoDup (map fst (cells ob')) /\ forall q y, plook (cells ob') q = Some y -> plook (cells ob) q = Some y).
  Lemma csubO_same : forall s s', same s s' -> csubO s s'.
  Proof. intros s s' (O & N & G & L & _). repeat split; auto. intros o ob H. rewrite O in H. exists ob. auto. Qed.
  Lemma csubO_trans : forall a b c, csubO a b -> csubO b c -> csubO a c.
  Proof. intros a b c (A & B & C & D) (F & G & H & J). split; [congruence|]. split; [congruence|]. split; [congruence|].
    intros o ob K. destruct (J _ _ K) as (ob1 & K1 & Q1 & I1). destruct (D _ _ K1) as (ob0 & K0 & Q0 & I0). exists ob0. split; [exact K0|]. split; [congruence|].
    intro N. destruct (I0 N) as (N1 & L1). destruct (I1 N1) as (N2 & L2). auto. Qed.
  Lemma inv_sub : forall e s s' g, csubO s s' -> Inv e s g -> Inv e s' g.
  Proof. intros e s s' g (N & G & L & Ob) I. destruct I as [A B B' C D H F J K M P Q].
    assert (W : forall w, old_w g s w -> old_w g s' w) by (intros [o|j] X; cbn in *; [rewrite N|]; exact X).
    constructor; rewrite ?N, ?G, ?L; auto.
    - intros o ob q x Ho Hq. destruct (Ob _ _ Ho) as (ob0 & Ho0 & _ & Cq). destruct (Cq (B' _ _ Ho0)) as (_ & Lk).
      destruct (B _ _ _ _ Ho0 (Lk _ _ Hq)) as (W0 & Gd). auto.
    - intros o ob Ho. destruct (Ob _ _ Ho) as (ob0 & Ho0 & _ & Cq). exact (proj1 (Cq (B' _ _ Ho0))).
    - intros i T Ht. destruct (F _ _ Ht) as (a & b & c). auto.
    - intros o a Ha. destruct (J _ _ Ha) as (Da & Lo & Kd). split; [exact Da|]. split; [exact Lo|]. destruct Kd as [Kd|[(Lt & Ne_ & Nm_)|Kn]]; [left; exact Kd|right; left|right; right; exact Kn].
      split; [exact Lt|]. split; [exact Ne_|]. intros ob Ho. destruct (Ob _ _ Ho) as (ob0 & Ho0 & Qn & _). rewrite Qn. exact (Nm_ _ Ho0). Qed.
  Lemma csubO_modobj : forall i f s s', modobj i f s = (Some tt, s') -> (forall ob, named (f ob) = named ob) ->
    (forall ob, NoDup (map fst (cells ob)) -> NoDup (map fst (cells (f ob))) /\ forall q y, plook (cells (f ob)) q = Some y -> plook (cells ob) q = Some y) ->
    csubO s s'.
  Proof. intros i f s s' H Qn F. unfold modobj in H. destruct (alook (objt s) i) as [ob|] eqn:X; [|discriminate]. injection H as <-.
    repeat split. intros o ob' K. cbn [objt] in K. rewrite alook_aset_ in K. destruct (Nat.eqb_spec i o) as [<-|Ni].
    - injection K as <-. exists ob. split; [exact X|]. split; [apply Qn|apply F].
    - exists ob'. auto. Qed.

  (* ---------- a new object ---------- *)
  Lemma inv_newobj : forall e s g nmd t i s', mkobj nmd t s = (Some i, s') -> Inv e s g -> i = S (nid s) /\ Inv e s' g.
  Proof. intros e s g nmd t i s' M I. unfold mkobj in M. injection M as <- <-. split; [reflexivity|]. destruct I as [A B B' C D H F J K Ms P Q].
    assert (W : forall w, old_w g s w -> old_w g (mkSt (clk s) (aset (objt s) (S (nid s)) (mkObj true [] 0 nmd [])) (S (nid s)) (gid s) (litid s)
                    (leases s) (nl s) (uses s) (writes s) (dang s) (prem s) (ch s) (nm s) (dangx s) (aset (otys s) (S (nid s)) t)) w) by (intros [o|j] X; cbn in *; lia).
    constructor; cbn [objt nid gid litid]; auto.
    - intros o ob q x Ho Hq. rewrite alook_aset_ in Ho. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|No].
      + injection Ho as <-. discriminate Hq.
      + destruct (B _ _ _ _ Ho Hq) as (W0 & Gd). auto.
    - intros o ob Ho. rewrite alook_aset_ in Ho. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|No]; [injection Ho as <-; constructor|exact (B' _ _ Ho)].
    - intros j T Ht. destruct (F _ _ Ht) as (a & b & c). auto.
    - intros o a Ha. destruct (J _ _ Ha) as (Da & Lo & Kd). split; [exact Da|]. split; [lia|]. destruct Kd as [Kd|[(Lt & Ne_ & Nm_)|Kn]]; [left; exact Kd|right; left|right; right; exact Kn].
      split; [exact Lt|]. split; [exact Ne_|]. intros ob Ho. rewrite alook_aset_ in Ho. destruct (Nat.eqb_spec (S (nid s)) o) as [<-|No]; [lia|exact (Nm_ _ Ho)].
    - lia. Qed.

  (* ---------- a cell is written, in the books and (maybe) in the heap ---------- *)
  Lemma ctok_setc_other : forall g o q t o' q', o <> o' \/ peq q q' = false -> ctok (setc o q t g) o' q' = ctok g o' q'.
  Proof. intros g o q t o' q' H. unfold ctok, cells_of, setc. cbn [gc]. rewrite alook_aset_. destruct (Nat.eqb_spec o o') as [<-|N]; [|reflexivity].
    destruct H as [H|H]; [contradiction|]. destruct t; [apply plook_pset_other, H|apply plook_pdel_other, H]. Qed.
  Lemma ctok_setc_same : forall g o q i, ctok (setc o q (Some i) g) o q = Some i.
  Proof. intros. unfold ctok, cells_of, setc. cbn [gc]. rewrite alook_aset_, Nat.eqb_refl. apply plook_pset_same. Qed.
  Lemma corig_set : forall g o q w o' q', corig (setco o q w g) o' q' = if Nat.eqb o o' && peq q q' then w else corig g o' q'.
  Proof. intros g o q w o' q'. unfold corig, setco. cbn [gco]. rewrite alook_aset_. destruct (Nat.eqb_spec o o') as [<-|N]; [|reflexivity].
    cbn [andb]. destruct (peq q q') eqn:Q.
    - apply peq_eq in Q. subst q'. rewrite plook_pset_same. reflexivity.
    - rewrite plook_pset_other by exact Q. destruct (alook (gco g) o); reflexivity. Qed.
  Lemma inv_setcell : forall e s g s' o q w t,
    nid s' = nid s -> gid s' = gid s -> litid s' = litid s ->
    (forall o' ob', alook (objt s') o' = Some ob' -> exists ob, alook (objt s) o' = Some ob /\ named ob' = named ob /\
       (NoDup (map fst (cells ob)) -> NoDup (map fst (cells ob'))) /\
       forall q' y, plook (cells ob') q' = Some y -> (o' = o /\ peq q q' = true /\ good g (alpha_w g w) t y)
                                                    \/ (plook (cells ob) q' = Some y /\ (o <> o' \/ peq q q' = false))) ->
    old_w g s w -> Inv e s g -> Inv e s' (setco o q w (setc o q t g)).
  Proof. intros e s g s' o q w t N G L Ob Ow I. destruct I as [A B B' C D H F J K M P Q].
    set (g' := setco o q w (setc o q t g)).
    assert (Gd : forall n t0 y, good g n t0 y -> good g' n t0 y) by (intros n t0 y Z; exact Z).
    assert (W : forall w0, old_w g s w0 -> old_w g' s' w0) by (intros [o0|j] X; cbn in *; [rewrite N|]; exact X).
    constructor; rewrite ?N, ?G, ?L; auto.
    - intros o' ob' q' y Ho Hq. destruct (Ob _ _ Ho) as (ob & Ho0 & _ & _ & Cq). unfold g'. rewrite corig_set.
      destruct (Cq _ _ Hq) as [(-> & Pq & Gy)|(Old & Ne)].
      + rewrite Nat.eqb_refl, Pq. cbn [andb]. split; [exact (W _ Ow)|]. apply peq_eq in Pq. subst q'.
        intros l Ml. destruct (Gy l Ml) as (i & -> & R). exists i. split; [apply ctok_setc_same|exact R].
      + destruct (B _ _ _ _ Ho0 Old) as (W0 & Gy).
        assert (Z : Nat.eqb o o' && peq q q' = false) by (destruct Ne as [Ne|Ne]; [destruct (Nat.eqb_spec o o'); [contradiction|reflexivity]|rewrite Ne; apply andb_false_r]).
        rewrite Z. split; [exact (W _ W0)|]. replace (ctok (setco o q w (setc o q t g)) o' q') with (ctok g o' q'); [exact (Gd _ _ _ Gy)|].
        symmetry. exact (@ctok_setc_other g o q t o' q' Ne).
    - intros o' ob' Ho. destruct (Ob _ _ Ho) as (ob & Ho0 & _ & Nd & _). exact (Nd (B' _ _ Ho0)).
    - intros i T Ht. destruct (F _ _ Ht) as (a & b & c). auto.
    - intros o0 a Ha. destruct (J _ _ Ha) as (Da & Lo & Kd). split; [exact Da|]. split; [exact Lo|]. destruct Kd as [Kd|[(Lt & Ne_ & Nm_)|Kn]]; [left; exact Kd|right; left|right; right; exact Kn].
      split; [exact Lt|]. split; [exact Ne_|]. intros ob1 Ho. destruct (Ob _ _ Ho) as (ob0 & Ho0 & Qn & _). rewrite Qn. exact (Nm_ _ Ho0). Qed.

  (* ---------- loading a cell: as it is, or vouched ---------- *)
  Lemma orig_eqb_eq : forall a b, orig_eqb a b = true -> a = b.
  Proof. intros [x|x] [y|y] H; cbn in H; try discriminate H; apply Nat.eqb_eq in H; congruence. Qed.
  Lemma J2_behind : forall a, J2 E (lev 1 a) a.
  Proof. intros a k. rewrite lev_lev. apply below_refl. Qed.
  (** what the new token carries, where the ghost keeps the tokens and the objects *)
  Definition fits_ (g:ghost) (w:orig) (j:nat) : Prop :=
    j <= gn g /\ carried g j (alpha_w g w) /\ marked (alpha_w g (torig_of g (Some j))) = false /\ J2 E (al g j) (alpha_w g w).
  Lemma new_own_ok : forall e s g w x c g1 j, Inv e s g -> old_w g s w -> new_own w x c g = (g1, j) ->
    Inv e s g1 /\ gext g g1 /\ gv g1 = gv g /\ old_w g1 s w /\ fits_ g1 w j.
  Proof. intros e s g w x c g2 j I Ow H. unfold new_own in H. destruct (new_tok (alpha_w g w) [] x c OW g) as [g1 j0] eqn:Nt. injection H as <- <-.
    set (a := V (nh (alpha_w g w)) (Nat.min (nd (alpha_w g w) + 1) 2)) in *.
    assert (Da : depth_ok a) by (split; cbn; [lia|reflexivity]).
    assert (Oj : old_w (setl j0 a g1) s (OW j0)).
    { cbn. assert (j0 = gn g1) by (unfold new_tok in Nt; injection Nt as <- <-; reflexivity). lia. }
    destruct (@newtok_inv _ E fr Rn e s g _ _ _ _ _ _ _ (setl j0 a g1) (Some a) I Nt eq_refl ltac:(intros a0 Q; injection Q as <-; split; [exact Da|]; unfold marked; destruct (node_eqb a nowhere) eqn:Mk; [|reflexivity]; apply node_eqb_spec in Mk; unfold a, nowhere, V in Mk; injection Mk as _ Mk; lia) Oj)
      as (I2 & X & Gn & Gv & _ & _ & _ & At & Al).
    set (g2 := setl j0 a g1) in *.
    assert (Aw : alpha_w g2 w = alpha_w g w) by (exact (alpha_ext s w X Ow)).
    assert (Aj : al g2 j0 = a). { unfold al, torig_of. rewrite At. cbn [torig alpha_w]. rewrite (Al _ eq_refl). reflexivity. }
    split; [exact I2|]. split; [exact X|]. split; [exact Gv|]. split.
    { destruct X as (Xn & _). destruct w as [o0|j1]; cbn [old_w] in Ow |- *; [exact Ow|exact (Nat.le_trans _ _ _ Ow Xn)]. }
    split; [lia|]. split; [|split].
    - intros r Hr. unfold anc_of in Hr. rewrite At in Hr. cbn [tanc flat_map] in Hr. destruct Hr as [<-|[]].
      eexists. split; [exact At|]. cbn [tsig]. rewrite Aw. apply dep_refl.
    - unfold torig_of. rewrite At. cbn [torig alpha_w]. rewrite (Al _ eq_refl). unfold marked. destruct (node_eqb a nowhere) eqn:Mk; [|reflexivity].
      apply node_eqb_spec in Mk. unfold a, nowhere, V in Mk. injection Mk as _ Mk. lia.
    - rewrite Aj, Aw. apply J2_behind. Qed.
  Lemma fits_same : forall g g' w j, gn g' = gn g -> gt g' = gt g -> gl g' = gl g -> ga g' = ga g -> fits_ g w j -> fits_ g' w j.
  Proof. intros g g' w j A1 A2 A3 A4 (B1 & B2 & Bm & B3). assert (P : forall v, alpha_w g' v = alpha_w g v) by (intros [v|v]; cbn [alpha_w]; rewrite ?A3, ?A4; reflexivity).
    assert (Q : al g' j = al g j) by (unfold al, torig_of; rewrite A2; apply P). assert (Qm : torig_of g' (Some j) = torig_of g (Some j)) by (unfold torig_of; rewrite A2; reflexivity).
    split; [rewrite A1; exact B1|]. split; [|split; [rewrite Qm, P; exact Bm|rewrite Q, P; exact B3]].
    - intros r Hr. rewrite P. unfold anc_of in Hr. rewrite A2 in Hr. destruct (B2 r Hr) as (R & L & Dp). exists R. rewrite A2. auto. Qed.
  Lemma fits_good : forall g w j x, fits_ g w j -> good g (alpha_w g w) (Some j) x.
  Proof. intros g w j x (A & B & C & D) l _. exists j. rewrite C. auto. Qed.
  Lemma replace_ok : forall e s g w o q ob c g1 j, Inv e s g -> alook (objt s) o = Some ob -> old_w g s w -> replace_cell o q w c g = (g1, j) ->
    Inv e s g1 /\ gext g g1 /\ gv g1 = gv g /\ old_w g1 s w /\ fits_ g1 w j.
  Proof. intros e s g w o q ob c g3 j I Ho Ow H. unfold replace_cell in H. destruct (new_own w true c g) as [g2 j0] eqn:N. injection H as <- <-.
    destruct (@new_own_ok _ _ _ _ _ _ _ _ I Ow N) as (I2 & X & Gv & Ow2 & Ft).
    pose proof (@fits_same g2 (setco o q w (setc o q (Some j0) g2)) w j0 eq_refl eq_refl eq_refl eq_refl Ft) as Ft3.
    split; [|split; [exact X|split; [exact Gv|split; [destruct w; exact Ow2|exact Ft3]]]].
    apply (@inv_setcell e s g2 s o q w (Some j0)); auto. intros o' ob' Ho'. exists ob'. split; [exact Ho'|]. split; [reflexivity|]. split; [auto|].
    intros q' y Hy. destruct (Nat.eq_dec o o') as [<-|No]; [|right; auto]. destruct (peq q q') eqn:Pq; [|right; auto].
    left. split; [reflexivity|]. split; [reflexivity|]. apply fits_good. exact Ft. Qed.
  Lemma load_ok : forall e s g w bk o q ob x c g' t, Inv e s g -> alook (objt s) o = Some ob -> plook (cells ob) q = Some x ->
    old_w g s w -> load_cell g w bk o q c = (g', t) ->
    Inv e s g' /\ gext g g' /\ gv g' = gv g /\
    good g' (alpha_w g' w) t x.
  Proof. intros e s g w bk o q ob x c g' t I Ho Hq Ow H. destruct (ic I o q Ho Hq) as (Wc & Gc). unfold load_cell in H.
    destruct (ctok g o q) as [i|] eqn:Ct.
    2: { injection H as <- <-. split; [exact I|]. split; [apply gext_refl|]. split; [reflexivity|]. intros l Ml. destruct (Gc l Ml) as (i & Q & _). discriminate Q. }
    destruct (orig_eqb (corig g o q) w) eqn:Eq.
    { injection H as <- <-. apply orig_eqb_eq in Eq. rewrite Eq in Gc. split; [exact I|]. split; [apply gext_refl|]. split; [reflexivity|].
      exact Gc. }
    cbv zeta in H. destruct (match alook (gt g) i with Some T => tx T | None => false end).
    - destruct (replace_cell o q w c g) as [g1 j] eqn:R1. destruct (@replace_ok _ _ _ _ _ _ _ _ _ _ I Ho Ow R1) as (I1 & X1 & Gv1 & Ow1 & F1).
      destruct bk.
      + destruct (new_own w true c g1) as [g2 j2] eqn:N2. injection H as <- <-. destruct (@new_own_ok _ _ _ _ _ _ _ _ I1 Ow1 N2) as (I2 & X2 & Gv2 & _ & F2).
        split; [exact I2|]. split; [exact (gext_trans X1 X2)|]. split; [congruence|]. apply fits_good, F2.
      + injection H as <- <-. split; [exact I1|]. split; [exact X1|]. split; [exact Gv1|]. apply fits_good, F1.
    - destruct (new_own w false c g) as [g1 j] eqn:N1. injection H as <- <-. destruct (@new_own_ok _ _ _ _ _ _ _ _ I Ow N1) as (I1 & X1 & Gv1 & _ & F1).
      split; [exact I1|]. split; [exact X1|]. split; [exact Gv1|]. apply fits_good, F1. Qed.

  (* ---------- the place ---------- *)
  Fixpoint rthru_of (pl:place) : list node :=
    match pl with
    | PObj _ _ => []
    | PThru v _ => [V (HVar fr v) 0]
    | PCell c _ => rthru_of c ++ [rcont_of fr c]
    end.
  Lemma rcont_ok : forall pl, depth_ok (rcont_of fr pl).
  Proof. induction pl as [o p|v p|c IH p]; cbn [rcont_of].
    - destruct (isstatn o); split; cbn; lia || reflexivity.
    - split; cbn; lia || reflexivity.
    - split; cbn; [lia|reflexivity]. Qed.
  Definition reached (g:ghost) (via:list nat) (thr:list node) : Prop :=
    forall i, In i via -> i <= gn g /\ forall r, In r (anc_of g i) -> exists R t, alook (gt g) r = Some R /\ In t thr /\ depends E (tsig R) t.
  Definition slot (g:ghost) (w:orig) (c:node) : Prop := Place E (alpha_w g w) c /\ (nd c = 0 -> alpha_w g w = c).

  Lemma reached_ext : forall e s g g' via thr, fresh_ok e s g -> gext g g' -> reached g via thr -> reached g' via thr.
  Proof. intros e s g g' via thr F X H i Hi. destruct (H i Hi) as (L & R). split; [destruct X; lia|]. intros r Hr.
    destruct X as (_ & _ & X3). destruct (X3 _ L) as (T & _). unfold anc_of in Hr. rewrite T in Hr. change (In r (anc_of g i)) in Hr.
    destruct (R r Hr) as (R0 & t & Q & It & D). exists R0, t. destruct (X3 r (anc_old _ _ F Hr)) as (T' & _). split; [congruence|auto]. Qed.

  Lemma thru_managed : forall q p s o pp lam f s', thru q p s = (Some ((o,pp),lam,f), s') -> s' = s /\ exists l, managedv q = Some l.
  Proof. intros q p s o pp lam f s' H. destruct q as [|k [oid p0] lam0 f0]; cbn [thru] in H; [discriminate H|].
    destruct k; try discriminate H; unfold mbind, getobj, deadderef, mret in H; destruct (alook (objt s) oid) as [ob|]; try discriminate H;
      destruct (alive ob); try discriminate H; injection H; intros; subst; (split; [reflexivity|eexists; reflexivity]). Qed.

  Lemma thru_obj : forall q p s o pp lam f s', thru q p s = (Some ((o,pp),lam,f), s') -> forall l, managedv q = Some l -> fst l = o.
  Proof. intros q p s o pp lam f s' H l M. destruct q as [|k [oid p0] lam0 f0]; cbn [thru] in H; [discriminate H|].
    destruct k; try discriminate H; injection M as <-; unfold mbind, getobj, deadderef, mret in H; destruct (alook (objt s) oid) as [ob|]; try discriminate H;
      destruct (alive ob); try discriminate H; injection H; intros; subst; reflexivity. Qed.

  (** the way to an operand at no place starts at an object at no place *)
  Lemma way_plain : forall pl e s g r s' g' w via, res_old e pl s = (Some r, s') -> way g e pl s = (g', w, via) ->
    (forall v, isstatn v = true -> in_force e v = false) -> Inv e s g -> plain_op pl = true -> marked (alpha_w g' w) = true.
  Proof. intros pl e s g r s' g' w via H Wy Ns I Po. destruct pl as [n p|v p|c p]; try discriminate Po.
    cbn [plain_op] in Po. apply andb_prop in Po as [Z R]. cbn [way] in Wy. injection Wy as <- <- <-. cbn [res_old] in H.
    rewrite (Ns n Z) in H |- *. rewrite Z in H |- *. unfold mbind, mget, mret, mabort in H.
    destruct (Nat.ltb_spec (stid n) (litid s)) as [L|L]; [|discriminate H]. cbn [andb alpha_w]. rewrite (ist_ I L). unfold slot0.
    assert (P : plain_id (litid s) (stid n) = true); [|rewrite P; reflexivity].
    unfold plain_id. apply Nat.ltb_lt in L. rewrite L. unfold stid. replace (2 + statk n - 2) with (statk n) by lia. rewrite R. reflexivity. Qed.

  Theorem way_ok : forall pl e s g o q lam f s' g' w via,
    res_old e pl s = (Some ((o,q),lam,f), s') -> way g e pl s = (g', w, via) ->
    (forall v, isstatn v = true -> in_force e v = false) -> Inv e s g -> forall O, TyH O s ->
    same s s' /\ Inv e s g' /\ gext g g' /\ gv g' = gv g /\ old_w g' s w /\
    (marked (alpha_w g' w) = false -> slot g' w (rcont_of fr pl)) /\ reached g' (fst via) (rthru_of pl) /\
    (marked (alpha_w g' w) = true -> marked (alpha_w g' (ON o)) = true).
  Proof. induction pl as [n p|v p|c IH p]; intros e s g o q lam f s' g' w via H Wy Ns I O Hp.
    - cbn [res_old] in H. cbn [way] in Wy. injection Wy as <- <- <-.
      assert (Sm : same s s').
      { destruct (in_force e n); [destruct (alook (eo e) n); [|discriminate H]; unfold mret in H; injection H; intros; subst; repeat split|].
        destruct (isstatn n); [|discriminate H]. unfold mbind, mget, mret, mabort in H. destruct (Nat.ltb (stid n) (litid s)); [|discriminate H].
        injection H; intros; subst. repeat split. }
      set (w_ := ON (if in_force e n then match alook (eo e) n with Some i => i | None => 0 end else if isstatn n && Nat.ltb (stid n) (litid s) then stid n else 0)).
      assert (K : old_w g s w_ /\ (marked (alpha_w g w_) = false -> slot g w_ (rcont_of fr (PObj n p)))
                  /\ (marked (alpha_w g w_) = true -> marked (alpha_w g (ON o)) = true)).
      { unfold slot, w_. cbn [rcont_of]. destruct (in_force e n) eqn:F.
        - destruct (alook (eo e) n) as [oid|] eqn:Oe; [|discriminate H].
          assert (Nn : isstatn n = false) by (destruct (isstatn n) eqn:Z; [rewrite (Ns _ Z) in F; discriminate|reflexivity]).
          rewrite Nn. pose proof (io I n Oe) as G. unfold mret in H. injection H as <- _ _ _ _. split; [exact (proj1 (proj2 (iga I _ G)))|].
          split; [intros _; cbn [alpha_w]; rewrite G; split; [apply place_name|reflexivity]|auto].
        - destruct (isstatn n) eqn:Z; [|discriminate H]. unfold mbind, mget, mret, mabort in H.
          destruct (Nat.ltb_spec (stid n) (litid s)) as [L|L]; [|discriminate H]. cbn [andb]. pose proof (ist_ I L) as G.
          injection H as <- _ _ _ _. split; [exact (proj1 (proj2 (iga I _ G)))|]. split; [|auto]. cbn [alpha_w]. rewrite G. unfold slot0.
          destruct (plain_id (litid s) (stid n)); [intro Mk; discriminate Mk|intros _; split; [apply place_name|reflexivity]]. }
      destruct K as (K1 & K2 & K3). split; [exact Sm|]. split; [exact I|]. split; [apply gext_refl|]. split; [reflexivity|].
      split; [exact K1|]. split; [exact K2|]. split; [intros i []|exact K3].
    - cbn [res_old] in H. cbn [way] in Wy. injection Wy as <- <- <-. unfold mbind in H.
      destruct (rd e v false s) as [[[x e1]|] s1] eqn:R; [|discriminate H]. cbn [fst] in H.
      apply rd_spec_ in R as (Hv & _ & _ & K1). pose proof (thru_obj _ _ _ H) as To. apply thru_managed in H as (-> & l & Ml).
      destruct (iv I v Hv Ml) as (i & Ei & Li & Ci & Ji). rewrite Ei.
      split; [exact K1|]. split; [exact I|]. split; [apply gext_refl|]. split; [reflexivity|]. split; [exact (torig_old _ I)|]. split; [|split].
      + intro Mk. rewrite Mk in Ji. split; [exact (place_thru Ji)|cbn; intro Z; discriminate Z].
      + intros j [<-|[]]. split; [exact Li|]. intros r Hr. destruct (Ci r Hr) as (R0 & L0 & D0). exists R0, (V (HVar fr v) 0).
        split; [exact L0|]. split; [left; reflexivity|exact D0].
      + intro Mk. rewrite Mk in Ji. rewrite (To _ Ml) in Ji. exact Ji.
    - cbn [res_old] in H. cbn [way] in Wy. unfold mbind at 1 in H. destruct (res_old e c s) as [[[[[o1 q1] lam1] f1]|] s1] eqn:R; [|discriminate H].
      destruct (way g e c s) as [[g1 w1] via1] eqn:Wc.
      destruct (IH _ _ _ _ _ _ _ _ _ _ _ R Wc Ns I O Hp) as (K1 & I1 & X1 & Gv1 & O1 & P1s & V1 & M1).
      assert (Lo : locate e c s = Some (o1,q1)) by (unfold locate; rewrite R; reflexivity). rewrite Lo in Wy.
      destruct (load_cell g1 w1 (passed (snd via1) o1 q1) o1 q1 (clk s)) as [g2 t] eqn:Ld. injection Wy as <- <- <-.
      unfold mbind at 1, getobj in H. cbn [fst snd] in H. destruct (alook (objt s1) o1) as [ob|] eqn:Ob; [|discriminate H].
      destruct (negb (alive ob)); [discriminate H|]. destruct (plook (cells ob) q1) as [x|] eqn:Pl; [|discriminate H].
      destruct x as [|k l lam0 f0]; [discriminate H|]. set (x := VRef k l lam0 f0) in *.
      unfold mbind at 1, tick in H. cbn beta iota zeta in H. unfold mbind at 1, add_use, mmod in H. cbn beta iota zeta in H.
      unfold mbind in H. match type of H with context [thru ?y ?pp ?st] => destruct (thru y pp st) as [[[[[o2 q2] lam2] f2]|] s2] eqn:T; [|discriminate H] end.
      unfold mret in H. injection H; intros; subst. pose proof (thru_obj _ _ _ T) as To. apply thru_managed in T as (-> & l0 & Ml).
      assert (Ob' : alook (objt s) o1 = Some ob) by (destruct K1 as (Q & _); rewrite <- Q; exact Ob).
      assert (Um : marked (alpha_w g1 w1) = false).
      { destruct (marked (alpha_w g1 w1)) eqn:Mk; [|reflexivity].
        rewrite (@plain_cell _ E fr Rn O e s g1 o1 ob q1 x I1 Hp (M1 eq_refl) Ob' Pl) in Ml. discriminate Ml. }
      pose proof (proj1 (P1s Um)) as P1.
      destruct (@load_ok e s g1 w1 _ o1 q1 ob x (clk s) g2 t I1 Ob' Pl O1 Ld) as (I2 & X2 & Gv2 & Lj). destruct (Lj _ Ml) as (j & -> & Ljn & Cj & Jj).
      assert (F1 : fresh_ok e s g1) by exact (ifr I1).
      assert (Aw : alpha_w g2 w1 = alpha_w g1 w1) by exact (alpha_ext s w1 X2 O1).
      assert (O2 : old_w g2 s w1) by (destruct w1 as [o0|j0]; cbn in *; [exact O1|destruct X2; lia]).
      assert (P2 : Place E (alpha_w g2 w1) (rcont_of fr c)) by (rewrite Aw; exact P1).
      split; [destruct K1 as (a & b & c0 & d & e0); repeat split; assumption|]. split; [exact I2|]. split; [exact (gext_trans X1 X2)|].
      split; [congruence|]. split; [exact (torig_old _ I2)|]. split; [|split].
      + intro Mk. rewrite Mk in Jj. split; [|cbn [rcont_of V nd]; intro Z; lia]. change (alpha_w g2 (torig_of g2 (Some j))) with (al g2 j).
        exact (place_cell (alpha_depth _ I2) (rcont_ok c) Jj P2).
      + intros i Hi. apply in_app_iff in Hi as [Hi|Hi].
        * destruct (reached_ext F1 X2 V1 i Hi) as (Li & Ri). split; [exact Li|]. intros r Hr. destruct (Ri r Hr) as (R0 & t0 & L0 & It & D0).
          exists R0, t0. split; [exact L0|]. split; [cbn [rthru_of]; apply in_app_iff; left; exact It|exact D0].
        * destruct Hi as [<-|[]]. split; [exact Ljn|]. intros r Hr. destruct (Cj r Hr) as (R0 & L0 & D0).
          exists R0, (rcont_of fr c). split; [exact L0|]. split; [cbn [rthru_of]; apply in_app_iff; right; left; reflexivity|].
          exact (dep_trans D0 (Place_dep (alpha_depth _ I2) (rcont_ok c) P2)).
      + intro Mk. rewrite Mk in Jj. rewrite (To _ Ml) in Jj. exact Jj. Qed.
End S.
End WithTable.

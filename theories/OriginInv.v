(** OriginInv.v -- the invariant by origins along the instrumented run ([OriginGhost]) of a body without calls, and its preservation by every leaf statement
    and by the end of a scope.  J2 of a holder is said of the slot of the origin of the token, and a cell's holder node is the slot of the origin by
    which it was stored: nothing is asked of the object that is really referred to. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Sem Rule OriginGhost OriginInvEdges RunKinds TypeReach.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

Section I.
  Variable E : list edge.
  Variable fr : nat.
  Variable Rn : node.

  Definition al (g:ghost) (i:nat) : node := alpha_w g (torig_of g (Some i)).
  Definition carried (g:ghost) (i:nat) (n:node) : Prop :=
    forall r, In r (anc_of g i) -> exists R, alook (gt g) r = Some R /\ depends E (tsig R) n.
  (** one holder: its node [n], its token [t], its value [x] *)
  Definition good (g:ghost) (n:node) (t:option nat) (x:val) : Prop :=
    forall l, managedv x = Some l -> exists i, t = Some i /\ i <= gn g /\ carried g i n /\
      (if marked (alpha_w g (torig_of g (Some i))) then marked (alpha_w g (ON (fst l))) = true else J2 E (al g i) n).
  Definition old_w (g:ghost) (s:st) (w:orig) : Prop := match w with ON o => o <= nid s | OW j => j <= gn g end.

  Record Inv (e:env) (s:st) (g:ghost) : Prop := {
    iv : forall v x, alook (ev e) v = Some x -> good g (V (HVar fr v) 0) (alook (gv g) v) x;
    ic : forall o ob q x, alook (objt s) o = Some ob -> plook (cells ob) q = Some x ->
           old_w g s (corig g o q) /\ good g (alpha_w g (corig g o q)) (ctok g o q) x;
    ind : forall o ob, alook (objt s) o = Some ob -> NoDup (map fst (cells ob));
    ir : forall xs i x, eret e = Some xs -> nth_error xs i = Some x -> good g Rn (nth i (gr g) None) x;
    io : forall v oid, alook (eo e) v = Some oid -> alook (ga g) oid = Some (V (HObj fr v) 0);
    ih : forall d, In d (decl e) -> dsv d = None /\ (forall oid, dso d = Some oid -> alook (ga g) oid = Some (V (HObj fr (dn d)) 0));
    ifr : forall i T, alook (gt g) i = Some T -> i <= gn g /\ (forall r, In r (tanc T) -> r <= gn g) /\ old_w g s (torig T);
    iga : forall o a, alook (ga g) o = Some a -> depth_ok a /\ o <= nid s /\
            (a = V HStat 0 \/ litid s < o /\ a <> nowhere /\ (forall ob, alook (objt s) o = Some ob -> named ob = true) \/ a = nowhere /\ plain_id (litid s) o = true);
    igl : forall j a, alook (gl g) j = Some a -> depth_ok a /\ marked a = false;
    ist_ : forall k, stid k < litid s -> alook (ga g) (stid k) = Some (slot0 (litid s) (stid k));
    igid : alook (ga g) (gid s) = Some (V HStat 0);
    ilim : litid s <= nid s /\ gid s <= nid s }.

  (** the type of an object at no place has no reference: no place of it has a managed reference type *)
  Lemma plain_noref : forall O e s g o T q k c, Inv e s g -> TyH O s -> marked (alpha_w g (ON o)) = true ->
    O o = Some T -> walk_path T q = Some (TRef k c) -> False.
  Proof. intros O e s g o T q k c I Hp M Ot W. cbn [alpha_w] in M.
    destruct (alook (ga g) o) as [a|] eqn:A; [|discriminate M]. apply node_eqb_spec in M. subst a.
    destruct (iga I _ A) as (_ & _ & [K|[(_ & K & _)|(_ & Pl)]]); [discriminate K|destruct (K eq_refl)|].
    unfold plain_id in Pl. apply andb_prop in Pl as [Pl R]. apply andb_prop in Pl as [L U].
    apply Nat.leb_le in L. apply Nat.ltb_lt in U. apply negb_true_iff in R.
    pose proof (@th_static _ _ _ Hp (o - 2)) as Ts. replace (2 + (o - 2)) with o in Ts by lia. specialize (Ts U).
    rewrite Ts in Ot. injection Ot as <-.
    destruct (stat_ty (o - 2)) as [|c0|k1 c0] eqn:St.
    - destruct q; discriminate W.
    - pose proof (@leaves_complete _ q c0 k c (leaves_fuel (TSt c0)) W ltac:(unfold leaves_fuel, leaves_fuel_g; lia)) as In_.
      unfold is_ref, leaves in R. assert (Y : existsb (fun x => is_ref0 (snd x)) (leaves_n (leaves_fuel (TSt c0)) (TSt c0)) = true)
        by (apply existsb_exists; eexists; split; [exact In_|reflexivity]).
      congruence.
    - discriminate R. Qed.
  (** ... so it holds no managed reference *)
  Lemma plain_cell : forall O e s g o ob q x, Inv e s g -> TyH O s -> marked (alpha_w g (ON o)) = true ->
    alook (objt s) o = Some ob -> plook (cells ob) q = Some x -> managedv x = None.
  Proof. intros O e s g o ob q x I Hp M Ob Q. destruct (th_cell Hp Ob (plook_In _ _ Q)) as (T & P1 & P2).
    destruct x as [|k l lam fm]; [reflexivity|]. destruct P2 as (s0 & W & _). exfalso. eapply plain_noref; eassumption. Qed.

  Lemma marked_old : forall e s g, Inv e s g -> forall o, marked (alpha_w g (ON o)) = true -> o <= nid s.
  Proof. intros e s g I o M. cbn [alpha_w] in M. destruct (alook (ga g) o) as [a|] eqn:A; [|discriminate M]. exact (proj1 (proj2 (iga I _ A))). Qed.
  Lemma alpha_depth : forall e s g w, Inv e s g -> depth_ok (alpha_w g w).
  Proof. intros e s g w I. assert (D : depth_ok (V HStat 0)) by (split; cbn; [lia|reflexivity]). destruct w as [o|j]; cbn [alpha_w].
    - destruct (alook (ga g) o) eqn:Q; [exact (proj1 (iga I _ Q))|exact D].
    - destruct (alook (gl g) j) eqn:Q; [exact (proj1 (igl I _ Q))|exact D]. Qed.

  (* ---------- the state changes, the cells do not ---------- *)
  Definition same (s s':st) : Prop := objt s' = objt s /\ nid s' = nid s /\ gid s' = gid s /\ litid s' = litid s /\ otys s' = otys s.
  Lemma same_old : forall g s s' w, same s s' -> old_w g s w -> old_w g s' w.
  Proof. intros g s s' [o|j] (_ & N & _) H; cbn in *; [rewrite N|]; exact H. Qed.
  Lemma inv_same : forall e s s' g, same s s' -> Inv e s g -> Inv e s' g.
  Proof. intros e s s' g Sm I. pose proof Sm as (O & N & G & L & _). destruct I as [A B B' C D H F J K M P Q]. constructor; rewrite ?O, ?N, ?G, ?L; auto.
    - intros o ob q x Ho Hq. destruct (B _ _ _ _ Ho Hq) as (W & Gd). split; [exact (same_old _ _ Sm W)|exact Gd].
    - intros i T Ht. destruct (F _ _ Ht) as (a & b & c). repeat split; auto. exact (same_old _ _ Sm c). Qed.

  (* ---------- the ghost only gets new tokens ---------- *)
  Definition gext (g g':ghost) : Prop :=
    gn g <= gn g' /\ ga g' = ga g /\ (forall i, i <= gn g -> alook (gt g') i = alook (gt g) i /\ alook (gl g') i = alook (gl g) i).
  Lemma gext_refl : forall g, gext g g. Proof. intro g. repeat split; auto. Qed.
  Lemma gext_trans : forall a b c, gext a b -> gext b c -> gext a c.
  Proof. intros a b c (A1 & A2 & A3) (B1 & B2 & B3). split; [lia|]. split; [congruence|]. intros i L.
    destruct (A3 i L) as (X & Y). destruct (B3 i ltac:(lia)) as (Z & W). split; congruence. Qed.
  Definition fresh_ok (e:env) (s:st) (g:ghost) : Prop := forall i T, alook (gt g) i = Some T -> i <= gn g /\ (forall r, In r (tanc T) -> r <= gn g) /\ old_w g s (torig T).
  Lemma alpha_ext : forall g g' s w, gext g g' -> old_w g s w -> alpha_w g' w = alpha_w g w.
  Proof. intros g g' s [o|j] (_ & A & B) H; cbn [alpha_w]; [rewrite A; reflexivity|]. cbn in H. destruct (B _ H) as (_ & L). rewrite L. reflexivity. Qed.
  Arguments alpha_ext : clear implicits.
  Lemma al_ext : forall e s g g' i, fresh_ok e s g -> gext g g' -> i <= gn g -> al g' i = al g i.
  Proof. intros e s g g' i F X L. unfold al, torig_of. destruct X as (X1 & X2 & X3). destruct (X3 _ L) as (T & _). rewrite T.
    destruct (alook (gt g) i) as [Ti|] eqn:Q.
    - apply (alpha_ext g g' s); [exact (conj X1 (conj X2 X3))|]. exact (proj2 (proj2 (F _ _ Q))).
    - destruct (alook (ga g') 0) eqn:Z; cbn [alpha_w]; rewrite X2; reflexivity. Qed.
  Arguments al_ext {e s g g'} i.
  Lemma anc_old : forall e s g i r, fresh_ok e s g -> In r (anc_of g i) -> r <= gn g.
  Proof. intros e s g i r F H. unfold anc_of in H. destruct (alook (gt g) i) as [T|] eqn:Q; [|destruct H]. exact (proj1 (proj2 (F _ _ Q)) _ H). Qed.
  Arguments anc_old {e s g i r}.
  Lemma carried_ext : forall e s g g' i n, fresh_ok e s g -> gext g g' -> i <= gn g -> carried g i n -> carried g' i n.
  Proof. intros e s g g' i n F X L H r Hr. destruct X as (_ & _ & X3). destruct (X3 _ L) as (T & _).
    unfold anc_of in Hr. rewrite T in Hr. change (In r (anc_of g i)) in Hr.
    destruct (H r Hr) as (R & Q & D). exists R. split; [|exact D]. destruct (X3 r (anc_old F Hr)) as (T' & _). congruence. Qed.
  Arguments carried_ext {e s g g' i n}.
  Lemma good_ext : forall e s g g' n t x, fresh_ok e s g -> gext g g' -> good g n t x -> good g' n t x.
  Proof. intros e s g g' n t x F X H l M. destruct (H l M) as (i & Q & L & C & J). exists i. split; [exact Q|].
    split; [destruct X; lia|]. split; [exact (carried_ext F X L C)|].
    assert (A : forall o, alpha_w g' (ON o) = alpha_w g (ON o)) by (intro o; destruct X as (_ & Xa & _); cbn [alpha_w]; rewrite Xa; reflexivity).
    assert (B : torig_of g' (Some i) = torig_of g (Some i)).
    { unfold torig_of. destruct X as (_ & _ & X3). destruct (X3 _ L) as (T & _). rewrite T. reflexivity. }
    assert (W : old_w g s (torig_of g (Some i))).
    { unfold torig_of. destruct (alook (gt g) i) as [Ti|] eqn:Qi; [exact (proj2 (proj2 (F _ _ Qi)))|cbn; lia]. }
    rewrite B, (alpha_ext g g' s _ X W), A, (al_ext i F X L). exact J. Qed.
  Arguments good_ext {e s g g' n t x}.

  (** a new token, with the slot [sl] of its own origin where it has one *)
  Lemma newtok_inv : forall e s g sig via x c wf g1 i g2 (sl:option node),
    Inv e s g -> new_tok sig via x c wf g = (g1,i) ->
    g2 = match sl with Some a => setl i a g1 | None => g1 end ->
    (forall a, sl = Some a -> depth_ok a /\ marked a = false) -> old_w g2 s (wf i) ->
    Inv e s g2 /\ gext g g2 /\ gn g2 = i /\ gv g2 = gv g /\ gc g2 = gc g /\ gco g2 = gco g /\ gr g2 = gr g /\
    alook (gt g2) i = Some (mkTok sig (i :: flat_map (anc_of g) via) x c (wf i)) /\
    (forall a, sl = Some a -> alook (gl g2) i = Some a).
  Proof. intros e s g sig via x c wf g1 i g2 sl I N Q Ds Ow. unfold new_tok in N. injection N as <- <-.
    set (i := S (gn g)) in *. set (T0 := mkTok sig (i :: flat_map (anc_of g) via) x c (wf i)).
    assert (P : gn g2 = i /\ ga g2 = ga g /\ gv g2 = gv g /\ gc g2 = gc g /\ gco g2 = gco g /\ gr g2 = gr g /\ gt g2 = aset (gt g) i T0
                /\ gl g2 = match sl with Some a => aset (gl g) i a | None => gl g end).
    { rewrite Q. destruct sl; repeat split; reflexivity. }
    destruct P as (Pn & Pa & Pv & Pc & Pco & Pr & Pt & Pl).
    assert (X : gext g g2).
    { split; [rewrite Pn; unfold i; lia|]. split; [exact Pa|]. intros j L. rewrite Pt, Pl. rewrite alook_aset_.
      destruct (Nat.eqb_spec i j); [unfold i in *; lia|]. split; [reflexivity|].
      destruct sl; [|reflexivity]. rewrite alook_aset_. destruct (Nat.eqb_spec i j); [unfold i in *; lia|reflexivity]. }
    assert (F : fresh_ok e s g) by (exact (ifr I)).
    assert (At : alook (gt g2) i = Some T0) by (rewrite Pt, alook_aset_, Nat.eqb_refl; reflexivity).
    split; [|split; [exact X|split; [exact Pn|split; [exact Pv|split; [exact Pc|split; [exact Pco|split; [exact Pr|split; [exact At|]]]]]]]].
    2: { intros a Sa. rewrite Pl, Sa. rewrite alook_aset_, Nat.eqb_refl. reflexivity. }
    assert (Wm : forall w, old_w g s w -> old_w g2 s w). { intros [o|j] H; cbn in *; [exact H|rewrite Pn; unfold i; lia]. }
    assert (C : forall o q, corig g2 o q = corig g o q) by (intros; unfold corig; rewrite Pco; reflexivity).
    assert (Ct : forall o q, ctok g2 o q = ctok g o q) by (intros; unfold ctok, cells_of; rewrite Pc; reflexivity).
    destruct I as [A B B' D0 D H G J K M Pg Qm]. constructor; rewrite ?Pa, ?Pv, ?Pr; auto.
    - intros v y Hy. exact (good_ext F X (A _ _ Hy)).
    - intros o ob q y Ho Hq. destruct (B _ _ _ _ Ho Hq) as (W0 & Gd). rewrite C, Ct. split; [exact (Wm _ W0)|].
      rewrite (alpha_ext g g2 s _ X W0). exact (good_ext F X Gd).
    - intros ys j y Hy Ni. exact (good_ext F X (D0 _ _ _ Hy Ni)).
    - intros j T Hj. rewrite Pt, alook_aset_ in Hj. destruct (Nat.eqb_spec i j) as [<-|Nj].
      + injection Hj as <-. rewrite Pn. split; [lia|]. split.
        * intros r [<-|Hr]; [lia|]. apply in_flat_map in Hr as (z & _ & Hr). pose proof (anc_old F Hr). unfold i. lia.
        * cbn [torig]. exact Ow.
      + destruct (G _ _ Hj) as (a & b & c0). rewrite Pn. split; [unfold i; lia|]. split; [|exact (Wm _ c0)].
        intros r Hr. pose proof (b r Hr). unfold i. lia.
    - intros j a Hj. rewrite Pl in Hj. destruct sl as [a0|]; [|exact (K _ _ Hj)]. rewrite alook_aset_ in Hj.
      destruct (Nat.eqb_spec i j); [injection Hj as <-; exact (Ds _ eq_refl)|exact (K _ _ Hj)]. Qed.

  (* ---------- a variable is given a value ---------- *)
  Lemma alook_setv : forall g v t u, alook (gv (setv v t g)) u = if Nat.eqb v u then (match t with Some i => Some i | None => alook (gv (setv v t g)) u end) else alook (gv g) u.
  Proof. intros g v t u. unfold setv. cbn [gv]. destruct t as [i|].
    - rewrite alook_aset_. destruct (Nat.eqb v u); reflexivity.
    - destruct (Nat.eqb_spec v u) as [<-|N]; [reflexivity|]. induction (gv g) as [|[a y] r IH]; [reflexivity|]. cbn [adel alook].
      destruct (Nat.eqb_spec a v) as [->|M]; [destruct (Nat.eqb_spec v u); [contradiction|reflexivity]|].
      cbn [alook]. destruct (Nat.eqb a u); [reflexivity|exact IH]. Qed.
  Lemma good_setv : forall g v t n t0 x, good g n t0 x -> good (setv v t g) n t0 x.
  Proof. intros g v t n t0 x H l M. exact (H l M). Qed.
  Lemma inv_setv : forall e s g v t, (forall x, alook (ev e) v = Some x -> good g (V (HVar fr v) 0) t x) ->
    (forall u x, u <> v -> alook (ev e) u = Some x -> good g (V (HVar fr u) 0) (alook (gv g) u) x) ->
    Inv e s g -> Inv e s (setv v t g).
  Proof. intros e s g v t G K I. destruct I as [A B B' C D H F J L M P Q]. constructor; auto.
    intros u x Hu. destruct (Nat.eq_dec v u) as [<-|N].
    - apply good_setv. specialize (G _ Hu). intros l Ml. destruct (G l Ml) as (i & Ti & R). exists i. split; [|exact R].
      rewrite alook_setv, Nat.eqb_refl, Ti. reflexivity.
    - rewrite alook_setv. destruct (Nat.eqb_spec v u); [contradiction|]. apply good_setv. apply K; auto. Qed.
  Lemma inv_set : forall e s g v t x, Inv e s g -> good g (V (HVar fr v) 0) t x -> Inv (env_set e v x) s (setv v t g).
  Proof. intros e s g v t x I G. destruct I as [A B B' C D H F J L M P Q]. constructor; cbn [ev eo eret ewhy decl env_set]; auto.
    intros u y Hu. rewrite alook_aset_ in Hu. destruct (Nat.eqb_spec v u) as [<-|N].
    - injection Hu as <-. apply good_setv. intros l Ml. destruct (G l Ml) as (i & Ti & R). exists i. split; [|exact R].
      rewrite alook_setv, Nat.eqb_refl, Ti. reflexivity.
    - rewrite alook_setv. destruct (Nat.eqb_spec v u); [contradiction|]. apply good_setv. exact (A _ _ Hu). Qed.
  Lemma inv_dead : forall e s g w, Inv e s g -> Inv (env_set e w VDead) s g.
  Proof. intros e s g w [A B B' C D H F J L M P Q]. constructor; cbn [ev eo eret ewhy decl env_set]; auto.
    intros u y Hu. rewrite alook_aset_ in Hu. destruct (Nat.eqb w u); [injection Hu as <-; intros l Ml; discriminate Ml|exact (A _ _ Hu)]. Qed.
  (** an exit, or the end of a block with a label, changes no value *)
  Lemma inv_why : forall e s g w, (forall vs, w = Some (WRet vs) -> eret e = Some vs) -> Inv e s g ->
    Inv (mkEnv7 (ev e) (eo e) (decl e) w (eti e) (ert e)) s g.
  Proof. intros e s g w Hw [A B B' C D H F J L M P Q]. constructor; cbn [ev eo ewhy decl]; auto.
    intros xs i x K. apply C. destruct w as [[vs|k]|]; try discriminate K. injection K as ->. auto. Qed.
  Lemma inv_label : forall l e s g, Inv e s g -> Inv (at_label l e) s g.
  Proof. intros l e s g I. apply inv_why; [apply caught_ret|exact I]. Qed.
  Lemma define_inv : forall e s g v t x e' s', define e v x s = (Some e', s') -> Inv e s g ->
    good g (V (HVar fr v) 0) t (conv (vtk e v) x) -> s' = s /\ Inv e' s (setv v t g).
  Proof. intros e s g v t x e' s' H I G. unfold define in H. destruct (in_force e v); [|unfold mabort in H; discriminate].
    unfold mret in H. injection H as <- <-. split; [reflexivity|]. exact (inv_set I G). Qed.
End I.
End WithTable.

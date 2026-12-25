(** HoldWitness.v -- every hold of the unfolding has itself as its witness, in K or in the callee that placed it. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Check LeadsMap ModuleInline Renaming DepthClosure PathLemma AuxNodes WalkShape WalkKeepsShape CallShape SummaryShape WitnessSplit.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- the chains of blocks ---------- *)
Definition falls (w:facts) : Prop := forall k p, bpar (blook w k) = Some p -> p < k.
Definition anc (w:facts) (i:nat) : list nat := ancestors w (S i) i.
Lemma anc_fuel : forall w, falls w -> forall i f, i < f -> ancestors w f i = anc w i.
Proof. intros w F i. induction i as [i IH] using (well_founded_induction lt_wf). intros f L. unfold anc. destruct f as [|f]; [lia|]. cbn [ancestors].
  destruct (bpar (blook w i)) as [p|] eqn:E; [|reflexivity]. pose proof (F _ _ E) as Lp.
  rewrite (IH p Lp f) by lia. rewrite (IH p Lp i) by lia. reflexivity. Qed.
Lemma anc_step : forall w i, falls w -> anc w i = i :: match bpar (blook w i) with Some p => anc w p | None => [] end.
Proof. intros w i F. unfold anc at 1. cbn [ancestors]. destruct (bpar (blook w i)) as [p|] eqn:E; [|reflexivity].
  rewrite (anc_fuel w F p i (F _ _ E)). reflexivity. Qed.
Lemma blocks_anc : forall w i, falls w -> i <= fnblk w -> blocks_of w i = anc w i.
Proof. intros w i F L. unfold blocks_of. rewrite (anc_fuel w F i (S (fnblk w))); [reflexivity|lia]. Qed.

Lemma pre_blocks : forall x k, blocks_of (with_pre x) k = blocks_of (iw x) k.
Proof. intros x k. unfold blocks_of. change (fnblk (with_pre x)) with (fnblk (iw x)). generalize (S (fnblk (iw x))). intro f. revert k.
  induction f as [|f IH]; intro k; [reflexivity|]. cbn [ancestors]. change (blook (with_pre x) k) with (blook (iw x) k).
  destruct (bpar (blook (iw x) k)); [rewrite IH; reflexivity|reflexivity]. Qed.
Lemma smem_false : forall x l, smem_ x l = false -> ~ In x l.
Proof. intros x l H I. apply smem_In in I. congruence. Qed.
Lemma smem_not : forall x l, ~ In x l -> smem_ x l = false.
Proof. intros x l H. destruct (smem_ x l) eqn:E; [|reflexivity]. apply smem_In in E. contradiction. Qed.
Lemma cov_end_blk : forall w w' c, (forall k, chi_blk c = inl k -> be (blook w k) = be (blook w' k)) -> cov_end w c = cov_end w' c.
Proof. intros w w' c H. unfold cov_end. destruct (chi_blk c) as [k|e]; [rewrite (H k eq_refl); reflexivity|reflexivity]. Qed.

Lemma Forall2_pair_l : forall X Y (R:X -> Y -> Prop) l l', Forall2 R l l' -> forall a, In a l -> exists b, In (a,b) (combine l l').
Proof. intros X Y R l l' H. induction H as [|a b l l' Hab H IH]; intros y I; [destruct I|]. destruct I as [<-|I]; [exists b; left; reflexivity|].
  destruct (IH y I) as (z & Hz). exists z. right. exact Hz. Qed.

Section W.
  Variables (rs:list reg) (w3:facts) (L:list inst).
  Hypothesis HJ : J env0 base0 rs [] w3 L.
  Let wk := close_blk 0 w3.
  Let Sk : Sg env0 base0 rs [] w3 := j_sg _ _ _ _ _ _ HJ.
  Notation P2 := (combine rs L).
  Variable wi : facts.
  Hypothesis Sp : split wi wk L.
  Hypothesis O3k : o3 wk.
  Hypothesis O3x : forall x, In x L -> o3 (iw x).

  (* ---------- the items of K ---------- *)
  Definition CB (k:nat) : Prop := k < fnblk w3 /\ outB rs k.
  Lemma reg_has : forall r x, In (r,x) P2 -> In r rs.
  Proof. intros r x I. exact (in_combine_l _ _ _ _ I). Qed.
  Lemma inst_x : forall r x, In (r,x) P2 -> Inst (fC w3) r x /\ In x L.
  Proof. exact (inst_of rs w3 L HJ). Qed.
  Lemma K_reg : forall r x, In (r,x) P2 -> (1 <= p0 r /\ p0 r <= p1 r /\ p1 r <= fpos w3) /\ (1 <= b0 r /\ b1 r <= fnblk w3).
  Proof. intros r x I. pose proof (g_reg _ _ _ _ _ Sk r (reg_has r x I)) as G. cbn in G. lia. Qed.
  Lemma one_blk : 1 <= fnblk w3.
  Proof. pose proof (g_cnt _ _ _ _ _ Sk) as C. cbn in C. lia. Qed.
  Lemma CB0 : CB 0.
  Proof. split; [pose proof one_blk; lia|]. intros r I. pose proof (g_reg _ _ _ _ _ Sk r I) as G. cbn in G. lia. Qed.
  Lemma pb_CB : forall k, pb env0 base0 rs w3 k -> CB k.
  Proof. intros k H. split; [exact (pb_lt _ _ _ _ _ _ Sk H)|exact (proj2 H)]. Qed.

  Lemma wk_look : forall k, k <> 0 -> alook_ (fblk wk) k = alook_ (fblk w3) k.
  Proof. intros k N. unfold wk. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb 0 k) eqn:E; [apply Nat.eqb_eq in E; congruence|reflexivity]. Qed.
  Lemma wk_blook : forall k, k <> 0 -> blook wk k = blook w3 k.
  Proof. intros k N. unfold blook. rewrite (wk_look k N). reflexivity. Qed.
  Lemma wk_blook0 : bpar (blook wk 0) = None /\ be (blook wk 0) = fpos w3.
  Proof. assert (E : blook wk 0 = mkB (bpar (blook w3 0)) (bloop (blook w3 0)) (bs (blook w3 0)) (fpos w3)) by reflexivity.
    rewrite E. cbn [bpar be]. rewrite (blook_base env0 base0 rs [] w3 0 Sk) by (cbn; lia). split; reflexivity. Qed.
  Lemma K_blk : forall k, CB k -> (forall p, bpar (blook wk k) = Some p -> p < k /\ CB p) /\
                                  (forall r x, In (r,x) P2 -> be (blook wk k) < p0 r \/ p1 r <= be (blook wk k)).
  Proof. intros k [Lk Ok]. destruct (Nat.eq_dec k 0) as [->|N].
    - destruct wk_blook0 as [A B]. split; [intros p Q; rewrite A in Q; discriminate Q|]. intros r x I. rewrite B. right. exact (proj2 (proj2 (proj1 (K_reg r x I)))).
    - rewrite (wk_blook k N). assert (K : fnblk base0 <= k < fnblk w3) by (cbn; lia).
      destruct (g_blk _ _ _ _ _ Sk k K Ok) as (_ & (p & P1 & Pl & Pp) & _ & [[]|(_ & T & _)]). split.
      + intros q Q. rewrite P1 in Q. injection Q as <-. split; [exact Pl|]. destruct Pp as [Pp|[_ Pp]]; [exact (pb_CB _ Pp)|cbn in Pp; rewrite Pp; exact CB0].
      + intros r x I. exact (T r (reg_has r x I)). Qed.
  Lemma K_nolook : forall k, fnblk w3 <= k -> alook_ (fblk wk) k = None.
  Proof. intros k H. pose proof one_blk. rewrite wk_look by lia. apply alook_none. intros bl I. destruct (g_B _ _ _ _ _ Sk) as (n & E & G).
    rewrite E in I. apply in_app_iff in I as [I|I]; [destruct (G _ _ I); lia|]. cbn in I. destruct I as [I|[]]. injection I as I _. lia. Qed.

  (* ---------- the items of a callee ---------- *)
  Definition inb (r:reg) (k:nat) : Prop := b0 r <= k < b1 r.
  Lemma x_data' : forall r x, In (r,x) P2 -> exists w1, Sg (envx w1 x (rpar r)) (strip w1) [] [] (iw x) /\ rpar r < b0 r /\
    p0 r = fpos w1 /\ p1 r = fpos (iw x) /\ c0 r = length (fA w1) /\ c1 r = length (fA (iw x)) /\
    b0 r = fnblk w1 /\ b1 r = fnblk (iw x) /\ m0 r = fnf w1 /\ m1 r = fnf (iw x) /\
    ipre x = forever (pred (fpos w1)) HStat :: forever (pred (fpos w1)) (iR x) :: map (fun pa => forever (pred (fpos w1)) (snd pa)) (iA x).
  Proof. intros r x I. destruct (x_data rs w3 L HJ r x I) as (w1 & b & S & Lb & -> & D). exists w1. split; [exact S|].
    destruct D as (A & B & C & D & E & F & G & H & K). rewrite E. repeat split; assumption. Qed.
  Lemma x_nolook : forall r x k, In (r,x) P2 -> ~ inb r k -> alook_ (fblk (iw x)) k = None.
  Proof. intros r x k I N. destruct (x_data' r x I) as (w1 & S & _ & _ & _ & _ & _ & E0 & E1 & _). apply alook_none. intros bl Ib.
    destruct (g_B _ _ _ _ _ S) as (n & E & G). cbn [fblk strip] in E. rewrite app_nil_r in E. rewrite E in Ib. destruct (G _ _ Ib) as [K _].
    apply N. unfold inb. rewrite E0, E1. exact K. Qed.
  Lemma x_blk : forall r x k, In (r,x) P2 -> inb r k ->
    (exists p, bpar (blook (iw x) k) = Some p /\ p < k /\ (inb r p \/ (k = b0 r /\ p = rpar r))) /\
    alook_ (fblk (iw x)) k <> None /\ blook wi k = blook (iw x) k.
  Proof. intros r x k I K. destruct (x_data' r x I) as (w1 & S & Lb & _ & _ & _ & _ & E0 & E1 & _).
    assert (K' : fnblk (strip w1) <= k < fnblk (iw x)) by (unfold inb in K; cbn; lia).
    destruct (g_blk _ _ _ _ _ S k K') as (A & (p & P1 & Pl & Pp) & _); [intros ? []|]. split; [|split; [exact A|]].
    - exists p. split; [exact P1|split; [exact Pl|]]. destruct Pp as [[[[]|Pp] _]|[Q Pp]].
      + left. unfold inb. rewrite E0, E1. exact Pp.
      + right. split; [rewrite E0; exact Q|exact Pp].
    - unfold blook at 2. destruct (alook_ (fblk (iw x)) k) as [bl|] eqn:Q; [|destruct (A eq_refl)].
      exact (sp_blk Sp x k (proj2 (inst_x r x I)) Q). Qed.
  Lemma reg_dec : forall k, (exists r x, In (r,x) P2 /\ inb r k) \/ (outB rs k /\ forall x, In x L -> alook_ (fblk (iw x)) k = None).
  Proof. intro k.
    assert (D : (exists r x, In (r,x) P2 /\ inb r k) \/ (forall r x, In (r,x) P2 -> ~ inb r k)).
    { generalize (combine rs L). intro l. induction l as [|[r x] l IH]; [right; intros ? ? []|].
      destruct (le_lt_dec (b0 r) k) as [A|A].
      - destruct (le_lt_dec (b1 r) k) as [B|B].
        + destruct IH as [(r' & x' & I & K)|N]; [left; exists r', x'; split; [right; exact I|exact K]|right; intros r' x' [Q|Q]].
          * injection Q as <- <-. unfold inb. lia.
          * exact (N _ _ Q).
        + left. exists r, x. split; [left; reflexivity|split; assumption].
      - destruct IH as [(r' & x' & I & K)|N]; [left; exists r', x'; split; [right; exact I|exact K]|right; intros r' x' [Q|Q]].
        * injection Q as <- <-. unfold inb. lia.
        * exact (N _ _ Q). }
    destruct D as [D|D]; [left; exact D|right]. split.
    - intros r I. assert (Q : exists x, In (r,x) P2) by exact (Forall2_pair_l _ _ _ _ _ (j_inst _ _ _ _ _ _ HJ) r I).
      destruct Q as (x & Q). pose proof (D r x Q) as N. unfold inb in N. lia.
    - intros x Ix. destruct (pair_of rs w3 L HJ x Ix) as (r & I). exact (x_nolook r x k I (D r x I)). Qed.
  (** outside the callees the unfolding has the blocks of K *)
  Lemma wi_out : forall k, (forall x, In x L -> alook_ (fblk (iw x)) k = None) -> blook wi k = blook wk k.
  Proof. intros k H. exact (sp_blk_k Sp k H). Qed.
  Lemma wi_CB : forall k, CB k -> blook wi k = blook wk k.
  Proof. intros k [_ O]. apply wi_out. intros x Ix. destruct (pair_of rs w3 L HJ x Ix) as (r & I). apply (x_nolook r x k I).
    intros [A B]. destruct (O r (reg_has r x I)); lia. Qed.

  Lemma falls_i : falls wi.
  Proof. intros k p Q. destruct (reg_dec k) as [(r & x & I & K)|[O N]].
    - destruct (x_blk r x k I K) as ((q & P1 & Pl & _) & _ & E). rewrite E, P1 in Q. injection Q as <-. exact Pl.
    - rewrite (wi_out k N) in Q. destruct (le_lt_dec (fnblk w3) k) as [H|H].
      + unfold blook in Q. rewrite (K_nolook k H) in Q. discriminate Q.
      + exact (proj1 (proj1 (K_blk k (conj H O)) p Q)). Qed.
  Lemma falls_k : falls wk.
  Proof. intros k p Q. destruct (le_lt_dec (fnblk w3) k) as [H|H].
    - unfold blook in Q. rewrite (K_nolook k H) in Q. discriminate Q.
    - destruct (reg_dec k) as [(r & x & I & K)|[O _]].
      + pose proof one_blk. assert (N : k <> 0) by (destruct (K_reg r x I) as [_ A]; unfold inb in K; lia).
        rewrite (wk_blook k N) in Q. unfold blook in Q. destruct (alook_ (fblk w3) k) as [bl|] eqn:E; [|discriminate Q].
        apply alook_in in E. destruct (g_B _ _ _ _ _ Sk) as (n & En & G). rewrite En in E. apply in_app_iff in E as [E|E].
        * destruct (G _ _ E) as [_ Ok]. destruct (Ok r (reg_has r x I)); unfold inb in K; lia.
        * cbn in E. destruct E as [E|[]]. injection E as E _. congruence.
      + exact (proj1 (proj1 (K_blk k (conj H O)) p Q)). Qed.
  Lemma falls_x : forall r x, In (r,x) P2 -> falls (iw x).
  Proof. intros r x I k p Q. destruct (le_lt_dec (b0 r) k) as [A|A]; [destruct (le_lt_dec (b1 r) k) as [B|B]|].
    - unfold blook in Q. rewrite (x_nolook r x k I) in Q by (unfold inb; lia). discriminate Q.
    - destruct (x_blk r x k I (conj A B)) as ((q & P1 & Pl & _) & _). rewrite P1 in Q. injection Q as <-. exact Pl.
    - unfold blook in Q. rewrite (x_nolook r x k I) in Q by (unfold inb; lia). discriminate Q. Qed.

  Lemma anc_CB : forall k, CB k -> anc wi k = anc wk k /\ (forall c, In c (anc wk k) -> CB c).
  Proof. intros k. induction k as [k IH] using (well_founded_induction lt_wf). intro C.
    rewrite (anc_step wi k falls_i), (anc_step wk k falls_k). rewrite (wi_CB k C).
    destruct (bpar (blook wk k)) as [p|] eqn:E.
    - destruct (proj1 (K_blk k C) p E) as [Lp Cp]. destruct (IH p Lp Cp) as [A B]. split; [rewrite A; reflexivity|].
      intros c [<-|I]; [exact C|exact (B c I)].
    - split; [reflexivity|]. intros c [<-|[]]; exact C. Qed.
  Lemma anc_x : forall r x, In (r,x) P2 -> forall k, inb r k -> exists l, anc wi k = l ++ anc wi (rpar r) /\
    anc (iw x) k = l ++ anc (iw x) (rpar r) /\ (forall c, In c l -> inb r c).
  Proof. intros r x I k. induction k as [k IH] using (well_founded_induction lt_wf). intro K.
    destruct (x_blk r x k I K) as ((p & P1 & Pl & Pp) & _ & E).
    rewrite (anc_step wi k falls_i), (anc_step (iw x) k (falls_x r x I)). rewrite E, P1.
    destruct Pp as [Pp|[_ ->]].
    - destruct (IH p Pl Pp) as (l & A & B & C). exists (k :: l). rewrite A, B. split; [reflexivity|split; [reflexivity|]].
      intros c [<-|Ic]; [exact K|exact (C c Ic)].
    - exists [k]. split; [reflexivity|split; [reflexivity|]]. intros c [<-|[]]; exact K. Qed.
  Lemma anc_par : forall r x, In (r,x) P2 -> anc (iw x) (rpar r) = [rpar r].
  Proof. intros r x I. destruct (x_data' r x I) as (w1 & _ & Lb & _). rewrite (anc_step (iw x) _ (falls_x r x I)).
    unfold blook. rewrite (x_nolook r x (rpar r) I) by (unfold inb; lia). reflexivity. Qed.

  (* ---------- holds, accesses, ends ---------- *)
  Definition hb (f:nat -> Prop) (b:base) : Prop := b = BStat \/ (exists n v, b = BVar n v /\ f n) \/ (exists n o, b = BObj n o /\ f n).
  Lemma K_base : forall b, baseok env0 base0 rs w3 b -> hb (cf rs) b.
  Proof. intros b [H|[(f & v & E & P)|(f & o & E & P)]]; [left; exact H|right; left; exists f, v|right; right; exists f, o];
    (split; [exact E|]); destruct P as [P|[P Q]]; [left; exact P|right; split; [cbn in P; lia|exact Q]|left; exact P|right; split; [cbn in P; lia|exact Q]]. Qed.
  Lemma K_hold : forall h, In h (fH wk) -> CB (hblk h) /\ pN env0 base0 rs w3 (hnode h) /\ hb (cf rs) (hbase h) /\ ~ dumb (hbase h) /\
    (forall bo so, hborn h = Some (bo,so) -> CB bo) /\ (ng (hnode h) = TV \/ (nd (hnode h) <> 0 /\ In (hnode h, at_tag TV (hnode h)) (fE_ wk))).
  Proof. intros h H. destruct (g_H _ _ _ _ _ Sk) as (n & E & G). change (fH wk) with (fH w3) in H. rewrite E in H. cbn in H.
    destruct (G h H) as (A & B & C & D & F & K & _). split; [exact (pb_CB _ A)|]. split; [exact B|]. split; [exact (K_base _ C)|]. split; [exact D|].
    split; [intros bo so Q; exact (pb_CB _ (F bo so Q))|exact K]. Qed.
  Lemma K_hpos : forall h, In h (fH wk) -> outA rs (hpos h).
  Proof. intros h H. destruct (g_H _ _ _ _ _ Sk) as (n & E & G). change (fH wk) with (fH w3) in H. rewrite E in H. cbn in H.
    destruct (G h H) as (_ & _ & _ & _ & _ & _ & _ & _ & K). exact K. Qed.
  Lemma x_hb : forall r x w1 bb b, m0 r = fnf w1 -> m1 r = fnf (iw x) -> baseok (envx w1 x bb) (strip w1) [] (iw x) b -> hb (xf r) b.
  Proof. intros r x w1 bb b M0 M1 [H|[(f & v & E & P)|(f & o & E & P)]]; [left; exact H|right; left; exists f, v|right; right; exists f, o];
    (split; [exact E|]); destruct P as [[]|[P _]]; unfold xf; cbn in P; lia. Qed.
  Lemma x_hold : forall r x h, In (r,x) P2 -> In h (fH (iw x)) ->
    inb r (hblk h) /\ (int (r,x) (hnode h).(nh) \/ vis (r,x) (hnode h) \/ aux0 (hnode h)) /\ hb (xf r) (hbase h) /\ ~ dumb (hbase h) /\
    (forall bo so, hborn h = Some (bo,so) -> inb r bo) /\ (ng (hnode h) = TV \/ (nd (hnode h) <> 0 /\ In (hnode h, at_tag TV (hnode h)) (fE_ (iw x)))).
  Proof. intros r x h I H. destruct (x_data' r x I) as (w1 & S & _ & _ & _ & _ & _ & E0 & E1 & M0 & M1 & _).
    destruct (g_H _ _ _ _ _ S) as (n & E & G). cbn [fH strip app] in E. rewrite E in H. destruct (G h H) as (A & B & C & D & F & K & _).
    assert (Ib : forall k, pb (envx w1 x (rpar r)) (strip w1) [] (iw x) k -> inb r k).
    { intros k [[[]|P] _]. unfold inb. rewrite E0, E1. exact P. }
    split; [exact (Ib _ A)|]. split; [exact (x_node r x w1 (rpar r) _ M0 M1 B)|]. split; [exact (x_hb r x w1 (rpar r) _ M0 M1 C)|].
    split; [exact D|]. split; [intros bo so Q; exact (Ib _ (F bo so Q))|exact K]. Qed.

  Lemma x_hpos : forall r x h, In (r,x) P2 -> In h (fH (iw x)) -> p0 r <= hpos h <= p1 r.
  Proof. intros r x h I H. destruct (x_data' r x I) as (w1 & S & _ & E0 & E1 & _).
    destruct (g_H _ _ _ _ _ S) as (n & E & G). cbn [fH strip app] in E. rewrite E in H. destruct (G h H) as (_ & _ & _ & _ & _ & _ & A & B & _). cbn [strip fpos] in A. lia. Qed.

  Lemma K_acc : forall i a, nth_error (fA wk) i = Some a -> dumb (abase a) \/
    (outI rs i /\ outA rs (apos a) /\ hb (cf rs) (abase a)).
  Proof. intros i a H. destruct (g_A _ _ _ _ _ Sk) as (n & E & G). change (fA wk) with (fA w3) in H. rewrite E in H. cbn in H.
    destruct (G i a H) as [D|(A & _ & _ & _ & B & C)]; [left; exact D|right]. split; [exact A|split; [exact B|exact (K_base _ C)]]. Qed.
  Lemma x_acc : forall r x i a, In (r,x) P2 -> nth_error (fA (iw x)) i = Some a -> dumb (abase a) \/
    (c0 r <= i < c1 r /\ hb (xf r) (abase a)).
  Proof. intros r x i a I H. destruct (x_data' r x I) as (w1 & S & _ & _ & _ & C0 & C1 & _ & _ & M0 & M1 & _).
    destruct (g_A _ _ _ _ _ S) as (n & E & G). cbn [fA strip] in E. rewrite E in H.
    destruct (Nat.lt_ge_cases i (length (fA w1))) as [Q|Q].
    - left. rewrite nth_error_app1 in H by (rewrite repeat_length; exact Q). apply nth_error_In in H. apply repeat_spec in H. rewrite H. apply dumb_999.
    - rewrite nth_error_app2 in H by (rewrite repeat_length; exact Q). apply G in H. cbn [fA strip] in H. rewrite repeat_length in H.
      replace (length (fA w1) + (i - length (fA w1))) with i in H by lia. destruct H as [D|(_ & A & _ & _ & _ & B)]; [left; exact D|right].
      rewrite C0, C1. split; [lia|exact (x_hb r x w1 (rpar r) _ M0 M1 B)]. Qed.
  Lemma x_acc_pos : forall r x i a, In (r,x) P2 -> nth_error (fA (iw x)) i = Some a -> ~ dumb (abase a) -> p0 r <= apos a.
  Proof. intros r x i a I H Na. destruct (x_data' r x I) as (w1 & S & _ & P0 & _).
    destruct (g_A _ _ _ _ _ S) as (n & E & G). cbn [fA strip] in E. rewrite E in H.
    destruct (Nat.lt_ge_cases i (length (fA w1))) as [Q|Q].
    - exfalso. apply Na. rewrite nth_error_app1 in H by (rewrite repeat_length; exact Q). apply nth_error_In in H. apply repeat_spec in H. rewrite H. apply dumb_999.
    - rewrite nth_error_app2 in H by (rewrite repeat_length; exact Q). apply G in H. destruct H as [D|(_ & _ & A & _)]; [contradiction|].
      cbn [strip fpos] in A. lia. Qed.
  Lemma x_acc_end : forall r x i a, In (r,x) P2 -> nth_error (fA (iw x)) i = Some a -> ~ dumb (abase a) -> apos a <= p1 r.
  Proof. intros r x i a I H Na. destruct (x_data' r x I) as (w1 & S & _ & P0 & P1 & _).
    destruct (g_A _ _ _ _ _ S) as (n & E & G). cbn [fA strip] in E. rewrite E in H.
    destruct (Nat.lt_ge_cases i (length (fA w1))) as [Q|Q].
    - exfalso. apply Na. rewrite nth_error_app1 in H by (rewrite repeat_length; exact Q). apply nth_error_In in H. apply repeat_spec in H. rewrite H. apply dumb_999.
    - rewrite nth_error_app2 in H by (rewrite repeat_length; exact Q). apply G in H. destruct H as [D|(_ & _ & _ & A & _)]; [contradiction|]. lia. Qed.
  Lemma K_end : forall i o, alook_ (fend wk) i = Some o -> outI rs i /\ CB (fst o).
  Proof. intros i o H. apply alook_in in H. destruct (g_D _ _ _ _ _ Sk) as (n & E & G). change (fend wk) with (fend w3) in H. rewrite E in H. cbn in H.
    rewrite app_nil_r in H. destruct (G _ H) as (A & _ & B). split; [exact A|exact (pb_CB _ B)]. Qed.
  Lemma x_end : forall r x i o, In (r,x) P2 -> alook_ (fend (iw x)) i = Some o -> c0 r <= i < c1 r /\ inb r (fst o).
  Proof. intros r x i o I H. apply alook_in in H. destruct (x_data' r x I) as (w1 & S & _ & _ & _ & C0 & C1 & E0 & E1 & _).
    destruct (g_D _ _ _ _ _ S) as (n & E & G). cbn [fend strip] in E. rewrite app_nil_r in E. rewrite E in H.
    destruct (G _ H) as (_ & A & [[[]|B] _]). cbn [fA strip] in A. rewrite repeat_length in A. cbn [fst] in *.
    split; [rewrite C0, C1; exact A|unfold inb; rewrite E0, E1; exact B]. Qed.

  (** two places: the same frame of a callee, the same callee *)
  Lemma same_x : forall f r x r' y, In (r,x) P2 -> In (r',y) P2 -> xf r f -> xf r' f -> (r,x) = (r',y).
  Proof. exact (xf_one rs w3 L HJ). Qed.
  Lemma idx_x : forall i r x r' y, In (r,x) P2 -> In (r',y) P2 -> c0 r <= i < c1 r -> c0 r' <= i < c1 r' -> (r,x) = (r',y).
  Proof. intros i r x r' y I J0 A B. destruct (apart rs w3 L HJ r x r' y I J0) as [E|[E|E]]; [exact E| |]; destruct E as (_ & E & _); lia. Qed.

  Lemma strong_stat : forall i a h, nth_error (fA wi) i = Some a -> may_disturb h a -> hb (fun _ => True) (hbase h) ->
    (hbase h = BStat -> kx (htr h) = false) -> hbase h <> BStat.
  Proof. intros i a h Ha [Ov St] _ Ex E. unfold s4_overlap in Ov. apply andb_true_iff in Ov as [Ov _]. rewrite E in Ov.
    assert (Ab : abase a = BStat) by (destruct (abase a); try discriminate Ov; reflexivity).
    assert (W : weak (amode a) = true).
    { destruct (sp_acc Sp i Ha) as [Q|(x & Ix & Q)]; [exact (proj1 O3k i a Q Ab)|exact (proj1 (O3x x Ix) i a Q Ab)]. }
    pose proof (Ex E) as Nx. unfold clash in St. destruct (amode a); try discriminate W; try discriminate St.
    - congruence.
    - destruct (one_exclusive_true _ _ St) as [Q|Q]; [discriminate Q|congruence].
    - destruct (one_exclusive_true _ _ St) as [Q|Q]; [discriminate Q|congruence]. Qed.
  Lemma overlap_base : forall h a, may_disturb h a -> abase a = hbase h.
  Proof. intros h a [Ov _]. unfold s4_overlap in Ov. apply andb_true_iff in Ov as [Ov _].
    destruct (abase a), (hbase h); try discriminate Ov; try reflexivity; cbn in Ov; apply andb_true_iff in Ov as [A B];
    apply Nat.eqb_eq in A, B; congruence. Qed.

  (** an access that can disturb a hold of K is an access of K, and its end is K's *)
  Lemma K_access : forall h i a, hb (cf rs) (hbase h) -> ~ dumb (hbase h) -> (hbase h = BStat -> kx (htr h) = false) ->
    nth_error (fA wi) i = Some a -> may_disturb h a ->
    nth_error (fA wk) i = Some a /\ outI rs i /\ outA rs (apos a) /\ alook_ (fend wk) i = alook_ (fend wi) i.
  Proof. intros h i a Hb Nd Ex Ha M.
    assert (Ns : hbase h <> BStat).
    { apply (strong_stat i a h Ha M); [|exact Ex]. destruct Hb as [H|[(n & v & H & _)|(n & o & H & _)]];
        [left; exact H|right; left; exists n, v; auto|right; right; exists n, o; auto]. }
    pose proof (overlap_base h a M) as Ab.
    assert (K : nth_error (fA wk) i = Some a).
    { destruct (sp_acc Sp i Ha) as [Q|(x & Ix & Q)]; [exact Q|]. exfalso. destruct (pair_of rs w3 L HJ x Ix) as (r & I).
      destruct (x_acc r x i a I Q) as [D|(_ & B)]; [rewrite Ab in D; contradiction|]. rewrite Ab in B.
      destruct Hb as [H|[(n & v & H & C)|(n & o & H & C)]]; [contradiction| |]; rewrite H in B;
        destruct B as [B|[(m & z & B & D)|(m & z & B & D)]]; try discriminate B; injection B as <- <-; exact (cf_xf rs L n r x C I D). }
    split; [exact K|]. destruct (K_acc i a K) as [D|(A & B & _)]; [rewrite Ab in D; contradiction|]. split; [exact A|split; [exact B|]].
    assert (Nx : forall x o, In x L -> alook_ (fend (iw x)) i <> Some o).
    { intros x o Ix Q. destruct (pair_of rs w3 L HJ x Ix) as (r & I). destruct (x_end r x i o I Q) as [C _].
      destruct (A r (reg_has r x I)); lia. }
    destruct (alook_ (fend wi) i) as [o|] eqn:E.
    - apply (sp_end Sp) in E as [E|(x & Ix & E)]; [exact E|]. destruct (Nx x o Ix E).
    - destruct (alook_ (fend wk) i) as [o|] eqn:E'; [|reflexivity].
      assert (alook_ (fend wi) i = Some o) by (apply (sp_end Sp); left; exact E'). congruence. Qed.
  (** an access that can disturb a hold of a callee is an access of that callee *)
  Lemma x_access : forall r x h i a, In (r,x) P2 -> hb (xf r) (hbase h) -> ~ dumb (hbase h) -> (hbase h = BStat -> kx (htr h) = false) ->
    nth_error (fA wi) i = Some a -> may_disturb h a ->
    nth_error (fA (iw x)) i = Some a /\ alook_ (fend (iw x)) i = alook_ (fend wi) i.
  Proof. intros r x h i a I Hb Nd Ex Ha M.
    assert (Ns : hbase h <> BStat).
    { apply (strong_stat i a h Ha M); [|exact Ex]. destruct Hb as [H|[(n & v & H & _)|(n & o & H & _)]];
        [left; exact H|right; left; exists n, v; auto|right; right; exists n, o; auto]. }
    pose proof (overlap_base h a M) as Ab.
    assert (K : nth_error (fA (iw x)) i = Some a).
    { destruct (sp_acc Sp i Ha) as [Q|(y & Iy & Q)].
      - exfalso. destruct (K_acc i a Q) as [D|(_ & _ & B)]; [rewrite Ab in D; contradiction|]. rewrite Ab in B.
        destruct Hb as [H|[(n & v & H & C)|(n & o & H & C)]]; [contradiction| |]; rewrite H in B;
          destruct B as [B|[(m & z & B & D)|(m & z & B & D)]]; try discriminate B; injection B as <- <-; exact (cf_xf rs L n r x D I C).
      - destruct (pair_of rs w3 L HJ y Iy) as (r' & J0). destruct (x_acc r' y i a J0 Q) as [D|(_ & B)]; [rewrite Ab in D; contradiction|]. rewrite Ab in B.
        assert (E : (r,x) = (r',y)).
        { destruct Hb as [H|[(n & v & H & C)|(n & o & H & C)]]; [contradiction| |]; rewrite H in B;
            destruct B as [B|[(m & z & B & D)|(m & z & B & D)]]; try discriminate B; injection B as <- <-; exact (same_x n r x r' y I J0 C D). }
        injection E as _ <-. exact Q. }
    split; [exact K|]. destruct (x_acc r x i a I K) as [D|(C & _)]; [rewrite Ab in D; contradiction|].
    assert (Nk : forall o, alook_ (fend wk) i <> Some o).
    { intros o Q. destruct (K_end i o Q) as [A _]. destruct (A r (reg_has r x I)); lia. }
    assert (Ny : forall y o, In y L -> alook_ (fend (iw y)) i = Some o -> alook_ (fend (iw x)) i = Some o).
    { intros y o Iy Q. destruct (pair_of rs w3 L HJ y Iy) as (r' & J0). destruct (x_end r' y i o J0 Q) as [C' _].
      pose proof (idx_x i r x r' y I J0 C C') as E. injection E as _ <-. exact Q. }
    destruct (alook_ (fend wi) i) as [o|] eqn:E.
    - apply (sp_end Sp) in E as [E|(y & Iy & E)]; [destruct (Nk o E)|]. exact (Ny y o Iy E).
    - destruct (alook_ (fend (iw x)) i) as [o|] eqn:E'; [|reflexivity].
      assert (alook_ (fend wi) i = Some o) by (apply (sp_end Sp); right; exists x; split; [exact (proj2 (inst_x r x I))|exact E']). congruence. Qed.

  (* ---------- lifetimes ---------- *)
  (** what [c] and [c'] share of blocks gives [dom] *)
  Lemma dom_same : forall w0 h c,
    (forall k, chi_blk c = inl k -> be (blook wi k) = be (blook w0 k)) ->
    (forall bo so, hborn h = Some (bo,so) -> be (blook wi bo) = be (blook w0 bo)) ->
    (relevant wi h -> forall b, In b (blocks_of wi (hblk h)) -> bloop (blook wi b) = true -> born_within wi h b = false ->
        bs (blook wi b) = bs (blook w0 b) /\ be (blook wi b) = be (blook w0 b)) ->
    (forall i a o, nth_error (fA wi) i = Some a -> may_disturb h a -> alook_ (fend wi) i = Some o -> be (blook wi (fst o)) = be (blook w0 (fst o))) ->
    dom wi w0 h c c.
  Proof. intros w0 h c A B C D. pose proof (cov_end_blk wi w0 c A) as E. constructor.
    - intros i a _ _. rewrite E. auto.
    - intros bo so Q. rewrite E, (B bo so Q). auto.
    - intros R b I Lp N. destruct (C R b I Lp N) as [C1 C2]. rewrite E, C1, C2. auto.
    - intros i a o Ha M F. rewrite E, (D i a o Ha M F). auto.
    - intros i a _ _ Lc _. exact Lc. Qed.
  (** a lifetime that does not end covers all *)
  Lemma dom_forever : forall w0 h c c', cov_end w0 c = (None,None) ->
    (forall i a, nth_error (fA wi) i = Some a -> may_disturb h a -> cov_lo c' <= apos a -> reaches (fst (cov_end wi c')) (apos a) = true -> cov_lo c <= apos a) ->
    dom wi w0 h c c'.
  Proof. intros w0 h c c' E Lo0. constructor; [| | | |exact Lo0].
    - intros. rewrite E. reflexivity.
    - intros. rewrite E. reflexivity.
    - intros. right. rewrite E. reflexivity.
    - intros i a o _ _ _ H. rewrite E in H. discriminate H. Qed.

  (* ---------- covers ---------- *)
  Lemma K_cover : forall c, In c (fC wk) -> (forall r x, In (r,x) P2 -> ~ int (r,x) (chid c)) /\ (forall k, chi_blk c = inl k -> CB k).
  Proof. intros c H. destruct (g_C _ _ _ _ _ Sk) as (n & E & G). change (fC wk) with (fC w3) in H. rewrite E in H. apply in_app_iff in H as [H|H].
    - cbn in H. destruct H as [<-|[<-|[]]]; (split; [intros r x _ (f & Q & _); discriminate Q|intros k Q; discriminate Q]).
    - destruct (G c H) as (_ & (f & Ef & Pf) & T). split.
      + intros r x I (f' & Ef' & X). assert (f' = f) by congruence. subst f'.
        assert (C : cf rs f). { destruct Pf as [Pf|[Pf Q]]; [left; exact Pf|right; split; [cbn in Pf; lia|exact Q]]. }
        exact (cf_xf rs L f r x C I X).
      + intros k Q. rewrite Q in T. exact (pb_CB _ T). Qed.
  Lemma HStat_cover : In (mkC HStat 0 (inr None) None) (fC wk).
  Proof. destruct (g_C _ _ _ _ _ Sk) as (n & E & _). change (fC wk) with (fC w3). rewrite E. apply in_app_iff. left. left. reflexivity. Qed.
  Lemma x_cover : forall r x c, In (r,x) P2 -> In c (fC (iw x)) -> p0 r <= clo c /\ int (r,x) (chid c) /\
    (forall k, chi_blk c = inl k -> inb r k) /\ fst (cov_end wi c) <> None /\ (forall e, fst (cov_end wi c) = Some e -> e < p1 r).
  Proof. intros r x c I H. destruct (x_data' r x I) as (w1 & S & _ & P0 & P1 & _ & _ & E0 & E1 & M0 & M1 & _).
    destruct (g_C _ _ _ _ _ S) as (n & E & G). cbn [fC strip app] in E. pose proof H as H'. rewrite E in H'.
    destruct (G c H') as (A & (f & Ef & Pf) & T). cbn [envx e_fl] in A, T. split; [rewrite P0; exact A|]. split.
    { exists f. split; [exact Ef|]. unfold xf. cbn [fst]. destruct Pf as [[]|[Pf _]]. cbn in Pf. lia. }
    assert (Ib : forall k, chi_blk c = inl k -> inb r k).
    { intros k Q. rewrite Q in T. destruct T as [[[]|T] _]. unfold inb. rewrite E0, E1. exact T. }
    split; [exact Ib|].
    assert (W1 : 0 < fpos w1).
    { destruct (K_reg r x I) as [[A0 _] _]. rewrite P0 in A0. lia. }
    unfold cov_end. cbn [fst]. destruct (chi_blk c) as [k|[e|]] eqn:Q.
    - split; [discriminate|]. intros e Ee. injection Ee as <-. destruct (x_blk r x k I (Ib k eq_refl)) as (_ & _ & Eb). rewrite Eb.
      assert (K : fnblk (strip w1) <= k < fnblk (iw x)). { pose proof (Ib k eq_refl) as Z. unfold inb in Z. cbn. lia. }
      destruct (g_blk _ _ _ _ _ S k K) as (_ & _ & _ & [[]|[Lt _]]); [intros ? []|]. rewrite P1. exact Lt.
    - split; [discriminate|]. intros e' Ee. injection Ee as <-. exact (i_ends _ _ _ (proj1 (inst_x r x I)) c e H Q).
    - lia. Qed.
  Lemma x_pre : forall r x h, In (r,x) P2 -> In h (map snd (iA x) ++ [iR x]) \/ h = HStat ->
    In (forever (pred (p0 r)) h) (fC (with_pre x)).
  Proof. intros r x h I H. destruct (x_data' r x I) as (w1 & _ & _ & Pe & _ & _ & _ & _ & _ & _ & _ & Ep).
    rewrite Pe. unfold with_pre. cbn [fC]. apply in_app_iff. left. rewrite Ep. destruct H as [H | ->]; [|left; reflexivity].
    apply in_app_iff in H as [H|[<-|[]]]; [|right; left; reflexivity]. right. right. apply in_map_iff in H as (p & <- & Ip).
    apply in_map_iff. exists p. split; [reflexivity|exact Ip]. Qed.

  Hypothesis R11 : forall x, In x L -> s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x).

  (** what a caller node reaches in the unfolding, at a content node *)
  Lemma reach_content : forall s m, (forall r x, In (r,x) P2 -> ~ int (r,x) (nh s)) -> ~ aux0 s -> content m -> depends (fE_ wi) s m ->
    ((forall r x, In (r,x) P2 -> ~ int (r,x) (nh m)) /\ depends (fE_ wk) s m) \/
    (exists r x u, In (r,x) P2 /\ int (r,x) (nh m) /\ vis (r,x) u /\ depends (fE_ wk) s u /\ depends (fE_ (iw x)) u m).
  Proof. intros s m Es Ns Cm D.
    assert (Dec : (forall p, ~ In p P2) \/ exists p, In p P2).
    { clear. destruct (combine rs L) as [|p l]; [left; intros p []|right; exists p; left; reflexivity]. }
    assert (GK : good (fE_ wk)) by exact (eg_good _ _ _ _ _ (K_eg rs w3 L HJ)).
    assert (Sub : forall e, In e (fE_ wi) -> In e (fE_ wk) \/ exists p, In p P2 /\ In e (fE_ (iw (snd p)))) by exact (E_split rs w3 L HJ wi Sp).
    destruct Dec as [N|Ne].
    { left. split; [intros r x I; destruct (N _ I)|]. exact (no_sides (reg*inst) P2 (fE_ wk) (fun p => fE_ (iw (snd p))) (fE_ wi) (fE_ wk) Sub (fun e He => He) s m D N). }
    assert (J0 : PathLemma.J (reg*inst) P2 (fun p => fE_ (iw (snd p))) int vis (fE_ wk) s m).
    { refine (unfolded_path (reg*inst) P2 (fE_ wk) (fun p => fE_ (iw (snd p))) (fun p => gam (snd p)) int vis (fE_ wi) (fE_ wk)
                  Sub _ _ GK _ _ _ _ _ _ _ _ _ s _ Ns m D Ne).
      - intros e He. exact He.
      - intros [r x] e I He. exact (gam_K w3 L wi Sp x e (proj2 (inst_x r x I)) He).
      - intros [r x] I. exact (x_good rs w3 L HJ r x I).
      - intros a b [r x] H I. destruct (K_eg rs w3 L HJ) as (_ & [Ed _] & _). destruct (Ed _ _ H) as (Pa & Pb & _).
        split; [exact (pN_ext rs w3 L _ Pa r x I)|exact (pN_ext rs w3 L _ Pb r x I)].
      - intros [r x] a b I H. exact (x_sup rs w3 L HJ r x a b I H).
      - intros [r x] [r' y] a I J1 (f & Ef & X) (f' & Ef' & Y). assert (f' = f) by congruence. subst f'. exact (same_x f r x r' y I J1 X Y).
      - intros [r x] [r' y] a I J1 Va. exact (vis_frame rs w3 L HJ r x a I Va r' y J1).
      - intros [r x] u w I Vu Vw Du. exact (flows rs w3 L HJ R11 r x u w I Vu Vw Du).
      - intros [r x] I. exact (link_K w3 L wi Sp x (proj2 (inst_x r x I))).
      - intros p _. apply s0_int.
      - intros p _. apply d1_int.
      - intros [r x] I. exact (Es r x I). }
    assert (Pm : ~ aux0 m) by (intros [Q|Q]; rewrite Q in Cm; discriminate Cm).
    destruct J0 as [[A _]|[_ [I0|(n & En & _)]]]; [contradiction| |rewrite En in Cm; discriminate Cm].
    destruct I0 as [[Em Km]|([r x] & u & Ix & Im & Vu & Ku & Du)].
    - left. split; [|exact Km]. intros r x I. exact (Em (r,x) I).
    - right. exists r, x, u. auto. Qed.

  (** a node that the callee reaches and that is not its own: the interface has been met *)
  Lemma exit_at : forall r x s y, In (r,x) P2 -> int (r,x) (nh s) \/ vis (r,x) s -> ~ aux0 s -> ~ int (r,x) (nh y) ->
    depends (fE_ (iw x)) s y -> exists u, vis (r,x) u /\ depends (fE_ (iw x)) s u.
  Proof. intros r x s y I Is Ns Ny D.
    assert (C : int (r,x) (nh y) \/ vis (r,x) y \/ aux0 y).
    { destruct (dep_first D) as [<-|[_ (c & La)]]; [destruct Is as [A|A]; auto|]. exact (proj2 (x_sup rs w3 L HJ r x c y I La)). }
    destruct C as [C|[C|C]]; [contradiction|exists y; auto|]. exists s0. split; [apply s0_vis|].
    exact (into_aux (x_good rs w3 L HJ r x I) D Ns C). Qed.
  Lemma same_dec : forall r x r' y, In (r,x) P2 -> In (r',y) P2 -> (r,x) = (r',y) \/ (r,x) <> (r',y).
  Proof. intros r x r' y I J1. destruct (apart rs w3 L HJ r x r' y I J1) as [E|E]; [left; exact E|right]. intro Q. injection Q as <- <-.
    destruct (x_data' r x I) as (w1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
    pose proof (i_lt _ _ _ (proj1 (inst_x r x I))) as Lt. destruct E as [E|E]; destruct E as (E & _); lia. Qed.

  (** a path from a node of a callee leaves it only through the interface *)
  Lemma leaves_by : forall r x s m, In (r,x) P2 -> int (r,x) (nh s) \/ vis (r,x) s -> ~ aux0 s -> depends (fE_ wi) s m ->
    depends (fE_ (iw x)) s m \/ exists u, vis (r,x) u /\ depends (fE_ (iw x)) s u.
  Proof. intros r x s m I Is Ns D. apply clos_rt_rtn1 in D. induction D as [|y z S D IH]; [left; apply rt_refl|].
    destruct IH as [IH|Q]; [|right; exact Q].
    destruct (E_split rs w3 L HJ wi Sp _ S) as [S'|([r' y'] & J1 & S')].
    2:{ destruct (same_dec r x r' y' I J1) as [E|E]; [injection E as <- <-; left; apply (@dep_trans _ s y z IH), dep_edge; exact S'|].
        right. assert (Ny : ~ int (r,x) (nh y)).
        { intros (f & Ef & X). destruct (x_sup rs w3 L HJ r' y' y z J1 S') as [[(f' & Ef' & Y)|[Va|A]] _].
          - assert (f' = f) by congruence. subst f'. exact (E (same_x f r x r' y' I J1 X Y)).
          - exact (vis_frame rs w3 L HJ r' y' y J1 Va r x I (ex_intro _ f (conj Ef X))).
          - destruct A as [A|A]; rewrite A in Ef; discriminate Ef. }
        exact (exit_at r x s y I Is Ns Ny IH). }
    right. assert (Ny : ~ int (r,x) (nh y)).
    { destruct (K_eg rs w3 L HJ) as (_ & [Ed _] & _). destruct (Ed _ _ S') as (Pa & _). exact (pN_ext rs w3 L _ Pa r x I). }
    exact (exit_at r x s y I Is Ns Ny IH). Qed.

  (* ---------- a hold of the caller ---------- *)
  Lemma iface_cover : forall r x u s, In (r,x) P2 -> vis (r,x) u -> depends (fE_ wk) s u ->
    exists c, dep_cover wk s c /\ (cov_end wk c = (None,None) /\ clo c = 0 \/
      exists e, chi_blk c = inr (Some e) /\ cseq c = None /\ clo c <= p0 r /\ p0 r <= e /\ (e <= p0 r \/ p1 r <= e)).
  Proof. intros r x u s I Vu D. destruct (visible_plain _ _ _ Vu) as [_ Hu]. cbn [snd] in Hu.
    assert (Du : depends (fE_ wk) s (V (nh u) (nd u)) /\ nd u <= 2).
    { assert (G : incl (seen_edges (iA x) (iR x)) (fE_ wk)).
      { intros e He. apply (gam_K w3 L wi Sp x e (proj2 (inst_x r x I))). apply seen_in_s10. exact He. }
      assert (K : forall n, n = V (nh u) 1 \/ n = V (nh u) 2 -> incl (ins_edges n ++ down_edges n) (fE_ wk)).
      { intros n Hn e He. apply G. unfold seen_edges. apply in_flat_map. exists (nh u). split; [exact Hu|].
        apply in_app_iff in He. destruct Hn as [-> | ->], He as [He|He].
        - apply in_app_iff. left. exact He.
        - apply in_app_iff. right. apply in_app_iff. left. exact He.
        - do 2 (apply in_app_iff; right). apply in_app_iff. left. exact He.
        - do 3 (apply in_app_iff; right). exact He. }
      pose proof Vu as V0. unfold vis, s11_visible in V0. apply in_flat_map in V0 as (h & _ & V0). unfold seen_of in V0. apply in_app_iff in V0 as [V0|V0].
      - destruct V0 as [V0|[V0|[V0|[]]]]; rewrite <- V0 in D |- *; cbn [nh nd V] in *; (split; [exact D|lia]).
      - assert (Q : exists n, (n = V h 1 \/ n = V h 2) /\ (u = ins_ n \/ u = down_ n)).
        { destruct V0 as [V0|[V0|[V0|[V0|[]]]]]; rewrite <- V0; [exists (V h 1)|exists (V h 1)|exists (V h 2)|exists (V h 2)]; auto. }
        destruct Q as (n & Hn & Q). assert (Nh : nh u = nh n /\ nd u = nd n) by (destruct Hn as [-> | ->], Q as [-> | ->]; split; reflexivity).
        destruct Nh as [Nh Nd]. assert (Ev : V (nh u) (nd u) = n) by (rewrite Nh, Nd; destruct Hn as [-> | ->]; reflexivity).
        split; [|rewrite Nd; destruct Hn as [-> | ->]; cbn; lia]. rewrite Ev. apply (@dep_trans _ s u n D).
        assert (Hn' : n = V (nh u) 1 \/ n = V (nh u) 2) by (rewrite Nh; destruct Hn as [-> | ->]; auto).
        apply dep_edge. apply (K n Hn'). apply in_app_iff. destruct Q as [-> | ->].
        + left. destruct Hn as [-> | ->]; left; reflexivity.
        + right. left. reflexivity. }
    destruct Du as [Du Ld].
    assert (Nd : In (V (nh u) (nd u)) (nodes (nh u))).
    { destruct (nd u) as [|[|[|k]]]; [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity|lia]. }
    destruct Hu as [Hu|Hu].
    - exists (mkC HStat 0 (inr None) None). split.
      + split; [exact HStat_cover|]. exists (V (nh u) (nd u)). split; [exact Du|]. cbn [chid]. rewrite Hu. exact Nd.
      + left. split; reflexivity.
    - destruct (i_anchor _ _ _ (proj1 (inst_x r x I)) (nh u) Hu) as (_ & c & e & Ic & Cu & Lo & Sq & Ch & E1 & E2).
      exists c. split.
      + split; [exact Ic|]. exists (V (nh u) (nd u)). split; [exact Du|]. rewrite Cu. exact Nd.
      + right. exists e. auto. Qed.

  (* ---------- the traces ---------- *)
  Definition inner (r:reg) (p:nat) : Prop := p0 r <= p < p1 r.
  Definition src (y:way) (p:nat) : Prop := match y with Also a _ | Goto a _ | Leave a _ _ | Stop a => a = p | _ => False end.
  Lemma reg_lt : forall r x, In (r,x) P2 -> p0 r < p1 r. Proof. intros r x I. exact (i_lt _ _ _ (proj1 (inst_x r x I))). Qed.
  Lemma K_way : forall y, In y (falt wk) -> wayok env0 base0 rs w3 [] y. Proof. exact (g_T _ _ _ _ _ Sk). Qed.
  Lemma x_way : forall r x y, In (r,x) P2 -> In y (falt (iw x)) ->
    match y with
    | Also p q | Goto p q => p0 r <= p /\ p <= q /\ q < p1 r
    | Leave p f _ => inner r p /\ xf r f
    | Stop p => inner r p
    | Catch i f _ q => inb r i /\ xf r f /\ be (blook (iw x) i) <= q /\ q <= p1 r
    | Stay _ _ | Born _ _ _ _ | Ends _ _ _ => True end.
  Proof. intros r x y I Iy. destruct (x_data' r x I) as (w1 & S & _ & E0 & E1 & _ & _ & B0 & B1 & M0 & M1 & _). pose proof (g_T _ _ _ _ _ S y Iy) as H.
    pose proof (i_ways _ _ _ (proj1 (inst_x r x I)) y Iy) as W. unfold inner, inb, xf.
    destruct y as [p q|p q|p f l|p|i f l q|b s|f9 o9 b9 s9|f9 o9 p9]; cbn [wayok strip fpos fnf fnblk] in *; try exact Logic.I; try lia.
    - destruct H as (A & _ & _ & [[]|[B _]]). cbn [strip fnf] in B. lia.
    - destruct H as ([A _] & [[]|[B _]] & _ & C & D & _). cbn [strip fnf] in B. lia. Qed.
  Lemma way_split : forall y, In y (falt wi) -> In y (falt wk) \/ exists r x, In (r,x) P2 /\ In y (falt (iw x)).
  Proof. intros y I. apply (sp_alt Sp) in I as [I|(x & Ix & I)]; [left; exact I|right]. destruct (pair_of rs w3 L HJ x Ix) as (r & Ir). exists r, x. auto. Qed.
  Lemma way_x : forall r x y, In (r,x) P2 -> In y (falt (iw x)) -> In y (falt wi).
  Proof. intros r x y I Iy. apply (sp_alt Sp). right. exists x. split; [exact (proj2 (inst_x r x I))|exact Iy]. Qed.
  Lemma K_src : forall y p r x, In y (falt wk) -> src y p -> In (r,x) P2 -> ~ inner r p.
  Proof. intros y p r x I E Ir [A B]. pose proof (K_way y I) as H. assert (O : outP rs p).
    { destruct y; cbn [src wayok] in *; try contradiction; subst; tauto. }
    destruct (O r (reg_has r x Ir)); lia. Qed.
  Lemma x_src : forall r x y p, In (r,x) P2 -> In y (falt (iw x)) -> src y p -> inner r p.
  Proof. intros r x y p I Iy E. pose proof (x_way r x y I Iy) as H. unfold inner in *. destruct y; cbn [src] in E; try contradiction; subst; lia. Qed.
  Lemma one_inner : forall r x r' y p, In (r,x) P2 -> In (r',y) P2 -> inner r p -> inner r' p -> (r,x) = (r',y).
  Proof. intros r x r' y p I J0 A B. unfold inner in *. destruct (apart rs w3 L HJ r x r' y I J0) as [E|[E|E]]; [exact E| |]; destruct E as (E & _); lia. Qed.
  Lemma left_src : forall w p, left w p <-> exists y, In y (falt w) /\ src y p /\ match y with Leave _ _ _ | Stop _ => True | _ => False end.
  Proof. intros w p. split.
    - intros [I|(f & l & I)]; (eexists; split; [exact I|split; [reflexivity|exact Logic.I]]).
    - intros (y & I & E & K). destruct y; try contradiction; cbn in E; subst; [right; eauto|left; exact I]. Qed.
  Lemma left_K : forall p, left wk p -> left wi p.
  Proof. intros p H. apply left_src in H as (y & I & E). apply left_src. exists y. split; [apply (sp_alt Sp); left; exact I|exact E]. Qed.
  Lemma left_x : forall r x p, In (r,x) P2 -> left (iw x) p -> left wi p.
  Proof. intros r x p Ir H. apply left_src in H as (y & I & E). apply left_src. exists y. split; [exact (way_x r x y Ir I)|exact E]. Qed.
  (** a way that starts within a callee is the callee's; one that starts elsewhere is K's *)
  Lemma way_in : forall y p r x, In y (falt wi) -> src y p -> In (r,x) P2 -> inner r p -> In y (falt (iw x)).
  Proof. intros y p r x I E Ir N. destruct (way_split y I) as [K|(r' & x' & J0 & K)]; [destruct (K_src y p r x K E Ir N)|].
    pose proof (one_inner r x r' x' p Ir J0 N (x_src r' x' y p J0 K E)) as Q. injection Q as _ ->. exact K. Qed.
  Lemma way_out : forall y p, In y (falt wi) -> src y p -> (forall r x, In (r,x) P2 -> ~ inner r p) -> In y (falt wk).
  Proof. intros y p I E N. destruct (way_split y I) as [K|(r' & x' & J0 & K)]; [exact K|]. destruct (N r' x' J0 (x_src r' x' y p J0 K E)). Qed.
  (** the block that catches what leaves within a callee is the callee's; what K leaves, K catches *)
  Lemma catch_in : forall r x p f l i l' q, In (r,x) P2 -> In (Leave p f l) (falt (iw x)) -> In (Catch i f l' q) (falt wi) -> In (Catch i f l' q) (falt (iw x)).
  Proof. intros r x p f l i l' q Ir I C. destruct (x_way r x _ Ir I) as [_ X]. destruct (way_split _ C) as [K|(r' & x' & J0 & K)].
    - destruct (K_way _ K) as (_ & F & _). exfalso. apply (cf_xf rs L f r x); [|exact Ir|exact X]. destruct F as [F|[F O]]; [left; exact F|right; split; [cbn in F; lia|exact O]].
    - destruct (x_way r' x' _ J0 K) as (_ & X' & _). pose proof (same_x f r x r' x' Ir J0 X X') as Q. injection Q as _ ->. exact K. Qed.
  Lemma catch_out : forall p f l i l' q, In (Leave p f l) (falt wk) -> In (Catch i f l' q) (falt wi) -> In (Catch i f l' q) (falt wk).
  Proof. intros p f l i l' q I C. destruct (K_way _ I) as (_ & _ & _ & F). destruct (way_split _ C) as [K|(r' & x' & J0 & K)]; [exact K|].
    destruct (x_way r' x' _ J0 K) as (_ & X' & _). exfalso. apply (cf_xf rs L f r' x'); [|exact J0|exact X']. destruct F as [F|[F O]]; [left; exact F|right; split; [cbn in F; lia|exact O]]. Qed.
  (** the end and the beginning of a loop of K *)
  Lemma K_loop : forall b, outB rs b -> bloop (blook wk b) = true -> outA rs (bs (blook wk b)) /\ outP rs (be (blook wk b)).
  Proof. intros b O Lp. destruct (Nat.eq_dec b 0) as [->|N].
    { exfalso. assert (E : bloop (blook wk 0) = bloop (blook w3 0)) by reflexivity. rewrite E, (blook_base env0 base0 rs [] w3 0 Sk) in Lp by (cbn; lia). discriminate Lp. }
    destruct (Nat.lt_ge_cases b (fnblk w3)) as [Lt|Ge].
    2:{ unfold blook in Lp. rewrite (K_nolook b Ge) in Lp. discriminate Lp. }
    rewrite (wk_blook b N). destruct (g_blk _ _ _ _ _ Sk b ltac:(cbn; lia) O) as (_ & _ & _ & [[]|(_ & T & _ & U & _)]). split; assumption. Qed.
  Lemma x_loop : forall r x b, In (r,x) P2 -> inb r b -> p0 r <= bs (blook (iw x) b) /\ inner r (be (blook (iw x) b)) /\ bs (blook (iw x) b) <= p1 r.
  Proof. intros r x b I K. destruct (x_data' r x I) as (w1 & S & _ & E0 & E1 & _ & _ & B0 & B1 & _). unfold inb in K.
    destruct (g_blk _ _ _ _ _ S b ltac:(cbn; lia) ltac:(intros ? [])) as (_ & _ & A & [[]|(T & _ & U & _ & V0)]). cbn [envx e_fl strip fpos] in *. unfold inner. lia. Qed.
  Lemma x_count : forall r x, In (r,x) P2 -> fpos (iw x) = p1 r.
  Proof. intros r x I. destruct (x_data' r x I) as (w1 & _ & _ & _ & E1 & _). symmetry. exact E1. Qed.

  (** K goes through the place of a callee *)
  Lemma through : forall a r x n, In (r,x) P2 -> p0 r <= n -> n <= p1 r -> clos_refl_trans nat (goes wk a) (p0 r) n.
  Proof. intros a r x n I L1 L2. induction n as [|n IH]; [replace (p0 r) with 0 by lia; apply rt_refl|].
    destruct (Nat.eq_dec (p0 r) (S n)) as [->|N]; [apply rt_refl|]. eapply rt_trans; [apply IH; lia|]. apply rt_step.
    assert (Q : inner r n) by (unfold inner; lia). apply g_next.
    - change (fpos wk) with (S (fpos w3)). pose proof (proj1 (K_reg r x I)). lia.
    - intro H. apply left_src in H as (y & Iy & E & _). exact (K_src y n r x Iy E I Q).
    - intros q H. exact (K_src _ n r x H eq_refl I Q). Qed.
  Lemma out_A : forall p, outP rs p -> outA rs p. Proof. intros p H r I. destruct (H r I); lia. Qed.
  Lemma reg_out : forall r x, In (r,x) P2 -> outA rs (p1 r).
  Proof. intros r x I r' I'. destruct (Forall2_pair_l _ _ _ _ _ (j_inst _ _ _ _ _ _ HJ) r' I') as (x' & J0). pose proof (reg_lt r x I). pose proof (reg_lt r' x' J0).
    destruct (apart rs w3 L HJ r x r' x' I J0) as [E|[E|E]]; [injection E as -> _; right; lia|left|right]; destruct E as (E & _); lia. Qed.

  Lemma leads_K : forall s a, outA rs s -> outA rs a -> leads wi s a -> leads wk s a.
  Proof. intros s a Os Oa H.
    assert (Inv : forall q, clos_refl_trans nat (goes wi a) s q ->
              (outA rs q /\ clos_refl_trans nat (goes wk a) s q) \/ exists r x, In (r,x) P2 /\ inner r q /\ clos_refl_trans nat (goes wk a) s (p0 r)).
    { intros q Hq. apply clos_rt_rtn1 in Hq. induction Hq as [|q q' G _ IH]; [left; split; [exact Os|apply rt_refl]|].
      assert (D : (exists r x, In (r,x) P2 /\ inner r q /\ clos_refl_trans nat (goes wk a) s (p0 r)) \/
                  ((forall r x, In (r,x) P2 -> ~ inner r q) /\ outA rs q /\ clos_refl_trans nat (goes wk a) s q)).
      { destruct IH as [[Oq P]|Q]; [|left; exact Q].
        assert (Dq : (exists r x, In (r,x) P2 /\ q = p0 r) \/ forall r x, In (r,x) P2 -> q <> p0 r).
        { generalize (combine rs L). intro l. induction l as [|[r0 x0] l IHl]; [right; intros ? ? []|].
          destruct (Nat.eq_dec q (p0 r0)) as [E|E]; [left; exists r0, x0; split; [left; reflexivity|exact E]|].
          destruct IHl as [(r1 & x1 & I1 & E1)|N]; [left; exists r1, x1; split; [right; exact I1|exact E1]|right].
          intros r1 x1 [Q|I1]; [injection Q as <- <-; exact E|exact (N r1 x1 I1)]. }
        destruct Dq as [(r & x & I & ->)|N].
        - left. exists r, x. pose proof (reg_lt r x I). split; [exact I|]. split; [unfold inner; lia|exact P].
        - right. split; [|split; assumption]. intros r x I [A B]. pose proof (N r x I). destruct (Oq r (reg_has r x I)); lia. }
      destruct D as [(r & x & I & Nq & P)|(Nq & Oq & P)].
      - (* within a callee *)
        assert (R : p0 r <= q' <= p1 r).
        { unfold inner in Nq. destruct G as [q Lq _ _|q q' Iy _|q q' Iy _|q f l i l' q' Iy C _ W|b q' Lb _ _ En].
          - lia.
          - pose proof (x_way r x _ I (way_in _ q r x Iy eq_refl I Nq)) as Z. cbn beta iota in Z. lia.
          - pose proof (x_way r x _ I (way_in _ q r x Iy eq_refl I Nq)) as Z. cbn beta iota in Z. lia.
          - pose proof (way_in _ q r x Iy eq_refl I Nq) as Ix. pose proof (catch_in r x q f l i l' q' I Ix C) as Cx. destruct (x_way r x _ I Cx) as (Bi & _ & A & B).
            rewrite <- (proj2 (proj2 (x_blk r x i I Bi))) in A. destruct W. lia.
          - destruct (reg_dec b) as [(r' & x' & J0 & Bi)|[Ob Nl]].
            + rewrite (proj2 (proj2 (x_blk r' x' b J0 Bi))) in *. destruct (x_loop r' x' b J0 Bi) as (A & B & C).
              pose proof (one_inner r x r' x' _ I J0 Nq B) as Q.
              injection Q as <- <-. unfold enters, within_b in En. rewrite (proj2 (proj2 (x_blk r x b I Bi))) in En. unfold inner in *. destruct En as [->|[_ W]]; lia.
            + exfalso. rewrite (wi_out b Nl) in *. destruct (K_loop b Ob Lb) as [_ Q]. destruct (Q r (reg_has r x I)); lia. }
        destruct (Nat.eq_dec q' (p1 r)) as [->|N].
        + left. split; [exact (reg_out r x I)|]. eapply rt_trans; [exact P|]. apply (through a r x); [exact I|pose proof (reg_lt r x I); lia|lia].
        + right. exists r, x. split; [exact I|]. split; [unfold inner; lia|exact P].
      - (* elsewhere *)
        left. assert (Op : outP rs q).
        { intros r I. destruct (Forall2_pair_l _ _ _ _ _ (j_inst _ _ _ _ _ _ HJ) r I) as (x & Ix). pose proof (Nq r x Ix). unfold inner in *. lia. }
        assert (Nl : ~ left wi q -> ~ left wk q) by (intros A B; exact (A (left_K q B))).
        destruct G as [q Lq A B|q q' Iy A|q q' Iy A|q f l i l' q' Iy C E W|b q' Lb A Na En].
        + split; [intros r I; destruct (Op r I); lia|]. eapply rt_trans; [exact P|]. apply rt_step, g_next; [|exact (Nl A)|].
          * destruct (sp_count Sp) as (Q & _). rewrite <- Q. exact Lq.
          * intros z Iz. apply (B z). apply (sp_alt Sp). left. exact Iz.
        + pose proof (way_out _ q Iy eq_refl Nq) as K. split; [apply out_A; exact (proj2 (proj2 (proj2 (proj2 (K_way _ K)))))|].
          eapply rt_trans; [exact P|]. apply rt_step, g_also; [exact K|exact (Nl A)].
        + pose proof (way_out _ q Iy eq_refl Nq) as K. split; [apply out_A; exact (proj2 (proj2 (proj2 (proj2 (K_way _ K)))))|].
          eapply rt_trans; [exact P|]. apply rt_step, g_goto; [exact K|exact (Nl A)].
        + pose proof (way_out _ q Iy eq_refl Nq) as K. pose proof (catch_out q f l i l' q' K C) as Kc. destruct (K_way _ Kc) as ((_ & Oi) & _ & _ & _ & _ & Oq2).
          split; [apply out_A; exact Oq2|]. eapply rt_trans; [exact P|]. apply rt_step. eapply g_leave; [exact K|exact Kc|exact E|].
          unfold within_b in *. destruct (reg_dec i) as [(r' & x' & J0 & Bi)|[_ Nx]]; [exfalso; unfold inb in Bi; destruct (Oi r' (reg_has r' x' J0)); lia|]. rewrite <- (wi_out i Nx). exact W.
        + destruct (reg_dec b) as [(r' & x' & J0 & Bi)|[Ob Nx]].
          { exfalso. rewrite (proj2 (proj2 (x_blk r' x' b J0 Bi))) in Nq. exact (Nq r' x' J0 (proj1 (proj2 (x_loop r' x' b J0 Bi)))). }
          rewrite (wi_out b Nx) in *. destruct (K_loop b Ob Lb) as [Bs _].
          assert (En' : enters wk b q' /\ outA rs q').
          { destruct En as [->|[Iy W]]; [split; [left; rewrite (wi_out b Nx); reflexivity|rewrite (wi_out b Nx); exact Bs]|].
            unfold enters, within_b in *. rewrite (wi_out b Nx) in *.
            assert (Kw : forall z, In z (falt wi) -> z = Also (pred (bs (blook wk b))) q' \/ z = Goto (pred (bs (blook wk b))) q' -> In z (falt wk)).
            { intros z Iz Ez. destruct (way_split z Iz) as [K|(r' & x' & J0 & K)]; [exact K|]. exfalso.
              assert (Z : p0 r' <= pred (bs (blook wk b)) /\ pred (bs (blook wk b)) <= q' /\ q' < p1 r').
              { destruct Ez as [-> | ->]; exact (x_way r' x' _ J0 K). }
              pose proof (proj1 (K_reg r' x' J0)). destruct (Bs r' (reg_has r' x' J0)); lia. }
            assert (K : In (Also (pred (bs (blook wk b))) q') (falt wk) \/ In (Goto (pred (bs (blook wk b))) q') (falt wk)).
            { destruct Iy as [Iy|Iy]; [left|right]; (apply Kw; [exact Iy|auto]). }
            split; [right; split; [exact K|exact W]|]. destruct K as [K|K]; apply out_A; exact (proj2 (proj2 (proj2 (proj2 (K_way _ K))))). }
          destruct En' as [En' Oq2]. split; [exact Oq2|]. eapply rt_trans; [exact P|]. apply rt_step. apply g_lap; [exact Lb|exact (Nl A)| |exact En'].
          intro Z. apply Na. unfold within_b in *. rewrite (wi_out b Nx). exact Z. }
    destruct (Inv a H) as [[_ P]|(r & x & I & [A B] & P)]; [exact P|]. destruct (Oa r (reg_has r x I)) as [Q|Q]; [|lia].
    assert (a = p0 r) as -> by lia. exact P. Qed.

  (** a trace of the unfolding between two places of a callee is a trace of the callee *)
  Lemma leads_x : forall r x s a, In (r,x) P2 -> p0 r <= s <= p1 r -> p0 r <= a <= p1 r -> leads wi s a -> leads (iw x) s a.
  Proof. intros r x s a I Is Ia H. pose proof (reg_lt r x I) as Lr.
    assert (Af : forall b, bloop (blook wi b) = true -> ~ within_b wi b a -> p1 r <= be (blook wi b) -> p1 r <= bs (blook wi b)).
    { intros b Lb Na Le. assert (Q : a < bs (blook wi b)) by (unfold within_b in Na; lia).
      destruct (reg_dec b) as [(r' & x' & J0 & Bi)|[Ob Nx]].
      - rewrite (proj2 (proj2 (x_blk r' x' b J0 Bi))) in *. destruct (x_loop r' x' b J0 Bi) as (A & [B B'] & _).
        destruct (apart rs w3 L HJ r x r' x' I J0) as [E|[E|E]]; [injection E as <- <-; lia| |]; destruct E as (E & _); lia.
      - rewrite (wi_out b Nx) in *. destruct (proj1 (K_loop b Ob Lb) r (reg_has r x I)); lia. }
    assert (Inv : forall q, clos_refl_trans nat (goes wi a) s q ->
              (p0 r <= q <= p1 r /\ clos_refl_trans nat (goes (iw x) a) s q) \/ (p1 r < q /\ clos_refl_trans nat (goes (iw x) a) s (p1 r))).
    { intros q Hq. apply clos_rt_rtn1 in Hq. induction Hq as [|q q' G _ IH]; [left; split; [exact Is|apply rt_refl]|].
      (* from [p1 r] on: nothing goes back before it *)
      assert (Up : p1 r <= q -> p1 r <= q').
      { intro Le. destruct G as [q Lq A B|q q' Iy A|q q' Iy A|q f l i l' q' Iy C E W|b q' Lb A Na En].
        - lia.
        - destruct (way_split _ Iy) as [K|(r' & x' & J0 & K)]; [pose proof (K_way _ K) as Z|pose proof (x_way r' x' _ J0 K) as Z]; cbn [wayok] in Z; cbn beta iota in Z; lia.
        - destruct (way_split _ Iy) as [K|(r' & x' & J0 & K)]; [pose proof (K_way _ K) as Z|pose proof (x_way r' x' _ J0 K) as Z]; cbn [wayok] in Z; cbn beta iota in Z; lia.
        - assert (Z : be (blook wi i) <= q').
          { destruct (way_split _ C) as [K|(r' & x' & J0 & K)].
            - destruct (K_way _ K) as ((Li & Oi) & _ & _ & Z & _). destruct (reg_dec i) as [(r' & x' & J0 & Bi)|[_ Nx]]; [exfalso; unfold inb in Bi; destruct (Oi r' (reg_has r' x' J0)); lia|].
              rewrite (wi_out i Nx). cbn in Li. rewrite (wk_blook i) by lia. exact Z.
            - destruct (x_way r' x' _ J0 K) as (Bi & _ & Z & _). rewrite (proj2 (proj2 (x_blk r' x' i J0 Bi))). exact Z. }
          unfold within_b in W. lia.
        - pose proof (Af b Lb Na Le) as Z. destruct En as [->|[_ [W _]]]; lia. }
      destruct IH as [[[L1 L2] P]|[Lq P]].
      2:{ destruct (Nat.eq_dec q' (p1 r)) as [->|N]; [left; split; [lia|exact P]|right]. pose proof (Up ltac:(lia)). split; [lia|exact P]. }
      destruct (Nat.eq_dec q (p1 r)) as [E|N].
      { pose proof (Up ltac:(lia)) as U. destruct (Nat.eq_dec q' (p1 r)) as [->|N']; [left; split; [lia|rewrite <- E; exact P]|right; split; [lia|rewrite <- E; exact P]]. }
      assert (Nq : inner r q) by (unfold inner; lia). clear Up. left.
      assert (Nl : ~ left wi q -> ~ left (iw x) q) by (intros A B; exact (A (left_x r x q I B))).
      cut (p0 r <= q' <= p1 r /\ goes (iw x) a q q'); [intros [A B]; split; [exact A|eapply rt_trans; [exact P|apply rt_step; exact B]]|].
      destruct G as [q Lq A B|q q' Iy A|q q' Iy A|q f l i l' q' Iy C E W|b q' Lb A Na En].
      - split; [lia|]. apply g_next; [rewrite (x_count r x I); lia|exact (Nl A)|]. intros z Iz. exact (B z (way_x r x _ I Iz)).
      - pose proof (way_in _ q r x Iy eq_refl I Nq) as K. pose proof (x_way r x _ I K) as Z. cbn beta iota in Z. split; [lia|]. apply g_also; [exact K|exact (Nl A)].
      - pose proof (way_in _ q r x Iy eq_refl I Nq) as K. pose proof (x_way r x _ I K) as Z. cbn beta iota in Z. split; [lia|]. apply g_goto; [exact K|exact (Nl A)].
      - pose proof (way_in _ q r x Iy eq_refl I Nq) as K. pose proof (catch_in r x q f l i l' q' I K C) as Kc. destruct (x_way r x _ I Kc) as (Bi & _ & Z1 & Z2).
        unfold within_b in W. rewrite (proj2 (proj2 (x_blk r x i I Bi))) in W. split; [lia|]. eapply g_leave; [exact K|exact Kc|exact E|exact W].
      - destruct (reg_dec b) as [(r' & x' & J0 & Bi)|[Ob Nx]].
        2:{ exfalso. rewrite (wi_out b Nx) in *. destruct (K_loop b Ob Lb) as [_ Q]. unfold inner in Nq. destruct (Q r (reg_has r x I)); lia. }
        pose proof (proj2 (proj2 (x_blk r' x' b J0 Bi))) as Eb. pose proof (x_loop r' x' b J0 Bi) as (Bs & Be & Bt).
        assert (Q : (r,x) = (r',x')) by (apply (one_inner r x r' x' (be (blook wi b)) I J0 Nq); rewrite Eb; exact Be). injection Q as <- <-.
        unfold enters, within_b in *. rewrite Eb in *.
        assert (Kw : forall z, In z (falt wi) -> z = Also (pred (bs (blook (iw x) b))) q' \/ z = Goto (pred (bs (blook (iw x) b))) q' ->
                       bs (blook (iw x) b) <= q' <= be (blook (iw x) b) -> In z (falt (iw x))).
        { intros z Iz Ez W. unfold inner in Be. destruct (way_split z Iz) as [K|(r' & x' & J1 & K)].
          - exfalso. pose proof (K_way z K) as Z. assert (O : outP rs q') by (destruct Ez as [-> | ->]; cbn [wayok] in Z; tauto). destruct (O r (reg_has r x I)); lia.
          - assert (Z : p0 r' <= pred (bs (blook (iw x) b)) /\ pred (bs (blook (iw x) b)) <= q' /\ q' < p1 r') by (destruct Ez as [-> | ->]; exact (x_way r' x' _ J1 K)).
            assert (Q : (r,x) = (r',x')) by (apply (one_inner r x r' x' q' I J1); unfold inner; lia). injection Q as _ ->. exact K. }
        assert (En' : q' = bs (blook (iw x) b) \/ (In (Also (pred (bs (blook (iw x) b))) q') (falt (iw x)) \/ In (Goto (pred (bs (blook (iw x) b))) q') (falt (iw x))) /\ bs (blook (iw x) b) <= q' <= be (blook (iw x) b)).
        { destruct En as [->|[Iy W]]; [left; reflexivity|right]. split; [|exact W]. destruct Iy as [Iy|Iy]; [left|right]; (apply Kw; [exact Iy|auto|exact W]). }
        split; [unfold inner in Be; destruct En' as [->|[_ W]]; lia|]. apply g_lap; [exact Lb|exact (Nl A)|exact Na|exact En']. }
    destruct (Inv a H) as [[_ P]|[Q _]]; [exact P|lia]. Qed.

  Lemma witness_K : forall h, In h (fH wk) -> witness wi wk h h.
  Proof. intros h Hh. destruct (K_hold h Hh) as (Bh & Pn & Hb & Nd & Born & Aux).
    set (s := hnode h) in *.
    assert (Es : forall r x, In (r,x) P2 -> ~ int (r,x) (nh s)) by (exact (pN_ext rs w3 L _ Pn)).
    assert (Ns : ~ aux0 s).
    { intro A. destruct Aux as [T|[T _]]; destruct A as [A|A]; rewrite A in T; try discriminate T; apply T; reflexivity. }
    assert (Ex : hbase h = BStat -> kx (htr h) = false) by (exact (proj1 (proj2 O3k h Hh))).
    assert (Fnb : fnblk wi = fnblk w3) by (destruct (sp_count Sp) as (_ & Q & _); exact Q).
    assert (Ch : blocks_of wi (hblk h) = anc wk (hblk h) /\ blocks_of wk (hblk h) = anc wk (hblk h)).
    { pose proof (proj1 Bh) as Lt. split.
      - rewrite (blocks_anc wi (hblk h) falls_i) by lia. exact (proj1 (anc_CB _ Bh)).
      - apply blocks_anc; [exact falls_k|]. change (fnblk wk) with (fnblk w3). lia. }
    assert (Same : forall k, CB k -> bs (blook wi k) = bs (blook wk k) /\ be (blook wi k) = be (blook wk k)).
    { intros k C. rewrite (wi_CB k C). split; reflexivity. }
    assert (Cb : forall b, In b (blocks_of wi (hblk h)) -> CB b).
    { intros b Ib. rewrite (proj1 Ch) in Ib. exact (proj2 (anc_CB _ Bh) b Ib). }
    assert (Acc : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a ->
              nth_error (fA wk) i = Some a /\ outI rs i /\ outA rs (apos a) /\ alook_ (fend wk) i = alook_ (fend wi) i).
    { intros i a. exact (K_access h i a Hb Nd Ex). }
    constructor; try reflexivity; try exact Hh.
    - repeat split.
    - intros r0 Hr. apply (sp_alt Sp). left. exact Hr.
    - intros i a Ha M Q. destruct (Acc i a Ha M) as (_ & _ & Oa & _). exact (leads_K _ _ (K_hpos h Hh) Oa Q).
    - intros _ b Ib Lp _ Q _. pose proof (Cb b Ib) as C. apply (leads_K _ _ (K_hpos h Hh)); [|exact Q]. rewrite (wi_CB b C) in *. exact (out_A _ (proj2 (K_loop b (proj2 C) Lp))).
    - intros i a Ha M. destruct (Acc i a Ha M) as (A & _ & _ & E). exists i. auto.
    - (* lifetimes *)
      intros c' [Ic' (m & Dm & Mm)]. fold s in Dm.
      assert (Cm : content m /\ nh m = chid c').
      { cbn in Mm. destruct Mm as [<-|[<-|[<-|[]]]]; split; reflexivity. }
      destruct Cm as [Cm Hm].
      destruct (reach_content s m Es Ns Cm Dm) as [[Em Km]|(r & x & u & I & Im & Vu & Ku & Du)].
      + assert (Kc : In c' (fC wk)).
        { apply (sp_cov Sp) in Ic' as [Q|(x & Ix & Q)]; [exact Q|]. exfalso. destruct (pair_of rs w3 L HJ x Ix) as (r & I).
          destruct (x_cover r x c' I Q) as (_ & Ic & _). rewrite <- Hm in Ic. exact (Em r x I Ic). }
        exists c'. split; [split; [exact Kc|exists m; split; [exact Km|exact Mm]]|].
        destruct (K_cover c' Kc) as [_ Cbk]. apply dom_same.
        * intros k Q. exact (proj2 (Same k (Cbk k Q))).
        * intros bo so Q. exact (proj2 (Same bo (Born bo so Q))).
        * intros _ b Ib _ _. exact (Same b (Cb b Ib)).
        * intros i a o Ha M F. destruct (Acc i a Ha M) as (_ & _ & _ & E). rewrite <- E in F. exact (proj2 (Same _ (proj2 (K_end i o F)))).
      + destruct (iface_cover r x u s I Vu Ku) as (c & Dc & Hc). exists c. split; [exact Dc|].
        assert (Xc : In c' (fC (iw x))).
        { apply (sp_cov Sp) in Ic' as [Q|(y & Iy & Q)].
          - exfalso. destruct (K_cover c' Q) as [N _]. rewrite Hm in Im. exact (N r x I Im).
          - destruct (pair_of rs w3 L HJ y Iy) as (r' & J1). destruct (x_cover r' y c' J1 Q) as (_ & (f' & Ef' & Y) & _).
            destruct Im as (f & Ef & X). rewrite <- Hm in Ef'. assert (f' = f) by congruence. subst f'.
            pose proof (same_x f r x r' y I J1 X Y) as E. injection E as _ <-. exact Q. }
        destruct (x_cover r x c' I Xc) as (Lo' & _ & _ & Nn & Lt').
        destruct (fst (cov_end wi c')) as [e'|] eqn:E'; [|destruct (Nn eq_refl)]. specialize (Lt' e' eq_refl).
        assert (Ee : cov_end wi c' = (Some e', cseq c')).
        { transitivity (fst (cov_end wi c'), snd (cov_end wi c')); [destruct (cov_end wi c'); reflexivity|]. rewrite E'. reflexivity. }
        destruct Hc as [[Hf Z]|(e & Chi & Sq & Lo & E1 & E2)].
        { apply dom_forever; [exact Hf|]. intros i a _ _ _ _. unfold cov_lo. rewrite Z. lia. }
        assert (Ec : cov_end wk c = (Some e, None)) by (unfold cov_end; rewrite Chi, Sq; reflexivity).
        destruct (K_reg r x I) as [(_ & P01 & _) _].
        assert (Out : forall k, CB k -> be (blook wk k) < p0 r \/ p1 r <= be (blook wk k)).
        { intros k C. exact (proj2 (K_blk k C) r x I). }
        constructor.
        * intros i a Ha M R. destruct (Acc i a Ha M) as (_ & _ & Oa & _). rewrite E' in R. cbn [reaches] in R. apply Nat.leb_le in R.
          rewrite Ec. cbn [fst reaches]. apply Nat.leb_le. destruct (Oa r (reg_has r x I)); lia.
        * intros bo so Q Lt. rewrite Ee, (proj2 (Same bo (Born bo so Q))) in Lt. rewrite Ec. pose proof (Out bo (Born bo so Q)) as O.
          unfold later in *. apply orb_true_iff in Lt. assert (Ebo : be (blook wk bo) <= e').
          { destruct Lt as [Lt|Lt]; [apply Nat.ltb_lt in Lt; lia|]. apply andb_true_iff in Lt as [Lt _]. apply Nat.eqb_eq in Lt. lia. }
          apply orb_true_iff. left. apply Nat.ltb_lt. lia.
        * intros _ b Ib _ _ Hyp. pose proof (Cb b Ib) as C. rewrite E' in Hyp. destruct (Same b C) as [S1 S2]. rewrite S1, S2 in Hyp.
          unfold cov_lo in *. rewrite Ec. cbn [fst reaches] in *. destruct Hyp as [Hyp|Hyp]; [left; lia|right].
          apply Nat.leb_le in Hyp. apply Nat.leb_le. pose proof (Out b C). lia.
        * intros i a o Ha M F Lt. destruct (Acc i a Ha M) as (_ & _ & _ & E). pose proof F as F'. rewrite <- E in F'.
          pose proof (proj2 (K_end i o F')) as Co. rewrite Ec in Lt. rewrite Ee, (proj2 (Same _ Co)). pose proof (Out _ Co) as O.
          unfold later in *. apply orb_true_iff in Lt. assert (Ebo : e <= be (blook wk (fst o))).
          { destruct Lt as [Lt|Lt]; [apply Nat.ltb_lt in Lt; lia|]. apply andb_true_iff in Lt as [Lt _]. apply Nat.eqb_eq in Lt. lia. }
          apply orb_true_iff. left. apply Nat.ltb_lt. lia.
        * intros i a _ _ Lc _. unfold cov_lo in *. lia.
    - (* carried *)
      intros _ b Ib Lp Nb. pose proof (Cb b Ib) as C. destruct (Same b C) as [S1 S2].
      split; [rewrite (proj2 Ch), <- (proj1 Ch); exact Ib|]. split; [rewrite <- (wi_CB b C); exact Lp|]. split; [|split; symmetry; assumption].
      rewrite <- Nb. unfold born_within, within_. destruct (hborn h) as [[bo so]|] eqn:Q; [|reflexivity].
      pose proof (Born bo so eq_refl) as Cbo.
      rewrite (blocks_anc wk bo falls_k), (blocks_anc wi bo falls_i), (proj1 (anc_CB _ Cbo)).
      + reflexivity.
      + pose proof (proj1 Cbo). lia.
      + change (fnblk wk) with (fnblk w3). pose proof (proj1 Cbo). lia. Qed.

  (* ---------- a hold of a callee ---------- *)
  Lemma witness_x : forall r x h, In (r,x) P2 -> In h (fH (iw x)) -> witness wi (with_pre x) h h.
  Proof. intros r x h I Hh. destruct (x_hold r x h I Hh) as (Bh & Ns0 & Hb & Nd & Born & Aux).
    set (s := hnode h) in *.
    assert (Ns : ~ aux0 s).
    { intro A. destruct Aux as [T|[T _]]; destruct A as [A|A]; rewrite A in T; try discriminate T; apply T; reflexivity. }
    assert (Is : int (r,x) (nh s) \/ vis (r,x) s) by (destruct Ns0 as [A|[A|A]]; [left|right|contradiction]; assumption).
    destruct (O3x x (proj2 (inst_x r x I))) as [_ Oh]. destruct (Oh h Hh) as [Ex Bn].
    destruct (x_data' r x I) as (w1 & _ & Lpar & _ & _ & _ & _ & E0 & E1 & _).
    assert (Fnb : fnblk wi = fnblk w3) by (destruct (sp_count Sp) as (_ & Q & _); exact Q).
    assert (Fnx : fnblk (iw x) = b1 r) by (symmetry; exact E1).
    destruct (K_reg r x I) as [_ (_ & Rb)].
    assert (Bk : forall k, inb r k -> blook wi k = blook (with_pre x) k).
    { intros k K. exact (proj2 (proj2 (x_blk r x k I K))). }
    assert (Chain : forall k, inb r k -> blocks_of wi k = anc wi k /\ blocks_of (with_pre x) k = anc (iw x) k).
    { intros k K. unfold inb in K. split.
      - apply blocks_anc; [exact falls_i|lia].
      - rewrite (pre_blocks x k). apply blocks_anc; [exact (falls_x r x I)|lia]. }
    (* a block where the hold can be carried, and that does not stand around its referent's birth, is one of the callee's *)
    assert (Car : relevant wi h -> forall b, In b (blocks_of wi (hblk h)) -> born_within wi h b = false ->
              inb r b /\ In b (blocks_of (with_pre x) (hblk h)) /\ born_within (with_pre x) h b = false).
    { intros (i & a & Ha & M) b Ib Nb.
      assert (Nstat : hbase h <> BStat).
      { apply (strong_stat i a h Ha M); [|exact Ex]. destruct Hb as [H|[(n & v & H & _)|(n & o & H & _)]];
          [left; exact H|right; left; exists n, v; auto|right; right; exists n, o; auto]. }
      destruct (hborn h) as [[bo so]|] eqn:Q; [|destruct (Nstat (Bn eq_refl))]. pose proof (Born bo so eq_refl) as Ibo.
      destruct (anc_x r x I (hblk h) Bh) as (l & A & B & C). destruct (anc_x r x I bo Ibo) as (lo & Ao & Bo & Co).
      assert (Np : ~ In b (anc wi (rpar r)) /\ ~ In b lo).
      { unfold born_within, within_ in Nb. rewrite Q, (proj1 (Chain bo Ibo)), Ao in Nb. apply smem_false in Nb.
        split; intro H; apply Nb, in_app_iff; auto. }
      destruct Np as [Np Nl]. rewrite (proj1 (Chain _ Bh)), A in Ib. apply in_app_iff in Ib as [Ib|Ib]; [|contradiction].
      pose proof (C b Ib) as Xb. split; [exact Xb|]. split.
      - rewrite (proj2 (Chain _ Bh)), B. apply in_app_iff. left. exact Ib.
      - unfold born_within, within_. rewrite Q, (proj2 (Chain bo Ibo)), Bo, (anc_par r x I). apply smem_not. intro H.
        apply in_app_iff in H as [H|[H|[]]]; [contradiction|]. unfold inb in Xb. lia. }
    assert (Acc : forall i a, nth_error (fA wi) i = Some a -> may_disturb h a ->
              nth_error (fA (iw x)) i = Some a /\ alook_ (fend (iw x)) i = alook_ (fend wi) i).
    { intros i a. exact (x_access r x h i a I Hb Nd Ex). }
    constructor; try reflexivity; try exact Hh.
    - repeat split.
    - intros r0 Hr. exact (way_x r x r0 I Hr).
    - intros i a Ha M Q. destruct (Acc i a Ha M) as (A & _). apply (@leads_same (iw x) (with_pre x) eq_refl eq_refl eq_refl).
      assert (Na : ~ dumb (abase a)) by (rewrite (overlap_base h a M); exact Nd).
      apply (leads_x r x); [exact I|exact (x_hpos r x h I Hh)|split; [exact (x_acc_pos r x i a I A Na)|exact (x_acc_end r x i a I A Na)]|exact Q].
    - intros R b Ib Lp Nb Q _. destruct (Car R b Ib Nb) as (Xb & _ & _). apply (@leads_same (iw x) (with_pre x) eq_refl eq_refl eq_refl).
      apply (leads_x r x); [exact I|exact (x_hpos r x h I Hh)| |exact Q]. rewrite (Bk b Xb). change (blook (with_pre x) b) with (blook (iw x) b).
      pose proof (proj1 (proj2 (x_loop r x b I Xb))) as Z. unfold inner in Z. lia.
    - intros i a Ha M. destruct (Acc i a Ha M) as (A & E). exists i. split; [exact A|]. split; [auto|exact E].
    - (* lifetimes *)
      intros c' [Ic' (m & Dm & Mm)]. fold s in Dm.
      assert (Cm : content m /\ nh m = chid c').
      { cbn in Mm. destruct Mm as [<-|[<-|[<-|[]]]]; split; reflexivity. }
      destruct Cm as [Cm Hm].
      assert (Out : (In c' (fC (iw x)) /\ depends (fE_ (iw x)) s m) \/ exists u, vis (r,x) u /\ depends (fE_ (iw x)) s u).
      { destruct (leaves_by r x s m I Is Ns Dm) as [D|Q]; [|right; exact Q].
        assert (Other : ~ int (r,x) (nh m) -> exists u, vis (r,x) u /\ depends (fE_ (iw x)) s u).
        { intro N. exact (exit_at r x s m I Is Ns N D). }
        apply (sp_cov Sp) in Ic' as [Q|(y & Iy & Q)].
        - right. apply Other. rewrite Hm. exact (proj1 (K_cover c' Q) r x I).
        - destruct (pair_of rs w3 L HJ y Iy) as (r' & J1). destruct (same_dec r x r' y I J1) as [E|E].
          + injection E as <- <-. left. auto.
          + right. apply Other. intros (f & Ef & X). destruct (x_cover r' y c' J1 Q) as (_ & (f' & Ef' & Y) & _).
            rewrite <- Hm in Ef'. assert (f' = f) by congruence. subst f'. exact (E (same_x f r x r' y I J1 X Y)). }
      destruct Out as [[Xc D]|(u & Vu & Du)].
      + exists c'. split; [split; [unfold with_pre; cbn [fC]; apply in_app_iff; right; exact Xc|exists m; split; [exact D|exact Mm]]|].
        destruct (x_cover r x c' I Xc) as (_ & _ & Cbk & _). apply dom_same.
        * intros k Q. rewrite (Bk k (Cbk k Q)). reflexivity.
        * intros bo so Q. rewrite (Bk bo (Born bo so Q)). reflexivity.
        * intros R b Ib _ Nb. destruct (Car R b Ib Nb) as (Xb & _). rewrite (Bk b Xb). split; reflexivity.
        * intros i a o Ha M F. destruct (Acc i a Ha M) as (_ & E). rewrite <- E in F.
          rewrite (Bk _ (proj2 (x_end r x i o I F))). reflexivity.
      + destruct (visible_plain _ _ _ Vu) as [_ Hu]. cbn [snd] in Hu.
        assert (Ld : nd u <= 2).
        { pose proof Vu as V0. unfold vis, s11_visible in V0. apply in_flat_map in V0 as (hh & _ & V0). unfold seen_of in V0.
          apply in_app_iff in V0 as [V0|V0].
          - destruct V0 as [V0|[V0|[V0|[]]]]; rewrite <- V0; cbn; lia.
          - destruct V0 as [V0|[V0|[V0|[V0|[]]]]]; rewrite <- V0; cbn; lia. }
        assert (Dt : depends (fE_ (iw x)) s (at_tag TV u)).
        { destruct (ng u) eqn:Tu.
          - assert (at_tag TV u = u) as -> by (destruct u; cbn in Tu; subst; reflexivity). exact Du.
          - apply (@dep_trans _ s u _ Du). apply dep_edge. destruct (dep_first Du) as [E|[_ (c & La)]].
            + rewrite <- E in Tu |- *. destruct Aux as [T|[_ T]]; [congruence|exact T].
            + destruct (x_eg rs w3 L HJ r x I) as (w1' & bb & (_ & _ & Ld') & _). apply (Ld' c u La). congruence.
          - apply (@dep_trans _ s u _ Du). apply dep_edge. destruct (dep_first Du) as [E|[_ (c & La)]].
            + rewrite <- E in Tu |- *. destruct Aux as [T|[_ T]]; [congruence|exact T].
            + destruct (x_eg rs w3 L HJ r x I) as (w1' & bb & (_ & _ & Ld') & _). apply (Ld' c u La). congruence. }
        assert (Iu : In (nh u) (map snd (iA x) ++ [iR x]) \/ nh u = HStat).
        { destruct Hu as [Hu|Hu]; [right; symmetry; exact Hu|left; exact Hu]. }
        pose proof (x_pre r x (nh u) I Iu) as It. exists (forever (pred (p0 r)) (nh u)). split.
        * split; [exact It|]. exists (at_tag TV u). split; [exact Dt|]. unfold at_tag, forever. cbn [chid]. unfold nodes, V.
          destruct (nd u) as [|[|[|k]]]; [left; reflexivity|right; left; reflexivity|right; right; left; reflexivity|lia].
        * apply dom_forever; [reflexivity|]. intros i a Ha M _ _. destruct (Acc i a Ha M) as (A & _). unfold cov_lo, forever. cbn [clo].
          assert (Na : ~ dumb (abase a)) by (rewrite (overlap_base h a M); exact Nd).
          pose proof (x_acc_pos r x i a I A Na). lia.
    - (* carried *)
      intros R b Ib Lp Nb. destruct (Car R b Ib Nb) as (Xb & Ib0 & Nb0). split; [exact Ib0|].
      rewrite <- (Bk b Xb). split; [exact Lp|]. split; [exact Nb0|]. split; reflexivity. Qed.

  Theorem witnesses : forall h, In h (fH wi) -> witness wi wk h h \/ exists x, In x L /\ witness wi (with_pre x) h h.
  Proof. intros h H. apply (sp_hold Sp) in H as [H|(x & Ix & H)].
    - left. exact (witness_K h H).
    - right. destruct (pair_of rs w3 L HJ x Ix) as (r & I). exists x. split; [exact Ix|exact (witness_x r x h I H)]. Qed.
End W.
End WithTable.

(** EndedUse.v -- an object whose end lies behind is not read again by its name ([no_name]: [EndedNames]), nor through a reference made by its name
    ([no_read]): where the end is written, the walk has an access that disturbs whatever is still used of the object ((7)).  With it the use hypothesis
    holds at every entry of the log, by induction on the entries ([use_all]). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require TraceProof NoDangling RunToTrace RecordBridge RecordLog AccessOrder CellNames NodeAgreement VouchedEvents Check Custody.
From Staccato Require Import Syntax Sem Rule Wf CallContract UnfoldedFacts Trace TraceSem LifetimeCover LoggedRun LockstepLog RecordDefs RecordStatement ScopeSurvivors ObjectEnd UseCells AccessCheck.
From Staccato Require Import Branches LoopRun NamedLoci EndedNames RunLap NoDisturbRun LoopLemma UseHypothesis.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** a making by name stands behind every token whose origin is a named object *)
Lemma name_maker : forall tr, Valid tr -> forall w n, Trace.tok tr w = true -> alook (tor_ tr) w = Some (TraceSem.ON n) ->
  exists a dst la b, anc tr a w /\ nth_error tr a = Some (EMake dst la b) /\ fst la = n /\ a <= w.
Proof.
  intros tr Va w. induction w as [w IH] using lt_wf_ind. intros n Tk Tu. unfold Trace.tok in Tk.
  destruct (nth_error tr w) as [e|] eqn:N; [|discriminate Tk].
  assert (Lt : w < length tr) by (apply nth_error_Some; congruence).
  destruct e as [dst src b|dst b p| | | | |q b p v|epq epx epp| |]; try discriminate Tk.
  2:{ rewrite (@tor_wild tr w _ N ltac:(left; do 3 eexists; reflexivity) Lt) in Tu. discriminate Tu. }
  2:{ rewrite (@tor_wild tr w _ N ltac:(right; left; do 4 eexists; reflexivity) Lt) in Tu. discriminate Tu. }
  2:{ rewrite (@tor_wild tr w _ N ltac:(right; right; do 3 eexists; reflexivity) Lt) in Tu. discriminate Tu. }
  assert (Il : In src (loci tr w)) by (unfold loci; rewrite N; left; reflexivity).
  pose proof (Va w src Il) as Ev. destruct (evl (st tr w) src) as [[q ds]|] eqn:Es; [|contradiction].
  rewrite (@tor_make tr w dst src b N Lt) in Tu. unfold path_orig in Tu. rewrite (proj1 (@obk_at tr w ltac:(lia))), Es in Tu.
  unfold evl in Es. destruct ds as [|u ds0].
  - injection Tu as <-. exists w, dst, src, b. split; [constructor|]. split; [exact N|]. split; [|apply le_n].
    destruct (NoDangling.eval_obj _ _ _ _ Es) as [(_ & F & _)|[(u' & r & D & _)|(_ & [])]]; [symmetry; exact F|discriminate D].
  - destruct (eval_split _ _ _ Es) as (s1 & s2 & p1 & _ & _ & Lu). destruct (@Custody.look_In _ _ _ Lu) as (p9 & M9 & _).
    destruct (NoDangling.mem_old _ _ _ _ M9) as [Lu1 Tu1]. change (TraceSem.torig (VouchedEvents.obk (firstn w tr))) with (VouchedEvents.tor (firstn w tr)) in Tu.
    rewrite tor_firstn in Tu by lia.
    assert (Tu2 : exists ow, alook (tor_ tr) u = Some ow).
    { pose proof Tu1 as T0. unfold Trace.tok in T0. destruct (nth_error tr u) as [eu|] eqn:Nu; [|discriminate T0]. destruct eu; try discriminate T0.
      - eexists. exact (@tor_make tr u _ _ _ Nu ltac:(lia)).
      - eexists. exact (@tor_wild tr u _ Nu ltac:(left; do 3 eexists; reflexivity) ltac:(lia)).
      - eexists. exact (@tor_wild tr u _ Nu ltac:(right; left; do 4 eexists; reflexivity) ltac:(lia)).
      - eexists. exact (@tor_wild tr u _ Nu ltac:(right; right; do 3 eexists; reflexivity) ltac:(lia)). }
    destruct Tu2 as (ow & Ow). rewrite Ow in Tu. injection Tu as ->. destruct (IH u Lu1 n Tu1 Ow) as (a & d9 & la & b9 & An & Na & Fa & Le).
    exists a, d9, la, b9. split; [|split; [exact Na|split; [exact Fa|lia]]]. apply (@anc_via tr a w u); [|exact An]. unfold made, via, lc. rewrite N.
    apply in_or_app. left. unfold derefs_l, evl. rewrite Es. left. reflexivity. Qed.

(** the tokens met on a way stay among those met *)
Lemma eval_keeps : forall s sp p ds q ds', eval s sp p ds = Some (q, ds') -> incl ds ds'.
Proof. intros s. induction sp as [|[f|] r IH]; intros p ds q ds' H; cbn [eval] in H; [injection H as _ <-; apply incl_refl|exact (IH _ _ _ _ H)|].
  destruct (look (sm s) p) as [t|]; [|discriminate H]. intros x I. apply (IH _ _ _ _ H). right. exact I. Qed.

Section D.
  Variables (P:prog) (entry fuel:nat) (chs:list nat) (m:fn) (bnd:nat).
  Hypothesis Wfp : wf P entry = true.
  Hypothesis Fm : find_fn (res_prog P) entry = Some m.
  Hypothesis Ok : ok_u P entry fuel.
  Let Q := res_prog P.
  Let full := full_tr Q entry fuel chs.
  Let L := log_of Q entry fuel chs.
  Let W := facts_u Q no_dtor fuel m.
  Let sn := snum_prog Q.
  Let S0 := snd (urun Q entry fuel chs).

  Lemma log_rev : L = rev S0. Proof. reflexivity. Qed.
  (** the object is the one that the entry [z] calls [v] *)
  Lemma one_name : forall z y f v o f' v', In z L -> In y L -> Named (efr z) (evms z) (BObj f v) (oobj o) -> Named (efr y) (evms y) (BObj f' v') (oobj o) -> BObj f v = BObj f' v'.
  Proof. intros z y f v o f' v' Iz Iy Nz Ny. exact (@CellNames.name_of _ P entry m fuel chs Wfp Fm z y (oobj o,[]) (oobj o,[]) _ _ [] [] Iz Iy (@named_loc _ _ _ _ _ Nz) (@named_loc _ _ _ _ _ Ny) eq_refl). Qed.
  Lemma not_static : forall z f v o, In z L -> Named (efr z) (evms z) (BObj f v) (oobj o) -> 2 + sn < o.
  Proof. intros z f v o Iz Nz. destruct (le_lt_dec o (2 + sn)) as [Le|Lt]; [exfalso|exact Lt].
    assert (St : loc_is sn (efr z) (evms z) (oobj o,[]) BStat [] = true).
    { unfold loc_is. cbn [fst snd map nl_eqb andb]. apply andb_true_iff. split; [unfold oobj; rewrite Nat.even_mul; reflexivity|apply Nat.leb_le; unfold oobj; lia]. }
    pose proof (@CellNames.name_of _ P entry m fuel chs Wfp Fm z z (oobj o,[]) (oobj o,[]) _ _ [] [] Iz Iz (@named_loc _ _ _ _ _ Nz) St eq_refl) as X. discriminate X. Qed.
  Lemma oobj_inj_ : forall a b, oobj a = oobj b -> a = b. Proof. unfold oobj. intros. lia. Qed.

  (** by name *)
  Lemma no_name : forall z f v o, In z L -> Kill W f v o z ->
    forall k ev l, en z <= k -> nth_error full k = Some ev -> In l (map fst (main_accs ev)) -> fst l = oobj o ->
    (forall d, ev = EWrite d -> Trace.names (snd d) = false) -> False.
  Proof.
    intros z f v o Iz Kz k ev l Le Ne Il Fl Nw.
    assert (Nz : Named (efr z) (evms z) (BObj f v) (oobj o)). { destruct Kz as (_ & _ & e & I & H). exists e, o. auto. }
    pose proof (@not_static z f v o Iz Nz) as Big.
    assert (Bd : fbad W = false) by exact (proj1 (Ok Fm)).
    destruct (@run_lap _ P entry m fuel chs Wfp Fm) as (_ & _ & Hn). destruct (Hn Bd) as [Ln Tn]. clear Hn.
    fold Q in Ln, Tn. fold W S0 sn in Ln, Tn. change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in Ln, Tn.
    (* what the statement at the entry [x] may start at *)
    assert (Use : forall x D, In x L -> (forall y, In y D -> In y L) -> In z D -> AV (Rx W (2 + sn) x D) ev -> False).
    { intros x D Ix Id Izd [(d & -> & Nd)|Av]; [rewrite (Nw d eq_refl) in Nd; discriminate Nd|]. rewrite Forall_forall in Av. apply in_map_iff in Il as (al & <- & Ial).
      destruct (Av al Ial) as [Od|[Sm|(fr & e & K & u & i & Ef & Hu & Ei & Nk)]].
      - rewrite Fl in Od. unfold oobj in Od. rewrite Nat.odd_mul in Od. discriminate Od.
      - rewrite Fl in Sm. unfold oobj in Sm. lia.
      - rewrite Fl in Ei. apply oobj_inj_ in Ei. subst i.
        assert (Nx : Named (efr x) (evms x) (BObj fr u) (oobj o)) by (exists e, o; rewrite Ef; split; [left; reflexivity|auto]).
        pose proof (@one_name z x f v o fr u Iz Ix Nz Nx) as X. injection X as <- <-. exact (Nk z Izd Kz). }
    destruct (existsb (fun x => Nat.ltb k (en x)) L) eqn:Lt.
    - apply existsb_exists in Lt as (x9 & I9 & E9). apply Nat.ltb_lt in E9. destruct (@first_split L k x9 I9 E9) as (M1 & xk & M2 & EL & F1 & Lk).
      assert (Ixk : In xk L) by (rewrite EL; apply in_or_app; right; left; reflexivity).
      assert (ES : S0 = rev M2 ++ xk :: rev M1).
      { pose proof EL as EL'. rewrite log_rev in EL'. apply (f_equal (@rev lentry)) in EL'. rewrite rev_involutive, rev_app_distr in EL'. cbn [rev] in EL'. rewrite <- app_assoc in EL'. exact EL'. }
      assert (Izd : In z (rev M1)).
      { apply -> in_rev. rewrite EL in Iz. apply in_app_or in Iz as [Iz|[<-|Iz]]; [exact Iz|lia|]. exfalso.
        destruct (in_split _ _ Iz) as (A2 & B2 & E2).
        pose proof (@log_mono _ P entry fuel chs m Wfp Fm (M1 ++ xk :: A2) z B2 xk) as Mo. change (log_of (res_prog P) entry fuel chs) with L in Mo.
        specialize (Mo ltac:(rewrite EL, E2, <- app_assoc; reflexivity) ltac:(apply in_or_app; right; left; reflexivity)). lia. }
      specialize (Ln (rev M2) xk (rev M1) ES). rewrite app_nil_r, last_en_rev in Ln.
      assert (Nt : RecordLog.lasten 0 M1 <= k) by (apply lasten_le; [exact F1|lia]).
      pose proof (@seg_nth full (RecordLog.lasten 0 M1) (en xk) k ev Nt Lk Ne) as Sn. apply nth_error_In in Sn. rewrite Forall_forall in Ln.
      refine (Use xk (rev M1) Ixk _ Izd (Ln ev Sn)). intros y Iy. rewrite EL. apply in_or_app. left. apply in_rev. exact Iy.
    - assert (Up : forall y, In y L -> en y <= k).
      { intros y Iy. destruct (le_lt_dec (en y) k) as [X|X]; [exact X|exfalso]. apply not_true_iff_false in Lt. apply Lt. apply existsb_exists. exists y. split; [exact Iy|apply Nat.ltb_lt; exact X]. }
      assert (Is : forall y, In y S0 <-> In y L) by (intro y; rewrite log_rev; apply in_rev).
      unfold TN in Tn. destruct S0 as [|x9 r9] eqn:E9; [apply Is in Iz; destruct Iz|].
      rewrite Forall_forall in Tn. refine (Use x9 (x9 :: r9) _ _ _ (Tn ev _)); [apply Is; left; reflexivity|intros y Iy; apply Is; exact Iy|apply Is; exact Iz|].
      cbn [RecordLog.last_en]. assert (Le9 : en x9 <= k) by (apply Up, Is; left; reflexivity).
      apply (@nth_error_In _ _ (k - en x9)). rewrite nth_error_skipn. replace (en x9 + (k - en x9)) with k by lia. exact Ne. Qed.

  (** through a reference made by the name before the end *)
  Lemma no_made : forall z f v o, In z L -> Kill W f v o z -> (exists e K, efr z = (f,e) :: K /\ ewhy e = None) -> H_use_at P entry fuel chs bnd z ->
    forall a dst la b w k q, nth_error full a = Some (EMake dst la b) -> fst la = oobj o -> a < en z -> en z <= k -> k < bnd -> anc full a w -> used full k q w -> False.
  Proof.
    intros z f v o Iz Kz Tz Hu a dst la b w k q Na Fla Laz Lzk Kb An Us.
    pose proof Kz as (Lz & Iend & ez & Ifr & Hz).
    assert (Nz : Named (efr z) (evms z) (BObj f v) (oobj o)) by (exists ez, o; auto).
    pose proof (@not_static z f v o Iz Nz) as Big.
    destruct (@first_split L a z Iz Laz) as (L1 & xt & L2 & Ft). pose proof Ft as (Et & Ft1 & Ft2).
    assert (Ixt : In xt L) by (rewrite Et; apply in_or_app; right; left; reflexivity).
    assert (Ev : Nat.even (fst la) = true) by (rewrite Fla; unfold oobj; rewrite Nat.even_mul; reflexivity).
    (* the hold of the making *)
    pose proof (@NodeAgreement.a_bridge _ P entry m fuel chs Wfp Fm) as A. cbv zeta in A. fold Q in A. fold W in A. fold sn in A.
    change (run_tr Q entry fuel chs) with full in A. fold L in A.
    set (sig := fun k0 => nth k0 (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) in A.
    set (nt_ := RecordLog.lasten 0 L1). assert (Nt_ : nt_ <= a) by (apply lasten_le; [exact Ft1|lia]).
    assert (Jt : Just W (2 * (2 + sn)) sn (epos xt) (efr xt) (evms xt) sig (ntok (firstn nt_ full)) 0 (firstn (en xt - nt_) (skipn nt_ full))).
    { rewrite Et in A. exact (A_log_split _ _ _ _ _ _ _ _ _ A). }
    assert (Nh : needs_hold (2 * (2 + sn)) la b && rooted (evms xt) la = true).
    { apply andb_true_iff. split; [|unfold rooted; rewrite Ev; reflexivity]. unfold needs_hold. apply orb_true_iff. right. rewrite Ev. cbn [andb].
      apply negb_true_iff, Nat.eqb_neq. rewrite Fla. unfold oobj. lia. }
    pose proof (@seg_nth full nt_ (en xt) a _ Nt_ Ft2 Na) as St.
    assert (Kt : ntok (firstn nt_ full) + ntok (firstn (a - nt_) (firstn (en xt - nt_) (skipn nt_ full))) = ntok (firstn a full)) by (apply seg_ntok; lia).
    destruct (just_one _ _ _ _ _ _ _ _ _ _ _ _ Jt St) as (lo_ & hi_ & _ & [_ Mt]). rewrite Kt in Mt.
    destruct (Mt dst la b eq_refl Nh) as (h & xh & Ih & Hpos & Hloc & Hnode & _ & _ & _ & Hown & Hap & _).
    (* its base is the object *)
    assert (Hb : hbase h = BObj f v).
    { exact (@CellNames.name_of _ P entry m fuel chs Wfp Fm xt z la (oobj o,[]) (hbase h) (BObj f v) (hpath h) [] Ixt Iz Hloc (@named_loc _ _ _ _ _ Nz) Fla). }
    assert (Nxt : Named (efr xt) (evms xt) (BObj f v) (oobj o)).
    { pose proof (@loc_named _ _ _ _ _ _ Hloc ltac:(rewrite Hb; discriminate)) as X. rewrite Hb, Fla in X. exact X. }
    destruct (@run_lap _ P entry m fuel chs Wfp Fm) as (Ct & [Lp Lk] & _).
    fold Q in Ct, Lp, Lk. fold W S0 in Lp, Lk. fold S0 in Ct. change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in Lp, Lk.
    assert (ES0 : S0 = rev L2 ++ xt :: rev L1).
    { pose proof Et as EL'. rewrite log_rev in EL'. apply (f_equal (@rev lentry)) in EL'. rewrite rev_involutive, rev_app_distr in EL'. cbn [rev] in EL'. rewrite <- app_assoc in EL'. exact EL'. }
    assert (Mkx : In (EMake dst la b) (firstn (en xt - RecordLog.last_en (rev L1)) (skipn (RecordLog.last_en (rev L1)) full))) by (rewrite last_en_rev; exact (nth_error_In _ _ St)).
    assert (Ndy : ~ Dy W xt).
    { intro Dx. pose proof (Lk _ xt _ ES0 Dx) as Nk9. unfold Nk in Nk9. rewrite app_nil_r in Nk9. rewrite Forall_forall in Nk9. exact (Nk9 _ Mkx _ _ _ eq_refl). }
    assert (Dz : Dy W z) by (split; [exact Lz|exists f, v; exact Iend]).
    assert (Iz2 : In z L2).
    { rewrite Et in Iz. apply in_app_or in Iz as [Iz|[<-|Iz]]; [rewrite Forall_forall in Ft1; specialize (Ft1 z Iz); lia|contradiction|exact Iz]. }
    destruct (in_split _ _ Iz2) as (M1 & M2 & E2).
    assert (ES : S0 = rev M2 ++ z :: rev M1 ++ xt :: rev L1).
    { rewrite ES0, E2, rev_app_distr. cbn [rev]. rewrite <- !app_assoc. reflexivity. }
    (* control goes from the making to the end *)
    assert (Naw : ~ Away W xt z).
    { intro Aw. destruct (Lp (rev M2) z (rev M1) xt (rev L1) ES Aw) as [La|[[Si _]|[_ Sv]]]; [| |exact (Sv Dz)].
      2:{ rewrite app_nil_r in Si. unfold Sg in Si. rewrite Forall_forall in Si. destruct (Si _ Mkx) as [[_ Nm_] _]. exact (Nm_ _ _ _ eq_refl). }
      destruct La as (p & pl & fr & base & N & z9 & zl & Iz9 & Zp & Pv & Bv & Pu0 & Pu & Lo & _ & _ & _ & _ & Zn & _).
      destruct Lo as (b9 & par & Bb & _ & He_). destruct (He_ f v (epos z) Iend ltac:(lia)) as [_ Bw].
      destruct (in_split _ _ Iz9) as (C1 & C2 & Ec).
      assert (Uz : xt = z9 \/ In xt (C2 ++ rev L1)).
      { destruct C2 as [|c C2] using rev_ind.
        - apply app_inj_tail in Ec as [_ <-]. left. reflexivity.
        - right. rewrite app_comm_cons, app_assoc in Ec. apply app_inj_tail in Ec as [_ <-]. apply in_or_app. left. apply in_or_app. right. left. reflexivity. }
      assert (ES2 : S0 = rev M2 ++ z :: C1 ++ z9 :: (C2 ++ rev L1)).
      { rewrite ES. f_equal. f_equal. change (rev M1 ++ xt :: rev L1) with (rev M1 ++ [xt] ++ rev L1). rewrite app_assoc, Ec, <- app_assoc. reflexivity. }
      assert (Iz9L : In z9 L). { rewrite log_rev. apply -> in_rev. rewrite ES2. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity. }
      assert (Hz9 : HasE z9 (oobj o)).
      { rewrite ES2 in Ct. apply (@cont_between (oobj o) (rev M2) z C1 z9 (C2 ++ rev L1) xt Ct); [exists (BObj f v); exact Nz|exact Uz|exists (BObj f v); exact Nxt]. }
      destruct Hz9 as (b' & Hz9).
      assert (E : b' = BObj f v).
      { exact (@CellNames.name_of _ P entry m fuel chs Wfp Fm z9 z (oobj o, []) (oobj o,[]) b' (BObj f v) [] [] Iz9L Iz (@named_loc _ _ _ _ _ Hz9) (@named_loc _ _ _ _ _ Nz) eq_refl). }
      rewrite E in Hz9. exact (Zn _ _ Hz9 Bw). }
    assert (Fw : epos xt < epos z /\ leads W (epos xt) (epos z)).
    { split.
      - destruct (lt_eq_lt_dec (epos xt) (epos z)) as [[X|X]|X]; [exact X| |]; exfalso; apply Naw; [right; left; split; [symmetry; exact X|exact Ndy]|left; exact X].
      - destruct (Check.leads_b W (epos xt) (epos z)) eqn:Ab; [apply Check.leads_spec; exact Ab|]. exfalso. apply Naw. right. right. intro X. apply Check.leads_spec in X. congruence. }
    destruct Fw as [Fw1 Fw2]. rewrite <- Hpos in Fw1, Fw2.
    (* a holder at the end *)
    assert (Stl : NoDisturbRun.settled (firstn (en z) full) z).
    { pose proof (@RecordBridge.chain_run _ P entry m fuel chs Wfp Fm) as Ch. fold Q in Ch. fold S0 in Ch. change (rev (evs (snd (fst (urun Q entry fuel chs))))) with full in Ch.
      rewrite ES in Ch. destruct Tz as (e9 & K9 & Ez9 & Wy). revert Ch. generalize (rev M2). induction l as [|c C IH]; intro Ch; cbn [app RecordLog.chain] in Ch.
      - destruct Ch as (_ & _ & _ & _ & _ & _ & [_ Se] & _). exact (Se f e9 K9 Ez9 Wy).
      - exact (IH (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 Ch)))))))). }
    destruct (@holder _ P entry fuel chs m bnd Wfp Fm a dst la b z k q w Hu Na Iz Stl Laz Lzk An Us Kb) as (hh & n & Cv & In_n & Dp).
    fold Q in Cv, Dp. fold W in Cv, Dp. change (nth (ntok (firstn a (full_tr Q entry fuel chs))) (RecordDefs.sigs_of Q entry fuel chs) (Rule.V HStat 2)) with (sig (ntok (firstn a full))) in Dp.
    rewrite <- Hnode in Dp.
    (* the access at the end disturbs *)
    destruct (AccessOrder.facts_ends Q fuel m) as [Fa Fe]. fold W in Fa, Fe. specialize (Fa f v (epos z) Iend).
    apply In_nth_error in Fa as (ja & Nja). destruct (Ok Fm) as [_ Ok2]. fold Q in Ok2. fold W in Ok2. destruct (Ok2 h Ih) as [_ Nd]. apply (Nd ja _ Nja).
    unfold disturbs. cbn [abase apath apos amode]. split; [|split; [|split; [|split]]].
    - unfold s4_overlap. rewrite Hb. cbn [base_eqb]. rewrite !Nat.eqb_refl. reflexivity.
    - left. split; [|exact Fw2]. apply (@used_at_holder W h hh n (epos z) Cv In_n Dp). lia.
    - left. apply (proj2 (@AccessOrder.facts_sorted _ Q fuel m) (hown h) ja xh (mkA (epos z) (BObj f v) [] MV) Hown Nja). cbn [apos]. lia.
    - reflexivity.
    - intros o9 Ho. rewrite Fe in Ho. discriminate Ho. Qed.

  Theorem no_read : forall A x B, L = A ++ x :: B -> (forall y, In y A -> H_use_at P entry fuel chs bnd y) -> NoRd P entry fuel chs bnd x.
  Proof.
    intros A x B EL Hu. unfold NoRd. cbv zeta. fold Q. fold full. intros f e v o Ie Hv.
    assert (Wq : run_facts Q entry fuel = W) by (unfold run_facts, Q; rewrite Fm; reflexivity). rewrite Wq.
    pose proof (@run_covered _ P entry m fuel chs Wfp Fm) as G. fold Q in G. fold W S0 in G.
    assert (ES : S0 = rev B ++ x :: rev A).
    { pose proof EL as EL'. rewrite log_rev in EL'. apply (f_equal (@rev lentry)) in EL'. rewrite rev_involutive, rev_app_distr in EL'. cbn [rev] in EL'. rewrite <- app_assoc in EL'. exact EL'. }
    rewrite ES in G. apply goodL_at in G. unfold good_ in G. rewrite Forall_forall in G. destruct (G _ Ie) as [Co _]. cbn [fst snd] in Co.
    destruct (Co v o Hv) as [C|(pk & z & ez & Iend & _ & Iz & Pz & Lz & (Kz & Efz) & Ewz & Hz)]; [left; exact C|right].
    apply in_rev in Iz. assert (IzL : In z L) by (rewrite EL; apply in_or_app; left; exact Iz).
    assert (Ezx : en z <= en x) by exact (@log_mono _ P entry fuel chs m Wfp Fm A x B z EL Iz).
    assert (KI : Kill W f v o z) by (split; [exact Lz|split; [rewrite Pz; exact Iend|exists ez; rewrite Efz; split; [left; reflexivity|exact Hz]]]).
    intros k p u ds Lk Kb Rr Po.
    destruct (RunToTrace.run_walk P entry fuel chs Wfp) as (Va_ & _). rewrite tr_full in Va_. fold Q in Va_. fold full in Va_.
    (* the way of the event to the cell *)
    assert (Wy : exists ev l rest q1, nth_error full k = Some ev /\ In l (map fst (main_accs ev)) /\ (forall d, ev = EWrite d -> Trace.names (snd d) = false) /\
                 exists sp1, snd l = sp1 ++ rest /\ eval (st full k) sp1 (fst l, []) [] = Some (q1, ds) /\ fst q1 = oobj o).
    { destruct Rr as (_ & [(l & sp1 & sp2 & Il & Sp & Es)|[(src & dst & Nc & Es)|(ev & l & pl & N & Kd & Es & Un & _)]]).
      - unfold loci in Il. destruct (nth_error full k) as [ev|] eqn:N; [|destruct Il]. exists ev, l, (Dr :: sp2), (oobj o, p). split; [reflexivity|]. split; [exact Il|]. split.
        + intros d ->. cbn in Il. destruct Il as [<-|[]]. rewrite Sp. unfold Trace.names. rewrite existsb_app. cbn. rewrite orb_true_r. reflexivity.
        + exists sp1. auto.
      - destruct Nc as [N|N]; (eexists; exists src, [], (oobj o, p); split; [exact N|]; split; [left; reflexivity|]; split; [discriminate|]; exists (snd src); rewrite app_nil_r; auto).
      - exists ev, l, [], pl. split; [exact N|]. split; [destruct Kd as [->|[(d & ->)|(d & ->)]]; left; reflexivity|]. split; [destruct Kd as [->|[(d & ->)|(d & ->)]]; discriminate|].
        exists (snd l). rewrite app_nil_r. split; [reflexivity|]. split; [exact Es|]. unfold isunder, under in Un. destruct (Nat.eqb (fst pl) (fst (oobj o, p))) eqn:Qo; [apply Nat.eqb_eq; exact Qo|discriminate Un]. }
    destruct Wy as (ev & l & rest & q1 & N & Il & Nw & sp1 & Sp & Es & Fq).
    destruct ds as [|w ds0].
    - (* by name *)
      apply (@no_name z f v o IzL KI k ev l ltac:(lia) N Il); [|exact Nw].
      destruct (NoDangling.eval_obj _ _ _ _ Es) as [(_ & F & _)|[(u' & r & D & _)|(_ & [])]]; [cbn [fst] in F; congruence|discriminate D].
    - (* through a token *)
      destruct (eval_split _ _ _ Es) as (s1 & s2 & p1 & _ & _ & Lw). destruct (@Custody.look_In _ _ _ Lw) as (p9 & M9 & _). destruct (NoDangling.mem_old _ _ _ _ M9) as [Lw1 Tw1].
      assert (Lf : k < length full) by (apply nth_error_Some; congruence).
      assert (Tw : alook (tor_ full) w = Some (TraceSem.ON (oobj o))).
      { cbn [VouchedEvents.porig] in Po. destruct (alook (tor_ full) w) as [ow|] eqn:Ow; [congruence|exfalso]. pose proof Tw1 as T0. unfold Trace.tok in T0.
        destruct (nth_error full w) as [eu|] eqn:Nu; [|discriminate T0]. destruct eu; try discriminate T0.
        - rewrite (@tor_make full w _ _ _ Nu ltac:(lia)) in Ow. discriminate Ow.
        - rewrite (@tor_wild full w _ Nu ltac:(left; do 3 eexists; reflexivity) ltac:(lia)) in Ow. discriminate Ow.
        - rewrite (@tor_wild full w _ Nu ltac:(right; left; do 4 eexists; reflexivity) ltac:(lia)) in Ow. discriminate Ow.
        - rewrite (@tor_wild full w _ Nu ltac:(right; right; do 3 eexists; reflexivity) ltac:(lia)) in Ow. discriminate Ow. }
      destruct (@name_maker full Va_ w (oobj o) Tw1 Tw) as (a & dst & la & b & An & Na & Fla & Law).
      destruct (le_lt_dec (en z) a) as [G1|G1].
      { apply (@no_name z f v o IzL KI a _ la G1 Na); [left; reflexivity|exact Fla|discriminate]. }
      (* the use *)
      assert (Dw : In w (derefs full k)).
      { unfold derefs. apply in_flat_map. exists l. split; [unfold loci; rewrite N; exact Il|]. unfold derefs_l.
        assert (Il' : In l (loci full k)) by (unfold loci; rewrite N; exact Il). pose proof (Va_ k l Il') as Vl_. destruct (evl (st full k) l) as [[pq dq]|] eqn:El; [|contradiction].
        unfold evl in El. rewrite Sp, TraceProof.eval_app, Es in El. exact (eval_keeps _ _ _ _ El w (or_introl eq_refl)). }
      destruct (@used_of full k w (or_introl Dw)) as (qw & Uw).
      exact (@no_made z f v o IzL KI (ex_intro _ ez (ex_intro _ Kz (conj Efz Ewz))) (Hu z Iz) a dst la b w k qw Na Fla G1 ltac:(lia) Kb An Uw). Qed.
End D.

(** the use hypothesis holds of an accepted body *)
Theorem use_all : forall P entry fuel chs bnd, wf P entry = true -> ok_u P entry fuel -> H_use P entry fuel chs bnd.
Proof.
  intros P entry fuel chs bnd W Ok. unfold H_use.
  destruct (find_fn (res_prog P) entry) as [m|] eqn:Fm.
  2:{ intros x Ix. exfalso. unfold log_of, urun in Ix. rewrite Fm in Ix. destruct Ix. }
  assert (H : forall B A, log_of (res_prog P) entry fuel chs = A ++ B -> (forall y, In y A -> H_use_at P entry fuel chs bnd y) -> forall y, In y (A ++ B) -> H_use_at P entry fuel chs bnd y).
  { induction B as [|x B IH]; intros A EL Hu y Iy; [rewrite app_nil_r in Iy; exact (Hu y Iy)|].
    assert (Hx : H_use_at P entry fuel chs bnd x).
    { apply use_at; [exact W|rewrite EL; apply in_or_app; right; left; reflexivity|]. exact (@no_read P entry fuel chs m bnd W Fm Ok A x B EL Hu). }
    apply (IH (A ++ [x])); [rewrite EL, <- app_assoc; reflexivity| |rewrite <- app_assoc; exact Iy].
    intros z Iz. apply in_app_or in Iz as [Iz|[<-|[]]]; [exact (Hu z Iz)|exact Hx]. }
  intros x Ix. exact (H _ [] eq_refl (fun y (I:In y []) => match I with end) x Ix). Qed.
End WithTable.

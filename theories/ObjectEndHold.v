(** ObjectEndHold.v -- [NoDangling.end_moment] from [RecordStatement.A_bridge] and one named hypothesis [H_end]: for a making by name of an object with a
    descendant used after the object's end and before an event [bnd], the hold of the making declares that object, and at some log entry after the making, past that
    block, a usable holder holds a descendant of the making.  No bound of that entry by the use. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Sem Rule Wf CallContract UnfoldedFacts Trace ScopeSurvivors OriginGhost OriginInvEdges OriginInv OriginInvRun GhostTraceRel LockstepBase LoggedRun NoDangling LockstepLog RecordDefs RecordStatement ObjectEnd UseCells.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** at the entry [x] a usable holder holds a descendant of the making [r] *)
Definition Desc (P:prog) (entry fuel:nat) (chs:list nat) (x:lentry) (r:nat) : Prop :=
  let Q := res_prog P in let E := OriginGhost.body_edges Q entry fuel in let full := full_tr Q entry fuel chs in
  forall fr R e s gh vm0 rs0 Fs K, Entry_at E full x fr R e s gh vm0 rs0 Fs K -> let t := firstn (en x) full in
    exists q u, anc full r u /\ look (tmem t) q = Some u /\ (VarCell x q \/ Other (run_facts Q entry fuel) E t gh x q).

Definition H_end (P:prog) (entry fuel:nat) (chs:list nat) (bnd:nat) (w:facts) : Prop :=
  let Q := res_prog P in let full := full_tr Q entry fuel chs in let L := log_of Q entry fuel chs in
  let lit := 2 * (2 + snum_prog Q) in
  forall i j t o r dst src b, nth_error full i = Some (EEnd o) -> i < j -> j < bnd -> j < length full -> In t (derefs full j) -> anc full r t ->
    by_name full r -> fst (des full r) = o -> nth_error full r = Some (EMake dst src b) ->
    (exists x, In x L /\ r < en x) /\
    (forall x0, first_past L r x0 -> needs_hold lit src b && rooted (evms x0) src = true /\
       forall h, make_fits w (snum_prog Q) (epos x0) (efr x0) (evms x0) (nth (ntok (firstn r full)) (sigs_of Q entry fuel chs) (Rule.V HStat 2)) src b h ->
         exists x bo so, In x L /\ r < en x /\ hborn h = Some (bo,so) /\ ~ In Rule.star (hpath h) /\ ~ In (stay_mark (bo,so)) (falt w) /\ be (blook w bo) < epos x /\ Desc P entry fuel chs x r).

Theorem end_moment_from_end : forall P entry m fuel chs bnd,
  A_bridge -> wf P entry = true -> find_fn (res_prog P) entry = Some m ->
  let w := facts_u (res_prog P) no_dtor fuel m in
  H_end P entry fuel chs bnd w -> end_moment P entry fuel chs bnd w.
Proof.
  intros P entry m fuel chs bnd AB W F w Hm. unfold end_moment. cbv zeta. rewrite tr_full.
  assert (Wq : run_facts (res_prog P) entry fuel = w) by (unfold run_facts; rewrite F; reflexivity).
  set (Q := res_prog P) in *. set (full := full_tr Q entry fuel chs).
  intros i j t o r Ne Lij Jb Lj Dr An Nm Fo.
  assert (Mk_ : exists dst src b, nth_error full r = Some (EMake dst src b)).
  { destruct Nm as (l0 & Lc & _). unfold lc in Lc. destruct (nth_error full r) as [ev0|]; [|discriminate Lc].
    destruct ev0; try discriminate Lc. do 3 eexists. reflexivity. }
  destruct Mk_ as (dst & src & b & Nr).
  destruct (Hm i j t o r dst src b Ne Lij Jb Lj Dr An Nm Fo Nr) as [(x1 & I1 & L1) Hm0].
  (* bridge A *)
  pose proof (AB P entry m fuel chs W F) as Al. cbv zeta in Al. change (run_tr (res_prog P) entry fuel chs) with full in Al. fold Q in Al.
  destruct (@log_nth _ _ _ _ full r _ Nr _ 0 Al (Nat.le_0_l _) (ex_intro _ x1 (conj I1 L1))) as (x0 & lo & hi & F0 & _ & Mr).
  destruct (Hm0 x0 F0) as [Nh Hh].
  destruct (Mr dst src b eq_refl Nh) as (h & a_ & Ih & Hp & Lc_ & Hn & Kd & Bo_ & _ & Na_ & Ap_ & Ab_ & Pa_ & Md_ & En0_).
  assert (Fit : make_fits w (snum_prog Q) (epos x0) (efr x0) (evms x0) (nth (ntok (firstn r full)) (sigs_of Q entry fuel chs) (Rule.V HStat 2)) src b h).
  { repeat split; try assumption. exists a_. repeat split; assumption. }
  destruct (Hh h Fit) as (x & bo & so & Ix & Lr & Hb & Ns & Nk & Past & Ds).
  set (E := OriginGhost.body_edges Q entry fuel).
  assert (Ew : fE_ w = E) by (unfold E, OriginGhost.body_edges; rewrite F; reflexivity).
  pose proof (@log_entries _ P entry m fuel chs W F) as En_. cbv zeta in En_. change (map resolve_fn P) with Q in En_. fold E full in En_.
  unfold entries in En_. rewrite Forall_forall in En_. destruct (En_ x Ix) as
    (Fs1 & fr0 & R & e0 & s & gh & vm0 & rs0 & K & Le & Ef & Ev_ & Ers & Rl & Iv & Fc & Hd_ & Kp & Sg & Ps & _ & Sl).
  rewrite app_nil_r in *. set (tx_ := firstn (en x) full) in *.
  pose proof (rl_tab Rl) as Tb. pose proof (OriginInv.ifr Iv) as Fr_.
  assert (Eat : Entry_at E full x fr0 R e0 s gh vm0 rs0 Fs1 K).
  { unfold Entry_at. cbv zeta. repeat (split; [assumption|]). assumption. }
  destruct (Ds fr0 R e0 s gh vm0 rs0 Fs1 K Eat) as (q & u & Au & Lk & Kind). fold E full tx_ in Au, Lk, Kind.
  change (run_facts (map resolve_fn P) entry fuel) with (run_facts Q entry fuel) in Kind. change (run_facts (res_prog P) entry fuel) with (run_facts Q entry fuel) in Kind. rewrite Wq in Kind.
  (* a usable holder of that token *)
  assert (U : exists n k y l, usable E gh (sv_of w x) n /\ depth_ok n /\ OriginInv.good E gh n (Some k) y /\ OriginGhost.managedv y = Some l /\
                              GhostTraceRel.holds tx_ gh q (Some k)).
  { destruct Kind as [(fr & e & vm & v & y & l & cc & In_ & Hv & M & Vc & ->)|O]; [|exact O].
    exists (Rule.V (HVar fr v) 0).
    assert (Base : forall ee, In (fr,ee) (efr x) -> alook (ev ee) v = Some y -> usable E gh (sv_of w x) (Rule.V (HVar fr v) 0)).
    { intros ee Ie He. apply us_base; [|cbn; lia|reflexivity]. right. exists fr, ee. split; [exact Ie|]. right. exists v. split; [reflexivity|].
      exact (managed_holds _ _ He M). }
    assert (Ie : In (fr,e) (efr x)) by exact (in_combine_l (efr x) (evms x) (fr,e) vm In_).
    assert (Comb : combine (efr x) (evms x) = (fr0, e0, vm0) :: map (fun F9 => (sfr F9, sen F9, svm F9)) Fs1).
    { rewrite Ef, Ev_. cbn [combine]. f_equal. clear. induction Fs1 as [|a l0 IH]; [reflexivity|]. cbn [map combine]. rewrite IH. reflexivity. }
    rewrite Comb in In_. destruct In_ as [In_|In_].
    - injection In_ as Q1 Q2 Q3. rewrite <- Q2 in Hv, Ie. rewrite <- Q3 in Vc. rewrite <- Q1. destruct (rl_var Rl _ Hv M) as (c' & Vc' & Ho). rewrite Vc in Vc'. injection Vc' as <-.
      pose proof (OriginInv.iv Iv v Hv) as Gd. destruct Ho as (k & Qk & Rk & Lk'). rewrite Qk in Gd. rewrite Q1 in Gd |- *.
      exists k, y, l. split; [exact (Base _ Ie Hv)|]. split; [split; [cbn; lia|reflexivity]|]. split; [exact Gd|]. split; [exact M|].
      exists k. auto.
    - apply in_map_iff in In_ as (F9 & Q9 & I9). injection Q9 as <- <- <-. rewrite Forall_forall in Sg. destruct (Sg _ I9) as [A _].
      destruct (A v y cc Hv Vc l M) as (k & Ik & Gd). exists k, y, l. split; [exact (Base _ Ie Hv)|]. split; [split; [cbn; lia|reflexivity]|].
      split; [exact Gd|]. split; [exact M|]. exact (Kp _ _ Ik). }
  destruct U as (n & k & y & l & Us & Dn & Gd & M & (k0 & Qk & Rk & Lk')). injection Qk as <-.
  assert (Eu : u = mk tx_ k). { pose proof (eq_trans (eq_sym Lk) Lk') as Z. injection Z as Z. exact Z. }
  (* the number of [r] among the makings *)
  assert (Fl : full = tx_ ++ skipn (en x) full) by (symmetry; apply firstn_skipn).
  assert (Mk : forall a, 1 <= a <= OriginGhost.gn gh -> mk full a = mk tx_ a).
  { intros a Ra. rewrite Fl. destruct (mks_app (skipn (en x) full) tx_) as (m9 & E9). unfold mk. rewrite E9. apply app_nth1. rewrite (tb_n Tb). lia. }
  destruct (tb_tok Tb Rk) as (T & Lt & Ent). destruct (@mk_in tx_ k) as [Lm _]; [rewrite (tb_n Tb); exact Rk|].
  assert (Au' : anc tx_ r (mk tx_ k)).
  { apply (@anc_app tx_ (skipn (en x) full) r (mk tx_ k) Lm). rewrite <- Fl, <- Eu. exact Au. }
  assert (Tr : Trace.tok tx_ r = true).
  { unfold Trace.tok. unfold tx_. rewrite nth_error_firstn. destruct (Nat.ltb_spec r (en x)); [|lia]. rewrite Nr. reflexivity. }
  destruct (e_up Ent Tr Au') as (a & Ia & Ea). pose proof (e_down Ent _ Ia) as Ra.
  assert (Lenm : 1 <= a <= length (mks full)).
  { split; [lia|]. destruct (mks_app (skipn (en x) full) tx_) as (m9 & E9). rewrite <- Fl in E9. rewrite E9, length_app, (tb_n Tb). lia. }
  assert (Era : r = mk full a) by (rewrite (Mk a Ra); exact Ea).
  assert (Num : ntok (firstn r full) = pred a).
  { apply mk_number; [apply nth_error_Some; congruence|rewrite (tokb_tok _ _ Nr); reflexivity|exact Lenm|exact Era]. }
  destruct (@OriginInvRun.good_past E e0 s gh (OriginGhost.ig (ghost_of Q entry fuel chs m)) n (Some k) y Fr_ (OriginInv.marked_old Iv) Ps Gd l M) as (k9 & Q9 & _). clear k9 Q9.
  pose proof Ps as (Ln & Keep & _).
  destruct (tb_tok Tb Ra) as (Tr_ & Lr_ & _).
  assert (Sig : hnode h = OriginGhost.tsig Tr_).
  { rewrite Hn, Num, <- sigs_same. apply (@tsig_sigs _ Q entry m fuel chs a Tr_ F); [lia|]. destruct (Keep a (proj2 Ra)) as [Kt _]. rewrite Kt. exact Lr_. }
  exists fr0, R, e0, s, gh, (sv_of w x), n, (Some k), y, l, k, a, bo, so.
  rewrite Ew. split; [exact Iv|]. split; [exact Us|]. split; [exact Dn|]. split; [exact Gd|]. split; [exact M|]. split; [reflexivity|].
  split; [unfold OriginGhost.anc_of; rewrite Lt; exact Ia|]. split.
  - exists Tr_, h. repeat split; assumption.
  - intros b0 [->|(fr & e & Ie & Sb)]; [exact (@static_ends _ _ _ _ fuel bo so W F)|].
    destruct (@survivors_end_after _ P entry m fuel chs x fr e bo so W F Ix Ie Past) as [Ao Av].
    destruct Sb as [(v & ob & -> & Ho & Hc)|(v & -> & Ho)]; [exact (Ao v ob Ho Hc)|exact (Av v Ho)]. Qed.
End WithTable.

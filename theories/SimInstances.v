(** SimInstances.v -- the two instances of [Simulation.v]: (A) K beside the judgement by signatures (identity on frames; counters skip at calls) and
    (A') a callee beside the same callee where K places it (frames, positions, blocks, access indices shifted). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Lower Rule Wf LeadsMap Renaming ModuleInline Naturality Simulation.
From Staccato Require Resolve WalkShape SummaryShape.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ---------- what [wf] gives ---------- *)
Lemma calls_in : forall s v g a, In (SCall v g a) (st_all s) -> In g (st_calls s).
Proof. intros s v g a. revert s. apply (stmt_ind_l (fun s => In (SCall v g a) (st_all s) -> In g (st_calls s))). intro s.
  assert (L : forall l, Forall (fun s => In (SCall v g a) (st_all s) -> In g (st_calls s)) l ->
              In (SCall v g a) ((fix go (l:list stmt) : list stmt := match l with [] => [] | x::r => st_all x ++ go r end) l) ->
              In g ((fix go (l:list stmt) : list nat := match l with [] => [] | x::r => st_calls x ++ go r end) l)).
  { intros l K. induction K as [|z r Hz Hr IH]; intro I; [destruct I|]. apply in_app_iff in I as [I|I]; apply in_app_iff; [left; apply Hz; exact I|right; apply IH; exact I]. }
  destruct s as [v0 t|p|p|v0 k p|v0 u|v0 p|p u|u|v0|v0|v0 u|v0 s|v0 k r0|md p|xa ya|la|lb|vs|vo g0 args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|v0|v0 t|xl xb|xe];
    try (intros [E|[]]; discriminate E).
  all: try (intros Ka Kb [E|I]; [discriminate E|]; apply in_app_iff in I as [I|I]; cbn [st_calls]; apply in_app_iff;
            [left; apply (L _ Ka); exact I|right; apply (L _ Kb); exact I]).
  all: try (intros K [E|I]; [discriminate E|]; exact (L _ K I)).
  all: intros [E|[]]; injection E as -> -> ->; left; reflexivity. Qed.
Lemma wf_parts : forall P entry, wf P entry = true ->
  (forall h, In h (res_prog P) -> wf_fn (res_prog P) h = true) /\ (forall h, In h (res_prog P) -> ~ In entry (fn_calls h)).
Proof. intros P entry W. unfold wf in W. rewrite !andb_true_iff in W. destruct W as [[[[[_ Wf_] _] Ro] _] _]. split.
  - intros h I. rewrite forallb_forall in Wf_. apply Wf_. exact I.
  - intros h I Q. unfold root_uncalled in Ro. rewrite forallb_forall in Ro. specialize (Ro h I). apply negb_true_iff in Ro.
    apply smem_In in Q. congruence. Qed.
Lemma found_in : forall (Q:prog) n g, find_fn Q n = Some g -> In g Q /\ fname g = n.
Proof. intros Q n g H. unfold find_fn in H. apply find_some in H as [I E]. apply Nat.eqb_eq in E. auto. Qed.
Lemma params_apart : forall P n g, find_fn (res_prog P) n = Some g -> NoDup (map fst (params g)).
Proof. intros P n g H. apply found_in in H as [I _]. apply in_map_iff in I as (g0 & <- & _).
  destruct (Resolve.resolve_facts g0) as (out & c' & _ & _ & _ & _ & N & _). exact N. Qed.
Definition Site_of (Q:prog) (CL:list nat) (g:nat) (args:list nat) : Prop :=
  In g CL /\ forall h, find_fn Q g = Some h -> length args = length (params h).
Lemma body_sites : forall P entry n g, wf P entry = true -> find_fn (res_prog P) n = Some g ->
  Forall (sites (Site_of (res_prog P) (fn_calls g))) (body g).
Proof. intros P entry n g W Hg. apply found_in in Hg as [I _]. pose proof (proj1 (wf_parts P entry W) g I) as Wg.
  unfold wf_fn in Wg. cbv zeta in Wg. rewrite forallb_forall in Wg.
  apply Forall_forall. intros s Is. unfold sites. apply Forall_forall. intros q Iq. destruct q; try exact Logic.I. cbn [site]. split.
  - unfold fn_calls. apply in_flat_map. exists s. split; [exact Is|]. eapply calls_in. exact Iq.
  - intros h Eh. assert (B : In (SCall dsts f args) (body_all (body g))) by (unfold body_all; apply in_flat_map; exists s; auto).
    specialize (Wg _ B). cbn [wf_stmt] in Wg. rewrite Eh in Wg. rewrite !andb_true_iff in Wg. destruct Wg as [_ [[[Q _] _] _]]. apply Nat.eqb_eq. exact Q. Qed.

(* ---------- a pasted callee only advances the counters ---------- *)
Lemma paste_mono : forall P dt stop d F A R h g b w,
  let w' := call_paste P dt stop d F A R h g b w in fpos w <= fpos w' /\ fnblk w <= fnblk w' /\ length (fA w) <= length (fA w').
Proof. intros P dt stop d F A Rr h g b w. cbv zeta.
  set (R := fun x y (L:list inst) => x = y /\ fpos w <= fpos x /\ fnblk w <= fnblk x /\ length (fA w) <= length (fA x)).
  assert (Same : forall x y (L:list inst) x', R x y L -> fpos x <= fpos x' -> fnblk x <= fnblk x' -> length (fA x) <= length (fA x') -> R x' x' L).
  { intros x y L x' (_ & A1 & A2 & A3) B1 B2 B3. split; [reflexivity|]. repeat split; lia. }
  assert (r_read : forall x y L, R x y L -> fpos x = fpos y /\ fnf x = fnf y /\ fnblk x = fnblk y /\ length (fA x) = length (fA y)).
  { intros x y L (-> & _). repeat split. }
  assert (r_blk : forall x y L b0, R x y L -> has y b0 -> blook x b0 = blook y b0) by (intros x y L b0 (-> & _) _; reflexivity).
  assert (r_E : forall x y L e, R x y L -> R (with_E e x) (with_E e y) L).
  { intros x y L e H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_C : forall x y L c, R x y L -> R (with_C c x) (with_C c y) L).
  { intros x y L c H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_A : forall x y L a, R x y L -> R (with_A a x) (with_A a y) L).
  { intros x y L a H. pose proof H as (-> & _). eapply Same; [exact H|cbn; rewrite ?length_app; lia..]. }
  assert (r_H : forall x y L h0, R x y L -> R (with_H h0 x) (with_H h0 y) L).
  { intros x y L h0 H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_end : forall x y L a o, R x y L -> R (with_end (length (fA y)) o (with_A a x)) (with_end (length (fA y)) o (with_A a y)) L).
  { intros x y L a o H. pose proof H as (-> & _). eapply Same; [exact H|cbn; rewrite ?length_app; lia..]. }
  assert (r_bad : forall x y L, R x y L -> R (with_bad x) (with_bad y) L).
  { intros x y L H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_tick : forall x y L, R x y L -> R (tickw x) (tickw y) L).
  { intros x y L H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_new : forall x y L, R x y L -> R (new_frame x) (new_frame y) L).
  { intros x y L H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_open : forall x y L p l s, R x y L -> R (open_blk p l s x) (open_blk p l s y) L).
  { intros x y L p l s H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_close : forall x y L i, R x y L -> has y i -> R (close_blk i x) (close_blk i y) L).
  { intros x y L i H _. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (r_alt : forall x y L r, R x y L -> R (with_alt r x) (with_alt r y) L).
  { intros x y L r H. pose proof H as (-> & _). eapply Same; [exact H|cbn; lia..]. }
  assert (S : callQ R (call_s P dt stop d) (plain (call_s P dt stop d))) by (apply same_call_rel; assumption).
  assert (H0 : Q R w w [] w) by (split; [split; [reflexivity|repeat split; lia]|apply grows_refl]).
  pose proof (@q_paste _ P dt R r_read r_blk r_E r_C r_A r_H r_bad r_tick r_new r_open r_close r_alt stop d S F A Rr h g b _ _ [] w H0) as [(_ & K) _].
  exact K. Qed.

(* ---------- the identity instance ---------- *)
Definition idh (h:hid) : hid := h.
Definition idb (b:base) : base := b.
Definition idf (f:nat) : nat := f.
Definition anyn (a b:nat) : Prop := True.
Lemma rn_id : forall n, Renaming.rn idh n = n. Proof. intros [h d g]. reflexivity. Qed.
Lemma res_id : forall E, map (Renaming.re idh) E = E.
Proof. intro E. rewrite <- (map_id E) at 2. apply map_ext. intros [a b]. unfold Renaming.re. rewrite !rn_id. reflexivity. Qed.
Lemma renA_id : forall A, ren_A idh A = A.
Proof. intro A. unfold ren_A. rewrite <- (map_id A) at 2. apply map_ext. intros [p h]. reflexivity. Qed.
Lemma phi00 : forall t, jmp 0 [] t = t. Proof. intro t. unfold jmp. cbn. lia. Qed.
Lemma rF0 : forall F, rF idf idh 0 0 m0 F = F.
Proof. intros [f ty0 rt v d o R s c [db ds]]. unfold rF, idf, idh, rbv, robj, Renaming.rbs, phi, beta. cbn [ffid fty fret fvar fdefd fobj fR fstack fcall fdflt m0 jp jb fst snd].
  rewrite !phi00. f_equal.
  - rewrite <- (map_id v) at 2. apply map_ext. intros [x [a b]]. cbn [fst snd]. rewrite !phi00. reflexivity.
  - rewrite <- (map_id o) at 2. apply map_ext. intros [x [a b]]. cbn [fst snd]. rewrite !phi00. reflexivity.
  - destruct R; reflexivity. Qed.

Section KSide.
  Variables (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) (st:list nat) (CL:list nat).
  Definition good (x:inst) : Prop := exists F w h g args b,
    x = place P dt stop d F (call_A F w h args) (call_R F w) h g b w /\ find_fn P g = Some h /\ In g CL /\ length args = length (params h) /\
    ffid F = 0 /\ fstack F = st /\ 1 <= fcall F /\ 1 <= fpos w /\ b < fnblk w.
  Definition FIk (a:nat) (s:list nat) : Prop := a = 0 /\ s = st.
  Definition LPk (m:maps) (L:list inst) : Prop := Forall good L.
  Notation simk := (sim idf idh 0 0 0 None anyn idb).

  Lemma call_K_sim : callS idf idh 0 0 0 None anyn FIk idb LPk (Site_of P CL) (call_s P dt st_sig d) (call_K P dt stop d).
  Proof. intros m F x y L v g args b (HCL & Har) S B Hb HL. unfold call_K.
    destruct (find_fn P g) as [h|] eqn:Eg.
    2:{ assert (E : call_s P dt st_sig d F x v g args b = (F, with_bad x)) by (destruct d; cbn [call_s]; rewrite Eg; reflexivity).
        rewrite E. exists m. split; [split; [apply mono_bad|repeat split]|]. split; [reflexivity|].
        split; [apply (@weaken idf idh 0 0 0 None anyn idb 0); [lia|apply sim_bad; exact S]|].
        split; [apply (@fbnd_weaken FIk 0); [lia|eapply fbnd_mono; [apply mono_bad|exact B]]|]. rewrite app_nil_r. exact HL. }
    rewrite (@call_f_sig _ P dt d F x v g args b h Eg). cbv zeta.
    assert (N : 1 <= fcall F) by apply B.
    destruct (@sim_pre _ idf idh (fun a c e => e) (fun _ _ => eq_refl) (fun _ _ _ _ => eq_refl) 0 0 0 None anyn FIk idb (fun _ _ => eq_refl)
                m F x y h args b S B Hb) as [[Sp Mp] Pp].
    set (x1 := call_pre F x h args b) in *. set (y1 := call_pre (rF idf idh 0 0 m F) y h args (beta 0 m b)) in *.
    set (A := call_A F x h args). set (R := call_R F x). set (E := call_routes h A R).
    assert (EA : call_A (rF idf idh 0 0 m F) y h args = A).
    { rewrite (@call_A_rF idf idh (fun _ _ _ _ => eq_refl) 0 0 m F x y h args N). apply renA_id. }
    assert (ER : call_R (rF idf idh 0 0 m F) y = R).
    { rewrite (@call_R_rF idf idh (fun _ _ _ => eq_refl) 0 0 m F x y N). reflexivity. }
    rewrite EA, ER. fold E. change (fstack (rF idf idh 0 0 m F)) with (fstack F).
    assert (Sr : simk 0 m (with_E E x1) (with_E E y1)).
    { pose proof (sim_E E Sp) as Q. rewrite res_id in Q. exact Q. }
    assert (Ex : call_post F (with_E E x1) (fpos x) R h v = call_post F (with_E E x1) (fpos x) (call_R F (with_E E x1)) h v) by reflexivity.
    assert (M2 : mono x (with_E E x1)) by (eapply mono_trans; [exact Mp|apply mono_E]).
    assert (Hfy : phi 0 m (fpos x) = fpos y) by (symmetry; exact (s_pos S)).
    (* the result: from the two states after the middle of the call and the tick *)
    assert (Fin : forall m' ym (L1:list inst), agree 0 0 0 0 x m m' -> simk 0 m' (tickw (with_E E x1)) (tickw ym) -> Forall good (L ++ L1) ->
              let '(G1,x') := call_post F (with_E E x1) (fpos x) R h v in
              let '((G2,y'),L2) := (call_post (rF idf idh 0 0 m F) ym (fpos y) R h v, L1) in
              exists m'', adv 0 0 0 0 x x' m m'' /\ G2 = rF idf idh 0 0 m'' G1 /\ simk 1 m'' x' y' /\ fbnd FIk 1 x' G1 /\ LPk m'' (L ++ L2)).
    { intros m' ym L1 Ag St HL1.
      assert (EF : rF idf idh 0 0 m' F = rF idf idh 0 0 m F) by (eapply rF_agree0; [exact Ag|exact B]).
      assert (Et : phi 0 m' (fpos x) = fpos y) by (rewrite <- Hfy; apply Ag; lia).
      assert (Ey : call_post (rF idf idh 0 0 m F) ym (fpos y) R h v
                   = call_post (rF idf idh 0 0 m' F) ym (phi 0 m' (fpos x)) (call_R (rF idf idh 0 0 m' F) ym) h v).
      { rewrite Et. rewrite EF. rewrite <- ER. reflexivity. }
      assert (Bt : fbnd FIk 0 (tickw (with_E E x1)) F).
      { apply fbnd_tick. apply (@fbnd_weaken FIk 0); [lia|]. eapply fbnd_mono; [exact M2|exact B]. }
      assert (Pm : fpos x <= fpos (with_E E x1)) by apply M2.
      pose proof (@sim_post _ idf idh (fun a c e => e) (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) 0 0 0 None anyn FIk idb (fun _ _ => eq_refl)
                    m' F (with_E E x1) ym (fpos x) h v St Bt Pm) as D.
      rewrite Ex, Ey.
      destruct (call_post F (with_E E x1) (fpos x) (call_R F (with_E E x1)) h v) as [G1 x'].
      destruct (call_post (rF idf idh 0 0 m' F) ym (phi 0 m' (fpos x)) (call_R (rF idf idh 0 0 m' F) ym) h v) as [G2 y'].
      destruct D as (-> & Sq & Bq). exists m'. split.
      { split; [|exact Ag]. eapply mono_trans; [exact M2|]. eapply mono_trans; [apply mono_tick|exact (proj2 Sq)]. }
      split; [reflexivity|]. split; [exact (proj1 Sq)|]. split; [exact Bq|exact HL1]. }
    destruct (stop g (fstack F)) eqn:Es.
    - apply (Fin m); [repeat split| |rewrite app_nil_r; exact HL]. apply sim_tick. apply (@weaken idf idh 0 0 0 None anyn idb 0); [lia|exact Sr].
    - set (wk := with_E E y1). set (wp := call_paste P dt stop d (rF idf idh 0 0 m F) A R h g (beta 0 m b) y1).
      destruct (@paste_mono P dt stop d (rF idf idh 0 0 m F) A R h g (beta 0 m b) y1) as (M1' & M2' & M3'). fold wp in M1', M2', M3'.
      destruct (@sim_jump idf idh 0 0 0 None anyn idb m (with_E E x1) wk wp Sr M1' M2' M3' I) as (m' & Ag & St).
      assert (Ag0 : agree 0 0 0 0 x m m').
      { destruct Ag as (A1 & A2 & A3). destruct M2 as (Q1 & Q2 & Q3 & _). repeat split.
        - intros t Ht. apply A1. lia.
        - intros b0 Hb0. apply A2. lia.
        - intros i Hi. apply A3. lia. }
      apply (Fin m'); [exact Ag0|exact St|]. apply Forall_app. split; [exact HL|]. constructor; [|constructor].
      exists (rF idf idh 0 0 m F), y1, h, g, args, (beta 0 m b). split.
      { unfold place. rewrite <- EA, <- ER. reflexivity. }
      split; [exact Eg|]. split; [exact HCL|]. split; [apply Har; reflexivity|]. split; [apply B|]. split; [apply B|]. split; [exact N|]. split.
      + rewrite (s_pos Sp). pose proof (s_one Sp) as Q. unfold phi, jmp. lia.
      + rewrite (s_nblk Sp). apply (beta_s 0 m). destruct Mp as (_ & Q & _). lia. Qed.
End KSide.

Lemma init_id : forall fi, sim idf idh 0 0 0 None anyn idb 1 m0 (open_blk None fi 1 facts0) (open_blk None fi 1 facts0).
Proof. intro fi. constructor; cbn [open_blk facts0 fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; try reflexivity; try exact I; try (constructor; fail).
  - intros c [].
  - intros i a H. destruct i; discriminate H.
  - intros j b H. destruct j; discriminate H.
  - intros i Hi. unfold has. cbn [open_blk fblk fnblk facts0]. rewrite alook_cons. destruct (Nat.eqb 0 i) eqn:E; [discriminate|]. apply Nat.eqb_neq in E. lia.
  - intros i bl [E|[]]. injection E as <- <-. split; [cbn; lia|]. split; [intros p Q; discriminate Q|]. cbn. repeat split; lia.
  - intros c [].
  - intros h [].
  - intros a [].
  - intros i o [].
  - intros r []. Qed.

(** (A): what K is, in the words of the judgement by signatures, and what K placed *)
Theorem K_main : forall P dt entry, wf P entry = true -> forall stop d n g stack, find_fn (res_prog P) n = Some g ->
  let '(wm,Am,Rm) := facts_at (res_prog P) dt st_sig d stack g in
  let '((wk,Ak,Rk),L) := facts_K (res_prog P) dt stop d stack g in
  Ak = Am /\ Rk = Rm /\ fE_ wk = fE_ wm /\
  (exists phi0 beta0 iota0, strict phi0 /\ strict iota0 /\ renamed idh idb phi0 beta0 iota0 wm wk) /\
  Forall (good (res_prog P) dt stop d stack (fn_calls g)) L.
Proof. intros P dt entry W stop d n g stack Hg. unfold facts_at, facts_K. cbv zeta. set (Pr := res_prog P).
  set (F := new_fr Pr g 0 (Some HRet) stack (0,0)).
  set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
  set (LPr := LPk Pr dt stop d stack (fn_calls g)). set (FIr := FIk stack).
  assert (C0 : forall h x, 1 <= fpos x -> cbnd 1 x (mkC h 0 (inr None) None)).
  { intros h x Hx. split; [cbn; lia|]. split; [intros a Q; discriminate Q|intros s Q; discriminate Q]. }
  assert (S0 : sim idf idh 0 0 0 None anyn idb 1 m0 w0 w0).
  { pose proof (init_id false) as S. pose proof (sim_C S (C0 HStat (open_blk None false 1 facts0) (le_n 1))) as S1.
    exact (sim_C S1 (C0 HRet (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0)) (le_n 1))). }
  assert (B0 : fbnd FIr 1 w0 F).
  { split; [intros ? ? []|]. split; [intros ? ? ? []|]. split; [split; cbn; lia|]. split; [cbn; lia|split; reflexivity]. }
  assert (Hb0 : 0 < fnblk w0) by (cbn; lia).
  pose proof (@sim_params _ Pr idf idh (fun _ _ => eq_refl) 0 0 0 None anyn FIr idb m0 g 0 F w0 w0 S0 B0 Hb0) as D.
  change (beta 0 m0 0) with 0 in D. rewrite (rF0 F) in D.
  destruct (declare_params Pr g 0 F w0) as [F1 x1]. destruct D as (EF & S1 & B1). rewrite (rF0 F1) in EF.
  set (Ar := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g))).
  set (bind := fun (G:frame) (w:facts) (pa:nat*hid) => with_E (s3_copy (nodes (snd pa)) (vnodes G (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w)).
  assert (Fold : forall l a, sim idf idh 0 0 0 None anyn idb 1 m0 a a -> mono x1 a ->
            sim idf idh 0 0 0 None anyn idb 1 m0 (fold_left (bind F1) l a) (fold_left (bind F1) l a) /\ mono x1 (fold_left (bind F1) l a)).
  { induction l as [|pa r IH]; intros a Sa Ma; [split; assumption|]. cbn [fold_left]. apply IH.
    - unfold bind. assert (Sc : sim idf idh 0 0 0 None anyn idb 1 m0 (with_C (mkC (snd pa) 0 (inr None) None) a) (with_C (mkC (snd pa) 0 (inr None) None) a)).
      { exact (sim_C Sa (C0 (snd pa) a (s_one Sa))). }
      pose proof (sim_E (s3_copy (nodes (snd pa)) (vnodes F1 (fst pa))) Sc) as Q. rewrite res_id in Q. exact Q.
    - eapply mono_trans; [exact Ma|]. unfold bind. eapply mono_trans; [apply mono_C|apply mono_E]. }
  destruct S1 as [S1 M1].
  change (fold_left (fun (w : facts) (pa : nat * hid) => with_E (s3_copy (nodes (snd pa)) (vnodes F1 (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w)) Ar x1)
    with (fold_left (bind F1) Ar x1).
  destruct (Fold Ar x1 S1 (mono_refl x1)) as [S2 M2]. set (x2 := fold_left (bind F1) Ar x1) in *.
  assert (B2 : fbnd FIr 1 x2 F1) by (eapply fbnd_mono; [exact M2|exact B1]).
  assert (Hb2 : 0 < fnblk x2) by (destruct M1 as (_ & Q1 & _); destruct M2 as (_ & Q2 & _); lia).
  assert (LP0 : LPr m0 []) by constructor.
  pose proof (@body_sim _ Pr dt idf idh (fun a b e => e) eq_refl (fun _ _ => eq_refl) (fun _ _ => eq_refl) 0 0 0 None anyn FIr idb
                eq_refl (fun _ _ => eq_refl) (fun _ _ => eq_refl) LPr (Site_of Pr (fn_calls g)) _ _ (@call_K_sim Pr dt stop d stack (fn_calls g))
                (body g) m0 0 (map fst (params g)) F1 x2 x2 [] (body_sites P entry n W Hg) S2 B2 Hb2 LP0) as C.
  change (beta 0 m0 0) with 0 in C. rewrite (rF0 F1) in C.
  destruct (walk_body Pr dt (call_s Pr dt st_sig d) (body g) 0 (map fst (params g)) F1 x2) as [F3 x3].
  destruct (walk_list_L Pr dt (call_K Pr dt stop d) (walk_s_L Pr dt (call_K Pr dt stop d)) (body g) 0 (map fst (params g)) F1 x2 []) as [[F4 y3] L].
  destruct C as (m' & Av & E & S3 & B3 & HL). cbn [fst snd] in *. subst F4.
  assert (Hb3 : 0 < fnblk x3) by (destruct Av as [(_ & Q & _) _]; lia).
  assert (E0 : beta 0 m' 0 = 0) by (change 0 with (beta 0 m0 0) at 3; apply Av; exact Hb2).
  pose proof (@sim_close idf idh 0 0 0 None anyn idb 1 m' x3 y3 0 (le_n 1) S3 Hb3) as Sc. rewrite E0 in Sc.
  split; [reflexivity|]. split; [reflexivity|].
  split. { pose proof (s_E_ Sc) as Q. rewrite res_id in Q. exact Q. }
  split; [|exact HL].
  exists (phi 0 m'), (beta 0 m'), (iota 0 m'). split; [apply phi_s|]. split; [apply iota_s|].
  assert (RP : forall b : nat, @None nat = Some b -> b < 0) by (intros b Q; discriminate Q).
  exact (@sim_renamed idf idh (fun a b e => e) (fun _ _ => eq_refl) 0 0 0 None RP anyn idb eq_refl (fun _ _ => eq_refl) (fun _ _ => eq_refl) 0 m' _ _ (close_blk 0 y3) Sc
           (or_intror I) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl (s_C_ Sc)). Qed.

(* ====================================================================================================================================
   (A'): the callee alone and the callee where K places it
   ==================================================================================================================================== *)
Definition Aparams (f n:nat) (ps:list (nat*ty)) : list (nat*hid) := map (fun p => (fst p, HArg f n (fst p))) (filter (fun p => holder_ (snd p)) ps).
Lemma call_A_params : forall F w h args, length args = length (params h) -> call_A F w h args = Aparams (ffid F) (fcall F) (params h).
Proof. intros F w h args. unfold call_A, Aparams. revert args. induction (params h) as [|p r IH]; intros [|a s] L; try discriminate L; [reflexivity|].
  cbn [combine filter fst snd]. injection L as L. destruct (holder_ (snd p)); cbn [map fst]; rewrite (IH s L); reflexivity. Qed.
Lemma alook_cons_ : forall X (k j:nat) (v:X) l, alook_ ((k,v) :: l) j = if Nat.eqb k j then Some v else alook_ l j.
Proof. intros. unfold alook_. cbn [find fst]. destruct (Nat.eqb k j); reflexivity. Qed.
Lemma alook_params : forall f n ps p, NoDup (map fst ps) -> In p ps ->
  alook_ (Aparams f n ps) (fst p) = if holder_ (snd p) then Some (HArg f n (fst p)) else None.
Proof. intros f n ps p. unfold Aparams. induction ps as [|q r IH]; intros N I; [destruct I|]. cbn [map] in N. inversion N as [|? ? Nq Nr]; subst.
  cbn [filter]. destruct I as [->|I].
  - destruct (holder_ (snd p)) eqn:C; [cbn [map fst]; rewrite alook_cons_, Nat.eqb_refl; reflexivity|].
    destruct (alook_ _ (fst p)) as [v|] eqn:E; [|reflexivity]. apply alook_In in E. apply in_map_iff in E as (q & Q & Iq). apply filter_In in Iq as [Iq _].
    injection Q as Q _. exfalso. apply Nq. rewrite <- Q. apply in_map. exact Iq.
  - assert (Ne : Nat.eqb (fst q) (fst p) = false). { apply Nat.eqb_neq. intro Q. apply Nq. rewrite Q. apply in_map. exact I. }
    destruct (holder_ (snd q)); [cbn [map fst]; rewrite alook_cons_, Ne|]; apply IH; assumption. Qed.

Lemma nodes_in : forall (rh:hid -> hid) (A:list (nat*hid)) R, rh HStat = HStat ->
  s11_visible (ren_A rh A) (rh R) = map (Renaming.rn rh) (s11_visible A R) /\ seen_edges (ren_A rh A) (rh R) = map (Renaming.re rh) (seen_edges A R).
Proof. intros rh A R S.
  assert (E : HStat :: map snd (ren_A rh A) ++ [rh R] = map rh (HStat :: map snd A ++ [R])).
  { cbn [map]. rewrite S, map_app. unfold ren_A. rewrite !map_map. reflexivity. }
  unfold s11_visible, seen_edges. rewrite E. generalize (HStat :: map snd A ++ [R]). intro l. split; induction l as [|h r IH]; try reflexivity; cbn [map flat_map]; rewrite map_app, IH; reflexivity. Qed.
(** (11) does not change under an injective renaming of holders *)
Lemma routes_ren : forall (rh:hid -> hid), (forall a b, rh a = rh b -> a = b) -> rh HStat = HStat -> forall g wm wk A R,
  fE_ wk = map (Renaming.re rh) (fE_ wm) -> s11_routes_ok g wm A R -> s11_routes_ok g wk (ren_A rh A) (rh R).
Proof. intros rh Inj S g wm wk A R E H s t Hs Ht D.
  destruct (@nodes_in rh A R S) as [Ev Es]. rewrite Ev in Hs, Ht. apply in_map_iff in Hs as (s0 & <- & Hs0). apply in_map_iff in Ht as (t0 & <- & Ht0).
  rewrite E, Es, <- map_app in D. apply (depends_ren Inj) in D as (y & Q & D). apply (Renaming.rn_inj Inj) in Q. subst y.
  specialize (H s0 t0 Hs0 Ht0 D). rewrite Es. change (s10_routes (s12_routes g) (ren_A rh A) (rh R)) with (call_routes g (ren_A rh A) (rh R)).
  rewrite (@routes_nat _ rh Inj S), <- map_app. change (s10_routes (s12_routes g) A R) with (call_routes g A R) in H.
  clear - H. induction H as [x y H| |x y z _ H1 _ H2]; [|apply rt_refl|eapply rt_trans; eassumption].
  apply rt_step. unfold edge_rel. exact (in_map (Renaming.re rh) _ _ H). Qed.

Section Placed.
  Variables (P:prog) (dt:nat -> bool) (stop:stop_t) (d:nat) (F:frame) (w1:facts) (h:fn) (g b:nat) (args:list nat).
  Hypothesis N : NoDup (map fst (params h)).
  Hypothesis Ar : length args = length (params h).
  Hypothesis F0 : ffid F = 0.
  Hypothesis P1 : 1 <= fpos w1.
  Hypothesis Bb : b < fnblk w1.
  Let k := S (fnf w1).
  Let n := fcall F.
  Let rf (f:nat) := f + k.
  Let rh (x:hid) : hid :=
    match x with
    | HStat => HStat | HRet => HRes 0 n | HVar f v => HVar (f + k) v | HObj f o => HObj (f + k) o
    | HArg f t p => if Nat.eqb f 0 && Nat.eqb t 0 then HArg 0 n p else HArg (f + k) t p
    | HRes f t => HRes (f + k) t end.
  Let rb (x:base) : base := match x with BStat => BStat | BVar f v => BVar (f + k) v | BObj f o => BObj (f + k) o end.
  Let Fn (a c:nat) := c = a + k.
  Let FI (a:nat) (s:list nat) := True.
  Let cp := Nat.pred (fpos w1).
  Let cb := fnblk w1.
  Let ci := length (fA w1).

  Lemma rh_inj_ : forall a c, rh a = rh c -> a = c.
  Proof. assert (K : 1 <= k) by (unfold k; lia).
    intros a c. destruct a, c; cbn [rh]; intro H;
      repeat match type of H with context [if ?t then _ else _] => let E := fresh "E" in destruct t eqn:E end;
      try discriminate H; try reflexivity; injection H; intros;
      repeat match goal with E : _ && _ = true |- _ => apply andb_prop in E as [?E ?E] end;
      repeat match goal with E : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in E end;
      try (f_equal; lia); try (exfalso; lia). Qed.
  Lemma rh_arg_ : forall f t p, 1 <= t -> rh (HArg f t p) = HArg (rf f) t p.
  Proof. intros f t p L. cbn [rh]. assert (E : Nat.eqb t 0 = false) by (apply Nat.eqb_neq; lia). rewrite E, andb_false_r. reflexivity. Qed.
  Lemma rb_inj_ : forall a c, rb a = rb c -> a = c.
  Proof. intros [|f v|f v] [|f' v'|f' v'] H; try discriminate H; try reflexivity; injection H; intros; subst; f_equal; lia. Qed.
  Lemma rp_low_ : forall x, Some b = Some x -> x < cb. Proof. intros x H. injection H as <-. exact Bb. Qed.

  Notation sims := (sim rf rh cp cb ci (Some b) Fn rb).
  Let Am := Aparams 0 0 (params h).
  Let fx (G:frame) (w:facts) (pa:nat*hid) := with_E (s3_copy (nodes (snd pa)) (vnodes G (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w).
  Let fy (A:list (nat*hid)) (G:frame) (w:facts) (p:nat*ty) :=
    match alook_ A (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end.

  Lemma bind_sim : forall G (l:list (nat*ty)),
    (forall p, In p l -> alook_ Am (fst p) = if holder_ (snd p) then Some (HArg 0 0 (fst p)) else None) ->
    forall x y, sims 1 m0 x y ->
    let x' := fold_left (fx G) (Aparams 0 0 l) x in
    sims 1 m0 x' (fold_left (fy (ren_A rh Am) (rF rf rh cp cb m0 G)) l y) /\ mono x x' /\
    (forall p, In p l -> holder_ (snd p) = true -> In (mkC (HArg 0 0 (fst p)) 0 (inr None) None) (fC x')).
  Proof. intros G l. induction l as [|p r IH]; intros Al x y S; cbv zeta.
    { split; [exact S|]. split; [apply mono_refl|intros p []]. }
    assert (Alr : forall q, In q r -> alook_ Am (fst q) = if holder_ (snd q) then Some (HArg 0 0 (fst q)) else None) by (intros q I; apply Al; right; exact I).
    cbn [fold_left]. unfold fy at 2. rewrite alook_ren, (Al p (or_introl eq_refl)).
    unfold Aparams at 1 2. cbn [filter]. destruct (holder_ (snd p)) eqn:C; cbn [option_map].
    - cbn [map fold_left]. fold (Aparams 0 0 r).
      set (x1 := fx G x (fst p, HArg 0 0 (fst p))).
      set (e := s3_copy (nodes (HArg 0 0 (fst p))) (vnodes G (fst p))).
      assert (Ee : s3_copy (nodes (rh (HArg 0 0 (fst p)))) (vnodes (rF rf rh cp cb m0 G) (fst p)) = map (Renaming.re rh) e).
      { assert (RV : forall f v, rh (HVar f v) = HVar (rf f) v) by reflexivity.
        rewrite (@nodes_nat rh), (@vnodes_rF rf rh RV cp cb m0 G), (@copy_nat rh rh_inj_). reflexivity. }
      rewrite Ee.
      assert (S1 : sims 1 m0 x1 (with_E (map (Renaming.re rh) e) y)).
      { unfold x1, fx. cbn [fst snd]. apply sim_E. apply sim_Cx; [exact S|]. split; [cbn; lia|]. split; [intros a Q; discriminate Q|intros a Q; discriminate Q]. }
      assert (M1 : mono x x1) by (unfold x1, fx; eapply mono_trans; [apply mono_C|apply mono_E]).
      destruct (IH Alr x1 _ S1) as (S2 & M2 & I2). split; [exact S2|]. split; [eapply mono_trans; eassumption|].
      intros q Iq Cq. change (fold_left (fx G) (Aparams 0 0 (p :: r)) x) with (fold_left (fx G) (map (fun p0 => (fst p0, HArg 0 0 (fst p0))) (filter (fun p0 => holder_ (snd p0)) (p :: r))) x).
      cbn [filter]. rewrite C. cbn [map fold_left]. fold (Aparams 0 0 r). fold x1. destruct Iq as [<-|I].
      + apply (proj2 (proj2 (proj2 M2))). unfold x1, fx. cbn [with_E with_C fC fst snd]. apply in_app_iff. right. left. reflexivity.
      + apply I2; assumption.
    - fold (Aparams 0 0 r). destruct (IH Alr x y S) as (S2 & M2 & I2). split; [exact S2|]. split; [exact M2|].
      intros q Iq Cq. change (fold_left (fx G) (Aparams 0 0 (p :: r)) x) with (fold_left (fx G) (map (fun p0 => (fst p0, HArg 0 0 (fst p0))) (filter (fun p0 => holder_ (snd p0)) (p :: r))) x).
      cbn [filter]. rewrite C. fold (Aparams 0 0 r). destruct Iq as [<-|I]; [congruence|apply I2; assumption]. Qed.

  Lemma placed_ways : let z := with_pre (place P dt stop d F (call_A F w1 h args) (call_R F w1) h g b w1) in
    (forall r, In r (falt z) -> match r with Also a c | Goto a c => a <= c | Catch j _ _ c => be (blook z j) <= c | _ => True end) /\
    (forall j, bloop (blook z j) = true -> be (blook z j) < fpos z).
  Proof. cbv zeta. pose proof (@SummaryShape.placed_shape _ P dt stop d F w1 (call_A F w1 h args) (call_R F w1) h g b Bb) as S. cbv zeta in S.
    set (x := place P dt stop d F (call_A F w1 h args) (call_R F w1) h g b w1) in *. split.
    - intros r I. pose proof (WalkShape.g_T _ _ _ _ _ S r I) as Q. destruct r; cbn [WalkShape.wayok] in Q; try exact Logic.I; try lia. destruct Q as (_ & _ & _ & Q & _). exact Q.
    - intros j Lj. change (blook (with_pre x) j) with (blook (iw x) j) in *. change (fpos (with_pre x)) with (fpos (iw x)).
      assert (Hj : fnblk (strip w1) <= j < fnblk (iw x)).
      { unfold blook in Lj. destruct (alook_ (fblk (iw x)) j) as [bl|] eqn:E; [|discriminate Lj]. apply alook_In in E.
        destruct (WalkShape.g_B _ _ _ _ _ S) as (n0 & En & Hn). cbn [strip fblk] in En. rewrite app_nil_r in En. rewrite En in E. exact (proj1 (Hn _ _ E)). }
      destruct (WalkShape.g_blk _ _ _ _ _ S j Hj ltac:(intros ? [])) as (_ & _ & _ & [[]|(Q & _)]). exact Q. Qed.

  Lemma alone_placed : let x := place P dt stop d F (call_A F w1 h args) (call_R F w1) h g b w1 in
    let '(wm,A,R) := facts_at P dt stop d (g :: fstack F) h in
    renamed rh rb (phi cp m0) (beta cb m0) (iota ci m0) wm (with_pre x) /\ fE_ (with_pre x) = map (Renaming.re rh) (fE_ wm) /\
    iA x = ren_A rh A /\ iR x = rh R.
  Proof. pose proof placed_ways as Shape. revert Shape. cbv zeta. unfold facts_at, place, with_pre. cbv zeta. cbn [iw ipre iA iR fpos fnf fnblk fblk fE_ fC fA fH fend fbad].
    assert (RV : forall f v, rh (HVar f v) = HVar (rf f) v) by reflexivity.
    assert (RO : forall f o, rh (HObj f o) = HObj (rf f) o) by reflexivity.
    assert (RR : forall f t, 1 <= t -> rh (HRes f t) = HRes (rf f) t) by reflexivity.
    assert (BV : forall f v, rb (BVar f v) = BVar (rf f) v) by reflexivity.
    assert (BO : forall f o, rb (BObj f o) = BObj (rf f) o) by reflexivity.
    assert (FnS : forall a c, Fn a c -> Fn (S a) (S c)) by (unfold Fn; intros; lia).
    assert (ER : call_R F w1 = rh HRet) by (unfold call_R; rewrite F0; reflexivity).
    assert (EA : call_A F w1 h args = ren_A rh Am).
    { rewrite (call_A_params F w1 h args Ar), F0. unfold Am, Aparams, ren_A. rewrite map_map. reflexivity. }
    rewrite EA, ER. unfold call_paste. cbv zeta.
    set (yn := new_frame (strip w1)).
    change (fnf (open_blk (Some b) false (fpos yn) yn)) with (S (fnf w1)).
    change (fpos (open_blk (Some b) false (fpos yn) yn)) with (fpos w1).
    change (fnblk yn) with (fnblk w1). change (fpos yn) with (fpos w1).
    set (y0 := open_blk (Some b) false (fpos w1) yn).
    set (w0 := with_C (mkC HRet 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) (open_blk None false 1 facts0))).
    set (Fa := new_fr P h 0 (Some HRet) (g :: fstack F) (0,0)).
    set (G := new_fr P h (S (fnf w1)) (Some (rh HRet)) (g :: fstack F) (fnblk w1, Nat.pred (fpos w1))).
    assert (Ph : forall t, phi cp m0 t = t + cp) by (intro t; unfold phi, jmp; cbn; lia).
    assert (B0e : beta cb m0 0 = fnblk w1) by (unfold beta, jmp, cb; cbn; lia).
    assert (EG : rF rf rh cp cb m0 Fa = G).
    { unfold rF, Fa, G, new_fr, rbv, Renaming.rbs. cbn [ffid fty fret fvar fdefd fobj fR fstack fcall fdflt fst snd map option_map]. rewrite B0e, Ph. reflexivity. }
    assert (Si : sims 1 m0 (open_blk None false 1 facts0) y0).
    { unfold y0, yn, strip.
      constructor; cbn [open_blk new_frame facts0 fpos fnf fnblk fblk fE_ fC fA fH fend fbad]; try reflexivity; try (constructor; fail).
      - rewrite Ph. unfold cp. lia.
      - unfold beta, jmp, cb. cbn. lia.
      - rewrite repeat_length. unfold iota, jmp, ci. cbn. lia.
      - intros c [].
      - intros i a H. destruct i; discriminate H.
      - intros j a H. left. apply nth_error_In, repeat_spec in H. subst a. eexists. reflexivity.
      - unfold mblk, bmap. cbn [map fst snd bpar bloop bs be]. rewrite B0e, !Ph. replace (1 + cp) with (fpos w1) by (unfold cp; lia). reflexivity.
      - intros i Hi. unfold has. cbn [open_blk fblk fnblk facts0]. rewrite alook_cons. destruct (Nat.eqb 0 i) eqn:E; [discriminate|]. apply Nat.eqb_neq in E. lia.
      - intros i bl [E|[]]. injection E as <- <-. split; [cbn; lia|]. split; [intros q Q; discriminate Q|]. cbn [bs be fpos open_blk facts0].
        split; [lia|]. split; [lia|]. split; [lia|]. rewrite !Ph. lia.
      - intros c [].
      - intros c [].
      - intros a [].
      - intros i o [].
      - intros r []. }
    assert (C0 : forall x h0, 1 <= fpos x -> cbnd 1 x (mkC h0 0 (inr None) None)).
    { intros x h0 Hx. split; [cbn; lia|]. split; [intros a Q; discriminate Q|intros a Q; discriminate Q]. }
    assert (S0 : sims 1 m0 w0 y0).
    { unfold w0. apply sim_Cx; [apply sim_Cx; [exact Si|apply C0; cbn; lia]|apply C0; cbn; lia]. }
    assert (B0 : fbnd FI 1 w0 Fa).
    { split; [intros ? ? []|]. split; [intros ? ? ? []|]. split; [split; cbn; lia|]. split; [cbn; lia|exact I]. }
    assert (Hb0 : 0 < fnblk w0) by (cbn; lia).
    pose proof (@sim_params _ P rf rh RV cp cb ci (Some b) Fn FI rb m0 h 0 Fa w0 y0 S0 B0 Hb0) as D.
    rewrite EG, B0e in D.
    destruct (declare_params P h 0 Fa w0) as [F1 x1]. destruct (declare_params P h (fnblk w1) G y0) as [G1 y1]. destruct D as (-> & [S1 M1] & B1).
    assert (Al : forall p, In p (params h) -> alook_ Am (fst p) = if holder_ (snd p) then Some (HArg 0 0 (fst p)) else None)
      by (intros p I; apply alook_params; assumption).
    destruct (@bind_sim F1 (params h) Al x1 y1 S1) as (S2 & M2 & I2).
    change (fold_left (fx F1) (Aparams 0 0 (params h)) x1)
      with (fold_left (fun (w : facts) (pa : nat * hid) => with_E (s3_copy (nodes (snd pa)) (vnodes F1 (fst pa))) (with_C (mkC (snd pa) 0 (inr None) None) w))
              (map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params h))) x1) in S2, M2, I2.
    set (x2 := fold_left _ (map _ _) x1) in *.
    change (fold_left (fy (ren_A rh Am) (rF rf rh cp cb m0 F1)) (params h) y1)
      with (fold_left (fun (w : facts) (p : nat * ty) => match alook_ (ren_A rh Am) (fst p) with
                         | Some ha => with_E (s3_copy (nodes ha) (vnodes (rF rf rh cp cb m0 F1) (fst p))) w | None => w end) (params h) y1) in S2.
    set (y2 := fold_left _ (params h) y1) in *.
    assert (M12 : mono x1 x2) by exact M2.
    assert (B2 : fbnd FI 1 x2 F1) by (eapply fbnd_mono; [exact M12|exact B1]).
    assert (Hb2 : 0 < fnblk x2) by (destruct M1 as (_ & Q1 & _); destruct M2 as (_ & Q2 & _); lia).
    set (LPm := fun (m:maps) (_:list inst) => m = m0). set (Site := fun (_:nat) (_:list nat) => True).
    assert (Sites : Forall (sites Site) (body h)).
    { apply Forall_forall. intros s _. apply Forall_forall. intros q _. destruct q; exact I. }
    assert (K : callS rf rh cp cb ci (Some b) Fn FI rb LPm Site (call_s P dt stop d) (plain (call_s P dt stop d))).
    { apply (@call_sim _ P dt rf rh rh_inj_ eq_refl RV RO rh_arg_ RR cp cb ci (Some b) Fn FI rb eq_refl BV BO FnS stop k).
      - intro f. reflexivity.
      - intros a c. split; intro H; exact H.
      - intros. exact I. }
    pose proof (@body_sim _ P dt rf rh rh_inj_ eq_refl RV RO cp cb ci (Some b) Fn FI rb eq_refl BV BO LPm Site _ _ K
                  (body h) m0 0 (map fst (params h)) F1 x2 y2 [] Sites S2 B2 Hb2 eq_refl) as C.
    rewrite (walk_plain P dt (call_s P dt stop d)) in C. rewrite B0e in C.
    destruct (walk_body P dt (call_s P dt stop d) (body h) 0 (map fst (params h)) F1 x2) as [F3 x3].
    destruct (walk_body P dt (call_s P dt stop d) (body h) (fnblk w1) (map fst (params h)) (rF rf rh cp cb m0 F1) y2) as [G3 y3].
    destruct C as (m' & Av & E & S3 & B3 & Em). cbn [fst snd] in *. unfold LPm in Em. subst m' G3.
    assert (Hb3 : 0 < fnblk x3) by (destruct Av as [(_ & Q & _) _]; lia).
    pose proof (@sim_close rf rh cp cb ci (Some b) Fn rb 1 m0 x3 y3 0 (le_n 1) S3 Hb3) as Sc. rewrite B0e in Sc.
    set (wm := close_blk 0 x3) in *. set (wk := close_blk (fnblk w1) y3) in *.
    assert (Mt : mono x2 wm) by (eapply mono_trans; [exact (proj1 Av)|apply close_mono]).
    assert (Mw : mono w0 wm) by (eapply mono_trans; [exact M1|eapply mono_trans; [exact M12|exact Mt]]).
    intros [Up Lt]. split; [|split; [exact (s_E_ Sc)|split; [reflexivity|reflexivity]]].
    match goal with |- renamed _ _ _ _ _ _ (mkF ?a1 ?a2 ?a3 ?a4 ?a5 ?a6 ?a7 ?a8 ?a9 ?a10 ?a11) => set (zz := mkF a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11); set (zy := mkF a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (falt wk)) end.
    assert (Rn : renamed rh rb (phi cp m0) (beta cb m0) (iota ci m0) wm zy).
    2:{ (* the place behind the callee *)
      assert (Ez : falt zz = Catch (fnblk w1) (ffid (rF rf rh cp cb m0 F3)) None (fpos wk) :: falt zy) by reflexivity.
      match type of Up with forall r, In r (falt ?u) -> _ => change u with zz in Up, Lt end.
      assert (Drop : forall s a, a < fpos wk -> leads zz s a -> leads zy s a).
      { intros s a La. exact (@leads_drop zy zz _ _ _ _ eq_refl eq_refl Ez Up s a La). }
      assert (An : forall f0 i, ancestors zz f0 i = ancestors zy f0 i).
      { induction f0 as [|f0 IH0]; intro i; [reflexivity|]. cbn [ancestors]. change (blook zz i) with (blook zy i). destruct (bpar (blook zy i)); rewrite ?IH0; reflexivity. }
      assert (Bo : forall i, blocks_of zz i = blocks_of zy i) by (intro i; exact (An _ _)).
      assert (Bn : forall h0 b', born_within zz h0 b' = born_within zy h0 b').
      { intros h0 b'. unfold born_within, within_. destruct (hborn h0) as [[bo so]|]; [rewrite Bo|]; reflexivity. }
      destruct Rn as [Ra Rb Rc Rd Re Rf Rg Rh0 Ri Rj Rk Rl]. constructor; try assumption.
      - intros h0 i a Ih Ha H. apply (Rb h0 i a Ih Ha), Drop; [|exact H]. rewrite (s_pos Sc). apply phi_s. pose proof (b_acc S3 a (nth_error_In _ _ Ha)). cbn. lia.
      - intros h0 bo so Ih Hb I0. right. exact (Rd h0 bo so Ih Hb I0).
      - intros h0 b' Ih Ib Lp Bw. rewrite Bo in Ib. rewrite Bn in Bw. destruct (Rk h0 b' Ih Ib Lp Bw) as (b0 & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8). exists b0. repeat (split; [assumption|]). split.
        + intro H. apply E7, Drop; [|exact H]. exact (Lt b' Lp).
        + intro H. destruct (E8 H) as [I0|(f0 & l0 & I0)]; [left; right; exact I0|right; exists f0, l0; right; exact I0]. }
    refine (@sim_renamed rf rh rh_inj_ RV cp cb ci (Some b) rp_low_ Fn rb eq_refl BV BO 0 m0 wm wk zy Sc (or_intror I)
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _).
    intros c I. change (In c (forever (Nat.pred (fpos w1)) HStat :: forever (Nat.pred (fpos w1)) (rh HRet)
          :: map (fun pa => forever (Nat.pred (fpos w1)) (snd pa)) (ren_A rh Am) ++ fC wk)) in I.
    assert (Fe : forall h0, forever (Nat.pred (fpos w1)) (rh h0) = rcv rh cp cb m0 (mkC h0 0 (inr None) None)).
    { intro h0. unfold forever, rcv, Renaming.rcov. cbn [chid clo chi_blk cseq option_map]. rewrite Ph. reflexivity. }
    destruct I as [<-|[<-|I]].
    - exists (mkC HStat 0 (inr None) None). split; [|exact (Fe HStat)]. apply (proj2 (proj2 (proj2 Mw))). cbn. left. reflexivity.
    - exists (mkC HRet 0 (inr None) None). split; [|exact (Fe HRet)]. apply (proj2 (proj2 (proj2 Mw))). cbn. right. left. reflexivity.
    - apply in_app_iff in I as [I|I]; [|exact (s_C_ Sc c I)].
      apply in_map_iff in I as (pa & <- & I). unfold ren_A in I. apply in_map_iff in I as (qa & <- & I). cbn [fst snd].
      unfold Am, Aparams in I. apply in_map_iff in I as (p & <- & I). apply filter_In in I as [I Cp]. cbn [fst snd].
      exists (mkC (HArg 0 0 (fst p)) 0 (inr None) None). split; [|apply Fe]. apply (proj2 (proj2 (proj2 Mt))). apply I2; assumption. Qed.

  Lemma placed_from_alone : let x := place P dt stop d F (call_A F w1 h args) (call_R F w1) h g b w1 in
    let '(wm,A,R) := facts_at P dt stop d (g :: fstack F) h in
    s7_s8_ok wm -> s11_routes_ok h wm A R -> s7_s8_ok (with_pre x) /\ s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x).
  Proof. cbv zeta. pose proof alone_placed as Q. cbv zeta in Q. destruct (facts_at P dt stop d (g :: fstack F) h) as [[wm A] R].
    destruct Q as (Rn & E & EA & ER). intros Ok Rt. split.
    - exact (@renaming_ok rh rb (phi cp m0) (beta cb m0) (iota ci m0) rh_inj_ rb_inj_ (phi_s cp m0) (iota_s ci m0) wm _ Rn Ok).
    - rewrite EA, ER. change (ihost (place P dt stop d F (call_A F w1 h args) (call_R F w1) h g b w1)) with h.
      exact (@routes_ren rh rh_inj_ eq_refl h wm _ A R E Rt). Qed.
End Placed.

(** (A'): a callee accepted alone at depth [d] is accepted where K places it *)
Theorem placed_ok : forall P dt entry, wf P entry = true -> forall stop d n g stack,
  In n (reachable (res_prog P) entry) -> find_fn (res_prog P) n = Some g ->
  (forall n' h s, In n' (reachable (res_prog P) entry) -> find_fn (res_prog P) n' = Some h ->
     let '(w,Ar,R) := facts_at (res_prog P) dt stop d s h in s7_s8_ok w /\ (n' <> entry -> s11_routes_ok h w Ar R)) ->
  forall x, In x (snd (facts_K (res_prog P) dt stop d stack g)) ->
  s7_s8_ok (with_pre x) /\ s11_routes_ok (ihost x) (with_pre x) (iA x) (iR x).
Proof. intros P dt entry W stop d n g stack Hn Hg IH x Hx.
  pose proof (@K_main P dt entry W stop d n g stack Hg) as K.
  destruct (facts_at (res_prog P) dt st_sig d stack g) as [[wm Am] Rm]. destruct (facts_K (res_prog P) dt stop d stack g) as [[[wk Ak] Rk] L].
  destruct K as (_ & _ & _ & _ & Gd). cbn [snd] in Hx. rewrite Forall_forall in Gd.
  destruct (Gd x Hx) as (F & w1 & h & g' & args & b & -> & Eh & Ig & Ar & F0 & St & _ & Pw & Bw).
  destruct (found_in _ _ Hg) as [Ig0 _].
  assert (Hg' : In g' (reachable (res_prog P) entry)) by (exact (proj2 (reachable_closed (res_prog P) entry) n g g' Hn Hg Ig)).
  assert (Ne : g' <> entry) by (intros ->; exact (proj2 (wf_parts P entry W) g Ig0 Ig)).
  pose proof (IH g' h (g' :: fstack F) Hg' Eh) as A.
  pose proof (@placed_from_alone (res_prog P) dt stop d F w1 h g' b args (params_apart P g' Eh) Ar F0 Pw Bw) as Q. cbv zeta in Q.
  destruct (facts_at (res_prog P) dt stop d (g' :: fstack F) h) as [[wh Ah] Rh]. destruct A as [A1 A2]. exact (Q A1 (A2 Ne)). Qed.
End WithTable.

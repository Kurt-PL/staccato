(** KurtDecide.v -- the premises of [KurtInstances.instances_accepted] as one boolean, for a programme given by finite lists: the types, the signatures
    and generic subroutines, the instances, and the subroutines that are accepted as they stand (dispatchers of pointer types among them). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Lower Syntax Rule Check Wf ModuleInline Resolve CrossRoutes InstanceFrame InstanceWalkRel InstanceWalk InstanceAccept CallContract Trace TraceSem Honest InstanceWrite InstanceWritten KurtTypes KurtInstances KurtTable InstanceDecide OwnNames.
Import ListNotations.
Section Decide.
Variable fld : nat -> list (nat*kty).
Variable cp : nat -> bool.
Variable tys : list kty.
Hypothesis Ok : tab_ok fld cp tys = true.
Hypothesis Fd : forall d, NoDup (map fst (fld d)) /\ (forall ft, In ft (fld d) -> is_elf (fst ft) = true -> fst ft = fE).
#[local] Instance tb : Table := tab fld cp tys Ok.
Variables (pn enc : nat -> nat -> nat) (mv ix : nat -> nat).
Hypothesis pn_inj : forall p i q j, pn p i = pn q j -> p = q /\ i = j.
Hypothesis enc_mv : forall v i, mv (enc v i) = v.
Hypothesis enc_ix : forall v i, ix (enc v i) = i.
Hypothesis enc_st : forall v i, isstatn (enc v i) = false.
(** the signatures; [J]: those that have a body *)
Variables (GL:list gsub) (J:nat -> bool).
Definition G_ (k:nat) : option gsub := nth_error GL k.
Definition all_ (_:Syntax.place) := true.
Abbreviation Has := (fun t => In t tys).
Abbreviation at_ := (targs_at (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) enc mv ix all_ all_).
Abbreviation LT := (lty (cell_ tys) (str_ tys) (pst_ tys) cp dat_).
Abbreviation own_ := (own (cell_ tys) (str_ tys) (pst_ tys) cp dat_ pn).
Abbreviation hd_ := (headings (cell_ tys) (str_ tys) (pst_ tys) cp dat_ G_ pn).
(** an instance: its number, the generic subroutine, the types written, and where its calls go *)
Record ent := mkE { e_n : nat; e_k : nat; e_f : nat -> kty; e_fn : nat -> nat }.
Definition ifn (e:ent) : fn := match G_ (e_k e) with Some g => write (at_ (e_f e) (e_fn e) no_cm) (hd_ g) (e_n e) (own_ (e_k e) g) | None => mkFn (e_n e) [] None None [] end.
Variables (main:fn) (IL:list ent) (OL:list (fn * (nat -> list nat))).
Definition whole_ : prog := main :: map ifn IL ++ map fst OL.
Definition none (o:option nat) : bool := match o with None => true | _ => false end.
Definition of_sig (g:gsub) (s:slot) : bool := match s with SlP p _ => smem_ p (map fst (g_ps g)) | _ => true end.
Definition sig_b (g:gsub) : bool :=
  nodup_b (map fst (g_ps g)) && forallb (fun pt => mem tys (snd pt)) (g_ps g) && match g_ret g with Some t => mem tys t | None => true end &&
  forallb (fun ab => of_sig g (fst ab) && of_sig g (snd ab)) (g_rs g).
Definition sub_b (k:nat) (g:gsub) : bool :=
  nodup_b (map fst (g_calls g)) && forallb (fun c => smem_ c (map fst (g_calls g))) (fn_calls (own_ k g)) &&
  forallb (fun c => match G_ (fst (snd c)) with Some g' => forallb (fun pt => mem tys (psub (snd (snd c)) (snd pt))) (g_ps g') | None => false end) (g_calls g) &&
  forallb (fun o => negb (Nat.eqb (enc (mv o) (ix o)) o)) (keys (flat_map obs (g_body g))) &&
  gen_ok (at_ KPar (fun c => c) (fun _ _ => 0)) (hd_ g) (own_ k g) && none (check_frame (hd_ g) no_dtor false false (own_ k g)).
Definition fits_b (f:nat -> kty) : bool :=
  forallb (fun t => mem tys (psub f t)) tys &&
  forallb (fun t => match t with KPar i => negb (cp i) || forallb (fun qu => negb (excl_ty (Some (snd qu)))) (leaves (LT (f i))) | _ => true end) tys.
Definition opt_b (a b:option kty) : bool := match a, b with Some x, Some y => kty_eqb x y | None, None => true | _, _ => false end.
Fixpoint all2 {A B} (p:A -> B -> bool) (l:list A) (l':list B) : bool := match l, l' with [], [] => true | x::r, y::r' => p x y && all2 p r r' | _, _ => false end.
Definition rs_eqb (a b:slot*slot) : bool := slot_eqb (fst a) (fst b) && slot_eqb (snd a) (snd b).
Definition prov_b (fa:nat -> kty) (a:gsub) (fm:nat -> kty) (m:gsub) : bool :=
  all2 (fun x y => Nat.eqb (fst x) (fst y) && kty_eqb (psub fa (snd x)) (psub fm (snd y))) (g_ps a) (g_ps m) &&
  opt_b (option_map (psub fa) (g_ret a)) (option_map (psub fm) (g_ret m)) && all2 rs_eqb (g_rs a) (g_rs m).
Definition meets_b (nm:nat -> list nat) (f:nat -> kty) (g:gsub) (h:fn) : bool :=
  all2 Nat.eqb (map fst (params h)) (flat_map (fun pt => nm (fst pt)) (g_ps g)) && nodup_b (map fst (params h)) &&
  forallb (fun pt => Nat.eqb (length (nm (fst pt))) (length (types_of (LT (psub f (snd pt)))))) (g_ps g) &&
  all2 ty_eqb (map snd (params h)) (flat_map (fun pt => types_of (LT (psub f (snd pt)))) (g_ps g)) &&
  match ret h, g_ret g with Some u, Some t => ty_eqb u (LT (psub f t)) | None, None => true | _, _ => false end &&
  forallb (fun ab => slot_in (fst ab) (snd ab) (prod_routes nm (g_rs g))) (s12_routes h) && Bool.eqb (further_ret (s12_routes h)) (further_ret (g_rs g)).
Definition link_b (e:ent) (c:nat * (nat * (nat -> kty))) : bool :=
  match G_ (fst (snd c)) with None => false | Some gs =>
    let f' := fun i => psub (e_f e) (snd (snd c) i) in
    match find (fun e' => Nat.eqb (e_n e') (e_fn e (fst c))) IL with
    | Some e' => match G_ (e_k e') with Some a => J (e_k e') && fits_b (e_f e') && prov_b (e_f e') a f' gs | None => false end
    | None => match find (fun o => Nat.eqb (fname (fst o)) (e_fn e (fst c))) OL with Some o => meets_b (snd o) f' gs (fst o) | None => false end end end.
Definition ent_b (e:ent) : bool := match G_ (e_k e) with Some g => J (e_k e) && fits_b (e_f e) && forallb (link_b e) (g_calls g) | None => false end.
Definition all_b : bool :=
  forallb sig_b GL && forallb (fun kg => negb (J (fst kg)) || sub_b (fst kg) (snd kg)) (combine (seq 0 (length GL)) GL) &&
  forallb ent_b IL && nodup_b (map fname whole_) && forallb own_b whole_ && none (check_frame whole_ no_dtor false true main) &&
  forallb (fun o => none (check_frame whole_ no_dtor false false (fst o))) OL && forallb (fun n => smem_ n (map fname whole_)) (reachable whole_ (fname main)).

Lemma mem_in : forall t, mem tys t = true -> In t tys.
Proof. intros t H. unfold mem in H. apply existsb_exists in H as (u & I & E). apply kty_eqb_eq in E. subst. exact I. Qed.
Lemma none_ok : forall P i r g, none (check_frame P no_dtor i r g) = true -> frame_ok P no_dtor i r g.
Proof. intros P i r g H. apply (proj1 (check_frame_spec _ _ _ _ _)). destruct (check_frame P no_dtor i r g); [discriminate H|reflexivity]. Qed.
Lemma all2_eq : forall (A:Type) (p:A -> A -> bool), (forall a b, p a b = true -> a = b) -> forall l l', all2 p l l' = true -> l = l'.
Proof. intros A p H. induction l as [|x l IH]; intros [|y l'] E; try discriminate E; [reflexivity|]. cbn [all2] in E. apply andb_prop in E as [E1 E2]. rewrite (H _ _ E1), (IH _ E2). reflexivity. Qed.
Lemma RP_ : represents fld (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has. Proof. exact (tab_represents fld cp tys Ok Fd). Qed.
Lemma sig_ok : forall g, sig_b g = true -> sound_sig Has g.
Proof. intros g H. unfold sig_b in H. apply andb_prop in H as [H R]. apply andb_prop in H as [H T]. apply andb_prop in H as [N P]. rewrite forallb_forall in P, R. constructor.
  - apply nodup_iff, N.
  - split; [intros p t I; exact (mem_in _ (P (p,t) I))|]. intros t E. rewrite E in T. exact (mem_in _ T).
  - intros a b p l I E. specialize (R (a,b) I). cbn [fst snd] in R. apply andb_prop in R as [R1 R2]. destruct E as [-> | ->]; apply smem_iff; assumption. Qed.
Lemma sub_ok : forall k g, sub_b k g = true -> sound_sub (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has G_ pn enc mv ix all_ all_ k g.
Proof. intros k g H. unfold sub_b in H. apply andb_prop in H as [H F]. apply andb_prop in H as [H Ge]. apply andb_prop in H as [H Ap]. apply andb_prop in H as [H Cg]. apply andb_prop in H as [N Cn].
  rewrite forallb_forall in Cn, Cg, Ap. constructor.
  - split; [apply nodup_iff, N|]. split; [intros c I; apply smem_iff, Cn, I|]. intros c k' r I. specialize (Cg _ I). cbn [fst snd] in Cg. destruct (G_ k') as [g'|]; [|discriminate Cg]. exists g'. split; [reflexivity|].
    intros p t J0. rewrite forallb_forall in Cg. exact (mem_in _ (Cg (p,t) J0)).
  - intros v i I. specialize (Ap _ I). rewrite enc_mv, enc_ix, Nat.eqb_refl in Ap. discriminate Ap.
  - exact Ge.
  - exact (none_ok _ _ _ _ F). Qed.
Lemma fits_ok : forall f, fits_b f = true -> fits (cell_ tys) (str_ tys) (pst_ tys) cp dat_ Has f.
Proof. intros f H. unfold fits_b in H. apply andb_prop in H as [A B]. rewrite forallb_forall in A, B. constructor; [intros t I; exact (mem_in _ (A t I))|].
  intros i I C q u J0. specialize (B _ I). cbn beta iota in B. rewrite C in B. cbn [negb orb] in B. rewrite forallb_forall in B. specialize (B _ J0). apply negb_true_iff in B. exact B. Qed.
Lemma rs_ok : forall a b, rs_eqb a b = true -> a = b.
Proof. intros [a b] [c d] H. unfold rs_eqb in H. cbn [fst snd] in H. apply andb_prop in H as [A B]. rewrite (slot_eqb_ok _ _ A), (slot_eqb_ok _ _ B). reflexivity. Qed.
Lemma prov_ok : forall fa a fm m, prov_b fa a fm m = true -> provides fa a fm m.
Proof. intros fa a fm m H. unfold prov_b in H. apply andb_prop in H as [H R]. apply andb_prop in H as [P O]. split; [|split; [|exact (all2_eq _ _ rs_ok _ _ R)]].
  - revert P. generalize (g_ps m). induction (g_ps a) as [|x l IH]; intros [|y l'] P; try discriminate P; constructor; cbn [all2] in P; apply andb_prop in P as [P1 P2]; [|exact (IH _ P2)].
    apply andb_prop in P1 as [A B]. split; [apply Nat.eqb_eq, A|apply kty_eqb_eq, B].
  - destruct (option_map (psub fa) (g_ret a)), (option_map (psub fm) (g_ret m)); try discriminate O; [|reflexivity]. apply kty_eqb_eq in O. subst. reflexivity. Qed.
Lemma meets_ok : forall nm f g h, meets_b nm f g h = true -> meets (cell_ tys) (str_ tys) (pst_ tys) cp dat_ f g h.
Proof. intros nm f g h H. unfold meets_b in H. apply andb_prop in H as [H Fu]. apply andb_prop in H as [H Rt]. apply andb_prop in H as [H Re]. apply andb_prop in H as [H Ty]. apply andb_prop in H as [H Le]. apply andb_prop in H as [Nm Nd].
  rewrite forallb_forall in Le, Rt. exists nm. split; [exact (all2_eq _ _ (fun a b => proj1 (Nat.eqb_eq a b)) _ _ Nm)|]. split; [apply nodup_iff, Nd|]. split; [intros p t I; exact (proj1 (Nat.eqb_eq _ _) (Le _ I))|].
  split; [exact (all2_eq _ _ InstanceWrite.ty_eqb_eq _ _ Ty)|]. split; [|split; [|exact (Bool.eqb_prop _ _ Fu)]].
  - destruct (ret h) as [u|], (g_ret g) as [t|]; try discriminate Re; [|reflexivity]. apply InstanceWrite.ty_eqb_eq in Re. subst. reflexivity.
  - intros a b I. specialize (Rt _ I). cbn [fst snd] in Rt. unfold slot_in in Rt. apply existsb_exists in Rt as ([c d] & J0 & E). cbn [fst snd] in E. apply andb_prop in E as [E1 E2]. rewrite (slot_eqb_ok _ _ E1), (slot_eqb_ok _ _ E2). exact J0. Qed.
Lemma ifn_name : forall e, fname (ifn e) = e_n e. Proof. intro e. unfold ifn. destruct (G_ (e_k e)); reflexivity. Qed.
Lemma find_in : forall (Q:prog) h, NoDup (map fname Q) -> In h Q -> find_fn Q (fname h) = Some h.
Proof. induction Q as [|x Q IH]; intros h D I; [destruct I|]. cbn [map] in D. apply NoDup_cons_iff in D as [D1 D2]. unfold find_fn. cbn [find]. destruct (Nat.eqb_spec (fname x) (fname h)) as [E|Ne].
  - destruct I as [->|I]; [reflexivity|]. destruct D1. rewrite E. exact (in_map fname _ _ I).
  - destruct I as [->|I]; [destruct (Ne eq_refl)|exact (IH h D2 I)]. Qed.
Lemma own_res : forall h, own_b h = true -> resolve_fn h = h.
Proof. intros h H. unfold own_b in H. cbv zeta in H. apply andb_prop in H as [A B]. apply nodup_iff in A. rewrite forallb_forall in B. apply own_resolved; [exact A|]. intros v I. apply negb_true_iff, (B v I). Qed.
Theorem decided : all_b = true -> instances_of (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has G_ pn enc mv ix all_ all_ (fun k => J k = true) whole_ (fname main) /\ check_module whole_ no_dtor (fname main) = None.
Proof. intro H. unfold all_b in H. apply andb_prop in H as [H Rc]. apply andb_prop in H as [H Fo]. apply andb_prop in H as [H Fm]. apply andb_prop in H as [H Ow]. apply andb_prop in H as [H Nd]. apply andb_prop in H as [H En]. apply andb_prop in H as [Sg Sb].
  rewrite forallb_forall in Rc, Fo, Ow, En, Sg, Sb. apply nodup_iff in Nd.
  assert (Rs : res_prog whole_ = whole_) by (unfold res_prog; rewrite <- (map_id whole_) at 2; apply map_ext_in; intros h I; exact (own_res h (Ow h I))).
  assert (S1 : forall k g, G_ k = Some g -> sound_sig Has g) by (intros k g E; apply sig_ok, Sg; exact (nth_error_In _ _ E)).
  assert (S2 : forall k g, G_ k = Some g -> J k = true -> sound_sub (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has G_ pn enc mv ix all_ all_ k g).
  { intros k g E Jk. apply sub_ok. assert (I : In (k,g) (combine (seq 0 (length GL)) GL)). { apply in_combine_nth. exists k. split; [|exact E]. rewrite nth_error_seq. assert (L : k < length GL) by (apply nth_error_Some; unfold G_ in E; congruence). apply Nat.ltb_lt in L. rewrite L. reflexivity. }
    specialize (Sb _ I). cbn [fst snd] in Sb. rewrite Jk in Sb. exact Sb. }
  assert (Io : instances_of (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has G_ pn enc mv ix all_ all_ (fun k => J k = true) whole_ (fname main)).
  { unfold instances_of. rewrite Rs. intros n I. specialize (Rc n I). apply smem_iff in Rc. apply in_map_iff in Rc as (h & <- & Ih). exists h. split; [exact (find_in _ h Nd Ih)|].
    assert (Ne : In h (map ifn IL ++ map fst OL) -> fname h <> fname main) by (intros J0 E; cbn [whole_ map] in Nd; apply NoDup_cons_iff in Nd as [N _]; apply N; rewrite <- E; exact (in_map fname _ _ J0)).
    destruct Ih as [<-|Ih]; [left; rewrite Nat.eqb_refl; exact (none_ok _ _ _ _ Fm)|]. specialize (Ne Ih). apply in_app_iff in Ih as [Ih|Ih].
    - right. split; [exact Ne|]. apply in_map_iff in Ih as (e & <- & Ie). rewrite ifn_name. pose proof (En e Ie) as Eb. unfold ent_b in Eb. destruct (G_ (e_k e)) as [g|] eqn:Eg; [|discriminate Eb]. apply andb_prop in Eb as [Eb Lk]. apply andb_prop in Eb as [Jk Ft].
      exists (e_k e), (e_f e), (e_fn e). split; [exists g; split; [exact Eg|]; split; [exact Jk|]; split; [exact (fits_ok _ Ft)|unfold ifn; rewrite Eg; reflexivity]|].
      intros g0 c k' r gs E0 Ic E1. rewrite Eg in E0. injection E0 as <-. rewrite forallb_forall in Lk. specialize (Lk _ Ic). unfold link_b in Lk. cbn [fst snd] in Lk. rewrite E1 in Lk. cbv zeta in Lk.
      destruct (find (fun e' => Nat.eqb (e_n e') (e_fn e c)) IL) as [e'|] eqn:Fe.
      + apply find_some in Fe as [Ie' Ne']. apply Nat.eqb_eq in Ne'. destruct (G_ (e_k e')) as [a|] eqn:Ea; [|discriminate Lk]. apply andb_prop in Lk as [Lk Pv]. apply andb_prop in Lk as [Ja Fa]. exists (ifn e'). split.
        * rewrite <- Ne', <- ifn_name. apply (find_in _ _ Nd). right. apply in_or_app. left. exact (in_map ifn _ _ Ie').
        * apply (implantation_meets fld (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has G_ pn enc mv ix pn_inj enc_mv enc_ix enc_st all_ all_ RP_ (fun k => J k = true) S1) with (n := e_n e') (k := e_k e') (fa := e_f e') (fn_ := e_fn e') (a := a);
            [exists a; split; [exact Ea|]; split; [exact Ja|]; split; [exact (fits_ok _ Fa)|unfold ifn; rewrite Ea; reflexivity]|exact Ea|exact (prov_ok _ _ _ _ Pv)].
      + destruct (find (fun o => Nat.eqb (fname (fst o)) (e_fn e c)) OL) as [o|] eqn:Fo_; [|discriminate Lk]. apply find_some in Fo_ as [Io No]. apply Nat.eqb_eq in No. exists (fst o). split; [|exact (meets_ok _ _ _ _ Lk)].
        rewrite <- No. apply (find_in _ _ Nd). right. apply in_or_app. right. exact (in_map fst _ _ Io).
    - left. apply Nat.eqb_neq in Ne. rewrite Ne. apply in_map_iff in Ih as (o & <- & Io). exact (none_ok _ _ _ _ (Fo o Io)). }
  split; [exact Io|]. exact (instances_accepted fld (cell_ tys) (str_ tys) (pst_ tys) cp dat_ (what_ tys) Has G_ pn enc mv ix pn_inj enc_mv enc_ix enc_st all_ all_ RP_ (fun k => J k = true) S1 S2 whole_ (fname main) Io). Qed.
End Decide.

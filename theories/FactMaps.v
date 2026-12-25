(** FactMaps.v -- acceptance is monotone under a map of facts. *)
(** [x]: the facts of the body to be judged (an instance, with the reference
    constituents of a [T] value apart); [y]: those of an accepted body (the generic one, where they are one).  [hom_accept]: (7),(8) of [y] give
    those of [x].
    That the walks of a generic body and of its instance give facts so related is proved in InstanceWalk.v and InstanceAccept.v. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule Check TableSample.
Import ListNotations.
Set Implicit Arguments.

Section Hom.
  Variables x y : facts.
  Variables (phi : hid -> hid) (cv : cover -> cover) (img : hold -> hold -> Prop) (pos : nat -> nat).
  Definition nm (n:node) : node := mkN (phi (nh n)) (nd n) (ng n).
  Definition pend (o:nat*nat) : nat*nat := (fst o, pos (snd o)).

  (** the lifetime of something that a reference made depends on: of no other is anything asked *)
  Definition relied (c:cover) : Prop := exists h, In h (fH x) /\ dep_cover x (hnode h) c.
  Lemma relied_of : forall h c, In h (fH x) -> dep_cover x (hnode h) c -> relied c.
  Proof. intros h c I D. exists h. split; assumption. Qed.

  Record fhom : Prop := {
    m_pos : forall p q, p <= q -> pos p <= pos q;
    m_nb : fnblk y = fnblk x;
    m_bpar : forall i, bpar (blook y i) = bpar (blook x i);
    m_bloop : forall i, bloop (blook y i) = bloop (blook x i);
    m_bs : forall i, bs (blook y i) = pos (bs (blook x i));
    m_be : forall i, be (blook y i) = pos (be (blook x i));
    (* a trace is taken to a trace, and what goes on from the end of a loop goes on *)
    m_br : forall p a, leads x p a -> leads y (pos p) (pos a);
    m_brk : forall b, bloop (blook x b) = true -> left y (be (blook y b)) -> left x (be (blook x b));
    (* an object that is noted as never destroyed is noted so before the map too *)
    m_stay : forall h bo so, In h (fH x) -> hborn h = Some (bo,so) -> ~ In star (hpath h) -> In (stay_mark (pend (bo,so))) (falt y) -> In (stay_mark (bo,so)) (falt x);
    m_bad : fbad x = true -> fbad y = true;
    m_E : forall a b, In (a,b) (fE_ x) -> depends (fE_ y) (nm a) (nm b);
    (* lifetimes *)
    m_C : forall c, relied c -> In (cv c) (fC y) /\ chid (cv c) = phi (chid c);
    m_reach : forall c a, relied c -> reaches (fst (cov_end x c)) a = true -> reaches (fst (cov_end y (cv c))) (pos a) = true;
    m_lap : forall c b, relied c -> reaches (fst (cov_end x c)) (S (be (blook x b))) = true ->
                        reaches (fst (cov_end y (cv c))) (S (be (blook y b))) = true;
    m_clo : forall c a, relied c -> cov_lo c <= a -> cov_lo (cv c) <= pos a;
    m_lo : forall c b, relied c -> cov_lo c < bs (blook x b) -> cov_lo (cv c) < bs (blook y b);
    m_outlives : forall c h bo so, relied c -> In h (fH x) -> hborn h = Some (bo,so) -> ~ In star (hpath h) ->
                        later (cov_end x c) (Some (be (blook x bo)), Some so) = true ->
                        later (cov_end y (cv c)) (Some (be (blook y bo)), Some (pos so)) = true;
    (* references made: [img h h'] *)
    m_H : forall h, In h (fH x) -> exists h', In h' (fH y) /\ img h h' /\ hnode h' = nm (hnode h) /\ hblk h' = hblk h /\
                        hborn h' = option_map pend (hborn h) /\ hpos h' = pos (hpos h) /\ (In star (hpath h') -> In star (hpath h));
    (* accesses *)
    m_A : forall i a h h', nth_error (fA x) i = Some a -> In h (fH x) -> In h' (fH y) -> img h h' ->
            exists j a', nth_error (fA y) j = Some a' /\ apos a' = pos (apos a) /\
              (s4_overlap (abase a) (apath a) (hbase h) (hpath h) = true -> s4_overlap (abase a') (apath a') (hbase h') (hpath h') = true) /\
              (clash (amode a) (htr h) = true -> clash (amode a') (htr h') = true) /\
              (hown h < i -> hown h' < j);
    (* the walk of a body records no destructor at the end of an object: destructors are calls *)
    m_end : fend y = [] }.

  Hypothesis M : fhom.

  Lemma hom_depends : forall a b, depends (fE_ x) a b -> depends (fE_ y) (nm a) (nm b).
  Proof. intros a b H. induction H as [a b E|a|a b c _ IH1 _ IH2]; [exact (m_E M _ _ E)|apply rt_refl|eapply rt_trans; eassumption]. Qed.
  Lemma hom_nodes : forall n h, In n (nodes h) -> In (nm n) (nodes (phi h)).
  Proof. intros n h [<-|[<-|[<-|[]]]]; unfold nodes, V, nm; cbn; auto. Qed.
  Lemma hom_cover : forall h c, In h (fH x) -> dep_cover x (hnode h) c -> dep_cover y (nm (hnode h)) (cv c).
  Proof. intros h c Ih Q. pose proof Q as (I & m & D & J). destruct (m_C M (@relied_of _ _ Ih Q)) as [I' E]. split; [exact I'|]. exists (nm m). split; [exact (hom_depends D)|].
    rewrite E. apply hom_nodes; exact J. Qed.
  Lemma hom_anc : forall f i, ancestors y f i = ancestors x f i.
  Proof. induction f as [|f IH]; intro i; [reflexivity|]. cbn [ancestors]. rewrite (m_bpar M). destruct (bpar (blook x i)); [rewrite IH|]; reflexivity. Qed.
  Lemma hom_blocks : forall i, blocks_of y i = blocks_of x i.
  Proof. intro i. unfold blocks_of. rewrite (m_nb M). apply hom_anc. Qed.
  Definition pair_ (h h':hold) : Prop := hnode h' = nm (hnode h) /\ hblk h' = hblk h /\
    hborn h' = option_map pend (hborn h) /\ hpos h' = pos (hpos h) /\ (In star (hpath h') -> In star (hpath h)).
  Lemma hom_born : forall h h' b, pair_ h h' -> born_within y h' b = born_within x h b.
  Proof. intros h h' b (_ & _ & B & _). unfold born_within. rewrite B. destruct (hborn h) as [[bo so]|]; [|reflexivity].
    cbn [option_map pend fst]. unfold within_. rewrite hom_blocks. reflexivity. Qed.
  Lemma hom_carried : forall h h' b, In h (fH x) -> pair_ h h' -> s6_carried x h b -> s6_carried y h' b.
  Proof. intros h h' b Ih Q (A & L & B & Nb & Nl & c & D & E). pose proof (@relied_of _ _ Ih D) as Bc. pose proof Q as (N & K & _ & Ps & _). unfold s6_carried. rewrite K, hom_blocks, (m_bloop M), (hom_born b Q), N.
    split; [exact A|]. split; [exact L|]. split; [exact B|]. split; [rewrite Ps, (m_be M); exact (m_br M Nb)|]. split; [intro Z; exact (Nl (m_brk M b L Z))|]. exists (cv c). split; [exact (@hom_cover _ _ Ih D)|]. destruct E as [E|E].
    - left. exact (m_lo M _ Bc E).
    - right. exact (m_lap M _ Bc E). Qed.
  Lemma hom_holds : forall h h' a, In h (fH x) -> pair_ h h' -> holds_at x h a -> holds_at y h' (pos a).
  Proof. intros h h' a Ih (N & _) (c & D & L & E). pose proof (@relied_of _ _ Ih D) as Bc. exists (cv c). rewrite N. split; [exact (@hom_cover _ _ Ih D)|].
    split; [exact (m_clo M Bc L)|exact (m_reach M _ Bc E)]. Qed.
  Lemma hom_used : forall h h' a, In h (fH x) -> pair_ h h' -> still_used x h a -> still_used y h' (pos a).
  Proof. intros h h' a Ih Q. pose proof Q as (N & _ & _ & P & _). intros [[[A B] Na]|(b & C & D)].
    - left. split; [|rewrite P; exact (m_br M Na)].
      unfold s5_live. rewrite P. split; [exact (m_pos M A)|]. destruct B as [B|B].
      + left. exact (m_pos M B).
      + right. exact (hom_holds Ih Q B).
    - right. destruct D as [D Hd]. exists b. split; [exact (hom_carried Ih Q C)|]. split; [|exact (hom_holds Ih Q Hd)]. rewrite (m_bs M), (m_be M). split; apply (m_pos M); lia. Qed.
  Lemma hom_dangles : forall h h', In h (fH x) -> pair_ h h' -> dangles x h -> dangles y h'.
  Proof. intros h h' I (N & _ & B & _ & St). unfold dangles. rewrite B. destruct (hborn h) as [[bo so]|] eqn:Hb; [|auto].
    cbn [option_map pend fst snd]. intros (A & Ns & c & D & E). split; [intro Q; exact (A (St Q))|]. split; [intro Q; exact (Ns (m_stay M h I Hb A Q))|]. exists (cv c). rewrite N.
    split; [exact (@hom_cover _ _ I D)|]. eapply (m_outlives M); [exact (@relied_of _ _ I D)|exact I|exact Hb|exact A|exact E]. Qed.

  (** the map keeps acceptance: (7), (8) *)
  Theorem hom_accept : s7_s8_ok y -> s7_s8_ok x.
  Proof. intros [B H]. split.
    - destruct (fbad x) eqn:Q; [|reflexivity]. rewrite (m_bad M Q) in B. discriminate B.
    - intros h I. destruct (m_H M _ I) as (h' & I' & G & Q). destruct (H _ I') as [D K]. split.
      + intro Z. apply D. exact (hom_dangles I Q Z).
      + intros i a Na (Ov & U & Ow & Cl & En). edestruct (m_A M) as (j & a' & Na' & P & O & C & W); [exact Na|exact I|exact I'|exact G|]. apply (K _ _ Na').
        unfold disturbs. split; [exact (O Ov)|]. split; [rewrite P; exact (hom_used I Q U)|]. split.
        * destruct Ow as [Ow|(b & Ow)]; [left; exact (W Ow)|right; exists b; exact (hom_carried I Q Ow)].
        * split; [exact (C Cl)|]. intros o F. rewrite (m_end M) in F. discriminate F. Qed.
End Hom.

(** the record is not empty of instances: the identity maps any facts onto themselves *)
Lemma fhom_refl : forall x, fend x = [] -> fhom x x (fun h => h) (fun c => c) (fun h h' => h' = h) (fun p => p).
Proof. intros x Z. assert (N : forall n, nm (fun h => h) n = n) by (intros [h d g]; reflexivity).
  assert (P : forall o:nat*nat, pend (fun p => p) o = o) by (intros [a b]; reflexivity).
  constructor; try reflexivity; try (intros; assumption).
  - intros a b H. rewrite !N. apply rt_step. exact H.
  - intros c (h & _ & H). split; [exact (proj1 H)|reflexivity].
  - intros h H. exists h. rewrite N. repeat split; try assumption; try reflexivity.
    + destruct (hborn h) as [o|]; cbn [option_map]; [rewrite P|]; reflexivity.
    + intro; assumption.
  - intros i a h h' Na _ _ ->. exists i, a. repeat split; auto. Qed.

(* ====================== vec-like push and pop, T = a struct of two [$] ====================== *)
(** Judged by computation (not an instance of a theorem).  In [TableSample]: [wid KX sN] = 10 is a box of one [$N] (the generic [T], field 8); [aid 10] the
    vec of them; 21 = {a,b,c: $N}, of which [a],[b] (fields 0, 2) stand for the two constituents; [aid 21] the vec of it *)
#[local] Existing Instance table0.
Definition vecG := aid (wid KX sN). Definition vecI := aid 21.
Definition xN := TRef KX sN.
Definition push_routes (xs:list nat) (v:nat) : list (slot*slot) :=
  flat_map (fun x => [(SlP x 0, SlP v 1); (SlP x 1, SlP v 2); (SlP x 2, SlP v 2); (SlP x 1, SlP x 2); (SlP x 2, SlP x 1)]) xs.
Definition root0 : fn := mkFn' 0 [] None (Some []) [] true.
Definition pushG : fn := mkFn 1 [(1, TRef KX vecG); (2, xN)] None (Some (push_routes [2] 1))
  [SStore (PThru 1 [fE; 8]) 2; SKill 2].
Definition pushI : fn := mkFn 1 [(1, TRef KX vecI); (2, xN); (3, xN)] None (Some (push_routes [2;3] 1))
  [SStore (PThru 1 [fE; 0]) 2; SStore (PThru 1 [fE; 2]) 3; SKill 2; SKill 3].
Definition popG : fn := mkFn 2 [(1, TRef KX vecG)] (Some xN) (Some [])
  [SDecl 4 (TRef KR sN); SRaw 4 sN; SDecl 5 xN; SMng 5 KX 4; SRet [5]].
Definition popI : fn := mkFn 2 [(1, TRef KX vecI)] (Some (TSt 21)) (Some [])
  [SDecl 4 (TRef KR sN); SRaw 4 sN; SDecl 5 (TSt 21); SMng 5 KX 4; SDecl 6 xN; SMng 6 KX 4; SDecl 7 xN; SMng 7 KX 4; SRet [5;6;7]].
Definition accepted_fn (g:fn) : bool :=
  match check_named (res_prog [g; root0]) (fun _ => false) 0 (fname g) with None => true | Some _ => false end.
Example push_pop_generic : accepted_fn pushG = true /\ accepted_fn popG = true.
Proof. vm_compute. split; reflexivity. Qed.
Example push_pop_instance : accepted_fn pushI = true /\ accepted_fn popI = true.
Proof. vm_compute. split; reflexivity. Qed.
(** the other side: without the product of the routes over the two constituents the instance of [push] is refused *)
Example push_needs_product :
  accepted_fn (mkFn 1 (params pushI) None (Some (push_routes [2] 1)) (body pushI)) = false.
Proof. vm_compute. reflexivity. Qed.

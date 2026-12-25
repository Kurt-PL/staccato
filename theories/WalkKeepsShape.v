(** WalkKeepsShape.v -- the walk keeps the shape of [WalkShape.v]; the placed callees and their places. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Rule ModuleInline DepthClosure PathLemma WalkShape.
Import ListNotations.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

End WithTable.
Ltac cnt := unfold le in *; cbn [fpos fnf fnblk fblk fA fC acc with_E with_C with_A with_H with_end with_bad tickw new_frame open_blk close_blk] in *;
  rewrite ?length_app in *; cbn [length] in *; lia.
Section WithTable.
Context {TB:Table}.

(** a placed callee: what is in [iw x] lives in its place [r]; [C] = the lifetimes of the caller, among them those of its arguments and result *)
Definition envx (w1:facts) (x:inst) (b:nat) : env :=
  mkEnv (fun _ => False) (fun _ => False) (map snd (iA x) ++ [iR x]) b (fpos w1).
Record Inst (C:list cover) (r:reg) (x:inst) : Prop := mkInst {
  i_body : exists w1 b, Sg (envx w1 x b) (strip w1) [] [] (iw x) /\ b < fnblk w1 /\ rpar r = b /\
     p0 r = fpos w1 /\ p1 r = fpos (iw x) /\ c0 r = length (fA w1) /\ c1 r = length (fA (iw x)) /\
     b0 r = fnblk w1 /\ b1 r = fnblk (iw x) /\ m0 r = fnf w1 /\ m1 r = fnf (iw x) /\
     ipre x = forever (pred (fpos w1)) HStat :: forever (pred (fpos w1)) (iR x) :: map (fun pa => forever (pred (fpos w1)) (snd pa)) (iA x);
  i_lt : p0 r < p1 r;
  i_par : rpar r < b0 r;
  i_ends : forall c e, In c (fC (iw x)) -> chi_blk c = inr (Some e) -> e < p1 r;
  i_ways : forall y, In y (falt (iw x)) -> match y with Also _ q | Goto _ q => q < p1 r | Leave p _ _ | Stop p => p < p1 r | _ => True end;
  i_anchor : forall u, In u (map snd (iA x) ++ [iR x]) -> (exists f, fr u = Some f /\ f <= m0 r) /\
     exists c e, In c C /\ chid c = u /\ clo c <= p0 r /\ cseq c = None /\ chi_blk c = inr (Some e) /\ p0 r <= e /\ (e <= p0 r \/ p1 r <= e) }.
Lemma Inst_mono : forall C C' r x, incl C C' -> Inst C r x -> Inst C' r x.
Proof. intros C C' r x I [A B M D W E]. constructor; try assumption. intros u Hu. destruct (E u Hu) as (F & c & e & H). split; [exact F|].
  exists c, e. destruct H as (H & K). split; [apply I; exact H|exact K]. Qed.
Lemma Insts_mono : forall C C' rs L, incl C C' -> Forall2 (Inst C) rs L -> Forall2 (Inst C') rs L.
Proof. intros C C' rs L I H. induction H; constructor; [eapply Inst_mono; eauto|assumption]. Qed.

(* ---------- the blocks and the ways that a statement, a declaration, an end leave alone ---------- *)
Lemma decay_blk : forall F w u d n b, fblk (s1_decay F w u d n b) = fblk w.
Proof. intros. unfold s1_decay. destruct (vtype F u) as [[| |[] ?]|]; try reflexivity; destruct d as [[| |[] ?]|]; reflexivity. Qed.
Lemma put_blk : forall F w u d c b, fblk (s3_put F w u d c b) = fblk w.
Proof. intros. unfold s3_put. rewrite decay_blk. reflexivity. Qed.
Lemma define_blk : forall F w v, fblk (snd (s1_define F w v)) = fblk w.
Proof. intros. unfold s1_define. destruct (smem_ v (fdefd F)); reflexivity. Qed.
Lemma fold_blk : forall A (f:facts -> A -> facts), (forall w a, fblk (f w a) = fblk w) -> forall l w, fblk (fold_left f l w) = fblk w.
Proof. intros A f H. induction l as [|a r IH]; intro w; [reflexivity|]. cbn [fold_left]. rewrite IH. apply H. Qed.
Lemma leaf_blk : forall dt (c:caller) st rest b F w, (match st with SCall _ _ _ => False | _ => True end) -> fblk (snd (s_leaf dt c st rest b F w)) = fblk w.
Proof. intros dt c st rest b F w N.
  destruct st as [v t|pl|pl|v k pl|v u|v pl|pl u|u|v|v|v u|v s|v k r|md pl|x y|x|x|vs|v g args|rsr rsq|rpr rpq rpw|rtv rtk rtr rtq|u|v t|xl xb|xe]; try destruct N; try reflexivity;
    cbn [s_leaf]; cbv zeta; try (rewrite define_blk; reflexivity).
  - apply (note_obj_inv (fun x => fblk x = fblk w)); auto.
  - destruct k; try (rewrite define_blk; unfold s7_read_through; apply fold_blk; reflexivity);
      (match goal with |- context [s1_define F ?u v] => pose proof (define_blk F u v) as D; destruct (s1_define F u v) as [G w1] end;
       cbn [snd] in *; cbn [s4_hold with_H with_E fblk]; rewrite D; destruct (_ && _); reflexivity).
  - match goal with |- context [s1_define F ?u v] => pose proof (define_blk F u v) as D; destruct (s1_define F u v) as [G w1] end. cbn [snd] in *. rewrite put_blk, D. reflexivity.
  - match goal with |- context [s1_define F ?u v] => pose proof (define_blk F u v) as D; destruct (s1_define F u v) as [G w1] end. cbn [snd] in *.
    assert (E : fblk w1 = fblk w) by (rewrite D; cbn [acc with_A fblk]; destruct (_ && _); reflexivity).
    match goal with |- context [if ?t then _ else _] => destruct t end; cbn [snd s4_hold with_H with_E acc with_A fblk]; exact E.
  - cbn [snd]. rewrite put_blk. reflexivity.
  - cbn [snd]. rewrite put_blk. reflexivity.
  - match goal with |- context [s1_define F ?u v] => pose proof (define_blk F u v) as D; destruct (s1_define F u v) as [G w1] end. cbn [snd] in *. cbn [with_E fblk]. rewrite D. reflexivity.
  - cbn [snd acc with_A fblk]. repeat match goal with |- context [match ?m with _ => _ end] => destruct m end; reflexivity.
  - cbn [snd with_alt fblk]. apply fold_blk. intros w1 iv. unfold ret_one. cbv zeta. destruct (fR F); [rewrite put_blk|]; reflexivity.
  - apply (end_obj_inv (fun x => fblk x = fblk w)); auto. Qed.
Lemma ended_keeps : forall P F b st r decls w, fblk (s5_ended P F w b st r decls) = fblk w /\ falt (s5_ended P F w b st r decls) = falt w /\ fpos (s5_ended P F w b st r decls) = fpos w.
Proof. intros P F b st r decls. unfold s5_ended. induction decls as [|v d IH]; intro w; [auto|]. cbn [fold_left].
  destruct (IH (if ends_here P F st r v then with_C (mkC (vhid F v) (bs (blook w b)) (inr (Some (fpos w))) (Some (snd (born_var F w v)))) w else w)) as (A & B & C).
  rewrite A, B, C. destruct (ends_here P F st r v); auto. Qed.
Lemma params_blk : forall P g b F w, fblk (snd (declare_params P g b F w)) = fblk w.
Proof. intros P g b F w. unfold declare_params. revert F w. induction (params g) as [|p l IH]; intros F w; [reflexivity|]. cbn [fold_left].
  unfold s5_declare at 2. cbv beta iota zeta. rewrite IH. destruct (s5_early P F (body g) (fst p)); reflexivity. Qed.
Definition keeps (w w':facts) : Prop := forall k, k < fnblk w -> blook w' k = blook w k.
Lemma keeps_same : forall w w', fblk w' = fblk w -> keeps w w'.
Proof. intros w w' E k _. unfold blook. rewrite E. reflexivity. Qed.
Lemma keeps_trans : forall a b c, fnblk a <= fnblk b -> keeps a b -> keeps b c -> keeps a c.
Proof. intros a b c L A B k K. rewrite B by lia. apply A, K. Qed.
(** every place that the ways name is behind: a statement has begun since *)
Definition ticked (w:facts) : Prop := forall x, In x (falt w) ->
  match x with Also _ q | Goto _ q | Catch _ _ _ q => q < fpos w | Leave p _ _ | Stop p => p < fpos w | Stay _ _ | Born _ _ _ _ | Ends _ _ _ => True end.

Section Walk.
  Variable en : env.
  Variable w0 : facts.
  Notation SG := (Sg en w0).

  (* ---------- blocks ---------- *)
  Lemma G_open : forall rs O w par lp s, SG rs O w -> par < fnblk w -> (pb en w0 rs w par \/ (fnblk w = fnblk w0 /\ par = e_par en)) ->
    fpos w <= s -> SG rs (fnblk w :: O) (open_blk (Some par) lp s w) /\ pb en w0 rs (open_blk (Some par) lp s w) (fnblk w) /\
    le w (open_blk (Some par) lp s w) /\ keeps w (open_blk (Some par) lp s w).
  Proof. intros rs O w par lp s S Lp Hp Ls. set (w' := open_blk (Some par) lp s w).
    pose proof (g_cnt _ _ _ _ _ S) as (C1 & C2 & C3 & C4).
    assert (L : le w w') by (unfold w'; cnt).
    assert (Rn : outB rs (fnblk w)). { intros r I. pose proof (g_reg _ _ _ _ _ S r I). lia. }
    assert (Pn : pb en w0 rs w' (fnblk w)). { split; [right; unfold w'; cbn; lia|exact Rn]. }
    assert (Eb : forall k, k <> fnblk w -> alook_ (fblk w') k = alook_ (fblk w) k).
    { intros k N. unfold w'; cbn [fblk open_blk]. rewrite alook_cons. destruct (Nat.eqb (fnblk w) k) eqn:Q; [apply Nat.eqb_eq in Q; congruence|reflexivity]. }
    split; [|split; [exact Pn|split; [exact L|intros k K; unfold blook; rewrite Eb by lia; reflexivity]]].
    constructor.
    - unfold w'; cbn; lia.
    - destruct (g_E _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. eapply eg_le; eauto.
    - destruct (g_C _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros c I. eapply covok_le; eauto.
    - destruct (g_A _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros j a I. eapply accok_le; eauto.
    - destruct (g_H _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros h I. eapply holdok_le; [exact L| |eauto]. apply incl_refl.
    - destruct (g_D _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros x I. eapply endok_le; eauto.
    - intros x I. assert (Ne : forall k, k < fnblk w -> blook w' k = blook w k) by (intros k K; unfold blook; rewrite Eb by lia; reflexivity).
      pose proof (wayok_le _ _ _ _ _ _ x L Ne (g_T _ _ _ _ _ S x I)) as H. destruct x as [p q|p q|p f l|p|i f l q|b0 s0|f9 o9 b9 s9|f9 o9 p9]; try exact H.
      pose proof (g_T _ _ _ _ _ S _ I) as ((H1 & _) & _). destruct H as (A & B & D & E). split; [exact A|]. split; [exact B|]. split; [|exact E]. intros [Q|Q]; [lia|exact (D Q)].
    - intros k [<-|K]; [unfold w'; cbn; lia|]. pose proof (g_O _ _ _ _ _ S k K). unfold w'; cbn; lia.
    - destruct (g_B _ _ _ _ _ S) as (n & E & G). exists ((fnblk w, mkB (Some par) lp s s) :: n). split; [unfold w'; cbn [fblk open_blk]; rewrite E; reflexivity|].
      intros k bl [Q|Q].
      + injection Q as <- <-. split; [unfold w'; cbn; lia|exact Rn].
      + destruct (G _ _ Q) as [A B]. split; [unfold w'; cbn; lia|exact B].
    - intros k K R. destruct (Nat.eq_dec k (fnblk w)) as [->|N].
      + assert (B : blook w' (fnblk w) = mkB (Some par) lp s s).
        { unfold blook, w'; cbn [fblk open_blk]. rewrite alook_cons, Nat.eqb_refl. reflexivity. }
        unfold blkok. rewrite B. cbn [bpar bs be]. split.
        { unfold w'; cbn [fblk open_blk]. rewrite alook_cons, Nat.eqb_refl. discriminate. }
        split; [exists par; split; [reflexivity|split; [exact Lp|]]|].
        { destruct Hp as [Hp|Hp]; [left; eapply pb_le; eauto|right; exact Hp]. }
        split; [pose proof (g_fl _ _ _ _ _ S); lia|]. left. left. reflexivity.
      + assert (K' : fnblk w0 <= k < fnblk w) by (unfold w' in K; cbn in K; lia).
        destruct (g_blk _ _ _ _ _ S k K' R) as (A & (p & P1 & P2 & P3) & Fl & T).
        assert (B : blook w' k = blook w k) by (unfold blook; rewrite (Eb k N); reflexivity).
        unfold blkok. rewrite B, (Eb k N). split; [exact A|]. split; [exists p; split; [exact P1|split; [exact P2|]]|].
        { destruct P3 as [P3|P3]; [left; eapply pb_le; eauto|right; exact P3]. }
        split; [exact Fl|]. destruct T as [T|T]; [left; right; exact T|right; unfold w'; cbn [fpos open_blk]; exact T].
    - exact (g_B0 _ _ _ _ _ S).
    - exact (g_P0 _ _ _ _ _ S).
    - exact (g_fl _ _ _ _ _ S).
    - intros r I. pose proof (g_reg _ _ _ _ _ S r I). unfold w'; cbn. lia. Qed.

  Lemma G_close : forall rs O w i, SG rs (i :: O) w -> fnblk w0 <= i < fnblk w -> outB rs i -> bs (blook w i) <= S (fpos w) -> outA rs (bs (blook w i)) ->
    SG rs O (close_blk i w) /\ le w (close_blk i w).
  Proof. intros rs O w i S Ki Ri Bi Oi. set (w' := close_blk i w).
    pose proof (g_cnt _ _ _ _ _ S) as (C1 & C2 & C3 & C4).
    assert (L : le w w') by (unfold w'; cnt). split; [|exact L].
    assert (Eb : forall k, k <> i -> alook_ (fblk w') k = alook_ (fblk w) k).
    { intros k N. unfold w'; cbn [fblk close_blk]. rewrite alook_cons. destruct (Nat.eqb i k) eqn:Q; [apply Nat.eqb_eq in Q; congruence|reflexivity]. }
    constructor.
    - unfold w'; cbn; lia.
    - destruct (g_E _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. eapply eg_le; eauto.
    - destruct (g_C _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros c I. eapply covok_le; eauto.
    - destruct (g_A _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros j a I. eapply accok_le; eauto.
    - destruct (g_H _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros h I. eapply holdok_le; [exact L| |eauto]. apply incl_refl.
    - destruct (g_D _ _ _ _ _ S) as (n & E & G). exists n. split; [exact E|]. intros x I. eapply endok_le; eauto.
    - intros x I. assert (Nk : forall k, k <> i -> blook w' k = blook w k) by (intros k N; unfold blook; rewrite Eb by exact N; reflexivity).
      pose proof (g_T _ _ _ _ _ S x I) as H. destruct x as [p q|p q|p f l|p|j f l q|b0 s0|f9 o9 b9 s9|f9 o9 p9]; cbn [wayok] in *; try exact Logic.I.
      + destruct H as (A & B & C & D). repeat split; try lia; try apply D; unfold w'; cbn; lia.
      + destruct H as (A & B & C & D). repeat split; try lia; try apply D; unfold w'; cbn; lia.
      + destruct H as (A & B & C & D). repeat split; try lia; try exact C; [unfold w'; cbn; lia|eapply pf_le; eauto].
      + destruct H as (A & B & C). repeat split; try lia; try exact C. unfold w'; cbn; lia.
      + destruct H as (A & B & C & D & E & G). rewrite Nk by (intro Q; apply C; left; congruence). split; [exact A|]. split; [eapply pf_le; eauto|].
        split; [intro Q; apply C; right; exact Q|]. split; [exact D|]. split; [unfold w'; cbn; lia|exact G].
    - intros k K. exact (g_O _ _ _ _ _ S k (or_intror K)).
    - destruct (g_B _ _ _ _ _ S) as (n & E & G).
      exists ((i, mkB (bpar (blook w i)) (bloop (blook w i)) (bs (blook w i)) (fpos w)) :: n). split; [unfold w'; cbn [fblk close_blk]; rewrite E; reflexivity|].
      intros k bl [Q|Q]; [injection Q as <- <-; split; [unfold w'; cbn; lia|exact Ri]|]. destruct (G _ _ Q) as [A B]. split; [exact A|exact B].
    - intros k K R. change (fnblk w') with (fnblk w) in K. destruct (g_blk _ _ _ _ _ S k K R) as (A & (p & P1 & P2 & P3) & Fl & T).
      destruct (Nat.eq_dec k i) as [->|N].
      + assert (B : blook w' i = mkB (bpar (blook w i)) (bloop (blook w i)) (bs (blook w i)) (fpos w)).
        { unfold blook at 1, w'; cbn [fblk close_blk]. rewrite alook_cons, Nat.eqb_refl. reflexivity. }
        unfold blkok. rewrite B. cbn [bpar bs be]. split.
        { unfold w'; cbn [fblk close_blk]. rewrite alook_cons, Nat.eqb_refl. discriminate. }
        split; [exists p; split; [exact P1|split; [exact P2|]]|].
        { destruct P3 as [P3|P3]; [left; eapply pb_le; eauto|right; exact P3]. }
        split; [exact Fl|]. right. split; [unfold w'; cbn; lia|]. split; [intros r I; pose proof (g_reg _ _ _ _ _ S r I); lia|].
        split; [unfold w'; cbn; lia|]. split; [exact Oi|lia].
      + assert (B : blook w' k = blook w k) by (unfold blook; rewrite (Eb k N); reflexivity).
        unfold blkok. rewrite B, (Eb k N). split; [exact A|]. split; [exists p; split; [exact P1|split; [exact P2|]]|].
        { destruct P3 as [P3|P3]; [left; eapply pb_le; eauto|right; exact P3]. }
        split; [exact Fl|]. destruct T as [[T|T]|(T1 & T2 & T3 & T4 & T5)]; [congruence|left; exact T|right; repeat split; [unfold w'; cbn [fpos close_blk]; lia|exact T2|unfold w'; cbn [fpos close_blk]; lia|exact T4|exact T5]].
    - exact (g_B0 _ _ _ _ _ S).
    - exact (g_P0 _ _ _ _ _ S).
    - exact (g_fl _ _ _ _ _ S).
    - intros r I. pose proof (g_reg _ _ _ _ _ S r I). unfold w'; cbn. lia. Qed.

  (* ---------- the state with the placed callees ---------- *)
  Record J (rs:list reg) (O:list nat) (w:facts) (L:list inst) : Prop := mkJ {
    j_sg : SG rs O w;
    j_inst : Forall2 (Inst (fC w)) rs L;
    j_ord : ForallOrdPairs before rs }.
  Record Ext (rs:list reg) (w:facts) (rs':list reg) (w':facts) : Prop := mkExt {
    x_le : le w w';
    x_fok : forall F, Fok en w0 rs w F -> Fok en w0 rs' w' F;
    x_pb : forall k, pb en w0 rs w k -> pb en w0 rs' w' k;
    x_new : forall r, In r rs' -> In r rs \/ fpos w <= p0 r;
    x_keep : keeps w w' }.
  Lemma Ext_refl : forall rs w, Ext rs w rs w.
  Proof. intros. constructor; auto. - apply le_refl_. - intros k _. reflexivity. Qed.
  Lemma Ext_trans : forall rs w rs' w' rs'' w'', Ext rs w rs' w' -> Ext rs' w' rs'' w'' -> Ext rs w rs'' w''.
  Proof. intros rs w rs' w' rs'' w'' [A B C N K] [D E F N' K']. constructor; auto.
    - eapply le_trans_; eauto.
    - intros r I. destruct (N' r I) as [I'|L]; [exact (N r I')|right; destruct A; lia].
    - eapply keeps_trans; [|exact K|exact K']. destruct A as (_ & _ & A & _). exact A. Qed.
  Lemma Ext_le : forall rs w w', le w w' -> keeps w w' -> Ext rs w rs w'.
  Proof. intros rs w w' L K. constructor; [exact L|intros F; apply Fok_le; exact L|intros k; apply pb_le; exact L|auto|exact K]. Qed.
  Lemma J_St : forall rs O w L w', J rs O w L -> St en w0 rs O w w' -> keeps w w' -> J rs O w' L /\ Ext rs w rs w'.
  Proof. intros rs O w L w' [A B C] (D & E & F) K. split; [|apply Ext_le; assumption]. constructor; [exact F|eapply Insts_mono; eauto|exact C]. Qed.

  (** a result of a part of the walk *)
  Definition Res (rs:list reg) (O:list nat) (w:facts) (L':list inst) (x:frame * facts) : Prop :=
    exists rs', J rs' O (snd x) L' /\ Ext rs w rs' (snd x) /\ Fok en w0 rs' (snd x) (fst x).
  (** ... of a statement or a list, which begins with a tick: the callees that it places stand behind its start *)
  Definition Rs (rs:list reg) (O:list nat) (w:facts) (L':list inst) (x:frame * facts) : Prop :=
    exists rs', J rs' O (snd x) L' /\ Ext rs w rs' (snd x) /\ Fok en w0 rs' (snd x) (fst x) /\ (forall r, In r rs' -> In r rs \/ fpos w < p0 r).
  (** a way noted behind: [T] gathers what is known of the state *)
  Definition At (rs:list reg) (O:list nat) (w:facts) (L':list inst) (rs':list reg) (F:frame) (u:facts) : Prop :=
    J rs' O u L' /\ Ext rs w rs' u /\ Fok en w0 rs' u F /\ (forall r, In r rs' -> In r rs \/ fpos w < p0 r).
  Lemma At_alt : forall rs O w L rs' F u y, At rs O w L rs' F u -> wayok en w0 rs' u O y -> At rs O w L rs' F (with_alt y u).
  Proof. intros rs O w L rs' F u y ([S I C] & E & K & N) W. assert (Lu : le u (with_alt y u)) by (repeat split; cbn; lia).
    split; [|split; [|split; [eapply Fok_le; [exact Lu|exact K]|exact N]]].
    - constructor; [|exact I|exact C]. apply G_alt; assumption.
    - eapply Ext_trans; [exact E|]. apply Ext_le; [exact Lu|apply keeps_same; reflexivity]. Qed.
  Lemma Res_Post : forall rs O w L x, J rs O w L -> Post en w0 rs O w x -> keeps w (snd x) -> Res rs O w L x.
  Proof. intros rs O w L x [A B C] (D & E & F & K) Kp. exists rs. split; [constructor; [exact F|eapply Insts_mono; eauto|exact C]|].
    split; [apply Ext_le; [exact D|exact Kp]|exact K]. Qed.

  (* ---------- declarations and ends ---------- *)
  Lemma declare_ok : forall rs O w F b sq v early, SG rs O w -> Fok en w0 rs w F -> pb en w0 rs w b ->
    Post en w0 rs O w (s5_declare F w b sq v early).
  Proof. intros rs O w F b sq v early S K B. unfold s5_declare.
    set (w' := if early then w else with_C (mkC (vhid F v) (bs (blook w b)) (inl b) (Some sq)) w).
    assert (H : St en w0 rs O w w').
    { unfold w'. destruct early; [apply St0; exact S|]. apply Sm_C; [apply St0; exact S|]. split; [exact (floor _ _ _ _ _ _ S B)|].
      split; [exists (ffid F); split; [reflexivity|exact (fk_id _ _ _ _ _ K)]|exact B]. }
    pose proof (Fok_le _ _ _ _ _ _ (proj1 H) K) as K'. destruct H as (L & I & S'). split; [exact L|]. split; [exact I|]. split; [exact S'|].
    destruct K' as [P1 P2 P3 P4 P5]. constructor; try assumption. cbn [fr_var fvar fst].
    intros u k s [Q|Q]; [|exact (P2 u k s Q)]. injection Q as <- <- <-. eapply pb_le; [exact L|exact B]. Qed.
  Lemma ended_ok : forall rs O P F w w' b st r decls, St en w0 rs O w w' -> Fok en w0 rs w F -> pb en w0 rs w b ->
    St en w0 rs O w (s5_ended P F w' b st r decls).
  Proof. intros rs O P F w w' b st r decls H K B. unfold s5_ended. revert w' H. induction decls as [|v d IH]; intros w' H; [exact H|].
    cbn [fold_left]. apply IH. destruct (ends_here P F st r v); [|exact H]. apply Sm_C; [exact H|].
    pose proof (Sm_le _ _ _ _ _ _ _ H K) as K'. destruct H as (L & I & S). split.
    - cbn [clo]. eapply floor; [exact S|]. eapply pb_le; [exact L|exact B].
    - split; [exists (ffid F); split; [reflexivity|exact (fk_id _ _ _ _ _ K')]|]. cbn [chi_blk]. lia. Qed.
  Lemma params_ok : forall rs O P g b F w, SG rs O w -> Fok en w0 rs w F -> pb en w0 rs w b ->
    Post en w0 rs O w (declare_params P g b F w).
  Proof. intros rs O P g b F w S K B. unfold declare_params.
    set (f := fun (Fw:frame * facts) (p:nat * ty) => _).
    assert (H : forall l Fw, Post en w0 rs O w Fw -> Post en w0 rs O w (fold_left f l Fw)).
    { intro l. induction l as [|p r IH]; intros [F1 w1] H; [exact H|]. cbn [fold_left]. apply IH. unfold f.
      destruct H as (L & I & S1 & K1). cbn [fst snd] in *.
      assert (B1 : pb en w0 rs w1 b) by (eapply pb_le; eauto).
      match goal with |- context [s5_declare F1 w1 b ?sq ?v ?e] => destruct (declare_ok rs O w1 F1 b sq v e S1 K1 B1) as (L2 & I2 & S2 & K2);
        destruct (s5_declare F1 w1 b sq v e) as [F2 w2]; cbn [fst snd] in * end.
      split; [cbn [snd]; eapply le_trans_; eauto|]. split; [cbn [snd]; eapply incl_tran; eauto|]. split; [exact S2|]. cbn [fst snd].
      apply Fok_def. exact K2. }
    apply H. split; [apply le_refl_|]. split; [apply incl_refl|]. split; assumption. Qed.

  (* ---------- the walk ---------- *)
  Definition call_ok (call:callerL) : Prop := forall rs O w L F v g args b, J rs O w L -> Fok en w0 rs w F -> pb en w0 rs w b -> ticked w ->
    let '(x,L1) := call F w v g args b in Res rs O w (L ++ L1) x.
  Definition walk_ok (ws:stmt -> nat -> frame -> facts -> list inst -> (frame * facts) * list inst) (st:stmt) : Prop :=
    forall rs O b F w L, J rs O w L -> Fok en w0 rs w F -> pb en w0 rs w b -> let '(x,L') := ws st b F w L in Rs rs O w L' x.

  Lemma tick_ticked : forall rs O w w', SG rs O w -> falt w' = falt w -> fpos w' = S (fpos w) -> ticked w'.
  Proof. intros rs O w w' G Ea Ep x I. rewrite Ea in I. pose proof (g_T _ _ _ _ _ G x I) as H. rewrite Ep. destruct x; cbn [wayok] in H; try exact Logic.I; lia. Qed.
  Lemma Rs_from : forall rs O w rs1 w1 L x, Ext rs w rs1 w1 -> (forall r, In r rs1 -> In r rs \/ fpos w < p0 r) -> Rs rs1 O w1 L x -> Rs rs O w L x.
  Proof. intros rs O w rs1 w1 L x H N (rs' & A & B & C & D). exists rs'. split; [exact A|]. split; [eapply Ext_trans; eauto|]. split; [exact C|].
    intros r I. destruct (D r I) as [I'|L']; [exact (N r I')|right]. pose proof (x_le _ _ _ _ H) as (Q & _). lia. Qed.
  Lemma Res_from : forall rs O w rs1 w1 L x, Ext rs w rs1 w1 -> Res rs1 O w1 L x -> Res rs O w L x.
  Proof. intros rs O w rs1 w1 L x H (rs' & A & B & C). exists rs'. split; [exact A|]. split; [eapply Ext_trans; eauto|exact C]. Qed.

  Lemma list_ok : forall P dt call ws, call_ok call -> forall l, Forall (walk_ok ws) l ->
    forall rs O b decls F w L, J rs O w L -> Fok en w0 rs w F -> pb en w0 rs w b ->
    let '(x,L') := walk_list_L P dt call ws l b decls F w L in Rs rs O w L' x.
  Proof. intros P dt call ws Hc l Hl. induction Hl as [|st r Hs Hr IH]; intros rs O b decls F w L HJ K B.
    { cbn [walk_list_L]. exists rs. split; [exact HJ|]. split; [apply Ext_refl|]. split; [exact K|auto]. }
    cbn [walk_list_L].
    assert (Go : forall rs1 w1 F1 L1 decls1, J rs1 O w1 L1 -> Ext rs w rs1 w1 -> (forall r, In r rs1 -> In r rs \/ fpos w < p0 r) -> Fok en w0 rs1 w1 F1 ->
       let '(x,L') := walk_list_L P dt call ws r b decls1 F1 w1 L1 in Rs rs O w L' x).
    { intros rs1 w1 F1 L1 decls1 J1 E1 N1 K1. specialize (IH rs1 O b decls1 F1 w1 L1 J1 K1 (x_pb _ _ _ _ E1 _ B)).
      destruct (walk_list_L P dt call ws r b decls1 F1 w1 L1) as [x L'].
      eapply Rs_from; [exact E1|exact N1|exact IH]. }
    assert (Cp : compound st = true ->
      let '(x,L') := (let '((F, w), L) := ws st b F w L in walk_list_L P dt call ws r b decls F (s5_ended P F w b st r decls) L) in Rs rs O w L' x).
    { intros _. specialize (Hs rs O b F w L HJ K B). destruct (ws st b F w L) as [[F1 w1] L1]. destruct Hs as (rs1 & J1 & E1 & K1 & N1). cbn [fst snd] in *.
      assert (B1 : pb en w0 rs1 w1 b) by exact (x_pb _ _ _ _ E1 _ B).
      destruct (J_St _ _ _ _ _ J1 (ended_ok rs1 O P F1 w1 w1 b st r decls (St0 _ _ _ _ _ (j_sg _ _ _ _ J1)) K1 B1)) as [J2 E2];
        [apply keeps_same; apply ended_keeps|].
      eapply Go; [exact J2|eapply Ext_trans; eauto|exact N1|exact (x_fok _ _ _ _ E2 _ K1)]. }
    assert (Si : (match st with SDecl _ _ => False | _ => True end) -> compound st = false ->
      let '(x,L') := (let w1 := s5_ended P F (tickw w) b st r decls in
          match st with
          | SCall v g args => let '((F, w), L1) := call F w1 v g args b in walk_list_L P dt call ws r b decls F w (L ++ L1)
          | _ => let '(F, w) := s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w1 in walk_list_L P dt call ws r b decls F w L
          end) in Rs rs O w L' x).
    { intros _ _. cbv zeta.
      assert (H1 : St en w0 rs O w (s5_ended P F (tickw w) b st r decls)).
      { apply ended_ok; [|exact K|exact B]. apply Sm_tick. apply St0. exact (j_sg _ _ _ _ HJ). }
      destruct (ended_keeps P F b st r decls (tickw w)) as (Eb & Ea & Ep).
      set (w1 := s5_ended P F (tickw w) b st r decls) in *.
      destruct (J_St _ _ _ _ _ HJ H1 (keeps_same _ _ Eb)) as [J1 E1]. pose proof (x_fok _ _ _ _ E1 _ K) as K1. pose proof (x_pb _ _ _ _ E1 _ B) as B1.
      assert (Ln : forall rs2 w2, Ext rs w1 rs2 w2 -> forall r, In r rs2 -> In r rs \/ fpos w < p0 r).
      { intros rs2 w2 E2 r0 I0. destruct (x_new _ _ _ _ E2 r0 I0) as [I'|L']; [left; exact I'|right; rewrite Ep in L'; cbn in L'; lia]. }
      assert (Lf : (match st with SCall _ _ _ => False | _ => True end) ->
        let '(x,L') := (let '(F, w) := s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w1 in walk_list_L P dt call ws r b decls F w L) in Rs rs O w L' x).
      { intro Nc. pose proof (leaf_ok en w0 rs O dt (fun F w _ _ _ _ => (F, w)) st r b F w1 Nc (j_sg _ _ _ _ J1) K1 B1) as Po.
        destruct (Res_Post _ _ _ _ _ J1 Po (keeps_same _ _ (leaf_blk dt _ st r b F w1 Nc))) as (rs2 & J2 & E2 & K2). destruct (s_leaf dt (fun F w _ _ _ _ => (F, w)) st r b F w1) as [F2 w2].
        cbn [fst snd] in *. eapply Go; [exact J2|eapply Ext_trans; eauto|exact (Ln _ _ E2)|exact K2]. }
      destruct st; try (apply Lf; exact I).
      match goal with |- context [call F w1 ?v ?g ?args b] => pose proof (Hc rs O w1 L F v g args b J1 K1 B1 (tick_ticked _ _ _ _ (j_sg _ _ _ _ HJ) Ea Ep)) as C; destruct (call F w1 v g args b) as [[F2 w2] L1] end.
      destruct C as (rs2 & J2 & E2 & K2). cbn [fst snd] in *. eapply Go; [exact J2|eapply Ext_trans; eauto|exact (Ln _ _ E2)|exact K2]. }
    destruct st; try (apply Si; [exact I|reflexivity]); try (apply Cp; reflexivity).
    (* SDecl *)
    match goal with |- context [s5_declare F w b ?sq ?v ?e] =>
      destruct (declare_ok rs O w F b sq v e (j_sg _ _ _ _ HJ) K B) as (D1 & D2 & D3 & D4);
      assert (Kp : keeps w (snd (s5_declare F w b sq v e))) by (apply keeps_same; unfold s5_declare; cbn [snd]; destruct e; reflexivity);
      destruct (J_St _ _ _ _ _ HJ (conj D1 (conj D2 D3)) Kp) as [J1 E1]; destruct (s5_declare F w b sq v e) as [F1 w1] end.
    cbn [fst snd] in *. eapply Go; [exact J1|exact E1|auto|exact D4]. Qed.

  Lemma walk_s_ok : forall P dt call, call_ok call -> forall st, walk_ok (walk_s_L P dt call) st.
  Proof. intros P dt call Hc. apply (stmt_ind_l (walk_ok (walk_s_L P dt call))). intro s.
    assert (Sub : forall (lp:bool) (c:list stmt), Forall (walk_ok (walk_s_L P dt call)) c ->
      forall rs O b F w L, J rs O w L -> Fok en w0 rs w F -> pb en w0 rs w b ->
      let '(x,L') := (let '((F1, w1), L1) := walk_list_L P dt call (walk_s_L P dt call) c (fnblk w) [] F (open_blk (Some b) lp (S (fpos w)) w) L in
                      ((F1, close_blk (fnblk w) w1), L1)) in
      exists rs2, J rs2 O (snd x) L' /\ Ext rs w rs2 (snd x) /\ Fok en w0 rs2 (snd x) (fst x) /\ (forall r, In r rs2 -> In r rs \/ fpos w < p0 r) /\
         outB rs2 (fnblk w) /\ fnblk w0 <= fnblk w < fnblk (snd x) /\ ~ In (fnblk w) O /\ S (be (blook (snd x) (fnblk w))) = fpos (snd x) /\ outP rs2 (be (blook (snd x) (fnblk w))) /\
         fpos w <= be (blook (snd x) (fnblk w))).
    { intros lp c Hcc rs O b F w L HJ K B. pose proof HJ as [Sg0 In0 Or0].
      pose proof (pb_lt _ _ _ _ _ _ Sg0 B) as Lb.
      destruct (G_open rs O w b lp (S (fpos w)) Sg0 Lb (or_introl B) (Nat.le_succ_diag_r _)) as (S1 & B1 & L1 & Kp1).
      set (w1 := open_blk (Some b) lp (S (fpos w)) w) in *.
      assert (J1 : J rs (fnblk w :: O) w1 L) by (constructor; [exact S1|exact In0|exact Or0]).
      pose proof (list_ok P dt call (walk_s_L P dt call) Hc c Hcc rs (fnblk w :: O) (fnblk w) [] F w1 L J1 (Fok_le _ _ _ _ _ _ L1 K) B1) as W.
      destruct (walk_list_L P dt call (walk_s_L P dt call) c (fnblk w) [] F w1 L) as [[F2 w2] L2]. destruct W as (rs2 & J2 & E2 & K2 & N2). cbn [fst snd] in *.
      pose proof (x_pb _ _ _ _ E2 _ B1) as B2.
      assert (Ki : fnblk w0 <= fnblk w < fnblk w2).
      { split; [pose proof (g_cnt _ _ _ _ _ Sg0); lia|exact (pb_lt _ _ _ _ _ _ (j_sg _ _ _ _ J2) B2)]. }
      assert (Bs : bs (blook w2 (fnblk w)) = S (fpos w)).
      { rewrite (x_keep _ _ _ _ E2) by (unfold w1; cbn; lia). unfold blook, w1. cbn [open_blk fblk]. rewrite alook_cons, Nat.eqb_refl. reflexivity. }
      assert (Lp : fpos w <= fpos w2) by (destruct (x_le _ _ _ _ E2) as (Q & _); exact Q).
      assert (Oa : outA rs2 (bs (blook w2 (fnblk w)))).
      { rewrite Bs. intros r I. destruct (N2 r I) as [I'|Q]; [right|left; exact Q]. pose proof (g_reg _ _ _ _ _ Sg0 r I'). lia. }
      destruct (G_close rs2 O w2 (fnblk w) (j_sg _ _ _ _ J2) Ki (proj2 B2) ltac:(rewrite Bs; lia) Oa) as [S4 L4].
      assert (Kc : keeps w (close_blk (fnblk w) w2)).
      { intros k Hk. unfold blook at 1. cbn [close_blk fblk]. rewrite alook_cons. destruct (Nat.eqb (fnblk w) k) eqn:Q; [apply Nat.eqb_eq in Q; lia|].
        change (blook w2 k = blook w k). rewrite (x_keep _ _ _ _ E2) by (unfold w1; cbn; lia). apply Kp1. exact Hk. }
      assert (Ni : ~ In (fnblk w) O) by (intro Q; pose proof (g_O _ _ _ _ _ Sg0 _ Q); lia).
      assert (Be : be (blook (close_blk (fnblk w) w2) (fnblk w)) = fpos w2) by (unfold blook; cbn [close_blk fblk]; rewrite alook_cons, Nat.eqb_refl; reflexivity).
      exists rs2. cbn [fst snd]. split; [constructor; [exact S4|exact (j_inst _ _ _ _ J2)|exact (j_ord _ _ _ _ J2)]|].
      split; [constructor|].
      + eapply le_trans_; [exact L1|]. eapply le_trans_; [exact (x_le _ _ _ _ E2)|exact L4].
      + intros G H. eapply Fok_le; [exact L4|]. apply (x_fok _ _ _ _ E2). eapply Fok_le; [exact L1|exact H].
      + intros k H. eapply pb_le; [exact L4|]. apply (x_pb _ _ _ _ E2). eapply pb_le; [exact L1|exact H].
      + intros r I. destruct (N2 r I) as [I'|Q]; [left; exact I'|right; cbn in Q; lia].
      + exact Kc.
      + split; [eapply Fok_le; [exact L4|exact K2]|]. split; [exact N2|]. split; [exact (proj2 B2)|]. split; [exact Ki|]. split; [exact Ni|]. rewrite Be.
        split; [reflexivity|]. split; [|exact Lp]. apply (now_out en w0 rs2 (fnblk w :: O) w2 (j_sg _ _ _ _ J2)). }
    assert (Bad : forall rs O b F w L, J rs O w L -> Fok en w0 rs w F -> pb en w0 rs w b -> Rs rs O w L (F, with_bad w)).
    { intros rs O b F w L HJ K B. destruct (J_St _ _ _ _ _ HJ (Sm_bad _ _ _ _ _ _ (St0 _ _ _ _ _ (j_sg _ _ _ _ HJ))) (keeps_same w (with_bad w) eq_refl)) as [J1 E1].
      exists rs. split; [exact J1|]. split; [exact E1|]. split; [exact (x_fok _ _ _ _ E1 _ K)|auto]. }
    (* a place where a statement stood is of no callee that came later *)
    assert (Pl : forall rs O w rs', SG rs O w -> (forall r, In r rs' -> In r rs \/ fpos w < p0 r) -> outP rs' (fpos w)).
    { intros rs O w rs' S N r I. destruct (N r I) as [I'|Q]; [right|left; exact Q]. pose proof (g_reg _ _ _ _ _ S r I'). lia. }
    destruct s; try (unfold walk_ok; intros rs O b0 F w0_ L HJ K B; cbn [walk_s_L]; exact (Bad rs O b0 F w0_ L HJ K B)).
    - intros Ha Hb rs O b0 F w L HJ K B. cbn [walk_s_L]. cbv zeta.
      pose proof (Sub false a Ha rs O b0 F w L HJ K B) as W1.
      destruct (walk_list_L P dt call (walk_s_L P dt call) a (fnblk w) [] F (open_blk (Some b0) false (S (fpos w)) w) L) as [[F1 w1] L1].
      cbn [fst snd] in W1. set (w1' := close_blk (fnblk w) w1) in *. destruct W1 as (rs1 & J1 & E1 & K1 & N1 & Y1 & Y2 & Y3 & Y4 & Y5 & Y6).
      pose proof (Sub false b Hb rs1 O b0 F1 w1' L1 J1 K1 (x_pb _ _ _ _ E1 _ B)) as W2.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b (fnblk w1') [] F1 (open_blk (Some b0) false (S (fpos w1')) w1') L1) as [[F2 w2] L2].
      cbn [fst snd] in W2. set (w2' := close_blk (fnblk w1') w2) in *. destruct W2 as (rs2 & J2 & E2 & K2 & N2 & _).
      assert (N12 : forall r, In r rs2 -> In r rs \/ fpos w < p0 r).
      { intros r I. destruct (N2 r I) as [I'|Q]; [exact (N1 r I')|right; pose proof (x_le _ _ _ _ E1) as (Q' & _); lia]. }
      assert (P1 : outP rs2 (Init.Nat.pred (fpos w1'))).
      { rewrite <- Y4. cbn [Init.Nat.pred]. intros r I. destruct (N2 r I) as [I'|Q]; [exact (Y5 r I')|left; lia]. }
      pose proof (x_le _ _ _ _ E1) as (Q1 & _). pose proof (x_le _ _ _ _ E2) as (Q2 & _). pose proof (g_cnt _ _ _ _ _ (j_sg _ _ _ _ HJ)) as (Q0 & _).
      assert (P0 : outP rs2 (fpos w)) by exact (Pl rs O w rs2 (j_sg _ _ _ _ HJ) N12).
      assert (P2 : outP rs2 (fpos w1')) by exact (Pl rs1 O w1' rs2 (j_sg _ _ _ _ J1) N2).
      assert (P3 : outP rs2 (fpos w2')) by exact (now_out en w0 rs2 O w2' (j_sg _ _ _ _ J2)).
      exists rs2. apply (At_alt rs O w L2 rs2 F2 (with_alt (Goto (Init.Nat.pred (fpos w1')) (fpos w2')) w2') (Also (fpos w) (fpos w1'))).
      + apply (At_alt rs O w L2 rs2 F2 w2' (Goto (Init.Nat.pred (fpos w1')) (fpos w2'))).
        * split; [exact J2|]. split; [eapply Ext_trans; eauto|]. split; [exact K2|exact N12].
        * repeat split; try assumption; lia.
      + repeat split; try assumption; cbn; lia.
    - intros Ha rs O b0 F w L HJ K B. cbn [walk_s_L]. pose proof (Sub true b Ha rs O b0 F w L HJ K B) as W. cbv zeta in *.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b _ _ _ _ _) as [[F1 w1] L1]. cbn [fst snd] in W. destruct W as (rs1 & J1 & E1 & K1 & N1 & _).
      exists rs1. apply At_alt; [split; [exact J1|split; [exact E1|split; [exact K1|exact N1]]]|].
      pose proof (x_le _ _ _ _ E1) as (Q1 & _). pose proof (g_cnt _ _ _ _ _ (j_sg _ _ _ _ HJ)) as (Q0 & _).
      repeat split; try lia; [exact (Pl rs O w rs1 (j_sg _ _ _ _ HJ) N1)|exact (now_out en w0 rs1 O _ (j_sg _ _ _ _ J1))].
    - intros Ha rs O b0 F w L HJ K B. cbn [walk_s_L]. pose proof (Sub false b Ha rs O b0 F w L HJ K B) as W. cbv zeta in *.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b _ _ _ _ _) as [[F1 w1] L1]. destruct W as (rs1 & J1 & E1 & K1 & N1 & _). exists rs1. auto.
    - intros Ha rs O b0 F w L HJ K B. cbn [walk_s_L]. pose proof (Sub false b Ha rs O b0 F w L HJ K B) as W. cbv zeta in *.
      destruct (walk_list_L P dt call (walk_s_L P dt call) b _ _ _ _ _) as [[F1 w1] L1]. cbn [fst snd] in W. destruct W as (rs1 & J1 & E1 & K1 & N1 & Y1 & Y2 & Y3 & Y4 & Y5 & _).
      exists rs1. apply At_alt; [split; [exact J1|split; [exact E1|split; [exact K1|exact N1]]]|].
      split; [split; [exact Y2|exact Y1]|]. split; [exact (fk_id _ _ _ _ _ K1)|]. split; [exact Y3|]. split; [lia|]. split; [lia|exact (now_out en w0 rs1 O _ (j_sg _ _ _ _ J1))]. Qed.
  Lemma body_ok : forall P dt call, call_ok call -> forall l rs O b decls F w L, J rs O w L -> Fok en w0 rs w F -> pb en w0 rs w b ->
    let '(x,L') := walk_list_L P dt call (walk_s_L P dt call) l b decls F w L in Rs rs O w L' x.
  Proof. intros P dt call Hc l. intros. apply list_ok; try assumption. apply Forall_forall. intros s _. apply walk_s_ok. exact Hc. Qed.
End Walk.
End WithTable.

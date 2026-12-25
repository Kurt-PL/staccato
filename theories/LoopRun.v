(** LoopRun.v -- the lap lemma [H_lap]: one induction over the run ([LoggedRun.uexec]) with the walk beside it ([LoopWalk]).
    Two log facts: a name in scope at two entries is in scope at all entries between them ([ContL]); two entries of which the first does not lead
    to the second have between them the exit of a lap of a loop that spans both ([LPn]).  For the second, each part of the run has two paths ([Pth]):
    from where it begins to each of its entries, and from each of them to where the part is left. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax Sem Rule Trace TraceSem LoggedRun.
From Staccato Require RecordLog RecordLeaf.
From Staccato Require Import RecordStatement.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(* ====================================================================================================================================
   the names in scope
   ==================================================================================================================================== *)
Definition Named (fs:list (nat*env)) (vms:list (list (nat*nat))) (b:Rule.base) (n:nat) : Prop :=
  match b with
  | BStat => False
  | BVar f v => exists e m c, In ((f,e),m) (combine fs vms) /\ alook m v = Some c /\ n = vobj c
  | BObj f o => exists e i, In (f,e) fs /\ alook (eo e) o = Some i /\ n = oobj i
  end.
Definition Has (fs:list (nat*env)) (vms:list (list (nat*nat))) (n:nat) : Prop := exists b, Named fs vms b n.
Definition HasE (x:lentry) (n:nat) : Prop := Has (efr x) (evms x) n.
Definition vks (g:ghost) : list (list (nat*nat)) := map (fun x => f_vm (snd x)) (stk (bks g)).
Definition HasS (K:list (nat*env)) (fr:nat) (e:env) (g:ghost) (n:nat) : Prop := Has ((fr,e)::K) (vm g :: vks g) n.
Definition Top (m:list (nat*nat)) (e:env) (n:nat) : Prop :=
  (exists v c, alook m v = Some c /\ n = vobj c) \/ (exists o i, alook (eo e) o = Some i /\ n = oobj i).
Lemma has_cons : forall fr e K m ms n, Has ((fr,e)::K) (m::ms) n <-> Top m e n \/ Has K ms n.
Proof. intros. unfold Has, Top. split.
  - intros (b & H). destruct b as [|f v|f o]; cbn [Named] in H; [destruct H| |].
    + destruct H as (e0 & m0 & c & I & A & B). cbn [combine] in I. destruct I as [I|I].
      * injection I as -> -> ->. left. left. eauto.
      * right. exists (BVar f v). cbn [Named]. eauto 6.
    + destruct H as (e0 & i & I & A & B). destruct I as [I|I].
      * injection I as -> ->. left. right. eauto.
      * right. exists (BObj f o). cbn [Named]. eauto.
  - intros [[(v & c & A & B)|(o & i & A & B)]|(b & H)].
    + exists (BVar fr v). cbn [Named combine]. exists e, m, c. split; [left; reflexivity|auto].
    + exists (BObj fr o). cbn [Named]. exists e, i. split; [left; reflexivity|auto].
    + exists b. destruct b as [|f v|f o]; cbn [Named] in *; [destruct H| |].
      * destruct H as (e0 & m0 & c & I & A). exists e0, m0, c. split; [right; exact I|exact A].
      * destruct H as (e0 & i & I & A). exists e0, i. split; [right; exact I|exact A]. Qed.

(* ---------- the numbers ---------- *)
Definition Bnd (g:ghost) (sg:Sem.st) (n:nat) : Prop := (exists c, n = vobj c /\ c < nv g) \/ (exists i, n = oobj i /\ i <= nid sg).
Definition Frsh (g:ghost) (sg:Sem.st) (n:nat) : Prop := (exists c, n = vobj c /\ nv g <= c) \/ (exists i, n = oobj i /\ nid sg < i).
Lemma bnd_frsh : forall g sg n, Bnd g sg n -> Frsh g sg n -> False.
Proof. intros g sg n [(c & -> & A)|(i & -> & A)] [(c' & E & B)|(i' & E & B)]; unfold vobj, oobj in E; lia. Qed.
Lemma bnd_mono : forall g sg g' sg' n, nv g <= nv g' -> nid sg <= nid sg' -> Bnd g sg n -> Bnd g' sg' n.
Proof. intros g sg g' sg' n A B [(c & -> & C)|(i & -> & C)]; [left; exists c; split; [reflexivity|lia]|right; exists i; split; [reflexivity|lia]]. Qed.
Lemma frsh_anti : forall g sg g' sg' n, nv g <= nv g' -> nid sg <= nid sg' -> Frsh g' sg' n -> Frsh g sg n.
Proof. intros g sg g' sg' n A B [(c & -> & C)|(i & -> & C)]; [left; exists c; split; [reflexivity|lia]|right; exists i; split; [reflexivity|lia]]. Qed.

(* ---------- continuity ---------- *)
Fixpoint CurR (n:nat) (L:ulog) : Prop :=
  match L with [] => True | z :: r => (forall u, In u r -> HasE u n -> HasE z n) /\ CurR n r end.
Fixpoint ContL (L:ulog) : Prop :=
  match L with [] => True | x :: r => (forall n, HasE x n -> CurR n r) /\ ContL r end.
Lemma curR_none : forall n L, (forall u, In u L -> ~ HasE u n) -> CurR n L.
Proof. intros n. induction L as [|x r IH]; intro H; [exact I|]. split.
  - intros u Iu Hu. exfalso. exact (H u (or_intror Iu) Hu).
  - apply IH. intros u Iu. apply H. right. exact Iu. Qed.
Lemma curR_between : forall n C z D u, CurR n (C ++ z :: D) -> In u D -> HasE u n -> HasE z n.
Proof. intros n. induction C as [|c C IH]; intros z D u H Iu Hu; cbn [app CurR] in H.
  - exact (proj1 H u Iu Hu).
  - exact (IH z D u (proj2 H) Iu Hu). Qed.
(** in the log [B ++ v :: M ++ D], [z] in [M], [u] in [z]'s tail *)
Lemma cont_between : forall n B v C z D u, ContL (B ++ v :: C ++ z :: D) -> HasE v n -> (u = z \/ In u D) -> HasE u n -> HasE z n.
Proof. intros n. induction B as [|b B IH]; intros v C z D u H Hv [->|Iu] Hu; try exact Hu; cbn [app ContL] in H.
  - exact (@curR_between n C z D u (proj1 H n Hv) Iu Hu).
  - exact (IH v C z D u (proj2 H) Hv (or_intror Iu) Hu). Qed.

(* ---------- the trace ---------- *)
Definition tr (g:ghost) : trace := rev (evs g).
Lemma tr_grows : forall g g', RecordLog.grows g g' -> exists l, tr g' = tr g ++ l.
Proof. intros g g' (l & A). exists l. exact (RecordLog.tr_adds A). Qed.
Lemma len_grows : forall g g', RecordLog.grows g g' -> length (evs g) <= length (evs g').
Proof. intros g g' H. destruct (tr_grows H) as (l & E). apply (f_equal (@length event)) in E. unfold tr in E. rewrite length_app, !length_rev in E. lia. Qed.
(** an event that makes no reference and accesses nothing; the segment of [u] has no other *)
Definition still (ev:event) : Prop := silent ev /\ accs_e ev = [].
Definition Sg (t:trace) (u:lentry) (D:ulog) : Prop := Forall still (firstn (en u - RecordLog.last_en D) (skipn (RecordLog.last_en D) t)).
Lemma sg_app : forall t l u D, en u <= length t -> Sg t u D -> Sg (t ++ l) u D.
Proof. intros t l u D L H. unfold Sg in *. rewrite skipn_app, firstn_app, length_skipn.
  destruct (le_lt_dec (RecordLog.last_en D) (length t)) as [A|A].
  - replace (RecordLog.last_en D - length t) with 0 by lia. replace (en u - RecordLog.last_en D - (length t - RecordLog.last_en D)) with 0 by lia.
    cbn [skipn firstn]. rewrite app_nil_r. exact H.
  - replace (en u - RecordLog.last_en D) with 0 by lia. constructor. Qed.

(* ====================================================================================================================================
   the lap
   ==================================================================================================================================== *)
Definition Nm (fr base:nat) (N:list nat) (b:Rule.base) : Prop :=
  match b with BStat => False | BVar f v | BObj f v => base < f \/ (f = fr /\ In v N) end.
Section LP.
  Variable W : facts.
  (** a loop block of the facts from [S p] to [p + pl]: the holds made at its positions are in it; an object declared in it has a name of [N] or a
      frame opened after [base] *)
  Definition LoopAt (p pl fr base:nat) (N:list nat) : Prop :=
    exists i par, blook W i = Rule.mkB par true (S p) (p + pl) /\
      (forall h, In h (fH W) -> S p <= hpos h <= S (p + pl) -> hpos h <= p + pl /\ In i (blocks_of W (hblk h)) /\
        (born_within W h i = false \/ Nm fr base N (hbase h))) /\
      (forall f o a, In (Ends f o a) (falt W) -> S p <= a <= S (p + pl) -> a <= p + pl /\ Nm fr base N (BObj f o)).
  Definition Lapped (S0:ulog) (M:ulog) (u v:lentry) : Prop :=
    exists p pl fr base N z zl, In z M /\ epos z = S (p + pl) /\ p < epos v /\ (epos v <= p + pl \/ epos v <= epos u) /\ p < epos u /\ epos u <= S (p + pl) /\ LoopAt p pl fr base N /\
      In zl S0 /\ elap zl <> None /\ en zl = en z /\ esl zl = esl z /\
      (forall b n, Named (efr z) (evms z) b n -> ~ Nm fr base N b) /\ leads W (epos u) (p + pl) /\ ~ left W (p + pl).
  (** the entry stands where the end of an object is written ([SKill]); such an entry makes no event but counts as one that does something *)
  Definition Dy (x:lentry) : Prop := elap x = None /\ exists f o, In (Ends f o (epos x)) (falt W).
  Definition Idle (t:trace) (x:lentry) (D:ulog) : Prop := Sg t x D /\ ~ Dy x.
  (** nothing in the facts brings control from [u] to [v] *)
  Definition Away (u v:lentry) : Prop := epos v < epos u \/ (epos v = epos u /\ ~ Dy u) \/ ~ leads W (epos u) (epos v).
  Definition LPp (t:trace) (N L0:ulog) : Prop :=
    forall B v C u D, N = B ++ v :: C ++ u :: D -> Away u v ->
      Lapped (N ++ L0) (C ++ [u]) u v \/ Idle t u (D ++ L0) \/ Idle t v (C ++ u :: D ++ L0).
  (** no reference is made on the way to an entry where an object ends *)
  Definition Nk (t:trace) (x:lentry) (D:ulog) : Prop :=
    Forall (fun ev => forall d s b, ev <> EMake d s b) (firstn (en x - RecordLog.last_en D) (skipn (RecordLog.last_en D) t)).
  Definition LPk (t:trace) (N L0:ulog) : Prop := forall B x C, N = B ++ x :: C -> Dy x -> Nk t x (C ++ L0).
  Definition LPn (t:trace) (N L0:ulog) : Prop := LPp t N L0 /\ LPk t N L0.
  Lemma nk_sg : forall t x D, Sg t x D -> Nk t x D.
  Proof. intros t x D H. eapply Forall_impl; [|exact H]. intros ev [[_ K] _]. exact K. Qed.
  Lemma nk_app : forall t l u D, en u <= length t -> Nk t u D -> Nk (t ++ l) u D.
  Proof. intros t l u D L H. unfold Nk in *. rewrite skipn_app, firstn_app, length_skipn.
    destruct (le_lt_dec (RecordLog.last_en D) (length t)) as [A|A].
    - replace (RecordLog.last_en D - length t) with 0 by lia. replace (en u - RecordLog.last_en D - (length t - RecordLog.last_en D)) with 0 by lia.
      cbn [skipn firstn]. rewrite app_nil_r. exact H.
    - replace (en u - RecordLog.last_en D) with 0 by lia. constructor. Qed.
  Lemma lapped_incl : forall S0 S1 M u v, incl S0 S1 -> Lapped S0 M u v -> Lapped S1 M u v.
  Proof. intros S0 S1 M u v I (p & pl & fr & base & N & z & zl & A & B & C & Bv & Cu & D & E & F & G). exists p, pl, fr, base, N, z, zl. auto 17. Qed.
  Lemma lpn_nil : forall t L0, LPn t [] L0.
  Proof. intros t L0. split; [intros B v C u D H|intros B x C H]; destruct B; discriminate H. Qed.
  Lemma lpn_one : forall t x L0, (Dy x -> Nk t x L0) -> LPn t [x] L0.
  Proof. intros t x L0 K. split.
    2:{ intros B y C H Dx. destruct B as [|? B]; cbn [app] in H; [injection H as <- <-; exact (K Dx)|injection H as _ H; destruct B; discriminate H]. }
    intros B v C u D H. destruct B as [|? B]; cbn [app] in H.
    - injection H as _ H. destruct C; discriminate H.
    - injection H as _ H. destruct B; discriminate H. Qed.
  Lemma lpn_tr : forall t l N L0, (forall x, In x N -> en x <= length t) -> LPn t N L0 -> LPn (t ++ l) N L0.
  Proof. intros t l N L0 Le [H H2]. split.
    2:{ intros B x C E Dx. apply nk_app; [apply Le; rewrite E; apply in_or_app; right; left; reflexivity|exact (H2 B x C E Dx)]. }
    intros B v C u D E P. destruct (H B v C u D E P) as [X|[X|X]]; [left; exact X|right; left|right; right].
    - destruct X as [X X2]. split; [|exact X2]. apply sg_app; [|exact X]. apply Le. rewrite E. apply in_or_app. right. right. apply in_or_app. right. left. reflexivity.
    - destruct X as [X X2]. split; [|exact X2]. apply sg_app; [|exact X]. apply Le. rewrite E. apply in_or_app. right. left. reflexivity. Qed.

  (** where the two entries of a pair of [N2 ++ N1] stand *)
  Lemma split3 : forall (A:Type) (N2 N1 B:list A) v C u D, N2 ++ N1 = B ++ v :: C ++ u :: D ->
    (exists D2, N2 = B ++ v :: C ++ u :: D2 /\ D = D2 ++ N1) \/
    (exists C2 C1, C = C2 ++ C1 /\ N2 = B ++ v :: C2 /\ N1 = C1 ++ u :: D) \/
    (exists B1, B = N2 ++ B1 /\ N1 = B1 ++ v :: C ++ u :: D).
  Proof. induction N2 as [|a N2 IH]; intros N1 B v C u D H.
    - right. right. exists B. split; [reflexivity|exact H].
    - destruct B as [|b B]; cbn [app] in H.
      + injection H as -> H.
        assert (Q : forall (X:list A) C0, X ++ N1 = C0 ++ u :: D ->
                   (exists D2, X = C0 ++ u :: D2 /\ D = D2 ++ N1) \/ (exists C1, C0 = X ++ C1 /\ N1 = C1 ++ u :: D)).
        { induction X as [|x X IHx]; intros C0 E.
          - right. exists C0. split; [reflexivity|exact E].
          - destruct C0 as [|c C0]; cbn [app] in E.
            + injection E as -> E. left. exists X. split; [reflexivity|symmetry; exact E].
            + injection E as -> E. destruct (IHx C0 E) as [(D2 & -> & ->)|(C1 & -> & ->)]; [left; exists D2; auto|right; exists C1; auto]. }
        destruct (Q N2 C H) as [(D2 & -> & ->)|(C1 & -> & ->)].
        * left. exists D2. auto.
        * right. left. exists N2, C1. auto.
      + injection H as -> H. destruct (IH N1 B v C u D H) as [(D2 & -> & ->)|[(C2 & C1 & -> & -> & ->)|(B1 & -> & ->)]].
        * left. exists D2. auto.
        * right. left. exists C2, C1. auto.
        * right. right. exists B1. auto. Qed.
  Lemma split_at : forall (A:Type) (N2 N1 B:list A) u C, N2 ++ N1 = B ++ u :: C ->
    (exists C2, N2 = B ++ u :: C2 /\ C = C2 ++ N1) \/ (exists B1, B = N2 ++ B1 /\ N1 = B1 ++ u :: C).
  Proof. induction N2 as [|a N2 IH]; intros N1 B u C H.
    - right. exists B. split; [reflexivity|exact H].
    - destruct B as [|b B]; cbn [app] in H; injection H as -> H.
      + left. exists N2. split; [reflexivity|symmetry; exact H].
      + destruct (IH N1 B u C H) as [(C2 & -> & ->)|(B1 & -> & ->)]; [left; exists C2; auto|right; exists B1; auto]. Qed.
  Lemma lpn_app : forall t N2 N1 L0, LPn t N1 L0 -> LPn t N2 (N1 ++ L0) ->
    (forall B v C2 C1 u D, N2 = B ++ v :: C2 -> N1 = C1 ++ u :: D -> Away u v ->
       Lapped ((N2 ++ N1) ++ L0) (C1 ++ [u]) u v \/ Idle t u (D ++ L0) \/ Idle t v (C2 ++ C1 ++ u :: D ++ L0)) ->
    LPn t (N2 ++ N1) L0.
  Proof. intros t N2 N1 L0 [H1 K1] [H2 K2] X. split.
    2:{ intros B x C E Dx. destruct (@split_at _ _ _ _ _ _ E) as [(C2 & E2 & ->)|(B1 & -> & E1)]; [rewrite <- app_assoc; exact (K2 B x C2 E2 Dx)|exact (K1 B1 x C E1 Dx)]. }
    intros B v C u D E P.
    destruct (@split3 _ _ _ _ _ _ _ _ E) as [(D2 & E2 & ->)|[(C2 & C1 & -> & E2 & E1)|(B1 & -> & E1)]].
    - destruct (H2 B v C u D2 E2 P) as [Y|[Y|Y]]; [left|right; left|right; right].
      + rewrite <- app_assoc. exact Y.
      + rewrite <- app_assoc. exact Y.
      + rewrite <- app_assoc. exact Y.
    - destruct (X B v C2 C1 u D E2 E1 P) as [Y|[Y|Y]]; [left|right; left; exact Y|right; right; rewrite <- app_assoc; exact Y].
      destruct Y as (p & pl & fr & base & N & z & zl & Y1 & Y). exists p, pl, fr, base, N, z, zl. split; [|exact Y].
      rewrite <- app_assoc. apply in_or_app. right. exact Y1.
    - destruct (H1 B1 v C u D E1 P) as [Y|Y]; [left|right; exact Y].
      refine (lapped_incl _ Y). intros y Iy. rewrite <- app_assoc. apply in_or_app. right. exact Iy. Qed.
  (** an entry of the first part leads to every entry of the second *)
  Lemma lpn_lead : forall t N2 N1 L0, LPn t N1 L0 -> LPn t N2 (N1 ++ L0) ->
    (forall B v C2 C1 u D, N2 = B ++ v :: C2 -> N1 = C1 ++ u :: D ->
       Idle t u (D ++ L0) \/ Idle t v (C2 ++ N1 ++ L0) \/ (epos u < epos v /\ leads W (epos u) (epos v))) -> LPn t (N2 ++ N1) L0.
  Proof. intros t N2 N1 L0 H1 H2 X. apply lpn_app; [exact H1|exact H2|]. intros B v C2 C1 u D E2 E1 P.
    destruct (X B v C2 C1 u D E2 E1) as [Y|[Y|[Y1 Y2]]]; [right; left; exact Y|right; right; rewrite E1, <- app_assoc in Y; exact Y|exfalso].
    destruct P as [P|[[P _]|P]]; [lia|lia|exact (P Y2)]. Qed.

  Definition Rg (p n:nat) (t:trace) (N:ulog) : Prop := forall x, In x N -> p < epos x <= p + n /\ en x <= length t.
  Lemma rg_nil : forall p n t, Rg p n t []. Proof. intros p n t x []. Qed.
  Lemma rg_app : forall p n t a b, Rg p n t a -> Rg p n t b -> Rg p n t (a ++ b).
  Proof. intros p n t a b A B x I. apply in_app_or in I as [I|I]; auto. Qed.
  Lemma rg_weak : forall p n p' n' t l N, Rg p n t N -> p' <= p -> p + n <= p' + n' -> Rg p' n' (t ++ l) N.
  Proof. intros p n p' n' t l N H A B x I. destruct (H x I) as [R E]. split; [lia|]. rewrite length_app. lia. Qed.

  (* ==================================================================================================================================
     the state
     ================================================================================================================================== *)
  Definition Core (K:list (nat*env)) (fr:nat) (e:env) (g:ghost) (sg:Sem.st) (L:ulog) : Prop :=
    (forall x n, In x L -> HasE x n -> Bnd g sg n) /\ (forall n, HasS K fr e g n -> Bnd g sg n) /\
    (forall n, HasS K fr e g n -> CurR n L) /\ ContL L /\ (forall x, In x L -> en x <= length (evs g)).
  Definition Quietp (g:ghost) (L:ulog) : Prop := Forall still (RecordLog.pend g L).
  Definition Stp (K:list (nat*env)) (fr:nat) (e:env) (g:ghost) (sg:Sem.st) (K':list (nat*env)) (fr':nat) (e':env) (g':ghost) (sg':Sem.st) : Prop :=
    nv g <= nv g' /\ nid sg <= nid sg' /\ (forall n, HasS K' fr' e' g' n -> HasS K fr e g n \/ Frsh g sg n) /\
    (forall n, HasS K' fr' e' g' n -> Bnd g' sg' n).
  Lemma stp_trans : forall K fr e g sg K1 fr1 e1 g1 sg1 K2 fr2 e2 g2 sg2,
    Stp K fr e g sg K1 fr1 e1 g1 sg1 -> Stp K1 fr1 e1 g1 sg1 K2 fr2 e2 g2 sg2 -> Stp K fr e g sg K2 fr2 e2 g2 sg2.
  Proof. intros K fr e g sg K1 fr1 e1 g1 sg1 K2 fr2 e2 g2 sg2 (A & B & C & D) (A' & B' & C' & D').
    split; [lia|]. split; [lia|]. split; [|exact D']. intros n H. destruct (C' n H) as [X|X]; [exact (C n X)|right].
    exact (@frsh_anti g sg g1 sg1 n A B X). Qed.
  Lemma core_stp : forall K fr e g sg K' fr' e' g' sg' L, Core K fr e g sg L -> Stp K fr e g sg K' fr' e' g' sg' -> RecordLog.grows g g' ->
    Core K' fr' e' g' sg' L.
  Proof. intros K fr e g sg K' fr' e' g' sg' L (A & B & C & D & E) (N1 & N2 & H & Bd) Gr.
    split; [intros x n Ix Hx; exact (@bnd_mono g sg g' sg' n N1 N2 (A x n Ix Hx))|]. split; [exact Bd|]. split; [|split; [exact D|]].
    - intros n Hn. destruct (H n Hn) as [X|X]; [exact (C n X)|]. apply curR_none. intros u Iu Hu. exact (@bnd_frsh g sg n (A u n Iu Hu) X).
    - intros x Ix. pose proof (len_grows Gr). specialize (E x Ix). lia. Qed.
  Lemma core_note : forall K fr e g sg L q lap, Core K fr e g sg L -> Core K fr e g sg (note g q lap ((fr,e)::K) L).
  Proof. intros K fr e g sg L q lap (A & B & C & D & E).
    split. { intros x n [<-|Ix] Hx; [exact (B n Hx)|exact (A x n Ix Hx)]. }
    split; [exact B|]. split; [|split].
    - intros n Hn. split; [intros u _ _; exact Hn|exact (C n Hn)].
    - split; [exact C|exact D].
    - intros x [<-|Ix]; [apply le_n|exact (E x Ix)]. Qed.
  Lemma quiet_note : forall g q lap fs L, Quietp g (note g q lap fs L).
  Proof. intros. unfold Quietp. rewrite RecordLog.last_note. constructor. Qed.
  Lemma quiet_silent : forall K fr e g sg g' l L, Core K fr e g sg L -> Quietp g L -> RecordLeaf.adds g g' l -> Forall still l -> Quietp g' L.
  Proof. intros K fr e g sg g' l L (_ & _ & _ & _ & E) Q A S. unfold Quietp, RecordLog.pend in *. rewrite (RecordLog.tr_adds A), skipn_app.
    assert (Z : RecordLog.last_en L <= length (rev (evs g))).
    { rewrite length_rev. destruct L as [|x r]; [apply Nat.le_0_l|]. exact (E x (or_introl eq_refl)). }
    replace (RecordLog.last_en L - length (rev (evs g))) with 0 by lia. cbn [skipn]. apply Forall_app. split; assumption. Qed.
  Lemma quiet_sg : forall g L, Quietp g L -> forall q lap fs t, Sg (tr g ++ t) (mkE (length (evs g)) q lap fs (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))) L.
  Proof. intros g L Q q lap fs t. apply sg_app.
    - cbn [en]. unfold tr. rewrite length_rev. apply le_n.
    - unfold Sg. cbn [en]. unfold Quietp, RecordLog.pend in Q. unfold tr. rewrite firstn_all2; [exact Q|]. rewrite length_skipn, length_rev. lia. Qed.

  (* ---------- the paths of a part of the run ---------- *)
  Definition path (a:nat) : nat -> nat -> Prop := clos_refl_trans nat (goes W a).
  Lemma path_refl : forall a p, path a p p. Proof. intros. apply rt_refl. Qed.
  Lemma path_step : forall a p q, goes W a p q -> path a p q. Proof. intros. apply rt_step. assumption. Qed.
  Lemma path_trans : forall a p q r, path a p q -> path a q r -> path a p r. Proof. intros a p q r H K. exact (rt_trans _ _ _ _ _ H K). Qed.
  (** where control goes first behind [p]; and from there on to [y] *)
  Definition First (p q:nat) : Prop := In (Also p q) (falt W) \/ In (Goto p q) (falt W) \/ (q = S p /\ forall r, ~ In (Goto p r) (falt W)).
  Definition Rch (p a y:nat) : Prop := exists q, First p q /\ p < q <= y /\ path a q y.
  Definition Rch0 (p a y:nat) : Prop := y = p \/ Rch p a y.
  Lemma first_goes : forall a p q, First p q -> ~ left W p -> p < fpos W -> goes W a p q.
  Proof. intros a p q [F|[F|[-> F]]] N L; [apply g_also|apply g_goto|apply g_next]; assumption. Qed.
  Lemma rch_path : forall p a y, Rch p a y -> ~ left W p -> p < fpos W -> path a p y.
  Proof. intros p a y (q & F & _ & H) N L. exact (path_trans (path_step (first_goes a F N L)) H). Qed.
  Lemma rch0_path : forall p a y, Rch0 p a y -> ~ left W p -> p < fpos W -> path a p y.
  Proof. intros p a y [->|H] N L; [apply path_refl|exact (rch_path H N L)]. Qed.
  Lemma rch_far : forall p a y z, Rch p a y -> y <= z -> path a y z -> Rch p a z.
  Proof. intros p a y z (q & F & Lq & H) L K. exists q. split; [exact F|]. split; [lia|exact (path_trans H K)]. Qed.
  Lemma rch_then : forall p a q y, Rch0 p a q -> ~ left W q -> q < fpos W -> Rch q a y -> Rch p a y.
  Proof. intros p a q y [->|H] N L K; [exact K|]. apply (rch_far H); [destruct K as (r & _ & Lr & _); lia|exact (rch_path K N L)]. Qed.

  (** the point at which a part of [n] positions behind [p] was left with the environment [e'] *)
  Definition Tgt (fr:nat) (e':env) (p n z:nat) : Prop :=
    match ewhy e' with
    | None => z = p + n /\ ~ left W z
    | Some y => p < z <= p + n /\ In (Leave z fr (match y with WExit l => Some l | WRet _ => None end)) (falt W) end.
  (** an entry whose segment does something is reached from the beginning of the part, and leads to where the part was left *)
  Record Pth (p n fr:nat) (t:trace) (o:option env) (N L0:ulog) : Prop := {
    pt_in : forall B x C, N = B ++ x :: C -> Idle t x (C ++ L0) \/ forall a, Rch p a (epos x);
    pt_out : forall e', o = Some e' -> exists z, Tgt fr e' p n z /\ (forall a, Rch0 p a z) /\
               forall B x C, N = B ++ x :: C -> Idle t x (C ++ L0) \/ forall a, p + n <= a -> path a (epos x) z }.
  Lemma pth_none : forall p n p' n' fr fr' t o N L0, Pth p n fr t o N L0 -> p' = p -> Pth p' n' fr' t None N L0.
  Proof. intros p n p' n' fr fr' t o N L0 [A _] ->. constructor; [exact A|intros e' E; discriminate E]. Qed.
  Lemma pth_tr : forall p n fr t l o N L0, (forall x, In x N -> en x <= length t) -> Pth p n fr t o N L0 -> Pth p n fr (t ++ l) o N L0.
  Proof. intros p n fr t l o N L0 Le [A B].
    assert (S : forall Y x C, N = Y ++ x :: C -> Idle t x (C ++ L0) -> Idle (t ++ l) x (C ++ L0)).
    { intros Y x C E [H H2]. split; [|exact H2]. apply sg_app; [|exact H]. apply Le. rewrite E. apply in_or_app. right. left. reflexivity. }
    constructor.
    - intros Y x C E. destruct (A Y x C E) as [H|H]; [left; exact (S Y x C E H)|right; exact H].
    - intros e' E. destruct (B e' E) as (z & T & R & H). exists z. split; [exact T|]. split; [exact R|].
      intros Y x C E'. destruct (H Y x C E') as [K|K]; [left; exact (S Y x C E' K)|right; exact K]. Qed.
  (** an entry that does nothing may stand on top *)
  Lemma pth_quiet : forall p n fr t o z N L0, Idle t z (N ++ L0) -> Pth p n fr t o N L0 -> Pth p n fr t o (z :: N) L0.
  Proof. intros p n fr t o z N L0 S [A B]. constructor.
    - intros Y x C E. destruct Y as [|y Y]; cbn [app] in E; [injection E as <- <-; left; exact S|]. injection E as _ E. exact (A Y x C E).
    - intros e' E. destruct (B e' E) as (r & T & R & H). exists r. split; [exact T|]. split; [exact R|].
      intros Y x C E'. destruct Y as [|y Y]; cbn [app] in E'; [injection E' as <- <-; left; exact S|]. injection E' as _ E'. exact (H Y x C E'). Qed.
  Lemma pth_nil : forall p fr t L0 e', ewhy e' = None -> ~ left W p -> Pth p 0 fr t (Some e') [] L0.
  Proof. intros p fr t L0 e' W0 Nl. constructor; [intros Y x C E; destruct Y; discriminate E|]. intros e1 E. injection E as <-. exists p.
    split; [unfold Tgt; rewrite W0; split; [lia|exact Nl]|]. split; [intro a; left; reflexivity|]. intros Y x C E'. destruct Y; discriminate E'. Qed.
  (** the part is left otherwise than at the position behind it: where it ends normally control goes on at [p + n'] *)
  Lemma pth_close : forall p n n' fr t e1 e2 N L0, Pth p n fr t (Some e1) N L0 -> ewhy e2 = ewhy e1 -> n < n' ->
    (ewhy e1 = None -> First (p + n) (p + n') /\ p + n < fpos W /\ ~ left W (p + n')) -> Pth p n' fr t (Some e2) N L0.
  Proof. intros p n n' fr t e1 e2 N L0 [A B] Ew Ln G. constructor; [exact A|]. intros e' E. injection E as <-.
    destruct (B e1 eq_refl) as (z & T & R & H). unfold Tgt in *. rewrite Ew. destruct (ewhy e1) as [y|].
    - exists z. destruct T as [T1 T2]. split; [split; [lia|exact T2]|]. split; [exact R|]. intros Y x C E'.
      destruct (H Y x C E') as [K|K]; [left; exact K|right; intros a La; apply K; lia].
    - destruct T as [-> Nl]. destruct (G eq_refl) as (F & Lf & Nr).
      assert (St : forall a, goes W a (p + n) (p + n')) by (intro a; exact (first_goes a F Nl Lf)).
      exists (p + n'). split; [split; [reflexivity|exact Nr]|]. split.
      + intro a. right. apply (@rch_then p a (p + n) (p + n') (R a) Nl Lf). exists (p + n'). split; [exact F|]. split; [lia|apply path_refl].
      + intros Y x C E'. destruct (H Y x C E') as [K|K]; [left; exact K|right; intros a La]. apply (path_trans (K a ltac:(lia))). apply path_step, St. Qed.
  (** the part begins at [q1], where control may go first behind [p] *)
  Lemma pth_enter : forall p n q1 n1 fr t o N L0, Pth q1 n1 fr t o N L0 -> First p q1 -> p < q1 -> ~ left W q1 -> q1 < fpos W -> q1 + n1 = p + n ->
    Pth p n fr t o N L0.
  Proof. intros p n q1 n1 fr t o N L0 [A B] F Lq Nl Lf En.
    assert (R0 : forall a, Rch0 p a q1).
    { intro a. right. exists q1. split; [exact F|]. split; [lia|apply path_refl]. }
    constructor.
    - intros Y x C E. destruct (A Y x C E) as [K|K]; [left; exact K|right; intro a; exact (rch_then (R0 a) Nl Lf (K a))].
    - intros e' E. destruct (B e' E) as (z & T & R & H). exists z. split.
      { unfold Tgt in *. destruct (ewhy e') as [y|]; [destruct T as [T1 T2]; split; [lia|exact T2]|destruct T as [T1 T2]; split; [lia|exact T2]]. }
      split.
      + intro a. right. destruct (R a) as [->|K]; [destruct (R0 a) as [X|X]; [lia|exact X]|exact (rch_then (R0 a) Nl Lf K)].
      + intros Y x C E'. destruct (H Y x C E') as [K|K]; [left; exact K|right; intros a La; apply K; lia]. Qed.
  (** one part and then another *)
  Lemma pth_seq : forall p n1 n2 fr t o e1 N1 N2 L0, Pth p n1 fr t (Some e1) N1 L0 -> ewhy e1 = None -> Pth (p + n1) n2 fr t o N2 (N1 ++ L0) ->
    p + n1 < fpos W -> Pth p (n1 + n2) fr t o (N2 ++ N1) L0.
  Proof. intros p n1 n2 fr t o e1 N1 N2 L0 [A1 B1] Ew [A2 B2] Lf. destruct (B1 e1 eq_refl) as (z1 & T1 & R1 & H1).
    unfold Tgt in T1. rewrite Ew in T1. destruct T1 as [-> Nl]. constructor.
    - intros Y x C E. destruct (@split_at _ N2 N1 Y x C E) as [(C2 & E2 & ->)|(Y1 & -> & E1)].
      + rewrite <- app_assoc. destruct (A2 Y x C2 E2) as [K|K]; [left; exact K|right; intro a; exact (rch_then (R1 a) Nl Lf (K a))].
      + exact (A1 Y1 x C E1).
    - intros e' E. destruct (B2 e' E) as (z & T & R & H). exists z. split.
      { unfold Tgt in *. destruct (ewhy e') as [y|]; destruct T as [T1 T2]; (split; [lia|exact T2]). }
      split.
      + intro a. destruct (R a) as [->|K]; [exact (R1 a)|right; exact (rch_then (R1 a) Nl Lf K)].
      + intros Y x C E'. destruct (@split_at _ N2 N1 Y x C E') as [(C2 & E2 & ->)|(Y1 & -> & E1)].
        * rewrite <- app_assoc. destruct (H Y x C2 E2) as [K|K]; [left; exact K|right; intros a La; apply K; lia].
        * destruct (H1 Y1 x C E1) as [K|K]; [left; exact K|right; intros a La]. exact (path_trans (K a ltac:(lia)) (rch0_path (R a) Nl Lf)). Qed.
  (** ... and an entry of the first that does something leads to one of the second *)
  Lemma pth_lead : forall p n1 n2 fr t o e1 N1 N2 L0 B v C2 C1 u D, Pth p n1 fr t (Some e1) N1 L0 -> ewhy e1 = None -> Pth (p + n1) n2 fr t o N2 (N1 ++ L0) ->
    p + n1 < fpos W -> (forall y, In y N1 -> epos y <= p + n1) -> N2 = B ++ v :: C2 -> N1 = C1 ++ u :: D ->
    Idle t u (D ++ L0) \/ Idle t v (C2 ++ N1 ++ L0) \/ (epos u < epos v /\ leads W (epos u) (epos v)).
  Proof. intros p n1 n2 fr t o e1 N1 N2 L0 B v C2 C1 u D [A1 B1] Ew [A2 B2] Lf Up E2 E1. destruct (B1 e1 eq_refl) as (z1 & T1 & _ & H1).
    unfold Tgt in T1. rewrite Ew in T1. destruct T1 as [-> Nl].
    destruct (H1 C1 u D E1) as [K|K]; [left; exact K|right]. destruct (A2 B v C2 E2) as [M|M]; [left; exact M|right].
    pose proof (Up u ltac:(rewrite E1; apply in_or_app; right; left; reflexivity)) as Lu.
    destruct (M 0) as (q & _ & Lq & _). split; [lia|]. exact (path_trans (K (epos v) ltac:(lia)) (rch_path (M (epos v)) Nl Lf)). Qed.

  (* ---------- what a part of the run leaves ---------- *)
  Record RP (K:list (nat*env)) (fr:nat) (e:env) (g:ghost) (sg:Sem.st) (L0:ulog) (p n:nat) (x:res_) : Prop := {
    rp_log : exists N, snd x = N ++ L0 /\ Rg p n (tr (snd (fst x))) N /\ LPn (tr (snd (fst x))) N L0;
    rp_cont : ContL (snd x);
    rp_grow : RecordLog.grows g (snd (fst x));
    rp_ok : forall e', fst (fst (fst x)) = Some e' ->
      Core K fr e' (snd (fst x)) (snd (fst (fst x))) (snd x) /\ Quietp (snd (fst x)) (snd x) /\
      Stp K fr e g sg K fr e' (snd (fst x)) (snd (fst (fst x))) }.
  Definition PW (fr:nat) (L0:ulog) (p n:nat) (x:res_) : Prop :=
    exists N, snd x = N ++ L0 /\ Pth p n fr (tr (snd (fst x))) (fst (fst (fst x))) N L0.
  Lemma pw_none : forall fr L0 p n n' x, PW fr L0 p n x -> fst (fst (fst x)) = None -> PW fr L0 p n' x.
  Proof. intros fr L0 p n n' x (N & E & H) O. exists N. split; [exact E|]. rewrite O. exact (pth_none n' fr H eq_refl). Qed.

  (* ---------- the paths, for a whole result ---------- *)
  Lemma pth_exit : forall p n n' fr t e1 N L0, Pth p n fr t (Some e1) N L0 -> ewhy e1 <> None -> n <= n' -> Pth p n' fr t (Some e1) N L0.
  Proof. intros p n n' fr t e1 N L0 [A B] Ew Ln. constructor; [exact A|]. intros e' E. injection E as <-. destruct (B e1 eq_refl) as (z & T & R & H).
    exists z. unfold Tgt in *. destruct (ewhy e1) as [y|]; [|congruence]. destruct T as [T1 T2]. split; [split; [lia|exact T2]|]. split; [exact R|].
    intros Y x C E'. destruct (H Y x C E') as [K|K]; [left; exact K|right; intros a La; apply K; lia]. Qed.
  Lemma pw_exit : forall fr L0 p n n' e1 sg1 g1 L1, PW fr L0 p n ((Some e1,sg1),g1,L1) -> ewhy e1 <> None -> n <= n' -> PW fr L0 p n' ((Some e1,sg1),g1,L1).
  Proof. intros fr L0 p n n' e1 sg1 g1 L1 (N & E & H) Ew Ln. exists N. split; [exact E|exact (pth_exit H Ew Ln)]. Qed.
  Lemma pw_close : forall fr L0 p n n' x, PW fr L0 p n x -> n < n' -> First (p + n) (p + n') -> p + n < fpos W -> ~ left W (p + n') -> PW fr L0 p n' x.
  Proof. intros fr L0 p n n' [[[o sg1] g1] L1] (N & E & H) Ln F Lf Nl. exists N. split; [exact E|]. cbn [fst snd] in *.
    destruct o as [e1|]; [exact (@pth_close _ _ _ _ _ e1 e1 _ _ H eq_refl Ln (fun _ => conj F (conj Lf Nl)))|exact (pth_none n' fr H eq_refl)]. Qed.
  Lemma pw_enter : forall fr L0 p n q1 n1 x, PW fr L0 q1 n1 x -> First p q1 -> p < q1 -> ~ left W q1 -> q1 < fpos W -> q1 + n1 = p + n -> PW fr L0 p n x.
  Proof. intros fr L0 p n q1 n1 x (N & E & H) F Lq Nl Lf En. exists N. split; [exact E|exact (@pth_enter p n q1 n1 fr _ _ N L0 H F Lq Nl Lf En)]. Qed.
  Lemma pw_end : forall fr L0 p n e1 sg1 g1 L1, PW fr L0 p n ((Some e1,sg1),g1,L1) -> ewhy e1 = None -> ~ left W (p + n).
  Proof. intros fr L0 p n e1 sg1 g1 L1 (N & _ & [_ B]) Ew. destruct (B e1 eq_refl) as (z & T & _). unfold Tgt in T. rewrite Ew in T. destruct T as [-> T]. exact T. Qed.
  (** the part was left by an exit or a return that is caught: control goes on at [p + n'] *)
  Lemma pth_catch : forall p n n' fr fr' t e1 e2 y N L0, Pth p n fr t (Some e1) N L0 -> ewhy e1 = Some y -> ewhy e2 = None -> n <= n' -> p + n < fpos W ->
    (forall z, p < z <= p + n -> In (Leave z fr (match y with WExit l => Some l | WRet _ => None end)) (falt W) -> z < p + n' /\ forall a, goes W a z (p + n')) ->
    ~ left W (p + n') -> Pth p n' fr' t (Some e2) N L0.
  Proof. intros p n n' fr fr' t e1 e2 y N L0 [A B] E1 E2 Ln Lf G Nl. constructor; [exact A|]. intros e' E. injection E as <-.
    destruct (B e1 eq_refl) as (z & T & R & H). unfold Tgt in *. rewrite E1 in T. rewrite E2. destruct T as [T1 T2]. destruct (G z T1 T2) as [Lz Gz].
    exists (p + n'). split; [split; [reflexivity|exact Nl]|]. split.
    - intro a. right. destruct (R a) as [X|X]; [lia|]. exact (rch_far X (Nat.lt_le_incl _ _ Lz) (path_step (Gz a))).
    - intros Y x C E'. destruct (H Y x C E') as [K|K]; [left; exact K|right; intros a La]. exact (path_trans (K a ltac:(lia)) (path_step (Gz a))). Qed.
  Lemma pth_fr : forall p n fr fr' t e1 e2 N L0, Pth p n fr t (Some e1) N L0 -> ewhy e1 = None -> ewhy e2 = None -> Pth p n fr' t (Some e2) N L0.
  Proof. intros p n fr fr' t e1 e2 N L0 [A B] E1 E2. constructor; [exact A|]. intros e' E. injection E as <-. destruct (B e1 eq_refl) as (z & T & H).
    exists z. split; [|exact H]. unfold Tgt in *. rewrite E1 in T. rewrite E2. exact T. Qed.
  (** an entry at the last position *)
  Lemma pth_top : forall p n fr t e1 r N L0, Pth p n fr t (Some e1) N L0 -> ewhy e1 = None -> 0 < n -> epos r = p + n -> Pth p n fr t (Some e1) (r :: N) L0.
  Proof. intros p n fr t e1 r N L0 [A B] Ew Ln Er. destruct (B e1 eq_refl) as (z & T & R & H). pose proof T as T'. unfold Tgt in T'. rewrite Ew in T'. destruct T' as [-> _].
    constructor.
    - intros Y x C E. destruct Y as [|y Y]; cbn [app] in E; [injection E as <- <-; right; intro a|injection E as _ E; exact (A Y x C E)].
      rewrite Er. destruct (R a) as [X|X]; [lia|exact X].
    - intros e' E. injection E as <-. exists (p + n). split; [exact T|]. split; [exact R|]. intros Y x C E'. destruct Y as [|y Y]; cbn [app] in E'.
      + injection E' as <- <-. right. intros a _. rewrite Er. apply path_refl.
      + injection E' as _ E'. exact (H Y x C E'). Qed.
  (** a loop that is left at the head of its first lap *)
  Lemma pw_skip : forall fr L p n e' sg' g', ewhy e' = None -> 0 < n -> First p (p + n) -> ~ left W (p + n) -> PW fr L p n ((Some e',sg'),g',L).
  Proof. intros fr L p n e' sg' g' Ew Ln F Nl. exists []. split; [reflexivity|]. cbn [fst snd]. constructor; [intros Y x C E; destruct Y; discriminate E|].
    intros e1 E. injection E as <-. exists (p + n). split; [unfold Tgt; rewrite Ew; split; [reflexivity|exact Nl]|]. split; [|intros Y x C E'; destruct Y; discriminate E'].
    intro a. right. exists (p + n). split; [exact F|]. split; [lia|apply path_refl]. Qed.
  (** a lap of a loop of [n] positions, and what comes after it: control goes from the end of the lap past the loop, or into a new lap *)
  Lemma pth_lap : forall p n b par fr t o e1 lap N1 N2 L0, blook W b = Rule.mkB par true (S p) (p + n) ->
    Pth p n fr t (Some e1) N1 L0 -> ewhy e1 = None -> Idle t lap (N1 ++ L0) -> Pth p (n + 1) fr t o N2 (lap :: N1 ++ L0) -> p + n < fpos W ->
    First (p + n) (p + (n + 1)) -> (forall z, left W z -> p < z <= p + (n + 1) -> z <= p + n) -> Pth p (n + 1) fr t o (N2 ++ lap :: N1) L0.
  Proof. intros p n b par fr t o e1 lap N1 N2 L0 Bb [A1 B1] Ew Sl [A2 B2] Lf F Up. destruct (B1 e1 eq_refl) as (z1 & T1 & R1 & H1).
    unfold Tgt in T1. rewrite Ew in T1. destruct T1 as [-> Nl]. constructor.
    - intros Y x C E. destruct (@split_at _ N2 (lap :: N1) Y x C E) as [(C2 & E2 & ->)|(Y1 & -> & E1)].
      + rewrite <- app_assoc. exact (A2 Y x C2 E2).
      + destruct Y1 as [|y Y1]; cbn [app] in E1; [injection E1 as <- <-; left; exact Sl|injection E1 as _ E1; exact (A1 Y1 x C E1)].
    - intros e' E. destruct (B2 e' E) as (z & T & R & H). exists z. split; [exact T|]. split; [exact R|].
      intros Y x C E'. destruct (@split_at _ N2 (lap :: N1) Y x C E') as [(C2 & E2 & ->)|(Y1 & -> & E1)].
      { rewrite <- app_assoc. exact (H Y x C2 E2). }
      destruct Y1 as [|y Y1]; cbn [app] in E1; [injection E1 as <- <-; left; exact Sl|injection E1 as _ E1].
      destruct (H1 Y1 x C E1) as [K|K]; [left; exact K|right; intros a La]. apply (path_trans (K a ltac:(lia))).
      unfold Tgt in T. destruct (ewhy e') as [y9|].
      + destruct T as [Lz Iz]. assert (Lz2 : z <= p + n) by (apply Up; [right; eauto|exact Lz]).
        destruct (R a) as [->|(q & Fq & Lq & Pq)]; [lia|]. refine (path_trans (path_step _) Pq).
        assert (Be : be (blook W b) = p + n) by (rewrite Bb; reflexivity). assert (Bs : bs (blook W b) = S p) by (rewrite Bb; reflexivity).
        rewrite <- Be. apply g_lap; rewrite ?Be.
        * rewrite Bb. reflexivity.
        * exact Nl.
        * unfold within_b. rewrite Bs, Be. lia.
        * unfold enters, within_b. rewrite Bs, Be. cbn [pred]. destruct Fq as [Fq|[Fq|[-> _]]]; [right; split; [left; exact Fq|lia]|right; split; [right; exact Fq|lia]|left; reflexivity].
      + destruct T as [-> _]. exact (path_step (first_goes a F Nl Lf)). Qed.

  (** a part that makes no entry *)
  Lemma rp_still : forall K fr e g sg L p n o sg' g', ContL L -> RecordLog.grows g g' ->
    (forall e', o = Some e' -> Core K fr e' g' sg' L /\ Quietp g' L /\ Stp K fr e g sg K fr e' g' sg') ->
    RP K fr e g sg L p n ((o,sg'),g',L).
  Proof. intros K fr e g sg L p n o sg' g' C G H. constructor; cbn [fst snd]; [|assumption|assumption|exact H].
    exists []. split; [reflexivity|]. split; [apply rg_nil|apply lpn_nil]. Qed.
  Lemma pw_still : forall fr L p n sg' g', PW fr L p n ((None,sg'),g',L).
  Proof. intros. exists []. split; [reflexivity|]. constructor; [intros Y x C E; destruct Y; discriminate E|intros e' E; discriminate E]. Qed.

  (** one part and then another, the second at larger positions *)
  Lemma rp_seq : forall K fr e g sg L0 p n1 n2 e1 g1 sg1 L1 x,
    RP K fr e g sg L0 p n1 ((Some e1, sg1), g1, L1) -> PW fr L0 p n1 ((Some e1, sg1), g1, L1) -> ewhy e1 = None ->
    RP K fr e1 g1 sg1 L1 (p + n1) n2 x -> PW fr L1 (p + n1) n2 x -> p + n1 < fpos W ->
    RP K fr e g sg L0 p (n1 + n2) x /\ PW fr L0 p (n1 + n2) x.
  Proof. intros K fr e g sg L0 p n1 n2 e1 g1 sg1 L1 x [Lg1 C1 G1 O1] (N1' & E1' & W1) Ew [Lg2 C2 G2 O2] (N2' & E2' & W2) Lf. cbn [fst snd] in *.
    destruct Lg1 as (N1 & -> & R1 & P1). apply app_inv_tail in E1'. subst N1'.
    destruct Lg2 as (N2 & E2 & R2 & P2). assert (N2' = N2) by (rewrite E2 in E2'; apply app_inv_tail in E2'; congruence). subst N2'. clear E2'.
    destruct (tr_grows G2) as (l & T).
    assert (W1' : Pth p n1 fr (tr (snd (fst x))) (Some e1) N1 L0) by (rewrite T; apply pth_tr; [intros y Iy; exact (proj2 (R1 y Iy))|exact W1]).
    destruct (O1 e1 eq_refl) as (_ & _ & S1).
    assert (E12 : snd x = (N2 ++ N1) ++ L0) by (rewrite E2, app_assoc; reflexivity). split.
    - constructor.
      + exists (N2 ++ N1). split; [exact E12|]. split.
        * apply rg_app.
          -- intros y Iy. destruct (R2 y Iy) as [A B]. split; [lia|exact B].
          -- rewrite T. eapply rg_weak; [exact R1|lia|lia].
        * apply lpn_lead; [rewrite T; apply lpn_tr; [|exact P1]; intros y Iy; exact (proj2 (R1 y Iy))|exact P2|].
          intros B v C2' C1' u Dd Ev Eu. refine (pth_lead B v C2' C1' u Dd W1' Ew W2 Lf _ Ev Eu). intros y Iy. exact (proj2 (proj1 (R1 y Iy))).
      + exact C2.
      + exact (RecordLog.grows_trans G1 G2).
      + intros e' E. destruct (O2 e' E) as (A & B & S2). split; [exact A|]. split; [exact B|]. exact (stp_trans S1 S2).
    - exists (N2 ++ N1). split; [exact E12|]. exact (pth_seq W1' Ew W2 Lf). Qed.

  (** a leaf: the entry before it and the entry after it *)
  Lemma sg_note : forall g L, Quietp g L -> forall p lap fs, Sg (tr g) (mkE (length (evs g)) p lap fs (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))) L.
  Proof. intros g L Q p lap fs. pose proof (@quiet_sg g L Q p lap fs []) as H. rewrite app_nil_r in H. exact H. Qed.
  Lemma rp_pre : forall K fr e g sg L p n lap g' sg', Core K fr e g sg L -> Quietp g L -> RecordLog.grows g g' -> 1 <= n -> First p (S p) ->
    RP K fr e g sg L p n ((None,sg'),g', note g (S p) lap ((fr,e)::K) L) /\ PW fr L p n ((None,sg'),g', note g (S p) lap ((fr,e)::K) L).
  Proof. intros K fr e g sg L p n lap g' sg' C Q Gr Hn F. pose proof (core_note (S p) lap C) as C1. split.
    - constructor; cbn [fst snd]; [| |exact Gr|intros e' E; discriminate E].
      + eexists [_]. split; [reflexivity|]. split; [|apply lpn_one; intros _; apply nk_sg; destruct (tr_grows Gr) as (l & T); cbn [fst snd]; rewrite T; apply quiet_sg, Q]. intros y [<-|[]]. cbn [epos en]. split; [lia|].
        unfold tr. rewrite length_rev. exact (len_grows Gr).
      + exact (proj1 (proj2 (proj2 (proj2 C1)))).
    - eexists [_]. split; [reflexivity|]. cbn [fst snd]. destruct (tr_grows Gr) as (l & T). rewrite T.
      constructor; [|intros e' E; discriminate E]. intros Y x D E. right. destruct Y as [|y Y]; [|destruct Y; discriminate E]. injection E as <- <-. cbn [epos].
      intro a. exists (S p). split; [exact F|]. split; [lia|apply path_refl]. Qed.
  Lemma pth_two : forall p n fr t o y2 y1 L0, epos y1 = epos y2 -> (forall a, Rch p a (epos y2)) ->
    (forall e', o = Some e' -> exists z, Tgt fr e' p n z /\ (forall a, Rch0 p a z) /\ forall a, p + n <= a -> path a (epos y2) z) -> Pth p n fr t o [y2; y1] L0.
  Proof. intros p n fr t o y2 y1 L0 S R H.
    assert (Two : forall (B:ulog) x C, [y2; y1] = B ++ x :: C -> (x = y2 /\ C = [y1]) \/ (x = y1 /\ C = [])).
    { intros B x C E. destruct B as [|b [|b' B]]; cbn [app] in E.
      - injection E as <- <-. auto.
      - injection E as _ <- <-. auto.
      - injection E as _ _ E. destruct B; discriminate E. }
    constructor.
    - intros B x C E. destruct (Two B x C E) as [[-> ->]|[-> ->]]; [right; exact R|right; rewrite S; exact R].
    - intros e' E. destruct (H e' E) as (z & T & R0 & K). exists z. split; [exact T|]. split; [exact R0|].
      intros B x C E'. destruct (Two B x C E') as [[-> ->]|[-> ->]]; [right; exact K|right; rewrite S; exact K]. Qed.
  Lemma rp_leaf : forall K fr e g sg L p e1 g1 sg1, Core K fr e g sg L -> Quietp g L -> RecordLog.grows g g1 ->
    Stp K fr e g sg K fr e1 g1 sg1 -> First p (S p) -> Tgt fr e1 p 1 (S p) ->
    ((forall f o, ~ In (Ends f o (S p)) (falt W)) \/ exists l, evs g1 = rev l ++ evs g /\ Forall (fun ev => forall d s b, ev <> EMake d s b) l) ->
    let x := ((Some e1,sg1),g1, note g1 (S p) None ((fr,e1)::K) (note g (S p) None ((fr,e)::K) L)) in RP K fr e g sg L p 1 x /\ PW fr L p 1 x.
  Proof. intros K fr e g sg L p e1 g1 sg1 C Q Gr St F T Nm_. cbv zeta.
    pose proof (core_note (S p) None C) as C0. pose proof (core_stp C0 St Gr) as C1. pose proof (core_note (S p) None C1) as C2.
    destruct (tr_grows Gr) as (l & Tl).
    set (y2 := mkE (length (evs g1)) (S p) None ((fr,e1)::K) (vm g1 :: vks g1) (rslot g1 :: map (fun x => f_rslot (snd x)) (stk (bks g1)))).
    set (y1 := mkE (length (evs g)) (S p) None ((fr,e)::K) (vm g :: vks g) (rslot g :: map (fun x => f_rslot (snd x)) (stk (bks g)))).
    assert (S1 : Sg (tr g1) y1 L) by (rewrite Tl; apply quiet_sg, Q).
    split.
    - constructor; cbn [fst snd]; [| |exact Gr|].
      + exists [y2; y1]. split; [reflexivity|]. split.
        * pose proof (len_grows Gr). intros y [<-|[<-|[]]]; cbn [epos en y1 y2]; unfold tr; rewrite length_rev; lia.
        * split.
          2:{ assert (Two : forall (B:ulog) x C9, [y2; y1] = B ++ x :: C9 -> (x = y2 /\ C9 = [y1]) \/ (x = y1 /\ C9 = [])).
            { intros B x C9 E. destruct B as [|b [|b' B]]; cbn [app] in E; [injection E as <- <-; auto|injection E as _ <- <-; auto|injection E as _ _ E; destruct B; discriminate E]. }
            intros B x C9 E Dx. destruct (Two B x C9 E) as [[-> ->]|[-> ->]]; [|exact (nk_sg S1)].
            destruct Nm_ as [Nm_|(l9 & A9 & F9)]; [exfalso; destruct Dx as (_ & f & o & I); exact (Nm_ f o I)|].
            unfold Nk. cbn [app RecordLog.last_en en y1 y2]. unfold tr. rewrite A9, rev_app_distr, rev_involutive.
            rewrite <- (length_rev (evs g)), skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. rewrite Forall_forall in F9 |- *. intros ev Iev. apply F9.
            rewrite <- (firstn_skipn (length (rev l9 ++ evs g) - length (rev (evs g))) l9). apply in_or_app. left. exact Iev. }
          intros B v Cc u D E A. right. left. destruct B as [|b [|b' B]]; cbn [app] in E.
          -- injection E as E1 E2. destruct Cc as [|c Cc]; cbn [app] in E2.
             ++ injection E2 as E2 E3. subst u D. split; [exact S1|]. subst v.
                destruct A as [A|[(_ & A)|A]]; [cbn [epos y1 y2] in A; lia|exact A|exfalso; exact (A (path_refl _ _))].
             ++ destruct Cc; discriminate E2.
          -- injection E as _ _ E. destruct Cc; discriminate E.
          -- injection E as _ _ E. destruct B; discriminate E.
      + exact (proj1 (proj2 (proj2 (proj2 C2)))).
      + intros e' E. injection E as <-. split; [exact C2|]. split; [apply quiet_note|exact St].
    - exists [y2; y1]. split; [reflexivity|]. cbn [fst snd].
      assert (R : forall a, Rch p a (S p)) by (intro a; exists (S p); split; [exact F|]; split; [lia|apply path_refl]).
      apply pth_two; [reflexivity|exact (R)|]. intros e' E. injection E as <-. exists (S p). split; [exact T|]. split; [intro a; right; apply R|intros; apply path_refl]. Qed.
End LP.
End WithTable.

(** KurtTypes.v -- types with type parameters (specification 4.10), a table that represents them, and what is written for a type parameter in them.
    Whatever types are written for the parameters, what [InstanceWritten.write_ok] asks of them holds ([subst_ok], [subst_ret]): references of every
    kind, structs that hold one, several or none, a type without references and a struct without fields, at any depth.
    A type is laid out in the table so: an object of the type [t] is a cell, a struct of the one field [1], and a field of a struct is a cell of the
    type of that field; so a reference to a field and a reference to an object of its type have one referent type.  A value without references is a
    [%] that stands for the datum: a result, a parameter, or a field of such a type is one constituent, as a reference is. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule Check Wf CrossRoutes InstanceFrame InstanceWrite InstanceWritten.
Import ListNotations.

(* ====================== the types ====================== *)
(** a type without references; a reference; a struct (or another generic type of several fields) at arguments; a type parameter *)
Inductive kty := KDat | KRef (k:kd) (t:kty) | KStr (d:nat) (l:list kty) | KPar (i:nat).
Lemma kty_all : forall Q:kty -> Prop, Q KDat -> (forall k t, Q t -> Q (KRef k t)) -> (forall d l, Forall Q l -> Q (KStr d l)) -> (forall i, Q (KPar i)) -> forall t, Q t.
Proof. intros Q A B C D. fix IH 1. intros [|k t|d l|i]; [exact A|exact (B k t (IH t))| |exact (D i)]. apply C. induction l as [|x l IHl]; constructor; [exact (IH x)|exact IHl]. Qed.
(** the types [f] written for the parameters *)
Fixpoint psub (f:nat -> kty) (t:kty) : kty :=
  match t with KDat => KDat | KRef k t => KRef k (psub f t) | KStr d l => KStr d (map (psub f) l) | KPar i => f i end.
Lemma psub_psub : forall f g t, psub f (psub g t) = psub (fun i => psub f (g i)) t.
Proof. intros f g. apply kty_all; try reflexivity.
  - intros k t H. cbn [psub]. rewrite H. reflexivity.
  - intros d l H. cbn [psub]. f_equal. rewrite map_map. apply map_ext_Forall, H. Qed.
(** the arguments [l] of a generic struct written into the type of one of its fields *)
Definition at_args (l:list kty) : kty -> kty := psub (fun j => nth j l KDat).
Lemma at_sub : forall f l t, psub f (at_args l t) = at_args (map (psub f) l) t.
Proof. intros f l t. unfold at_args. rewrite psub_psub. revert t. apply kty_all; try reflexivity.
  - intros k t H. cbn [psub]. rewrite H. reflexivity.
  - intros d l0 H. cbn [psub]. f_equal. apply map_ext_Forall, H.
  - intros i. cbn [psub]. replace (psub f (nth i l KDat)) with (nth i (map (psub f) l) KDat); [reflexivity|]. change KDat with (psub f KDat) at 1. apply map_nth. Qed.

(* ====================== the table ====================== *)
Section Rep.
Context {TB:Table}.
(** the declared structs: the fields of each, with types over its own parameters *)
Variable fld : nat -> list (nat*kty).
Variables (cell : kty -> nat) (str : nat -> list kty -> nat) (pst : nat -> nat).
Variable cp : nat -> bool.   (* the copyable parameters *)
Variable d0 : nat.           (* the referent type of the [%] that stands for a datum *)
Definition lty (t:kty) : ty :=
  match t with
  | KDat => TRef KR d0 | KRef k t => TRef k (cell t) | KStr d l => TSt (str d l)
  | KPar i => TRef (if cp i then KS else KX) (pst i) end.
Definition sfields (d:nat) (l:list kty) : list (nat*ty) :=
  match fld d with [] => [(0, TRef KR d0)] | fs => map (fun ft => (fst ft, TSt (cell (at_args l (snd ft))))) fs end.
(** what a struct code of the table is *)
Inductive code := CCell (t:kty) | CStr (d:nat) (l:list kty) | CPar (i:nat).
Variable what : nat -> option code.
(** the types that the programme has: each part of one is one *)
Variable Has : kty -> Prop.
Record represents : Prop := {
  r_cell : forall t, Has t -> what (cell t) = Some (CCell t);
  r_str : forall d l, Has (KStr d l) -> what (str d l) = Some (CStr d l);
  r_pst : forall i, Has (KPar i) -> what (pst i) = Some (CPar i);
  r_par : forall s i, what s = Some (CPar i) -> Has (KPar i);
  r_code : forall s c, what s = Some c -> s = match c with CCell t => cell t | CStr d l => str d l | CPar i => pst i end;
  r_d0 : what d0 = None; r_int : what sInt = None; r_cint : forall t, cell t <> sInt; r_sint : forall d l, str d l <> sInt;
  (* the table has the fields of the types that the programme has, and no others *)
  r_have : forall s f u, tfield s f = Some u -> exists t, Has t /\ (s = cell t \/ exists d l, t = KStr d l /\ s = str d l);
  r_mcell : forall t, Has t -> members (cell t) = [(1, lty t)];
  r_mstr : forall d l, Has (KStr d l) -> members (str d l) = sfields d l;
  r_refs : forall k t, Has (KRef k t) -> Has t;
  r_parts : forall d l ft, Has (KStr d l) -> In ft (fld d) -> Has (at_args l (snd ft));
  r_elem : forall d, NoDup (map fst (fld d)) /\ (forall ft, In ft (fld d) -> is_elf (fst ft) = true -> fst ft = fE);
  r_static : forall k p t, walk_path (stat_ty k) p = Some t -> match t with TInt => True | TSt s => what s = None | TRef _ s => what s = None end }.
Hypothesis RP : represents.

(* ---------- members and fields ---------- *)
Lemma member_field : forall s f u, In (f,u) (members s) -> tfield s f = Some u.
Proof. intros s f u I. unfold members, members_of in I. apply in_flat_map in I as (g & _ & I). destruct (tfield s g) as [w|] eqn:E; [|destruct I]. destruct I as [I|[]]. injection I as <- <-. exact E. Qed.
Lemma field_member : forall s f u, tfield s f = Some u -> In ((if is_elf f then fE else f), u) (members s).
Proof. intros s f u E. pose proof (t_names s f E) as N. unfold members, members_of. apply in_flat_map. eexists. split; [exact N|].
  destruct (is_elf f) eqn:L; [rewrite <- (t_elem s f L), E|rewrite E]; left; reflexivity. Qed.

Section Sub.
(** the types written for the parameters; the programme has the types that come of it *)
Variable f : nat -> kty.
Hypothesis Closed : forall t, Has t -> Has (psub f t).
(** a copyable parameter is given a type without an exclusive reference *)
Definition no_excl (t:kty) : Prop := forall q u, In (q,u) (leaves (lty t)) -> excl_ty (Some u) = false.
Hypothesis Copy : forall i, Has (KPar i) -> cp i = true -> no_excl (f i).

Definition sub_code (s:nat) : nat := match what s with Some (CCell t) => cell (psub f t) | Some (CStr d l) => str d (map (psub f) l) | _ => s end.
Definition sub_arg (s:nat) : option targ := match what s with Some (CPar i) => Some (ARefs (leaves (lty (f i)))) | _ => None end.
Definition sub_ty (s:nat) : ty := match what s with Some (CPar i) => lty (f i) | _ => TInt end.
Definition sub_cp (s:nat) : bool := match what s with Some (CPar i) => cp i | _ => false end.
Variables (enc:nat -> nat -> nat) (mv ix:nat -> nat) (fn_:nat -> nat) (cm:nat -> nat -> nat) (lw sw:Syntax.place -> bool).
Hypothesis enc_mv : forall v i, mv (enc v i) = v.
Hypothesis enc_ix : forall v i, ix (enc v i) = i.
Hypothesis enc_st : forall v i, isstatn (enc v i) = false.
Definition sub_targs : targs := mkTA sub_arg sub_ty sub_cp sub_code enc mv ix fn_ cm lw sw.
Abbreviation TAU := (tau sub_targs).

Lemma lty_sub : forall t, Has t -> TAU (lty t) = lty (psub f t).
Proof. intros [|k t|d l|i] H; cbn [lty tau psub sub_targs i_arg i_ty tau1 i_sig].
  - unfold sub_arg, sub_code. rewrite (r_d0 RP). reflexivity.
  - unfold sub_arg, sub_code. rewrite (r_cell RP _ (r_refs RP _ _ H)). reflexivity.
  - unfold sub_code. rewrite (r_str RP _ _ H). reflexivity.
  - unfold sub_arg, sub_ty. rewrite (r_pst RP _ H). reflexivity. Qed.
Lemma sfields_sub : forall d l, Has (KStr d l) -> map (fun gu => (fst gu, TAU (snd gu))) (sfields d l) = sfields d (map (psub f) l).
Proof. intros d l H. unfold sfields. destruct (fld d) as [|x fs] eqn:E; [cbn; unfold sub_arg, sub_code; rewrite (r_d0 RP); reflexivity|]. rewrite <- E. rewrite map_map. apply map_ext_in. intros [g t] I. cbn [fst snd tau tau1 sub_targs i_sig].
  unfold sub_code. rewrite (r_cell RP (at_args l t) (r_parts RP d l (g,t) H I)). rewrite at_sub. reflexivity. Qed.
Lemma members_sub : forall s, (exists g u, tfield s g = Some u) -> members (sub_code s) = map (fun gu => (fst gu, TAU (snd gu))) (members s).
Proof. intros s (g & u & E). destruct (r_have RP _ _ _ E) as (t & Ht & [->|(d & l & -> & ->)]).
  - unfold sub_code. rewrite (r_cell RP _ Ht), (r_mcell RP _ Ht), (r_mcell RP _ (Closed _ Ht)). cbn [map fst snd]. rewrite (lty_sub _ Ht). reflexivity.
  - unfold sub_code. rewrite (r_str RP _ _ Ht), (r_mstr RP _ _ Ht), (r_mstr RP d (map (psub f) l) (Closed _ Ht)). symmetry. apply (sfields_sub _ _ Ht). Qed.

(* ---------- the leaves ---------- *)
Lemma flat_map_ext_in : forall (A B:Type) (g h:A -> list B) l, (forall a, In a l -> g a = h a) -> flat_map g l = flat_map h l.
Proof. intros A B g h l. induction l as [|a l IH]; intro H; [reflexivity|]. cbn [flat_map]. rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]. intros b I. apply H. right. exact I. Qed.
Lemma leaves_fuel_any : forall n m s, trank s < n -> trank s < m -> leaves_n n (TSt s) = leaves_n m (TSt s).
Proof. induction n as [|n IH]; intros m s A B; [lia|]. destruct m as [|m]; [lia|]. unfold leaves_n. cbn [leaves_g]. apply flat_map_ext_in. intros [g u] I. cbn [fst snd]. f_equal.
  destruct u as [|c|k c]; [destruct n, m; reflexivity| |destruct n, m; reflexivity]. pose proof (t_nest s g (member_field _ _ _ I)). apply IH; lia. Qed.
Lemma leaves_struct : forall s, leaves (TSt s) = flat_map (fun gu => map (fun qt => (fst gu :: fst qt, snd qt)) (leaves (snd gu))) (members s).
Proof. intro s. unfold leaves, leaves_fuel. unfold leaves_n at 1. unfold leaves_fuel_g at 1. cbn [leaves_g]. apply flat_map_ext_in. intros [g u] I. cbn [fst snd]. f_equal.
  destruct u as [|c|k c]; [reflexivity| |reflexivity]. pose proof (t_nest s g (member_field _ _ _ I)). exact (leaves_fuel_any (S (trank s)) (S (S (trank c))) c ltac:(lia) ltac:(lia)). Qed.
Lemma leaves_walk : forall r u, (match u with TSt s => trank s < r | _ => True end) -> forall q t, In (q,t) (leaves u) -> walk_path u q = Some t /\ (match t with TSt _ => False | _ => True end).
Proof. induction r as [|r IH]; intros u L q t I; destruct u as [|s|k s]; try lia; try (destruct I as [I|[]]; injection I as <- <-; split; [reflexivity|exact Logic.I]).
  rewrite leaves_struct in I. apply in_flat_map in I as ([g w] & Ig & I). apply in_map_iff in I as ([q' t'] & E & I). cbn [fst snd] in *. injection E as <- <-. pose proof (member_field _ _ _ Ig) as Eg.
  cbn [walk_path]. unfold field_ty. rewrite Eg. apply IH; [|exact I]. destruct w as [|c|k c]; try exact Logic.I. pose proof (t_nest s g Eg). lia. Qed.
Definition kind_ty (u:ty) : Prop := match u with TInt => False | _ => True end.
Lemma lty_kind : forall t, kind_ty (lty t). Proof. intros [| | |]; exact Logic.I. Qed.
Lemma member_kind : forall s g u, In (g,u) (members s) -> kind_ty u.
Proof. intros s g u I. pose proof (member_field _ _ _ I) as E. destruct (r_have RP _ _ _ E) as (t & Ht & [->|(d & l & -> & ->)]).
  - rewrite (r_mcell RP _ Ht) in I. destruct I as [I|[]]. injection I as _ <-. apply lty_kind.
  - rewrite (r_mstr RP _ _ Ht) in I. unfold sfields in I. destruct (fld d); [destruct I as [I|[]]; injection I as _ <-; exact Logic.I|]. apply in_map_iff in I as (x & I & _). injection I as _ <-. exact Logic.I. Qed.
Lemma leaves_refs : forall r u, kind_ty u -> (match u with TSt s => trank s < r | _ => True end) -> forall q t, In (q,t) (leaves u) -> is_ref0 t = true.
Proof. induction r as [|r IH]; intros u K L q t I; destruct u as [|s|k s]; try destruct K; try lia; try (destruct I as [I|[]]; injection I as <- <-; reflexivity).
  rewrite leaves_struct in I. apply in_flat_map in I as ([g w] & Ig & I). apply in_map_iff in I as ([q' t'] & E & I). cbn [fst snd] in *. injection E as <- <-.
  apply (IH w (member_kind _ _ _ Ig)) with (q := q'); [|exact I]. destruct w as [|c|k c]; try exact Logic.I. pose proof (t_nest s g (member_field _ _ _ Ig)). lia. Qed.
(** every type that the programme has holds a constituent *)
Lemma has_leaf : forall r t, Has t -> (match lty t with TSt s => trank s < r | _ => True end) -> leaves (lty t) <> [].
Proof. induction r as [|r IH]; intros t H L; destruct t as [|k t|d l|i]; try discriminate; cbn [lty] in *; [lia|].
  rewrite leaves_struct, (r_mstr RP _ _ H). unfold sfields. destruct (fld d) as [|[g ft] fs] eqn:E; [discriminate|]. cbn [map flat_map fst snd].
  assert (Hf : Has (at_args l ft)) by (apply (r_parts RP d l (g,ft) H); rewrite E; left; reflexivity).
  assert (Ig : In (g, TSt (cell (at_args l ft))) (members (str d l))) by (rewrite (r_mstr RP _ _ H); unfold sfields; rewrite E; left; reflexivity).
  pose proof (t_nest _ _ (member_field _ _ _ Ig)) as R1. rewrite leaves_struct, (r_mcell RP _ Hf). cbn [flat_map fst snd]. rewrite app_nil_r.
  assert (N : leaves (lty (at_args l ft)) <> []).
  { apply IH; [exact Hf|]. destruct (lty (at_args l ft)) as [|c|k c] eqn:Ec; try exact Logic.I.
    assert (Ic : In (1, TSt c) (members (cell (at_args l ft)))) by (rewrite (r_mcell RP _ Hf), Ec; left; reflexivity). pose proof (t_nest _ _ (member_field _ _ _ Ic)). lia. }
  destruct (leaves (lty (at_args l ft))); [congruence|discriminate]. Qed.
Definition types_of (u:ty) : list ty := map snd (leaves u).
Lemma types_struct : forall s, types_of (TSt s) = flat_map (fun gu => types_of (snd gu)) (members s).
Proof. intro s. unfold types_of. rewrite leaves_struct, map_flat. apply flat_map_ext. intros [g u]. rewrite map_map. reflexivity. Qed.
(** the constituents of a type with the arguments written in: those of each constituent, in order *)
Lemma types_sub : forall r u, (match u with TSt s => trank s < r | _ => True end) -> (match u with TSt s => exists g w, tfield s g = Some w | _ => True end) -> types_of (TAU u) = flat_map (fun t => types_of (TAU t)) (types_of u).
Proof. induction r as [|r IH]; intros u L P; destruct u as [|s|k s]; try lia; try (cbn [types_of leaves map flat_map]; change (types_of TInt) with [TInt]; cbn [flat_map]; rewrite app_nil_r; reflexivity);
    try (change (types_of (TRef k s)) with [TRef k s]; cbn [flat_map]; rewrite app_nil_r; reflexivity).
  - change (TAU (TSt s)) with (TSt (sub_code s)). rewrite !types_struct, (members_sub s P), InstanceWrite.flat_map_map, flat_map_flat. apply flat_map_ext_in. intros [g w] Ig. cbn [fst snd].
    pose proof (member_field _ _ _ Ig) as Eg. apply IH.
    + destruct w as [|c|k c]; try exact Logic.I. pose proof (t_nest s g Eg). lia.
    + destruct w as [|c|k c]; try exact Logic.I. destruct (r_have RP _ _ _ Eg) as (t & Ht & [->|(d & l & -> & ->)]).
      * rewrite (r_mcell RP _ Ht) in Ig. destruct Ig as [Ig|[]]. injection Ig as <- Ec. destruct t as [| |d l|]; try discriminate Ec. injection Ec as <-.
        assert (Q : exists x, In x (members (str d l))) by (rewrite (r_mstr RP _ _ Ht); unfold sfields; destruct (fld d) as [|y fs]; eexists; left; reflexivity).
        destruct Q as ([h x] & Q). exists h, x. exact (member_field _ _ _ Q).
      * rewrite (r_mstr RP _ _ Ht) in Ig. unfold sfields in Ig. destruct (fld d) as [|y fs] eqn:Ed; [destruct Ig as [Ig|[]]; discriminate Ig|]. rewrite <- Ed in Ig. apply in_map_iff in Ig as (ft & Ec & Ift). injection Ec as <- <-.
        exists 1, (lty (at_args l (snd ft))). apply member_field. rewrite (r_mcell RP _ (r_parts RP _ _ _ Ht Ift)). left. reflexivity. Qed.

(* ====================== what is asked of the type arguments ====================== *)
Theorem subst_ok : targs_ok sub_targs.
Proof. constructor; cbn [sub_targs i_arg i_ty i_cp i_sig i_enc i_mv i_ix].
  - intros s l H. unfold sub_arg in H. unfold sub_ty, sub_cp. destruct (what s) as [[t|d l0|i]|] eqn:W; try discriminate H. pose proof (r_par RP _ _ W) as Hp. injection H as <-. split; [|split].
    + apply (has_leaf (S (match lty (f i) with TSt c => trank c | _ => 0 end))); [exact (Closed _ Hp)|]. destruct (lty (f i)); try exact Logic.I. lia.
    + intros q t I. split; [|intro C; exact (Copy i Hp C q t I)]. refine (proj1 (leaves_walk (S (match lty (f i) with TSt c => trank c | _ => 0 end)) _ _ q t I)). destruct (lty (f i)); try exact Logic.I. lia.
    + intros q t I. apply (leaves_refs (S (match lty (f i) with TSt c => trank c | _ => 0 end)) (lty (f i)) (lty_kind (f i))) with (q := q); [|exact I]. destruct (lty (f i)); try exact Logic.I. lia.
  - intros s c H. unfold sub_arg in H. destruct (what s) as [[| |]|]; discriminate H.
  - intros s g u E. pose proof (field_member _ _ _ E) as I. apply (in_map (fun gu => (fst gu, TAU (snd gu)))) in I. rewrite <- members_sub in I by eauto. cbn [fst snd] in I. apply member_field in I.
    destruct (is_elf g) eqn:L; [rewrite (t_elem _ g L)|]; exact I.
  - intro s. unfold sub_code. split.
    + destruct (what s) as [c|] eqn:W; [|auto]. destruct c as [t|d l|i]; [| |auto]; intro H; exfalso; [exact (r_cint RP _ H)|exact (r_sint RP _ _ H)].
    + intros ->. rewrite (r_int RP). reflexivity.
  - intros k p t W. pose proof (r_static RP k p t W) as Z. destruct t as [|s|k0 s]; [split; reflexivity| |].
    + split; [reflexivity|]. cbn [tau tau1 sub_targs i_sig]. unfold sub_code. rewrite Z. reflexivity.
    + unfold isp, par. cbn [tau tau1 sub_targs i_sig i_arg]. unfold sub_arg, sub_code. rewrite Z. split; reflexivity.
  - exact enc_mv.
  - exact enc_ix.
  - exact enc_st. Qed.

Lemma filter_refs : forall l:list (list nat*ty), (forall q t, In (q,t) l -> is_ref0 t = true) -> filter (fun x => is_ref0 (snd x)) l = l.
Proof. induction l as [|[q t] l IH]; intro H; [reflexivity|]. cbn [filter snd]. rewrite (H q t (or_introl eq_refl)). f_equal. apply IH. intros q0 t0 I. apply (H q0). right. exact I. Qed.
Lemma res_types : forall t, Has t -> res_tys (lty t) = types_of (lty t).
Proof. intros t H. unfold res_tys. destruct (lty t) as [|s|k s] eqn:E; try reflexivity. unfold refl_tys. rewrite filter_refs.
  - unfold types_of. pose proof (has_leaf (S (trank s)) t H) as N. rewrite E in N. specialize (N (Nat.lt_succ_diag_r _)). destruct (leaves (TSt s)); [congruence|reflexivity].
  - intros q u I. apply (leaves_refs (S (trank s)) (TSt s) Logic.I) with (q := q); [lia|exact I]. Qed.
Lemma fcs_types : forall u, is_ref0 u = true -> map snd (fcs sub_targs u) = types_of (TAU u).
Proof. intros [|s|k s] H; try discriminate H. unfold fcs. cbn [par tau sub_targs i_arg i_ty tau1 i_sig]. unfold sub_arg, sub_ty. destruct (what s) as [[t|d l|i]|]; reflexivity. Qed.
(** the result: nothing is asked of its type *)
Theorem subst_ret : forall g:fn, (match ret g with Some u => exists t, Has t /\ u = lty t | None => True end) -> ret_written sub_targs g.
Proof. intros g R. unfold ret_written. destruct (ret g) as [u|]; [|reflexivity]. destruct R as (t & Ht & ->). cbn [option_map ret_tys]. rewrite (lty_sub _ Ht), (res_types _ (Closed _ Ht)), (res_types _ Ht), <- (lty_sub _ Ht).
  rewrite (types_sub (S (match lty t with TSt c => trank c | _ => 0 end))).
  - apply flat_map_ext_in. intros u I. symmetry. apply fcs_types. unfold types_of in I. apply in_map_iff in I as ([q u'] & <- & I).
    apply (leaves_refs (S (match lty t with TSt c => trank c | _ => 0 end)) _ (lty_kind t)) with (q := q); [|exact I]. destruct (lty t); try exact Logic.I. lia.
  - destruct (lty t); try exact Logic.I. lia.
  - destruct t as [| |d l|]; try exact Logic.I. cbn [lty]. assert (Q : exists x, In x (members (str d l))) by (rewrite (r_mstr RP _ _ Ht); unfold sfields; destruct (fld d) as [|y fs]; eexists; left; reflexivity).
    destruct Q as ([h x] & Q). exists h, x. exact (member_field _ _ _ Q). Qed.
(** ... and as the types of variables *)
Lemma vcs_types : forall u, is_ref0 u = true -> vcs sub_targs u = types_of (TAU u).
Proof. intros u H. rewrite <- fcs_types by exact H. unfold vcs, fcs. destruct (par sub_targs u) as [[l|c]|] eqn:E; [reflexivity| |destruct u; try discriminate H; unfold par in E; cbn [sub_targs i_arg] in E; unfold tau; cbn [sub_targs i_arg]; rewrite E; reflexivity].
  exfalso. destruct u as [|s|k s]; try discriminate H. cbn [par sub_targs i_arg] in E. unfold sub_arg in E. destruct (what s) as [[| |]|]; discriminate E. Qed.
Lemma type_refs : forall t u, In u (types_of (lty t)) -> is_ref0 u = true.
Proof. intros t u I. unfold types_of in I. apply in_map_iff in I as ([q u'] & <- & I). apply (leaves_refs (S (match lty t with TSt c => trank c | _ => 0 end)) (lty t) (lty_kind t)) with (q := q); [|exact I]. destruct (lty t); try exact Logic.I. lia. Qed.
Lemma vcs_sub : forall t, Has t -> flat_map (vcs sub_targs) (types_of (lty t)) = types_of (lty (psub f t)).
Proof. intros t Ht. rewrite <- (lty_sub _ Ht), (types_sub (S (match lty t with TSt c => trank c | _ => 0 end))).
  - apply flat_map_ext_in. intros u I. apply vcs_types, (type_refs t u I).
  - destruct (lty t); try exact Logic.I. lia.
  - destruct t as [| |d l|]; try exact Logic.I. cbn [lty]. assert (Q : exists x, In x (members (str d l))) by (rewrite (r_mstr RP _ _ Ht); unfold sfields; destruct (fld d) as [|y fs]; eexists; left; reflexivity).
    destruct Q as ([h x] & Q). exists h, x. exact (member_field _ _ _ Q). Qed.
End Sub.
End Rep.

(* ====================== a heading with the arguments written in ====================== *)
Section Head.
Context {TB:Table}.
Variable N : targs.
(** the parameters of [h'] against those of [h] that they are constituents of, in order *)
Definition owners (h h':fn) : list (nat*nat) := combine (map fst (params h')) (flat_map (fun xu => repeat (fst xu) (length (vcs N (snd xu)))) (params h)).
Definition owner_of (h h':fn) (x:nat) : nat := match alook_ (owners h h') x with Some y => y | None => 0 end.
Lemma alook_in : forall (l:list (nat*nat)) a x, NoDup (map fst l) -> In (a,x) l -> alook_ l a = Some x.
Proof. intros l a x. unfold alook_. induction l as [|[b y] l IH]; intros D I; [destruct I|]. cbn [map fst] in D. apply NoDup_cons_iff in D as [D1 D2]. cbn [find fst]. destruct (Nat.eqb_spec b a) as [->|Ne].
  - destruct I as [I|I]; [injection I as ->; reflexivity|]. exfalso. apply D1. exact (in_map fst _ _ I).
  - destruct I as [I|I]; [injection I as -> _; congruence|]. exact (IH D2 I). Qed.
Lemma combine_split : forall (A B:Type) (a c:list A) (b d:list B), length a = length b -> combine (a ++ c) (b ++ d) = combine a b ++ combine c d.
Proof. induction a as [|x a IH]; intros c [|y b] d L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. injection L as L. exact L. Qed.
Lemma regroup : forall (B:list (nat*list ty)) (L:list (nat*ty)), NoDup (map fst B) -> map snd L = flat_map snd B ->
  let Z := combine (map fst L) (flat_map (fun b => repeat (fst b) (length (snd b))) B) in let cn := fun x j => nth j (map fst (filter (fun z => Nat.eqb (snd z) x) Z)) 0 in
  L = flat_map (fun b => map (fun j => (cn (fst b) j, nth j (snd b) TInt)) (seq 0 (length (snd b)))) B /\ (forall b j, In b B -> j < length (snd b) -> In (cn (fst b) j, fst b) Z).
Proof.
  induction B as [|[x ts] B IH]; intros L D E; cbn zeta; [destruct L; [|discriminate E]; split; [reflexivity|intros b j []]|].
  cbn [map fst snd flat_map] in *. apply NoDup_cons_iff in D as [D1 D2].
  assert (Sp : L = firstn (length ts) L ++ skipn (length ts) L) by (symmetry; apply firstn_skipn). set (L1 := firstn (length ts) L) in *. set (L2 := skipn (length ts) L) in *.
  assert (Ln : length L1 = length ts). { unfold L1. rewrite length_firstn. apply (f_equal (@length _)) in E. rewrite length_map, length_app in E. lia. }
  rewrite Sp, map_app in E. assert (E1 : map snd L1 = ts /\ map snd L2 = flat_map snd B).
  { assert (X : forall (A:Type) (a b c d:list A), length a = length b -> a ++ c = b ++ d -> a = b /\ c = d).
    { induction a as [|y a IHa]; intros [|z b] c d Q R; try discriminate Q; [auto|]. injection R as -> R. injection Q as Q. destruct (IHa b c d Q R) as [-> ->]. auto. }
    apply X; [rewrite length_map; exact Ln|exact E]. }
  destruct E1 as [E1 E2]. destruct (IH L2 D2 E2) as [F1 F2]. cbn zeta in F1, F2.
  set (R := flat_map (fun b => repeat (fst b) (length (snd b))) B) in *.
  assert (Zs : combine (map fst L) (repeat x (length ts) ++ R) = combine (map fst L1) (repeat x (length ts)) ++ combine (map fst L2) R).
  { rewrite Sp, map_app. apply combine_split. rewrite length_map, repeat_length. exact Ln. }
  rewrite Zs. set (Z1 := combine (map fst L1) (repeat x (length ts))) in *. set (Z2 := combine (map fst L2) R) in *.
  assert (T1 : forall z, In z Z1 -> snd z = x) by (intros [a b] I; apply in_combine_r in I; exact (repeat_spec _ _ _ I)).
  assert (T2 : forall z, In z Z2 -> In (snd z) (map fst B)) by (intros [a b] I; apply in_combine_r in I; unfold R in I; apply in_flat_map in I as (bb & Ib & I); apply repeat_spec in I; cbn [snd]; rewrite I; apply in_map; exact Ib).
  assert (Ff : forall l y, (forall z, In z l -> snd z = y) -> filter (fun z:nat*nat => Nat.eqb (snd z) y) l = l).
  { induction l as [|z l IHl]; intros y H; [reflexivity|]. cbn [filter]. rewrite (H z (or_introl eq_refl)), Nat.eqb_refl. f_equal. apply IHl. intros; apply H; right; assumption. }
  assert (Fn : forall l y, (forall z, In z l -> snd z <> y) -> filter (fun z:nat*nat => Nat.eqb (snd z) y) l = []).
  { induction l as [|z l IHl]; intros y H; [reflexivity|]. cbn [filter]. destruct (Nat.eqb_spec (snd z) y) as [Q|_]; [exfalso; exact (H z (or_introl eq_refl) Q)|]. apply IHl. intros; apply H; right; assumption. }
  assert (N1 : map fst (filter (fun z => Nat.eqb (snd z) x) (Z1 ++ Z2)) = map fst L1).
  { rewrite filter_app, (Ff Z1 x T1), (Fn Z2 x), app_nil_r by (intros z I Q; apply D1; rewrite <- Q; exact (T2 z I)). unfold Z1. clear - Ln. revert Ln. generalize (length ts). induction L1 as [|[a u] l IHl]; intros n Q; [destruct n; [reflexivity|discriminate Q]|]. destruct n; [discriminate Q|]. injection Q as Q. cbn. f_equal. exact (IHl n Q). }
  assert (N2 : forall b, In b B -> filter (fun z => Nat.eqb (snd z) (fst b)) (Z1 ++ Z2) = filter (fun z => Nat.eqb (snd z) (fst b)) Z2).
  { intros b Ib. rewrite filter_app, (Fn Z1 (fst b)); [reflexivity|]. intros z I Q. rewrite (T1 z I) in Q. apply D1. rewrite Q. apply in_map, Ib. }
  split.
  - rewrite Sp at 1. f_equal.
    + rewrite N1. clear - Ln E1. clearbody L1. subst ts. rewrite length_map. clear Ln.
      assert (G : forall l:list (nat*ty), l = map (fun j => (nth j (map fst l) 0, nth j (map snd l) TInt)) (seq 0 (length l))).
      { induction l as [|[a u] l IHl]; [reflexivity|]. cbn [length seq map fst snd nth]. f_equal. rewrite <- seq_shift, map_map. exact IHl. }
      exact (G L1).
    + rewrite F1 at 1. apply flat_map_ext_in. intros b Ib. apply map_ext_in. intros j _. rewrite (N2 b Ib). reflexivity.
  - intros b j [<-|Ib] Lj.
    + cbn [fst snd] in *. rewrite N1. apply in_app_iff. left. unfold Z1. apply in_combine_nth. exists j. split; [|rewrite nth_error_repeat; [reflexivity|exact Lj]]. apply nth_error_nth'. rewrite length_map, Ln. exact Lj.
    + rewrite (N2 b Ib). apply in_app_iff. right. exact (F2 b j Ib Lj). Qed.
(** two headings correspond where the types of their parameters do; the routes are compared by [owner_of] *)
Theorem head_types : forall (P Q:prog) c h h', find_fn P c = Some h -> find_fn Q (i_fn N c) = Some h' -> (forall x, i_cm N c x = owner_of h h' x) ->
  NoDup (map fst (params h)) -> NoDup (map fst (params h')) -> map snd (params h') = flat_map (vcs N) (map snd (params h)) ->
  (forall a b, In (a,b) (s12_routes h') -> In (ksl (owner_of h h') a, ksl (owner_of h h') b) (s12_routes h)) -> further_ret (s12_routes h') = further_ret (s12_routes h) -> head_ok N P Q c.
Proof. intros P Q c h h' E E' Cm D D' Ty Rt Fu h0 E0. rewrite E in E0. injection E0 as <-. set (B := map (fun xu => (fst xu, vcs N (snd xu))) (params h)).
  assert (Db : NoDup (map fst B)) by (unfold B; rewrite map_map; exact D).
  assert (Tb : map snd (params h') = flat_map snd B) by (rewrite Ty; unfold B; rewrite !InstanceWrite.flat_map_map; reflexivity).
  destruct (regroup B (params h') Db Tb) as [R1 R2]. cbn zeta in R1, R2.
  assert (Zo : combine (map fst (params h')) (flat_map (fun b => repeat (fst b) (length (snd b))) B) = owners h h') by (unfold owners, B; rewrite InstanceWrite.flat_map_map; reflexivity).
  rewrite Zo in R1, R2. eexists. exists (fun x j => nth j (map fst (filter (fun z => Nat.eqb (snd z) x) (owners h h'))) 0).
  split; [exact E'|]. split; [rewrite R1 at 1; unfold B; rewrite InstanceWrite.flat_map_map; reflexivity|]. split; [|split; [|exact Fu]].
  - intros p t i I L. rewrite Cm. unfold owner_of. rewrite (alook_in _ _ p); [reflexivity| |].
    + unfold owners. assert (Sub : forall (a b:list nat), NoDup a -> NoDup (map fst (combine a b))).
      { induction a as [|y a IHa]; intros b H; [constructor|]. destruct b as [|z b]; [constructor|]. apply NoDup_cons_iff in H as [H1 H2]. cbn. constructor; [|exact (IHa b H2)]. intro J. apply H1. apply in_map_iff in J as ([u v] & <- & J). exact (in_combine_l _ _ _ _ J). }
      apply Sub, D'.
    + refine (R2 (p, vcs N t) i _ L). unfold B. apply in_map_iff. exists (p,t). auto.
  - intros a b I. specialize (Rt a b I). assert (K : forall s, ksl (i_cm N c) s = ksl (owner_of h h') s) by (intros [q l|l|]; cbn; rewrite ?Cm; reflexivity). rewrite !K. exact Rt. Qed.
End Head.

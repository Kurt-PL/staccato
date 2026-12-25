(** TypeReach.v -- the leaves of a struct type list every reference that a path of fields reaches: a by-value nested struct has a lower rank. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Lower Rule Wf.
Import ListNotations.
Section WithTable.
Context {TB:Table}.

(** a nested struct lies below *)
Lemma field_nest : forall s f c, field_ty s f = Some (TSt c) -> trank c < trank s.
Proof. exact t_nest. Qed.

(** the field that stands for [f] in the leaves: the one entry [fE] for every element *)
Definition norm (f:nat) : nat := if is_elf f then fE else f.
Lemma field_norm : forall s f, field_ty s (norm f) = field_ty s f.
Proof. intros s f. unfold norm. destruct (is_elf f) eqn:E; [|reflexivity]. unfold field_ty. symmetry. exact (t_elem s f E). Qed.
Lemma in_members : forall s f t, field_ty s f = Some t -> In (norm f, t) (members s).
Proof. intros s f t H. unfold members, members_of. apply in_flat_map. exists (norm f). split; [exact (t_names _ _ H)|].
  pose proof (field_norm s f) as Q. unfold field_ty in Q, H. rewrite Q, H. left. reflexivity. Qed.

Lemma walk_ref_end : forall k c r t, walk_path (TRef k c) r = Some t -> r = [] /\ t = TRef k c.
Proof. intros k c [|f r] t H; cbn in H; [injection H as <-; auto|discriminate]. Qed.
(** the leaves list every path to a reference (up to the choice of the elements) *)
Lemma leaves_complete : forall p s k c n, walk_path (TSt s) p = Some (TRef k c) -> trank s < n -> In (map norm p, TRef k c) (leaves_n n (TSt s)).
Proof.
  induction p as [|f r IH]; intros s k c n H L; [discriminate H|]. cbn [walk_path] in H. destruct (field_ty s f) as [t|] eqn:E; [|discriminate].
  destruct n as [|n]; [lia|]. unfold leaves_n. cbn [leaves_g map]. apply in_flat_map. exists (norm f, t). split; [exact (in_members _ _ _ E)|].
  apply in_map_iff. exists (map norm r, TRef k c). split; [reflexivity|]. cbn [snd].
  destruct t as [|c0|k0 c0].
  - destruct r; discriminate H.
  - apply IH; [exact H|]. pose proof (field_nest _ _ _ E). lia.
  - destruct (walk_ref_end _ _ _ _ H) as [-> Q]. injection Q as -> ->. destruct n; left; reflexivity. Qed.
Lemma excl_reach : forall s p x c, walk_path (TSt s) p = Some (TRef x c) -> kx x = true -> excl_struct s = true.
Proof. intros s p x c H Kx. unfold excl_struct, excl_g. apply existsb_exists. exists (map norm p, TRef x c). split; [|exact Kx].
  apply (leaves_complete p s x c); [exact H|]. unfold leaves_fuel_g. lia. Qed.
End WithTable.

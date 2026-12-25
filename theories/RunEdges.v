(** RunEdges.v -- the edges that the steps of a run ask for, calls unfolded [dep] deep, with the frame and call numbers that the run uses
    ([TokenGhost.nframes], [TokenGhost.ncalls]; [WalkCounters.v]: they are those of the facts).  [fr], [R]: the frame that runs and the node of
    its result; [I], [rt]: its typing and result type; [base]: the frames opened before the statement; [cn]: the number of the next call. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Staccato Require Import Syntax Rule OriginGhost OriginInvSteps.
From Staccato Require TokenGhost.
Import ListNotations.
Set Implicit Arguments.
Section WithTable.
Context {TB:Table}.

(** a call: each argument goes to its holder [HArg fr cn p] and from there into the parameter of the frame [fr'] *)
Definition argE (fr cn fr':nat) (pa:list (nat*ty*nat)) : list edge :=
  flat_map (fun pa => let p := fst (fst pa) in
              if carries (Some (snd (fst pa)))
              then s3_copy (view (V (HVar fr (snd pa)) 0)) (view (V (HArg fr cn p) 0)) ++ s3_copy (view (V (HArg fr cn p) 0)) (view (V (HVar fr' p) 0))
              else []) pa.
(** [Rule.call_s]: the result goes on by the type of the variable that takes it (a [%] variable holds nothing) *)
Definition resE (I:tinfo) (fr cn:nat) (dsts:list nat) (rt:option ty) : list edge :=
  match rt with
  | Some _ => flat_map (fun vv => if carries (tlookup (vars I) vv) then s3_copy (view (V (HRes fr cn) 0)) (view (V (HVar fr vv) 0)) else []) dsts
  | None => [] end.

Fixpoint needsT (P:prog) (dep:nat) : nat -> node -> tinfo -> option ty -> nat -> nat -> stmt -> list edge :=
  fix st_ (fr:nat) (R:node) (I:tinfo) (rt:option ty) (base cn:nat) (x:stmt) {struct x} : list edge :=
    let go := fix go (l:list stmt) (base cn:nat) {struct l} : list edge :=
      match l with [] => [] | y::r => st_ fr R I rt base cn y ++ go r (base + TokenGhost.nframes P dep y) (cn + TokenGhost.ncalls P y) end in
    let tf := fix tf (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.nframes P dep y + tf r end in
    let tc := fix tc (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.ncalls P y + tc r end in
    match x with
    | SIf a b => go a base cn ++ go b (base + tf a) (cn + tc a)
    | SLoop b | SBlk b | SLab _ b => go b base cn
    | SCall v g args =>
        match find_fn P g, dep with
        | Some h, S d =>
            let goc := (fix goc (l:list stmt) (base cn:nat) {struct l} : list edge :=
              match l with [] => []
              | y::r => needsT P d (S base) (V (HRes fr cn) 0) (infer P h) (ret h) base cn y ++ goc r base cn end) in
            argE fr cn (S base) (combine (params h) args)
            ++ (fix goc (l:list stmt) (b c:nat) {struct l} : list edge :=
                  match l with [] => []
                  | y::r => needsT P d (S base) (V (HRes fr cn) 0) (infer P h) (ret h) b c y ++ goc r (b + TokenGhost.nframes P d y) (c + TokenGhost.ncalls P y) end)
               (body h) (S base) 1
            ++ resE I fr cn v (ret h)
        | _, _ => [] end
    | SDecl _ _ => []
    | _ => needsO fr R I rt x
    end.

(** the edges of a list of statements *)
Definition needsL (P:prog) (dep fr:nat) (R:node) (I:tinfo) (rt:option ty) :=
  fix go (l:list stmt) (base cn:nat) {struct l} : list edge :=
    match l with [] => [] | y::r => needsT P dep fr R I rt base cn y ++ go r (base + TokenGhost.nframes P dep y) (cn + TokenGhost.ncalls P y) end.

Lemma needsT_if : forall P d fr R I rt base cn a b,
  needsT P d fr R I rt base cn (SIf a b) = needsL P d fr R I rt a base cn ++ needsL P d fr R I rt b
     (base + (fix tf (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.nframes P d y + tf r end) a)
     (cn + (fix tc (l:list stmt) : nat := match l with [] => 0 | y::r => TokenGhost.ncalls P y + tc r end) a).
Proof. intros. destruct d; reflexivity. Qed.
Lemma needsT_loop : forall P d fr R I rt base cn b, needsT P d fr R I rt base cn (SLoop b) = needsL P d fr R I rt b base cn.
Proof. intros. destruct d; reflexivity. Qed.
Lemma needsT_lab : forall P d fr R I rt base cn l b, needsT P d fr R I rt base cn (SLab l b) = needsT P d fr R I rt base cn (SBlk b).
Proof. intros. destruct d; reflexivity. Qed.
Lemma needsT_blk : forall P d fr R I rt base cn b, needsT P d fr R I rt base cn (SBlk b) = needsL P d fr R I rt b base cn.
Proof. intros. destruct d; reflexivity. Qed.
Lemma needsT_call : forall P d fr R I rt base cn v g args h, find_fn P g = Some h ->
  needsT P (S d) fr R I rt base cn (SCall v g args) =
  argE fr cn (S base) (combine (params h) args) ++ needsL P d (S base) (V (HRes fr cn) 0) (infer P h) (ret h) (body h) (S base) 1
  ++ resE I fr cn v (ret h).
Proof. intros P d fr R I rt base cn v g args h F. cbn [needsT]. rewrite F. reflexivity. Qed.
Lemma needsT_leaf : forall P d fr R I rt base cn x,
  (match x with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ | SCall _ _ _ | SDecl _ _ => False | _ => True end) ->
  needsT P d fr R I rt base cn x = needsO fr R I rt x.
Proof. intros P d fr R I rt base cn x L. destruct x; try contradiction; destruct d; reflexivity. Qed.

(** instances: a call asks for its argument edges; a call at depth 0 for none *)
Example argE_pos : argE 0 1 1 [((2, TRef KM sN), 3)] <> []. Proof. vm_compute. discriminate. Qed.
Example needs_depth0 : forall P fr R I rt b c v g a, needsT P 0 fr R I rt b c (SCall v g a) = [].
Proof. intros. cbn [needsT]. destruct (find_fn P g); reflexivity. Qed.
End WithTable.

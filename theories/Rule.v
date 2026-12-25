(** Rule.v -- the chain rules on the intermediate language, declaratively.
    1. [facts] collects from a resolved body the dependence edges, object lifetimes, accesses, references made and block structure.  It is a
       function of the syntax and the types; it judges nothing except two prohibitions on a single expression ([`$` on an immortal object] and
       [a transferred `$` variable passed twice]).
    2. The rule is stated on those facts: [depends], [still_used], [disturbs], [dangles], [s11_routes_ok], as propositions.
       Dependence is the least relation that contains the edges ([clos_refl_trans]).
    [Check.v] is an executable checker, proved equivalent.

    The numbers "(n)" in comments are the groups of the rule:
      (1) reference expressions and accesses          (8) no dangling; no [`$`] on an immortal object
      (2) holders and their depths                    (9) calls: arguments and destructors
      (3) dependence                                  (10) routes
      (4) loci and overlap                            (11) a body meets its routes
      (5) how long a reference is still used          (12) the default route
      (6) loops                                       (13) evaluation roots
      (7) what disturbs a reference
    The specification states these in §8.1.1 to §8.1.4 and annex M.4, in other terms; see MAP.md. *)
From Stdlib Require Import List Arith Bool PeanoNat Lia Relations.
From Staccato Require Import Syntax.
Import ListNotations.
Set Implicit Arguments.
Set Warnings "-register-all".
Section WithTable.
Context {TB:Table}.

(* ====================================================================================================================================
   (2) A holder has three depths (0: what it holds; 1: directly behind; 2: further behind).  [TI n]: what is stored into [n] through a
   reference; [TD n]: what such a store reaches on its way down from [n].  These two auxiliary nodes express (3): a store behind a
   reference is a store behind everything the reference is made from.
   ==================================================================================================================================== *)
Inductive hid := HStat | HRet | HVar (f v:nat) | HObj (f o:nat) | HArg (f t p:nat) | HRes (f t:nat).
Inductive tag := TV | TI | TD.
Record node := mkN { nh : hid; nd : nat; ng : tag }.
Definition hid_eqb (a b:hid) : bool :=
  match a, b with
  | HStat, HStat | HRet, HRet => true
  | HVar f v, HVar g w | HObj f v, HObj g w | HRes f v, HRes g w => Nat.eqb f g && Nat.eqb v w
  | HArg f t p, HArg g u q => Nat.eqb f g && Nat.eqb t u && Nat.eqb p q
  | _, _ => false end.
Definition tag_eqb (a b:tag) : bool := match a, b with TV, TV | TI, TI | TD, TD => true | _, _ => false end.
Definition node_eqb (a b:node) : bool := hid_eqb (nh a) (nh b) && Nat.eqb (nd a) (nd b) && tag_eqb (ng a) (ng b).
Lemma hid_eqb_spec : forall a b, hid_eqb a b = true <-> a = b.
Proof. intros a b. destruct a, b; cbn; try (split; [discriminate|intro H; discriminate H]); try (split; [reflexivity|reflexivity]).
  all: rewrite ?andb_true_iff, ?Nat.eqb_eq; split; [intros H; repeat destruct H as [H ?]; subst; reflexivity|intro H; injection H; intros; subst; auto]. Qed.
Lemma node_eqb_spec : forall a b, node_eqb a b = true <-> a = b.
Proof. intros [h d g] [h' d' g']. unfold node_eqb. cbn [nh nd ng]. rewrite !andb_true_iff, hid_eqb_spec, Nat.eqb_eq.
  split; [intros [[-> ->] H]; destruct g, g'; try discriminate H; reflexivity|intro E; injection E as -> -> ->; repeat split; destruct g'; reflexivity]. Qed.

Definition edge := (node * node)%type.
Definition V (h:hid) (d:nat) := mkN h d TV.
(** (2) the three levels of a holder *)
Definition nodes (h:hid) : list node := [V h 0; V h 1; V h 2].
(** (2) what a cell of depth [d] holds, what is behind that, and further *)
Definition view (c:node) : list node := [V (nh c) (nd c); V (nh c) (Nat.min (nd c + 1) 2); V (nh c) 2].
(** (2) all immortal objects of reference-bearing type count as one object; a static object of another type is at no place ([plain_op]) *)
Definition STAT : list node := nodes HStat.

(* ====================================================================================================================================
   (3) The edges.  An edge [a -> b] says that [b] depends on [a].  The edges of each statement are fixed by its form.
   ==================================================================================================================================== *)
Definition mk_edge (a b:node) : list edge := if node_eqb a b then [] else [(a,b)].
Definition isI (n:node) := tag_eqb (ng n) TI.
Definition down_ (n:node) : node := mkN (nh n) (nd n) TD.
Definition ins_ (n:node) : node := if isI n then n else mkN (nh n) (nd n) TI.
(** the structural edges of the auxiliary nodes: what is stored behind [n] is in [n], and goes down from [n] *)
Definition down_edges (n:node) : list edge := [(down_ n, n)].
Definition ins_edges (n:node) : list edge := if isI n then [] else [(ins_ n, n); (ins_ n, down_ n); (down_ n, n)].
(** (3) putting [xs] into [ys], or behind it: [ys] receives [xs] level by level; below level 0 the two designate the same objects, so a store
    behind [ys] is a store behind [xs] and what [xs] is made from, and back *)
Definition copy1 (x y:node) : list edge :=
  mk_edge x y ++ (if Nat.ltb 0 (nd y) then ins_edges y ++ ins_edges x ++ mk_edge (ins_ y) (ins_ x) ++ down_edges x ++ down_edges y ++ mk_edge (down_ x) (down_ y) else []).
Definition s3_copy (xs ys:list node) : list edge := flat_map (fun p => copy1 (fst p) (snd p)) (combine xs ys).
(** (3) [xs] is put into [cell] (a level [>= 1] of some holder) through a reference *)
Fixpoint store_from (k:nat) (xs:list node) (cell:node) : list edge :=
  match xs with
  | [] => []
  | x :: r => let y := V (nh cell) (Nat.min (nd cell + k) 2) in
              ins_edges y ++ mk_edge x (ins_ y) ++ (if Nat.ltb 0 k then ins_edges x ++ down_edges y ++ mk_edge (down_ y) (ins_ x) else []) ++ store_from (S k) r cell
  end.
Definition s3_store (xs:list node) (cell:node) : list edge := store_from 0 xs cell.
(** (3) a reference that a reference expression makes depends also on every reference through which its operand is reached *)
Definition s3_through (thru:list node) (v0:node) : list edge := flat_map (fun a => mk_edge a v0) thru.

(* ====================================================================================================================================
   (10) routes;  (12) the default route
   ==================================================================================================================================== *)
(** levels behind a holder made one: what is further behind may be nearer (used for the immortal object) *)
Definition nearer (h:hid) : list edge :=
  let b1 := V h 1 in let b2 := V h 2 in
  mk_edge b2 b1 ++ down_edges b2 ++ down_edges b1 ++ mk_edge (down_ b2) (down_ b1) ++ ins_edges b2 ++ ins_edges b1 ++
  mk_edge (ins_ b2) (ins_ b1) ++ mk_edge b1 (ins_ b1) ++ mk_edge b2 (ins_ b2) ++ mk_edge b2 (ins_ b1).
(** the structural edges of the two auxiliary nodes behind a holder: no movement between its levels *)
Definition aux_edges (h:hid) : list edge := ins_edges (V h 1) ++ down_edges (V h 1) ++ ins_edges (V h 2) ++ down_edges (V h 2).
(** (10) the level [l] of a route target: 1, directly behind ([*b]); 2, with every depth behind it ([...]); 3, further behind only ([**b]) *)
Definition dest_store (y:list node) (h:hid) (l:nat) : list edge :=
  (if Nat.eqb l 3 then [] else s3_store y (V h 1)) ++ (if Nat.leb 2 l then s3_store y (V h 2) else []).
Definition alook_ {A} (l:list (nat*A)) (k:nat) : option A :=
  match find (fun p => Nat.eqb (fst p) k) l with Some p => Some (snd p) | None => None end.
Definition nth_node (l:list node) (k:nat) : node := nth k l (V HStat 2).
(** (10) one route [a -> b]: a reference at or behind [a] may be at or behind [b], no deeper behind [b] than it was behind [a] *)
Definition route_edges (A:list (nat*hid)) (R:hid) (st:slot*slot) : list edge :=
  let '(s,t) := st in
  let src := match s with
             | SlStatic => Some (STAT, 0)
             | SlP p l => match alook_ A p with Some h => Some (nodes h, Nat.min l 2) | None => None end
             | SlRet _ => None end in
  match src with
  | None => []
  | Some (src, first) =>
    flat_map (fun k => let y := [nth_node src k; nth_node src (Nat.min (k+1) 2); nth_node src 2] in
                       match t with
                       | SlStatic => s3_copy y STAT
                       | SlRet l => if Nat.eqb l 0 then s3_copy y (nodes R) else dest_store y R l
                       | SlP p l => match alook_ A p with Some h => dest_store y h l | None => [] end
                       end) (seq first (3 - first))
  end.
(** (10) a result is new, so what is directly behind it may be what is further behind, unless a route names further behind only
    ([**return]) *)
Definition further_ret (routes:list (slot*slot)) : bool := existsb (fun r => match snd r with SlRet l => Nat.eqb l 3 | _ => false end) routes.
Definition unless_ (b:bool) (l:list edge) : list edge := if b then [] else l.
(** (10) a call makes the edges of its routes and no other dependence *)
Definition s10_routes (routes:list (slot*slot)) (A:list (nat*hid)) (R:hid) : list edge :=
  flat_map (fun p => aux_edges (snd p)) A
  ++ unless_ (further_ret routes) (mk_edge (V R 2) (V R 1)) ++ down_edges (V R 2) ++ down_edges (V R 1)
  ++ unless_ (further_ret routes) (mk_edge (down_ (V R 2)) (down_ (V R 1)))
  ++ ins_edges (V R 2) ++ ins_edges (V R 1) ++ unless_ (further_ret routes) (mk_edge (ins_ (V R 2)) (ins_ (V R 1)))
  ++ nearer HStat
  (* static storage is one thing at every depth *)
  ++ flat_map (fun x => flat_map (fun y => mk_edge x y) STAT) STAT
  ++ flat_map (route_edges A R) routes.
Definition managed (t:ty) : bool := match t with TRef KR _ => false | TRef _ _ => true | _ => false end.
(** (2),(3): only a managed reference is held and put; an int and what is obtained through [%] depend on nothing.  A value of type [t] carries
    dependence where [t] is a managed reference type or a struct with such a constituent ([None], untyped: kept) *)
Definition carries (t:option ty) : bool :=
  match t with
  | Some TInt => false
  | Some (TRef KR _) => false
  | Some (TSt s) => existsb (fun x => managed (snd x)) (leaves (TSt s))
  | _ => true end.
(** the edges [e] are made by moving a value of type [t] *)
Definition of_value (t:option ty) (e:list edge) : list edge := if carries t then e else [].
Definition s12_routes (g:fn) : list (slot*slot) :=
  match routes g with
  | Some r => r
  | None => match ret g with
            | Some t => if carries (Some t) then flat_map (fun p => [(SlP (fst p) 0, SlRet 0); (SlP (fst p) 1, SlRet 0); (SlP (fst p) 2, SlRet 0)]) (params g)
                        else []
            | None => [] end
  end.

(* ====================================================================================================================================
   (4) loci;  the facts of a body
   ==================================================================================================================================== *)
Inductive base := BStat | BVar (f v:nat) | BObj (f o:nat).
Definition base_eqb (a b:base) : bool :=
  match a, b with BStat, BStat => true | BVar f v, BVar g w | BObj f v, BObj g w => Nat.eqb f g && Nat.eqb v w | _, _ => false end.
(** a path step: [0] a dereference, [S f] the field [f]; the elements of an array are not distinguished (2) *)
Definition star : nat := 0.
Definition pstep (f:nat) : nat := if is_elf f then S fE else S f.
Fixpoint is_prefix (p q:list nat) : bool :=
  match p, q with [], _ => true | a::p', b::q' => Nat.eqb a b && is_prefix p' q' | _, _ => false end.
(** (4) two loci overlap where they start at one object and one path is a prefix of the other *)
Definition s4_overlap (b:base) (p:list nat) (b':base) (p':list nat) : bool := base_eqb b b' && (is_prefix p p' || is_prefix p' p).
(** what an access does: read, write (a replacement of any value), reference expression [&], [&mut], [$], transfer of an exclusive reference *)
Inductive mode := MR | MW | MS | MM | MX | MV.
Record access := mkA { apos : nat; abase : base; apath : list nat; amode : mode }.
(** a reference made: where ((4): the locus), its tribe, the node that holds it, the block of the making, the block and place of declaration of the
    object the locus starts at ([None]: permanent), and the index of the access that is this very evaluation *)
Record hold := mkH { hpos : nat; hbase : base; hpath : list nat; htr : kd; hnode : node; hblk : nat; hborn : option (nat * nat); hown : nat }.
(** (5) an object lifetime: from [clo] to [chi] ([None]: for ever); [cseq]: the place of declaration, which orders the ends inside one block
    ([None]: after every declaration) *)
Record cover := mkC { chid : hid; clo : nat; chi_blk : nat + option nat; cseq : option nat }.
Record blk := mkB { bpar : option nat; bloop : bool; bs : nat; be : nat }.
(** from a position control goes on to the next one.  What differs is noted *)
Inductive way :=
| Also (p q:nat)                          (* from [p] it may go to [q] too: to the second branch of a conditional, or past a loop *)
| Goto (p q:nat)                          (* from [p] it goes to [q] and not to the next: from the end of the first branch, past the second *)
| Leave (p f:nat) (l:option nat)          (* at [p] an exit of the label [l], or a [return] ([None]), in the frame [f] *)
| Stop (p:nat)                            (* from [p] it goes nowhere *)
| Catch (i f:nat) (l:option nat) (q:nat)  (* the block [i] is that of the label [l], or the body ([None]), of the frame [f]: what leaves for it goes on at [q] *)
| Stay (b s:nat)                          (* the object declared at [s] of the block [b] is never destroyed *)
| Born (f o b s:nat)                      (* the object [o] of the frame [f] is declared at [s] of the block [b] *)
| Ends (f o p:nat).                       (* the object [o] of the frame [f] is no holder behind [p] *)
Record facts := mkF {
  fpos : nat; fnf : nat; fnblk : nat;
  fblk : list (nat*blk);
  fE_ : list edge;
  fC : list cover;
  fA : list access;                       (* in order of evaluation *)
  fH : list hold;
  fend : list (nat * (nat*nat));          (* accesses that are a destructor at the end of an object: index -> (block, place of declaration) *)
  fbad : bool;
  falt : list way }.                      (* where control does not simply go on to the next position *)
Definition facts0 : facts := mkF 1 0 0 [] [] [] [] [] [] false [].

Definition with_E (e:list edge) (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w ++ e) (fC w) (fA w) (fH w) (fend w) (fbad w) (falt w).
Lemma with_E_app : forall a b w, with_E b (with_E a w) = with_E (a ++ b) w.
Proof. intros. unfold with_E. cbn. rewrite <- app_assoc. reflexivity. Qed.
Definition with_C (c:cover) (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w ++ [c]) (fA w) (fH w) (fend w) (fbad w) (falt w).
Definition with_A (a:access) (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w ++ [a]) (fH w) (fend w) (fbad w) (falt w).
Definition with_H (h:hold) (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w) (fH w ++ [h]) (fend w) (fbad w) (falt w).
Definition with_alt (ij:way) (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w) (fH w) (fend w) (fbad w) (ij :: falt w).
Definition with_end (i:nat) (o:nat*nat) (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w) (fH w) ((i,o) :: fend w) (fbad w) (falt w).
Definition with_bad (w:facts) := mkF (fpos w) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w) (fH w) (fend w) true (falt w).
Definition tickw (w:facts) := mkF (S (fpos w)) (fnf w) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w) (fH w) (fend w) (fbad w) (falt w).
Definition new_frame (w:facts) := mkF (fpos w) (S (fnf w)) (fnblk w) (fblk w) (fE_ w) (fC w) (fA w) (fH w) (fend w) (fbad w) (falt w).
(** a new block that begins at [s]; its identifier is [fnblk w] *)
Definition open_blk (par:option nat) (lp:bool) (s:nat) (w:facts) : facts :=
  mkF (fpos w) (fnf w) (S (fnblk w)) ((fnblk w, mkB par lp s s) :: fblk w) (fE_ w) (fC w) (fA w) (fH w) (fend w) (fbad w) (falt w).
Definition blook (w:facts) (i:nat) : blk := match alook_ (fblk w) i with Some b => b | None => mkB None false 0 0 end.
Definition close_blk (i:nat) (w:facts) : facts :=
  let b := blook w i in
  mkF (S (fpos w)) (fnf w) (fnblk w) ((i, mkB (bpar b) (bloop b) (bs b) (fpos w)) :: fblk w) (fE_ w) (fC w) (fA w) (fH w) (fend w) (fbad w) (falt w).

(** the frame: one body being judged *)
Record frame := mkFr {
  ffid : nat; fty : tinfo; fret : option ty;
  fvar : list (nat * (nat*nat));          (* variable -> (declaring block, place of declaration) *)
  fdefd : list nat;                       (* variables already defined: a further definition replaces *)
  fobj : list (nat * (nat*nat));          (* object -> (block, place of declaration) *)
  fR : option hid; fstack : list nat;
  fcall : nat;                            (* the number of the next call of this frame: it names the holders of its arguments and result *)
  fdflt : nat * nat }.
Definition fr_var (F:frame) v x := mkFr (ffid F) (fty F) (fret F) ((v,x) :: fvar F) (fdefd F) (fobj F) (fR F) (fstack F) (fcall F) (fdflt F).
Definition fr_def (F:frame) v := mkFr (ffid F) (fty F) (fret F) (fvar F) (v :: fdefd F) (fobj F) (fR F) (fstack F) (fcall F) (fdflt F).
Definition fr_obj (F:frame) o x := mkFr (ffid F) (fty F) (fret F) (fvar F) (fdefd F) ((o,x) :: fobj F) (fR F) (fstack F) (fcall F) (fdflt F).
Definition fr_call (F:frame) := mkFr (ffid F) (fty F) (fret F) (fvar F) (fdefd F) (fobj F) (fR F) (fstack F) (S (fcall F)) (fdflt F).

Definition vtype (F:frame) (v:nat) : option ty := tlookup (vars (fty F)) v.
(** an exclusive reference type *)
Definition excl_ty (t:option ty) : bool := match t with Some (TRef k _) => kx k | _ => false end.
(** a value of the type [a] that goes where the type [b] is wanted is a reference and decays there *)
Definition decays_ty (a b:option ty) : bool :=
  match a, b with Some (TRef KX _), Some (TRef (KN|KM|KS) _) | Some (TRef KN _), Some (TRef KS _) => true | _, _ => false end.
(** ... or is transferred: it is exclusive and goes on as it is *)
Definition moves_ty (a b:option ty) : bool := excl_ty a && excl_ty b && negb (decays_ty a b).
Definition isx (F:frame) v := excl_ty (vtype F v).
Definition vhid (F:frame) v := HVar (ffid F) v.
Definition vnodes (F:frame) v := nodes (vhid F v).
Definition born_var (F:frame) (w:facts) v : nat*nat := match alook_ (fvar F) v with Some x => x | None => fdflt F end.
Definition smem_ (v:nat) (l:list nat) : bool := existsb (Nat.eqb v) l.

(* ---------- what a statement mentions, defines and transfers ---------- *)
Fixpoint pl_vars (pl:place) : list nat := match pl with PObj _ _ => [] | PThru v _ => [v] | PCell c _ => pl_vars c end.
Fixpoint st_defs (st:stmt) : list nat :=
  let go := fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_defs s ++ go r end in
  match st with
  | SRef v _ _ | SCopy v _ | SLoad v _ | SUnm v _ | SRaw v _ | SMng v _ _ | SGld v | SLit v | SRTake v _ _ _ => [v]
  | SCall dsts _ _ => dsts
  | SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b
  | _ => [] end.
Fixpoint st_uses (st:stmt) : list nat :=
  let go := fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_uses s ++ go r end in
  match st with
  | SSetk p | SRead p => pl_vars p
  | SRef _ _ p | SLoad _ p | SAcc _ p => pl_vars p
  | SStore p w => w :: pl_vars p
  | SCopy _ w | SUnm _ w => [w]
  | SMng _ _ r => [r]
  | SRSet r _ => [r] | SRPut r _ w => [w; r] | SRTake _ _ r _ => [r]
  | SGst w | SKill w => [w]
  | SRet vs => vs
  | SCall _ _ args => args
  | SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b
  | _ => [] end.
(** a list with the positions of its members *)
Definition enum (l:list nat) : list (nat*nat) := combine (seq 0 (length l)) l.
Definition mentions (st:stmt) (v:nat) : bool := smem_ v (st_defs st) || smem_ v (st_uses st).
Fixpoint existsb2 {A B} (f:A -> B -> bool) (l:list A) (l':list B) : bool :=
  match l, l' with a::r, b::r' => f a b || existsb2 f r r' | _, _ => false end.
(** which statements transfer an exclusive reference out of [v]: a load, an argument, a copy, a store or a result does; a decay and a cast do not *)
(** a move out of an exclusive binding, or an emptying by hand ([SKill]: whatever the type) *)
Definition transfers (P:prog) (F:frame) (st:stmt) (v:nat) : bool :=
  match st with
  | SKill w => Nat.eqb w v
  | _ => isx F v && match st with
  | SCall _ g args => match find_fn P g with
                      | Some h => existsb2 (fun a p => Nat.eqb a v && moves_ty (vtype F v) (Some (snd p))) args (params h)
                      | None => false end
  | SCopy x w => Nat.eqb w v && negb (Nat.eqb x v) && moves_ty (vtype F v) (vtype F x)
  | SStore p w => Nat.eqb w v && moves_ty (vtype F v) (place_ty (fty F) p)
  | SRet vs => existsb (fun iw => Nat.eqb (snd iw) v && moves_ty (vtype F v) (ret_ty (fret F) (fst iw))) (enum vs)
  | _ => false end end.
(** (5) a trace through [st] may leave it by the way [k] with no statement of it, on that trace, for which [t] holds.  The ways: [None], at its end;
    [Some l], by an exit of the label [l].  A [return] leaves every scope and is none of these *)
Fixpoint leaves_by (t:stmt -> bool) (st:stmt) (k:option nat) {struct st} : bool :=
  let go := fix go (l:list stmt) (k:option nat) {struct l} : bool :=
    match l with
    | [] => match k with None => true | Some _ => false end
    | s::r => (match k with Some _ => leaves_by t s k | None => false end) || (leaves_by t s None && go r k) end in
  match st with
  | SIf a b => go a k || go b k
  | SBlk b => go b k
  | SLab l b => match k with None => go b None || go b (Some l) | Some m => negb (Nat.eqb m l) && go b k end
  (* it can be left at the head of its first lap *)
  | SLoop b => match k with None => true | Some _ => go b k end
  | SRet _ => false
  | SExit l => match k with Some m => Nat.eqb l m | None => false end
  | _ => match k with None => negb (t st) | Some _ => false end end.
(** (5) [st] transfers the value of [v] on every trace that goes through it *)
Definition s5_empties (P:prog) (F:frame) (st:stmt) (v:nat) : bool := negb (leaves_by (fun s => transfers P F s v) st None).
Definition last_mention (l:list stmt) (v:nat) : option stmt :=
  fold_left (fun m s => if mentions s v then Some s else m) l None.
(** (5) a binding whose object is uninitialized on every path after the last mention of the binding holds nothing after that mention: in this
    language a binding is uninitialized after a mention exactly where the statement transfers its value on every path; [l] = the rest of the
    declaring scope *)
Definition s5_early (P:prog) (F:frame) (l:list stmt) (v:nat) : bool :=
  match last_mention l v with
             | Some s => negb (smem_ v (st_defs s)) && s5_empties P F s v
             | None => false end.
(** the statement [st] is the one after which [v] holds nothing: it is the last of the scope that mentions [v] *)
Definition ends_here (P:prog) (F:frame) (st:stmt) (rest:list stmt) (v:nat) : bool :=
  mentions st v && negb (existsb (fun s => mentions s v) rest) && negb (smem_ v (st_defs st)) && s5_empties P F st v.

(** (5) the same of a binding that is an object, whose end is written: [SKill o], an item of the scope that declares [o], stands behind the last item
    that names [o] where that leaves all of [o] transferred on every path.  [names st o]: the statement names the object *)
Fixpoint pl_objs (pl:place) : list nat := match pl with PObj o _ => [o] | PThru _ _ => [] | PCell c _ => pl_objs c end.
Fixpoint st_objs (st:stmt) : list nat :=
  let go := fix go (l:list stmt) : list nat := match l with [] => [] | s::r => st_objs s ++ go r end in
  match st with
  | SSetk p | SRead p | SRef _ _ p | SLoad _ p | SAcc _ p | SStore p _ => pl_objs p
  | SKill w => [w]
  | SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b
  | _ => [] end.
Definition names (st:stmt) (o:nat) : bool := smem_ o (st_objs st).
Definition kills_o (o:nat) (st:stmt) : bool := match st with SKill w => Nat.eqb w o | _ => false end.

(* ---------- places: (4) the locus, what the place holds, the references it is reached through ---------- *)
Record rplace := mkR { rbase : base; rpath : list nat; rcont : node; rthru : list node; rborn : option (nat*nat) }.
(** the operand names a static object, or a part of one, whose type is not reference-bearing: it holds no reference and receives none, so a
    reference made from it has nothing behind it that the operand gives.  Its locus is that of any static object *)
Definition plain_op (pl:place) : bool := match pl with PObj o _ => isstatn o && negb (is_ref (stat_ty (statk o))) | _ => false end.
(** what a reference expression on [pl] takes from behind its operand, which [s4_resolve] gives as [c] *)
Definition behind (pl:place) (c:node) : list node := if plain_op pl then [] else view c.
(** M.4.1.5, where the operand is at (Z,0), a static object of a reference-bearing type named: the reference that is made takes it too, at its own
    depth and not only behind it *)
Definition static_op (pl:place) : bool := match pl with PObj o _ => isstatn o && is_ref (stat_ty (statk o)) | _ => false end.
Definition at_static (pl:place) (vs:list node) : list edge := if static_op pl then s3_copy STAT vs else [].
Fixpoint s4_resolve (F:frame) (w:facts) (pl:place) : rplace :=
  match pl with
  | PObj o p => if isstatn o then mkR BStat (map pstep p) (V HStat 0) [] None
                else mkR (BObj (ffid F) o) (map pstep p) (V (HObj (ffid F) o) 0) []
                         (alook_ (fobj F) o)
  | PThru n p => mkR (BVar (ffid F) n) (star :: map pstep p) (V (vhid F n) 1) [V (vhid F n) 0] (Some (born_var F w n))
  | PCell c p => let r := s4_resolve F w c in
                 let cell := rcont r in
                 mkR (rbase r) (rpath r ++ star :: map pstep p) (V (nh cell) (Nat.min (nd cell + 1) 2)) (rthru r ++ [cell]) (rborn r)
  end.

(* ---------- the expressions ---------- *)
Definition acc (w:facts) (b:base) (p:list nat) (m:mode) : facts := with_A (mkA (fpos w) b p m) w.
Definition nacc (w:facts) : nat := length (fA w).
(** reading a variable: a transfer where it is exclusive and the destination takes it as one *)
Definition s9_moveread (F:frame) (w:facts) (v:nat) (dest:option ty) : facts :=
  acc w (BVar (ffid F) v) [] (if moves_ty (vtype F v) dest then MV else MR).
(** (1) whatever replaces what a locus holds writes that locus *)
Definition s1_define (F:frame) (w:facts) (v:nat) : frame * facts :=
  if smem_ v (fdefd F) then (F, acc w (BVar (ffid F) v) [] MW) else (fr_def F v, w).
(** (4),(7) a reference is made *)
Definition s4_hold (w:facts) (r:base) (p:list nat) (tr:kd) (n:node) (b:nat) (born:option (nat*nat)) (own:nat) : facts :=
  with_H (mkH (fpos w) r p tr n b born own) w.
(** the access that a reference expression of tribe [k] is *)
Definition md_of (k:kd) : mode := match k with KX | KN => MX | KM => MM | KS => MS | KR => MR end.
(** (1) a decay is a reference expression whose operand is the referent *)
Definition s1_decay (F:frame) (w:facts) (v:nat) (dest:option ty) (n:node) (b:nat) : facts :=
  match vtype F v, dest with
  | Some (TRef KX _), Some (TRef ((KN|KM|KS) as k) _) | Some (TRef KN _), Some (TRef (KS as k) _) =>
      let own := nacc w in
      s4_hold (acc w (BVar (ffid F) v) [star] (md_of k)) (BVar (ffid F) v) [star] k n b (Some (born_var F w v)) own
  | _, _ => w end.

(** (3) the one way in which the value of a variable goes anywhere.  [c] is the node that receives it: a variable, a parameter, the result, the
    immortal object or a cell named by itself (depth 0: contents are copied), or a slot behind a reference (depth >= 1: a store behind a
    reference).  [put_node c] is the node at which the reference itself arrives. *)
Definition put_node (c:node) : node := if Nat.eqb (nd c) 0 then c else ins_ c.
Definition put_edges (xs:list node) (c:node) : list edge := if Nat.eqb (nd c) 0 then s3_copy xs (view c) else s3_store xs c.
(** (1) a decay yields a value that then goes where any value goes, through the same edges ([put_edges]); the reference made is where it
    arrives ([put_node]).  A decay has no edges of its own. *)
Definition s3_put (F:frame) (w:facts) (u:nat) (dest:option ty) (c:node) (b:nat) : facts :=
  s1_decay F (with_E (of_value dest (put_edges (vnodes F u) c)) w) u dest (put_node c) b.

(** (5),(8) declaring a binding in the block [b]: its object lifetime, unless it is emptied before the block ends *)
Definition s5_declare (F:frame) (w:facts) (b seqn v:nat) (early:bool) : frame * facts :=
  (fr_var F v (b,seqn), if early then w else with_C (mkC (vhid F v) (bs (blook w b)) (inl b) (Some seqn)) w).
Definition compound (s:stmt) : bool := match s with SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => true | _ => false end.
(** the place of declaration (specification §2.2.6: objects are destroyed in the reverse order of their declarations): where the declaration
    stands.  The statement before it has the position [fpos w] and the statement after it the next one, which is all that [later] asks *)
Definition decl_seq (w:facts) (b:nat) (rest:list stmt) (v:nat) : nat := fpos w.

(** (9) a destructor is run by a call like any other, which the lowering writes.  [$mut self]: the exclusive kind [KX] stands for [$mut] *)

(** (9),(10) every parameter is a holder for the routes, whatever its type: a body with a type parameter composes routes through a parameter that
    an invocation may give no reference *)
Definition holder_ (t:ty) : bool := true.
(** what runs a subroutine: the call, with the frame and facts of the caller *)
Definition caller := frame -> facts -> list nat -> nat -> list nat -> nat -> frame * facts.

(** (7) the operand of a [%] expression that goes through references reads what it goes through (the cell at every dereference of its path).  The
    expression itself is no reference expression (1): it accesses nothing else and makes no holder *)
Fixpoint through_reads (pre p:list nat) : list (list nat) :=
  match p with [] => [] | s :: r => if Nat.eqb s star then pre :: through_reads (pre ++ [s]) r else through_reads (pre ++ [s]) r end.
Definition s7_read_through (F:frame) (w:facts) (pl:place) : facts :=
  let r := s4_resolve F w pl in fold_left (fun w q => acc w (rbase r) q MR) (through_reads [] (rpath r)) w.

(** [return]: one reference leaf goes into the result node *)
Definition ret_one (F:frame) (b:nat) (w:facts) (iv:nat*nat) : facts :=
  let t := ret_ty (fret F) (fst iv) in
  let w := s9_moveread F w (snd iv) t in
  match fR F with Some R => s3_put F w (snd iv) t (V R 0) b | None => w end.
(** a receiver of a call: defined, and made from the one result node [R] of the invocation *)
Definition recv_one (R:hid) (Fw:frame*facts) (x:nat) : frame*facts :=
  let '(F,w) := Fw in
  let '(F,w) := s1_define F w x in (F, with_E (of_value (vtype F x) (s3_copy (nodes R) (vnodes F x))) w).

(** (8) the ways in which a statement can be left: whether it can finish at its end, the labels of the exits that leave it, whether a [return]
    can be reached in it.  No condition is looked at; nothing follows what cannot finish at its end *)
Fixpoint outs (s:stmt) {struct s} : bool * list nat * bool :=
  let go := fix go (l:list stmt) : bool * list nat * bool :=
    match l with
    | [] => (true, [], false)
    | x::r => let '(f, e, t) := outs x in
              if f then let '(f2, e2, t2) := go r in (f2, e ++ e2, t || t2) else (false, e, t) end in
  match s with
  | SRet _ => (false, [], true)
  | SExit l => (false, if Nat.eqb l never_lab then [] else [l], false)
  | SIf a b => let '(f, e, t) := go a in let '(f2, e2, t2) := go b in (f || f2, e ++ e2, t || t2)
  | SBlk b => go b
  | SLoop b => let '(_, e, t) := go b in (true, e, t)
  | SLab m b => let '(f, e, t) := go b in (f || smem_ m e, filter (fun x => negb (Nat.eqb x m)) e, t)
  | _ => (true, [], false) end.
Fixpoint outsl (l:list stmt) : bool * list nat * bool :=
  match l with
  | [] => (true, [], false)
  | x::r => let '(f, e, t) := outs x in
            if f then let '(f2, e2, t2) := outsl r in (f2, e ++ e2, t || t2) else (false, e, t) end.
(** the list can be left: at its end, by an exit or by a [return] *)
Definition gets_out (l:list stmt) : bool := let '(f, e, t) := outsl l in f || negb (match e with [] => true | _ => false end) || t.
(** an object declared at [born] in a scope that what follows the declaration never leaves is never destroyed; it is noted *)
Definition stay_mark (born:nat*nat) : way := Stay (fst born) (snd born).
(** an object declared: its lifetime, unless its end is written among the items that follow, where it is noted then *)
Definition note_obj (F:frame) (w:facts) (v b:nat) (rest:list stmt) : facts :=
  let w1 := with_alt (Born (ffid F) v b (fpos w)) (if gets_out rest then w else with_alt (stay_mark (b, fpos w)) w) in
  if existsb (kills_o v) rest then w1 else with_C (mkC (HObj (ffid F) v) (bs (blook w b)) (inl b) (Some (fpos w))) w1.
Lemma note_obj_inv : forall (Q:facts -> Prop) F w v b rest, (forall c w, Q w -> Q (with_C c w)) -> (forall x w, Q w -> Q (with_alt (stay_mark x) w)) ->
  (forall f o b s w, Q w -> Q (with_alt (Born f o b s) w)) -> Q w -> Q (note_obj F w v b rest).
Proof. intros Q F w v b rest Hc Ha Hb H. unfold note_obj. cbv zeta.
  assert (H1 : Q (with_alt (Born (ffid F) v b (fpos w)) (if gets_out rest then w else with_alt (stay_mark (b, fpos w)) w))) by (destruct (gets_out rest); auto).
  destruct (existsb (kills_o v) rest); auto. Qed.
(** (5) [SKill v] of an object: a transfer of all of it, and the end of its lifetime as a holder.  It is an item of the scope that declares the object,
    and the last that names it *)
Definition end_obj (F:frame) (w:facts) (v b:nat) (rest:list stmt) : facts :=
  match alook_ (fobj F) v with
  | Some (bo, so) =>
      if Nat.eqb bo b then
        let w := with_alt (Ends (ffid F) v (fpos w)) (with_C (mkC (HObj (ffid F) v) (bs (blook w b)) (inr (Some (fpos w))) (Some so)) (acc w (BObj (ffid F) v) [] MV)) in
        if existsb (fun s => names s v) rest then with_bad w else w
      else with_bad w
  | None => w end.
Lemma end_obj_inv : forall (Q:facts -> Prop) F w v b rest, (forall c w, Q w -> Q (with_C c w)) -> (forall r p m w, Q w -> Q (acc w r p m)) ->
  (forall w, Q w -> Q (with_bad w)) -> (forall f o p w, Q w -> Q (with_alt (Ends f o p) w)) -> Q w -> Q (end_obj F w v b rest).
Proof. intros Q F w v b rest Hc Ha Hb He H. unfold end_obj. destruct (alook_ (fobj F) v) as [[bo so]|]; [|exact H]. destruct (Nat.eqb bo b); [|auto].
  cbv zeta. destruct (existsb _ rest); auto. Qed.
(** one statement that is not compound and not a declaration; [rest] = what follows it in its block *)
Definition s_leaf (dt:nat -> bool) (call:caller) (st:stmt) (rest:list stmt) (b:nat) (F:frame) (w:facts) : frame * facts :=
  match st with
  | SObj v t => (fr_obj F v (b, fpos w), note_obj F w v b rest)
  | SSetk pl => let r := s4_resolve F w pl in (F, acc w (rbase r) (rpath r) MW)
  | SRead pl => let r := s4_resolve F w pl in (F, acc w (rbase r) (rpath r) MR)
  | SRef v KR pl => s1_define F (s7_read_through F w pl) v
  | SRef v k pl =>
      let r := s4_resolve F w pl in
      let ex := kx k in
      (* (8) the operand of a [`$`] expression shall not be an immortal object or a part of one *)
      let w := if ex && base_eqb (rbase r) BStat then with_bad w else w in
      let own := nacc w in
      let w := acc w (rbase r) (rpath r) (md_of k) in
      let '(F, w) := s1_define F w v in
      let vs := vnodes F v in
      let w := with_E (s3_through (rthru r) (V (vhid F v) 0)) w in
      let w := with_E (s3_copy (behind pl (rcont r)) [V (vhid F v) 1; V (vhid F v) 2; V (vhid F v) 2]) w in
      let w := with_E (at_static pl (vs)) w in
      (F, s4_hold w (rbase r) (rpath r) k (V (vhid F v) 0) b (rborn r) own)
  | SCopy v u =>
      let w := s9_moveread F w u (vtype F v) in
      let '(F, w) := s1_define F w v in
      (F, s3_put F w u (vtype F v) (V (vhid F v) 0) b)
  | SLoad v pl =>
      let r := s4_resolve F w pl in
      let t := place_ty (fty F) pl in
      let dv := vtype F v in
      let decay := decays_ty t dv in
      let dk := match dv with Some (TRef k _) => k | _ => KS end in
      (* an immortal object holds no exclusive reference (specification §8.1) *)
      let w := if excl_ty t && base_eqb (rbase r) BStat then with_bad w else w in
      let w := acc w (rbase r) (rpath r) (if moves_ty t dv then MV else MR) in
      let '(F, w) := s1_define F w v in
      let w := with_E (of_value dv (s3_copy (view (rcont r)) (vnodes F v))) w in
      if decay then
        let w := with_E (s3_through (rthru r) (V (vhid F v) 0)) w in
        let own := nacc w in
        (F, s4_hold (acc w (rbase r) (rpath r ++ [star]) (md_of dk)) (rbase r) (rpath r ++ [star]) dk (V (vhid F v) 0) b (rborn r) own)
      else (F, w)
  | SStore pl u =>
      let t := place_ty (fty F) pl in
      let w := s9_moveread F w u t in
      let r := s4_resolve F w pl in
      let w := acc w (rbase r) (rpath r) MW in
      (F, s3_put F w u t (rcont r) b)
  | SGst u =>
      let w := s9_moveread F w u (Some global_ty) in
      let w := acc w BStat [] MW in
      (F, s3_put F w u (Some global_ty) (V HStat 0) b)
  | SGld v =>
      let w := acc w BStat [] MR in
      let '(F, w) := s1_define F w v in
      (F, with_E (s3_copy STAT (vnodes F v)) w)
  (* (3) a managed reference converted from [%] or loaded through [%] depends on nothing *)
  | SLit v | SRaw v _ | SMng v _ _ | SRTake v _ _ _ => s1_define F w v
  (* accesses through [%] are not recorded: no access, no edge.  A [`$`] stored through [%] is transferred out of its variable *)
  | SRSet _ _ => (F, w)
  | SRPut _ _ u => (F, s9_moveread F w u (vtype F u))
  (* the operand of a cast is neither copied nor transferred *)
  | SUnm v u => let w := acc w (BVar (ffid F) u) [] MR in s1_define F w v
  (* (10) to a caller a result is one reference, however many it holds: every leaf goes into the one result node [R] *)
  | SRet vs => (F, with_alt (Leave (fpos w) (ffid F) None) (fold_left (ret_one F b) (enum vs) w))
  | SAcc m pl =>
      let r := s4_resolve F w pl in
      let w := match m with AV => if base_eqb (rbase r) BStat then with_bad w else w | _ => w end in
      (F, acc w (rbase r) (rpath r) (match m with AR => MR | AW => MW | AV => MV end))
  (* of a variable, nothing here *)
  | SKill v => (F, end_obj F w v b rest)
  | SExit l => (F, with_alt (if Nat.eqb l never_lab then Stop (fpos w) else Leave (fpos w) (ffid F) (Some l)) w)
  | SCall dsts g args => call F w dsts g args b
  (* not expressible here *)
  | SDecl _ _ | SIf _ _ | SLoop _ | SBlk _ | SLab _ _ => (F, with_bad w)
  end.

(** (5) the bindings of this block that hold nothing after [st] *)
Definition s5_ended (P:prog) (F:frame) (w:facts) (b:nat) (st:stmt) (rest:list stmt) (decls:list nat) : facts :=
  fold_left (fun w v => if ends_here P F st rest v
                        then with_C (mkC (vhid F v) (bs (blook w b)) (inr (Some (fpos w))) (Some (snd (born_var F w v)))) w
                        else w) decls w.

(** the statements of one block [b]; [decls] = the variables declared in it so far *)
Definition walk_list (P:prog) (dt:nat -> bool) (call:caller) (ws:stmt -> nat -> frame -> facts -> frame * facts) :=
  fix go (l:list stmt) (b:nat) (decls:list nat) (F:frame) (w:facts) {struct l} : frame * facts :=
    match l with
    | [] => (F, w)
    | SDecl v _ :: r =>
        let '(F, w) := s5_declare F w b (decl_seq w b r v) v (s5_early P F r v) in
        go r b (v :: decls) F w
    | st :: r =>
        if compound st then
          let '(F, w) := ws st b F w in
          go r b decls F (s5_ended P F w b st r decls)
        else
          let w := s5_ended P F (tickw w) b st r decls in
          let '(F, w) := s_leaf dt call st r b F w in
          go r b decls F w
    end.

(** a compound statement: each branch, loop body and block is a new block *)
Fixpoint walk_s (P:prog) (dt:nat -> bool) (call:caller) (st:stmt) (b:nat) (F:frame) (w:facts) {struct st} : frame * facts :=
  let sub (lp:bool) (l:list stmt) (F:frame) (w:facts) : frame * facts :=
    let i := fnblk w in
    let w := open_blk (Some b) lp (S (fpos w)) w in
    let '(F, w) := walk_list P dt call (walk_s P dt call) l i [] F w in
    (F, close_blk i w) in
  match st with
  | SIf x y => let p := fpos w in let '(F, w) := sub false x F w in
               let q := fpos w in let '(F, w) := sub false y F w in (F, with_alt (Also p q) (with_alt (Goto (pred q) (fpos w)) w))
  | SLoop c => let p := fpos w in let '(F, w) := sub true c F w in (F, with_alt (Also p (fpos w)) w)
  | SBlk c => sub false c F w
  | SLab m c => let j := fnblk w in let '(F, w) := sub false c F w in (F, with_alt (Catch j (ffid F) (Some m) (fpos w)) w)
  | _ => (F, with_bad w)
  end.
Definition walk_body (P:prog) (dt:nat -> bool) (call:caller) (l:list stmt) (b:nat) (decls:list nat) (F:frame) (w:facts) : frame * facts :=
  walk_list P dt call (walk_s P dt call) l b decls F w.

(** the parameters are declared in the block of the body *)
Definition declare_params (P:prog) (g:fn) (b:nat) (F:frame) (w:facts) : frame * facts :=
  fold_left (fun Fw p => let '(F,w) := Fw in
                         let '(F,w) := s5_declare F w b (bs (blook w b) - 1) (fst p) (s5_early P F (body g) (fst p)) in
                         (fr_def F (fst p), w))
            (params g) (F, w).
Definition new_fr (P:prog) (g:fn) (id:nat) (R:option hid) (stack:list nat) (dflt:nat*nat) : frame :=
  mkFr id (infer P g) (ret g) [] [] [] R stack 1 dflt.

(** where an unfolding stops: asked of the callee and of the subroutines already being unfolded *)
Definition stop_t := nat -> list nat -> bool.
Definition st_sig : stop_t := fun _ _ => true.              (* at once: every call is judged by signature *)
Definition st_inl : stop_t := fun g S => smem_ g S.         (* where the unfolding would not end: no subroutine inside itself *)
Definition st_never : stop_t := fun _ _ => false.           (* never: only the depth stops it *)
(** (9),(10),(11) a call: the callee is unfolded at most [depth] deep, where [stop] does not say otherwise; else it is judged by its signature alone *)
Definition count_ (v:nat) (l:list nat) : nat := length (filter (Nat.eqb v) l).
Fixpoint nodup_b (l:list nat) : bool := match l with [] => true | x::r => negb (smem_ x r) && nodup_b r end.
Fixpoint call_s (P:prog) (dt:nat -> bool) (stop:stop_t) (depth:nat) (F:frame) (w:facts) (dsts:list nat) (g:nat) (args:list nat) (b:nat)
         {struct depth} : frame * facts :=
  match find_fn P g with
  | None => (F, with_bad w)
  | Some h =>
    let t := fpos w in
    (* the holders of the arguments and of the result are named by the number of the call in its frame, not by where the call stands *)
    let n := fcall F in
    let pa := combine (params h) args in
    let A := map (fun pa => (fst (fst pa), HArg (ffid F) n (fst (fst pa)))) (filter (fun pa => holder_ (snd (fst pa))) pa) in
    (* a `$` variable is transferred once *)
    let xs := map snd (filter (fun pa => isx F (snd pa) && (Nat.ltb 1 (count_ (snd pa) args) || moves_ty (vtype F (snd pa)) (Some (snd (fst pa))))) pa) in
    let w := if nodup_b xs then w else with_bad w in
    (* (9) each argument of a call is copied or transferred into its parameter object as any value is *)
    let w := fold_left (fun w pa =>
                 let '((p,pt),a) := pa in
                 let ha := HArg (ffid F) n p in
                 let w := s9_moveread F w a (Some pt) in
                 let w := with_C (mkC ha t (inr (Some t)) None) w in
                 s3_put F w a (Some pt) (V ha 0) b) pa w in
    let R := HRes (ffid F) n in
    let w :=
      match depth with
      | S d => if stop g (fstack F) then with_E (s10_routes (s12_routes h) A R) w else
          let w := new_frame w in
          let i := fnblk w in
          let w := open_blk (Some b) false (fpos w) w in
          let G := new_fr P h (fnf w) (Some R) (g :: fstack F) (i, pred (fpos w)) in
          let '(G, w) := declare_params P h i G w in
          let w := fold_left (fun w p => match alook_ A (fst p) with Some ha => with_E (s3_copy (nodes ha) (vnodes G (fst p))) w | None => w end) (params h) w in
          let '(G, w) := walk_body P dt (call_s P dt stop d) (body h) i (map fst (params h)) G w in
          let w := close_blk i w in with_alt (Catch i (ffid G) None (fpos w)) w
      (* (10) a call makes no other dependence in its caller *)
      | 0 => with_E (s10_routes (s12_routes h) A R) w
      end in
    let w := tickw w in
    let w := with_C (mkC R t (inr (Some (fpos w))) None) w in
    fold_left (recv_one R) dsts (fr_call F, w)
  end.
(** the two judgements of the rule.  [inline]: the callee is unfolded where the unfolding ends; else it is judged by its signature alone *)
Definition call_f (P:prog) (dt:nat -> bool) (inline:bool) : nat -> caller := call_s P dt (if inline then st_inl else st_sig).

(** what one receiver, one returned leaf keeps, the list of them keeps *)
Lemma recvs_inv : forall (Q:frame*facts -> Prop) R, (forall Fw x, Q Fw -> Q (recv_one R Fw x)) -> forall l Fw, Q Fw -> Q (fold_left (recv_one R) l Fw).
Proof. intros Q R S. induction l as [|x r IH]; intros Fw H; [exact H|]. cbn [fold_left]. apply IH, S, H. Qed.
Lemma rets_inv : forall (Q:facts -> Prop) F b, (forall w iv, Q w -> Q (ret_one F b w iv)) -> forall l w, Q w -> Q (fold_left (ret_one F b) l w).
Proof. intros Q F b S. induction l as [|x r IH]; intros w H; [exact H|]. cbn [fold_left]. apply IH, S, H. Qed.

(** (11),(13) a body judged by itself: each parameter holds what its argument holds; an evaluation root has no parameters.
    -> the facts, and the arguments and result as the caller sees them *)
Definition facts_of (P:prog) (dt:nat -> bool) (inline:bool) (g:fn) : facts * list (nat*hid) * hid :=
  let R := HRet in
  let w := open_blk None false 1 facts0 in
  let w := with_C (mkC R 0 (inr None) None) (with_C (mkC HStat 0 (inr None) None) w) in
  let F := new_fr P g 0 (Some R) [fname g] (0,0) in
  let '(F, w) := declare_params P g 0 F w in
  let A := map (fun p => (fst p, HArg 0 0 (fst p))) (filter (fun p => holder_ (snd p)) (params g)) in
  let w := fold_left (fun w pa => let w := with_C (mkC (snd pa) 0 (inr None) None) w in
                                  with_E (s3_copy (nodes (snd pa)) (vnodes F (fst pa))) w) A w in
  let '(F, w) := walk_body P dt (call_f P dt inline (length P)) (body g) 0 (map fst (params g)) F w in
  (close_blk 0 w, A, R).

(** (11) the caller can see what arguments hold and what is behind it, what immortal objects hold, and the result *)
Definition seen_of (h:hid) : list node := nodes h ++ [ins_ (V h 1); down_ (V h 1); ins_ (V h 2); down_ (V h 2)].
Definition s11_visible (A:list (nat*hid)) (R:hid) : list node := flat_map seen_of (HStat :: map snd A ++ [R]).
Definition seen_edges (A:list (nat*hid)) (R:hid) : list edge :=
  flat_map (fun h => ins_edges (V h 1) ++ down_edges (V h 1) ++ ins_edges (V h 2) ++ down_edges (V h 2)) (HStat :: map snd A ++ [R]).

(* ====================================================================================================================================
   THE RULE over the facts
   ==================================================================================================================================== *)
Definition edge_rel (E:list edge) (a b:node) : Prop := In (a,b) E.
(** (3) every reference depends on itself and dependence is transitive: the least relation; [depends E a b]: [b] depends on [a] *)
Definition depends (E:list edge) : node -> node -> Prop := clos_refl_trans node (edge_rel E).
(** the end of a lifetime: (position or for ever, place of declaration) *)
Definition lend_ := (option nat * option nat)%type.
Definition cov_end (w:facts) (c:cover) : lend_ := (match chi_blk c with inl i => Some (be (blook w i)) | inr e => e end, cseq c).
Definition cov_lo (c:cover) : nat := clo c.
(** [k1] ends after [k2]: later position, or in the same block declared earlier (ends in reverse order of declaration) *)
Definition later (k1 k2:lend_) : bool :=
  let '(e1,s1) := k1 in let '(e2,s2) := k2 in
  match e1, e2 with
  | None, None => false | None, Some _ => true | Some _, None => false
  | Some a, Some b => Nat.ltb b a || (Nat.eqb a b && match s1, s2 with Some x, Some y => Nat.ltb x y | Some _, None => true | None, _ => false end)
  end.
Definition reaches (e:option nat) (a:nat) : bool := match e with None => true | Some x => Nat.leb a x end.
(** [c] is a lifetime of an object that holds, or has behind it, a reference depending on the node [n] *)
Definition dep_cover (w:facts) (n:node) (c:cover) : Prop := In c (fC w) /\ exists m, depends (fE_ w) n m /\ In m (nodes (chid c)).
(** the blocks from [i] outwards *)
Fixpoint ancestors (w:facts) (fuel i:nat) : list nat :=
  match fuel with
  | 0 => []
  | S f => i :: match bpar (blook w i) with Some p => ancestors w f p | None => [] end end.
Definition blocks_of (w:facts) (i:nat) : list nat := ancestors w (S (fnblk w)) i.
Definition within_ (w:facts) (x b:nat) : bool := smem_ b (blocks_of w x).
Definition born_within (w:facts) (h:hold) (b:nat) : bool := match hborn h with Some (bo,_) => within_ w bo b | None => false end.
(** the traces (§2.4), on positions.  [left w p]: at [p] control leaves, or stops *)
Definition left (w:facts) (p:nat) : Prop := In (Stop p) (falt w) \/ exists f l, In (Leave p f l) (falt w).
Definition within_b (w:facts) (i p:nat) : Prop := bs (blook w i) <= p <= be (blook w i).
(** where a lap begins: at the first position of the block, or where its first statement, a compound one, may go too *)
Definition enters (w:facts) (b q:nat) : Prop :=
  q = bs (blook w b) \/ (In (Also (pred (bs (blook w b))) q) (falt w) \/ In (Goto (pred (bs (blook w b))) q) (falt w)) /\ within_b w b q.
(** one step.  A new lap of a loop that contains [a] is (6)'s and none here *)
Inductive goes (w:facts) (a:nat) : nat -> nat -> Prop :=
| g_next : forall p, p < fpos w -> ~ left w p -> (forall q, ~ In (Goto p q) (falt w)) -> goes w a p (S p)
| g_also : forall p q, In (Also p q) (falt w) -> ~ left w p -> goes w a p q
| g_goto : forall p q, In (Goto p q) (falt w) -> ~ left w p -> goes w a p q
| g_leave : forall p f l i l' q, In (Leave p f l) (falt w) -> In (Catch i f l' q) (falt w) -> l' = l \/ l' = None -> within_b w i p -> goes w a p q
| g_lap : forall b q, bloop (blook w b) = true -> ~ left w (be (blook w b)) -> ~ within_b w b a -> enters w b q -> goes w a (be (blook w b)) q.
(** some trace leads from [p] to [a], in no new lap of a loop that contains [a] *)
Definition leads (w:facts) (p a:nat) : Prop := clos_refl_trans nat (goes w a) p a.
(** (6) still used by a further lap: a reference made in a loop from a locus that starts outside it is still used at a point of the loop where a
    holder is there that lasts beyond the lap, some trace leading from the making to the end of the lap and on (M.4.2.4) *)
Definition s6_carried (w:facts) (h:hold) (b:nat) : Prop :=
  In b (blocks_of w (hblk h)) /\ bloop (blook w b) = true /\ born_within w h b = false /\ leads w (hpos h) (be (blook w b)) /\ ~ left w (be (blook w b)) /\
  exists c, dep_cover w (hnode h) c /\ (cov_lo c < bs (blook w b) \/ reaches (fst (cov_end w c)) (S (be (blook w b))) = true).
(** (5) a reference is still used at a point where some holder holds, or has behind it, a reference depending on it, the point being reachable
    from the expression that makes it (§8.1.2) *)
Definition holds_at (w:facts) (h:hold) (a:nat) : Prop :=
  exists c, dep_cover w (hnode h) c /\ cov_lo c <= a /\ reaches (fst (cov_end w c)) a = true.
Definition s5_live (w:facts) (h:hold) (a:nat) : Prop :=
  hpos h <= a /\ (a <= hpos h \/ holds_at w h a).
Definition still_used (w:facts) (h:hold) (a:nat) : Prop :=
  (s5_live w h a /\ leads w (hpos h) a) \/ exists b, s6_carried w h b /\ bs (blook w b) <= a <= be (blook w b) /\ holds_at w h a.
(** every object that holds the reference has ended when the object [o] ends: its destructor comes after them *)
Definition ended_before (w:facts) (h:hold) (o:nat*nat) : Prop :=
  let k := (Some (be (blook w (fst o))), Some (snd o)) in
  forall c, dep_cover w (hnode h) c -> later k (cov_end w c) = true.
(** (7) while a reference is still used nothing disturbs it: a transfer from an overlapping locus disturbs a reference, a store into such a locus
    disturbs an exclusive one, and making a reference from such a locus disturbs where one of the two is exclusive (§8.1.2).  The evaluation
    that makes a reference does not disturb it. *)
Definition storing (k:kd) : bool := match k with KX | KM | KN => true | _ => false end.   (* exclusive, or permits stores *)
Definition one_exclusive (new old:kd) : bool := kx new || kx old.
Lemma one_exclusive_true : forall new old, one_exclusive new old = true -> kx new = true \/ kx old = true.
Proof. intros new old H. apply orb_prop in H. exact H. Qed.
(** does an access of mode [m] disturb a reference of tribe [old] *)
Definition clash (m:mode) (old:kd) : bool :=
  match m with
  | MR => false
  | MW => kx old
  | MV => true
  | MS => one_exclusive KS old
  | MM => one_exclusive KM old
  | MX => one_exclusive KX old
  end.
Definition disturbs (w:facts) (h:hold) (i:nat) (a:access) : Prop :=
  s4_overlap (abase a) (apath a) (hbase h) (hpath h) = true /\
  still_used w h (apos a) /\
  (hown h < i \/ exists b, s6_carried w h b) /\
  clash (amode a) (htr h) = true /\
  (forall o, alook_ (fend w) i = Some o -> ~ ended_before w h o).
(** (8) no holder holds, or has behind it, a reference tethered to another object when that object is destroyed; an object that is never
    destroyed ([stay_mark]) asks nothing *)
Definition dangles (w:facts) (h:hold) : Prop :=
  match hborn h with
  | Some (bo, so) =>
      ~ In star (hpath h) /\ ~ In (stay_mark (bo, so)) (falt w) /\
      exists c, dep_cover w (hnode h) c /\ later (cov_end w c) (Some (be (blook w bo)), Some so) = true
  | None => False end.
Definition s7_s8_ok (w:facts) : Prop :=
  fbad w = false /\
  forall h, In h (fH w) -> ~ dangles w h /\ forall i a, nth_error (fA w) i = Some a -> ~ disturbs w h i a.
(** (11) wherever the body makes one thing that the caller can see depend on another, the routes make it depend on it too *)
Definition s11_routes_ok (g:fn) (w:facts) (A:list (nat*hid)) (R:hid) : Prop :=
  forall s t, In s (s11_visible A R) -> In t (s11_visible A R) ->
    depends (fE_ w ++ seen_edges A R) s t -> depends (seen_edges A R ++ s10_routes (s12_routes g) A R) s t.
(** one frame: a body judged by itself; [root]: it is the evaluation root (no routes to honour) *)
Definition frame_ok (P:prog) (dt:nat -> bool) (inline root:bool) (g:fn) : Prop :=
  let '(w,A,R) := facts_of P dt inline g in
  s7_s8_ok w /\ (root = false -> s11_routes_ok g w A R).

(* ---------- which frames ---------- *)
Fixpoint st_calls (s:stmt) : list nat :=
  let go := fix go (l:list stmt) : list nat := match l with [] => [] | x::r => st_calls x ++ go r end in
  match s with SCall _ g _ => [g] | SIf a b => go a ++ go b | SLoop b | SBlk b | SLab _ b => go b | _ => [] end.
Definition fn_calls (g:fn) : list nat := flat_map st_calls (body g).
(** the subroutines reached from [seen] *)
Fixpoint reach_fns (P:prog) (fuel:nat) (seen todo:list nat) : list nat :=
  match fuel with
  | 0 => seen
  | S f => match todo with
           | [] => seen
           | g :: r => if smem_ g seen then reach_fns P f seen r
                       else reach_fns P f (seen ++ [g]) (r ++ match find_fn P g with Some h => fn_calls h | None => [] end)
           end end.
Definition call_count (P:prog) : nat := fold_right (fun g n => length (fn_calls g) + n) 0 P.
Definition reachable (P:prog) (g:nat) : list nat := reach_fns P (S (length P + call_count P + length P)) [] [g].
Definition res_prog (P:prog) : prog := map resolve_fn P.

(** The rule, modular: every subroutine reached from the root is accepted by itself *)
Definition accepted (P:prog) (dt:nat -> bool) (entry:nat) : Prop :=
  forall n, In n (reachable (res_prog P) entry) ->
    match find_fn (res_prog P) n with
    | Some g => frame_ok (res_prog P) dt false (Nat.eqb n entry) g
    | None => False end.

(** the subroutines that stay calls in the unfolding of the root: the unfolding would not end *)
Fixpoint kept (P:prog) (depth:nat) (stack:list nat) (g:fn) : list nat :=
  match depth with
  | 0 => fn_calls g
  | S d => flat_map (fun n => if smem_ n stack then [n]
                              else match find_fn P n with Some h => kept P d (n :: stack) h | None => [] end) (fn_calls g) end.
(** The rule on the unfolded programme (the inline judgement): the root unfolded, and what stays a call judged by itself *)
Definition accepted_inline (P:prog) (dt:nat -> bool) (entry:nat) : Prop :=
  match find_fn (res_prog P) entry with
  | None => False
  | Some m =>
    frame_ok (res_prog P) dt true true m /\
    forall k, In k (kept (res_prog P) (length P) [entry] m) -> forall n, In n (reachable (res_prog P) k) ->
      match find_fn (res_prog P) n with
      | Some g => frame_ok (res_prog P) dt false (Nat.eqb n entry) g
      | None => False end
  end.
End WithTable.

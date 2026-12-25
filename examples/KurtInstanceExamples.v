(** KurtInstanceExamples.v -- [KurtDecide.decided] on a programme: generic subroutines at arguments that hold no reference, one, or several, [$] included;
    a shared reference to a value of a type parameter; a method of a protocol, provided by another subroutine for each argument; and a pointer to a
    subroutine whose type names a type parameter.
      [struct box[A] { val: A }]   [struct pair[A, B] { a: A, b: B }]   [struct none {}]
      [proto pass { fn pass(self) -> selftype routes(self -> return); }]
      [fn wrap[T](x: T) -> box[T] routes(x -> return) { return box { x }; }]
      [fn both[U, V](x: U, y: V) -> pair[box[U], V] routes(x -> return, y -> return) { return pair { wrap(x), y }; }]
      [fn look[A](b: &box[A]) {}]
      [impl pass for $mut int { fn pass(self) -> $mut int routes(self -> return) { return self; } }]
      [impl pass for pair[int, $mut int] { fn pass(self) -> pair[int, $mut int] routes(self -> return) { let o = self; return o; } }]
      [fn use[W: pass](x: W) -> W routes(x -> return) { let o = box { x }; look(&o); let v = o.val; return v.pass(); }]
      [fn app[X](h: fn(X) -> X routes(0 -> return), x: X) -> X routes(x -> return) { return h(x); }]
    At [$mut int] the body of [use] has a [&box[$mut int]], which no text of Kurt can write (specification 8.1). *)
From Stdlib Require Import List Arith Bool PeanoNat Lia.
From Stdlib Require Cantor.
From Staccato Require Import Syntax Sem Rule Check Wf CallContract Trace TraceSem Honest Prefix InstanceWrite InstanceWritten KurtTypes KurtInstances KurtTable KurtDecide Indirect.
Import ListNotations.
Definition fld (d:nat) : list (nat*kty) := match d with 1 => [(1, KPar 0)] | 2 => [(1, KPar 0); (2, KPar 1)] | _ => [] end.
Definition cp (_:nat) := false.
Definition T_ := KPar 10.  Definition U_ := KPar 20.  Definition V_ := KPar 21.  Definition S_ := KPar 30.  Definition A_ := KPar 50.  Definition W_ := KPar 40.  Definition X_ := KPar 60.
Definition Sh := KRef KS KDat.  Definition Ex := KRef KX KDat.  Definition No := KStr 3 [].
Definition box a := KStr 1 [a].  Definition pair_ a b := KStr 2 [a; b].
Definition two := pair_ KDat Ex.
Definition tys : list kty := [KDat; Sh; Ex; No; two; T_; U_; V_; S_; A_; W_; X_; box T_; box U_; box A_; box W_; box KDat; box Sh; box Ex; box two; pair_ (box U_) V_; pair_ (box KDat) Ex; pair_ (box two) No;
  KRef KS (box A_); KRef KS (box W_); KRef KS (box Ex); KRef KS (box two)].
Definition tys_ok : tab_ok fld cp tys = true. Proof. vm_cast_no_check (eq_refl true). Qed.
#[local] Instance tb : Table := tab fld cp tys tys_ok.
Abbreviation C := (cell_ tys).
Abbreviation L := (lty (cell_ tys) (str_ tys) (pst_ tys) cp dat_).
Definition pn (p i:nat) : nat := Cantor.to_nat (p,i).
Definition enc (v i:nat) : nat := 2 * Cantor.to_nat (v,i).
Definition mv (x:nat) : nat := fst (Cantor.of_nat (Nat.div2 x)).
Definition ix (x:nat) : nat := snd (Cantor.of_nat (Nat.div2 x)).
Lemma pn_inj : forall p i q j, pn p i = pn q j -> p = q /\ i = j.
Proof. intros p i q j E. unfold pn in E. apply Cantor.to_nat_inj in E. injection E as -> ->. auto. Qed.
Lemma enc_mv : forall v i, mv (enc v i) = v. Proof. intros. unfold mv, enc. rewrite Nat.div2_double, Cantor.cancel_of_to. reflexivity. Qed.
Lemma enc_ix : forall v i, ix (enc v i) = i. Proof. intros. unfold ix, enc. rewrite Nat.div2_double, Cantor.cancel_of_to. reflexivity. Qed.
Lemma enc_st : forall v i, isstatn (enc v i) = false.
Proof. intros. unfold isstatn, enc. apply Nat.eqb_neq. intro E. pose proof (Nat.div_mod (2 * Cantor.to_nat (v,i)) 1000 ltac:(lia)) as D. rewrite E in D. lia. Qed.
Definition to (i:nat) (t:kty) (j:nat) : kty := if Nat.eqb j i then t else KPar j.
Definition wrap : gsub := mkG [(0, T_)] (Some (box T_)) [(SlP 0 0, SlRet 0)] [SRet [pn 0 0]; SKill (pn 0 0)] [].
Definition both : gsub := mkG [(0, U_); (1, V_)] (Some (pair_ (box U_) V_)) [(SlP 0 0, SlRet 0); (SlP 1 0, SlRet 0)]
  [SDecl 60 (L (box U_)); SCall [60] 900 [pn 0 0]; SKill (pn 0 0); SRet [60; pn 1 0]; SKill 60; SKill (pn 1 0)] [(900, (0, to 10 U_))].
(** the method of the protocol, [selftype] being a type parameter; it is the type of the pointer that [app] takes too *)
Definition pass : gsub := mkG [(0, S_)] (Some S_) [(SlP 0 0, SlRet 0)] [] [].
Definition look : gsub := mkG [(0, KRef KS (box A_))] None [] [] [].
Definition pass_ex : gsub := mkG [(0, Ex)] (Some Ex) [(SlP 0 0, SlRet 0)] [SRet [pn 0 0]; SKill (pn 0 0)] [].
Definition pass_two : gsub := mkG [(0, two)] (Some two) [(SlP 0 0, SlRet 0)]
  [SObj 151 (TSt (C Ex)); SStore (PObj 151 [1]) (pn 0 1); SKill (pn 0 1); SDecl 60 (L Ex); SLoad 60 (PObj 151 [1]); SRet [pn 0 0; 60]; SKill 60] [].
Definition use : gsub := mkG [(0, W_)] (Some W_) [(SlP 0 0, SlRet 0)]
  [SObj 151 (TSt (C (box W_))); SStore (PObj 151 [1; 1; 1]) (pn 0 0); SKill (pn 0 0); SDecl 60 (L (KRef KS (box W_))); SRef 60 KS (PObj 151 []); SCall [] 901 [60]; SKill 60;
   SDecl 61 (L W_); SLoad 61 (PObj 151 [1; 1; 1]); SDecl 62 (L W_); SCall [62] 900 [61]; SKill 61; SRet [62]; SKill 62] [(900, (2, to 30 W_)); (901, (3, to 50 W_))].
Definition app : gsub := mkG [(0, KDat); (1, X_)] (Some X_) [(SlP 1 0, SlRet 0)] [SDecl 60 (L X_); SCall [60] 900 [pn 1 0]; SKill (pn 1 0); SRet [60]; SKill 60] [(900, (2, to 30 X_))].
Definition GL : list gsub := [wrap; both; pass; look; pass_ex; pass_two; use; app].
Definition J (k:nat) : bool := negb (Nat.eqb k 2).
Definition uv (u v:kty) (i:nat) : kty := match i with 20 => u | 21 => v | _ => KPar i end.
Definition by_ (a b c:nat) : nat := match c with 900 => a | 901 => b | _ => c end.
Definition IL : list ent := [mkE 1001 0 (to 10 KDat) (by_ 0 0); mkE 1002 1 (uv KDat Ex) (by_ 1001 0); mkE 1003 0 (to 10 two) (by_ 0 0); mkE 1004 1 (uv two No) (by_ 1003 0); mkE 1005 0 (to 10 Sh) (by_ 0 0);
  mkE 1006 3 (to 50 Ex) (by_ 0 0); mkE 1007 3 (to 50 two) (by_ 0 0); mkE 1008 4 KPar (by_ 0 0); mkE 1009 5 KPar (by_ 0 0);
  mkE 1010 6 (to 40 Ex) (by_ 1008 1006); mkE 1011 6 (to 40 two) (by_ 1009 1007); mkE 1012 7 (to 60 Ex) (by_ 1013 0)].
(** the dispatcher of the pointer type [fn($mut int) -> $mut int routes(0 -> return)]; the pointer can hold [pass] of [$mut int] or [use] at it *)
Definition OL : list (fn * (nat -> list nat)) := [(dispatcher (mkPT 1013 [L Ex] (Some (L Ex)) (Some [(SlP 1 0, SlRet 0)]) [1008; 1010]), fun _ => [1])].
Definition main_ : fn := mkFn' 1 [] None (Some [])
  [SObj 151 (TSt (C KDat)); SObj 152 (TSt (C KDat)); SObj 153 (TSt (C KDat)); SDecl 61 (L KDat); SRaw 61 dat_; SDecl 62 (L Ex); SRef 62 KX (PObj 151 []);
   SDecl 63 (L (pair_ (box KDat) Ex)); SDecl 64 (L Ex); SCall [63; 64] 1002 [61; 62]; SKill 62; SDecl 65 (L KDat); SRaw 65 dat_; SStore (PThru 64 [1]) 65;
   SDecl 66 (L Ex); SRef 66 KX (PObj 152 []); SDecl 67 (L (pair_ (box two) No)); SDecl 68 (L Ex); SDecl 69 (L No); SCall [67; 68; 69] 1004 [61; 66; 65]; SKill 66; SStore (PThru 68 [1]) 65;
   SStore (PObj 153 [1]) 65; SDecl 70 (L Sh); SRef 70 KS (PObj 153 []); SDecl 71 (L (box Sh)); SCall [71] 1005 [70]; SRead (PThru 71 [1]);
   SDecl 72 (L Ex); SCall [72] 1010 [64]; SKill 64; SStore (PThru 72 [1]) 65; SDecl 73 (L two); SDecl 74 (L Ex); SCall [73; 74] 1011 [65; 68]; SKill 68; SStore (PThru 74 [1]) 65;
   SDecl 75 (L Ex); SCall [75] 1012 [65; 72]; SKill 72; SStore (PThru 75 [1]) 65] true.
Abbreviation P_ := (whole_ fld cp tys tys_ok pn enc mv ix GL main_ IL OL).
Lemma decided_ : all_b fld cp tys tys_ok pn enc mv ix GL J main_ IL OL = true. Proof. vm_cast_no_check (eq_refl true). Qed.
Theorem P_accepted : check_module P_ no_dtor 1 = None.
Proof. refine (proj2 (decided fld cp tys tys_ok _ pn enc mv ix pn_inj enc_mv enc_ix enc_st GL J main_ IL OL decided_)). intros [|[|[|d]]]; (split; [repeat constructor; cbn; intuition discriminate|intros ft I E]); cbn in I; intuition (subst; discriminate). Qed.
Theorem P_safe : forall fuel chs n, honest_tr (firstn n (tr_of P_ 1 fuel chs)) -> safe_tr (firstn n (tr_of P_ 1 fuel chs)).
Proof. intros fuel chs n. apply prefix_soundness; [vm_cast_no_check (eq_refl true)|exact P_accepted]. Qed.
Example P_runs : honest_b P_ 1 200 [] = true /\ fst (run P_ 1 200 []) <> None. Proof. split; [vm_cast_no_check (eq_refl true)|vm_compute; discriminate]. Qed.
(** the types that a text cannot write are there *)
Example has_shared : wf_ty (L (KRef KS (box Ex))) = false /\ In (KRef KS (box Ex)) tys. Proof. split; [vm_compute; reflexivity|vm_compute; tauto]. Qed.

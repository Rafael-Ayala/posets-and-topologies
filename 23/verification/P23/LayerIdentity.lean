import P23.Defs

/-!
# The layer identity `(k + 1) * L (n + 1) (k + 1) = (n + 1) * A k n`

`L n k` is the number of strict partial orders on `Fin n` with exactly `k` minimal points and
`A k n` is the number of pairs (strict partial order on `Fin n`, `k`-element antichain of it).

## Structure of the proof

Fix a finite type `Y` and add one extra point: the ground set is `Option Y`, the extra point is
`none`.  The heart of the proof is the bijection `P23.minEquiv` between

* (a) strict partial orders `R` on `Option Y` in which `none` is minimal, and
* (b) pairs `(Q, S)` with `Q` a strict partial order on `Y` and `S` an antichain of `Q`,

under which the minimal points of `R` are `none` together with the points of `S`
(`P23.minSet_eq`).  It is the composition of three bijections through the auxiliary type
`P23.UpCut Y` of orders on `Y` together with an up-closed subset (given by its indicator):

1. `P23.optionEquiv`: `R ↦ (R restricted to Y, the set of points above none)`;
2. `P23.flipEquiv`: the *cut-flip* `(P, U) ↦ (P', Y \ U)`, an involution.  `P'` agrees with `P`
   inside `U` and inside `I = Y \ U`, and on cross pairs `u ∈ U`, `i ∈ I` it puts `u <' i` if and
   only if not `i < u`; no point of `I` is put below a point of `U`;
3. `P23.antichainEquiv`: `(Q, I) ↦ (Q, minimal points of I)`, with inverse
   `(Q, S) ↦ (Q, up-closure of S)`.  This is the only place where finiteness is used.

The counting part (`P23.sum_card_isMin`, `P23.card_isMin_eq_Acount`) sums over the points
`x : Fin (n + 1)`: pairs `(R, x)` with `x` minimal in `R` and `R` having `k + 1` minimal points
are counted in two ways, and `Fin (n + 1)` with `x` removed is identified with `Fin n` by
`finSuccEquiv' x : Fin (n + 1) ≃ Option (Fin n)`.
-/

namespace P23

variable {Y : Type*}

/-! ## Orders with an up-closed set -/

/-- A strict partial order `ord` on `Y` together with an up-closed subset of `Y`, given by its
indicator function `cut`. -/
@[ext]
structure UpCut (Y : Type*) where
  /-- The order. -/
  ord : SPO Y
  /-- The indicator function of the up-closed set. -/
  cut : Y → Bool
  /-- The set is up-closed. -/
  up : ∀ a b, ord.lt a b = true → cut a = true → cut b = true

/-! ## Step 1: a minimal point and the set of points above it -/

/-- Restriction of a strict partial order on `Option Y` to `Y`. -/
def SPO.restrictSome (R : SPO (Option Y)) : SPO Y where
  lt a b := R.lt (some a) (some b)
  irrefl _ := R.irrefl _
  trans _ _ _ := R.trans _ _ _

/-- The relation of `UpCut.toOption`: the new point `none` is put below exactly the points of the
up-closed set, and nothing is below `none`. -/
def UpCut.optLt (p : UpCut Y) : Option Y → Option Y → Bool
  | none, none => false
  | none, some b => p.cut b
  | some _, none => false
  | some a, some b => p.ord.lt a b

/-- Add a new minimal point `none` below exactly the points of the up-closed set. -/
def UpCut.toOption (p : UpCut Y) : SPO (Option Y) where
  lt := p.optLt
  irrefl := by
    rintro (_ | a)
    · rfl
    · exact p.ord.irrefl a
  trans := by
    rintro (_ | a) (_ | b) (_ | c) h1 h2
    · exact h1
    · exact absurd h1 Bool.false_ne_true
    · exact absurd h2 Bool.false_ne_true
    · exact p.up b c h2 h1
    · exact h2
    · exact absurd h1 Bool.false_ne_true
    · exact h2
    · exact p.ord.trans a b c h1 h2

/-- Strict partial orders on `Option Y` in which `none` is minimal are the same as strict partial
orders on `Y` together with an up-closed set (the set of points above `none`). -/
def optionEquiv : {R : SPO (Option Y) // R.IsMin none} ≃ UpCut Y where
  toFun R :=
    { ord := R.1.restrictSome
      cut := fun a => R.1.lt none (some a)
      up := fun a b h1 h2 => R.1.trans none (some a) (some b) h2 h1 }
  invFun p := ⟨p.toOption, fun y => by cases y <;> rfl⟩
  left_inv R := by
    apply Subtype.ext
    apply SPO.ext
    funext a b
    rcases a with _ | a <;> rcases b with _ | b
    · exact (R.1.irrefl none).symm
    · rfl
    · exact (R.2 (some a)).symm
    · rfl
  right_inv _ := rfl

/-! ## Step 2: the cut-flip -/

/-- The Boolean fact behind the transitivity of the cut-flip (a finite case check). -/
theorem flip_trans_aux : ∀ ca cb cd pab pbd pad pda pdb pba : Bool,
    (pab = true → pbd = true → pad = true) →
    (pda = true → pab = true → pdb = true) →
    (pbd = true → pda = true → pba = true) →
    ((ca == cb && pab) || (ca && !cb && !pba)) = true →
    ((cb == cd && pbd) || (cb && !cd && !pdb)) = true →
    ((ca == cd && pad) || (ca && !cd && !pda)) = true := by
  decide

/-- The cut-flip of a strict partial order `P` along a subset `U` with indicator `c`.
The order is kept inside `U` and inside the complement `I` of `U`.  For `u ∈ U` and `i ∈ I`,
`u` is put below `i` if and only if `i` was not below `u`; and no point of `I` is put below a
point of `U`.  This is a strict partial order for every `c`. -/
def SPO.flip (P : SPO Y) (c : Y → Bool) : SPO Y where
  lt a b := (c a == c b && P.lt a b) || (c a && !c b && !P.lt b a)
  irrefl a := by simp [P.irrefl]
  trans a b d :=
    flip_trans_aux (c a) (c b) (c d) (P.lt a b) (P.lt b d) (P.lt a d) (P.lt d a) (P.lt d b)
      (P.lt b a) (P.trans a b d) (P.trans d a b) (P.trans b d a)

theorem SPO.flip_lt (P : SPO Y) (c : Y → Bool) (a b : Y) :
    (P.flip c).lt a b = ((c a == c b && P.lt a b) || (c a && !c b && !P.lt b a)) := rfl

/-- The cut-flip on orders with an up-closed set: the order is flipped along the set, and the
complement of the set (which is up-closed in the new order) becomes the new set. -/
def UpCut.flip (p : UpCut Y) : UpCut Y where
  ord := p.ord.flip p.cut
  cut a := !p.cut a
  up a b := by
    rw [SPO.flip_lt]
    cases p.cut a <;> cases p.cut b <;> simp

theorem UpCut.flip_cut (p : UpCut Y) (a : Y) : p.flip.cut a = !p.cut a := rfl

theorem UpCut.flip_ord_lt (p : UpCut Y) (a b : Y) :
    p.flip.ord.lt a b =
      ((p.cut a == p.cut b && p.ord.lt a b) || (p.cut a && !p.cut b && !p.ord.lt b a)) := rfl

/-- The cut-flip is an involution. -/
theorem UpCut.flip_flip (p : UpCut Y) : p.flip.flip = p := by
  refine UpCut.ext (SPO.ext ?_) ?_
  · funext a b
    have h := p.up a b
    rw [UpCut.flip_ord_lt, UpCut.flip_ord_lt, UpCut.flip_ord_lt, UpCut.flip_cut, UpCut.flip_cut]
    revert h
    cases p.cut a <;> cases p.cut b <;> cases p.ord.lt a b <;> cases p.ord.lt b a <;> simp
  · funext a
    rw [UpCut.flip_cut, UpCut.flip_cut, Bool.not_not]

/-- The cut-flip as a bijection. -/
def flipEquiv : UpCut Y ≃ UpCut Y where
  toFun := UpCut.flip
  invFun := UpCut.flip
  left_inv := UpCut.flip_flip
  right_inv := UpCut.flip_flip

/-! ## Step 3: up-closed sets and antichains -/

/-- The up-closure of a finite set `S` in `Q`, as an indicator function: the points that are
equal to or above some point of `S`. -/
def SPO.upClosure [DecidableEq Y] (Q : SPO Y) (S : Finset Y) (a : Y) : Bool :=
  decide (∃ s ∈ S, s = a ∨ Q.lt s a = true)

theorem SPO.upClosure_eq_true [DecidableEq Y] (Q : SPO Y) (S : Finset Y) (a : Y) :
    Q.upClosure S a = true ↔ ∃ s ∈ S, s = a ∨ Q.lt s a = true := by
  simp [SPO.upClosure]

/-- A strict partial order with the up-closure of a finite set. -/
def SPO.toUpCut [DecidableEq Y] (Q : SPO Y) (S : Finset Y) : UpCut Y where
  ord := Q
  cut := Q.upClosure S
  up a b hab ha := by
    rw [SPO.upClosure_eq_true] at ha ⊢
    obtain ⟨s, hs, h⟩ := ha
    refine ⟨s, hs, Or.inr ?_⟩
    rcases h with h | h
    · rw [h]; exact hab
    · exact Q.trans s a b h hab

/-- The minimal points of the up-closed set of an `UpCut`. -/
def UpCut.minFinset [Fintype Y] (p : UpCut Y) : Finset Y :=
  Finset.univ.filter fun a => p.cut a = true ∧ ∀ b, p.ord.lt b a = true → p.cut b = false

theorem UpCut.mem_minFinset [Fintype Y] (p : UpCut Y) (a : Y) :
    a ∈ p.minFinset ↔ p.cut a = true ∧ ∀ b, p.ord.lt b a = true → p.cut b = false := by
  simp [UpCut.minFinset]

/-- The minimal points of an up-closed set form an antichain. -/
theorem UpCut.isAntichain_minFinset [Fintype Y] (p : UpCut Y) :
    p.ord.IsAntichain p.minFinset := by
  intro a ha b hb
  rw [UpCut.mem_minFinset] at ha hb
  cases h : p.ord.lt a b
  · rfl
  · have h' := hb.2 a h
    rw [ha.1] at h'
    exact absurd h' Bool.false_ne_true.symm

/-- An antichain is the set of minimal points of its up-closure. -/
theorem SPO.minFinset_toUpCut [Fintype Y] [DecidableEq Y] (Q : SPO Y) (S : Finset Y)
    (hS : Q.IsAntichain S) : (Q.toUpCut S).minFinset = S := by
  ext a
  rw [UpCut.mem_minFinset]
  change (Q.upClosure S a = true ∧ ∀ b, Q.lt b a = true → Q.upClosure S b = false) ↔ a ∈ S
  constructor
  · rintro ⟨h1, h2⟩
    rw [SPO.upClosure_eq_true] at h1
    obtain ⟨s, hs, h | h⟩ := h1
    · rw [← h]; exact hs
    · have h3 := h2 s h
      rw [(Q.upClosure_eq_true S s).2 ⟨s, hs, Or.inl rfl⟩] at h3
      exact absurd h3 Bool.false_ne_true.symm
  · intro ha
    refine ⟨(Q.upClosure_eq_true S a).2 ⟨a, ha, Or.inl rfl⟩, fun b hb => ?_⟩
    cases h : Q.upClosure S b
    · rfl
    · rw [SPO.upClosure_eq_true] at h
      obtain ⟨s, hs, h' | h'⟩ := h
      · have h3 := hS s hs a ha
        rw [h', hb] at h3
        exact absurd h3 Bool.false_ne_true.symm
      · have h3 := hS s hs a ha
        rw [Q.trans s b a h' hb] at h3
        exact absurd h3 Bool.false_ne_true.symm

/-- Finite descent: every point of the up-closed set is equal to or above a minimal point of the
set.  (This is the only place where finiteness of `Y` is used.) -/
theorem UpCut.exists_min_le [Fintype Y] (p : UpCut Y) (a : Y) (ha : p.cut a = true) :
    ∃ s ∈ p.minFinset, s = a ∨ p.ord.lt s a = true := by
  revert ha
  refine p.ord.wellFounded.induction
    (C := fun a => p.cut a = true → ∃ s ∈ p.minFinset, s = a ∨ p.ord.lt s a = true) a ?_
  intro a ih ha
  by_cases hmin : ∀ b, p.ord.lt b a = true → p.cut b = false
  · exact ⟨a, (p.mem_minFinset a).2 ⟨ha, hmin⟩, Or.inl rfl⟩
  · simp only [not_forall, Bool.not_eq_false] at hmin
    obtain ⟨b, hb, hcb⟩ := hmin
    obtain ⟨s, hs, h⟩ := ih b hb hcb
    refine ⟨s, hs, Or.inr ?_⟩
    rcases h with h | h
    · rw [h]; exact hb
    · exact p.ord.trans s b a h hb

/-- An up-closed set is the up-closure of the set of its minimal points. -/
theorem UpCut.upClosure_minFinset [Fintype Y] [DecidableEq Y] (p : UpCut Y) :
    p.ord.upClosure p.minFinset = p.cut := by
  funext a
  rw [Bool.eq_iff_iff, SPO.upClosure_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    have hs' := ((p.mem_minFinset s).1 hs).1
    rcases h with h | h
    · rw [← h]; exact hs'
    · exact p.up s a h hs'
  · exact p.exists_min_le a

/-- After the cut-flip, the minimal points of the new up-closed set (the complement of the old
one) are the minimal points of the old order that lie outside the old up-closed set. -/
theorem UpCut.mem_minFinset_flip [Fintype Y] (p : UpCut Y) (a : Y) :
    a ∈ p.flip.minFinset ↔ p.cut a = false ∧ ∀ b, p.ord.lt b a = false := by
  rw [UpCut.mem_minFinset]
  simp only [UpCut.flip_cut, UpCut.flip_ord_lt]
  constructor
  · rintro ⟨h0, h⟩
    have h0' : p.cut a = false := by simpa using h0
    refine ⟨h0', fun b => ?_⟩
    have hb := h b
    have hup := p.up b a
    rw [h0'] at hb hup
    revert hb hup
    cases p.cut b <;> cases p.ord.lt b a <;> simp
  · rintro ⟨h0, h⟩
    refine ⟨by simp [h0], fun b => ?_⟩
    rw [h0, h b]
    cases p.cut b <;> simp

/-- Orders with an up-closed set are the same as orders with an antichain: an up-closed set
corresponds to the antichain of its minimal points, an antichain to its up-closure. -/
def antichainEquiv [Fintype Y] [DecidableEq Y] :
    UpCut Y ≃ {q : SPO Y × Finset Y // q.1.IsAntichain q.2} where
  toFun p := ⟨(p.ord, p.minFinset), p.isAntichain_minFinset⟩
  invFun q := q.1.1.toUpCut q.1.2
  left_inv p := UpCut.ext rfl p.upClosure_minFinset
  right_inv q := Subtype.ext (Prod.ext rfl (q.1.1.minFinset_toUpCut q.1.2 q.2))

/-! ## The bijection -/

section Bijection

variable [Fintype Y] [DecidableEq Y]

/-- **The bijection.**  Strict partial orders `R` on `Option Y` in which `none` is minimal
correspond to pairs `(Q, S)` of a strict partial order `Q` on `Y` and an antichain `S` of `Q`.
Under this bijection, the minimal points of `R` are `none` and the points of `S`
(see `minSet_eq`). -/
def minEquiv :
    {R : SPO (Option Y) // R.IsMin none} ≃ {q : SPO Y × Finset Y // q.1.IsAntichain q.2} :=
  optionEquiv.trans (flipEquiv.trans antichainEquiv)

/-- Under `minEquiv`, the minimal points of `R` are `none` and the points of the antichain. -/
theorem minSet_eq (R : {R : SPO (Option Y) // R.IsMin none}) :
    R.1.minSet = Finset.insertNone (minEquiv R).1.2 := by
  ext o
  rcases o with _ | a
  · simp [R.2]
  · rw [Finset.some_mem_insertNone, SPO.mem_minSet]
    change R.1.IsMin (some a) ↔ a ∈ (optionEquiv R).flip.minFinset
    rw [UpCut.mem_minFinset_flip]
    exact Option.forall (p := fun y => R.1.lt y (some a) = false)

/-- Under `minEquiv`, the number of minimal points of `R` is the size of the antichain plus
one. -/
theorem card_minSet (R : {R : SPO (Option Y) // R.IsMin none}) :
    R.1.minSet.card = (minEquiv R).1.2.card + 1 := by
  rw [minSet_eq, Finset.card_insertNone]

/-- The bijection `minEquiv` restricted to orders with `k + 1` minimal points, respectively to
antichains with `k` points. -/
def minEquivCard (k : ℕ) :
    {R : SPO (Option Y) // R.IsMin none ∧ R.minSet.card = k + 1} ≃
      {q : SPO Y × Finset Y // q.2.card = k ∧ q.1.IsAntichain q.2} :=
  (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun R : SPO (Option Y) => R.IsMin none) (fun R => R.minSet.card = k + 1)).symm.trans <|
    (Equiv.subtypeEquiv minEquiv fun R => by rw [card_minSet R, Nat.add_right_cancel_iff]).trans <|
      (Equiv.subtypeSubtypeEquivSubtypeInter
        (fun q : SPO Y × Finset Y => q.1.IsAntichain q.2) (fun q => q.2.card = k)).trans <|
        Equiv.subtypeEquivRight fun _ => and_comm

/-- The number of strict partial orders on `Option Y` with `none` minimal and exactly `k + 1`
minimal points is the number of pairs (order on `Y`, `k`-element antichain). -/
theorem card_isMin_none (k : ℕ) :
    Fintype.card {R : SPO (Option Y) // R.IsMin none ∧ R.minSet.card = k + 1} = Acount Y k :=
  Fintype.card_congr (minEquivCard k)

/-- The same count for any finite type `X` with a chosen point `x`, where `X` minus `x` is
identified with `Y`. -/
theorem card_isMin_eq_Acount {X : Type*} [Fintype X] [DecidableEq X] (e : X ≃ Option Y) (x : X)
    (hx : e x = none) (k : ℕ) :
    Fintype.card {R : SPO X // R.IsMin x ∧ R.minSet.card = k + 1} = Acount Y k := by
  rw [← card_isMin_none k]
  refine Fintype.card_congr (Equiv.subtypeEquiv (SPO.congr e) fun R => ?_)
  rw [← hx, SPO.congr_isMin, SPO.congr_minSet_card]

end Bijection

/-! ## Counting -/

/-- Double counting of the pairs (order with `m` minimal points, one of its minimal points). -/
theorem sum_card_isMin (X : Type*) [Fintype X] [DecidableEq X] (m : ℕ) :
    ∑ x : X, Fintype.card {R : SPO X // R.IsMin x ∧ R.minSet.card = m} = m * Lcount X m := by
  simp only [Fintype.card_subtype, Lcount]
  calc ∑ x : X, (Finset.univ.filter fun R : SPO X => R.IsMin x ∧ R.minSet.card = m).card
      = ∑ x : X, ∑ R : SPO X, if R.IsMin x ∧ R.minSet.card = m then 1 else 0 := by
        simp only [Finset.card_filter]
    _ = ∑ R : SPO X, ∑ x : X, if R.IsMin x ∧ R.minSet.card = m then 1 else 0 := Finset.sum_comm
    _ = ∑ R : SPO X, if R.minSet.card = m then m else 0 := by
        refine Finset.sum_congr rfl fun R _ => ?_
        by_cases h : R.minSet.card = m
        · simp only [h, and_true, ite_true]
          rw [← Finset.card_filter]
          exact h
        · simp [h]
    _ = m * (Finset.univ.filter fun R : SPO X => R.minSet.card = m).card := by
        simp [Finset.sum_ite, mul_comm]

/-- **Layer identity.**  With `L n k` the number of strict partial orders on `Fin n` with exactly
`k` minimal points and `A k n` the number of pairs (strict partial order on `Fin n`, `k`-element
antichain), `(k + 1) * L (n + 1) (k + 1) = (n + 1) * A k n`. -/
theorem layer_identity (n k : ℕ) : (k + 1) * L (n + 1) (k + 1) = (n + 1) * A k n := by
  have h1 := sum_card_isMin (Fin (n + 1)) (k + 1)
  have h2 : ∀ x : Fin (n + 1),
      Fintype.card {R : SPO (Fin (n + 1)) // R.IsMin x ∧ R.minSet.card = k + 1} = A k n :=
    fun x => card_isMin_eq_Acount (finSuccEquiv' x) x (finSuccEquiv'_at x) k
  rw [L_eq_Lcount, ← h1]
  simp [h2]

/-! ## Corollaries -/

/-- Pairs (order, empty antichain) are just orders. -/
theorem A_zero (n : ℕ) : A 0 n = numPosets n := by
  refine Fintype.card_congr
    { toFun := fun p => p.1.1
      invFun := fun r => ⟨(r, ∅), rfl, fun a ha => absurd ha (Finset.notMem_empty a)⟩
      left_inv := ?_
      right_inv := fun _ => rfl }
  rintro ⟨⟨r, S⟩, hS, hA⟩
  obtain rfl : S = ∅ := Finset.card_eq_zero.1 hS
  rfl

/-- Pairs (order, one-point antichain) are pairs (order, point). -/
theorem A_one (n : ℕ) : A 1 n = n * numPosets n := by
  let f : SPO (Fin n) × Fin n →
      {p : SPO (Fin n) × Finset (Fin n) // p.2.card = 1 ∧ p.1.IsAntichain p.2} :=
    fun ra => ⟨(ra.1, {ra.2}), Finset.card_singleton _, fun a ha b hb => by
      rw [Finset.mem_singleton] at ha hb
      rw [ha, hb]
      exact ra.1.irrefl _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨r, a⟩ ⟨r', a'⟩ h
      have h' := congrArg Subtype.val h
      simp only [f, Prod.mk.injEq, Finset.singleton_inj] at h'
      exact Prod.ext h'.1 h'.2
    · rintro ⟨⟨r, S⟩, hS, hA⟩
      obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hS
      have ha' : S = {a} := ha
      subst ha'
      exact ⟨(r, a), rfl⟩
  calc A 1 n = Fintype.card (SPO (Fin n) × Fin n) :=
        (Fintype.card_congr (Equiv.ofBijective f hf)).symm
    _ = n * numPosets n := by rw [Fintype.card_prod, Fintype.card_fin, numPosets, mul_comm]

/-- The number of strict partial orders on `n + 1` points with exactly one minimal point. -/
theorem L_one (n : ℕ) : L (n + 1) 1 = (n + 1) * numPosets n := by
  have h := layer_identity n 0
  rw [A_zero] at h
  simpa using h

/-- The number of strict partial orders on `n + 1` points with exactly two minimal points. -/
theorem L_two (n : ℕ) : 2 * L (n + 1) 2 = (n + 1) * n * numPosets n := by
  have h := layer_identity n 1
  rw [A_one, ← mul_assoc] at h
  exact h

/-- The same statement with a binomial coefficient. -/
theorem L_two_choose (n : ℕ) : L (n + 2) 2 = (n + 2).choose 2 * numPosets (n + 1) := by
  have h1 := L_two (n + 1)
  have h2 : (n + 1 + 1) * (n + 1) = (n + 2).choose 2 * 2 := by
    have h := Nat.add_one_mul_choose_eq (n + 1) 1
    rw [Nat.choose_one_right] at h
    exact h
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (h1.trans (by ring))

/-- Every strict partial order on `Fin n` has between `0` and `n` minimal points. -/
theorem numPosets_eq_sum_L (n : ℕ) : numPosets n = ∑ k ∈ Finset.range (n + 1), L n k := by
  simp only [L_eq_card_filter]
  rw [numPosets, ← Finset.card_univ]
  refine Finset.card_eq_sum_card_fiberwise fun r _ => Finset.mem_coe.2 (Finset.mem_range.2 ?_)
  have h : r.minSet.card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
  rw [Fintype.card_fin] at h
  omega

/-- A strict partial order on a nonempty ground set has at least one minimal point. -/
theorem L_succ_zero (n : ℕ) : L (n + 1) 0 = 0 := by
  rw [L, Fintype.card_eq_zero_iff]
  refine ⟨?_⟩
  rintro ⟨r, hr⟩
  obtain ⟨x, hx⟩ := r.exists_isMin
  have hx' : x ∈ r.minSet := (r.mem_minSet x).2 hx
  rw [Finset.card_eq_zero.1 hr] at hx'
  exact Finset.notMem_empty x hx'

/-- The layer identity solved for `L` (the division is exact). -/
theorem L_succ_succ (n k : ℕ) : L (n + 1) (k + 1) = (n + 1) * A k n / (k + 1) := by
  rw [← layer_identity, Nat.mul_div_cancel_left _ (Nat.succ_pos k)]

/-- Every strict partial order on `Fin (n + 1)` has between `1` and `n + 1` minimal points. -/
theorem numPosets_succ_eq_sum_L (n : ℕ) :
    numPosets (n + 1) = ∑ k ∈ Finset.range (n + 1), L (n + 1) (k + 1) := by
  have h := numPosets_eq_sum_L (n + 1)
  rw [Finset.sum_range_succ', L_succ_zero, add_zero] at h
  exact h

/-- The number of labelled posets on `n + 1` points from the antichain counts on `n` points
(every division is exact, by `layer_identity`). -/
theorem numPosets_succ_eq_sum_A (n : ℕ) :
    numPosets (n + 1) = ∑ k ∈ Finset.range (n + 1), (n + 1) * A k n / (k + 1) := by
  rw [numPosets_succ_eq_sum_L]
  exact Finset.sum_congr rfl fun k _ => L_succ_succ n k

/-- The same formula over the rational numbers:
`numPosets (n + 1) = (n + 1) * ∑_{k = 0}^{n} A k n / (k + 1)`. -/
theorem numPosets_succ_eq_sum_A_rat (n : ℕ) :
    (numPosets (n + 1) : ℚ) =
      ((n : ℚ) + 1) * ∑ k ∈ Finset.range (n + 1), (A k n : ℚ) / ((k : ℚ) + 1) := by
  rw [numPosets_succ_eq_sum_L, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ((k : ℚ) + 1) * (L (n + 1) (k + 1) : ℚ) = ((n : ℚ) + 1) * (A k n : ℚ) := by
    exact_mod_cast layer_identity n k
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  rw [← mul_div_assoc, eq_div_iff hk]
  linear_combination h

/-- The layer identity for an arbitrary finite ground set `Y` together with one extra point. -/
theorem layer_identity_option (Y : Type*) [Fintype Y] [DecidableEq Y] (k : ℕ) :
    (k + 1) * Lcount (Option Y) (k + 1) = (Fintype.card Y + 1) * Acount Y k := by
  rw [Lcount_eq_L, Acount_eq_A, Fintype.card_option]
  exact layer_identity _ k

end P23

#print axioms P23.minEquiv
#print axioms P23.minSet_eq
#print axioms P23.layer_identity
#print axioms P23.L_one
#print axioms P23.L_two
#print axioms P23.L_two_choose
#print axioms P23.numPosets_eq_sum_L
#print axioms P23.numPosets_succ_eq_sum_A
#print axioms P23.numPosets_succ_eq_sum_A_rat
#print axioms P23.layer_identity_option

import Mathlib

/-!
# Strict partial orders on a type, and the counts `numPosets`, `L`, `A`

This file contains the definitions used by the layer identity
`(k + 1) * L (n + 1) (k + 1) = (n + 1) * A k n` (proved in `P23/LayerIdentity.lean`).

* `P23.SPO α` : a strict partial order on `α`, encoded as a `Bool`-valued relation
  `lt : α → α → Bool` that is irreflexive and transitive.
* `P23.SPO.IsMin`, `P23.SPO.minSet` : minimal points.
* `P23.SPO.IsAntichain`, `P23.SPO.IsDownClosed`, `P23.SPO.numIdeals`.
* `P23.numPosets n` : number of strict partial orders on `Fin n` (labelled posets on `n` points).
* `P23.L n k` : number of strict partial orders on `Fin n` with exactly `k` minimal points.
* `P23.A k n` : number of pairs (strict partial order on `Fin n`, `k`-element antichain of it).
* `P23.Lcount α k`, `P23.Acount α k` : the same two counts for an arbitrary finite type `α`.
* `P23.SPO.congr` : transport of a strict partial order along a bijection of the ground sets.
* `P23.SPO.equivPartialOrder` : `SPO α ≃ PartialOrder α`, which shows that the encoding
  describes the usual notion of a partial order on `α`.
-/

namespace P23

/-- A strict partial order on `α`: an irreflexive, transitive, `Bool`-valued relation. -/
@[ext]
structure SPO (α : Type*) where
  /-- `lt a b = true` means that `a` is strictly below `b`. -/
  lt : α → α → Bool
  /-- No point is strictly below itself. -/
  irrefl : ∀ a, lt a a = false
  /-- Transitivity. -/
  trans : ∀ a b c, lt a b = true → lt b c = true → lt a c = true

namespace SPO

variable {α β : Type*}

/-- A strict partial order is determined by its relation. -/
theorem lt_injective : Function.Injective (SPO.lt : SPO α → α → α → Bool) :=
  fun _ _ h => SPO.ext h

/-- A strict partial order is asymmetric. -/
theorem asymm (r : SPO α) {a b : α} (h : r.lt a b = true) : r.lt b a = false := by
  cases h' : r.lt b a
  · rfl
  · have := r.trans a b a h h'
    rw [r.irrefl] at this
    exact absurd this Bool.false_ne_true

/-- Strict partial orders on `α` are the irreflexive transitive `Bool`-valued relations. -/
def equivSubtype :
    SPO α ≃ {f : α → α → Bool //
      (∀ a, f a a = false) ∧ ∀ a b c, f a b = true → f b c = true → f a c = true} where
  toFun r := ⟨r.lt, r.irrefl, r.trans⟩
  invFun f := ⟨f.1, f.2.1, f.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype α] [DecidableEq α] : DecidableEq (SPO α) :=
  fun r s => decidable_of_iff (r.lt = s.lt) SPO.ext_iff.symm

instance [Fintype α] [DecidableEq α] : Fintype (SPO α) :=
  Fintype.ofEquiv _ equivSubtype.symm

/-- `x` is a minimal point of `r`: no point is strictly below `x`. -/
def IsMin (r : SPO α) (x : α) : Prop := ∀ y, r.lt y x = false

instance [Fintype α] (r : SPO α) : DecidablePred r.IsMin :=
  fun x => inferInstanceAs (Decidable (∀ y, r.lt y x = false))

/-- The set of minimal points of `r`. -/
def minSet [Fintype α] (r : SPO α) : Finset α := Finset.univ.filter r.IsMin

@[simp]
theorem mem_minSet [Fintype α] (r : SPO α) (x : α) : x ∈ r.minSet ↔ r.IsMin x := by
  simp [minSet]

/-- `S` is an antichain of `r`: its points are pairwise incomparable. -/
def IsAntichain (r : SPO α) (S : Finset α) : Prop := ∀ a ∈ S, ∀ b ∈ S, r.lt a b = false

instance (r : SPO α) (S : Finset α) : Decidable (r.IsAntichain S) :=
  inferInstanceAs (Decidable (∀ a ∈ S, ∀ b ∈ S, r.lt a b = false))

/-- `S` is down-closed in `r` (an order ideal, a down-set). -/
def IsDownClosed (r : SPO α) (S : Finset α) : Prop :=
  ∀ a b, r.lt a b = true → b ∈ S → a ∈ S

instance [Fintype α] [DecidableEq α] (r : SPO α) (S : Finset α) : Decidable (r.IsDownClosed S) :=
  inferInstanceAs (Decidable (∀ a b, r.lt a b = true → b ∈ S → a ∈ S))

/-- The number of down-closed subsets (order ideals) of `r`. -/
def numIdeals [Fintype α] [DecidableEq α] (r : SPO α) : ℕ :=
  (Finset.univ.filter fun S : Finset α => r.IsDownClosed S).card

/-- The minimal points of a strict partial order form an antichain. -/
theorem isAntichain_minSet [Fintype α] (r : SPO α) : r.IsAntichain r.minSet := by
  intro a _ b hb
  exact (r.mem_minSet b).1 hb a

/-- On a finite type, the relation "strictly below" of a strict partial order is well-founded. -/
theorem wellFounded [Finite α] (r : SPO α) : WellFounded fun a b => r.lt a b = true := by
  have : IsTrans α (fun a b => r.lt a b = true) := ⟨r.trans⟩
  have : Std.Irrefl (fun a b : α => r.lt a b = true) :=
    ⟨fun a h => by rw [r.irrefl] at h; exact absurd h Bool.false_ne_true⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- A strict partial order on a nonempty finite type has a minimal point. -/
theorem exists_isMin [Finite α] [Nonempty α] (r : SPO α) : ∃ x, r.IsMin x := by
  obtain ⟨x, -, hx⟩ := r.wellFounded.has_min Set.univ Set.univ_nonempty
  exact ⟨x, fun y => Bool.eq_false_iff.2 (hx y (Set.mem_univ y))⟩

/-- Transport of a strict partial order along a bijection of the ground sets (a renaming of the
points). -/
def congr (e : α ≃ β) : SPO α ≃ SPO β where
  toFun r :=
    { lt := fun a b => r.lt (e.symm a) (e.symm b)
      irrefl := fun _ => r.irrefl _
      trans := fun _ _ _ => r.trans _ _ _ }
  invFun r :=
    { lt := fun a b => r.lt (e a) (e b)
      irrefl := fun _ => r.irrefl _
      trans := fun _ _ _ => r.trans _ _ _ }
  left_inv r := by ext a b; simp
  right_inv r := by ext a b; simp

@[simp]
theorem congr_lt (e : α ≃ β) (r : SPO α) (a b : β) :
    (congr e r).lt a b = r.lt (e.symm a) (e.symm b) := rfl

@[simp]
theorem congr_symm_lt (e : α ≃ β) (r : SPO β) (a b : α) :
    ((congr e).symm r).lt a b = r.lt (e a) (e b) := rfl

theorem congr_isMin (e : α ≃ β) (r : SPO α) (x : α) :
    (congr e r).IsMin (e x) ↔ r.IsMin x := by
  constructor
  · intro h y
    simpa using h (e y)
  · intro h y
    simpa using h (e.symm y)

theorem congr_minSet [Fintype α] [Fintype β] (e : α ≃ β) (r : SPO α) :
    (congr e r).minSet = r.minSet.map e.toEmbedding := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp [congr_isMin]

theorem congr_minSet_card [Fintype α] [Fintype β] (e : α ≃ β) (r : SPO α) :
    (congr e r).minSet.card = r.minSet.card := by
  rw [congr_minSet, Finset.card_map]

theorem congr_isAntichain (e : α ≃ β) (r : SPO α) (S : Finset α) :
    (congr e r).IsAntichain (S.map e.toEmbedding) ↔ r.IsAntichain S := by
  constructor
  · intro h a ha b hb
    simpa using h (e a) (by simpa using ha) (e b) (by simpa using hb)
  · intro h a ha b hb
    rw [Finset.mem_map_equiv] at ha hb
    exact h _ ha _ hb

/-! ### Comparison with Mathlib's `PartialOrder` -/

/-- The (Mathlib) partial order attached to a strict partial order `r`:
`a ≤ b` if and only if `a = b` or `a` is strictly below `b` in `r`. -/
@[instance_reducible]
def toPartialOrder (r : SPO α) : PartialOrder α where
  le a b := a = b ∨ r.lt a b = true
  lt a b := r.lt a b = true
  le_refl _ := Or.inl rfl
  le_trans a b c := by
    rintro (hab | hab) (hbc | hbc)
    · exact Or.inl (hab.trans hbc)
    · rw [hab]; exact Or.inr hbc
    · rw [← hbc]; exact Or.inr hab
    · exact Or.inr (r.trans a b c hab hbc)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, fun h' => ?_⟩
      rcases h' with h' | h'
      · rw [h', r.irrefl] at h
        exact absurd h Bool.false_ne_true
      · rw [r.asymm h] at h'
        exact absurd h' Bool.false_ne_true
    · rintro ⟨h | h, h'⟩
      · exact absurd (Or.inl h.symm) h'
      · exact h
  le_antisymm a b := by
    rintro (hab | hab) (hba | hba)
    · exact hab
    · exact hab
    · exact hba.symm
    · rw [r.asymm hab] at hba
      exact absurd hba Bool.false_ne_true

open Classical in
/-- The strict partial order attached to a (Mathlib) partial order: its strict part `<`, made
`Bool`-valued by classical logic. -/
noncomputable def ofPartialOrder (o : PartialOrder α) : SPO α :=
  letI := o
  { lt := fun a b => decide (a < b)
    irrefl := fun a => decide_eq_false (lt_irrefl a)
    trans := fun _ _ _ h1 h2 =>
      decide_eq_true (lt_trans (of_decide_eq_true h1) (of_decide_eq_true h2)) }

open Classical in
theorem ofPartialOrder_lt (o : PartialOrder α) (a b : α) :
    (ofPartialOrder o).lt a b = true ↔ o.lt a b :=
  decide_eq_true_iff

theorem toPartialOrder_lt (r : SPO α) (a b : α) :
    r.toPartialOrder.lt a b ↔ r.lt a b = true :=
  Iff.rfl

theorem toPartialOrder_le (r : SPO α) (a b : α) :
    r.toPartialOrder.le a b ↔ a = b ∨ r.lt a b = true :=
  Iff.rfl

/-- Strict partial orders in the sense of `SPO` are the same as Mathlib's partial order structures
on `α`: the encoding used here is the usual notion.  (The inverse map uses classical logic to
decide `a < b`, so this equivalence is noncomputable.) -/
noncomputable def equivPartialOrder : SPO α ≃ PartialOrder α where
  toFun := toPartialOrder
  invFun := ofPartialOrder
  left_inv r := by
    apply SPO.ext
    funext a b
    rw [Bool.eq_iff_iff, ofPartialOrder_lt]
    exact Iff.rfl
  right_inv o := PartialOrder.ext_lt fun a b => ofPartialOrder_lt o a b

end SPO

/-- The number of strict partial orders on `Fin n`, i.e. of labelled posets on `n` points
(OEIS A001035). -/
def numPosets (n : ℕ) : ℕ := Fintype.card (SPO (Fin n))

/-- The number of strict partial orders on `Fin n` with exactly `k` minimal points. -/
def L (n k : ℕ) : ℕ := Fintype.card {r : SPO (Fin n) // r.minSet.card = k}

/-- The number of pairs (strict partial order `r` on `Fin n`, `k`-element antichain `S` of `r`). -/
def A (k n : ℕ) : ℕ :=
  Fintype.card {p : SPO (Fin n) × Finset (Fin n) // p.2.card = k ∧ p.1.IsAntichain p.2}

/-- The number of strict partial orders on a finite type `α` with exactly `k` minimal points. -/
def Lcount (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : ℕ :=
  Fintype.card {r : SPO α // r.minSet.card = k}

/-- The number of pairs (strict partial order `r` on `α`, `k`-element antichain `S` of `r`). -/
def Acount (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) : ℕ :=
  Fintype.card {p : SPO α × Finset α // p.2.card = k ∧ p.1.IsAntichain p.2}

theorem L_eq_Lcount (n k : ℕ) : L n k = Lcount (Fin n) k := rfl

theorem A_eq_Acount (k n : ℕ) : A k n = Acount (Fin n) k := rfl

theorem L_eq_card_filter (n k : ℕ) :
    L n k = (Finset.univ.filter fun r : SPO (Fin n) => r.minSet.card = k).card :=
  Fintype.card_subtype _

theorem A_eq_card_filter (k n : ℕ) :
    A k n = (Finset.univ.filter fun p : SPO (Fin n) × Finset (Fin n) =>
      p.2.card = k ∧ p.1.IsAntichain p.2).card :=
  Fintype.card_subtype _

/-- `Lcount` depends on the ground set only up to a bijection. -/
theorem Lcount_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) : Lcount α k = Lcount β k :=
  Fintype.card_congr (Equiv.subtypeEquiv (SPO.congr e) fun r => by rw [SPO.congr_minSet_card])

/-- `Acount` depends on the ground set only up to a bijection. -/
theorem Acount_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) : Acount α k = Acount β k :=
  Fintype.card_congr (Equiv.subtypeEquiv ((SPO.congr e).prodCongr e.finsetCongr) fun p => by
    change p.2.card = k ∧ p.1.IsAntichain p.2 ↔
      (p.2.map e.toEmbedding).card = k ∧ (SPO.congr e p.1).IsAntichain (p.2.map e.toEmbedding)
    rw [Finset.card_map, SPO.congr_isAntichain])

/-- The count `Lcount α k` for a finite type with `n` points is `L n k`. -/
theorem Lcount_eq_L (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Lcount α k = L (Fintype.card α) k :=
  Lcount_congr (Fintype.equivFin α) k

/-- The count `Acount α k` for a finite type with `n` points is `A k n`. -/
theorem Acount_eq_A (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Acount α k = A k (Fintype.card α) :=
  Acount_congr (Fintype.equivFin α) k

end P23

import P23.Defs

namespace P23

def G (m k : ℕ) : ℕ := ∑ Q : SPO (Fin m), Q.numIdeals ^ k

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

abbrev Marked (X Y : Type) :=
  {R : SPO (X ⊕ Y) // ∀ x : X, R.IsMin (.inl x)}
abbrev Choices (X Y : Type) :=
  Σ Q : SPO Y, X → {S : Finset Y // Q.IsDownClosed S}

def restRev (R : SPO (X ⊕ Y)) : SPO Y where
  lt a b := R.lt (.inr b) (.inr a)
  irrefl _ := R.irrefl _
  trans _ _ _ h g := R.trans _ _ _ g h

def takeChoices (R : Marked X Y) : Choices X Y :=
  ⟨restRev R.1,fun x => ⟨Finset.univ.filter (fun y => R.1.lt (.inl x) (.inr y) = true), by
    intro a b h hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,R.1.trans _ _ _
      (Finset.mem_filter.mp hb).2 h⟩⟩⟩

def install (Q : SPO Y) (f : X → {S : Finset Y // Q.IsDownClosed S}) : Marked X Y :=
  ⟨{ lt := fun a b => match a,b with
        | _,.inl _ => false
        | .inl x,.inr y => decide (y ∈ (f x).val)
        | .inr u,.inr v => Q.lt v u
     irrefl := by intro a; cases a with
                         | inl => rfl
                         | inr => exact Q.irrefl _
     trans := by
       intro a b c h g
       cases c with
       | inl => cases b <;> cases g
       | inr w =>
         cases b with
         | inl => cases a <;> cases h
         | inr v =>
           cases a with
           | inl x => exact decide_eq_true ((f x).property w v g (of_decide_eq_true h))
           | inr u => exact Q.trans w v u g h },
    by intro x a; cases a <;> rfl⟩

def markedEquiv : Marked X Y ≃ Choices X Y where
  toFun := takeChoices
  invFun c := install c.1 c.2
  left_inv R := by
    apply Subtype.ext
    apply SPO.ext
    funext a b
    cases b with
    | inl x => cases a <;> exact (R.property x _).symm
    | inr y =>
      cases a with
      | inl x =>
        change decide (y ∈ Finset.univ.filter (fun z : Y =>
          R.val.lt (.inl x) (.inr z) = true)) = R.val.lt (.inl x) (.inr y)
        simp
      | inr => rfl
  right_inv := by
    rintro ⟨Q,f⟩
    change (⟨Q,(takeChoices (install Q f)).2⟩ : Choices X Y) = ⟨Q,f⟩
    apply congrArg (fun v : X → {S : Finset Y // Q.IsDownClosed S} => (⟨Q, v⟩ : Choices X Y))
    funext x
    apply Subtype.ext
    ext y
    change y ∈ Finset.univ.filter (fun z => decide (z ∈ (f x).val) = true) ↔ _
    simp

theorem marked_card (m k : ℕ) :
    Fintype.card (Marked (Fin k) (Fin m)) = G m k := by
  rw [Fintype.card_congr markedEquiv, Fintype.card_sigma]
  simp only [G, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype, SPO.numIdeals]

theorem fixed_card {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    Fintype.card {R : SPO (Fin n) // ∀ s ∈ S, R.IsMin s} = G (n-k) k := by
  let a := Fintype.equivFinOfCardEq (α := ↥S) (by simp [hS] : Fintype.card ↥S = k)
  let b := Fintype.equivFinOfCardEq (α := {x : Fin n // x ∉ S})
    (by simp [Fintype.card_subtype_compl, hS] : Fintype.card {x : Fin n // x ∉ S} = n-k)
  let e : Fin k ⊕ Fin (n-k) ≃ Fin n :=
    (Equiv.sumCongr a.symm b.symm).trans (Equiv.sumCompl (· ∈ S))
  rw [← marked_card]
  symm
  refine Fintype.card_congr (Equiv.subtypeEquiv (SPO.congr e) fun R => ?_)
  constructor
  · intro h x hx
    have he : e (.inl (a ⟨x,hx⟩)) = x := by simp [e]
    rw [← he, SPO.congr_isMin]
    exact h _
  · intro h i
    rw [← SPO.congr_isMin e]
    exact h _ (a.symm i).property
end

theorem erne_stege (n k : ℕ) :
    n.choose k * G (n-k) k = ∑ j ∈ Finset.range (n+1), j.choose k * L n j := by
  let sets := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  have hs : sets.card = n.choose k := by simp [sets]
  have hm : ∀ R ∈ (Finset.univ : Finset (SPO (Fin n))), R.minSet.card ∈ Finset.range (n+1) := by
    intro R _
    have h := R.minSet.card_le_univ
    simp only [Fintype.card_fin] at h
    exact Finset.mem_range.mpr (by omega)
  calc
    _ = ∑ _S ∈ sets, G (n-k) k := by simp [hs]
    _ = ∑ S ∈ sets, ∑ R : SPO (Fin n), if ∀ s ∈ S, R.IsMin s then 1 else 0 := by
      refine Finset.sum_congr rfl fun S h => ?_
      rw [← Finset.card_filter, ← Fintype.card_subtype]
      exact (fixed_card S (Finset.mem_powersetCard.mp h).2).symm
    _ = ∑ R : SPO (Fin n), ∑ S ∈ sets, if ∀ s ∈ S, R.IsMin s then 1 else 0 :=
      Finset.sum_comm
    _ = ∑ R : SPO (Fin n), R.minSet.card.choose k := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [← Finset.card_filter, ← Finset.card_powersetCard]
      congr 1
      ext S
      simp only [sets, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_iff, Finset.mem_univ, implies_true, true_and, SPO.mem_minSet]
      exact and_comm
    _ = ∑ j ∈ Finset.range (n+1), ∑ R : SPO (Fin n) with R.minSet.card = j,
          j.choose k :=
      (Finset.sum_fiberwise_of_maps_to' (g := fun R : SPO (Fin n) => R.minSet.card) hm
        (fun j => j.choose k)).symm
    _ = _ := by simp [L_eq_card_filter, mul_comm]
#print axioms markedEquiv
#print axioms erne_stege
end P23

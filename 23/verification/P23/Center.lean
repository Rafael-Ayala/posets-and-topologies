import P23.Defs

namespace P23
namespace SPO
variable {α : Type*} [Fintype α] [DecidableEq α] (P : SPO α)

def upper (S : Finset α) : Finset α :=
  Finset.univ.filter fun y => ∃ x ∈ S, P.lt x y = true

def central (S : Finset α) : Finset α :=
  Finset.univ.filter fun y =>
    y ∉ S ∧ ∀ x ∈ S, P.lt x y = false ∧ P.lt y x = false

def inside (S : Finset α) (z : α) : Finset α :=
  (P.central S).filter fun y => P.lt z y = true

theorem upper_insert (S : Finset α) {z : α} (hz : z ∈ P.central S) :
    P.upper (insert z S) = P.upper S ∪ P.inside S z := by
  have h := (Finset.mem_filter.mp hz).2.2
  ext y
  simp only [upper, inside, central, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_insert]
  constructor
  · rintro ⟨x, hx, hxy⟩
    rcases hx with rfl | hx
    · by_cases e : ∃ a ∈ S, P.lt a y = true
      · exact Or.inl e
      refine Or.inr ⟨⟨?_, ?_⟩, hxy⟩
      · intro hy
        exact Bool.false_ne_true ((h y hy).2.symm.trans hxy)
      · intro a ha
        constructor
        · cases hy : P.lt a y with
          | false => rfl
          | true => exact (e ⟨a,ha,hy⟩).elim
        · cases hy : P.lt y a with
          | false => rfl
          | true =>
            exact (Bool.false_ne_true ((h a ha).2.symm.trans (P.trans _ _ _ hxy hy))).elim
    · exact Or.inl ⟨x,hx,hxy⟩
  · rintro (⟨x,hx,hxy⟩ | ⟨_,hzy⟩)
    · exact ⟨x, Or.inr hx, hxy⟩
    · exact ⟨z, Or.inl rfl, hzy⟩

theorem upper_insert_card (S : Finset α) {z : α} (hz : z ∈ P.central S) :
    (P.upper (insert z S)).card = (P.upper S).card + (P.inside S z).card := by
  rw [P.upper_insert S hz]
  apply Finset.card_union_of_disjoint
  apply Finset.disjoint_left.mpr
  intro y hy hi
  obtain ⟨x,hx,hxy⟩ := (Finset.mem_filter.mp hy).2
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2.2 x hx
  exact Bool.false_ne_true (h.1.symm.trans hxy)

/-- One row's contribution before identifying the possible marked center points. -/
theorem center_moment (S : Finset α) (b : ℕ) :
    ∑ z ∈ P.central S, (P.upper (insert z S)).card.choose b =
    ∑ z ∈ P.central S, ((P.upper S).card + (P.inside S z).card).choose b := by
  exact Finset.sum_congr rfl fun z hz => congrArg (fun t : ℕ => t.choose b)
    (P.upper_insert_card S hz)
end SPO

section Cube
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def toggle (i : ι) (s : Finset ι) : Finset ι :=
  if i ∈ s then s.erase i else insert i s

theorem signed_cube (f : Finset ι → ℤ) (i : ι)
    (h : ∀ s, f (toggle i s) = f s) :
    ∑ s : Finset ι, (-1 : ℤ) ^ s.card * f s = 0 := by
  apply Finset.sum_ninvolution (toggle i)
  · intro s
    rw [h]
    by_cases hi : i ∈ s
    · have hc : s.card = (s.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
      rw [toggle, ite_eq_left hi, hc, pow_succ]
      ring
    · rw [toggle, ite_eq_right hi, Finset.card_insert_of_notMem hi, pow_succ]
      ring
  · intro s _ e
    have ht : i ∈ toggle i s ↔ i ∉ s := by by_cases hi : i ∈ s <;> simp [toggle,hi]
    rw [e] at ht
    tauto
  · exact fun s => Finset.mem_univ _
  · intro s
    by_cases hi : i ∈ s
    · simp [toggle, hi, Finset.insert_erase hi]
    · simp [toggle, hi]
end Cube

#print axioms SPO.upper_insert_card
#print axioms SPO.center_moment
#print axioms signed_cube
end P23

import P23.Expansion

/-! Histogram of (upper rim count, inside-center upper count) for every
    marked pair and its chosen third point, across all labelled orders. -/
namespace P23.Grouped
open Finset
variable (n : ℕ)

abbrev Mark := (_P : SPO (Fin n)) × (_S : Finset (Fin n)) × Fin n

def marks : Finset (Mark n) :=
  univ.sigma fun P : SPO (Fin n) => (P.ac 2).sigma P.central

def bin (x : Mark n) : ℕ × ℕ :=
  ((x.1.upper x.2.1).card,(x.1.inside x.2.1 x.2.2).card)

def bins := (marks n).image (bin n)

-- Both orders of each pair carry the same two coordinates.
def histogram (j : ℕ × ℕ) : ℕ :=
  2 * ((marks n).filter fun x => bin n x = j).card

def Q (b : ℕ) := ∑ P : SPO (Fin n), P.tripleMoment b

theorem grouped (b : ℕ) :
    6 * Q n b = ∑ j ∈ bins n, histogram n j * (j.1+j.2).choose b := by
  let w := fun j : ℕ × ℕ => (j.1+j.2).choose b
  have h : ∀ i ∈ marks n, bin n i ∈ bins n := fun i hi => mem_image_of_mem _ hi
  calc
    6 * Q n b = 2 * ∑ x ∈ marks n, w (bin n x) := by
      unfold Q marks
      rw [sum_sigma, mul_sum, mul_sum]
      apply sum_congr rfl
      intro P _
      rw [sum_sigma]
      exact P.refined b
    _ = 2 * ∑ j ∈ bins n, ∑ _x ∈ (marks n).filter (fun x => bin n x = j), w j := by
      rw [sum_fiberwise_of_maps_to' h w]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [sum_const, smul_eq_mul, histogram, mul_assoc, w]

/-- A row with multiplicity μ, center size c and histogram U. Here q
    is the sum of the three upper rim sizes. -/
structure Row where
  μ : ℕ
  c : ℕ
  q : ℕ
  U : ℕ → ℕ

def rowCells (rows : List Row) (j : ℕ × ℕ) : ℕ :=
  ∑ i : Fin rows.length, ∑ u ∈ range (rows.get i).c,
    if ((rows.get i).q,u) = j then (rows.get i).μ * (rows.get i).c * (rows.get i).U u else 0

/-- The row assignment property before multiplying by any binomial.
    This is the input boundary of the weighted arithmetic identity. -/
def represents (rows : List Row) : Prop :=
  ∀ j : ℕ × ℕ, rowCells rows j = histogram n j

theorem from_rows (b : ℕ) (rows : List Row) (rep : represents n rows) :
    6 * Q n b = ∑ i : Fin rows.length, (rows.get i).μ * (rows.get i).c *
        ∑ u ∈ range (rows.get i).c, (rows.get i).U u * ((rows.get i).q + u).choose b := by
  let cells := univ.sigma fun i : Fin rows.length => range (rows.get i).c
  let idx := fun x : (_i : Fin rows.length) × ℕ => ((rows.get x.1).q,x.2)
  let t := bins n ∪ cells.image idx
  let w := fun j : ℕ × ℕ => (j.1+j.2).choose b
  have h : ∀ i ∈ cells, idx i ∈ t := fun i hi =>
    mem_union_right _ (mem_image_of_mem _ hi)
  have hz : ∀ j ∈ t, j ∉ bins n → histogram n j * w j = 0 := by
    intro j _ hj
    have he : (marks n).filter (fun x => bin n x = j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi,hj'⟩ := mem_filter.mp hi
      exact hj (mem_image.mpr ⟨i,hi,hj'⟩)
    simp [histogram,he]
  rw [grouped]
  change ∑ j ∈ bins n, histogram n j * w j = _
  rw [sum_subset (show bins n ⊆ t from subset_union_left) hz]
  unfold represents at rep
  simp_rw [← rep, rowCells, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro u hu
  have hmem : ((rows.get i).q,u) ∈ t := h ⟨i,u⟩ (by exact mem_sigma.mpr ⟨mem_univ _, hu⟩)
  rw [sum_eq_single_of_mem ((rows.get i).q,u) hmem]
  · simp [w, mul_assoc]
  · intro j _ hj
    rw [if_neg (Ne.symm hj), zero_mul]

#print axioms grouped
#print axioms from_rows
end P23.Grouped

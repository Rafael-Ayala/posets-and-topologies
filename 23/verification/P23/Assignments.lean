import P23.Defs

/-! How many assignments of the labels realize a row, and why the choice of
the distinguished center label cannot affect its distribution. -/
namespace P23.Assignments
open Finset
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
noncomputable section
abbrev Class (f : α → β) (b : β) := {x // f x = b}
def sizes (f : α → β) (b : β) := Fintype.card (Class f b)

def renamings (f g : α → β) :
    {e : Equiv.Perm α // f ∘ e = g} ≃ ∀ i : β, Class g i ≃ Class f i where
  toFun e i := Equiv.subtypeEquiv e.val (by
    intro x
    have h : f (e.val x) = g x := congrFun e.property x
    simp only [h])
  invFun k := ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight k).trans (Equiv.sigmaFiberEquiv f)), by
      funext x
      exact (k (g x) ⟨x,rfl⟩).property⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    rfl
  right_inv k := by
    funext i
    ext x
    rcases x with ⟨x, rfl⟩
    rfl

def assignments (f : α → β) : Finset (α → β) :=
  univ.filter (fun g => sizes f = sizes g)

theorem relabel {f g : α → β} (h : g ∈ assignments f) :
    ∃ e : Equiv.Perm α, f ∘ e = g := by
  have eq := (mem_filter.mp h).2
  let k : ∀ i : β, Class g i ≃ Class f i :=
    fun i => Fintype.equivOfCardEq (congrFun eq.symm i)
  exact ⟨((renamings f g).symm k).val, ((renamings f g).symm k).property⟩

omit [DecidableEq α] [Fintype β] in
theorem sizes_comp (f : α → β) (e : Equiv.Perm α) : sizes f = sizes (f ∘ e) := by
  funext i
  exact (Fintype.card_congr ((renamings f (f ∘ e) ⟨e,rfl⟩) i)).symm

/-- Each assignment of labels has a fixed number of permutations over it. -/
theorem multiplicity (f : α → β) :
    (assignments f).card * ∏ i, (sizes f i).factorial = (Fintype.card α).factorial := by
  have h : Set.MapsTo (fun e : Equiv.Perm α => f ∘ e) (↑(univ : Finset (Equiv.Perm α))) (↑(assignments f)) :=
    fun e _ => mem_filter.mpr ⟨mem_univ _, sizes_comp f e⟩
  rw [← Fintype.card_perm, ← card_univ, card_eq_sum_card_fiberwise h]
  calc
    _ = ∑ _g ∈ assignments f, ∏ i, (sizes f i).factorial := by simp
    _ = _ := by
      apply sum_congr rfl
      intro g hg
      have hk := (mem_filter.mp hg).2
      rw [← Fintype.card_subtype, Fintype.card_congr (renamings f g), Fintype.card_pi]
      apply prod_congr rfl
      intro i _
      let e : Class g i ≃ Class f i := Fintype.equivOfCardEq (congrFun hk.symm i)
      rw [Fintype.card_equiv e, hk]
      rfl

def Invariant (W : (α → β) → α → SPO α → ℕ) : Prop :=
  ∀ (e : Equiv.Perm α) f z P, W (f ∘ e) z P = W f (e z) (SPO.congr e P)

omit [Fintype β] [DecidableEq β] in
/-- The per-order weight may for instance be an indicator for a bin in U or D. -/
theorem one_center (W : (α → β) → α → SPO α → ℕ) (hW : Invariant W)
    (f : α → β) {z y : α} (hy : f z = f y) :
    ∑ P, W f z P = ∑ P, W f y P := by
  have h : f ∘ Equiv.swap z y = f := by
    funext t
    by_cases h₁ : t = z
    · subst t
      simp [hy]
    by_cases h₂ : t = y
    · subst t
      simp [hy]
    simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  apply Fintype.sum_equiv (SPO.congr (Equiv.swap z y))
  intro P
  simpa only [h, Equiv.swap_apply_left] using hW (Equiv.swap z y) f z P

theorem row_weight (W : (α → β) → α → SPO α → ℕ) (hW : Invariant W)
    (f : α → β) (c : β) (z : Class f c) :
    ∑ g ∈ assignments f, ∑ y : Class g c, ∑ P, W g y P =
      (assignments f).card * sizes f c * ∑ P, W f z P := by
  rw [mul_assoc]
  trans ∑ _g ∈ assignments f, sizes f c * ∑ P, W f z P
  · refine sum_congr rfl fun g hg => ?_
    obtain ⟨e, rfl⟩ := relabel hg
    have h : ∀ y : Class (f ∘ e) c, (∑ P, W (f ∘ e) y P) = ∑ P, W f z P := by
      intro y
      trans ∑ P, W f (e y) P
      · exact Fintype.sum_equiv (SPO.congr e) _ _ fun P => hW e f y P
      · exact one_center W hW f (y.property.trans z.property.symm)
    simp_rw [h]
    rw [sum_const, card_univ, smul_eq_mul, sizes_comp f e]
    rfl
  · simp

/-- Each ordered pair of classes has a constraint on the comparison.
    Constraints involving a root describe the row. All others may be free. -/
def Fits (allow : β → β → Bool → Prop) (f : α → β) (P : SPO α) : Prop :=
  ∀ x y : α, allow (f x) (f y) (P.lt x y)

/-- Count the members of the designated class above or below z. -/
def inside (c : β) (up : Bool) (f : α → β) (z : α) (P : SPO α) :=
  ∑ x : α, if f x = c ∧ (if up then P.lt z x else P.lt x z) = true then 1 else (0 : ℕ)

open scoped Classical in
def cell (allow : β → β → Bool → Prop) (c : β) (up : Bool) (i : ℕ)
    (f : α → β) (z : α) (P : SPO α) : ℕ :=
  if Fits allow f P ∧ inside c up f z P = i then 1 else 0

omit [DecidableEq α] [Fintype β] in
theorem cell_invariant (allow : β → β → Bool → Prop) (c : β) (up : Bool) (i : ℕ) :
    Invariant (α := α) (cell allow c up i) := by
  intro e f z P
  have fit : Fits allow (f ∘ e) P ↔ Fits allow f (SPO.congr e P) := by
    constructor
    · intro h x y
      simpa using h (e.symm x) (e.symm y)
    · intro h x y
      simpa using h (e x) (e y)
  have count : inside c up (f ∘ e) z P = inside c up f (e z) (SPO.congr e P) := by
    unfold inside
    apply Fintype.sum_equiv e
    intro x
    simp
  unfold cell
  split
  · rename_i h
    exact (if_pos ⟨fit.mp h.1, count.symm.trans h.2⟩).symm
  · rename_i h
    exact (if_neg (fun k => h ⟨fit.mpr k.1, count.trans k.2⟩)).symm

theorem table_cell (allow : β → β → Bool → Prop) (f : α → β) (c : β)
    (z : Class f c) (up : Bool) (i : ℕ) :
    ∑ g ∈ assignments f, ∑ y : Class g c, ∑ P, cell allow c up i g y P =
      (assignments f).card * sizes f c * ∑ P, cell allow c up i f z P :=
  row_weight _ (cell_invariant allow c up i) f c z

#print axioms table_cell
#print axioms multiplicity
#print axioms row_weight
end
end P23.Assignments

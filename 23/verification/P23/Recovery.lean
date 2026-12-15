import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic

/-! Exact recovery from overlapping weighted sums. A key may occur
several times in a cell. Its weight is the sum of its multiplicities. -/
namespace P23.Recovery
open Finset
variable {α : Type} [DecidableEq α]

/-- One exact equation suffices if every other argument is known. -/
theorem cell {F : Finset α} {x : α} (hx : x ∈ F) {w f g : α → ℕ}
    (pos : 0 < w x)
    (eq : ∑ i ∈ F, w i * f i = ∑ i ∈ F, w i * g i)
    (known : ∀ i ∈ F, i ≠ x → f i = g i) :
    f x = g x := by
  have others : ∑ i ∈ F.erase x, w i * f i =
      ∑ i ∈ F.erase x, w i * g i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hne,hm⟩ := mem_erase.mp hi
    rw [known i hm hne]
  rw [← add_sum_erase _ _ hx, ← add_sum_erase F (fun i => w i * g i) hx, others] at eq
  exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_right_cancel eq)

/-- Rank zero holds the original measurements. Every other key has a
witness equation involving only earlier keys and itself. -/
theorem triangular (rank : α → ℕ) (support : α → Finset α)
    (weight : α → α → ℕ) (f g : α → ℕ)
    (base : ∀ x, rank x = 0 → f x = g x)
    (step : ∀ x, 0 < rank x →
      x ∈ support x ∧ 0 < weight x x ∧
      (∑ i ∈ support x, weight x i * f i = ∑ i ∈ support x, weight x i * g i) ∧
      (∀ i ∈ support x, i ≠ x → rank i < rank x)) :
    f = g := by
  have aux (n : ℕ) : ∀ x, rank x ≤ n → f x = g x := by
    induction n with
    | zero =>
      intro x h
      exact base x (Nat.eq_zero_of_le_zero h)
    | succ n ih =>
      intro x h
      by_cases z : rank x = 0
      · exact base x z
      obtain ⟨hx, pos, eq, earlier⟩ := step x (Nat.pos_of_ne_zero z)
      apply cell hx pos eq
      intro i hi ne
      exact ih i (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (earlier i hi ne) h))
  exact funext fun x => aux (rank x) x le_rfl

#print axioms cell
#print axioms triangular
end P23.Recovery

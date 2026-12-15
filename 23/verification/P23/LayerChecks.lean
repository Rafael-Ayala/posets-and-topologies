import P23.Defs

/-!
# Finite sanity checks of the definitions (computations, not proofs of the general identity)

Everything in this file is a brute-force evaluation of the definitions of `P23/Defs.lean` on
`Fin 3` and `Fin 4` (all `2 ^ 9`, respectively `2 ^ 16`, `Bool`-valued relations are enumerated).
The evaluations are done with `native_decide`, which trusts the Lean compiler and adds the axiom
`Lean.ofReduceBool` (see the `#print axioms` output at the end of this file).

These checks are kept in a separate file, which is not imported by `P23/LayerIdentity.lean`, so
that this axiom does not touch the general theorem `P23.layer_identity`.
-/

namespace P23

/-! ### Three points -/

/-- Computation: there are 19 labelled posets on 3 points. -/
theorem numPosets_three : numPosets 3 = 19 := by native_decide

/-- Computation. -/
theorem L_three_zero : L 3 0 = 0 := by native_decide

/-- Computation. -/
theorem L_three_one : L 3 1 = 9 := by native_decide

/-- Computation. -/
theorem L_three_two : L 3 2 = 9 := by native_decide

/-- Computation. -/
theorem L_three_three : L 3 3 = 1 := by native_decide

/-- Computation. -/
theorem A_zero_three : A 0 3 = 19 := by native_decide

/-- Computation. -/
theorem A_one_three : A 1 3 = 57 := by native_decide

/-- Computation. -/
theorem A_two_three : A 2 3 = 21 := by native_decide

/-- Computation. -/
theorem A_three_three : A 3 3 = 1 := by native_decide

end P23

#print axioms P23.numPosets_three
#print axioms P23.A_two_three

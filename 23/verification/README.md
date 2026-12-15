# Verification in Lean 4

The [toolchain](lean-toolchain) pins Lean 4.36.0. The general proofs use Mathlib v4.36.0. The numerical certificate uses only Lean. Run the commands below from the 23-point folder.

## Arithmetic

```sh
python3 scripts/certificate.py | cmp - verification/P23Certificate.lean
(cd verification && lean P23Certificate.lean)
```

The Python program reads [W23.tsv](../data/W23.tsv) and the earlier counts and distributions. It rebuilds the three signed frequency tables of Section 2.6, the sums of powers, the residues and the arithmetic statements. The table digest in the certificate identifies the input to this step.

[P23Certificate.lean](P23Certificate.lean) checks the moments of the signed tables, the eight antichain totals including sizes 0 and 1, all 23 summands with both formulas at 8, their sum, the remainders, the Stirling recurrence for the topology count and the difference T(23) − P(23). These are finite checks by kernel reduction. The axiom reports for the arithmetic theorems are empty.

The certificate takes the frequency tables, the preceding order counts and the sums of powers as numerical inputs. It does not prove the enumeration of the rows or the translation from the table file to these inputs. The congruence predictions themselves can be repeated with [verify_congruences.py](../scripts/verify_congruences.py).

## General statements

```sh
cd verification
lake exe cache get
lake build
```

| Statement | File |
|---|---|
| Strict orders, antichains, minima and downward closed sets | [Defs](P23/Defs.lean) |
| Bijection for the summands of P(n) | [LayerIdentity](P23/LayerIdentity.lean) |
| Sums of powers of numbers of downward closed sets | [Moments](P23/Moments.lean) |
| Triangle sums and change of isolated label | [Anchor](P23/Anchor.lean) |
| Points added to an upper union by a center point | [Center](P23/Center.lean) |
| Counting a distinguished member of an antichain | [Expansion](P23/Expansion.lean) |
| Counting assignments and renaming the distinguished center label | [Assignments](P23/Assignments.lean) |
| Grouping the terms of the triple count | [Grouped](P23/Grouped.lean) |
| Antichain indicator and reversal of the two sets | [Shores](P23/Shores.lean) |
| Cancellation outside the maximal elements and the expansion of Section 2.3 | [Maxima](P23/Maxima.lean) |
| Proposition 1 for integer weights, including necessity | [Local](P23/Local.lean) |
| Successive recovery from equations with positive coefficients | [Recovery](P23/Recovery.lean) |

The main general theorems use at most `propext`, `Classical.choice` and `Quot.sound`. [LayerChecks](P23/LayerChecks.lean) contains separate small computations by `native_decide`. These trust the compiler and are separate from the general proofs.

The identification of all seven classes with the grouped inputs, the symmetries of the lists and the justification of the deletion rule are given in the [paper](../paper/p23.pdf). The recovery theorem assumes the equations. [verify_recovery.py](../scripts/verify_recovery.py) reconstructs the individual coefficients used here.

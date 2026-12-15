# Deductions from partial sums

Section 3.4 of the paper uses two kinds of equations. The program [verify_recovery.py](../../scripts/verify_recovery.py) checks them with integers. Run `python3 scripts/verify_recovery.py` from the 23-point folder.

## A single entry of a partial row

An *entry* is either the total `W`, one of the `U` counts, or one of the `D` counts. Partition the choices at the first deletion according to their position in a list, starting at zero. First vary the lower center count `l`, then the upper count `h`, then the six rim counts in order, the last varying fastest. Each runs from zero to its largest possible value. The part `a b` takes the choices whose position is congruent to `a` modulo `b`.

* [observed.tsv](observed.tsv) contains 1,070 partial rows. The seven sizes and `a b` are followed by `W`, the `c` counts `U` and the `c` counts `D`, here in separate fields.
* [counts.tsv](counts.tsv) gives 60,662 individual smaller counts, each with its identifier.
* [equations.tsv](equations.tsv) is an ordered list of 1,216 deductions. Its columns are the identifier, its proposed value, the pass that found the equation, whether the count was needed at that stage, the seven sizes, `a b` and the entry number. Entry 0 is `W`, entries 1 through `c` are `U` and the remaining entries are `D`.

For each equation the verifier reconstructs the smaller terms in the indicated entry and their multiplicities. It subtracts all other terms and divides by the multiplicity of the term being recovered. All 1,216 target values are withheld from the inputs. A later equation can use an earlier answer. The 383 targets also present in `counts.tsv` are compared only after all deductions have been made.

The identifier encodes the fifteen sizes of Figure 8. Label the four distinguished points `o,x,y,v` by bits `1,2,4,8` and index the subsets by sums of their bits. Keep size 0 (the empty subset) first and take the lexicographically largest list of the other fourteen sizes under the 24 permutations of the four labels and the two choices of complementation. In increasing order of the subset index, write a one bit followed by as many zeros as the size. Read this bit string from left to right as a binary integer.

## The last count

[partial.tsv](partial.tsv) gives the two rows with the contributions of identifier `13620679744` left out. The verifier enumerates their first deletions again to recover the multiplicities. It uses these two partial rows in place of the completed ones and takes the other rows from `W23.tsv`. The number of ways to mark one point on 22 labels determines the omitted count. The completed rows are used for comparison only after this division.

These files allow the deductions to be checked given the smaller counts and the partial sums. They do not record all the intermediate counts used to evaluate the other rows.

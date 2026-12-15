# Labeled partial orders and topologies on 23 points

The number of partial orders on a fixed set of 23 labels is

```
P(23) = 612405631452327157459081235576047468223084104342818019
T(23) = 630829402956356300539326213325419947169273493473243744
```

The first number also counts labeled T₀ topologies. The second counts all labeled topologies. The corresponding sequences are [A001035](https://oeis.org/A001035) and [A000798](https://oeis.org/A000798). [Paper](paper/p23.pdf) · [LaTeX source](paper/p23.tex)

## Verify the numbers

Run the following commands from this folder with Python 3.8 or newer.

```sh
python3 scripts/verify_table.py data/W23.tsv
```

The program reads the 20,073 rows of the table, expands them to 230,230 ordered lists of class sizes, and checks that every list occurs once. It computes the numbers of ways of choosing two through seven pairwise incomparable points in the orders on 22 labels, the 23 summands of P(23) and the Stirling transform giving T(23). It uses only the Python standard library. [Expected output](data/verification.txt)

Five further checks can be made separately.

```sh
python3 scripts/verify_congruences.py
python3 scripts/verify_previous.py
python3 scripts/verify_recovery.py
python3 src/worked_examples.py
python3 src/reference_small.py
```

The first predicts residues of P(23) using only counts on fewer points. The second calculates 200 complete rows from the [22-point table](../22/data/W22.tsv). The third repeats the deductions from parts of rows and from P(22). The last two repeat the examples of the paper and test its expansion on each of the posets on at most six points.

File digests are recorded in [SHA256SUMS](SHA256SUMS). Run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` to check the deposit.

## Method

A point is *minimal* if nothing lies below it. We count the orders separately according to the number of minimal points. On three points the counts are 9, 9 and 1, giving P(3) = 19. Two points are *incomparable* if neither is below the other. A set of pairwise incomparable points is an *antichain*.

| Minimal points | Where the count comes from |
|---|---|
| 1 and 2 | `23·P(22)` and `253·P(22)` |
| 3 to 7 | Antichains of sizes 2 to 6 in the orders on 22 points |
| 8 | Antichains of size 7 in the orders on 22 points, and separately the numbers of downward closed sets on at most 15 points |
| 9 to 23 | Numbers of downward closed sets on at most 14 points |

Write `A_m(n)` for the total number of antichains of size `m` in the orders on `n` points. The number of orders with exactly `k` minimal points is `L(23,k) = 23·A_(k−1)(22)/k`. This correspondence is due to [L. Li](https://github.com/LimLi0930/posets-and-topologies-21), who used it for 21 points.

Li fixed two incomparable points `x,y`. Each of the remaining points has seven possible positions relative to them. A row counts the orders for a fixed assignment of the labels to these positions. In the [22-point calculation](../22) the number of orders in each row sufficed to count antichains of sizes up to five.

Here we also need antichains of size six. Choose a third point `v` among the points incomparable with both `x` and `y`, called the center. Suppose there are `q` points above at least one of `x,y`. To count those above at least one of `x,y,v` we have to add precisely the points of the center above `v`. Recording their number in each row gives the counts for both six and seven. For eight minimal points the two calculations give the same value,

```
L(23,8) = 16715714207454060328875423806904298727798804572362126
```

## Reading the table

Each line of [W23.tsv](data/W23.tsv) after the headings has ten tab-separated fields. The first seven give class sizes adding to 20.

| Field | Meaning |
|---|---|
| `c` | Number incomparable with both points |
| `z0` | Below both |
| `z1` | Below x and incomparable with y |
| `z2` | Above y and incomparable with x |
| `z3` | Above both |
| `z4` | Above x and incomparable with y |
| `z5` | Below y and incomparable with x |
| `W` | Number of orders for the given assignment |
| `U`, `D` | Counts for one specified center label, by the number of other center labels above it and below it, respectively |

The last two fields are comma-separated lists indexed from 0 to `c−1`, or a dash when `c=0`. Each nonempty list sums to `W`. For example, `2 0 0 0 0 1 0` gives `W=10`, `U=7,3` and `D=7,3`. See [the examples](examples/small_rows.txt) and Figures 6 and 7 of the paper.

The six rim sizes are in cyclic order. The table retains the first list in lexicographic order among rotations and reflections. For the image with entry `z(h+i)` or `z(h−i)` in position `i`, subscripts taken modulo 6, interchange `U` and `D` just when `h` is odd.

## Counting rows directly

The recurrence used for the calculation is Li's. His program is available in the [21-point repository](https://github.com/LimLi0930/posets-and-topologies-21). [blocks.cpp](src/blocks.cpp) is a separate implementation of the deletion rule in the paper. It requires a C++17 compiler and the Boost.Multiprecision headers. Give it the seven sizes in table order, one row per line. For example,

```sh
scripts/build_solver.sh
printf '2 0 0 0 0 1 0\n3 0 0 1 1 1 0\n0 0 0 0 10 0 10\n' | build/blocks --rows
```

The first two rows are the examples in the paper. In the third the two occupied classes have no optional comparisons between them, so `W = P(10)² = 43706183723666229682981089`.

```sh
build/blocks 16
python3 scripts/check_small.py
```

The first command counts the orders directly, starting with all labels in a single class. The second also builds the tables for zero through thirteen free points and compares the two methods through P(16). The program accepts up to twenty free labels. Counting a row again can take much longer than checking a supplied table.

## Repository layout

| File | Contents |
|---|---|
| [data/W23.tsv](data/W23.tsv) | Complete table for twenty free labels |
| [data/expected_values.json](data/expected_values.json) | Antichain totals, numbers by minimal points, final counts and residues |
| [data/poset_counts.txt](data/poset_counts.txt), [data/d_histograms.txt](data/d_histograms.txt) | Earlier counts through P(22) and distributions of numbers of downward closed sets through 15 points |
| [data/recovery](data/recovery) | Inputs for the deductions from partial sums |
| [src/wheel_sums.py](src/wheel_sums.py) | Multiplicities, frequency tables, antichain totals, both formulas for the summands and the Stirling transform |
| [verification](verification) | Lean proofs and arithmetic certificate |
| [paper](paper) | Manuscript, LaTeX source and figures |

## License

The code is under the MIT License and the data under CC BY 4.0. The manuscript is separate. See [LICENSE](LICENSE) and [data/LICENSE.txt](data/LICENSE.txt).

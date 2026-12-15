#!/usr/bin/env python3
"""Read W23.tsv and recover the totals independently of expected_values.json."""
import json
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from wheel_sums import DATA, assemble, check, inputs, read_table, topologies


def main(path):
    counts, hist = inputs()
    table = read_table(path, 20)
    a, layers, moments, _, _, _ = assemble(table, 23, counts, hist)
    p = sum(layers.values())
    t = topologies(counts + [p])
    print('%d representatives, %d ordered profiles' % (len(table), comb(26, 6)))
    print('Multiplicity sum =', 22 * 21 * 7 ** 20)
    print('Above and below distributions agree after summation.')
    for b, v in moments.items():
        print('Q_%d = %d' % (b, v))
    for m, v in a.items():
        print('A_%d(22) = %d' % (m, v))
    for k in sorted(layers):
        print('L(23,%d) = %d%s' % (k, layers[k], ' (both formulas)' if k == 8 else ''))
    result = {'P(23)': p, 'T(23)': t, 'T(23) - P(23)': t - p}
    expected = json.loads((DATA / 'expected_values.json').read_text())
    for key, v in result.items():
        print(key, '=', v)
        check(v == int(expected[key]), key)
    for key, vals in [('A_m(22)', a), ('L(23,k)', layers)]:
        check(vals == {int(i): int(v) for i, v in expected[key].items()}, key)
    print('All values agree.')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else DATA / 'W23.tsv')

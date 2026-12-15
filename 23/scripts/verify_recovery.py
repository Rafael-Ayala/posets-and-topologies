#!/usr/bin/env python3
"""Check the eliminations from individual cells and the last two partial rows."""
from collections import Counter
from itertools import permutations
from math import comb, factorial, gcd, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from wheel_sums import DATA, check, exact, images, inputs, read_table


def records(name):
    with (DATA / 'recovery' / (name + '.tsv')).open() as f:
        for line in f:
            if not line.startswith('#'):
                yield tuple(map(int, line.split()))


def symmetries():
    for p in permutations((1, 2, 4, 8)):
        for complement in (0, 15):
            yield tuple(complement ^ sum(p[j] for j in range(4) if mask >> j & 1)
                        for mask in range(1, 15))


PERMS = tuple(symmetries())


def identifier(v):
    # The most frequent types go first in the lexicographically largest image.
    best = max(bytes(v[j] for j in perm) for perm in PERMS)
    k = 0
    for b in reversed(best):
        k = (2 * k + 1) << b
    return (2 * k + 1) << v[0]


def branches(part, cell=0):
    """Generate exactly the terms in one cell of one part of a row."""
    c, *rim, a, b = part
    check(sum(part[:7]) == 20 and 0 <= a < b and c > 0 and min(rim) >= 0, part)
    check(0 <= cell <= 2 * c, cell)
    width = prod(s + 1 for s in rim)
    start = 0
    for lo in range(c):
        for hi in range(c - lo):
            if cell in (0, hi + 1, c + lo + 1):
                for offset in range((a - start) % b, width, b):
                    v = [0] * 15
                    v[0], v[7], v[8] = c - 1 - lo - hi, lo, hi
                    w = comb(c - 1, hi) * comb(c - 1 - hi, lo)
                    # Bits stand for the isolated point, x, y and the center mark.
                    for s, j in zip(reversed(rim), (3, 2, 6, 4, 5, 1)):
                        offset, t = divmod(offset, s + 1)
                        v[j], v[j + 8] = s - t, t
                        w *= comb(s, t)
                    yield identifier(v), w, lo, hi
            start += width


def vectors(name, width):
    rows = {}
    for v in records(name):
        r, x = v[:width], v[width:]
        c = r[0]
        check(len(x) == 1 + 2 * c and min(x) >= 0, r)
        check(x[0] == sum(x[1:c + 1]) == sum(x[c + 1:]), r)
        check(r not in rows, r)
        rows[r] = x
    return rows


def cells():
    equations = list(records('equations'))
    observed = vectors('observed', 9)
    direct = dict(records('counts'))
    hidden = {row[0] for row in equations}
    check(len(hidden) == len(equations) == 1216, 'equations')
    use = set()
    known = {}
    for x, v, level, used, *part, cell in equations:
        rhs = observed[tuple(part)][cell]
        terms = Counter()
        for key, w, _, _ in branches(part, cell):
            terms[key] += w
        use.update(terms)
        coeff = terms.pop(x)
        for k, w in terms.items():
            # Withhold all the answers to be derived, including direct overlaps.
            rhs -= w * (known[k] if k in hidden else direct[k])
        known[x] = exact(rhs, coeff)
        check(v == known[x] and v > 0, ('deduction', x))
    check(use == direct.keys() | hidden, 'input coverage')
    for x in hidden & direct.keys():
        check(known[x] == direct[x], ('overlap', x))
    print(len(known), 'deductions from', len(use), 'distinct counts')
    print(len(hidden & direct.keys()), 'also checked directly')
    print(sum(row[3] for row in equations), 'used in the table')


def weight(row, scale):
    c, z = row[0], row[1:]
    mu = exact(factorial(22), prod(map(factorial, row)))
    return mu * sum(exact(scale, 1 + c + t[2] + t[5]) for t in images(z, (), ()))


def last():
    target = 13620679744
    partial = vectors('partial', 7)
    counts, _ = inputs()
    table = read_table(DATA / 'W23.tsv', 20)
    scale = 1
    for h in range(1, 22):
        scale *= h // gcd(h, scale)
    universal = sum(comb(21, p) * counts[p] * counts[21 - p] for p in range(22))
    diff = 22 * scale * (counts[22] - universal)
    coeff = 0
    missing = {}
    for row, (w, u, d) in table.items():
        factor = weight(row, scale)
        if row in partial:
            w = partial[row][0]
            c = row[0]
            vector = [0] * (2 * c + 1)
            for key, mult, lo, hi in branches(row + (0, 1)):
                if key == target:
                    for i in (0, hi + 1, c + lo + 1):
                        vector[i] += mult
            check(vector[0] > 0, row)
            coeff += vector[0] * factor
            missing[row] = vector
        diff -= factor * w
    value = exact(diff, coeff)
    print('%d * X = %d' % (coeff, diff))
    print('X =', value)
    for row, v in partial.items():
        w, u, d = table[row]
        check(tuple(a + b * value for a, b in zip(v, missing[row])) == (w,) + u + d, row)
    print('Both rows agree in every entry.')


if __name__ == '__main__':
    cells()
    last()

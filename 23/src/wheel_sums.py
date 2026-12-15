"""From a table with m free labels to the layers of P(m+3)."""
from collections import Counter
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
import re

DATA = Path(__file__).resolve().parents[1] / 'data'
HEADER = 'c\tz0\tz1\tz2\tz3\tz4\tz5\tW\tU\tD'


def check(test, error):
    if not test:
        raise ValueError(error)


def exact(x, d):
    y, r = divmod(x, d)
    check(r == 0, 'nonintegral quotient %d/%d' % (x, d))
    return y


def inputs():
    counts = []
    for line in (DATA / 'poset_counts.txt').read_text().splitlines():
        if line.startswith('#'):
            continue
        n, v = map(int, line.split())
        check(n == len(counts), 'out of order in poset_counts.txt')
        counts.append(v)
    hist = {0: [(1, 1)]}
    for line in (DATA / 'd_histograms.txt').read_text().splitlines():
        if line.startswith('#') or not line.strip():
            continue
        a = re.fullmatch(r'd-histogram for n=(\d+):', line)
        if a:
            size = int(a[1])
            check(size == len(hist), 'unexpected histogram')
            hist[size] = []
        else:
            d, v = map(int, re.fullmatch(r'\s*d=(\d+): (\d+)', line).groups())
            hist[size].append((d, v))
    check(len(hist) == 16 and len(counts) == 23, 'missing input')
    for m, rows in hist.items():
        check(sum(v for d, v in rows) == counts[m], 'histogram total at %d' % m)
    return counts, hist


def representatives(m):
    for c in range(m + 1):
        for cuts in combinations(range(m - c + 5), 5):
            z = tuple(b - a - 1 for a, b in zip((-1,) + cuts, cuts + (m - c + 5,)))
            if z[0] != min(z) or z[1] > z[-1]:
                continue
            if z == min(y[i:] + y[:i] for y in (z, z[::-1]) for i in range(6)):
                yield (c,) + z


def read_table(path, m):
    """The columns U and D refer to a single specified center label."""
    table = {}
    with open(path) as f:
        check(next(f).rstrip('\n') == HEADER, 'wrong column headings')
        for line in f:
            fields = line.rstrip('\n').split('\t')
            check(len(fields) == 10, 'wrong number of columns')
            c, *z, w = map(int, fields[:8])
            key = (c,) + tuple(z)
            u, d = [tuple(map(int, a.split(','))) if a != '-' else () for a in fields[8:]]
            check(min(key) >= 0 and sum(key) == m, ('class sizes', key))
            check(len(u) == len(d) == c and min((w,) + u + d) > 0, ('entries', key))
            check(not c or sum(u) == sum(d) == w, ('sum of a distribution', key))
            check(sum(i * (u[i] - d[i]) for i in range(c)) == 0, ('first moments', key))
            check(key not in table, ('duplicate row', key))
            table[key] = w, u, d
    check(set(representatives(m)) == table.keys(), 'missing or noncanonical rows')
    return table


def images(z, u, d):
    out = {}
    for h in range(6):
        for sign in (1, -1):
            t = tuple(z[(h + sign * i) % 6] for i in range(6))
            pair = (d, u) if h % 2 else (u, d)
            check(out.setdefault(t, pair) == pair, ('inconsistent reflection', z))
    return out


def aggregate(table, n, counts):
    """Signed frequencies H_1, H_2 and H_3, and direct counts for comparison."""
    one, two, three = Counter(), Counter(), Counter()
    below, pair, single = Counter(), Counter(), Counter()
    number = weights = a2 = a3 = a4 = 0
    for key, (w, u, d) in table.items():
        c, z = key[0], key[1:]
        mu = exact(factorial(n), prod(map(factorial, key)))
        mass = mu * w
        for t, (up, down) in images(z, u, d).items():
            number += 1
            weights += mu
            l, x, yy, h, xx, y = t
            px, qx = l + x, h + xx
            p, q = px + y, qx + yy
            one[px, qx] += mass
            two[p, q] += mass
            two[p, qx] -= 2 * mass
            pair[q] += c * mass
            single[qx] += c * mass
            for i in range(c):
                three[q + i] += mu * c * up[i]
                below[p + i] += mu * c * down[i]
            # Li's three weights, with ordered distinguished points.
            a2 += mass
            a3 += c * mass
            a4 += mass * (2 * comb(l, 2) - l * c - 2 * l * h + comb(c, 2))
    check(number == comb(n + 4, 6), 'number of ordered profiles')
    check(weights == n * (n - 1) * 7 ** (n - 2), 'multiplicities')
    check(three == below and sum(three.values()) == a3, 'triple distributions')
    for p, q in list(one):
        one[p, q] = exact(one[p, q], n - 1 - p - q)
    for p in range(n):
        q = n - 1 - p
        one[p, q] = n * comb(n - 1, p) * counts[p] * counts[q]
    check(all(one[q, p] == v for (p, q), v in one.items()), 'single point duality')
    check(sum(one.values()) == n * counts[n], 'single point total')
    bins = {1: one,
            2: {k: exact(v, 2) for k, v in two.items()},
            3: {(0, k): exact(three[k] + 3 * (single[k] - pair[k]), 6) for k in range(n)}}
    direct = {2: exact(a2, 2), 3: exact(a3, 6), 4: exact(a4, 12)}
    moments = {b: exact(sum(comb(k, b) * v for k, v in three.items()), 6) for b in range(5)}
    return bins, direct, moments


def expansion(n, bins, previous):
    terms = {}
    for t, hist in bins.items():
        for r in range(t, 4):
            for b in range(r, 8 - r):
                terms[t, r, b] = sum(v * comb(i, r - t) * comb(j, b)
                                      for (i, j), v in hist.items())
    a = {}
    for m in range(min(7, n) + 1):
        a[m] = comb(n, m) * previous
        for (t, r, b), value in terms.items():
            if r + b <= m:
                copies = (1 + (r < b)) * comb(n - r - b, m - r - b)
                a[m] += (-1) ** (r - t + b) * copies * value
    return a, terms


def assemble(table, N, counts, hist):
    n = N - 1
    bins, direct, moments = aggregate(table, n, counts)
    a, terms = expansion(n, bins, counts[n])
    for m, v in direct.items():
        check(a.get(m, 0) == v, 'weight for A_%d' % m)
    if n >= 4:
        check(2 * moments[1] == (n - 3) * a[3] - 4 * a[4], 'first triple moment')
    layers = {k + 1: exact(N * v, k + 1) for k, v in a.items()}
    powers = {}
    for k in range(N, max(N - 15, 1) - 1, -1):
        powers[k] = sum(v * d ** k for d, v in hist[N - k])
        value = comb(N, k) * powers[k] - sum(comb(j, k) * layers[j] for j in range(k + 1, N + 1))
        check(layers.setdefault(k, value) == value, 'overlap at k=%d' % k)
    check(set(layers) == set(range(1, N + 1)) and min(layers.values()) > 0, 'layers')
    return a, layers, moments, bins, terms, powers


def topologies(counts):
    row = [1]
    for _ in range(len(counts) - 1):
        row = [a + k * b for k, (a, b) in enumerate(zip([0] + row, row + [0]))]
    # A second calculation counts surjections and forgets the names of the blocks.
    n = len(counts) - 1
    for k, v in enumerate(row):
        check(v * factorial(k) == sum((-1) ** (k - i) * comb(k, i) * i ** n
                                      for i in range(k + 1)), ('Stirling number', n, k))
    return sum(a * b for a, b in zip(counts, row))

#!/usr/bin/env python3
"""Rebuild rows with at most two nonadjacent occupied rim classes from W22."""
from functools import lru_cache
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from wheel_sums import DATA, check, read_table, representatives


@lru_cache(None)
def representative(c, z):
    return (c,) + min(t[i:] + t[:i] for t in (z, z[::-1]) for i in range(6))


def recover(c, f, g, previous):
    u, d = [0] * c, [0] * c
    for lo in range(c):
        for hi in range(c - lo):
            weight = comb(c - 1, lo) * comb(c - 1 - lo, hi)
            for i in range(f + 1):
                for j in range(g + 1):
                    t = representative(c - 1 - lo - hi, (lo, f - i, i, hi, j, g - j))
                    v = previous[t] * weight * comb(f, i) * comb(g, j)
                    u[hi] += v
                    d[lo] += v
    return sum(u), tuple(u), tuple(d)


if __name__ == '__main__':
    previous = {}
    path = DATA.parents[1] / '22/data/W22.tsv'
    with path.open() as source:
        for line in source:
            if not line.startswith('#'):
                *key, w = map(int, line.split()[:8])
                previous[tuple(key)] = w
    check(previous.keys() == set(representatives(19)), 'preceding table')
    total = 0
    for key, value in read_table(DATA / 'W23.tsv', 20).items():
        c, *z = key
        nonempty = [v for v in z if v]
        if c and len(nonempty) <= 2 and all(not (v and z[i - 1]) for i, v in enumerate(z)):
            f, g = (nonempty + [0, 0])[:2]
            check(recover(c, f, g, previous) == value, key)
            total += 1
    print(total, 'rows agree with the calculation from W22, including both distributions.')

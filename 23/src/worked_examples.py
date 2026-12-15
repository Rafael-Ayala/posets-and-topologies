#!/usr/bin/env python3
"""Compute the examples by listing orders on the free points."""
from math import comb

from small_posets import above_masks, CLASSES, posets
from wheel_sums import check


def row(c, rim):
    # Labels 0 through c-1 are in the center. Append x and y.
    n = c + sum(rim)
    types = [a for a, s in zip(CLASSES, (c,) + rim) for _ in range(s)]
    u, d = [0] * c, [0] * c
    w = 0
    mask = (1 << c) - 1
    fixed = [0] * (n + 2)
    for i, signs in enumerate(types):
        for j, s in enumerate(signs, n):
            if s > 0:
                fixed[i] |= 1 << j
            if s < 0:
                fixed[j] |= 1 << i
    for q in posets(n):
        full = [v | b for v, b in zip(q + (0, 0), fixed)]
        if any((full[j] >> i) & 1 and full[i] & ~full[j]
               for j in range(n + 2) for i in range(n + 2)):
            continue
        w += 1
        if c:
            u[bin(above_masks(q)[0] & mask).count('1')] += 1
            d[bin(q[0] & mask).count('1')] += 1
    return w, u, d


if __name__ == '__main__':
    for r, expected in [((2, 0, 0, 0, 0, 1, 0), (10, [7, 3], [7, 3])),
                        ((3, 0, 0, 1, 1, 1, 0), (7009, [4366, 1982, 661], [4368, 1978, 663]))]:
        w, u, d = row(r[0], r[1:])
        check((w, u, d) == expected, r)
        print(r, 'W =', w, 'U =', u, 'D =', d)
    for b in (3, 4):
        print('sum U_i C(3+i,%d) =' % b, sum(f * comb(3 + i, b) for i, f in enumerate(u)))

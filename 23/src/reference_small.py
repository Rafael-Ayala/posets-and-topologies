#!/usr/bin/env python3
"""Test the expansion on individual orders, and the layer identity on their sums."""
from collections import Counter
from math import comb

from small_posets import above_masks, posets
from wheel_sums import check, inputs


def size(s):
    return bin(s).count('1')


def test(q):
    n = len(q)
    above = above_masks(q)
    up, down = [0] * (1 << n), [0] * (1 << n)
    direct = [0] * (n + 1)
    direct[0] = 1
    for s in range(1, 1 << n):
        i = (s & -s).bit_length() - 1
        rest = s & (s - 1)
        up[s], down[s] = up[rest] | above[i], down[rest] | q[i]
        if up[s] & s == 0:
            direct[size(s)] += 1
    predicted = [comb(n, m) for m in range(n + 1)]
    for mset in range(1, 1 << n):
        t = size(mset)
        if 2 * t > n or up[mset] & mset:
            continue
        for r in range(t, n // 2 + 1):
            for b in range(r, n - r + 1):
                v = 0
                s = mset
                while s:
                    sign = (-1) ** (r - size(s) + b)
                    v += sign * comb(size(down[mset]), r - t) * comb(size(up[s]), b)
                    if r < b:
                        v += sign * comb(size(up[mset]), r - t) * comb(size(down[s]), b)
                    s = (s - 1) & mset
                for m in range(r + b, n + 1):
                    predicted[m] += v * comb(n - r - b, m - r - b)
    check(predicted == direct, q)
    return direct


if __name__ == '__main__':
    counts, _ = inputs()
    previous = [1]
    for n in range(1, 7):
        orders = posets(n)
        check(len(orders) == counts[n], n)
        layers = Counter(q.count(0) for q in orders)
        check(all(k * layers[k] == n * previous[k - 1] for k in range(1, n + 1)), n)
        current = [0] * (n + 1)
        for q in orders:
            current = [u + v for u, v in zip(current, test(q))]
        print('n = %d, %d orders, antichain totals' % (n, len(orders)), *current)
        previous = current

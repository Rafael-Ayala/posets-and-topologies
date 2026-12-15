#!/usr/bin/env python3
"""Rebuild the inputs and the arithmetic statements for the Lean kernel."""
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from wheel_sums import DATA, assemble, inputs, read_table, topologies
from verify_congruences import predictions


def lit(v):
    return str(v) if v >= 0 else '(%d)' % v


def generate():
    path = DATA / 'W23.tsv'
    counts, hist = inputs()
    a, layers, _, bins, terms, powers = assemble(read_table(path, 20), 23, counts, hist)
    p = sum(layers.values())
    t = topologies(counts + [p])
    s = ['''/- Arithmetic from the three signed histograms and upper-layer input moments.
   Source W23.tsv SHA-256 %s.
   Enumeration and the reduction to these finite inputs are external. -/
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
namespace Check23

def bin : Nat → Nat → Nat
| _, 0 => 1
| n, k+1 => (n-k) * bin n k / (k+1)

def dot (h : List (Nat × Nat × Int)) (i j : Nat) : Int :=
  h.foldl (fun z r => z + r.2.2 * (bin r.1 i : Int) * (bin r.2.1 j : Int)) 0

def previous : Int := %d''' % (sha256(path.read_bytes()).hexdigest(), counts[-1])]
    for j, h in bins.items():
        data = ['(%d,%d,%s)' % (x, y, lit(v)) for (x, y), v in sorted(h.items()) if v]
        s.append('def h%d : List (Nat × Nat × Int) := [%s]' % (j, ',\n  '.join(data)))
    for (j, r, b), v in terms.items():
        key = 'v%d%d%d' % (j, r, b)
        s.append('def %s : Int := %s' % (key, lit(v)))
        s.append('theorem dot_%s : dot h%d %d %d = %s := by decide +kernel' % (key, j, r-j, b, key))
    for m, v in a.items():
        s.append('def a%d : Int := %d' % (m, v))
        expr = ['(bin 22 %d : Int) * previous' % m]
        for j, r, b in terms:
            if r + b <= m:
                z = (-1) ** (r - j + b) * (1 + (r < b))
                expr.append('%s * (bin %d %d : Int) * v%d%d%d' % (lit(z), 22-r-b, m-r-b, j, r, b))
        s.append('theorem total%d : %s = a%d := by decide +kernel' % (m, ' + '.join(expr), m))
    for k in sorted(layers):
        s.append('def layer%d : Int := %d' % (k, layers[k]))
        if k <= 8:
            s.append('theorem marked%d : %d * layer%d = 23 * a%d := by decide +kernel' % (k, k, k, k-1))
    for k in sorted(powers):
        rhs = ['(bin %d %d : Int) * layer%d' % (j, k, j) for j in range(k, 24)]
        s.append('theorem moment%d : (bin 23 %d : Int) * %d = %s := by decide +kernel' %
                 (k, k, powers[k], ' + '.join(rhs)))
    s.append('def answer : Int := %d' % p)
    total = ' + '.join('layer%d' % k for k in sorted(layers))
    s.append('theorem assembly : %s = answer := by decide +kernel' % total)
    for i, (r, mod) in enumerate(predictions(counts, hist)):
        s.append('theorem residue%d : answer %% %d = %d := by decide +kernel' % (i, mod, r))
    s.append('''
def nextRow (s : List Int) : List Int :=
  (0 :: s).zipWith (· + ·) ((s.zipWith (fun x (k : Nat) => x * (k : Int)) (List.range s.length)) ++ [0])

def stirling : Nat → List Int
| 0 => [1]
| n+1 => nextRow (stirling n)

def orders : List Int := [%s, previous, answer]
def allTop : Int := %d
theorem topologies : ((stirling 23).zipWith (· * ·) orders).sum = allTop := by decide +kernel
theorem offset : allTop - answer = %d := by decide +kernel
''' % (', '.join(map(str, counts[:-1])), t, t-p))
    for name in ('dot_v333', 'total6', 'total7', 'marked7', 'moment8', 'assembly',
                 'residue4', 'topologies', 'offset'):
        s.append('#print axioms ' + name)
    s.append('end Check23\n')
    return '\n'.join(s)


if __name__ == '__main__':
    sys.stdout.write(generate())

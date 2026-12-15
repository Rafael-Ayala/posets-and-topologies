#!/usr/bin/env python3
"""Compare the two counting methods on every size from 3 through 16."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'src'))
from wheel_sums import HEADER, assemble, check, inputs, read_table, representatives


def run():
    exe = ROOT / 'build/blocks'
    counts, hist = inputs()
    lines = subprocess.check_output([exe, '16'], text=True).splitlines()
    direct = [int(s.split()[1]) for s in lines]
    check(direct == counts[:17], 'direct totals')
    print('Direct counts agree through P(16).')
    for m in range(14):
        rows = ''.join(' '.join(map(str, r)) + '\n' for r in representatives(m))
        output = subprocess.check_output([exe, '--rows'], input=rows, text=True)
        path = ROOT / 'build' / ('table%d.tsv' % m)
        path.write_text(HEADER + '\n' + output)
        table = read_table(path, m)
        n = m + 3
        a, layers, *_ = assemble(table, n, direct[:n], hist)
        check(sum(layers.values()) == direct[n], ('sum of layers', n))
        print('%d rows, P(%d) = %d' % (len(table), n, direct[n]), flush=True)


if __name__ == '__main__':
    run()

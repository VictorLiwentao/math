"""Compare all returned coefficients and witnesses with an independent count."""
import csv
from math import comb
from functools import lru_cache
from pathlib import Path
from solve import solve, anchor


def det(A):
    @lru_cache(None)
    def minor(cols):
        if not cols:
            return 1
        i = len(A) - len(cols)
        return sum((-1)**j*A[i][k]*minor(cols[:j]+cols[j+1:])
                   for j, k in enumerate(cols))
    return minor(tuple(range(len(A))))


with (Path(__file__).parent/'detcheck'/'distribution.csv').open() as stream:
    data = list(csv.DictReader(stream))
for n in range(1, 9):
    all_counts = {int(row['abs_det']):int(row['labelled']) for row in data
                  if int(row['n']) == n}
    best = max(all_counts)
    for mode in (False, True):
        d, tail, witness, widths = solve(n, mode)
        assert len(witness) == n and all(len(row) == n and set(row) <= {-1,1}
                                         for row in witness)
        assert abs(det(witness)) == d == best
        if mode:
            num, den = n**n, 1
            while den*best**2 < num:
                den *= 2
        else:
            h = anchor(n)
            num, den = h**n, comb(h, n)
        assert dict(tail) == {v:c for v,c in all_counts.items() if v*v*den >= num}
        print(n, ('adaptive' if mode else 'fixed'), 'D', d, 'attainers', tail[d],
              'tail', len(tail), 'widths', widths, 'OK', flush=True)

from depth import depth
for n in range(1, 7):
    d, count, witness = depth(n)
    all_counts = {int(row['abs_det']):int(row['labelled']) for row in data
                  if int(row['n']) == n}
    assert d == abs(det(witness)) == max(all_counts)
    assert count == all_counts[d]
    print(n, 'depth', 'D', d, 'attainers', count, 'OK', flush=True)

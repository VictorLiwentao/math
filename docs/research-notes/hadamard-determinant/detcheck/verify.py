"""Independent integer checks on distribution.csv. Run python3 verify.py."""
import csv
import itertools
import math
from collections import Counter
from pathlib import Path

base = Path(__file__).resolve().parent


def direct(n):
    """No symmetry reductions after fixing the positive first row and column."""
    m = n - 1
    terms = []
    for p in itertools.permutations(range(m)):
        inv = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        term = sum(1 << (m*i + p[i]) for i in range(m))
        terms.append((term, (-1)**inv))
    count = Counter()
    for binary in range(1 << (m*m)):
        det = sum(sign for term, sign in terms if (binary & term) == term)
        count[det * ((-2)**m)] += 1
    return count


with (base/'distribution.csv').open() as handle:
    rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(handle)]

assert set(row['n'] for row in rows) == set(range(1, 9))
maxima = []
for n in range(1,9):
    records = [row for row in rows if row['n'] == n]
    assert len(set(r['abs_det'] for r in records)) == len(records)
    max_record = max(records, key=lambda row: row['abs_det'])
    maxima.append(max_record)
    signed = Counter()
    for row in records:
        det = row['abs_det']
        assert 0 <= det*det <= n**n and det % (1 << (n-1)) == 0
        assert row['normalized'] > 0
        assert row['labelled'] == row['normalized'] * (1 << (2*n-1))
        if det:
            assert row['normalized_positive']+row['normalized_negative']==row['normalized']
            assert row['labelled_positive']==row['labelled_negative']==row['labelled']//2
            signed[det]=row['normalized_positive']
            signed[-det]=row['normalized_negative']
        else:
            assert row['normalized_positive']==row['normalized_negative']==0
            assert row['labelled_positive']==row['labelled_negative']==0
            signed[0]=row['normalized']
    if n<=5:
        assert direct(n)==signed
    cardinality = 1 << (n*n)
    fourth = sum(((-2)**k) * math.comb(n-k+2,2) *
                 (math.factorial(n)**2 // math.factorial(k)) for k in range(n+1))
    for power, expectation in [(0,1),(2,math.factorial(n)),(4,fourth)]:
        assert sum(r['labelled']*r['abs_det']**power for r in records)==cardinality*expectation
    print(f"n={n} | values={len(records)} | maximum={max_record['abs_det']} | "
          f"normalized={max_record['normalized']} | labelled={max_record['labelled']} | "
          f"moments 0, 2, 4 verified" + (", exhaustive verification" if n<=5 else ""))

with (base/'maxima.csv').open('w', newline='') as out:
    w = csv.DictWriter(out, fieldnames=list(rows[0]),lineterminator='\n')
    w.writeheader()
    w.writerows(maxima)

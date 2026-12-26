"""Exact small-law checks of the random deletion argument (standard library)."""
from fractions import Fraction as Q
from itertools import product
from math import comb


def run():
    count = 0
    comparisons = 0
    # Bases can have dependent coordinates, ties and atoms at their medians.
    # Each law is represented by a list of atoms with repetition.
    for n in range(1, 6):
        samples = [
            list(product((-1, 1), repeat=n)),
            [tuple(((3 * i + 1) * j + i * i) % 9 - 4 for i in range(n))
             for j in range(9)],
            [tuple((1 - 2 * (j % 2)) * ((i + j // 2) % 4) for i in range(n))
             for j in range(10)],
        ]
        for pts in samples:
            m = [sorted(c)[len(pts) // 2] for c in zip(*pts)]
            pts = [[max(0, v - a) for v, a in zip(y, m)] for y in pts]
            ranks = [sorted(range(n), key=lambda i: -x[i]) for x in pts]
            values = [[x[i] for i in r] + [0] for r, x in zip(ranks, pts)]
            subs = range(1 << n)
            data = [[max([0] + [v for i, v in enumerate(y) if s >> i & 1])
                     for y in pts] for s in subs]
            for K in range(1, n + 1):
                den = (2*K)**n
                w = [(2*K-1)**(n-s.bit_count()) for s in subs]
                assert sum(w) == den
                for ix, x in enumerate(pts):
                    top = sum(1 << i for i in ranks[ix][:K])
                    mass = [0] * len(subs)
                    success = [0] * K
                    for s in subs:
                        t = s & ~top
                        mass[t] += w[s]
                        if (s & top).bit_count() != 1:
                            continue
                        i = (s & top).bit_length() - 1
                        rank = ranks[ix].index(i)
                        for iy, y in enumerate(pts):
                            if y[i] == 0:
                                success[rank] += w[s]
                                assert data[s][iy] == data[t][iy]
                                assert data[s][ix] - data[t][ix] >= x[i] - values[ix][K]
                                count += 1
                    assert all(mass[s] <= 2*w[s] for s in subs)
                    for k in range(1, K+1):
                        assert sum(success[:k])*8*K >= den*len(pts)*k
                for p in [1, 2, 3, 5]:
                    Bp = max(sum(abs(a-b)**p for a in row for b in row) for row in data)
                    for k in range(1, K+1):
                        gp = sum((z[k-1]-z[K])**p for z in values)
                        assert k*len(pts)*gp <= 24**p*K*Bp
                        comparisons += 1
    # Second-moment estimate in the product example, for rational success rates.
    for n in range(1, 33):
        for j in range(1, 18):
            t = Q(j, 17)
            if n*t < Q(1, 2):
                continue
            prob = sum(comb(n,k)*t**k*(1-t)**(n-k) for k in range(n+1)
                       if 2*k >= n*t)
            assert prob >= Q(1, 12)
    print(count, "deletion events,", comparisons, "moment comparisons passed.")
    print("Binomial tail tests passed.")


if __name__ == "__main__":
    run()

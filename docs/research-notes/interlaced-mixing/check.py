"""Finite checks for the dyadic example. Requires only Python 3.9+."""
from itertools import product, combinations
from math import sqrt, comb, prod


def clip(x, bound):
    return max(-bound, min(x, bound))


def trunc_mean(A, t):
    return sum(clip(sum(A[i] for i in range(t-2**j, t))/sqrt(2**j), j**0.25)
               /(8*j*sqrt(2**j)) for j in range(1, 4))


def law(means):
    return tuple(prod((1+s*m)/2 for s, m in zip(y, means))
                 for y in product((-1, 1), repeat=len(means)))


def future_test():
    count = 0
    for future in product((-1, 1), repeat=2):
        laws = []
        for past in product((-1, 1), repeat=8):
            A = dict(zip(range(-7, 3), past+future))
            m = tuple(trunc_mean(A, t) for t in (1, 2, 3))
            assert max(map(abs, m)) < 0.5
            p = law(m)
            assert abs(sum(p)-1) < 1e-12
            laws.append((m, p))
        for (m, p), (n, q) in combinations(laws, 2):
            for t, (u, v) in enumerate(zip(m, n), 1):
                bound = sum((j**-0.75)/(4*sqrt(2**j))
                            for j in range(1, 4) if 2**j >= t)
                assert abs(u-v) <= bound + 1e-12
            tv = sum(abs(x-y) for x, y in zip(p, q))/2
            h2 = sum((sqrt(x)-sqrt(y))**2 for x, y in zip(p, q))
            energy = sum((x-y)**2 for x, y in zip(m, n))
            assert tv*tv <= h2 + 1e-12
            assert h2 <= energy/2 + 1e-12
            count += 1
    print(f"{count} conditional law comparisons on the three-scale truncation")


def filter_test():
    count = 0
    for N in range(2, 65):
        for j in range(1, N.bit_length()):
            q = 2**j
            for b in range(1, 17):
                for a in range(b):
                    # Exact squared norm after multiplying by (b*q)^2.
                    hits = {i: 0 for i in range(1-q, N+1)}
                    for t in range(1, N+1):
                        if t % b == a:
                            for i in range(t-q, t):
                                hits[i] += 1
                    l2 = sum((b*hits[i] - q*(i >= 1))**2 for i in hits)
                    assert l2 <= N*b*b + 2*q*(b*q)**2
                    count += 1
    print(f"{count} exact progression and boundary calculations")


def moment_test():
    for j in range(1, 10):
        q = 2**j
        fourth = sum(comb(q, r)*(2*r-q)**4 for r in range(q+1))
        assert fourth == (3*q*q-2*q)*2**q
        loss = sum((comb(q, r)/2**q) *
                   max(0, abs(2*r-q)/sqrt(q)-j**0.25)**2 for r in range(q+1))
        assert loss <= 3/sqrt(j)
    print("Fourth moments and clipping bounds checked at nine dyadic scales")


if __name__ == "__main__":
    future_test()
    filter_test()
    moment_test()

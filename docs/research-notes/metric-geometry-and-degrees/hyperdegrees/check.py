"""Finite checks for the vote and the shift. Run with python3 check.py."""

from fractions import Fraction as F
from itertools import combinations, product


def pruning():
    d = 4096
    p = F(1, 64)
    threshold = F(1, 8)
    # For x in [0,p], 4*(1-x)/(d*(threshold-x)**2) is at most this.
    ratio = F(4, d) / (threshold - p) ** 2
    assert ratio == F(4, 49) < F(1, 2)
    bad = F(2, 1024)
    assert bad < F(1, 128)
    assert bad + p / 2 <= p
    assert 2 * bad < p
    assert 1 - 2 * p == F(31, 32)
    minimum = int(d * (1 - threshold)) + 1
    assert 2 * minimum - d > 3 * d // 4 > d // 2
    print(f"Pruning bounds OK. Contraction factor at most {ratio}.")


def certificates():
    # In the ternary case every depth-two majority tree contains one
    # with precisely two children everywhere above the leaves.
    pairs = list(combinations(range(3), 2))
    trees = [
        frozenset(3 * i + j for i, subset in zip(root, level) for j in subset)
        for root in pairs
        for level in product(pairs, repeat=2)
    ]
    assert len(set(trees)) == 27
    assert all(s & t for s, t in product(trees, repeat=2))

    def vote(bits):
        for b in (0, 1):
            if bits.count(b) >= 2:
                return b
        return None

    outcomes = {None: 0, 0: 0, 1: 0}
    for leaves in product((None, 0, 1), repeat=9):
        # None means an undefined transition on this branch.
        result = vote([vote(leaves[k:k + 3]) for k in (0, 3, 6)])
        certified = {
            b
            for b in (0, 1)
            if any(all(leaves[i] == b for i in tree) for tree in trees)
        }
        assert certified == (set() if result is None else {result})
        outcomes[result] += 1
    assert outcomes == {None: 13117, 0: 3283, 1: 3283}
    print(f"All 3^9 leaf assignments OK. Counts {outcomes}.")


def shifts():
    # A branch uses only positive generators, so its group coordinates
    # are positive words. Compose the shifts directly as array maps.
    def theta(r, s):
        return lambda j, g: r(j + 1, (s,) + g)

    def read(r, word):
        for s in word:
            r = theta(r, s)
        return r(0, ())

    def original(j, g):
        return (j + sum((k + 1) * s for k, s in enumerate(g))) % 2

    checks = 0
    for a in product((0, 1), repeat=6):
        def flipped(j, g):
            return original(j, g) ^ (a[j] if j >= 0 else 0)

        for n in range(6):
            for word in product(range(3), repeat=n):
                assert read(original, word) == original(n, word)
                assert read(original, word) ^ read(flipped, word) == a[n]
                checks += 1
    print(f"Row recovery OK in {checks} cases.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by omitting -O.")
    pruning()
    certificates()
    shifts()

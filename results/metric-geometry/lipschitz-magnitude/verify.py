"""Exact checks of the one-point and Hausdorff estimates at lattice scale log(2)."""
from fractions import Fraction as Q
from itertools import combinations


def h(g):
    return Q(2**g-1, 2**g+1)


def mag(a):
    return 1+sum(h(y-x) for x, y in zip(a, a[1:]))


def haus(a, b):
    return max(max(min(abs(x-y) for y in t) for x in s) for s, t in ((a, b), (b, a)))


def main():
    t = [1, 2, 4, 8, 16, 32]
    sets = [a for k in range(1, len(t)+1) for a in combinations(t, k)]
    values = {a: mag(a) for a in sets}
    for a, b in combinations(sets, 2):
        r = haus(a, b)
        n = sum(any(y != x and abs(y-x) <= r for y in t) for x in t)
        assert abs(values[a]-values[b]) <= n
    for a in range(1, 9):
        for b in range(1, 9):
            assert h(a)+h(b)-h(a+b) == h(a)*h(b)*h(a+b)
    print("One-point identity and all 1,953 Hausdorff comparisons verified.")


if __name__ == "__main__":
    main()

"""Check the six-point witness and each side of the transition in exact arithmetic."""
from fractions import Fraction as Q
from itertools import product


def main():
    parts = [0]*3+[1]*3
    d = [[0 if i == j else 2 if a == b else 1 for j, b in enumerate(parts)]
         for i, a in enumerate(parts)]
    uniform = [Q(1, 6)]*6
    assert {sum(a*p for a, p in zip(row, uniform)) for row in d} == {Q(7, 6)}
    for q in (Q(1, 3), Q(1, 2), Q(3, 4)):
        k = [[q**a for a in row] for row in d]
        values = {}
        for counts in product(range(7), repeat=6):
            if sum(counts) != 6:
                continue
            p = [Q(a, 6) for a in counts]
            values[counts] = sum(pi*pj*k[i][j] for i, pi in enumerate(p)
                                 for j, pj in enumerate(p))
        opt = {point for point, v in values.items() if v == min(values.values())}
        left, right, both = (2, 2, 2, 0, 0, 0), (0, 0, 0, 2, 2, 2), (1,)*6
        expected = {left, right} if q > Q(1, 2) else {both}
        if q == Q(1, 2):
            expected = {left, right, both}
        assert opt == expected
    print("Three regimes checked on all 462 denominator-six probabilities each.")


if __name__ == "__main__":
    main()

"""Exact finite checks of the one-site drift and jump estimates in Section 3.

Run with Python 3.10 or later. This checks small configurations directly from the
generator. It is not used in the proof of the estimates for arbitrary n and k.
"""
from fractions import Fraction as Q
from math import lcm


def compositions(total, length):
    if length == 1:
        yield (total,)
        return
    for m in range(total + 1):
        for rest in compositions(total - m, length - 1):
            yield (m,) + rest


def rate_tables(limit):
    # Multiplication by a common denominator preserves every tested inequality.
    for alpha in (0, 2, 3, 5):
        if alpha == 0:
            yield "linear", list(range(limit + 1))
            continue
        values = [(1 - Q(1, r + 1) ** (alpha - 1)) / (alpha - 1)
                  for r in range(limit + 1)]
        scale = lcm(*(v.denominator for v in values))
        yield f"alpha={alpha}", [int(scale * v) for v in values]
    yield "constant", [int(r > 0) for r in range(limit + 1)]
    yield "capped", [min(r, 3) for r in range(limit + 1)]
    yield "harmonic", [sum(lcm(*range(1, limit + 1)) // j
                           for j in range(1, r + 1)) for r in range(limit + 1)]


def check(x, rates, name):
    n = len(x)
    k = sum(x) + 1
    R = (k + n - 1) // n
    G = rates[R]
    defect = rates[2 * R] - Q(sum(rates[r] for r in x), n)

    def moment(y):
        return Q(sum(sum(min(j, 2 * R) for j in range(r)) for r in y), n)

    def potential(y, i):
        return 6 * Q(y[i], R) - moment(y) / R**2

    # Keep every ordered jump, including self loops. Use the raw departure
    # rates as integer weights and divide by n when applying the generator.
    jumps = []
    for source, count in enumerate(x):
        if count:
            for dest in range(n):
                y = list(x)
                y[source] -= 1
                y[dest] += 1
                jumps.append((rates[count], tuple(y)))

    base = moment(x)
    drift = sum(w * (moment(y) - base) for w, y in jumps) / n if jumps else Q(0)
    if defect < R * (rates[2 * R + 1] - rates[2 * R]):
        raise AssertionError(("defect", name, x))
    if drift < Q(G, 4) - 5 * R * defect:
        raise AssertionError(("truncation", name, x))
    for i, r in enumerate(x):
        D = rates[r + 1] - rates[r]
        excess = max(rates[r] - rates[2 * R], 0)
        H = Q(G, 4 * R**2) + defect / R + Q(6 * excess, R)
        u = potential(x, i)
        Lu = Q(0)
        bracket = Q(0)
        for w, y in jumps:
            step = potential(y, i) - u
            Lu += w * step
            bracket += w * step**2
        if -Lu / n < H - 12 * D or bracket / n > 600 * H:
            raise AssertionError(("potential", name, x, i))
    return n


def main():
    sectors = [(n, k) for n in range(2, 6) for k in range(1, 9)]
    sectors += [(2, 26), (3, 17), (4, 12)]
    checked = 0
    for name, rates in rate_tables(32):
        for n, k in sectors:
            for x in compositions(k - 1, n):
                checked += check(x, rates, name)
    print(f"Passed {checked} rate, configuration and site checks.")


if __name__ == "__main__":
    main()

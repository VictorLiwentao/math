"""Finite consistency tests for the discrete exact phi-profile construction.

Run with Python 3.9+ and the standard library.  All arithmetic is exact.
Finite tests cannot certify the general theorem, countable products, or limits.
Probability vectors use the order (0, 1) for binary observables.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod


def check(test, *context):
    if not test:
        raise AssertionError(context)


def law(masses):
    masses = tuple(masses)
    check(min(masses) >= 0 and sum(masses) == 1, "invalid probability law", masses)
    return masses


def mix(p, x, y):
    """(1-p)x + py."""
    check(0 <= p <= 1 and len(x) == len(y))
    return law((1 - p) * u + p * v for u, v in zip(x, y))


def tensor(x, y):
    return tuple(u * v for u in x for v in y)


def check_common(x, y, common, mass):
    """Check the proposed common submeasure and TV by separate calculations."""
    check(len(x) == len(y) == len(common))
    check(sum(common) == mass and sum(x) == 1 and sum(y) == 1)
    check(all(0 <= z <= min(u, v) for u, v, z in zip(x, y, common)),
          "pointwise bound", x, y, common)
    tv = sum(max(Q(0), u - v) for u, v in zip(x, y))
    check(tv <= 1 - mass, "TV", tv, mass)


def priority_cdf(k, a):
    """P(A<a) by summing the individual masses, including ties at zero."""
    t = Q(1, 2**k)
    result = sum(((1 - t) * t**s for s in range(a)), Q(0))
    check(result == 1 - t**a)
    return result


def channels(k, c):
    r = min(c, 1 - c, Q(1, 2**k))
    f = law([c, 1 - c])
    h1 = law([Q(0), Q(1)])
    h0 = law((x - r * y) / (1 - r) for x, y in zip(f, h1))
    check(0 < r < 1 and mix(r, h0, h1) == f, "unseen key", k, c)
    for h in (h0, h1):
        check(all((1 - c) * y <= x for x, y in zip(f, h)), "density", k, c)
    return f, (h0, h1)


def gate(k, c, a):
    return c / (1 - (1 - c) * priority_cdf(k, a)**(k - 1))


def geometry(k, cap):
    """Enumerate the full relevant priority windows at lags 1 through k+1.

    The priorities are min(A,cap), so there are ties even at the top.
    The strict comparison probability P(A<a) is unchanged at every tested a.
    The integer weights are the exact masses times 2**(k*cap).
    """
    base = 2**k
    weights = [(base - 1) * base**(cap - 1 - j) for j in range(cap)] + [1]
    check(sum(weights) == base**cap)
    counts = Counter()
    for lag in range(1, k + 2):
        crossing = tuple(range(lag - k, 1))
        potential = tuple(range(lag, lag + k - 1))
        # Starts i are observed by their reply at i+k.  Affected future
        # starts have at least one priority neighbor strictly before lag.
        considered = crossing + potential
        if not considered:  # k=1, lag=2
            continue
        neighborhoods = {i: tuple(j for j in range(i-k+1, i+k) if i != j)
                         for i in considered}
        lo = min(considered) - k + 1
        hi = max(considered) + k - 1
        check(all(i + k >= lag and i <= 0 for i in crossing))
        check(all(j - k + 1 < lag for j in potential))
        check((lag + k - 1) - k + 1 == lag)
        if lag > k:
            check(not crossing and all(j - k + 1 > 0 for j in potential))

        # Sum over unseen priorities at each fixed observed future window.
        # Empty left or right windows are permitted.
        seen = tuple(range(max(lag, lo), hi+1))
        hidden = tuple(range(lo, min(lag, hi+1)))
        for right in product(range(cap+1), repeat=len(seen)):
            a = dict(zip(seen, right))
            candidates = [j for j in potential
                          if all(a[j] > a[t] for t in neighborhoods[j] if t >= lag)]
            check(len(candidates) <= 1, "two candidates", k, lag, right)
            denom = numer = 0
            for left in product(range(cap+1), repeat=len(hidden)):
                a.update(zip(hidden, left))
                wins = {i for i in considered
                        if all(a[i] > a[t] for t in neighborhoods[i])}
                cross = wins.intersection(crossing)
                other = wins.intersection(potential)
                check(len(cross) <= 1 and other <= set(candidates), "competition", a)
                counts["priority windows"] += 1
                if cross and other:
                    counts["simultaneous wins"] += 1
                if candidates:
                    weight = prod(weights[v] for v in left)
                    denom += weight
                    if other:
                        numer += weight
            if candidates:
                j, = candidates
                missing = lag + k - 1 - j
                check(1 <= missing <= k-1)
                check(Q(numer, denom) == priority_cdf(k, a[j])**missing,
                      "conditional win probability", k, lag, right, j)
                counts["weighted candidate tests"] += 1
    return counts


def pair_test(k, c, a, missing, key, wins, mu):
    f, h = channels(k, c)
    w = gate(k, c, a)
    q = priority_cdf(k, a)**missing
    check(0 <= w <= 1 and 1-w >= (1-c)*(1-w*q))
    nu = mix(w*q, f, h[key])
    nu_prime = mix(w if wins else Q(0), f, h[key])
    check(all(y >= (1-c)*x for x, y in zip(nu, nu_prime)),
          "future response", k, c, a, missing, key, wins)
    conditional = tensor(mu, nu_prime)
    marginal = tensor(f, nu)
    common = tuple((1-c)*x for x in tensor(mu, nu))
    check_common(conditional, marginal, common, 1-c)
    return conditional, marginal, common


def arithmetic():
    counts = Counter()
    heights = [Q(1, 101), Q(1, 8), Q(1, 3), Q(1, 2),
               Q(2, 3), Q(7, 8), Q(100, 101)]
    for k, c in product((1, 2, 3, 4, 6, 10), heights):
        f, h = channels(k, c)
        for a in (0, 1, 2, 4, 9):
            w = gate(k, c, a)
            r = min(c, 1-c, Q(1, 2**k))
            # Average the two possible keys *after* applying the gate.
            check(mix(r, mix(w, f, h[0]), mix(w, f, h[1])) == f)
            for missing, key, wins in product(range(k), range(2), (False, True)):
                # Include missing=0 as an algebraic endpoint, and test the
                # two pure branches as well as arbitrary actual mixtures.
                for mu in (f, h[0], h[1], mix(w, f, h[0]), mix(w, f, h[1])):
                    pair_test(k, c, a, missing, key, wins, mu)
                    counts["two-response bounds"] += 1
    return counts


def products():
    counts = Counter()
    # Exercise a product whose factors each have two potentially varying
    # replies. Check the tensor submeasure entry by entry.
    heights = (Q(1, 5), Q(4, 5), Q(1, 2))
    for choices in product(range(8), repeat=len(heights)):
        x = y = z = (Q(1),)
        for k, (bits, c) in enumerate(zip(choices, heights), start=2):
            mu = channels(k, c)[1][bits & 1]
            u, v, m = pair_test(k, c, 2, k-1, (bits >> 1) & 1,
                                bool(bits & 4), mu)
            x, y, z = tensor(x, u), tensor(y, v), tensor(z, m)
        check_common(x, y, z, prod(1-c for c in heights))
        counts["four-outcome products"] += 1

    # All nonincreasing length-four prefixes on this grid, with every
    # allowable constant tail on the same grid.
    grid = (Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1))
    for b in product(grid, repeat=5):
        if any(x < y for x, y in zip(b, b[1:])) or b[-1] == Q(1, 4):
            continue
        c = tuple(Q(0) if y == 1 else (x-y)/(1-y) for x, y in zip(b, b[1:]))
        p = 1-b[-1]
        check(all(0 <= h <= 1 for h in c))
        for n in range(1, 6):
            check(1-p*prod(1-h for h in c[n-1:]) == b[n-1],
                  "telescoping", b, n)
            # A finite lower-bound event: condition on priority a and
            # key 1. The zero-height layers are skipped. Height 1 and
            # tail 1 use a delayed or permanent geometric variable.
            previous = Q(-1)
            for a in (0, 1, 3, 12):
                atom = Q(1, 2**(a+1))
                marginal = atom if p == 0 else p
                conditional = Q(1)
                for k in range(n, 5):
                    h = c[k-1]
                    if h == 1:
                        marginal *= atom
                    elif h:
                        marginal *= 1-h
                        win = priority_cdf(k, a)**(2*(k-1))
                        conditional *= 1-h + h*win*gate(k, h, a)
                lower = conditional - marginal
                check(0 <= lower <= b[n-1] and lower >= previous,
                      "finite witness", b, n, a, lower)
                previous = lower
            check(b[n-1] - previous < Q(1, 1000), "witness error", b, n)
            counts["profile and lag tests"] += 1
    return counts


if __name__ == "__main__":
    totals = Counter()
    for k, cap in ((1, 2), (2, 3), (3, 2), (4, 1)):
        totals.update(geometry(k, cap))
    check(totals["simultaneous wins"] > 0)
    totals.update(arithmetic())
    totals.update(products())
    for name, count in sorted(totals.items()):
        print(f"{name}: {count}")
    print("All finite checks passed using exact arithmetic.")

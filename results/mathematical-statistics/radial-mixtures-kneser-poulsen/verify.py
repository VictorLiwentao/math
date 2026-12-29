"""Exact check of the wall coefficient identity used in the geometric proof."""
from itertools import combinations

weights = (1, 2, 3, 5, 7)
indices = frozenset(range(len(weights)))

def subsets(items):
    for size in range(len(items) + 1):
        for choice in combinations(sorted(items), size):
            yield frozenset(choice)

def hinge(items):
    return max(0, sum(weights[i] for i in items) - 6)

coefficients = {}
for items in subsets(indices):
    coefficients[items] = sum(
        (-1) ** (len(items) - len(part)) * hinge(part)
        for part in subsets(items)
    )
assert min(coefficients.values()) < 0
count = 0
for i, j in combinations(sorted(indices), 2):
    pair = frozenset((i, j))
    for active in subsets(indices - pair):
        wall = sum(coefficients[part | pair] for part in subsets(active))
        mixed = hinge(active | pair) - hinge(active | {i}) - hinge(active | {j}) + hinge(active)
        assert wall == mixed and mixed >= 0
        count += 1
print(f"{count} mixed-difference wall coefficients verified exactly")


# On each interval [a,b] between knots the Jensen gap is c + d*t.
# Its integral against dt/t is c*(log b - log a) + d*(b-a).
# Compare the symbolic coefficients directly, without numerical logarithms.
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement


def check_information(values):
    prior = (Q(1, 6), Q(1, 3), Q(1, 2))
    m = sum(w*x for w, x in zip(prior, values))
    knots = sorted(set((0, m, *values)))
    observed, expected = defaultdict(Q), defaultdict(Q)
    constant = Q(0)
    for a, b in zip(knots, knots[1:]):
        c = sum(w*x for w, x in zip(prior, values) if x > a) - (m if m > a else 0)
        d = (1 if m > a else 0) - sum(w for w, x in zip(prior, values) if x > a)
        assert c + a*d >= 0 and c + b*d >= 0
        if a == 0:
            assert c == 0
        observed[b] += c
        observed[a] -= c
        constant += d*(b-a)
    for w, x in zip(prior, values):
        expected[x] += w*x
    expected[m] -= m
    assert constant == 0 and all(observed[t] == expected[t] for t in knots)


if not __debug__:
    raise SystemExit("Run without -O to enable the exact assertions.")
triples = list(combinations_with_replacement((Q(0), Q(1, 3), Q(1), Q(2), Q(5)), 3))
for values in triples:
    check_information(values)
print(f"{len(triples)} hinge integrals verified with exact logarithm coefficients")

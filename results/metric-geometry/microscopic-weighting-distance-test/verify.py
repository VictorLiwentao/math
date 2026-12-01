"""Recover the two singular examples from signed assignment costs alone."""
from collections import Counter
from fractions import Fraction
from itertools import permutations

def microscopic_weights(distances):
    n = len(distances)
    lists = [Counter() for _ in range(n + 1)]
    for perm in permutations(range(n)):
        inversions = sum(perm[a] > perm[b] for a in range(n) for b in range(a + 1, n))
        sign = (-1) ** inversions
        total = sum(distances[i][j] for i, j in enumerate(perm))
        lists[0][total] += sign
        for i, j in enumerate(perm):
            lists[j + 1][total - distances[i][j]] += sign
    for k in range(len(lists[0])):
        moments = [sum(sign * cost**k for cost, sign in counts.items()) for counts in lists]
        if moments[0]:
            return [Fraction(value, moments[0]) for value in moments[1:]]
        if any(moments[1:]):
            raise ArithmeticError("Weighting has a pole")
    raise ArithmeticError("Identically vanishing denominator")

# P(2,3/2), with distances multiplied by 2.
p = [[0 if i == j else 4 if max(i,j) < 3 else 3 if min(i,j) >= 3 else 2
      for j in range(5)] for i in range(5)]
# Q(3/4,2), with distances multiplied by 4. The first orbit is a square cycle.
def q_distance(i, j):
    if i == j:
        return 0
    if max(i,j) < 4:
        return 6 if abs(i-j) == 2 else 3
    return 8 if min(i,j) >= 4 else 4

q = [[q_distance(i, j) for j in range(7)] for i in range(7)]
assert microscopic_weights(p) == [-1, -1, -1, 2, 2]
assert microscopic_weights(q) == [1, 1, 1, 1, -1, -1, -1]
print("Both singular-family vectors recovered from full permutation lists")

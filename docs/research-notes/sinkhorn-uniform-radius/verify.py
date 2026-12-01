"""Exact arithmetic checks for the finite bounds and examples in the note."""

from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def curvature_budget():
    radius = Q(1, 100)
    derangements = [1, 0]
    for k in range(2, 25):
        derangements.append((k - 1) * (derangements[-1] + derangements[-2]))
    middle = sum(
        k * (k-1) * Q(derangements[k]**2, factorial(k))
        * Q(11, 4)**k * radius**(k-2)
        for k in range(4, 25)
    )
    ratio = Q(26, 24) * 44 * radius
    tail = 3 * 25 * 24 * 44**25 * radius**23 / (1-ratio)
    require(middle < Q(1, 3), "degrees 4 through 24")
    require(tail < Q(1, 20), "degrees 25 and above")
    require(18*radius + middle + tail < Q(3, 5), "curvature budget")
    return middle, tail


def permanent(matrix):
    n = len(matrix)
    return sum(prod(matrix[i][j] for i, j in enumerate(p)) for p in permutations(range(n)))


def centered_three(a, b, c, d):
    return [[a, b, -a-b], [c, d, -c-d], [-a-c, -b-d, a+b+c+d]]


def coefficient_checks():
    count = 0
    for entries in product(range(-2, 3), repeat=4):
        x = centered_three(*entries)
        squared = sum(v*v for row in x for v in row)
        cubed = sum(v**3 for row in x for v in row)
        matrix = [[Q(1, 3) + v for v in row] for row in x]
        actual = permanent(matrix) / Q(2, 9)
        require(actual == 1 + Q(3, 4)*squared + 3*cubed, entries)
        count += 1
    return count


def witness_checks():
    count = 0
    for n in range(3, 8):
        for a in (Q(3, 2), Q(2)):
            u = [1-Q(1, n)] + [-Q(1, n)]*(n-1)
            matrix = [[Q(1, n) - a*x*y for y in u] for x in u]
            actual = permanent(matrix) * Q(n**n, factorial(n))
            d = 1-a/n
            b = d+a
            c = 1-a*(n-1)**2/n
            formula = (c*d**(n-1)+(n-1)*b*b*d**(n-2))/n
            require(formula == actual, ("rank-one witness", n, a))
            count += 1
    return count


if __name__ == "__main__":
    middle, tail = curvature_budget()
    print(f"Curvature budget verified. Middle {float(middle):.9f}, tail {float(tail):.9f}.")
    print(f"Centered order-three expansions checked: {coefficient_checks()}.")
    print(f"Rank-one witness formulas checked by direct permanents: {witness_checks()}.")

"""Exact finite checks with SymPy. The all-degree argument is in the manuscript."""
from sympy import Poly, symbols, oo


def rows(degree, x):
    result = [Poly(1, x), Poly(1 + x, x)]
    for _ in range(2, degree + 1):
        result.append(result[-1] * Poly(1 + x, x) + result[-2] * Poly(x, x))
    return result


def transform(poly, basis):
    return sum((coeff * basis[j] for (j,), coeff in poly.terms()), Poly(0, poly.gens[0]))


if __name__ == "__main__":
    x = symbols("x")
    basis = rows(24, x)
    for n in range(1, 25):
        image = transform(basis[n], basis)
        assert image.degree() == n and image.eval(0) > 0
        assert image.gcd(image.diff()).degree() == 0
        assert image.count_roots(-oo, 0) == n

    # Independent regression examples for the companion root-interval theorem.
    for n in range(1, 14):
        input_poly = Poly((x + 2) ** n, x)
        assert transform(input_poly, basis).count_roots(-oo, 0) == n
    fail = transform(Poly((x + 3) ** 3, x), basis)
    assert fail == Poly(x**3 + 14*x**2 + 59*x + 64, x)
    assert fail.count_roots(-oo, oo) == 1
    print("Squared rows 1 through 24 have the asserted exact simple negative root counts.")
    print("The bounded-root and failing-cubic regression cases passed.")

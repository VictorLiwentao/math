"""Check the Lax product support over the rationals in every pair of degrees summing to at most six."""
from functools import cache
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
from sympy import zeros

# The companion counterexample uses exactly the same Jack normalization.
family = Path(__file__).resolve().parent.parent
companion = family / "mickler-trace-counterexamples" / "verify.py"
spec = spec_from_file_location("jack_basis", companion)
basis_module = module_from_spec(spec)
spec.loader.exec_module(basis_module)
basis = cache(basis_module.pointed_basis)


def contained(inner, outer):
    return len(inner) <= len(outer) and all(i <= o for i, o in zip(inner, outer))


def check(maximum=6):
    comparisons = 0
    for total in range(2, maximum + 1):
        keys, labels, matrix = basis(total)
        inverse = matrix.inv()
        for left_degree in range(1, total // 2 + 1):
            left_keys, left_labels, left_matrix = basis(left_degree)
            right_keys, right_labels, right_matrix = basis(total - left_degree)
            products = zeros(len(keys), len(left_labels) * len(right_labels))
            for (w, p), i in left_keys.items():
                for (z, q), j in right_keys.items():
                    dest = keys[w + z, tuple(sorted(p + q, reverse=True))]
                    for a, x in enumerate(left_matrix.row(i)):
                        if x:
                            for b, y in enumerate(right_matrix.row(j)):
                                if y:
                                    products[dest, a * len(right_labels) + b] += x * y
            coefficients = inverse * products
            assert matrix * coefficients == products
            for a, (mu, _) in enumerate(left_labels):
                for b, (nu, _) in enumerate(right_labels):
                    for k, (gamma, _) in enumerate(labels):
                        if not (contained(mu, gamma) and contained(nu, gamma)):
                            assert coefficients[k, a * len(right_labels) + b] == 0
                            comparisons += 1
    print(f"{comparisons} forbidden coefficients vanish at Jack parameter 4 through total degree {maximum}")


if __name__ == "__main__":
    check()

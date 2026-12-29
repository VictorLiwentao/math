"""Independent rational checks of the two variance normalizations in Section 4."""
from fractions import Fraction as Q
from math import comb, factorial


def a_squared(j):
    return (j + 1) * (j + 2)


def integral(d, m):
    """Integrate s^d (1-s)^(m-1) on [0, 1] by expanding the polynomial."""
    return sum(Q((-1)**j * comb(m-1, j), d+j+1) for j in range(m))


def check(d, m):
    # Each coordinate on the cube of half-width R*s has second moment R²s²/3.
    R_squared = Q(3*a_squared(d+m), a_squared(d))
    layer_variance = R_squared * integral(d+2, m) / (3*integral(d, m))
    assert layer_variance == 1

    # Integrate directly on shells of the first marginal, with weight (1-s)^m.
    # The derivative of the integral of x_1² over [-s,s]^d is
    # 2^d (d+2) s^(d+1)/3, while the volume derivative is 2^d d s^(d-1).
    shell_variance = (R_squared * (d+2) * integral(d+1, m+1)
                      / (3*d * integral(d-1, m+1)))
    assert shell_variance == 1
    assert R_squared > 3
    assert Q(3, a_squared(d)) * factorial(d+2) / (3*factorial(d)) == 1


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the exact assertions.")
    for d in range(1, 17):
        for m in range(1, 17):
            check(d, m)
    print("Layer and shell integrals agree for all 256 ordered dimension pairs.")

"""Exact checks of the polynomial kernel and the trace identity."""
from fractions import Fraction as Q
from math import comb


def power_integral(k):
    return sum(Q(2*(-1)**i*comb(k, i), 2*i+1) for i in range(k+1))


def hadamard(n):
    if n == 1:
        return [[1]]
    a = hadamard(n//2)
    return [r+r for r in a] + [r+[-x for x in r] for r in a]


def run():
    # On a line with d identical nonzero coordinate restrictions.
    assert power_integral(1) / power_integral(3) == Q(35, 24)
    assert Q(35, 24)*12 < 25
    for d in range(1, 17):
        b0 = power_integral(3*d)
        b1 = power_integral(3*d-1)
        b2 = power_integral(3*d-2)
        assert b2/b0 <= Q(35, 24)
        # Integration by parts for the logarithmic derivative of (1-t^2)^(3d).
        assert 36*d*d*(b2-b1) == 6*d*(b2+(b2-b1))
    count = 0
    for m in [1, 2, 4, 8, 16, 32]:
        H = hadamard(m)
        assert all(sum(x*y for x,y in zip(r,s)) == m*(i == j)
                   for i,r in enumerate(H) for j,s in enumerate(H))
        # T=[A; H A/sqrt(m)] with A=[B,C/sqrt(m)]. Store unscaled blocks.
        for a in range(1, 17):
            B = [[(7*i+5*j*a+a) % 13-6 for j in range(m)] for i in range(m)]
            C = [[(3*i*a+8*j+a*a) % 11-5 for j in range(m)] for i in range(m)]
            HB = [[sum(H[i][k]*B[k][j] for k in range(m))
                   for j in range(m)] for i in range(m)]
            mtrT = m*sum(B[i][i] for i in range(m)) + sum(
                H[i][k]*C[k][i] for i in range(m) for k in range(m))
            mtrTW = sum(C[i][k]*H[k][i]+HB[i][k]*H[i][k]
                        for i in range(m) for k in range(m))
            assert mtrTW == mtrT
            assert 5*2*m*Q(1,40) <= Q(m,2)
            count += 1
    print("16 exact section moment and integration identities passed.")
    print(count, "trace comparisons passed.")


if __name__ == "__main__":
    run()

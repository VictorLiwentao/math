"""Exhaustive integer checks of (1) and the equality classification up through n=4."""
import itertools
import math


def walsh(values):
    """Unnormalized Walsh transform, ordered by integer subset mask."""
    result = list(values)
    step = 1
    while step < len(values):
        for start in range(0, len(values), 2 * step):
            for j in range(start, start + step):
                a, b = result[j], result[j+step]
                result[j], result[j+step] = a+b, a-b
        step *= 2
    return result


def matching_phase(values, n):
    """Recover the phase polynomial by the Boolean subset transform."""
    coeff = [int(x < 0) for x in values]
    for i in range(n):
        for mask in range(1 << n):
            if mask & (1 << i):
                coeff[mask] ^= coeff[mask ^ (1 << i)]
    active = 0
    for mask, present in enumerate(coeff):
        if not present or mask.bit_count() < 2:
            continue
        if mask.bit_count() > 2 or active & mask:
            return False
        active |= mask
    return True


def check(n):
    N = 1 << n
    q = math.lcm(*range(1, n+1))
    harmonic = [0]
    for j in range(1, n+1):
        harmonic.append(harmonic[-1] + q // j)
    exact = 0
    for f in itertools.product((1, -1), repeat=N):
        squares = [x*x for x in walsh(f)]
        degrees = sum(s * a.bit_count() * harmonic[max(a.bit_count()-1, 0)]
                      for a, s in enumerate(squares))
        cost = 0
        for i in range(n):
            flips = [int(f[x] != f[x ^ (1 << i)]) for x in range(N)]
            cost += sum(v*v*harmonic[a.bit_count()] for a,v in enumerate(walsh(flips)))
        assert cost <= degrees
        # q*N^2 H = 2*n*q*N^2 - log2(product_s s^(q*s)).
        e = 2*n*q*N*N - 4*cost
        product = math.prod(pow(s, q*s) for s in squares if s)
        assert (product << max(0, -e)) >= (1 << max(0, e))
        attained = (e >= 0 and product == (1 << e))
        assert attained == matching_phase(f, n)
        exact += int(attained)
    print(f"n={n}: checked {1 << N} signs, equality on {exact}")


if __name__ == "__main__":
    for dimension in range(1, 5):
        check(dimension)

"""Integer and rational checks for the row and spectral estimates."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def rows():
    count = 0
    for n in range(1, 6):
        a2 = [i*i for i in range(n, 0, -1)]
        for t in product((0, 1, 2, 3, 4), repeat=n):
            # Actual independent inclusion probabilities are t_i/4.
            top = [0]*n
            total = 0
            for mask in range(1 << n):
                w = prod(v if mask >> i & 1 else 4-v for i, v in enumerate(t))
                total += w
                kept = [z for i, z in enumerate(a2) if mask >> i & 1]
                for i, z in enumerate(kept):
                    top[i] += w*z
            assert total == 4**n
            for k in range(1, n+1):
                room = 4*k
                budget = 0
                for z, v in zip(a2, t):
                    take = min(room, v)
                    budget += take*z
                    room -= take
                assert budget*total <= 4*16*sum(top[:k])
                count += 1
    print(count, "fractional versus random top-k comparisons passed.")


def signed(x, power):
    return (-1 if x < 0 else 1) * abs(x)**power


def mixed():
    count = overlap = 0
    # The entrywise squares of a rotation with cosine 3/5, scaled by 25.
    changes = (((9, 16), (16, 9)), ((25, 0), (0, 25)), ((0, 25), (25, 0)))
    spectra = list(product(range(-2, 3), repeat=2))
    for p, weights, a, b in product((2, 4, 6, 8), changes, spectra, spectra):
        s = sum(abs(x)**p for x in a)
        t = sum(abs(y)**p for y in b)
        delta = pairing = 0
        ratio = Q()
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                wij = weights[i][j]
                d = (signed(x, p//2)-signed(y, p//2))**2
                assert d <= (p//2)**2*(abs(x)**(p-2)+abs(y)**(p-2))*(x-y)**2
                delta += wij*d
                pairing += wij*signed(y, p-1)*x
                if s == t and abs(x)+abs(y):
                    ratio += wij*(abs(x)**p+abs(y)**p)*Q(x-y, abs(x)+abs(y))**2
        # delta is 25 times the squared Hilbert distance.
        assert max(0, 25*t-pairing)**2 <= 4*25*t*delta
        if s == t and t:
            assert ratio <= 16*delta
            overlap += 1
        count += 1
    print(count, "spectral pairs and", overlap, "equal-norm overlaps passed.")


if __name__ == "__main__":
    rows()
    mixed()

"""Local checks for the parity construction. Uses the Python standard library."""
from itertools import product
from random import Random


def rotate(p, r):
    x, y = p
    for _ in range(r):
        x, y = -y, x
    return x, y


def patterns():
    k = 32
    rng = Random(20261226)
    patterns = []
    for r in range(4):
        p = {rotate((i, j), r): rng.getrandbits(1)
             for i in range(k+1) for j in range(-k, k+1) if i or j}
        for sign in [-1, 1]:
            assert any(p[rotate((0, sign*j), r)] == 0 for j in range(1, k+1))
        patterns.append(p)
    count = 0
    for i, a in enumerate(patterns):
        for j, b in enumerate(patterns):
            # Origin is the first centre and belongs to the second footprint.
            for sx, sy in [*b, (0, 0)]:
                if i == j and sx == sy == 0:
                    continue
                assert any(b.get((x+sx, y+sy), bit) != bit
                           for (x, y), bit in a.items())
                count += 1
    print(f"{count} ordered translated-pattern conflicts and 8 zero rays checked")


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            j = r.bit_length()
            if j not in pivots:
                pivots[j] = r
                break
            r ^= pivots[j]
    return len(pivots)


def slices():
    count = 0
    for n in range(1, 14):
        for coeff in range(1, 1 << n, 2):
            cols = [(coeff << j) & ((1 << n)-1) for j in range(n)]
            assert rank(cols) == n
            count += 1
    print(f"{count} slice maps of widths 1 through 13 have full rank")


def law(strength):
    # This toy instance tests the finite cancellation step only.
    sites = set(product(range(4), range(3)))
    boxes = [{(x, y) for x, y in sites if i <= x <= i+2} for i in range(2)]
    control = [(1, 1), (2, 1)]
    masks = [boxes[0]-set(control), boxes[1]-set(control)-{(1, 0), (2, 0)}]
    assert all(mask.isdisjoint(control) for mask in masks)
    lines = [{s for s in sites if s[d] == i} for d in range(2) for i in range(4-d)]
    for line in lines:
        for which in [(0,), (1,), (0, 1)]:
            if any(line & boxes[i] for i in which):
                net = set()
                for i in which:
                    net ^= masks[i]
                assert line & net
    total = 0
    for line in lines:
        outside = sorted(sites-line)
        sums = {}
        for vec in product([0, 1], repeat=len(sites)):
            bits = dict(zip(sorted(sites), vec))
            density = reduced = 1
            for i in range(2):
                factor = 2 + strength * bits[control[i]] * (-1)**sum(bits[j] for j in masks[i])
                density *= factor
                if not boxes[i] & line:
                    reduced *= factor
                else:
                    reduced *= 2
            if strength == 1:
                assert density > 0
            key = tuple(bits[j] for j in outside)
            sums[key] = sums.get(key, 0) + density - reduced
            total += density
        assert not any(sums.values())
    assert total == 4*len(lines)*(1 << len(sites))
    print(f"4096 assignments and 7 lines passed with factor strength {strength}/2")


if __name__ == "__main__":
    patterns()
    slices()
    law(2)
    law(1)


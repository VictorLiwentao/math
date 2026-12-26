"""Finite checks for Sections 2 and 3. Python 3.10+, no packages."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product


def partitions(length):
    """Restricted growth strings enumerate all unlabeled partitions."""
    def visit(row, high):
        if len(row) == length:
            yield row
        else:
            for x in range(high + 2):
                yield from visit(row + (x,), max(high, x))
    yield from visit((0,), 0)


def plus(a, b):
    return tuple(x + y for x, y in zip(a, b))


def check_grid(n, directions):
    """All partitions of the image, including pullbacks with repeated points."""
    m = len(directions)
    di = tuple(zip(*directions))
    box = list(product(range(n), repeat=m))
    image = {a: tuple(sum(i*j for i, j in zip(a, u)) for u in di) for a in box}
    unique = list(dict.fromkeys(image.values()))
    count = strict = 0
    for labels in partitions(len(unique)):
        lookup = dict(zip(unique, labels))
        color = {a: lookup[image[a]] for a in box}
        cells = [set() for _ in range(max(labels) + 1)]
        for a, t in color.items():
            cells[t].add(a)
        for k, u in enumerate(directions):
            h = tuple(int(k == j) for j in range(m))
            cuts = sum(b in color and color[a] != color[b]
                       for a in box for b in [plus(a, h)])
            boundary = 0
            for cell in cells:
                delta = len(cell ^ {plus(a, h) for a in cell})
                # Push each signed point forward before taking variation.
                measure = Counter(image[a] for a in cell)
                measure.subtract(plus(image[a], u) for a in cell)
                variation = sum(map(abs, measure.values()))
                assert variation <= delta
                strict += int(variation < delta)
                boundary += delta
            assert boundary == 2*cuts + 2*n**(m-1)
        count += 1
    return count, strict


def check_boxes():
    """Exact coordinate formulas on rectangles in 2D and 3D."""
    tested = 0
    for dim in (2, 3):
        for radii in product((Q(1, 2), Q(1), Q(3)), repeat=dim):
            for u in product(range(-2, 3), repeat=dim):
                if not any(u):
                    continue
                volume = Q(1)
                for r in radii:
                    volume *= 2*r
                perimeter = 0
                for i in range(dim):
                    face = Q(1)
                    for j, r in enumerate(radii):
                        if i != j:
                            face *= 2*r
                    perimeter += 2*face*abs(u[i])
                ratios = [abs(a)/r for a, r in zip(u, radii)]
                assert perimeter / volume == sum(ratios)
                assert perimeter / volume >= max(ratios)
                tested += 1
    return tested


if __name__ == "__main__":
    tests = [check_grid(3, ((1, 0), (0, 1))),
             check_grid(2, ((1, 0), (0, 1), (1, 1))),
             check_grid(3, ((1,), (1,))),
             check_grid(2, ((1,), (1,), (1,))),
             check_grid(2, ((1, 0), (0, 1), (2, 1)))]
    assert [n for n, _ in tests] == [21147, 877, 52, 15, 4140]
    assert tests[0][1] == 0 and all(s > 0 for _, s in tests[3:])
    print(sum(n for n, _ in tests), "grid partitions checked")
    print(sum(s for _, s in tests), "strict cancellations after projection")
    print(check_boxes(), "rational box and direction checks")

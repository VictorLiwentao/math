"""Exact checks for the discrete filling argument. Python 3, no packages."""
from fractions import Fraction as Q
from itertools import combinations, product

pairs = list(combinations(range(7), 2))


def twice_area(x, y):
    return abs((x[1]-x[0])*(y[2]-y[0])-(x[2]-x[0])*(y[1]-y[0]))


def color_test():
    # All integer height triples of range <=1 modulo translation and sign.
    # Constant and three possible exceptional vertices.
    heights = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
    areas = [[twice_area(x, y) for y in heights] for x in heights]
    unweighted = twice = 0
    for state in product(range(4), repeat=7):
        s = sum(areas[state[i]][state[j]] for i, j in pairs)
        t = sum(areas[state[0]][state[j]] for j in range(1, 7))
        unweighted = max(unweighted, s)
        twice = max(twice, s+t)
    assert unweighted == 16 and twice == 21
    return 4**7


def local_reduction():
    corners = list(product(range(2), repeat=2))
    edges = list(combinations(range(4), 2))
    faces = list(combinations(range(4), 3))

    def boundary(mask):
        return tuple(sum(mask >> j & 1 for j, f in enumerate(faces)
                         if set(edge) <= set(f)) % 2 for edge in edges)

    for f in faces:
        assert twice_area(*(list(x) for x in zip(*(corners[i] for i in f)))) == 1
    for mask in range(16):
        assert boundary(mask) == boundary(15 ^ mask)
        assert min(bin(mask).count("1"), bin(mask ^ 15).count("1")) <= 2


def clipped(poly, h):
    """Clip a convex polygon by x <= h."""
    out = []
    for (x,y),(z,t) in zip(poly, poly[1:]+poly[:1]):
        if x <= h:
            out.append((x,y))
        if (x <= h) != (z <= h):
            out.append((h, y + (t-y)*Q(h-x, z-x)))
    return out


def area(poly):
    return abs(sum(x*t-y*z for (x,y),(z,t) in zip(poly, poly[1:]+poly[:1])))/Q(2)


def polygon_test():
    # a = 1, L = 7, in the units of the paper.
    def costs(d):
        p = [(0,d),(d,0),(7,7-d),(7-d,7)]
        return area(p), area(clipped(p,1)) + area(p)-area(clipped(p,6))
    ref, caps = costs(Q(7,2))
    assert ref == Q(49,2) and caps == 2
    A = B = 0
    for i,j in pairs:
        s,t = costs(j-i)
        assert t == 2
        A += s
        if not i:
            B += t
    assert A == 392 and B == 12
    deficit = (A+B) - (8*2*ref + Q(5,2)*2*caps)
    assert deficit == 2
    bound = (ref + deficit/(4*(21+6))) / 14**2
    assert bound == Q(331,2646) == Q(1,8)+Q(1,10584)
    return bound


if __name__ == "__main__":
    print(color_test(), "local patterns checked")
    local_reduction()
    print("Grid triangles and tetrahedron cancellations checked")
    print("Verified leading coefficient", polygon_test())

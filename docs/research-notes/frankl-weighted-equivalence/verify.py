"""Exact counts in the five-cycle and in Hamming-grid principal upsets."""
from fractions import Fraction
from itertools import product


def axis_line(x, axis, side):
    return frozenset((*x[:axis], a, *x[axis + 1:]) for a in range(side))


def grid_counts(side, dimension, targets, verify_geometry=True):
    target_set = set(targets)
    lines = sorted({axis_line(v, a, side) for v in targets for a in range(dimension)}, key=sorted)
    neighborhood = set().union(*lines)
    satellites = sorted(neighborhood - target_set)
    if verify_geometry:
        for v in product(range(side), repeat=dimension):
            if v not in target_set:
                assert any((axis_line(v, a, side) & neighborhood) <= {v} for a in range(dimension))
    satellite_index = {v: a for a, v in enumerate(satellites)}
    requirements = [sum(1 << satellite_index[v] for v in line - target_set) for line in lines]
    line_targets = [sum(1 << j for j, v in enumerate(targets) if v in line) for line in lines]
    # All indicated lines are available after selecting the pinned core and satellites.
    size = 1 << len(lines)
    packed_union = [0] * size
    exact = [0] * size
    for mask in range(size):
        if mask:
            last = mask & -mask
            packed_union[mask] = packed_union[mask ^ last] | requirements[last.bit_length() - 1]
        exact[mask] = 1 << (len(satellites) - packed_union[mask].bit_count())
    # Upper Boolean Möbius inversion gives the exact set of available lines.
    for j in range(len(lines)):
        bit = 1 << j
        for mask in range(size):
            if not mask & bit:
                exact[mask] -= exact[mask | bit]
    assert min(exact) >= 0 and sum(exact) == 1 << len(satellites)
    counts = [0] * (1 << len(targets))
    for mask, multiplicity in enumerate(exact):
        feasible = {0}
        for j, hit in enumerate(line_targets):
            if mask >> j & 1:
                feasible |= {t | hit for t in feasible}
        for t in feasible:
            counts[t] += multiplicity
    assert counts[0] == 1 << len(satellites)
    return counts


def check_polynomial_geometry():
    from collections import Counter
    q = 7
    vectors = [(1, t, t*t % q, t**3 % q) for t in range(q)]
    points = list(product(range(q), repeat=4))

    def line(x, v):
        return {tuple((a + i*b) % q for a,b in zip(x,v)) for i in range(q)}

    zero = (0,) * 4
    ball = set().union(*(line(zero, v) for v in vectors))
    blocked = Counter(sum(bool((line(x, v) - {x}) & ball) for v in vectors) for x in points if x != zero)
    assert max(blocked) == 2 and len(ball) == 1 + q*(q-1)
    print(f'Polynomial directions on F_7^4: counts by blocked direction count are {dict(sorted(blocked.items()))}.')


def check_four_points():
    family_count = 0
    for mask in range(2, 1 << 16):
        family = [a for a in range(16) if mask >> a & 1]
        if any(not mask >> (a | b) & 1 for j, a in enumerate(family) for b in family[j + 1:]):
            continue
        family_count += 1
        for i in range(4):
            left = [a for a in family if not a >> i & 1]
            right = [b for b in family if b >> i & 1]
            matched = {}

            def augment(a, seen):
                for b in right:
                    if a & b == a and b not in seen:
                        seen.add(b)
                        if b not in matched or augment(matched[b], seen):
                            matched[b] = a
                            return True
                return False

            if all(augment(a, set()) for a in left):
                break
        else:
            raise AssertionError(f'No single-coordinate certificate on family {family}')
    assert family_count == 4958
    print(f'Four-point ground set: all {family_count} eligible labelled families have a single-coordinate certificate.')


def check_five_cycle():
    f = {0}
    for i in range(5):
        e = 1 << i | 1 << ((i + 1) % 5)
        f |= {a | e for a in f}
    assert len(f) == 17
    for i in range(5):
        opposite = 1 << ((i + 2) % 5) | 1 << ((i + 3) % 5)
        upset = [a for a in f if a & opposite == opposite]
        assert len(upset) == 7 and sum(bool(a >> i & 1) for a in upset) == 3
    # A subset is an upset iff it contains all supersets in F of every included point.
    alphabet = sorted(f)
    upward = [sum(1 << j for j, b in enumerate(alphabet) if a & b == a) for a in alphabet]
    upset_count = 0
    for mask in range(1, 1 << len(f)):
        if all(not(mask >> i & 1) or (mask & cones) == cones for i, cones in enumerate(upward)):
            upset_count += 1
            assert sum(2 * a.bit_count() - 5 for i, a in enumerate(alphabet) if mask >> i & 1) >= 0
    print(f'Five-cycle: all {upset_count} nonempty upsets certified by the uniform ground weights.')


if __name__ == '__main__':
    check_four_points()
    check_five_cycle()
    check_polynomial_geometry()
    side, dimension = 7, 5
    for h in range(1, dimension + 1):
        targets = [(0,) * dimension, (1,) * h + (0,) * (dimension - h)]
        counts = grid_counts(side, dimension, targets)
        assert counts[1] == counts[2]
        frequency = Fraction(counts[1] + counts[3], sum(counts))
        assert frequency <= Fraction(2 * dimension, 2 ** (side - 2)) < Fraction(1, 2)
        print(f'Distance {h}: frequency of either target = {frequency}')

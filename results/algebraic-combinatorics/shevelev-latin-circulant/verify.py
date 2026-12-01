"""Exact, standard-library checks for the two statements in the manuscript."""
from functools import cache
from itertools import permutations, product


def rectangle_formula(n):
    powers = [3, 0, 2]
    for k in range(3, n + 1):
        powers.append(powers[k - 2] + 2 * powers[k - 3])
    period_four = (1, 0, -1, 0)[n % 4]
    return 3 * powers[n] + 9 + 3 * (-1)**n + 6 * period_four


def count_rectangles(n):
    """Fill each column directly, remembering which symbols each row has used."""
    columns = [list(permutations(1 << ((i+d) % n) for d in (0, 1, 3))) for i in range(n)]

    @cache
    def fill(i, top, middle, bottom):
        if i == n:
            return 1
        return sum(
            fill(i + 1, top | x, middle | y, bottom | z)
            for x, y, z in columns[i]
            if not (top & x or middle & y or bottom & z)
        )
    count = fill(0, 0, 0, 0)
    fill.cache_clear()
    return count


def successor_states(state):
    u, v, w, x = state
    if u == v:
        return ()
    return ((u, w, x, v), (v, w, x, u))


def simple_cycles(labels):
    cycles = []
    def extend(path):
        for successor in successor_states(path[-1]):
            if successor == path[0]:
                cycles.append(frozenset(path))
            elif successor > path[0] and successor not in path:
                extend(path + (successor,))
    for state in sorted(set(permutations(labels))):
        extend((state,))
    return cycles


def test_sectors():
    examples = [
        ("0000", [], 0), ("0001", [1], 0), ("0011", [2], 0),
        ("0012", [3, 3, 4, 5, 5, 6], 1),
    ]
    for labels, lengths, pairs in examples:
        cycles = simple_cycles(labels)
        disjoint = [(a, b) for i, a in enumerate(cycles) for b in cycles[:i] if a.isdisjoint(b)]
        if sorted(map(len, cycles)) != lengths or len(disjoint) != pairs:
            raise ArithmeticError(labels)
        if any(len(a) + len(b) != 6 for a, b in disjoint):
            raise ArithmeticError("unexpected disjoint cycles")


def circulant_permanent(row):
    n = len(row)
    counts = [0] * (1 << n)
    counts[0] = 1
    for mask in range(1, 1 << n):
        i = mask.bit_count() - 1
        counts[mask] = sum(
            counts[mask ^ (1 << j)] * row[(j - i) % n]
            for j in range(n) if mask & (1 << j)
        )
    return counts[-1]


def test_congruence():
    cases = 0
    for n in range(1, 7):
        for row in product((-1, 0, 1), repeat=n):
            original = circulant_permanent(row)
            for m in (-2, 1, 3):
                shifted = circulant_permanent([m - x for x in row])
                if (original - (-1)**n * shifted) % n:
                    raise ArithmeticError((row, m))
                cases += 1
    return cases


if __name__ == "__main__":
    test_sectors()
    counts = [count_rectangles(n) for n in range(4, 15)]
    if counts != [rectangle_formula(n) for n in range(4, 15)]:
        raise ArithmeticError("Latin rectangle counts disagree")
    print("Direct Latin rectangle counts for n = 4 through 14:", counts)
    print("All four transfer sectors verified.")
    print("Signed circulant congruences checked:", test_congruence())

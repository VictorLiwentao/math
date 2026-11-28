"""Finite checks for the rigid marker, realization formula and NP reductions."""
from itertools import combinations, product


ROWS = (1666, 2137, 5656, 166, 390, 3336, 1410, 4185, 4720, 2309, 101, 4642, 2436)
ORDER = (1, 0, 7, 3, 4, 2, 6, 10, 8, 5, 9, 11, 12)
POSITIONS = (2, 3, 4, 5, 6, 8)
MONOMIALS = ('p', 'q', 'pq', 'pA', 'qA', 'A', 'pB', 'qB', 'qX', 'pY', 'ABXXY')
VARIABLES = 'pqABXY'


def check_marker():
    assert all(row < 1 << len(ROWS) and not (row >> i & 1) for i, row in enumerate(ROWS))
    for i, j in combinations(range(len(ROWS)), 2):
        assert (ROWS[i] >> j & 1) == (ROWS[j] >> i & 1)
        if ROWS[i] >> j & 1:
            assert not (ROWS[i] & ROWS[j])
    odd_cycle = (0, 1, 3, 2, 9)
    assert all(ROWS[i] >> j & 1 for i, j in zip(odd_cycle, odd_cycle[1:] + odd_cycle[:1]))
    assert all(not (ROWS[0] >> v & 1) for v in POSITIONS)
    earlier = [[j for j in range(i) if ROWS[v] >> ORDER[j] & 1] for i, v in enumerate(ORDER)]
    partial = [()]
    levels = []
    for neighbors in earlier:
        partial = [image + (u,) for image in partial for u in range(len(ROWS))
                   if all(ROWS[u] >> image[j] & 1 for j in neighbors)]
        levels.append(len(partial))
    assert levels == [13, 56, 244, 656, 2092, 6316, 21828, 2818, 5672, 410, 44, 12, 1]
    assert partial == [ORDER]


def block_graph(rows):
    graph = []
    copies = []

    def add_copy():
        offset = len(graph)
        apex = offset + 13
        for mask in ROWS:
            graph.append({offset + i for i in range(13) if mask >> i & 1} | {apex})
        graph.append(set(range(offset, apex)))
        copies.append(offset)
        return offset

    for row in rows:
        center = add_copy()
        for i, count in enumerate(row):
            for _ in range(count):
                endpoint = add_copy() + POSITIONS[i]
                graph[center].add(endpoint)
                graph[endpoint].add(center)
    return graph, copies


def row_values(row):
    values = []
    for monomial in MONOMIALS:
        value = 1
        for name in monomial:
            value *= row[VARIABLES.index(name)]
        values.append(value)
    return tuple(values)


def counts(rows):
    return tuple(map(sum, zip(*(row_values(row) for row in rows))))


def check_realization():
    examples = [[(0, 0, 0, 0, 0, 0)], [(1, 0, 2, 1, 2, 1), (0, 1, 1, 3, 1, 2)],
                [(2, 1, 0, 1, 2, 3), (2, 1, 0, 1, 2, 3), (0, 1, 0, 0, 0, 0)]]
    for rows in examples:
        graph, copies = block_graph(rows)
        # Recover copies from triangle edges without using the supplied offsets.
        unseen = set(range(len(graph)))
        recovered = []
        while unseen:
            first = min(unseen)
            stack, component = [first], {first}
            while stack:
                u = stack.pop()
                for v in graph[u]:
                    if v not in component and (graph[u] & graph[v]):
                        stack.append(v)
                        component.add(v)
            assert component == set(range(first, first + 14))
            unseen -= component
            recovered.append(first)
        assert recovered == copies
        target_positions = [{offset + pos for offset in copies} for pos in POSITIONS]
        observed = [tuple(len(graph[r] & position) for position in target_positions) for r in copies]
        assert counts(observed) == counts(rows)


def check_reductions():
    for a, b, x, y in product(range(4), repeat=4):
        rows = [(1, 0, a, 1, x, 1), (0, 1, 1, b, 1, y)]
        t = (1, 1, 0, a, 1, a + 1, 1, b, 1, 1, a * x**2 + b * y)
        assert counts(rows) == t
    edges = list(combinations(range(4), 2))
    for mask in range(1 << len(edges)):
        present = [e for j, e in enumerate(edges) if mask >> j & 1]
        for colors in product(range(3), repeat=4):
            rows = [[int(a == color) for a in colors] for color in range(3)]
            assert all(sum(row[i] for row in rows) == 1 for i in range(4))
            valid_counts = all(sum(row[i] * row[j] for row in rows) == 0 for i, j in present)
            assert valid_counts == all(colors[i] != colors[j] for i, j in present)


if __name__ == '__main__':
    check_marker()
    check_realization()
    check_reductions()
    print('Marker endomorphisms: identity only. Realization and both reduction checks passed.')

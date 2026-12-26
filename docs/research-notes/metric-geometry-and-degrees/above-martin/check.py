"""Finite checks of sparse-column extension and row permutations."""
from itertools import combinations, product


def compatibility():
    # Two rows already constrained. A third row receives finitely
    # many coded bits from a witness. 0 and 2 are earlier columns,
    # 4 and later are reserved for future coding and cannot be touched.
    early = (0, 2)
    untouched = (4, 5)
    count = 0
    for line in product((0, 1), repeat=8):
        coded = dict(zip(product(range(2), early + untouched), line))
        p = {ij: b for ij, b in coded.items() if ij[1] in early}
        free = set(product(range(3), range(4))) - set(p)
        for bits in product((0, 1), repeat=len(free)):
            q = p | dict(zip(sorted(free), bits))
            assert all(q[pos] == coded[pos] for pos in q.keys() & coded.keys())
            third = tuple(q[2, j] for j in early) + (0, 0)
            final = coded | {(2, j): b for j, b in zip(early + untouched, third)}
            assert all(q[pos] == final[pos] for pos in q.keys() & final.keys())
            count += 1
    assert count == 65536
    print(count, "compatible witness assignments")


def move_rows():
    domain = tuple(range(6))
    for size in range(4):
        for a, b in product(combinations(domain, size), repeat=2):
            fresh = sorted(set(domain) - set(a) - set(b))
            overlap = sorted(set(a) & set(b))
            assert len(fresh) >= len(overlap)
            permutation = list(domain)
            for i, j in zip(overlap, fresh):
                permutation[i], permutation[j] = j, i
            assert sorted(permutation) == list(domain)
            assert set(permutation[i] for i in a).isdisjoint(b)
    print("finite row permutations OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by omitting -O.")
    compatibility()
    move_rows()

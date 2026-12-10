"""Verified finite book-Ramsey constructions from quartic residue classes.

Run as a script to check every vertex pair. Call solution(n) for the
column-major binary encoding requested by Epoch's book Ramsey problem.
"""

def _difference_sets(n):
    # On Z/(5p), a difference t is described by a=t mod 5 and b=t mod p.
    # For b != 0, k is the discrete logarithm of b modulo 4.
    if n == 103:
        p, primitive_root = 41, 6
        cross_classes = ((1, 3), (1, 2), (0, 1), (2, 3), (0, 3))
        within_axis = {2, 3}
        cross_axis = {1, 4}
    elif n == 183:
        p, primitive_root = 73, 5
        cross_classes = ((0, 2), (1, 2), (2, 3), (0, 1), (0, 3))
        within_axis = {1, 4}
        cross_axis = {2, 3}
    else:
        raise ValueError("Choose n=103 or n=183.")
    log_class = {pow(primitive_root, e, p): e % 4 for e in range(p - 1)}
    assert len(log_class) == p - 1
    q = 5 * p
    within, cross = set(), set()
    for t in range(q):
        a, b = t % 5, t % p
        if b == 0:
            if a in within_axis:
                within.add(t)
            if a in cross_axis:
                cross.add(t)
        else:
            k = log_class[b]
            if (k % 2 == 0) == (a == 0):
                within.add(t)
            if k in cross_classes[a]:
                cross.add(t)
    assert 0 not in within and within == {(-s) % q for s in within}
    return q, within, cross


def _edge(x, y, q, within, cross):
    # The caller supplies x < y.
    t = (y - x) % q
    if y < q:
        return t in within
    if x >= q:
        return t not in within
    return t in cross


def solution(n: int) -> str:
    q, within, cross = _difference_sets(n)
    return "".join(
        "1" if _edge(x, y, q, within, cross) else "0"
        for y in range(2 * q) for x in range(y)
    )


def verify(n, coloring):
    # Decode the string exactly in the specified pair order. Verify the
    # red and blue graphs separately, without using the symmetry reduction.
    v = 4 * n - 2
    if len(coloring) != v * (v - 1) // 2 or set(coloring) - {"0", "1"}:
        raise ValueError("Invalid coloring encoding.")
    red = [0] * v
    i = 0
    for y in range(v):
        for x in range(y):
            if coloring[i] == "1":
                red[x] |= 1 << y
                red[y] |= 1 << x
            i += 1
    full = (1 << v) - 1
    blue = [full ^ neighbors ^ (1 << x) for x, neighbors in enumerate(red)]
    largest = [0, 0]
    for y in range(v):
        for x in range(y):
            color = 0 if (red[x] >> y) & 1 else 1
            graph = (red, blue)[color]
            common = (graph[x] & graph[y]).bit_count()
            largest[color] = max(largest[color], common)
    if largest[0] > n - 2 or largest[1] > n - 1:
        raise ValueError(f"Forbidden book at n={n}, maxima {largest}")
    return len(coloring), tuple(largest)


if __name__ == "__main__":
    from pathlib import Path

    for n in (103, 183):
        path = Path(__file__).with_name(f"coloring-n{n}.txt")
        coloring = path.read_bytes().decode("ascii")
        pairs, maxima = verify(n, coloring)
        if coloring != solution(n):
            raise ValueError(f"{path.name} differs from the explicit construction.")
        print(f"n={n}: {pairs} pairs, maximum pages (red, blue) = {maxima}")

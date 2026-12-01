"""Finite character calculation for the graph-to-group interpretation."""
from itertools import combinations


def restricted_kernel(characters, signs):
    return frozenset(
        sign for sign in signs
        if all((sign & chi).bit_count() % 2 == 0 for chi in characters)
    )


def index_two_kernels(characters, signs):
    kernels = set()
    for size in range(len(characters) + 1):
        for support in combinations(characters, size):
            kernel = restricted_kernel(support, signs)
            if 2 * len(kernel) == len(signs):
                kernels.add(kernel)
    return kernels


def main():
    vertices = range(4)
    pairs = list(combinations(vertices, 2))
    signs = range(1 << len(vertices))
    vertex_chars = [1 << v for v in vertices]
    vertex_kernels = [restricted_kernel([chi], signs) for chi in vertex_chars]
    assert index_two_kernels(vertex_chars, signs) == set(vertex_kernels)
    subsets = {tuple(i for i, kernel in enumerate(vertex_kernels) if sign not in kernel)
               for sign in signs}
    assert len(subsets) == 2 ** len(vertices)

    for graph in range(1 << len(pairs)):
        edges = {pair for i, pair in enumerate(pairs) if graph & (1 << i)}
        characters = [(1 << u) ^ (1 << v) for u, v in edges]
        edge_kernels = index_two_kernels(characters, signs)
        recovered = set()
        for u, v in pairs:
            kernel = frozenset(sign for sign in signs
                               if (sign in vertex_kernels[u]) == (sign in vertex_kernels[v]))
            if kernel in edge_kernels:
                recovered.add((u, v))
        assert recovered == edges
    print("All 64 four-vertex graphs and all vertex subsets recovered.")


if __name__ == "__main__":
    main()

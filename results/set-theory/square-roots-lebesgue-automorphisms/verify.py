"""Check finite cycle analogues of the two towers by enumerating all candidate roots."""
from itertools import permutations


def cyclic_union(lengths):
    image = []
    for length in lengths:
        first = len(image)
        image.extend(first + (index + 1) % length for index in range(length))
    return tuple(image)


def main():
    for size in (2, 4, 6, 8):
        targets = {cyclic_union([size]): False}
        for first in range(2, size, 2):
            second = size - first
            targets[cyclic_union([first, second])] = first == second
        attained = set()
        for permutation in permutations(range(size)):
            square = tuple(permutation[image] for image in permutation)
            if square in targets:
                attained.add(square)
        assert attained == {target for target, expected in targets.items() if expected}
    print("All single and paired even-cycle targets on at most eight points checked.")


if __name__ == "__main__":
    main()

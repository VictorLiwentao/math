"""Compare the prefix formula to Coulter and Do's graph-color definition."""
from itertools import product


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(perm):
    p = list(perm)
    for i, j in enumerate(perm):
        p[j] = i
    return tuple(p)


def word_charge(word, pairs):
    labels = range(2 * pairs)
    identity = tuple(labels)
    standard = tuple(i ^ 1 for i in labels)
    prefix = identity
    formula = 0
    for a, h in word:
        swap = list(identity)
        swap[h], swap[a] = swap[a], swap[h]
        prefix = compose(swap, prefix)
        matching = compose(prefix, compose(standard, inverse(prefix)))
        two_step = compose(standard, matching)
        orbit = [a]
        for _ in range(pairs - 1):
            orbit.append(two_step[orbit[-1]])
        formula += (max(orbit) + 1) % 2 == 0  # convert to one-based labels

    # Traverse the path backwards. Recompute the colors by breadth-first
    # traversal starting from the largest label of each uncolored component.
    matching = compose(prefix, compose(standard, inverse(prefix)))
    original = 0
    for a, h in reversed(word):
        colors = {}
        for root in reversed(labels):
            if root in colors:
                continue
            colors[root] = 1
            stack = [root]
            while stack:
                i = stack.pop()
                for j in (standard[i], matching[i]):
                    if j not in colors:
                        colors[j] = -colors[i]
                        stack.append(j)
                    assert colors[j] == -colors[i]
        original += colors[a] != colors[h]
        swap = list(identity)
        swap[h], swap[a] = swap[a], swap[h]
        matching = compose(swap, compose(matching, swap))
    assert matching == standard and original == formula, word


if __name__ == "__main__":
    count = 0
    for pairs in (2, 3, 4):
        alphabet = [(a, h) for h in range(2, 2 * pairs, 2) for a in range(h)]
        for length in range(5):
            for word in product(alphabet, repeat=length):
                if all(left[1] <= right[1] for left, right in zip(word, word[1:])):
                    word_charge(word, pairs)
                    count += 1
    print(f"Verified {count} monotone words against the original graph rule.")

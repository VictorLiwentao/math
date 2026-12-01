"""Exact check of the wall coefficient identity used in the geometric proof."""
from itertools import combinations

weights = (1, 2, 3, 5, 7)
indices = frozenset(range(len(weights)))

def subsets(items):
    for size in range(len(items) + 1):
        for choice in combinations(sorted(items), size):
            yield frozenset(choice)

def hinge(items):
    return max(0, sum(weights[i] for i in items) - 6)

coefficients = {}
for items in subsets(indices):
    coefficients[items] = sum(
        (-1) ** (len(items) - len(part)) * hinge(part)
        for part in subsets(items)
    )
assert min(coefficients.values()) < 0
count = 0
for i, j in combinations(sorted(indices), 2):
    pair = frozenset((i, j))
    for active in subsets(indices - pair):
        wall = sum(coefficients[part | pair] for part in subsets(active))
        mixed = hinge(active | pair) - hinge(active | {i}) - hinge(active | {j}) + hinge(active)
        assert wall == mixed and mixed >= 0
        count += 1
print(f"{count} mixed-difference wall coefficients verified exactly")

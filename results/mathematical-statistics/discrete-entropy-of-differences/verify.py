"""Exact cumulative majorization checks on small integer log-concave profiles."""
from itertools import product

def check(profile):
    n = len(profile)
    total = sum(profile)
    doubled = sorted([weight * total for weight in profile for _ in range(2)], reverse=True)
    diff = [2 * sum(profile[i] * profile[i + abs(j)] for i in range(n - abs(j)))
            for j in range(1 - n, n)]
    diff.sort(reverse=True)
    diff.append(0)
    left = right = 0
    for a, b in zip(diff, doubled):
        left += a
        right += b
        assert left >= right, profile
    assert left == right == 2 * total ** 2

if __name__ == "__main__":
    count = 0
    for n in range(1, 7):
        for p in product(range(1, 7), repeat=n):
            if all(p[i] ** 2 >= p[i - 1] * p[i + 1] for i in range(1, n - 1)):
                check(p)
                count += 1
    print(f"Checked all {count} qualifying positive integer profiles.")

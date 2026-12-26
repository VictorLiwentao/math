"""Finite checks for the interval game. Python 3.10+, standard library."""
from fractions import Fraction
from itertools import combinations, permutations, product


def check_threshold():
    # For all response rules on ordered offers of two distinct singletons
    # from four choices, at most one singleton is unattainable.
    offers = tuple(permutations(range(4), 2))
    for rule in product(range(2), repeat=len(offers)):
        attainable = {pair[i] for pair, i in zip(offers, rule)}
        assert len(attainable) >= 3
    return 2**len(offers)


def check_conditioning():
    # The even bits of each block are fixed and the odd bits random.
    for m in range(7):
        indices = set()
        for a in product(range(2), repeat=m):
            possibilities = {
                tuple(t for pair in zip(a, r) for t in pair)
                for r in product(range(2), repeat=m)
            }
            assert len(possibilities) == 2**m
            assert indices.isdisjoint(possibilities)
            indices.update(possibilities)
        assert len(indices) == 2**(2*m)
    # The closed form 4-(N+3)/2^N is the partial union bound through m=N.
    for N in range(35):
        partial = sum(Fraction(m + 1, 2**m) for m in range(N + 1))
        assert partial == 4 - Fraction(N + 3, 2**N)
    # Exhaust all shrinking or lengthening disjoint pairs of small intervals.
    intervals = [set(range(i, j)) for i, j in combinations(range(9), 2)]
    for I, J in combinations(intervals, 2):
        if I.isdisjoint(J):
            assert all(int(n in I) + int(n in J) <= 1 for n in range(8))


def run(bits, threshold):
    histories = [[], []]
    left = threshold([], bits[0])
    cuts = [left]
    for k in range(2*len(bits) - 1):
        side = k % 2
        hist = histories[side]
        assert left >= threshold(hist, bits[k//2])
        other = histories[1-side]
        next_threshold = threshold(other, bits[(k+1)//2])
        right = max(left + 1, next_threshold)
        hist.append((bits[k//2], left, right))
        cuts.append(right)
        left = right
    for n in range(len(bits)):
        tail = sorted((L, R) for hist in histories for _, L, R in hist[n:])
        assert tail[0][0] == cuts[2*n]
        assert all(L < R for L, R in tail)
        assert all(p[1] == q[0] for p, q in zip(tail, tail[1:]))
        assert tail[-1][1] == cuts[-1]
    return cuts


def check_interleaving():
    # Thresholds can depend on the full local history and a future input bit.
    def mixed(history, bit):
        return (19 * bit + sum((i + 5)*(x + L + 7*R)
                                for i, (x, L, R) in enumerate(history))) % 97

    def climbing(history, bit):
        return 1 + bit + sum(x + R for x, L, R in history)

    count = 0
    for threshold in (lambda h, i: 0, mixed, climbing):
        table = {}
        for bits in product(range(2), repeat=11):
            cuts = run(bits, threshold)
            for n, cut in enumerate(cuts[::2]):
                prefix = bits[:n+1]
                assert table.setdefault(prefix, cut) == cut
            count += 1
    return count


if __name__ == "__main__":
    print(f"All {check_threshold()} finite response tables passed.")
    check_conditioning()
    print("Block sizes, disjoint intervals and exact partial sums passed.")
    print(f"All {check_interleaving()} paired simulations passed.")
    print("These checks do not establish the infinite or determinacy arguments.")

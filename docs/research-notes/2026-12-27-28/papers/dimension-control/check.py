"""Run with Python 3. Exact finite checks of the two switch schedules.

The toy lamp is D_8 on four letters, with two reflecting generators.
It tests the quotient and scheduling identities, not the existence
of large expanding lamps or any asymptotic conclusion.
"""
from itertools import product
from collections import defaultdict

identity = tuple(range(4))
A = tuple((-i) % 4 for i in range(4))
B = tuple((1 - i) % 4 for i in range(4))
assert A != B

def mul(x, y):
    return tuple(x[i] for i in y)

flip = mul(mul(A, B), mul(A, B))
assert flip != identity and mul(flip, flip) == identity
assert mul(B, A) != mul(A, B)
offsets = [1, 4, 16]

def switch(actions, offset):
    proj = defaultdict(lambda: identity)
    for i, x in actions:
        j = i - (offset if x == B else 0)
        proj[j] = mul(proj[j], x)
    return {j: x for j, x in proj.items() if x != identity}

def word_length(actions, start):
    p = start
    n = 0
    for j, x in actions:
        n += abs(j-p)+1
        p = j
    return n+abs(p-start)

def lower():
    total = 0
    for m in range(2, 10):
        for k in offsets:
            if k > m:
                continue
            for target in product([identity, A, B], repeat=m):
                actions = [(i+(k if op == B else 0), op)
                           for i, op in enumerate(target) if op != identity]
                actions.sort()
                assert word_length(actions, 0) <= 5*m
                assert switch(actions, k) == {
                    j: op for j, op in enumerate(target) if op != identity}
                total += 1
    return total

def upper():
    total = 0
    for k in offsets:
        for length in range(1, max(1, k//2)+1):
            for start in [-23, 0, 7]:
                for target in product([identity, flip], repeat=length):
                    positions = [start+i for i, op in enumerate(target) if op != identity]
                    actions = ([(j, A) for j in positions] +
                               [(j+k, B) for j in positions])*2
                    assert word_length(actions, start) <= 16*k
                    for t in offsets:
                        assert switch(actions, t) == (
                            {j: flip for j in positions} if k == t else {})
                    total += 1
    return total

# Compare simultaneous expansion and successive maxima for all
# nonnegative functions taking values in {0,1,2} on a 3-by-3 array.
def maxima():
    total = 0
    grids = list(product(range(3), repeat=2))
    for g in product(range(3), repeat=9):
        f = dict(zip(grids, g))
        def t(f, j):
            return {p: max(f[p], f[tuple((x+(i == j))%3 for i,x in enumerate(p))])
                    for p in f}
        direct = {(i,j): max(f[(i+a)%3, (j+b)%3] for a,b in product([0,1],repeat=2))
                  for i,j in grids}
        assert t(t(f,1),0) == direct == t(t(f,0),1)
        total += 1
    return total

if __name__ == '__main__':
    print("Lower schedules", lower())
    print("Upper schedules", upper())
    print("Product maxima", maxima())

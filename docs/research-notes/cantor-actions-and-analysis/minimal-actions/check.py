"""Finite checks for the clopen construction. Python 3.10+, no dependencies."""
from itertools import product, permutations


if not __debug__:
    raise SystemExit("Enable assertions to run the checks")


def leavitt():
    tests = 0
    for n in range(3,65):
        for m in range(2,n):
            def normal(a):
                return a if a < m else m + (a-m) % (n-m)
            t = 2*m
            r,s = (n-1)*t-n, (m-1)*t-m
            assert s >= m and r-s == (t-1)*(n-m)
            assert normal(r) == normal(s)
            assert normal(r+n) == normal(s+m)
            # Compute the rewrites independently by connectivity of
            # coefficients up to 4n. The minimal normal form must agree.
            reps = list(range(4*n+1))
            for i in range(n,4*n+1):
                reps[i] = reps[i-n+m]
            assert all(normal(i)==rep for i,rep in enumerate(reps))
            assert len(set(reps)) == n
            assert not any(normal(2+j)==normal(1) for j in range(n))
            tests += 1
    print(tests, 'cyclic presentations and residual equalities')


def avoidance():
    # A forbidden rule from a homeomorphism, restricted to a single
    # fibre, is a partial permutation. Test all pairs on four points.
    n = 4
    perms = list(permutations(range(n)))
    partials = [p for p in product(range(-1,n), repeat=n)
                if len(set(p)-{-1}) == n-p.count(-1)]
    count = 0
    for f,g in product(partials, repeat=2):
        assert any(all(p[i] not in (f[i],g[i]) for i in range(n)) for p in perms)
        count += 1
    print(count, 'pairs of partial permutations avoided')


def cycle_cells():
    # g,G,h,H are generators and inverses in traversal order.
    # A simple k-cycle has distinct cells 0,...,k-1. An h edge
    # has the domain cell at its tail, an H edge at its head.
    tested = 0
    for k in range(1,10):
        for word in product('gGhH', repeat=k):
            if any(letter.swapcase()==word[(i+1)%k] for i,letter in enumerate(word)):
                continue
            cells = [i if s=='h' else (i+1)%k for i,s in enumerate(word) if s in 'hH']
            assert len(cells)==len(set(cells))
            tested += 1
    print(tested, 'cyclically reduced words with distinct second-generator domains')


if __name__ == '__main__':
    leavitt()
    avoidance()
    cycle_cells()

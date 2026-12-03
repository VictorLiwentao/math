"""Exact independent checks of the strictness classification using Jack orthogonality."""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from math import factorial, prod


def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for k in range(1, min(n, cap or n) + 1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def set_partitions(labels):
    if not labels:
        yield ()
        return
    a, *rest = labels
    for blocks in set_partitions(rest):
        yield ((a,),) + blocks
        for i, b in enumerate(blocks):
            yield blocks[:i] + ((a,) + b,) + blocks[i+1:]


def jack_basis(d, alpha):
    shapes = sorted(partitions(d))
    weights = [alpha**len(s) * prod(k**v * factorial(v) for k, v in Counter(s).items())
               for s in shapes]

    def dot(a, b):
        return sum(x*y*w for x, y, w in zip(a, b, weights))

    basis = {}
    for s in shapes:
        coeff = Counter()
        for blocks in set_partitions(list(range(len(s)))):
            powers = tuple(sorted((sum(s[i] for i in b) for b in blocks), reverse=True))
            coeff[powers] += prod((-1)**(len(b)-1)*factorial(len(b)-1) for b in blocks)
        repeats = prod(factorial(v) for v in Counter(s).values())
        v = [F(coeff[r], repeats) for r in shapes]
        for u in basis.values():
            multiple = dot(u, v)/dot(u, u)
            v = [a-multiple*b for a,b in zip(v,u)]
        basis[s] = v
    return shapes, basis


def evaluate(powers, coeff, x):
    return sum(c*prod(sum(v**k for v in x) for k in s) for s,c in zip(powers,coeff))


def dominates(a,b,n):
    return all(u>=v for u,v in zip(accumulate(a+(0,)*(n-len(a))),
                                     accumulate(b+(0,)*(n-len(b)))))


def main():
    tests = 0
    samples = [(1,1,1,1),(2,2,1,1),(2,1,1,1),(1,1,1,0),(2,1,0,0),(2,2,0,0),(1,0,0,0),(0,0,0,0)]
    for alpha in (F(1,3),F(1),F(4)):
        for d in range(1,8):
            powers,basis = jack_basis(d,alpha)
            basis = {s:v for s,v in basis.items() if len(s)<=4}
            for x in samples:
                values = {s:evaluate(powers,v,x)/evaluate(powers,v,(1,)*4)
                          for s,v in basis.items()}
                for a,fa in values.items():
                    for b,fb in values.items():
                        if not dominates(a,b,4):
                            continue
                        strict = a!=b and len(set(x))>1 and len(a)<=sum(v>0 for v in x)
                        assert (fa>fb if strict else fa==fb), (alpha,a,b,x,fa,fb)
                        tests+=1
    print(f"{tests} exact comparisons of strict inequality and equality")

if __name__ == '__main__':
    main()

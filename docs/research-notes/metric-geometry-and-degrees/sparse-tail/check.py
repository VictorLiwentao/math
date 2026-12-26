"""Exact finite checks for the grandparent graph and decoder, Python 3.9+."""
from itertools import product
from fractions import Fraction as Q
from math import comb, factorial


def graph_check():
    # Root is 00, with ancestors 0 and the empty word.
    vertices = {''.join(bits) for level in range(5)
                for bits in product('01', repeat=level)}
    def adjacent(x,y):
        if len(x)>len(y):
            x,y = y,x
        return len(y)-len(x) in (1,2) and y.startswith(x)
    neighbours = {y for y in vertices if adjacent('00',y)}
    degree = {x:sum(adjacent(x,y) for y in neighbours) for x in neighbours}
    assert sorted(degree.values()) == [1]*5+[3]*3
    choices = {x for x in neighbours if degree[x] == 3 and
               sum(adjacent(x,y) and degree[y]==3 for y in neighbours)==2}
    assert choices == {'0'}
    print('Parent recovered in the unlabelled eight-vertex neighbourhood')


def branch_check():
    # Binary names are used only to implement an arbitrary partition.
    h = 8
    words = tuple(map(''.join, product('01',repeat=h)))
    seen = set()
    for suffix in words:
        chosen = [prefix + suffix for prefix in words]
        private = set()
        for v in chosen:
            path = {v[:d] for d in range(h,2*h+1)}
            assert path.isdisjoint(private)
            private.update(path)
            assert v[:-2*h] == ''
        seen.update(chosen)
    assert len(seen) == 2**(2*h)
    print('Depth 16 partition into 256 tests on disjoint branches per test')


def noisy_law(n, bias, p, eta):
    # Probability of a nonpositive signed sum, including ties as errors.
    prob = (1+(1-2*eta)*bias)/2
    return sum(comb(n,k)*p**k*(1-p)**(n-k)*
               sum(comb(k,r)*prob**r*(1-prob)**(k-r)
                   for r in range(k//2+1)) for k in range(n+1))


def check_noise():
    # At scales j=1,2 enumerate all signs through level 4.
    # Charge the entire unenumerated tail pessimistically.
    probs = [Q(1,2**(2**j)) for j in range(1,5)]
    count = 0
    for i in range(2):
        pj = probs[i]
        for signs in product((-1,1),repeat=3-i):
            bias = pj+sum(s*t for s,t in zip(signs,probs[i+1:]))
            bias -= probs[-1]**2/(1-probs[-1])
            assert bias >= pj/2
            for p,eta,n in product((Q(1),Q(1,2)),(Q(0),Q(1,5)),(2,7,16,24)):
                fail = noisy_law(n,bias,p,eta)
                exponent = n*p**2*(1-2*eta)**2*pj**2/8
                # Odd Taylor truncation bounds exp(-exponent) from below.
                assert fail <= sum((-exponent)**k/factorial(k) for k in range(6))
                count += 1
    print(f'{count} exact comparisons of noisy majority probabilities')


if __name__ == '__main__':
    graph_check()
    branch_check()
    check_noise()

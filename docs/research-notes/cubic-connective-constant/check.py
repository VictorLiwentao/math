"""Exact finite regression checks. Python 3. No numerical Fourier quadrature."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb

O = (0, 0, 0)
dirs = tuple(d for d in product((-1,0,1), repeat=3) if sum(map(abs,d)) == 1)

def adj(v):
    x,y,z = v
    return [(x+i,y+j,z+k) for i,j,k in dirs]

def inside(v,t):
    return max(map(abs,v)) <= t

def addr(v,t):
    assert inside(v,t)
    return 8*t**4 + sum((x+t)*(2*t+1)**i for i,x in enumerate(v))

@lru_cache(None)
def phi(v,t):
    return 7**addr(v,t)

def potential(t,bridge):
    return (t if bridge else max(t-1,0))**6

def jump(t,bridge):
    if bridge:
        return t**6-(t-1)**6
    return (t-1)**6-(t-2)**6+int(t==1)

def direct(n, domain=None):
    walks, bridges = Counter(),Counter()
    stack = [(O,{O},True,0)]
    while stack:
        v,seen,pos,peak = stack.pop()
        length = len(seen)-1
        if length:
            walks[length] += 1
            if pos and v[0] == peak:
                bridges[(length,peak)] += 1
        if length < n:
            for w in adj(v):
                if w not in seen and (domain is None or w in domain):
                    stack.append((w, seen|{w},pos and w[0]>0,max(peak,w[0])))
    return walks,bridges

def terms(domain,m,height):
    # Expand all terms with one terminal, including incompatible choices.
    # The sole selection test is the sum of signed Fourier frequencies.
    def legal(x):
        return height is None or 1 <= x[0] <= height
    bridge = height is not None
    total, keep = 0,Counter()
    for y in sorted(domain-{O}):
        if not legal(y) or (bridge and y[0] != height):
            continue
        groups = [[(phi(w,1),0,0) for w in adj(O) if w in domain]]
        for x in sorted(domain-{O,y}):
            choices = [(0,0,0)]
            if legal(x):
                for t in range(1,m+1):
                    if inside(x,t):
                        choices += [(phi(w,t+1)-phi(x,t),1,jump(t,bridge))
                                    for w in adj(x) if w in domain]
            groups.append(choices)
        for n in range(1,m+1):
            if not inside(y,n):
                continue
            sink = phi(y,n)
            for row in product(*groups):
                total += 1
                if sum(e[0] for e in row) == sink:
                    assert sum(e[1] for e in row) == n-1
                    assert sum(e[2] for e in row)+jump(n,bridge)==potential(n,bridge)
                    keep[n] += 1
    return total,keep

def test_expansion():
    cases = [
        {O,(1,0,0),(1,1,0),(0,1,0),(2,0,0)},
        {O,(-1,0,0),(0,0,1),(-1,0,1),(1,0,1)},
        {O,(1,0,0),(1,0,-1),(1,-1,-1),(1,-1,0)},
        {O,(1,0,0),(0,1,0),(1,1,0),(1,1,1),(0,1,1)},
    ]
    total = kept = 0
    for i,D in enumerate(cases):
        for m in range(1,5):
            w,b = direct(m,D)
            for h in (None,1,2):
                count,selected = terms(D,m,h)
                expected = w if h is None else Counter({n:a for (n,k),a in b.items() if k==h})
                assert selected == expected, (i,m,h,selected,expected)
                total += count
                kept += sum(selected.values())
    print("Four induced graphs, four time caps, three height choices.")
    print("Expanded terms:", total, "surviving terms:", kept)

def test_sampler():
    # On a centered cell W(z)=(1/2-|z|)^2/2. Test every monomial.
    def moment(j):
        return 0 if j%2 else 2*Q(1,2)**(j+1)/(j+1)
    def abs_moment(j):
        return 0 if j%2 else 2*Q(1,2)**(j+2)/(j+2)
    def integral(j):
        if j<2:
            return moment(j)
        return moment(j)-Q(j*(j-1),2)*(moment(j)-abs_moment(j-2)+moment(j-2)/4)
    for k in range(-4,5):
        for j in range(21):
            assert sum(comb(j,i)*k**(j-i)*integral(i) for i in range(j+1)) == k**j
    print("Sampler: 189 rational polynomial integrals.")

def main():
    test_sampler()
    labels=set()
    for t in range(1,13):
        for v in product(range(-t,t+1), repeat=3):
            k=addr(v,t)
            assert k not in labels and 8*t**4 <= k < 8*(t+1)**4
            labels.add(k)
    print("Distinct site-clock addresses:",len(labels))
    for n in range(1,10001):
        i=n//2
        assert 32*(potential(i,False)+potential(n-i,False)) <= potential(n,False)
        assert potential(2*n,True)==64*potential(n,True)
        assert min(jump(n,False),jump(n,True))>=n-1
    test_expansion()
    walks,bridges=direct(8)
    c = [walks[n] for n in range(1,9)]
    b = [sum(a for (j,k),a in bridges.items() if j==n) for n in range(1,9)]
    assert c == [6,30,150,726,3534,16926,81390,387966]
    for i in range(1,8):
        for j in range(1,9-i):
            assert c[i+j-1] <= c[i-1]*c[j-1]
            assert b[i+j-1] >= b[i-1]*b[j-1]
    print("Cubic walk counts for n=1..8:",c)
    print("Bridge counts for n=1..8:    ",b)
    print("All finite checks passed.")

if __name__ == '__main__':
    main()

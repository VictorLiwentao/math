"""Finite checks for Section 6. No infinite-word theorem is assumed.

A finite preorder is represented by its forward cones as integer bitmasks.
For pairs of factors use product order and the monoid Z/3Z on their labels.
Independently check that chain iteration reaches exactly the class criterion.
"""
from itertools import product

def subsets(b):
    for s in range(b+1):
        if (s & b) == s:
            yield s

def members(b):
    return [i for i in range(b.bit_length()) if b >> i & 1]

def orders(n):
    for extra in product(range(2), repeat=n*(n-1)):
        it = iter(extra)
        f = [sum(1<<j for j in range(n) if i == j or next(it)) for i in range(n)]
        if all(f[i] | f[j] == f[i] for i in range(n) for j in members(f[i])):
            yield f

def fixed(f, lab):
    n = len(f)
    q = [set(range(8)) for _ in f]
    while True:
        r = [{s for s in q[i] if all(any(lab[j] == a and s in q[j] for j in members(f[i]))
                    for a in members(s))} for i in range(n)]
        if r == q:
            return r
        q = r

def cloud(f, lab):
    values = []
    for x in range(len(f)):
        p = set()
        for y in members(f[x]):
            labels = {lab[z] for z in members(f[y]) if f[z] >> y & 1}
            p.update(subsets(sum(1<<j for j in labels)))
        values.append(p)
    return values

def combine(a, b):
    out = set()
    for x in a:
        for y in b:
            sums = {(i+j)%3 for i in members(x) for j in members(y)}
            out.update(subsets(sum(1<<z for z in sums)))
    return out

def examples(n):
    for f in orders(n):
        for lab in product(range(3),repeat=n):
            c = cloud(f,lab)
            assert c == fixed(f,lab)
            yield f,lab,c

def main():
    cases = 0
    for (f,a,u),(g,b,v) in product(examples(3), examples(2)):
        h = [sum(1<<(2*s+t) for s in members(row) for t in members(col))
             for row in f for col in g]
        c = [(s+t)%3 for s in a for t in b]
        assert cloud(h,c) == [combine(x,y) for x in u for y in v]
        cases += 1
    print('product preorder tests',cases)
    # Finite alternating chains with singleton equivalence classes illustrate
    # the approximation delay in the delimiter construction.
    for k in range(1,121):
        active = [True]*(k+1)
        depth = 0
        while active[0]:
            suffix = 0
            for i in reversed(range(k+1)):
                if active[i]:
                    suffix |= 1<<(i%2)
                active[i] = suffix == 3
            if active[0]:
                depth += 1
            assert depth <= k
        assert depth == k
    print('alternating chain checks',120)

if __name__ == '__main__':
    main()

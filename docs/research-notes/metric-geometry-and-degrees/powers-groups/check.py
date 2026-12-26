"""Exact finite sanity checks for Lemmas 2.2, 3.1 and 3.2. No external modules."""
from itertools import combinations, permutations, product
from fractions import Fraction as Q

def merging():
    # S_3 acts on three points. V={0} may be fixed by a nontrivial label.
    group = list(permutations(range(3)))
    def mul(s, t):
        return tuple(s[t[x]] for x in range(3))
    def inv(t):
        return tuple(t.index(x) for x in range(3))
    def load(q):
        return [sum(p for s, p in q.items() if s.index(y) == s.index(0))
                for y in range(3)]
    count = 0
    labels = [[s for s in group if s[x] == 0] for x in range(3)]
    for mask in range(1 << len(group)):
        L = {g for j, g in enumerate(group) if mask >> j & 1}
        if group[0] not in L or set(map(inv, L)) != L:
            continue
        for weights in product(range(5), repeat=3):
            q = {s: Q([w, 4-w][i], 4) for w, pair in zip(weights, labels)
                 for i, s in enumerate(pair) if [w, 4-w][i]}
            p = {}
            for t in q:
                s = next((s for s in p if mul(s, inv(t)) in L
                          and s.index(0) == t.index(0)), t)
                p[s] = p.get(s, 0) + q[t]
            assert all(sum(w for s,w in p.items() if s[x]==0) == 1
                       for x in range(3))
            assert all(mul(s, inv(t)) not in L or s.index(0)!=t.index(0)
                       for s,t in permutations(p,2))
            assert load(p) == load(q)
            count += 1
    return count

def inverse(s):
    return s[::-1].swapcase()

def red(s):
    out = []
    for c in s:
        if out and out[-1] == c.swapcase():
            out.pop()
        else:
            out.append(c)
    return ''.join(out)

def ball(n):
    front = ['']
    yield ''
    for _ in range(n):
        front = [s+c for s in front for c in 'aAbB' if red(s+c)==s+c]
        yield from front

def powers():
    S = ['', 'a', 'A', 'b', 'B']
    L = list(ball(2))
    k = len(S)
    # Formal polynomial coefficients for column orthogonality. A nonzero
    # column difference mod prime k hits every kth root once.
    for s,t in permutations(range(k),2):
        assert sorted((s-t)*i % k for i in range(k)) == list(range(k))
    v = ['b'*(5*i) for i in range(k)]
    F = set()
    for i,j,s,g,t in product(range(k), range(k), S, L, S):
        word = red(inverse(v[i])+inverse(s)+g+t+v[j])
        if not word:
            assert i == j and red(s+inverse(t)) == g
        else:
            F.add(word)
    # C = z{reduced words beginning with b}.  Each z^-1 f z starts
    # and ends with a or A. Its last letter cannot cancel b.
    N = max(map(len,F))+1
    z = 'b'*N+'a'*N
    for f in F:
        r = red(inverse(z)+f+z)
        assert r[0] in 'aA' and r[-1] in 'aA'
    # w_i D begins with a^(i+1) B because D=z{words not beginning with b}.
    w = [red('a'*(i+1)+'B'+inverse(z)) for i in range(k)]
    D = [red(z+r) for r in ball(5) if not r.startswith('b')]
    images = [{red(u+d) for d in D} for u in w]
    assert all(x.isdisjoint(y) for x,y in combinations(images,2))
    assert Q(9,64)-Q(4,100)==Q(161,1600)>0
    return len(F), len(D), k

if __name__ == '__main__':
    print(merging(), 'merging tests on S3.')
    f, n, k = powers()
    print(f, 'nonidentity supports separated,', k, 'disjoint translates of', n, 'test words.')
    print('Fourier orthogonality and final compression margin verified exactly.')

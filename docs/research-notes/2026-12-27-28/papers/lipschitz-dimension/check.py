"""Finite checks for a cell of Nagata dimension one. Python 3 standard library."""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import prod

arms = ('Ta', 'aA', 'aC', 'Db', 'Fb', 'bB')
# Left poles A,D. Right poles C,F. The common midpoint is O.
halves = ('ADWO', 'CFOE')
pairs = list(product((0, 1), repeat=2))


def patterns():
    yield F(1, 8), dict(zip('TBabACDFWOE', [0]+[1]*10))
    yield F(1, 8), dict(zip('TBabACDFWOE', [0, 1]+[0]*9))
    for w, o, e in ((0,0,0), (1,1,1), (0,0,1), (0,1,1), (1,0,0), (1,1,0)):
        options = [[(0,1), (a,a)] if a == b else [(0,1)]
                   for a, b in [(w,o), (o,e)]]
        for (a,d), (c,f) in product(*options):
            prob = F(1, 8*prod(map(len, options)))
            yield prob, dict(T=0, B=1, a=0, b=1, A=a, C=c, D=d, F=f,
                             W=w, O=o, E=e)


def cut_probability_law():
    pp = list(patterns())
    assert sum(p for p, _ in pp) == 1
    active = lambda x, u: x[u[0]] < x[u[1]]
    for h in ['TBWE', *halves]:
        for bits in pairs:
            assert sum(p for p, x in pp if active(x, h) and
                       (x[h[2]], x[h[3]]) == bits) == (F(1,4) if h == 'TBWE' else F(1,8))
    for h in arms:
        assert sum(p for p, x in pp if active(x, h)) == F(1,8)
    for p, x in pp:
        assert all(x[h[0]] <= x[h[1]] for h in arms+halves)
        assert abs(x['W']-x['O'])+abs(x['O']-x['E']) == abs(x['W']-x['E'])
        for h in halves:
            assert active(x,h) or len({x[v] for v in h}) == 1
    def opposite(h, k, test):
        return (sum(p for p,x in pp if active(x,h) and not active(x,k) and test(x)) /
                sum(p for p,x in pp if active(x,h) and test(x)))
    r = [opposite(h, k, lambda x: (x[h[2]], x[h[3]]) == bits)
         for h,k in (halves,halves[::-1]) for bits in pairs]
    z = [opposite(h, k, lambda x: True) for h,k in
         [('aA','aC'),('aC','aA'),('Db','Fb'),('Fb','Db')]]
    assert min(r) == F(1,4) and min(z) >= F(1,2)
    print(f"{len(pp)} weighted patterns, total probability 1")
    print(f"Conditional inactive probabilities, halves >= {min(r)}, branches >= {min(z)}")


def subdivision(lengths, counts):
    assert sum(lengths) == F(1,8)
    cells = [(tuple(h), F(1,2)) for h in halves]
    for h in arms:
        joints = [h[0], *(h+str(i) for i in range(1, len(counts))), h[1]]
        for i,(r,m) in enumerate(zip(lengths, counts)):
            for j in range(m):
                key = h+str((i,j))
                cells.append(((joints[i],joints[i+1],key+'W',key+'E'),r))
    verts = sorted(set(v for S,_ in cells for v in S))
    dist = {(u,v): F(0) if u==v else F(9) for u,v in product(verts,repeat=2)}
    def metric(S,r):
        for u,v in combinations(S,2):
            yield u,v,r if (u,v)==S[:2] else r/2
    for S,r in cells:
        for u,v,l in metric(S,r):
            dist[u,v] = dist[v,u] = min(dist[u,v],l)
    for z in verts:
        for u,v in product(verts,repeat=2):
            dist[u,v] = min(dist[u,v], dist[u,z]+dist[z,v])
    for S,r in cells+[(tuple('TBWE'),F(1))]:
        assert all(dist[u,v]==l for u,v,l in metric(S,r))
    assert all(dist['T',v]+dist[v,'B']==1 for v in verts)
    assert all(dist[u,v]==F(1,4) for u,v in ('WO','OE'))
    print(f"{len(cells)} children, {len(verts)} vertices, all terminal and height identities hold")


if __name__ == '__main__':
    cut_probability_law()
    subdivision([F(1,8)], [1])
    subdivision([F(1,64),F(1,16),F(3,64)], [1,4,1])

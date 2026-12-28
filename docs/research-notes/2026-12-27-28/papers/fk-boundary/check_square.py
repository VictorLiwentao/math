"""Audit the geometry of the square in section 6, using only integer arithmetic.
Python 3, no packages.  The scaling limit is proved in the paper, not by this test.
"""
from collections import defaultdict
from random import Random

L = 64  # half a mesh, in units for the integer distance tests


def in_component(edges, seed):
    adj = defaultdict(set)
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    seen, todo = {seed}, [seed]
    while todo:
        for v in adj[todo.pop()] - seen:
            todo.append(v)
            seen.add(v)
    return seen, [(a, b) for a, b in edges if a in seen]


def edge(a, b):
    return tuple(sorted((a, b)))


def segments(edges):
    return [(min(a, c)*L, min(b, d)*L, max(a, c)*L, max(b, d)*L)
            for (a, b), (c, d) in edges]


def dist2(point, graph):
    x, y = point
    return min(max(x0-x, 0, x-x1)**2 + max(y0-y, 0, y-y1)**2
               for x0, y0, x1, y1 in graph)


def verify(n, mask):
    p, q, tiles = [], [], []
    # Coordinates in half-mesh units. Base direction, then inward normal.
    def wall(color, a, b, c):
        (p if color == 0 else q).append(edge(a, b))
        tiles.append((color, a, b, c))

    def crossing(a, b, c, d, bit):
        if (mask >> bit) & 1:
            p.append(edge(a, b))
            tiles.extend([(0, a, b, c), (0, a, b, d)])
        else:
            q.append(edge(c, d))
            tiles.extend([(1, c, d, a), (1, c, d, b)])

    M = 2*n+1
    for i in range(n):
        x = 2*i+1
        wall(0, (x, 0), (x+2, 0), (x+1, 1))
        wall(0, (M, x-1), (M, x+1), (M-1, x))
        wall(1, (0, x), (0, x+2), (1, x+1))
        wall(1, (x-1, M), (x+1, M), (x, M-1))
        for j in range(n):
            y = 2*j+1
            crossing((x, y+1), (x+2, y+1), (x+1, y), (x+1, y+2), 2*(n*i+j))
            crossing((x, y-1), (x, y+1), (x-1, y), (x+1, y), 2*(n*i+j)+1)

    P, pe = in_component(p, (1, 0))
    Q, qe = in_component(q, (0, 1))
    verts, es = (P, Q), (set(pe), set(qe))
    seg = (segments(pe), segments(qe))
    assert len(tiles) + 1 == M*M
    adj = defaultdict(set)
    arc_count = 0
    for i, a, b, c in tiles:
        if a not in verts[i] or c not in verts[1-i]:
            continue
        assert b in verts[i]
        u, v = edge(a, c), edge(b, c)
        adj[u].add(v)
        adj[v].add(u)
        arc_count += 1
        mid = tuple((aa+bb)//2 for aa, bb in zip(a,b))
        along = tuple((bb-aa)//2 for aa,bb in zip(a,b))
        normal = tuple(cc-mm for mm,cc in zip(mid,c))
        for x in [-L//4, 0, L//4]:
            d = tuple(cc+(2 if x > 0 else -2)*t for cc,t in zip(c,along))
            y = L//2 + (0 if edge(c,d) in es[1-i] else x*x//(2*L))
            for delta in [-1,0,1]:
                pt = tuple(m*L+t*x+w*(y+delta) for m,t,w in zip(mid,along,normal))
                diff = dist2(pt,seg[i])-dist2(pt,seg[1-i])
                assert (diff>0)-(diff<0) == delta, (n,mask,a,b,c,pt,delta,diff)
    start, end = edge((1,0),(0,1)), edge((M,M-1),(M-1,M))
    assert {k for k,v in adj.items() if len(v)==1} == {start,end}
    visited = set()
    at = start
    while at != end:
        visited.add(at)
        nxt = adj[at]-visited
        assert len(nxt)==1
        at = next(iter(nxt))
    assert len(visited)==arc_count
    for top in (False, True):
        vertical = (edge((M-1,M),(M-1,M-2)) in es[1] if top
                    else edge((1,0),(1,2)) in es[0])
        for v in (0, L//4, L//2):
            u = v-v*v//(2*L)
            point = (u,v) if vertical else (v,u)
            if top:
                point = tuple(M*L-x for x in point)
            assert dist2(point,seg[0]) == dist2(point,seg[1])
    return arc_count


if __name__ == '__main__':
    rnd = Random(91241)
    for n in [1,2,3,6,10]:
        masks = (range(1 << (2*n*n)) if n<=2 else
                 [0,(1 << (2*n*n))-1]+[rnd.getrandbits(2*n*n) for _ in range(64)])
        pieces = sum(verify(n,m) for m in masks)
        print(f"N = {n:2}, {len(masks):3} configurations, {pieces:4} mixed triangles checked")

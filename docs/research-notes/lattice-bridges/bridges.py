"""Exact square-lattice bridge counts, with a path-based independent check.
Python 3.10+. Representation: arrays indexed by length, starting at zero.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
import argparse

def canon(a):
    # -1 and -2 connect to the fixed west and variable east endpoints.
    d = {}
    return tuple(x if x <= 0 else d.setdefault(x, len(d)+1) for x in a)

def join(a, u, v):
    if u == v:                       # closes a cycle
        return False
    if u < 0 and v < 0:
        return None if not any(a) else False   # completed unique path
    if u < 0:
        u, v = v, u
    a[a.index(u)] = v                 # retag the surviving loose end
    return True

@cache
def updates(state, x, source, top):
    h = len(state)-1
    a = list(state)
    if source:
        assert a[0] == 0
        a[0] = -1                    # horizontal edge from the origin
    incoming = [u for u in (a[0], a[x]) if u]
    a[0] = a[x] = 0
    transitions = []
    for right, up in product((0,1), repeat=2):
        if top and up:
            continue
        endpoint = right and x == h
        if endpoint and -2 in state:
            continue
        deg = len(incoming)+right+up
        if deg not in (0,2):
            continue
        b = a.copy()
        cost = int(source) + up + right - int(endpoint)
        if deg == 0:
            transitions.append((state,0))
            continue
        # The fictitious outgoing edge to the east endpoint is free.
        ins = incoming + ([-2] if endpoint else [])
        outs = ([0] if right and not endpoint else []) + ([x] if up else [])
        if not ins:
            b[outs[0]] = b[outs[1]] = h+2
        elif len(ins) == 1:
            b[outs[0]] = ins[0]
        else:
            flag = join(b,*ins)
            if flag is False:
                continue
            if flag is None:
                transitions.append((None,cost))
                continue
        transitions.append((canon(b),cost))
    return tuple(transitions)

def bridge(h, L):
    """Sweep rows -L,...,L of columns 1,...,h. Count each edge on introduction."""
    # Pack polynomial coefficients into integer slots. A partial configuration
    # with k<=L real edges chooses a subset of <= 2*h*(2*L+1)+1 possible
    # edges and at most one endpoint row. The slot width bounds ALL partial
    # counts, so adding/moving slots creates no carries.
    size = 2*h*(2*L+1)+1
    bits = (L+1)*size.bit_length() + (2*L+2).bit_length()+1
    mask = (1 << (bits*(L+1)))-1
    v = {(0,)*(h+1):1}
    ans = 0
    for y in range(-L,L+1):
        for x in range(1,h+1):
            w = defaultdict(int)
            for s,p in v.items():
                for t,d in updates(s,x,y==0 and x==1,y==L):
                    q = (p << (bits*d)) & mask
                    if not q:
                        continue
                    if t is None:
                        ans += q
                    else:
                        w[t] += q
            v = w
    updates.cache_clear()
    return [(ans >> (bits*j)) & ((1 << bits)-1) for j in range(L+1)]

def counts(w,L):
    B = [None]+[bridge(h,L) for h in range(1,w+1)]
    A = [None]+[b.copy() for b in B[1:]]
    for h in range(1,w+1):
        for i in range(1,h):
            for j,u in enumerate(A[i]):
                if u:
                    for k in range(1,L+1-j):
                        A[h][j+k] -= u*B[h-i][k]
        assert min(A[h]) >= 0
    return A,B

def direct(w,L):
    """Different method: enumerate step words and inspect crossing counts."""
    A,B = ([[0]*(L+1) for _ in range(w+1)] for _ in range(2))
    seen = {(0,0),(1,0)}
    hits = [0]*w
    def visit(x,y,m,l):
        if x == m:
            B[x][l] += 1
            if all(hits[j] > 1 for j in range(1,x)):
                A[x][l] += 1
        if l == L:
            return
        for X,Y in ((x-1,y),(x+1,y),(x,y-1),(x,y+1)):
            if 1 <= X <= w and (X,Y) not in seen:
                seen.add((X,Y))
                if X != x:
                    hits[min(x,X)] += 1
                visit(X,Y,max(X,m),l+1)
                if X != x:
                    hits[min(x,X)] -= 1
                seen.remove((X,Y))
    visit(1,0,1,1)
    A[0] = B[0] = None
    return A,B

def boundary(A, digits=10):
    """Floor 10^digits times reciprocal root with non-strict polynomial comparison."""
    scale = 10**digits
    lo,hi = scale,3*scale
    while hi-lo > 1:
        k = (lo+hi)//2
        val,p = 0,1
        for c in A[1:]:
            p *= scale
            val = val*k + c*p
        if val >= k**(len(A)-1):
            lo = k
        else:
            hi = k
    return f"{lo//scale}.{lo%scale:0{digits}d}"

def rational_sum(A,w):
    out = Fraction(2)
    for j in range(1,w+1):
        u = Fraction(w,2*w+j)
        x = 0
        for a in A[:0:-1]:
            x = u*(a+x)
        p = x**w
        out += p/((1+p)*w)
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--width',type=int,default=5)
    ap.add_argument('--check',type=int,default=12)
    args = ap.parse_args()
    if args.check:
        a,b = counts(6,args.check)
        assert (a,b) == direct(6,args.check)
        print(f"Independent bridge and irreducible counts agree for spans 1..6 and lengths 1..{args.check}.")
    for w in range(1,args.width+1):
        L = w*w+1
        a,b = counts(w,L)
        A = [sum(t) for t in zip(*a[1:])]
        assert A[1] == 1 and A[2] == 2
        t = rational_sum(A,w)
        print(f"w={w} L={L} I(1)={sum(A)} r_floor={boundary(A)} T={float(t):.10f}")
        if w <= 2:
            print("I coefficients", A, "T exact", t)
if __name__ == '__main__':
    main()

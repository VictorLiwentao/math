"""Exhaustively check the decompositions on small square-lattice walks."""
from collections import Counter
from itertools import accumulate
import argparse
stats = Counter()

def rev(s):
    return tuple(-u for u in reversed(s))

def mirror(s,sign):
    return tuple(complex(sign*u.real,u.imag) for u in s)

def coords(s):
    return [int(t.real) for t in accumulate(s,initial=0)]

def bridge(s,w,N):
    x = coords(s)
    assert 0 < len(s) <= N+1 and min(x[1:]) > 0 and max(x) == x[-1] <= w
    assert len(set(accumulate(s,initial=0))) == len(s)+1
    return x[-1]

def strict(s,w,N):
    # Turn the strict half-plane word into a list of bridges and decode.
    data = []
    while s:
        x = coords(s)
        h = max(x)
        k = len(x)-1-x[::-1].index(h)
        part = s[:k]
        assert bridge(part,w,N) == h
        if data:
            assert h < data[-1][0]
        data.append((h,part))
        s = mirror(s[k:],-1)
    return tuple(u for i,(_,part) in enumerate(data) for u in mirror(part,(-1)**i))

def arbitrary(s,w,N):
    assert 1 <= len(s) <= N
    x = coords(s)
    assert max(x)-min(x) < w
    k = x.index(min(x))
    a = strict(rev(s[:k]),w,N)
    b = strict((1,)+s[k:],w,N)
    assert b[0] == 1
    stats['chunks'] += 1
    return rev(a)+b[1:]

def internal(s,w,N,sign):
    a = mirror(s,sign)
    x = coords(a)
    assert min(x) == 0 and max(x) < w and x[-1] in (0,w-1)
    if x[-1] == w-1:
        b = (1,)+a
        assert bridge(b,w,N) == w
        stats['opposite'] += 1
        return mirror(b[1:],sign)
    k = x.index(max(x))
    left,right = (1,)+a[:k],(1,)+rev(a[k:])
    assert bridge(left,w,N) == bridge(right,w,N) == max(x)+1
    stats['return'] += 1
    if not k:
        stats['empty arm'] += 1
    return mirror(left[1:]+rev(right[1:]),sign)

def check(s,w,N):
    n = len(s)
    multiplicity = []
    for t in (1,-1j):
        a = tuple(u*t for u in s)
        x = coords(a)
        labels = [min(i,j)%w if i!=j else None for i,j in zip(x,x[1:])]
        for r in range(w):
            cuts = [i for i,c in enumerate(labels) if c==r]
            multiplicity.append(len(cuts))
            if not cuts:
                stats['uncut'] += 1
            if len(cuts)>=3:
                stats['multiple'] += 1
            ends = [-1]+cuts+[n]
            word = ()
            chunks = 0
            for i,j in zip(ends,ends[1:]):
                segment = a[i+1:j]
                if i>=0:
                    word += (a[i],)
                if i>=0 and j<n and len(segment)<=N:
                    word += internal(segment,w,N,int(a[i].real))
                else:
                    if i>=0 and j<n:
                        stats['long internal'] += 1
                    for k in range(0,len(segment),N):
                        word += arbitrary(segment[k:k+N],w,N)
                        chunks += 1
            assert word == a and N*chunks <= 2*N+2*n
            stats['decodings'] += 1
        for l in (1,2,4,8):
            for j in range(0,n-l+1,l):
                z = x[j:j+l+1]
                m = sum(labels[k] is not None and labels[k] not in labels[k+1:k+l+1]
                        for k in range(j,j+l))
                assert m <= max(z)-min(z)
    assert sum(multiplicity) == n and min(multiplicity)*2*w <= n

def paths(s,p,visited,n):
    if len(s)==n:
        stats['walks'] += 1
        for w in (2,3,4):
            check(s,w,3 if w==2 else w*w)
        return
    for d in (1,-1,1j,-1j):
        q = p+d
        if q not in visited:
            visited.add(q)
            paths(s+(d,),q,visited,n)
            visited.remove(q)

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--length',type=int,default=8)
    n = ap.parse_args().length
    paths((),0,{0},n)
    if n==8:
        assert stats['walks']==5916
        assert all(stats[k] for k in ('opposite','return','empty arm','uncut','long internal','multiple'))
    print("All cut, bridge, block and reconstruction checks passed for length",n)
    for name,count in sorted(stats.items()):
        print(name,count)

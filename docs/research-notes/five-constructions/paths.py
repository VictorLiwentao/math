"""Two increasing rows in S_N. No symbolic algebra or recurrence is used."""
from collections import Counter, defaultdict
from itertools import combinations, product


def paths(n):
    data = defaultdict(list)
    full = tuple(range(2,n))+tuple(range(1,n-1))
    for a in product((0,1),repeat=len(full)):
        p = list(range(n+1))
        down = skips = 0
        upper, lower = [], []
        for pos,(bit,i) in enumerate(zip(a,full)):
            z = p[i+1]-p[i]
            down += int(z < 0)
            if not bit:
                skips += 1 if z>0 else -1
            (upper if pos<n-2 else lower).append(bit*z)
            if bit:
                p[i],p[i+1]=p[i+1],p[i]
        assert all(a) and down==0 or skips>0
        h = (2,)+tuple(j+1-upper[j-2] for j in range(2,n))
        data[tuple(p[1:])].append((h,down,upper,lower))
    return data


def classes(n,x):
    blocks=[]
    for j in range(1,n):
        C=set(range(1,j+2))-set(x[:j-1])
        assert len(C)==2
        if blocks and C==blocks[-1][1]:
            blocks[-1][0].append(j)
        else:
            blocks.append(([j],C))
    choices=[(2,)]
    for j in range(2,n):
        new=[]
        for old in choices:
            for z in (old[-1],j+1):
                if z not in x[:j-1] and (j<n-1 or z==x[-1]):
                    new.append(old+(z,))
        choices=new
    varying=[tuple(I) for I,C in blocks if len({p[I[0]-1] for p in choices})==2]
    return choices,varying


def test(n):
    data = paths(n)
    lines=set()
    cubes=0
    dims=Counter()
    for x,F in data.items():
        choices,vs=classes(n,x)
        assert sorted(choices)==sorted(t[0] for t in F)
        assert len({tuple(a+b for a,b in zip(u[:-1],l[1:])) for _,d,u,l in F})==1
        assert len({(u[-1],l[0]) for _,d,u,l in F})==1
        if len(vs)==1:
            lines.add(vs[0])
        A=[tuple(h[I[0]-1] for I in vs) for h in choices]
        assert len(set(A))==len(A)
        cnt=Counter()
        for j in range(len(vs)+1):
            for S in combinations(range(len(vs)),j):
                if not all(len({(a[u],a[v]) for a in A})==4 for u,v in combinations(S,2)):
                    continue
                groups=Counter(tuple(t for i,t in enumerate(a) if i not in S) for a in A)
                assert max(groups.values())==2**j
                cnt[j]+=1
                cubes+=1
        assert cnt==Counter(d for _,d,_,_ in F)
        dims.update(cnt)
    intervals=set()
    for a in range(2,n-1):
        for b in range(a,n-1):
            X=tuple([*range(2,a),1,*range(a+2,b+2),a,a+1,*range(b+3,n+1),b+2])
            assert X in data
            target=tuple(range(a,b+1))
            assert classes(n,X)[1]==[target]
            intervals.add(target)
    assert lines==intervals
    print('N',n,'endpoints',len(data),'masks',cubes,'interval lines',len(lines),'degree counts',sorted(dims.items()))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in range(4,11):
        test(n)

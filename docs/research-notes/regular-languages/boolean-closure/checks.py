"""Finite regression checks for Decidable separation with undecidable Boolean closure.
All computations are on finite residues. No machine-halting oracle is used.
"""
from itertools import product
from math import factorial
from collections import Counter, defaultdict
from functools import lru_cache

@lru_cache(None)
def params(p,d,t):
    # t=None is a stream that produces no halting signal at any tested stage.
    mod=p**d
    a=p.bit_length()-1
    k=2
    while factorial(k)<d:
        a+=p**factorial(k)
        k+=1
    return a%mod,(a+(p**t if t and t<d else 0))%mod

def pattern(x,v,X,direction,m):
    return (x,(x+v)%m,(x+X*v)%m,*((x,(x+v)%m)[::direction]))

def check_blocks():
    # Exhaust all skeletons on two symbols with multiplicities at most six.
    n=0
    for k in range(13):
        for s in product('bc',repeat=k):
            if max(Counter(s).values(),default=0)>6: continue
            used=set()
            for i,j,w in blocks(s):
                assert not used.intersection(range(i,j))
                used.update(range(i,j))
            n+=1
    return n

def blocks(s):
    for i in range(len(s)):
        for w in range(1,(len(s)-i)//6+1):
            b=s[i:i+w]
            if len(set(b))<w: break
            if s[i:i+6*w]==b*6: yield i,i+6*w,w

def observe(word,m):
    c=Counter(word)
    F=tuple(sorted(x for x in c if c[x]>=7))
    bars=[]
    gaps=[Counter()]
    for x in word:
        if x in F: gaps[-1][x]+=1
        else:
            bars.append(x)
            gaps.append(Counter())
    return F,tuple(bars),[tuple(g[z]%m for z in F) for g in gaps]

def below(u,v,p,d,t):
    m=p**d
    a,b=params(p,d,t)
    F,s,G=observe(u,m)
    F2,s2,H=observe(v,m)
    if (F,s)!=(F2,s2): return False
    free=set()
    for i,j,r in blocks(s):
        if G[i+1:j]==H[i+1:j]: continue
        for k in range(1,r):
            if any(G[i+k]!=G[i+l*r+k] for l in range(1,6)): return False
        front=G[i+r:j:r]
        back=H[i+r:j:r]
        choices=[]
        for X,di in [(a,1),(b,-1)]:
            ok=True
            for f,h in zip(zip(*front),zip(*back)):
                x=f[0]
                z=(f[1]-x)%m
                if f!=pattern(x,z,X,di,m) or h!=pattern(x,z,X,-di,m):
                    ok=False
            choices.append(ok)
        if not any(choices): return False
        free.update([i+4*r,i+5*r])
    return all(x==y or i in free for i,(x,y) in enumerate(zip(G,H)))

def check_chains():
    # Only the non-reflexive part needs enumeration. The rest consists of identities.
    count=0
    for p,d in [(2,1),(2,2),(2,3),(2,4),(3,1),(3,2),(5,1),(7,1)]:
        m=p**d
        for t in (None,1,2,3):
            a,b=params(p,d,t)
            E=defaultdict(set)
            for x,y in product(range(m),repeat=2):
                for X,di in [(a,1),(b,-1)]:
                    l=pattern(x,y,X,di,m)
                    r=pattern(x,y,X,-di,m)
                    E[l].add(r)
                    E[l].add(l)
                    E[r].add(r)
                    count+=1
            obstruction=False
            for x,ys in E.items():
                for y in ys:
                    assert E[y]<=ys
                    if x[3]%p==0 and y[3]%p!=0 and x in E[y]:
                        obstruction=True
            assert obstruction==(t is None or d<=t)
    return count

def check_images():
    choices=['','a','b','c','aa','ab','bc','aba','abc','bb','bac']
    count=0
    for p,d,t in [(2,1,None),(2,2,1),(3,1,None)]:
        m=p**d
        for X,di in zip(params(p,d,t),(1,-1)):
            for x,y in product(range(m),repeat=2):
                if not y: continue
                def side(sign):
                    return 'a'*7+'b'+''.join('a'*z+'b' for z in pattern(x,y,X,sign,m))
                u,v=side(di),side(-di)
                assert below(u,v,p,d,t)
                for image_a,image_b in product(choices,repeat=2):
                    def sub(w):
                        return ''.join(image_a if c=='a' else image_b for c in w)
                    left,right=sub(u),sub(v)
                    for pre,suf in [('', ''),('a','bc'),('cc','a'),('bc','aa')]:
                        assert below(pre+left+suf,pre+right+suf,p,d,t)
                        count+=1
    return count

def check_crt():
    # Simultaneous opposite changes at two primes and on two different blocks.
    # Construct lengths over a single filler letter and two disjoint sixfold blocks.
    def make(t,rev):
        seq=[]
        for letter,sgn in [('b',1),('c',-1)]:
            g=[]
            for p in (2,3):
                di=sgn if p==2 else -sgn
                X=params(p,2,t)[di<0]
                g.append(pattern(0,1,X,di*rev,p**2))
            ns=[next(j for j in range(36) if j%4==x and j%9==y) for x,y in zip(*g)]
            seq.append(letter+''.join('a'*n+letter for n in ns))
        return 'a'*7+''.join(seq)
    for t in [None,1,2,3]:
        u,v=make(t,1),make(t,-1)
        for p in [2,3]:
            assert below(u,v,p,2,t)
            assert below(v,u,p,2,t)==(t!=1)
            assert below(u,v,p,1,t) and below(v,u,p,1,t)
    return 4

if __name__=='__main__':
    print('binary skeletons:',check_blocks())
    print('directed pattern instances:',check_chains())
    print('morphisms with contexts:',check_images())
    print('two-prime two-block cases:',check_crt())

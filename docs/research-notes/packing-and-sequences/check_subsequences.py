"""Verify ordered-graph coefficients against exhaustive words and independent cells."""
from math import comb, factorial
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from decimal import Decimal, localcontext

def h(x,y):
    row=[0]*(len(y)+1)
    for i in x:
        cur=[0]
        for j,b in enumerate(y):
            cur.append(max(cur[-1],row[j+1],row[j]+(i==b)))
        row=cur
    return row[-1]

def rank(edges,n):
    p=list(range(n))
    for i,j in edges:
        a,b=p[i],p[j]
        if a!=b:p=[a if x==b else x for x in p]
    return n-len(set(p))

def tables(a,b):
    k=a+b
    # Boolean Möbius transform of the event that at least one r-chain occurs.
    # Build the union polynomial by adding one chain at a time in the idempotent ring.
    coef=Counter()
    for r in range(1,min(a,b)+1):
        union={}
        for ii in combinations(range(a),r):
            for jj in combinations(range(b),r):
                mask=sum(1<<(i*b+j) for i,j in zip(ii,jj))
                new=union.copy()
                for t,c in union.items():new[t|mask]=new.get(t|mask,0)-c
                new[mask]=new.get(mask,0)+1
                union={m:c for m,c in new.items() if c}
        coef.update(union)
    w=Counter()
    for mask,c in coef.items():
        if not c: continue
        edges=[(i,a+j) for i in range(a) for j in range(b) if mask>>(i*b+j)&1]
        if len({x for edge in edges for x in edge})!=k:continue
        d=rank(edges,k)
        if d==len(edges):continue
        w[d]+=c
        w[len(edges)]-=c
    # Independently sum the heights under Bernoulli matches by longest chains ending at each cell.
    count=Counter()
    for mask in range(1<<(a*b)):
        dp={}
        for u in range(a*b):
            if mask>>u&1:
                i,j=divmod(u,b)
                dp[i,j]=1+max((z for (l,r),z in dp.items() if l<i and r<j),default=0)
        count[mask.bit_count()]+=max(dp.values(),default=0)
    return w,count

def eval_poly(w,p):return sum(n*p**d for d,n in w.items())
def main():
    W={};I={};coef={}
    checks=0
    for k in range(2,9):
        coef[k]=Counter()
        for a in range(1,k):
            b=k-a
            W[a,b],I[a,b]=tables(a,b)
            for d,c in W[a,b].items():coef[k][d]+=comb(k,a)*c
            for q in [1,2,3,4]:
                p=F(1,q)
                words=sum(h(z[:a],z[a:]) for z in product(range(q),repeat=k))*p**k
                ind=sum(n*p**d*(1-p)**(a*b-d) for d,n in I[a,b].items())
                delta=sum(comb(a,u)*comb(b,v)*eval_poly(W[u,v],p) for u in range(1,a+1) for v in range(1,b+1))
                assert words-ind==delta
                checks+=1
        print('degree',k,'coefficients (power of p, multiplier)',[(d,c) for d,c in sorted(coef[k].items()) if c])
    assert coef[4]==Counter({3:-6,4:6})
    print(checks,'exact rectangle/alphabet tests OK, including all binary through quaternary words of total length at most eight')
    # Evaluate the beginning of the correction on a short interval, not the full constant.
    with localcontext() as ctx:
        ctx.prec=28
        p=F(1,2)
        T=F(1,4)
        part=sum(eval_poly(coef[k],p)*(2**k-2)*T**(k-1)/((k-1)*factorial(k)) for k in range(4,9))
        print('binary correction on [0,1/4], Taylor through degree 8:',Decimal(part.numerator)/Decimal(part.denominator)/(2*Decimal(2).ln()))
if __name__=='__main__':main()

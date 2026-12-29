"""Exact finite witnesses for the identification argument. Python standard library."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

def bern(p,x):
    return p if x else 1-p

def unit_rows(sign, intervention):
    for u,v in product([0,1],repeat=2):
        w=bern(F(2,3),u)/2
        for a in ([1] if intervention else [0,1]):
            wt=w if intervention else w*bern(F(3,8) if u else F(3,4),a)
            x=F(1+2*((u^v)^sign),4)
            yield wt,a,x,(v if a else 2)

def law(sign,measures,policy):
    # Aggregate identical whole subunit laws, including B and Y, not just their means.
    masses=defaultdict(F)
    for wt,a,x,m in unit_rows(sign,False):
        q=tuple(bern(x,i)*measures[m][j]*bern(policy[i][j],b)*bern(F(1+2*b,4),y)
            for i,j,b,y in product(range(2),range(len(measures[m])),range(2),range(2)))
        assert sum(q)==1 and min(q)>0
        masses[(a,q)]+=wt
    return masses

def theta(sign,measures,policy):
    prob=F()
    for wt,a,x,m in unit_rows(sign,True):
        for i,j in product(range(2),range(len(measures[m]))):
            prob+=wt*bern(x,i)*measures[m][j]*policy[i][j]
    return F(1,4)+prob/2

def test_table():
    support=tuple(F(j,8) for j in range(2,7))
    m=((F(3,4),F(1,4)),(F(1,4),F(3,4)),(F(1,2),F(1,2)))
    yes=0
    for a,b,c,d in product(support,repeat=4):
        pol=((a,b),(c,d))
        obs=law(0,m,pol)
        assert obs==law(1,m,pol)
        gap=theta(0,m,pol)-theta(1,m,pol)
        assert gap==((c-a)-(d-b))/48
        assert (gap==0)==(c-a==d-b)
        if gap==0:
            yes+=1
            sample=list(product(range(2),repeat=4))
            x1=sum(w*h for (_,q),w in obs.items() for (i,j,r,y),h in zip(sample,q) if i)
            z0_given_a1=2*sum(w*h for (av,q),w in obs.items() if av for (i,j,r,y),h in zip(sample,q) if not j)
            theta_id=F(1,4)+(a*z0_given_a1+b*(1-z0_given_a1)+(c-a)*x1)/2
            assert theta_id==theta(0,m,pol)
    print('All 625 two-by-two tables match the predicted gap and have equal observational laws.')
    print(yes,'additive policies match the identifying functional;',625-yes,'nonadditive policies separated.')

def geometric(length):
    return tuple([F(1,2**(j+1)) for j in range(length-1)]+[F(1,2**(length-1))])

def test_index():
    # Fold the infinite tails to get finite probability laws. No universal polynomial required.
    idx=geometric(4)
    roots=geometric(5)
    domain=list(product(range(2),range(len(idx)),range(len(roots))))
    m=tuple(tuple(bern(rate,t)*idx[i]*roots[w] for t,i,w in domain) for rate in (F(3,4),F(1,4),F(1,2)))
    count=0
    for bits in product(range(2),repeat=len(roots)):
        for e in range(len(idx)):
            pol=tuple(tuple(F(2+x+t+(i==e)*(1+x*t*bits[w]),8) for t,i,w in domain) for x in [0,1])
            gap=theta(0,m,pol)-theta(1,m,pol)
            assert gap==idx[e]*sum(r*b for r,b in zip(roots,bits))/384
            assert (gap>0)==any(bits)
            star=tuple(tuple(sum(idx[j]*(2+x+t+F(1,2)*(j==e)*x*t*(i==j)*bits[w])/8
                                  for j in range(len(idx))) for t,i,w in domain) for x in [0,1])
            gap_star=theta(0,m,star)-theta(1,m,star)
            assert gap_star==idx[e]**2*sum(r*b for r,b in zip(roots,bits))/768
            count+=1
    print(count,'finite witness-set and index tests verify factors 1/384 and 1/768.')

if __name__=='__main__':
    test_table()
    test_index()

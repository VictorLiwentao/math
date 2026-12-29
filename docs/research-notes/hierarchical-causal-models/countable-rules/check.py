"""Finite analogues and exact arithmetic checks. No numerical tolerance.
A free last level means continuation is allowed. A finite tree considered
literally, in contrast, never has an infinite branch.
"""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from functools import lru_cache

def total(d, subset):
    return sum((d[i] for i in subset),F())

def rank(rows, slots):
    # Integer fraction-free elimination, independent of the flow derivation.
    a=[[int(i in row) for i in slots] for row in rows]
    r=0
    for j in range(len(slots)):
        k=next((k for k in range(r,len(a)) if a[k][j]),None)
        if k is None:
            continue
        a[r],a[k]=a[k],a[r]
        for k in range(r+1,len(a)):
            if a[k][j]:
                t,u=a[r][j],a[k][j]
                a[k]=[t*b-u*c for b,c in zip(a[k],a[r])]
        r+=1
    return r

def words(n):
    return list(product(range(2),repeat=n))

@lru_cache(None)
def subtrees(h):
    if not h:
        return [frozenset([()])]
    choices=[frozenset()]+subtrees(h-1)
    return [frozenset({()}|{(k,)+s for k,t in enumerate(pair) for s in t})
            for pair in product(choices,repeat=2)]

def make(h):
    p,rows={},[]
    for l in range(h+1):
        a=F(1,2**(l+3))/(1-F(1,2**(h+1)))
        for k in (1,2):
            p[l,k]=a # integer first field denotes reserve
            for s in words(l):
                p[s,k]=a/F(2**l)
        L={(s,1) for s in words(l)}
        B=L|{(l,1)}
        rows.extend([B,L|{(l,2)}])
        for s in words(l):
            C=B-{(s,1)}
            rows.append(C|{(s,2)})
            if l<h:
                rows.append(C|{(s+(n,),k) for n in range(2) for k in (1,2)})
    assert sum(p.values())==1
    return p,rows

def perturb(p,s):
    q=p.copy()
    for l in range(len(s)+1):
        for k in (1,2):
            d=p[l,k]/2
            q[l,k]-=d
            q[s[:l],k]+=d
    assert sum(q.values())==1 and min(q.values())>0
    assert sum(abs(p[i]-q[i]) for i in p)==F(1,2)
    return q

def all_rows(p,rows,T):
    return rows+[{(s,1)} if s not in T else set()
                 for s,k in p if type(s)==tuple and k==1]

def finite_tests():
    h=3
    p,base=make(h)
    vertices=sum((words(k) for k in range(h+1)),[])
    for tree in subtrees(h):
        rows=all_rows(p,base,tree)
        paths=[s for s in tree if len(s)==h]
        assert rank(rows,list(p))==len(p)-len(paths)
        # Closing the frontier kills all ambiguity.
        assert rank(rows+[{(s,1)} for s in paths],list(p))==len(p)
    print('Rooted binary subtrees tested at depth 3:',len(subtrees(h)))
    print('Free-boundary nullities and closed-boundary full rank: OK')
    tree=set(vertices)
    for word in words(h):
        q=perturb(p,word)
        assert all(total(q,row)==total(p,row) for row in all_rows(p,base,tree))
        off=all_rows(p,base,tree-{word})
        assert sum(total(p,row)!=total(q,row) for row in off)==1
    print('Prefix perturbations and single forbidden endpoint detection: OK')

def binary():
    h=3
    p,base=make(h)
    tree=set(sum((words(k) for k in range(h+1)),[]))
    rows=all_rows(p,base,tree)
    b={i:(F(5,8) if type(i[0])==tuple else F(1,4))+F(1,2**(n+4))
       for n,i in enumerate(p)}
    assert len(set(b.values()))==len(p)
    def experiment(mu):
        obs=defaultdict(F)
        psi=F()
        y=[F(),F()]
        for i in p:
            mass=(p[i]+mu[i])/2
            g=p[i]/(p[i]+mu[i])
            assert 0<g<=1
            psi+=mass*b[i]
            for e in (0,1):
                y[e]+=mass*(i==((e,),1))
            for z,row in enumerate(rows):
                for a,ga in enumerate((1-g,g)):
                    B=b[i] if a else F(1,2)
                    obs[a,z,B,i in row,B==b[((z%2,),1)]]+=mass*ga/len(rows)
        assert sum(obs.values())==1
        return dict(obs),psi,y
    law,psi,yy=experiment(p)
    for s in words(h):
        new,v,y=experiment(perturb(p,s))
        assert law==new and v-psi>=F(1,32)
        assert y[s[0]]-yy[s[0]]==F(1,64)/(1-F(1,2**(h+1)))
        assert y[1-s[0]]==yy[1-s[0]]
    print('Binary models: full observable laws equal for',2**h,'branch alternatives')
    print('Subunit gap and sixth-vertex selector, including unaffected subtree: OK')

def uniform():
    p,base=make(2)
    q=perturb(p,(1,0))
    i0=((),1)
    trees=[set(sum((words(k) for k in range(3)),[])),{()}]
    rows=[all_rows(p,base,t) for t in trees]
    def zero_event(mu,t,e):
        # Average explicitly over X,R,S in the fixed policy.
        for z in range(-1,len(rows[e])):
            mean=F()
            for j in (0,1):
                row=rows[j][z] if z>=0 else {i0}
                mass=total(p,row)
                for x,w in mu.items():
                    for r,v in enumerate([1-t,t]):
                        g=(int(x in row)-mass)*((2*r-1) if z<0 else 1)
                        for sign in [-1,1]:
                            weight=F(1,2)*(F(1,2)+(F(sign,4) if j==e else 0))
                            coin=F(1,2)+sign*g/4
                            assert 0<coin<1
                            mean+=w*v*weight*coin
            if mean!=F(1,2):
                return False
        return True
    accepts={(x,t,e):zero_event(mu,t,e) for x,mu in enumerate([p,q])
             for t in (F(1,2),F(3,4)) for e in (0,1)}
    assert all(accepts[0,t,e] for t in (F(1,2),F(3,4)) for e in (0,1))
    assert sum(accepts.values())==5 and accepts[1,F(1,2),0]
    def model(plus):
        obs=defaultdict(F)
        val=F()
        for u,pu in enumerate((F(1,3),F(2,3))):
            g=[F(3,4),F(3,8)][u]
            t=F(1,2) if u==plus else F(3,4)
            obs[1,t]+=pu*g
            obs[0,F(3,4)]+=pu*(1-g)
            val+=pu*accepts[1,t,0]
        return dict(obs),val
    a,x=model(True)
    b,y=model(False)
    assert a==b and x==F(2,3) and y==F(1,3)
    print('Fixed rational policy: all tested marginal equalities and observational mixtures OK')
    print('Uniform countermodel answers:', x, y, 'gap', x-y)

def separator():
    # Three observed words, two witnesses per word, arbitrary disjoint projections.
    O=['00','01','10']
    paths=list(product(O,['00','01']))
    count=0
    for labels in product(range(3),repeat=len(paths)):
        sides=[{p for p,l in zip(paths,labels) if l==j} for j in (1,2)]
        if {x for x,s in sides[0]} & {x for x,s in sides[1]}:
            continue
        def exists(k,u,s):
            return any(x.startswith(u) and a.startswith(s) for x,a in sides[k])
        def sep(x,u='',s='',t=''):
            if not exists(0,u,s): return False
            if not exists(1,u,t): return x.startswith(u)
            return any(all(sep(x,u+a,s+i,t+j) for j in '01')
                       for a,i in product('01',repeat=2))
        for k,side in enumerate(sides):
            assert all(sep(x)==(k==0) for x,_ in side)
        count+=1
    print('Disjoint finite witness systems separated:',count)

if __name__=='__main__':
    finite_tests()
    binary()
    uniform()
    separator()

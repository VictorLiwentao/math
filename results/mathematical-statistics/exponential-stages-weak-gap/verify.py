"""Check cancellation of a repeated pole without separating its singular residues."""
import sympy as sp

def main():
    s,b=sp.symbols("s b")
    checks=0
    for rates in [(1,2,2),(1,2,2,2),(1,1,3,3,3,3),(1,1,2,2,3,3,3)]:
        a=max(rates); h=rates.count(a); ell=(h+1)//2
        denom=sp.prod(s+v for v in rates)
        G=b*sp.prod(rates)/((s+b)*denom)
        for shift in (0,1):
            # Differentiation contributes polynomial boundary terms in the Laplace
            # domain, which cannot change the finite poles or their residues.
            expr=sp.cancel((s+a)**(2*ell)*s**(2*shift)*G)
            assert sp.denom(expr).subs(s,-a)!=0
            fast=sp.factor(sp.cancel((s+b)*expr).subs(s,-b))
            limit=sp.limit(fast,b,a,dir='+')
            assert limit.is_finite
            for test in (sp.Rational(1,1000),sp.Rational(1,2),7):
                assert (-1)**len(rates)*fast.subs(b,a+test)>0
                checks+=1
    print(f"{checks} exact fast-residue signs, with pole cancellation and finite endpoint limits")

if __name__=='__main__':
    main()

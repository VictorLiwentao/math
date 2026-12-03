"""Check exact variance obstructions and the simple-pole asymptotics symbolically."""
import sympy as sp

s,eps=sp.symbols('s eps', real=True)
def variance_margin(phi):
    L1=sp.cancel(sp.diff(phi,s)/phi)
    return sp.factor(L1**2-2*sp.diff(L1,s))

phi=1/((1+s)*(1+s/2))
assert variance_margin(phi).subs(s,0)==-sp.Rational(1,4)
for slow in [(1,), (1,2), (2,3,3,5)]:
    tail=sp.Rational(2,5)*8/(8+s)+sp.Rational(3,5)*11/(11+s)
    phi=tail*sp.prod(a/(a+s) for a in slow)
    value=sp.limit(eps**2*variance_margin(phi).subs(s,-slow[0]+eps),eps,0,dir='+')
    assert value==-1
print("Exact example gives -1/4; three boundary checks give leading coefficient -1")

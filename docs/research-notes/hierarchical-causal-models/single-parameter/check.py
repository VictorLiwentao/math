"""Rational tests of Sections 2-5. Does not decide whether any tree is well founded."""
from fractions import Fraction as F
from itertools import product


def posterior(pi, b, lam, xi):
    """The conditional law on a finite support. Check the observable and interventional laws."""
    assert sum(lam) == sum(xi) == 1 and 0 < b < 1
    left = [(a - b*c)/(1-b) for a, c in zip(lam, xi)]
    assert min(left) >= 0
    prior = [pi*(1-b), pi*b + 1-pi]
    propensity = [F(1), pi*b/prior[1]]
    assert min(propensity) > 0 and sum(prior) == 1
    for j, (a, c) in enumerate(zip(lam, xi)):
        assert sum(w*q*m[j] for w,q,m in zip(prior, propensity, [left,xi])) == pi*a
        assert prior[0]*left[j]+prior[1]*xi[j] == pi*a+(1-pi)*c


def row(mass, baseline, coefficients, r):
    """Third rule in Section 4, including the residual mass with zero coefficient."""
    assert min(mass) > 0 and min(baseline) > 0
    assert sum(mass) == sum(baseline) == 1
    result = 0
    for c,weight in enumerate([1-r, r]):
        center = sum(p*a[c] for p,a in zip(baseline, coefficients))
        for m,a in zip(mass, coefficients):
            q = F(1,2) + (a[c]-center)/16
            assert F(1,4) <= q <= F(3,4)
            result += weight*m*q
    return result


def path(r, bits):
    l = F(1,4)
    d = F(1,16)
    p = F(1,4)
    total = d
    for k, digit in enumerate(bits,1):
        length = F(1,2**(k+1))
        l += length*digit
        ratio = (r-l)/(2*length)
        assert 0 <= ratio <= F(1,2)
        children = F(1,16) if k==1 else p/2
        assert row([p+d,children+d/2,1-p-children-3*d/2],
                   [p,children,1-p-children], [(1,1),(-2,-2),(0,0)], r) == F(1,2)
        d /= 2
        total += d/(1-ratio)
        # Use large digits on the Baire side and tiny base masses.
        p = F(1,2**(2*k+3+sum(1+j*j for j in range(k))))
        for j in range(4):
            base = p/2**j
            delta = d*ratio**j
            mass = [base+delta,base/2+delta*ratio]
            a = [(l,l-1),(2*length,2*length),(0,0)]
            assert row(mass+[1-sum(mass)], [base,base/2,1-3*base/2],a,r)==F(1,2)
            mass[0] -= delta
            mass[1] -= delta*ratio
            assert row(mass+[1-sum(mass)], [base,base/2,1-3*base/2],a,r)==F(1,2)
    assert total <= F(3,16)


if __name__=="__main__":
    for i in range(1,10):
        for j in range(11):
            posterior(F(i,10),F(1,2),[F(1,2)]*2,[F(j,10),1-F(j,10)])
            posterior(F(i,10),F(1,8),[F(1,8),F(3,8),F(1,2)],
                      [F(j,10),0,1-F(j,10)])
    for bits in product([0,1], repeat=6):
        left = F(1,4)+sum(F(c,2**(i+2)) for i,c in enumerate(bits))
        for offset in [0,F(1,256),F(1,128)]:
            path(left+offset, bits)
    for e in range(40):
        re = F(1,4)+sum(F(1,4**j) for j in range(2,e+2))
        assert re == F(1,3)-F(1,12*4**e)
    for bump, t in product([0,F(1,16)],[F(1,2),F(3,4)]):
        mean = 0
        for mu,x in [(F(1,4)+bump,1),(F(3,4)-bump,0)]:
            for prob,a in [(1-t,0),(t,1)]:
                mean += mu*prob*(F(1,2)+(x-F(1,4))*(2*a-1)/4)
        assert (mean==F(1,2)) == (bump==0 or t==F(1,2))
    print("OK: 198 posterior mixtures, 192 dyadic path samples, 40 bias codes, 4 root cases")

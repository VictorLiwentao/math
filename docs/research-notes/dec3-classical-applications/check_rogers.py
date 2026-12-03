"""Check the weighted Turán inequality from the independent Rogers coefficient sum."""
from fractions import Fraction as F

def check(q,t,n):
    w=[F(1)]
    g=[F(1)]
    for m in range(1,n+2):
        w.append(w[-1]*(1-t*q**(m-1))/(1-q**m))
        g.append(g[-1]*(1-t*q**m)/(1-t*t*q**(m-1)))
    H=[g[m]*sum(w[i]*w[m-i] for i in range(m+1))/w[m] for m in range(n+2)]
    for m in range(1,n+1):
        assert H[m]**2>H[m-1]*H[m+1], (q,t,m)

if __name__=='__main__':
    values=[F(1,11),F(1,4),F(1,2),F(3,4),F(10,11)]
    for q in values:
        for t in values:
            check(q,t,18)
    print("450 strict inequalities checked from the finite q-binomial sum")

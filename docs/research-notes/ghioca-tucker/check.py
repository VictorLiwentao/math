"""Exact checks for the rational quintic and its two associated curves.

Run python3 check.py after installing requirements.txt. All rank tests
are over the prime field F_101. No test enumerates only rational points.
"""
from itertools import combinations
from functools import lru_cache
import sympy as sp
from sympy import I, Poly, expand
from flint import nmod_mat

X, Y, Z, W = variables = sp.symbols('X Y Z W')
s, t = sp.symbols('s t')
q = X*W - Y**2 - Z**2
p = 101
M = ((1, 0, 1, -1), (1, 1, -1, 0), (0, 1, 1, 1), (1, -1, 0, 1))


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def lattes(j):
    return (s*(s**2+(-1+2*j)*t**2)**2, t*((2+j)*s**2-j*t**2)**2)


def addition_law():
    for j in [I, -I]:
        x = s
        h = x**3-x
        d = (x**2+1)**2/(4*h)
        r = (3*x**2-1)*(x-d)/(2*h)-1
        add = h*(r-j)**2/(d+x)**2-d+x
        a, b = [f.subs(t, 1) for f in lattes(j)]
        require(sp.cancel(b*add-a) == 0, 'elliptic addition')
        require(sp.resultant(a,b,s) != 0 and Poly(a,s).degree()==5, 'base points')
    print('Both degree-five Lattes formulas agree with the elliptic addition law.')


def lift(a, b):
    out = 0
    for (i, k), u in Poly(a, s, t).terms():
        for (j, l), v in Poly(b, s, t).terms():
            require(i+k == j+l == 5, 'bidegree')
            out += u*v*X**min(i,j)*(Y+I*Z)**max(0,i-j)*(Y-I*Z)**max(0,j-i)*W**min(k,l)
    return expand(out)


def build(matrix=M):
    a, b = lattes(I)
    c, d = lattes(-I)
    r, h = lift(a, d), lift(b, c)
    parts = [lift(a,c), (r+h)/2, (r-h)/(2*I), lift(b,d)]
    forms = [expand(v + q*sum(m*x**3 for m,x in zip(row,variables)))
             for v,row in zip(parts,matrix)]
    for f in forms:
        require(Poly(f, *variables, domain=sp.ZZ).homogeneous_order()==5, 'integral')
    num = forms[0]*forms[3]-forms[1]**2-forms[2]**2
    normal, rem = sp.div(expand(num),q,*variables,domain=sp.ZZ)
    require(rem==0 and Poly(normal,*variables).homogeneous_order()==8, 'normal form')
    # Verify the restriction independently of the lifting routine.
    u,v=sp.symbols('u v')
    points = (s*u,(s*v+t*u)/2,(s*v-t*u)/(2*I),t*v)
    c,d = [f.subs({s:u,t:v}) for f in (c,d)]
    fx,fy,fz,fw = [expand(f.subs(dict(zip(variables,points)))) for f in forms]
    require(all(expand(f)==0 for f in (fx-a*c, fy+I*fz-a*d, fy-I*fz-b*c, fw-b*d)),
            'Segre restriction')
    return forms,normal


@lru_cache(None)
def powers(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n+1-a)
            for c in range(n+1-a-b)]


def rank_test(name, generators, degree):
    # Rows are all degree-matched monomial multiples. Column labels are
    # homogeneous monomials of degree 'degree' in four variables.
    polys = [Poly(g,*variables,domain=sp.ZZ) for g in generators]
    columns = {exp:i for i,exp in enumerate(powers(degree))}
    rows = sum(len(powers(degree-f.total_degree())) for f in polys)
    mat = nmod_mat(rows,len(columns),p)
    row = 0
    for f in polys:
        require(f.is_homogeneous and not f.is_zero, 'nonhomogeneous or zero generator')
        terms = [(e,int(c)%p) for e,c in f.terms() if int(c)%p]
        for a,b,c,d in powers(degree-f.total_degree()):
            for (i,j,k,l),value in terms:
                mat[row,columns[a+i,b+j,c+k,d+l]]=value
            row+=1
    rank = mat.rank()
    print(f'{name}, degree {degree}: {rows} rows, {len(columns)} columns, rank {rank}',flush=True)
    require(rank==len(columns),name)


def singular_ideal(a,b):
    da = [a.diff(x) for x in variables]
    db = [b.diff(x) for x in variables]
    return [a,b]+[expand(da[i]*db[j]-da[j]*db[i]) for i,j in combinations(range(4),2)]


def branch_test(normal):
    points = [(0,1),(1,1),(-1,1),(1,0)]
    def restrict(a,b,c,d):
        return normal.subs({X:a*c,Y:(a*d+b*c)/sp.Integer(2),
                            Z:(a*d-b*c)/(2*I),W:b*d})
    for a,b in points:
        for c,d in points:
            z = expand(256*restrict(a,b,c,d)).subs(I,10)
            require(z.is_Integer and int(z)%p != 0, 'double branch point')
        for f in (restrict(a,b,s,t),restrict(s,t,a,b)):
            f = expand(256*f).subs(I,10)
            poly = Poly(f.subs(t,1),s,domain=sp.ZZ).set_modulus(p)
            require(poly.degree()==8 and poly.gcd(poly.diff()).degree()==0, 'branch tangent')
    print('All eight branch lines have simple sections. All sixteen intersections are avoided.')


def main():
    require(p == 101 and (10**2+1)%p==0, 'modulus')
    addition_law()
    forms,normal=build()
    print('Integral Segre restriction and residual octic identity checked.')
    stored = [line.split(' = ')[1] for line in open('equations.txt').read().splitlines()]
    require([str(f) for f in forms+[normal]]==stored,'equations.txt')
    print('All four quintics and the octic agree with equations.txt.')
    branch_test(normal)
    rank_test('Base locus',forms,17)
    rank_test('Singular locus of normal section',singular_ideal(q,normal),21)
    rank_test('Singular locus of residual curve',singular_ideal(forms[2],normal),28)
    print('All exact checks passed.')


if __name__=='__main__':
    main()

"""Exact finite regression test for the simultaneous quadrature lemma.

H is a hidden fair unit bit. The observed unit A is a noisy copy of H.
Observed binary subunits V,W have random table parameters q,t. The
observed unit Y reads only the resulting subunit marginal of W.
The intervention sets A=1. Arithmetic uses fractions throughout.
"""
from fractions import Fraction as R
from itertools import product

bits = (0, 1)
half = R(1, 2)
def bern(p, x):
    return p if x else 1-p

def support(n):
    return {R(i,n+1): R(1,n) for i in range(1,n+1)}

def density(m, a, h, q):
    if m == 0:
        return R(1)
    # Under observation, H=a has conditional mass 3/4 given A=a.
    return 1 + (-1 if h == a else 3) * (q-half)/3

def w_marginal(q,t):
    # q = Pr(V=1), Pr(W=1|V=v) = (t+v)/3
    return (1-q)*t/3 + q*(t+1)/3

def law(m, Q, T):
    for a,h in product(bits, repeat=2):
        assert sum(w*density(m,a,h,q) for q,w in Q.items()) == 1
        assert all(density(m,a,h,q) > 0 for q in Q)
    out = {}
    for a,q,t,y in product(bits,Q,T,bits):
        # W's conditional is exactly recovered, so the atom records q and t.
        z = sum(half * bern(R(1+2*h,4),a) * density(m,a,h,q) for h in bits)
        out[a,q,t,y] = z * Q[q]*T[t]*bern(w_marginal(q,t),y)
    assert sum(out.values()) == 1
    return out

def target(m,Q,T):
    return sum(half*Q[q]*T[t]*density(m,1,h,q)*w_marginal(q,t)
               for q,t,h in product(Q,T,bits))

def null_vector(rows):
    # Return a vector in the right kernel, or None for independent columns.
    A = [[R(c) for c in row] for row in rows]
    k,n = len(A),len(A[0])
    piv = []
    for j in range(n):
        i = len(piv)
        p = next((u for u in range(i,k) if A[u][j]), None)
        if p is None:
            continue
        A[i],A[p] = A[p],A[i]
        A[i] = [v/A[i][j] for v in A[i]]
        for u in range(k):
            if u != i:
                A[u] = [v-A[u][j]*w for v,w in zip(A[u],A[i])]
        piv.append(j)
    if len(piv) == n:
        return None
    j = next(c for c in range(n) if c not in piv)
    w = [R(0)]*n
    w[j] = R(1)
    for i,p in enumerate(piv):
        w[p] = -A[i][j]
    assert all(sum(a*b for a,b in zip(row,w)) == 0 for row in rows)
    return w

def compress(dist, vec):
    cols = {x:vec(x) for x in dist}
    out = dist.copy()
    while True:
        z = null_vector(list(zip(*(cols[x] for x in out))))
        if z is None:
            break
        step = min(w/t for w,t in zip(out.values(),z) if t>0)
        out = {x:w-step*t for (x,w),t in zip(out.items(),z) if w-step*t}
    assert out[half] == dist[half] and sum(out.values()) == 1 and min(out.values())>0
    return out

def test(n):
    Q,T = support(n),support(n-2)
    assert law(0,Q,T) == law(1,Q,T)
    base = [target(m,Q,T) for m in bits]
    assert base[1]-base[0] == R(n-1,108*(n+1))
    Q = compress(Q, lambda q:
          [density(m,a,h,q) for m,a,h in product(bits,repeat=3)]
          + [int(q==half)] + [target(m,{q:R(1)},T) for m in bits])
    assert law(0,Q,T) == law(1,Q,T)
    assert [target(m,Q,T) for m in bits] == base
    T = compress(T, lambda t: [1,1,int(t==half)] + [target(m,Q,{t:R(1)}) for m in bits])
    assert law(0,Q,T) == law(1,Q,T)
    assert [target(m,Q,T) for m in bits] == base
    assert len(Q) <= 12 and len(T) <= 6
    print(f'{n} x {n-2} to {len(Q)} x {len(T)}. Intervention gap {base[1]-base[0]}.')

for n in (7,17,35):
    test(n)

# Theorem 7.2. A fixed geometric X law gives h_e(X) a known tail mass
# if the machine first halts at a specified step. X and K_e are fixed,
# hence observing (A, B, Q_R) determines all remaining observed quantities.
def binary_example(m, tail, intervene):
    out = {}
    for h, a, b in product(bits, repeat=3):
        r = half if a == 0 else R(1+2*(h^m),4)
        y = half + (2*r-1)*tail/4
        treat = R(a) if intervene else bern(R(3,8) if h else R(3,4), a)
        prob = bern(R(2,3),h)*treat*bern(y,b)
        out[a,b,r] = out.get((a,b,r), R(0)) + prob
    assert sum(out.values()) == 1
    return out

for step in (None, 0, 1, 3, 75):
    tail = R(0) if step is None else R(1,2**step)
    assert binary_example(0,tail,False) == binary_example(1,tail,False)
    probs = [sum(p for (_,b,_),p in binary_example(m,tail,True).items() if b)
             for m in bits]
    assert probs[0]-probs[1] == tail/12
print("Binary-unit gaps match the geometric tail divided by 12 for 5 cases.")

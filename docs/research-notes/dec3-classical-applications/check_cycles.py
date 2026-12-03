"""Compare squarefree log determinants with cyclic permutation sums exactly."""
from itertools import combinations, permutations
from math import prod
import sympy as sp

def cycle_sum(K, V):
    return sum(prod(K[i,j] for i,j in zip(loop,loop[1:]+loop[:1]))
               for suffix in permutations(V[1:]) for loop in [(V[0],)+suffix])

def check(K):
    x=sp.symbols(f'x:{K.rows}')
    X=sp.diag(*x)*K
    for n in range(1,K.rows+1):
        P=sp.Poly(sp.expand(sp.trace(X**n)/n),*x)
        for V in combinations(range(K.rows),n):
            assert cycle_sum(K,V)==P.coeff_monomial(prod(x[i] for i in V))

if __name__=='__main__':
    i=sp.I
    for K in (sp.Matrix([[4,i,1,0],[-i,4,1,i],[1,1,4,-1],[0,-i,-1,4]]),
              sp.Matrix([[3,1,-1],[1,3,1],[-1,1,3]])):
        check(K)
    print("22 squarefree coefficients verified against cyclic permutation sums")

"""Exact algebraic checks on the transformed quadratic score."""
from fractions import Fraction as F
from itertools import combinations, product


def h(r, s):
    return (r+r*r*s, s)


def score(r, s, x, y):
    a, b = h(r, s)
    return 2*(a*x+b*y)-a*a-b*b


grid = [F(i, 24) for i in range(1, 6)]
for r, s, u, v in product(grid, repeat=4):
    x, y = h(r, s)
    assert score(r,s,x,y)-score(u,v,x,y) == (x-h(u,v)[0])**2+(y-v)**2
    if r < u and s < v:
        diff = score(u,v,0,0)-score(u,s,0,0)-score(r,v,0,0)+score(r,s,0,0)
        assert diff < 0
for a,b,c in combinations(grid, 3):
    determinant = (a*a-b*b)*(a-c)-(a*a-c*c)*(a-b)
    assert determinant != 0
print("Quadratic regrets, mixed differences and noncollinearity verified.")

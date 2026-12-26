#!/usr/bin/env python3
"""Finite checks for Iterated jumps in the Furstenberg-Zimmer tower.

These tests check identities and finite analogues, not transfinite correctness.
They use Python's standard library.
"""
from collections import defaultdict
from itertools import product
from math import pi, sin
import cmath
import random


def p(x):
    return sin(2*pi*x)/(4*pi)


def ch(x):
    return cmath.exp(2j*pi*x)


def dynamics():
    rng = random.Random(62701)
    entries = list(range(19))
    children = defaultdict(list)
    for i in entries[1:]:
        children[(i-1)//3].append(i)
    theta = [rng.random()*2**(-i-2) for i in entries]

    def advance(x, sign, cut=19):
        y = x[:]
        for i in reversed(entries):
            d = sum(p(y[j])-p(x[j]) for j in children[i])
            y[i] = (x[i] + sign*theta[i]*(i < cut) + d) % 1
        return y

    def d1(x, y):
        return sum(abs((a-b+0.5) % 1 - 0.5) for a, b in zip(x,y))

    tel = inv = trunc = 0
    for _ in range(50):
        x = [rng.random() for i in entries]
        y = x[:]
        for n in range(1,17):
            old = y
            y = advance(old, 1)
            assert d1(advance(y,-1), old) < 1e-11
            inv += 1
            for i in entries:
                rhs = n*theta[i] + sum(p(y[j])-p(x[j]) for j in children[i])
                assert abs(ch(y[i]-x[i])-ch(rhs)) < 1e-11
                tel += 1
            for cut in entries[1:]:
                assert d1(y, advance(old,1,cut)) <= 2*sum(theta[cut:])+1e-11
                trunc += 1
    print(f'Telescoping {tel}, inverse {inv}, truncation {trunc}')


def product_integral():
    # Exact separation of a product integral for independent grid variables.
    n = 9
    cases = 0
    for k in [-4,-1,1,3]:
        for a,b in product(range(n),repeat=2):
            f = [ch(k*(p((x+a)/n)-p(x/n))) for x in range(n)]
            g = [ch(k*(p((x+b)/n)-p(x/n))) for x in range(n)]
            assert abs(sum(u*v for u,v in product(f,g))-sum(f)*sum(g)) < 1e-11
            assert a==0 or abs(sum(f)/n) < 0.999999
            cases += 1
    print(f'Nonlinear transfer grid cases {cases}')


def trees():
    # Replace "infinitely many" by "at least b" and exhaust binary
    # subtrees of a depth-three tree. At the top possible rank, the
    # derivative of the chain closure and direct-child tests must agree.
    nodes = [t for k in range(4) for t in product((0,1), repeat=k)]
    strict = {t:{u for u in nodes if t!=u and u[:len(t)]==t} for t in nodes}
    child = {t:{u for u in strict[t] if len(u)==len(t)+1} for t in nodes}
    count = 0
    for mask in range(1<<14):
        keep = {()} | {t for j,t in enumerate(nodes[1:]) if mask >> j & 1}
        if any(t and t[:-1] not in keep for t in keep):
            continue
        for b in (1,2):
            a = c = keep
            for i in range(4):
                for v in keep:
                    if 3-len(v) == i:
                        assert (v in a) == (v in c)
                        count += 1
                    if 3-len(v) < i:
                        assert v not in c
                a = {v for v in a if len(child[v] & a)>=b}
                c = {v for v in c if len(strict[v] & c)>=b}
    print(f'Chain derivative comparisons {count}')


def tests():
    # Finite version of an eventually constant matrix. At all positions
    # >= 2 every row and the root agree with their limiting answers.
    counts = 0
    for b in (0,1):
        for override in product((0,1), repeat=3):
            def answer(i,j):
                default = override[i] if i<2 else b
                return default if j>=i+2 else override[2]
            for i,j,k in product(range(12),repeat=3):
                if 2<=i and i+2<=j and j+2<=k:
                    assert answer(i,j)==answer(i,k)==answer(j,k)==b
                    counts += 1
    print(f'Homogeneous triple checks {counts}')


if __name__ == '__main__':
    dynamics()
    product_integral()
    trees()
    tests()

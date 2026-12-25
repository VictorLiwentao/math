"""Exhaust the finite monoid and its product with the truncated projection.
Python 3, standard library only. The all-stage induction is in paper.tex.
"""
from itertools import product
from collections import deque

A = 'abcd'
target = 'cddccd'
# K = ( c (ab)+ d )+
K = tuple(range(6))   # 0 initial, 4 accepting, 5 sink
def step_k(q,x):
    return {(0,'c'):1,(4,'c'):1,(1,'a'):2,(2,'b'):3,
            (3,'a'):2,(3,'d'):4}.get((q,x),5)

# L requires the prescribed marker projection and no c(ab)+d factor.
# Track prefix length of the marker string and the current suffix match
# 0 = none, 1 = c, 2 = c(ab)*a, 3 = c(ab)+.
L = tuple(product(range(7),range(4)))+(None,)
def step_l(q,x):
    if q is None: return None
    i,j=q
    if x in 'cd':
        if i>=len(target) or x!=target[i]: return None
        i+=1
    if x=='d' and j==3: return None
    if x=='c': return (i,1)
    return (i,{(1,'a'):2,(2,'b'):3,(3,'a'):2}.get((j,x),0))

def letter(x):
    return (frozenset(x),tuple(step_k(i,x) for i in K),
            tuple(L.index(step_l(q,x)) for q in L))

one = (frozenset(),K,tuple(range(len(L))))
gens = {x:letter(x) for x in A}
def mul(m,n):
    return (m[0]|n[0],tuple(n[1][i] for i in m[1]),tuple(n[2][i] for i in m[2]))
def value(word):
    m=one
    for x in word: m=mul(m,gens[x])
    return m

def enumerate_lifts():
    # None is the overflow element.
    start=(one,'')
    seen={start}
    waiting=deque([start])
    while waiting:
        m,z=waiting.popleft()
        for x in A:
            y=z
            if x in 'cd' and z is not None:
                y=(z+x) if len(z)<6 else None
            state=(mul(m,gens[x]),y)
            if state not in seen:
                seen.add(state)
                waiting.append(state)
    return seen

if __name__=='__main__':
    e=value('ab')
    u=value('aab')
    m=value('cabd')
    n=value('dcba')
    assert mul(e,e)==e and mul(m,m)==m
    assert e[0]==u[0] and m[0]==n[0]
    a=mul(mul(gens['c'],mul(mul(e,u),e)),gens['d'])
    assert a==value('c'+'ab'+'aab'+'ab'+'d')
    b=mul(mul(a,n),a)
    assert m[1][0]==4
    state=L[b[2][L.index((0,0))]]
    assert state is not None and state[0]==6
    S=enumerate_lifts()
    M={v for v,z in S}
    def lift(t): return {z for v,z in S if v==t}
    assert lift(m)=={'cd','cdcd','cdcdcd',None}
    assert lift(b)=={target}
    assert lift(m).isdisjoint(lift(b))
    print('monoid size',len(M))
    print('reachable monoid and marker pairs',len(S))
    print('first fiber',sorted('overflow' if s is None else s for s in lift(m)))
    print('forced second fiber',sorted(lift(b)))

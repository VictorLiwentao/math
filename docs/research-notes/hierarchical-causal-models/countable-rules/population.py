"""Example realization of the one fixed population in Corollary 4.2.
All output fractions are exact. No question about the existence of an
infinite branch is asked by the sampler. See README for resource limits.
"""
from fractions import Fraction as F
from math import isqrt
from random import Random

def pair(x,y):
    return (x+y)*(x+y+1)//2+y

def unpair(n):
    d=(isqrt(8*n+1)-1)//2
    y=n-d*(d+1)//2
    return d-y,y

def seq(xs):
    n=0
    for x in reversed(xs):
        n=1+pair(x,n)
    return n

def unseq(n):
    while n:
        x,n=unpair(n-1)
        yield x

# A universal interpreter for primitive recursive functions.
# Tag 0 is zero, 1 is successor, 2 is projection, 3 is composition,
# 4 is primitive recursion on the final argument. Unused codes give zero.
# All direct subprogram codes are strictly smaller than their parents.
def program(tag,data):
    return 1+pair(tag,data)

def run(e,args):
    if e==0:
        return 0
    tag,v=unpair(e-1)
    if tag==1 and len(args)==1:
        return args[0]+1
    if tag==2 and v<len(args):
        return args[v]
    if tag==3:
        outer,children=unpair(v)
        return run(outer,tuple(run(f,args) for f in unseq(children)))
    if tag==4 and args:
        initial,step=unpair(v)
        t=run(initial,args[:-1])
        for j in range(args[-1]):
            t=run(step,args[:-1]+(j,t))
        return t
    return 0

# Predicate evaluated on the code of each nonempty prefix. Every rooted
# primitive recursive tree occurs. T^dagger has all one-letter words.
def member(word):
    if not word:
        return True
    e,*s=word
    return all(run(e,(seq(s[:k]),))!=0 for k in range(1,len(s)+1))

# A slot is (reserve?, level or word, copy), with copies numbered 0 and 1.
def slot_index(slot):
    reserve,key,copy=slot
    return 4*(key if reserve else seq(key))+2*int(reserve)+copy

def bias(slot):
    return (F(1,4) if slot[0] else F(5,8))+F(1,2**(slot_index(slot)+4))

def test(z,slot):
    # Five row types, including two base rows.
    v,kind=divmod(z,5)
    reserve,k,copy=slot
    if kind<2:
        return (k==v and copy==kind) if reserve else (len(k)==v and copy==0)
    s=tuple(unseq(v))
    if kind==4:
        return not reserve and k==s and copy==0 and not member(s)
    if reserve:
        return k==len(s) and copy==0
    if len(k)==len(s) and copy==0 and k!=s:
        return True
    if kind==2:
        return k==s and copy==1
    return len(k)==len(s)+1 and k[:-1]==s

def geometric(rng):
    j=0
    while rng.getrandbits(1):
        j+=1
    return j

def draw(rng):
    level=geometric(rng)
    reserve=bool(rng.getrandbits(1))
    key=level if reserve else tuple(geometric(rng) for _ in range(level))
    slot=(reserve,key,rng.getrandbits(1))
    z=geometric(rng)
    a=rng.getrandbits(1)
    # Represent a bias by base + 2^(-exponent), without allocating
    # exponentially large denominators. A missing exponent means base.
    base=(F(1,4) if reserve else F(5,8)) if a else F(1,2)
    B=(base,slot_index(slot)+4 if a else None)
    C=(F(1,4),z+4)
    return dict(A=a,W=int(test(z,slot)),Y=int(a and slot==(False,(z,),0)),
                B=B,C=C)

def self_test():
    for i in range(150):
        assert pair(*unpair(i))==i and seq(list(unseq(i)))==i
    succ=program(1,0)
    proj=lambda i:program(2,i)
    comp=lambda g,fs:program(3,pair(g,seq(fs)))
    add=program(4,pair(proj(0),comp(succ,[proj(2)])))
    for a in range(9):
        for b in range(9):
            assert run(add,(a,b))==a+b
    assert member((0,)) and not member((0,0))
    assert member((succ,9,4,1))
    assert test(0,(False,(),0)) and not test(0,(False,(),1))
    assert test(3,(False,(9,),0)) and test(3,(False,(9,),1))
    assert not test(3,(False,(9,3),0))
    for s in [(),(0,),(0,0),(succ,1,2)]:
        assert test(5*seq(s)+4,(False,s,0))==(not member(s))
    rng=Random(485)
    for _ in range(1000):
        row=draw(rng)
        c=row['C'][1]-4
        assert row['Y']==(row['B']==(F(5,8),4*seq((c,))+4))
    print("Pairing, recursion, sample test rows and 1000 selector outputs: OK")

if __name__=='__main__':
    self_test()

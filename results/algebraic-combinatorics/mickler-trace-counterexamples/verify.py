"""Exact certificates for Mickler's conjectures 6.12 and 6.14, using SymPy."""
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, prod
from sympy import Matrix, Rational as Q, zeros

ALPHA = 4


@cache
def partitions(n, bound=None):
    if n == 0:
        return ((),)
    maximum = min(n, bound if bound is not None else n)
    return tuple((a,) + tail for a in range(1, maximum+1)
                 for tail in partitions(n-a, a))


def label_partitions(seq):
    if not seq:
        yield ()
        return
    item, *rest = seq
    for blocks in label_partitions(rest):
        yield ((item,),) + blocks
        for i in range(len(blocks)):
            yield blocks[:i]+((item,)+blocks[i],)+blocks[i+1:]


def corners(shape):
    return [(row, col) for row,col in enumerate(shape+(0,))
            if row == 0 or shape[row-1] > col]


def add_box(shape, box):
    row, col = box
    out = list(shape) + ([0] if row==len(shape) else [])
    out[row] += 1
    return tuple(out)


def content(box):
    row, col = box
    return ALPHA*col-row


def jack_vectors(n):
    shapes = sorted(partitions(n))
    weights = [ALPHA**len(s) * prod(j**m * factorial(m)
               for j,m in Counter(s).items()) for s in shapes]

    def dot(v, u):
        return sum(a*b*h for a,b,h in zip(v,u,weights))

    basis = []
    for shape in shapes:
        # An augmented monomial is a sum over distinct choices of variables.
        # Inclusion-exclusion on label partitions gives power-sum coordinates.
        terms = Counter()
        for blocks in label_partitions(list(range(len(shape)))):
            powers = tuple(sorted((sum(shape[i] for i in B) for B in blocks),reverse=True))
            terms[powers] += prod((-1)**(len(B)-1)*factorial(len(B)-1) for B in blocks)
        v = [Q(terms[s]) for s in shapes]
        for old, norm in basis:
            scalar=dot(v,old)/norm
            v=[a-scalar*b for a,b in zip(v,old)]
        basis.append((v,dot(v,v)))
        # Orthogonalization in dominance-refining lex order gives a scalar
        # multiple of the Jack polynomial. Top-w normalization below removes it.
        yield shape, dict(zip(shapes,v))


def pointed_basis(n):
    keys = [(l,p) for l in range(n+1) for p in partitions(n-l)]
    idx = {x:i for i,x in enumerate(keys)}
    dim = len(keys)
    L = zeros(dim)
    for i,(l,p) in enumerate(keys):
        L[i,i] = (ALPHA-1)*l
        for j in range(1,l+1):
            L[idx[l-j,tuple(sorted(p+(j,),reverse=True))],i] += 1
        for j,a in enumerate(p):
            L[idx[l+a,p[:j]+p[j+1:]],i] += ALPHA*a
    labels, cols = [], []
    for shape, jack in jack_vectors(n):
        template=zeros(dim,1)
        for p,value in jack.items():
            template[idx[0,p]]=value
        for s in corners(shape):
            vec=template.copy()
            for u in corners(shape):
                if u!=s:
                    vec=L*vec-content(u)*vec
            assert L*vec==content(s)*vec
            assert vec[idx[n,()]]!=0
            cols.append(vec/vec[idx[n,()]])
            labels.append((shape,s))
    mat=Matrix.hstack(*cols)
    assert mat.rows==mat.cols
    return idx,labels,mat


def trace_test():
    # T_3 theta^{2,2}.  Its image under Omega is required to be zero.
    terms={(0,(4,)):Q(1),(1,(3,)):Q(2,3),(2,(2,)):Q(-1,3),(3,(1,)):Q(-4,3)}
    image=Counter()
    for (w,p),c in terms.items():
        image[tuple(sorted((w+1,)+p,reverse=True))]+=c
    assert image=={(3,2):Q(1,3),(4,1):Q(-1,3)}


def good_pair_test():
    idx,labels,mat=pointed_basis(6)
    gamma=zeros(len(idx),1)
    gamma[idx[3,(1,1,1)]]=-1
    theta=zeros(len(idx),1)
    theta[idx[0,(3,1,1,1)]]=1
    theta[idx[1,(2,1,1,1)]]=1
    theta[idx[2,(1,1,1,1)]]=-1
    # Express the two polynomials in the hatted eigenbasis.
    coords=mat.inv()*Matrix.hstack(gamma,theta)
    assert mat*coords==Matrix.hstack(gamma,theta)
    g=dict(zip(labels,coords[:,0]))
    t=dict(zip(labels,coords[:,1]))
    idx7,labels7,mat7=pointed_basis(7)
    row=dict(zip(labels7,mat7[idx7[1,(3,3)],:]))
    total=0
    for shape in sorted(partitions(6)):
        boxes=corners(shape)
        den=sum(g[shape,s] for s in boxes)
        assert den!=0, "Goodness must hold in every block of the witness"
        assert sum(t[shape,s] for s in boxes)==0
        component=0
        for s,u in product(boxes,repeat=2):
            if s!=u:
                component+=g[shape,s]*t[shape,u]*(row[add_box(shape,s),u]-
                                                    row[add_box(shape,u),s])/den
        total+=component
        print(shape,den,component)
    print("coefficient of w V_3^2 on the right:",total)
    assert total==16


if __name__ == "__main__":
    trace_test()
    good_pair_test()

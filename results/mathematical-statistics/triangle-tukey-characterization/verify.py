"""Clip a triangle by rational halfplanes and test the depth and tangent formulas."""
from fractions import Fraction as Q

triangle = [(Q(0),Q(0)), (Q(1),Q(0)), (Q(0),Q(1))]


def cap(a,b,t):
    vertices = []
    for x,y in zip(triangle,triangle[1:]+triangle[:1]):
        fx,fy = a*x[0]+b*x[1]-t, a*y[0]+b*y[1]-t
        if fx <= 0:
            vertices.append(x)
        if fx*fy < 0:
            s = fx/(fx-fy)
            vertices.append(tuple(v+s*(w-v) for v,w in zip(x,y)))
    return abs(sum(x[0]*y[1]-x[1]*y[0]
                   for x,y in zip(vertices,vertices[1:]+vertices[:1])))


directions = [(a,b) for a in range(-4,5) for b in range(-4,5) if a or b]
for i in range(1,10):
    for j in range(1,11-i):
        s,t = Q(i,11),Q(j,11)
        d = 4*min(s*t,(1-s-t)*t,(1-s-t)*s)
        assert all(cap(a,b,a*s+b*t) >= d for a,b in directions)
        if 1-s-t >= max(s,t):
            assert cap(1/(2*s),1/(2*t),Q(1)) == d
print("Rational polygon clipping confirms depth bounds and tangent caps.")

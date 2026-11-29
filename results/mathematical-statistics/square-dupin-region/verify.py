"""Exact area calculation for the uniformly filled four-rectangle version."""
from fractions import Fraction as Q


def cap_fraction(xlo,xhi,ylo,yhi,a,b,threshold):
    corners = [(Q(xlo),Q(ylo)),(Q(xhi),Q(ylo)),(Q(xhi),Q(yhi)),(Q(xlo),Q(yhi))]
    pts = []
    for start,end in zip(corners,corners[1:]+corners[:1]):
        z0 = a*start[0]+b*start[1]-threshold
        z1 = a*end[0]+b*end[1]-threshold
        if z0>=0:
            pts.append(start)
        if z0*z1<0:
            t=z0/(z0-z1)
            pts.append(tuple(x+t*(y-x) for x,y in zip(start,end)))
    twice_area = abs(sum(x*v-y*u for (x,y),(u,v) in zip(pts,pts[1:]+pts[:1])))
    return Q(twice_area,2*(xhi-xlo)*(yhi-ylo))


patches = [(1,3,-1,1),(-3,-1,-1,1),(-1,1,1,3),(-1,1,-3,-1)]
for a in range(-8,9):
    for b in range(-8,9):
        if a or b:
            mass = sum(cap_fraction(*p,a,b,abs(a)+abs(b)) for p in patches)/4
            assert mass == Q(1,4)
print("Every tested axial and vertex-normal cap has exactly one-quarter mass.")

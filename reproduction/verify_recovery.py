"""Exact finite checks for COP-Recovery.pdf. Python 3 standard library.
The tests illustrate the proof, not a formal verification of its limit.
"""
from fractions import Fraction as F

def check(pred):
    if not pred:
        raise ArithmeticError('failed check')

def energy(u):
    return sum(x*x for x in u)

def ordered(points, kappa):
    pts=sorted(set(points)|{(F(0),F(0))})
    for (s,y),(t,v) in zip(pts,pts[1:]):
        check(0 <= v-y <= kappa*(t-s))

def residual(h, s, y):
    # Include the complete tail of the convolution of a zero-padded output.
    d=list(s)+[F(0)]*(len(h)-1)
    for k,c in enumerate(h):
        for j,v in enumerate(y):
            d[j+k]-=c*v
    return d

def delay_example():
    e=F(0)
    points=[]
    for n in range(1,9):
        N=4**n
        a=F(1,2**n)
        # DC atom is (ones,zeros). Full residual has two unit samples.
        check(energy(residual([0,1],[1]*N,[1]*N))==2)
        s=a+a*a
        points.append((s,a))
        d=residual([0,1],[s]*N,[a]*N)
        check(d==[s]+[a*a]*(N-1)+[-a])
        check(N*a*a==1 and energy(d)==3*a*a+2*a**3)
        e+=energy(d)
        check(e==1-F(1,4**n)+F(2,7)*(1-F(1,8**n)))
    ordered(points,F(1))
    print('PASS: unit delay, eight stages. Output energy 8, input energy',e,'< 9/7.')

def mixed_example():
    # G(q)=(-q+3q^2)/2, kappa=1. H(0)=1, H(pi)=2.
    # The two graph atoms require different outputs at the same input 1.
    # Multiplicities represent rational weights, as square roots can be
    # absorbed into factors. Both atoms have small residual for large N.
    h=[0,F(-1,2),F(3,2)]
    vertices=[]
    previous=F(1)
    for n in range(1,7):
        N=4**n
        atoms=[([F(1)]*N,[F(0)]*N),
               ([F((-1)**i,2) for i in range(N)],)*2]
        # R = (1/2) z_DC z_DC^T + 2 z_alt z_alt^T :
        # z_alt is half the frequency vector at pi, giving mass 1/2.
        check(atoms[0][0][0]+atoms[0][1][0]==atoms[1][0][0]+atoms[1][1][0]==1)
        check(atoms[0][0][0]!=atoms[1][0][0])
        for y,x in atoms:
            s=[a+b for a,b in zip(y,x)]
            ordered(zip(s,y),1)
            # eta_N = ((1/2)*sqrt(2)+3)/sqrt(N) > sqrt(13/N) since 3*sqrt(2)>3.5
            check(energy(residual(h,s,y))*N <= 13*energy(y))
        y,x=atoms[(n-1)%2]
        delta=F(1,2**n)
        pairs={(a+delta*b,b+delta*a) for a,b in zip(y,x)}
        check(all(a*b>0 for a,b in pairs))
        scale=F(1)
        while max(abs(u)*scale for pair in pairs for u in pair)>=previous:
            scale/=2
        previous=min(abs(u)*scale for pair in pairs for u in pair)
        vertices.extend([(scale*(a+b),scale*a) for a,b in pairs])
        ordered(vertices,1)
    print('PASS: six alternating selections from incompatible DC and pi graph factors.')
    print('The combined graph satisfies all anchored slope inequalities.')

if __name__=='__main__':
    delay_example()
    mixed_example()

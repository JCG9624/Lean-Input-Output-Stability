"""Exact dual certificate at N=3. Python 3 standard library."""
from fractions import Fraction as F
from itertools import combinations

def check(ok,problem):
    if not ok:
        raise ValueError(problem)

B=[list(map(int,line.split())) for line in """
-1837 2529 -1854 898 264
-1485 468 714 -1948 2251
-1215 801 -252 -386 1052
-81 18 54 -128 137
-63 -109 288 -204 88
16 -377 556 -603 408
117 -128 126 -25 -90
129 -1671 2658 -2378 1262
717 1251 722 -2834 144
""".strip().splitlines()]
C=[]
for coeff in ([10,18,9],[-10,4,3]):
    for k in (2,1,0):
        C.append([0]*k+coeff+[0]*(2-k))
for b in B:
    check(sum(b)==0,'zero mean')
    z=[sum(x*y for x,y in zip(row,b)) for row in C]
    w,x=z[:3]+[0],z[3:]+[0]
    for i,j in combinations(range(4),2):
        check((w[i]-w[j])*(x[i]-x[j])>=0,'ordering')
print('PASS: all nine graph atoms, including comparisons with zero.')

def solve(a):
    def t(i,j):
        return [1,-a,a-F(1,2),a-F(1,2),-a][(i-j)%5]
    A=[[F(b[i]*b[j]) for b in B]+[F(t(i,j))]
       for i in range(5) for j in range(i,5)]
    for j in range(len(B)):
        p=next(i for i in range(j,len(A)) if A[i][j])
        A[p],A[j]=A[j],A[p]
        A[j]=[x/A[j][j] for x in A[j]]
        for i in range(len(A)):
            if i!=j:
                A[i]=[x-A[i][j]*y for x,y in zip(A[i],A[j])]
    weights=[row[-1] for row in A[:len(B)]]
    check(min(weights)>0,'weight sign')
    for i in range(5):
        for j in range(5):
            check(sum(l*b[i]*b[j] for l,b in zip(weights,B))==t(i,j),'moment')
    print('PASS: a =',a,'weights =',*[str(l) for l in weights])

lo,hi=F(39,50),F(391,500)
solve(lo)
solve(hi)

# Pairs represent x + y sqrt(5).
def add(u,v): return u[0]+v[0],u[1]+v[1]
def mul(u,v): return u[0]*v[0]+5*u[1]*v[1],u[0]*v[1]+u[1]*v[0]
def scale(k,u): return k*u[0],k*u[1]
def cos(k):
    r=min(k%5,(-k)%5)
    return [(1,0),(F(-1,4),F(1,4)),(F(-1,4),F(-1,4))][r]
def power(k):
    v=(0,0)
    for i,x in enumerate([10,18,9]):
        for j,y in enumerate([10,18,9]):
            v=add(v,scale(x*y,cos(k*(i-j))))
    return v
d1,d2=power(1),power(2)
check(d1==(289,126) and d2==(289,-126) and 289**2>5*126**2,'power')
a=(F(709623,896412),-F(4141,896412))
check(709623-896412*lo>0 and (709623-896412*lo)**2>5*4141**2,'lower')
check(709623-896412*hi<0 or (709623-896412*hi)**2<5*4141**2,'upper')
for k,t in enumerate([(1,0),scale(-1,a),add(a,(-F(1,2),0)),
                      add(a,(-F(1,2),0)),scale(-1,a)]):
    check(add(mul(scale(2,d2),cos(k)),mul(d1,cos(2*k)))==
          mul(add(scale(2,d2),d1),t),'frequency combination')
print('PASS: exact two-frequency identity with weights 2 and 1, strict bracket.')

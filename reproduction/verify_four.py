"""Exact verification of both sides of Kharitenko's Example 2.
Python 3 standard library only. Run with witness4.json in this directory.
No numerical optimiser, floating-point comparison or frequency grid is used.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import permutations
import json

def check(ok, name):
    if not ok:
        raise ValueError(name)

def symmetric(A,n):
    check(len(A)==n and all(len(row)==n for row in A), 'dimensions')
    check(all(type(A[i][j]) is int and A[i][j]==A[j][i]
              for i in range(n) for j in range(n)), 'symmetric integers')

def congruence(P,K):
    m,n=len(K),len(K[0])
    B=[[sum(P[i][k]*K[k][j] for k in range(m)) for j in range(n)] for i in range(m)]
    return [[sum(K[k][i]*B[k][j] for k in range(m)) for j in range(n)] for i in range(n)]

def pd(A,lower):
    # Successive Schur complements prove A - lower*I positive definite.
    n=len(A)
    symmetric(A,n)
    B=[[F(A[i][j]-lower*(i==j)) for j in range(n)] for i in range(n)]
    for k in range(n):
        check(B[k][k]>0, 'nonpositive pivot '+str(k))
        for i in range(k+1,n):
            for j in range(k+1,n):
                B[i][j]-=B[i][k]*B[k][j]/B[k][k]

data=json.loads(Path(__file__).with_name('witness4.json').read_text())
P,Q,Rs=data['P'],data['Q'],data['R']
symmetric(P,8)
pd(Q,9000)
orders=list(permutations(range(5)))
reps=[p for p in orders if p[0]<p[-1]]
check(len(Rs)==len(reps)==60,'order count')
for p in orders:
    rank=[p.index(i) for i in range(5)]
    L=[[int(rank[i]>j)-int(rank[4]>j) for j in range(4)] for i in range(4)]
    K=[[L[i%4][j%4] if i//4==j//4 else 0 for j in range(8)] for i in range(8)]
    r=p if p[0]<p[-1] else p[::-1]
    R=Rs[reps.index(r)]
    symmetric(R,8)
    if p!=r:
        rev=[3,2,1,0,7,6,5,4]
        R=[[R[i][j] for j in rev] for i in rev]
    check(all(a>=0 for row in R for a in row),'negative entry')
    A=congruence(P,K)
    pd([[A[i][j]-R[i][j] for j in range(8)] for i in range(8)],9000)
print('PASS: 120 orderings. Every PSD remainder strictly exceeds 9000 I.')

# q = exp(-i omega), D = 10+18q+9q^2, H=2 G1=(22q+12q^2)/D.
# C maps [1,q,...,q^5] to D times [v;(H-1)v], v=[q^3,q^2,q,1].
C=[[0]*6 for i in range(8)]
for i in range(4):
    C[i][3-i:6-i]=[10,18,9]
    C[4+i][3-i:6-i]=[-10,4,3]
A=congruence(P,C)
for k in range(6):
    check(sum(A[i][i+k]+Q[i][i+k] for i in range(6-k))==0,'lag '+str(k))
print('PASS: six zero diagonal sums, Q > 9000 I. FDI margin at least',F(6*9000,37**2))

# Exact arithmetic in Q(sqrt(5)), represented by pairs a+b sqrt(5).
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def scale(c,x): return (c*x[0],c*x[1])
def prod(x,y): return (x[0]*y[0]+5*x[1]*y[1],x[1]*y[0]+x[0]*y[1])
def ratio(x,y):
    return scale(F(1,y[0]**2-5*y[1]**2),prod(x,(y[0],-y[1])))
def negative(x):
    a,b=x
    if b>=0: return a<0 and a*a>5*b*b
    return a<=0 or a*a<5*b*b
def cosine(k):
    return [(1,0),(F(-1,4),F(1,4)),(F(-1,4),F(-1,4)),
            (F(-1,4),F(-1,4)),(F(-1,4),F(1,4))][k%5]
def realpart(m,k):
    # Re(q^k (1-H)) at q=exp(-2 pi i m/5), after multiplying by conjugate(D).
    def cross(U,k):
        z=(0,0)
        for i,a in enumerate(U):
            for j,b in enumerate([10,18,9]):
                z=add(z,scale(a*b,cosine(m*(i-j+k))))
        return z
    return ratio(cross([10,-4,-3],k),cross([10,18,9],0))
def dual(k): return add(scale(5,realpart(1,k)),realpart(2,k))
for k in range(5):
    t=dual(0) if k==0 else add(dual(0),scale(-1,dual(k)))
    check(negative(t),'OZF generator '+str(k))
    a,b=scale(8282,t)
    print('PASS: 8282 times dual value on', '1' if k==0 else '1-q^'+str(k),
          '=',a,'+',b,'sqrt(5) < 0')
print('All exact checks passed.')

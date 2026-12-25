"""Optional floating-point search. Run verify_four.py on any candidate before using it."""
import itertools,json,sys
import numpy as np
import cvxpy as cp
n=int(sys.argv[1]) if len(sys.argv)>1 else 4
P=cp.Variable((2*n,2*n),symmetric=True)
Q=cp.Variable((n+2,n+2),symmetric=True)
C=np.zeros((2*n,n+2))
for i in range(n):
    C[i,n-1-i:n+2-i]=[10,18,9]
    C[n+i,n-1-i:n+2-i]=[-10,4,3]
T=C.T@P@C+Q
cons=[Q >> np.eye(n+2)]
for k in range(n+2):
    cons.append(cp.sum(cp.diag(T,k))==0)
Rs=[]
for perm in itertools.permutations(range(n+1)):
    if perm[0]>perm[-1]: continue
    rank=np.argsort(perm)
    L=np.array([[int(rank[i]>j)-int(rank[n]>j) for j in range(n)] for i in range(n)])
    K=np.kron(np.eye(2),L)
    R=cp.Variable((2*n,2*n),symmetric=True)
    Rs.append(R)
    cons += [R>=0,K.T@P@K-R >> np.eye(2*n)]
prob=cp.Problem(cp.Minimize(cp.trace(P)),cons)
prob.solve(solver='CLARABEL',max_iter=300)
print(prob.status,prob.value,flush=True)
if P.value is None: quit()
def mat(v):
    return np.rint((v.value+v.value.T)/2*10000).astype(int)
p=mat(P)
q=mat(Q)
for k in range(n+2):
    q[0,k]-=int(np.trace(C.T@p@C+q,offset=k))
    q[k,0]=q[0,k]
data=dict(P=p.tolist(),Q=q.tolist(),R=[np.maximum(0,mat(r)).tolist() for r in Rs])
with open('witness%d.json'%n,'w') as f: json.dump(data,f)
print(p,q,sep='\n')

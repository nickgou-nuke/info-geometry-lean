import sympy as s
from itertools import product, permutations
from math import exp, pi, cos, sin, hypot
# A loop of two roots of lambda^2-z: lifted sheets interchange fully.
steps=96
roots=[((cos(pi*k/steps),sin(pi*k/steps)),(-cos(pi*k/steps),-sin(pi*k/steps))) for k in range(steps+1)]
assert all(hypot(a[0]-b[0],a[1]-b[1])>1.99 for a,b in roots)
for k,(a,b) in enumerate(roots):
    x,y=a
    assert abs(x*x-y*y-cos(2*pi*k/steps))<1e-12
    assert abs(2*x*y-sin(2*pi*k/steps))<1e-12
assert hypot(roots[-1][0][0]-roots[0][1][0],roots[-1][0][1]-roots[0][1][1])<1e-12
# Braid relation and exponent character in graded real matrices.
I=s.eye(3); A=I.copy(); B=I.copy(); A.row_swap(0,1); B.row_swap(1,2)
assert A*B*A==B*A*B
for word in product([(0,1),(0,-1),(1,1),(1,-1)],repeat=5):
    U=I
    for i,k in word:U*=([A,B][i]**k)
    assert U.det()==s.Integer(-1)**sum(k for _,k in word)
# Drazin-Peirce jet covariance under a nontrivial permutation of coordinates.
Q=s.diag(1,1,1,0,0); N=s.zeros(5); N[0,1]=N[1,2]=1
Gamma=s.diag(1,-1,1,1,-1); a=s.zeros(5); b=s.zeros(5); a[3,0]=1; b[2,3]=1
U=s.eye(5); U.row_swap(0,2); inv=U.inv()
ad=lambda X:U*X*inv
jet=lambda Q,G,a,b,N,j:G*Q*(a*b-b*a)*Q*N**j*Q
for j in range(5):
    W=jet(Q,Gamma,a,b,N,j)
    assert jet(ad(Q),ad(Gamma),ad(a),ad(b),ad(N),j)==ad(W)
    if j>=3:assert W==s.zeros(5)
# Reflection invariance under transported labels and odd suppression trap.
T=s.Matrix([[0,1],[1,0]]); v=s.Matrix([1,-1]); P=(s.eye(2)+T)/2
assert (v.T*T*v)[0]==-2
assert P*v==s.zeros(2,1)
assert (P.T*T*P).is_positive_semidefinite
assert (-s.eye(2)).det()==1 and -s.eye(2)!=s.eye(2)
# Real line parallel transport composition and gauge.
A=lambda t:t*t+t
K=lambda x,y:exp(A(x)-A(y))
assert abs(K(1,2)*K(0,1)-K(0,2))<1e-12
print('PASS: 96-step two-sheet root exchange; 1024 Artin words; exact Peirce jets; reflection positivity obstruction; line transport.')

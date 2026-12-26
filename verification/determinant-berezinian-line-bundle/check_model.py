from fractions import Fraction as F
import math
from itertools import product
import sympy as s
t,a,b,c=s.symbols('t a b c')
C=s.Matrix([[t,0,0],[0,t,0],[1,0,t]])
G=s.diag(a,b,c)
assert C.det()==t**3
assert s.expand((C.T*G*C).det()-t**6*G.det())==0
assert C.subs(t,0).rank()==1
assert C.det().subs(t,2)!=0
N=s.Matrix([[0,1,0],[0,0,1],[0,0,0]])
W=s.Matrix([[0,0,0],[0,0,0],[t,0,1]])
assert W*N==s.Matrix([[0,0,0],[0,0,0],[0,t,0]])
assert W*N**2==s.Matrix([[0,0,0],[0,0,0],[0,0,t]])
assert W*N**3==s.zeros(3)
P=s.diag(1,1,0)
A=s.Matrix([[0,0,1],[0,0,0],[-1,0,0]])
B=s.Matrix([[0,0,0],[0,0,1],[0,-1,0]])
comm=lambda X,Y:X*Y-Y*X
Fcurv=P*comm(comm(A,P),comm(B,P))*P
assert Fcurv==comm(P*A*P,P*B*P)-P*comm(A,B)*P
assert s.trace(P*comm(A,P))==0
# Artin permutation witness; determinant is (-1)^writhe.
I=s.eye(3); U=I.copy(); U.row_swap(0,1); V=I.copy(); V.row_swap(1,2)
assert U*V*U==V*U*V
for word in product([(0,1),(0,-1),(1,1),(1,-1)],repeat=4):
    R=I
    for i,k in word:R=R*([U,V][i]**k)
    assert R.det()==s.Integer(-1)**sum(k for _,k in word)
# finite Jaynes KL identity and free entropy sign
E=[0.,1.,3.]; Z=sum(math.exp(-e) for e in E); q=[math.exp(-e)/Z for e in E]
p=[0.2,0.3,0.5]
entropy=lambda x:-sum(v*math.log(v) for v in x)
expect=lambda x:sum(v*e for v,e in zip(x,E))
D=sum(v*math.log(v/u) for v,u in zip(p,q))
assert abs(D-(math.log(Z)+expect(p)-entropy(p)))<1e-12
assert D>=0
assert abs(entropy(q)-(math.log(Z)+expect(q)))<1e-12
print('PASS: symbolic rank wall, Gram determinant, nilpotent powers, Peirce identity; 256 signed Artin words; Jaynes normalization.')

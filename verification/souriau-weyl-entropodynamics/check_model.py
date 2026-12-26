from fractions import Fraction as F
import math
def split(p,k,X):
    n=len(p); s=sum(p[i]*k[i] for i in range(n))
    w=[[p[i] if p[i]==p[j] else (p[i]-p[j])/(k[j]-k[i])
        for j in range(n)] for i in range(n)]
    # For exact rational abstract scores below, choose positive off-block weights;
    # all orbit/centralizer cross terms vanish independently of these values.
    g=lambda A,B:sum(A[i][j]*B[i][j]/w[i][j] for i in range(n) for j in range(n))
    R=[[p[i]*(k[i]-s) if i==j else 0 for j in range(n)] for i in range(n)]
    C=[[X[i][j] if p[i]==p[j] else 0 for j in range(n)] for i in range(n)]
    O=[[X[i][j]-C[i][j] for j in range(n)] for i in range(n)]
    c=g(X,R)/g(R,R) if g(R,R) else 0
    d=[[c*r for r in row] for row in R]
    iso=[[C[i][j]-d[i][j] for j in range(n)] for i in range(n)]
    ent=lambda M:sum(M[i][i]*k[i] for i in range(n))
    return R,O,iso,d,g,ent
p=[F(1,4),F(1,4),F(1,2)]
k=[F(2),F(2),F(1)]
X=[[F(2),F(3),F(4)],[F(3),F(-1),F(2)],[F(4),F(2),F(-1)]]
R,O,I,D,g,e=split(p,k,X)
assert g(O,I)==g(O,D)==g(I,D)==0
assert e(O)==e(I)==0 and e(D)==e(X)
assert g(R,R)==e(R)>0
assert all(sum(A[i][i] for i in range(3))==0 for A in [R,O,I,D])
assert all(O[i][j]+I[i][j]+D[i][j]==X[i][j] for i in range(3) for j in range(3))
R,O,I,D,g,e=split([F(1,3)]*3,[F(2)]*3,X)
assert all(x==0 for row in R+D for x in row)
assert all(I[i][j]==X[i][j] for i in range(3) for j in range(3))
p=[.2,.3,.5]; k=[-math.log(t) for t in p]
R,O,I,D,g,e=split(p,k,X)
assert abs(e(I))<1e-12 and abs(g(I,D))<1e-12
assert abs(e(R)-g(R,R))<1e-12
# Normalization and graded frame character are different maps.
raw=[F(2),F(4),F(6)];c=F(5)
assert [c*x/sum(c*y for y in raw) for x in raw]==[x/sum(raw) for x in raw]
for r in range(8):
    a,b=(r+1)//2,r//2
    for z in [F(-1),F(1)]:
        assert (z*c)**a/(z*c)**b==z**r*c**(r%2)
# Finite Gibbs cooling derivative, numerical check of the variance sign.
C=[.3,1.0,2.1]
def probs(t):
    q=[math.exp(-(1+t)*a) for a in C];return [x/sum(q) for x in q]
def entropy(t):return -sum(x*math.log(x) for x in probs(t))
q=probs(0); m=sum(x*y for x,y in zip(q,C));variance=sum(x*(y-m)**2 for x,y in zip(q,C))
assert abs((entropy(1e-5)-entropy(-1e-5))/(2e-5)+variance)<1e-9
print("Exact rational three-way, scalar gauge, Weyl–Pin checks and numerical log/entropy derivative checks passed.")

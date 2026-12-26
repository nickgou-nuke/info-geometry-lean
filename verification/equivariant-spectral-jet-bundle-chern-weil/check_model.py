from fractions import Fraction as F
def mat(rows): return tuple(tuple(F(x) for x in row) for row in rows)
def eye(n): return mat([[int(i==j) for j in range(n)] for i in range(n)])
def e(i,j,n=5): return mat([[int(a==i and b==j) for b in range(n)] for a in range(n)])
def mul(a,b): return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)
def add(a,b): return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(c,a): return tuple(tuple(c*x for x in row) for row in a)
def sub(a,b): return add(a,scale(-1,b))
def tr(a): return sum(a[i][i] for i in range(len(a)))
def comm(a,b): return sub(mul(a,b),mul(b,a))
def rank(a):
    rows=[list(r) for r in a]; k=0
    for j in range(len(rows[0])):
        i=next((i for i in range(k,len(rows)) if rows[i][j]),None)
        if i is None: continue
        rows[k],rows[i]=rows[i],rows[k]
        d=rows[k][j]; rows[k]=[x/d for x in rows[k]]
        for i in range(k+1,len(rows)):
            d=rows[i][j]; rows[i]=[x-d*y for x,y in zip(rows[i],rows[k])]
        k+=1
        if k==len(rows): break
    return k
N=add(e(0,1),e(1,2))
zero=scale(0,N)
for t in [F(-2),F(-1,13),F(0),F(1,1000),F(4)]:
    w=add(scale(t,e(2,0)),e(2,2))
    w1=mul(w,N); w2=mul(w1,N)
    assert w1==scale(t,e(2,1)) and w2==scale(t,e(2,2))
    assert mul(w2,N)==zero
    r=rank([sum(z,()) for z in [w,w1,w2]])
    assert r==(1 if t==0 else 3) and r%2==1
    # projector on the row-2 feature coordinates; constant on strata
    P=e(2,2) if t==0 else add(add(e(0,0),e(1,1)),e(2,2))
    assert mul(P,P)==P and tr(P)==r
    assert mul(mul(P,comm(zero,zero)),P)==zero
# Algebraic Bianchi test on noncommuting tangent matrices.
P=add(e(0,0),e(1,1))
a=comm(e(0,2),P); b=comm(e(2,1),P); c=comm(add(e(3,0),e(1,3)),P)
ab=e(0,4);bc=e(1,0);ca=e(4,3)
def jet(d,a,b,ap,bp):
    return add(add(mul(mul(d,comm(a,b)),P),mul(mul(P,add(comm(ap,b),comm(a,bp))),P)),mul(mul(P,comm(a,b)),d))
z=add(add(jet(a,b,c,ab,ca),jet(b,c,a,bc,ab)),jet(c,a,b,ca,bc))
assert mul(mul(P,z),P)==zero and tr(z)==0
# exact degenerate-density block split: off-block and centralizer disjoint
p=[F(1,4),F(1,4),F(1,2)]
X=mat([[1,2,3],[2,-1,4],[3,4,0]])
h=mat([[X[i][j] if p[i]==p[j] else 0 for j in range(3)] for i in range(3)])
g=mat([[X[i][j]/(p[j]-p[i]) if p[i]!=p[j] else 0 for j in range(3)] for i in range(3)])
d=mat([[p[i] if i==j else 0 for j in range(3)] for i in range(3)])
v=comm(g,d)
assert add(v,h)==X
assert all(g[i][j]==-g[j][i] for i in range(3) for j in range(3))
assert all(v[i][j]*h[i][j]==0 for i in range(3) for j in range(3))
assert comm(d,h)==scale(0,h)
print("Exact rational rank-wall, curvature/Bianchi and degenerate-density split checks passed.")

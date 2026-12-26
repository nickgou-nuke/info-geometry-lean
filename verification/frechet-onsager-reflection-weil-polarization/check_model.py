from sympy import Matrix, eye, zeros
# A positive metric whose reflection is not isometric
G=Matrix([[2,1],[1,2]])
T=Matrix.diag(1,-1)
P=(eye(2)+T)/2
Q=(eye(2)-T)/2
R=G*T
W=(R+R.T)/2
A=(R-R.T)/2
assert G.det()==3 and G[0,0]>0
assert W==P.T*G*P-Q.T*G*Q==Matrix.diag(2,-2)
assert A==Q.T*G*P-P.T*G*Q==Matrix([[0,-1],[1,0]])
assert T.T*R*T==R.T
assert T.T*W*T==W and T.T*A*T==-A
assert W[1,1]<0
# Rank deficient synthesis. Raw Gram null vector (1,-1) is not
# a radical vector of the symmetric reflection-twisted form.
S=Matrix([[1,1]])
G=S.T*S
W=(G*T+T.T*G)/2
x=Matrix([1,-1])
assert S*x==zeros(1,1) and W*x!=zeros(2,1)
assert W.nullspace()==[] and (x.T*W*x)[0]==0
# Nonorthogonal involution as well
T=Matrix([[1,2],[0,-1]])
G=Matrix([[3,1],[1,2]])
assert T*T==eye(2)
P=(eye(2)+T)/2; Q=(eye(2)-T)/2
R=G*T; W=(R+R.T)/2; A=(R-R.T)/2
assert W==P.T*G*P-Q.T*G*Q
assert A==Q.T*G*P-P.T*G*Q
assert T.T*W*T==W and T.T*A*T==-A
print("PASS: exact signed polarization, skew response, Casimir parity, rank-deficient radical and nonorthogonal involution")

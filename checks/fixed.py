"""An inertial first-variation check of the fixed-list theorem.

The reference gaps turn with unit angular speed. Differentiate forces on this
orbit, then use the product rule in time. No rotating-frame residual variables.
"""
import sympy as s
from math import comb
if not __debug__: raise RuntimeError("Enable assertions")
def test(x,m):
    x=s.Matrix(x);m=s.Matrix(m)
    N=len(m);n=N-1
    x=x-s.ones(N,1)*((m.T*x)[0]/sum(m))
    M=s.zeros(N)
    for i in range(N):
        for j in range(N):
            if i!=j:
                M[i,j]=-m[j]/abs(x[j]-x[i])**3
                M[i,i]-=M[i,j]
    assert M*x==x
    # Inertial acceleration differential at the rotating orbit has
    # matrix (3 ee^T-I) tensor M with e=(cos t,sin t).
    T=[s.diag(2,-1),s.Matrix([[0,3],[3,0]]),s.diag(-6,6)]
    L=[s.kronecker_product(A,M) for A in T]
    Y=[s.eye(4*N)[:2*N,:],s.eye(4*N)[2*N:,:]]
    for k in range(3):
        Y.append(sum((comb(k,i)*L[i]*Y[k-i] for i in range(k+1)),s.zeros(2*N,4*N)))
    e=[(1,0),(0,1),(-1,0),(0,-1),(1,0)]
    def row(j,k):
        return (x[j]-x[0])*sum((comb(k,i)*e[i][a]*(Y[k-i][a*N+j,:]-Y[k-i][a*N,:])
              for i in range(k+1) for a in range(2)),s.zeros(1,4*N))
    def rank(omit):
        rows=[row(j,k) for k in range(1,5) for j in range(1,N) if k<3 or j!=omit]
        return s.Matrix.vstack(*rows).rank()
    ranks=[rank(i) for i in range(1,N)]
    assert ranks[-1]==4*N-6
    print("Fixed star, N =",N,"ranks by omitted endpoint",ranks,"expected last",4*N-6)
    return ranks
for r in [1,8]:
    assert test([-1,0,1],[s.Rational(4*j,r+4) for j in [r,1,r]])[0]<6
test([0,1,3],[s.Rational(k,2665) for k in [10008,492,56412]])
test(list(range(6)),[s.Rational(k,10386142) for k in [11808900,17269092,19785015,19785015,17269092,11808900]])

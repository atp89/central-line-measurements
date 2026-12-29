import itertools as it
import math
import sympy as sp

N=6
I=range(N)
K=range(5)
pairs=list(it.combinations(I,2))
m=[sp.Rational(t,10386142) for t in (11808900,17269092,19785015,19785015,17269092,11808900)]
def check(ok):
    if not ok: raise ArithmeticError('certificate failed')
def derive():
    # Coordinates at t=0. Translation in either position or velocity is immaterial.
    x=[sp.Rational(2*i-5,2) for i in I]
    z=sp.symbols("z0:5")
    v=[sum(z[:i]) for i in I]
    def force(i,j):return m[j]/abs(x[j]-x[i])**3
    ax=[sum(force(i,j)*(x[j]-x[i]) for j in I if i!=j) for i in I]
    check(ax==[-a for a in x] and sum(a*b for a,b in zip(m,x))==0)
    # Differentiate the vector force using (|dq|^2)^(-3/2).
    # At zero the squared length has zero first derivative and second
    # derivative 2*(d*da + dv^2). Each scalar kernel thus has second
    # derivative -3*(d*da + dv^2)/abs(d)^5. No orbit solver is used.
    jerk=[];snap=[]
    for i in I:
        jy=sx=0
        for j in I:
            if i==j: continue
            d=x[j]-x[i]; da=ax[j]-ax[i]; dv=v[j]-v[i]
            jy+=force(i,j)*dv
            sx+=force(i,j)*(da-3*d*(d*da+dv**2)/d**2)
        jerk.append(jy);snap.append(sx)
    eq={}
    for i,j in pairs:
        d=x[j]-x[i]; da=ax[j]-ax[i]; dv=v[j]-v[i]
        h2=d*da+dv**2
        h4=d*(snap[j]-snap[i])+4*dv*(jerk[j]-jerk[i])+3*da**2
        for k,g in [(2,h2),(4,h4)]:
            # Work with the raw derivative polynomial, including the constant.
            p=sp.Poly(g,*z,domain=sp.QQ)
            check(set(map(sum,p.monoms()))=={0,2} and p.eval(dict.fromkeys(z,1))==0)
            a=sp.hessian(p.as_expr(),z)
            check(sp.expand((sp.Matrix(z).T*a*sp.Matrix(z))[0]/2+p.TC()-g)==0)
            den=math.lcm(*[int(sp.denom(t)) for t in list(a)+[2*p.TC()]])
            eq[f'{k}{i}{j}']=(tuple(tuple(int(den*a[b,c]) for c in K) for b in K),int(2*den*p.TC()))
    return eq

def divexact(x,y):
    a,b=divmod(x,y);check(b==0);return a

def elim(a,need_inverse):
    # Fraction-free Gauss-Jordan on [A | I]. Return T, d with T A = d I.
    b=[list(row)+([int(i==j) for j in K] if need_inverse else []) for i,row in enumerate(a)]
    old=1
    for j in K:
        pivot=next((k for k in range(j,5) if b[k][j]),None)
        if pivot is None: return None
        b[pivot],b[j]=b[j],b[pivot]
        p=b[j][j]
        for k in (K if need_inverse else range(j+1,5)):
            if j==k:continue
            u=b[k][j]
            b[k]=[divexact(p*t-u*r,old) for t,r in zip(b[k],b[j])]
        old=p
    if not need_inverse:return True
    t=[row[5:] for row in b]
    for i in K:
        for j in K:
            check(sum(t[i][k]*a[k][j] for k in K)==(old if i==j else 0))
    return t,abs(old)


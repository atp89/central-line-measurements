"""An inertial Taylor calculation, with no centrality substitutions in the jets."""
import sympy as s
import itertools
if not __debug__: raise RuntimeError("Enable assertions")
r,p,z,u,v,t,l=s.symbols('r p z u v t l')
def zero(f):
    a=s.cancel(f)
    assert not a.has(s.Float)
    if a!=0: raise ValueError(s.factor(a))
def jets(x,m,y):
    # jets of r/|r|^3 via (|r|^2)^(-3/2), using signed distances and order.
    x=list(map(s.sympify,x)); y=list(map(s.sympify,y))
    N=range(len(x))
    def inv(i,j):return (1 if i<j else -1)/(x[j]-x[i])**3
    a=[s.cancel(sum(m[j]*inv(i,j)*(x[j]-x[i]) for j in N if i!=j)) for i in N]
    jrk=[sum(m[j]*inv(i,j)*(y[j]-y[i]) for j in N if i!=j) for i in N]
    snap=[]
    for i in N:
        term=0
        for j in N:
            if i==j:continue
            d=x[j]-x[i]
            dd=a[j]-a[i]
            term+=m[j]*inv(i,j)*(dd-3*(d*dd+(y[j]-y[i])**2)/d)
        snap.append(term)
    def Q(i,j):
        d=x[j]-x[i]
        h=d*(snap[j]-snap[i])+4*(y[j]-y[i])*(jrk[j]-jrk[i])+3*(a[j]-a[i])**2
        return 1-h/d**2
    return a,Q

def check4():
    def interior(expr):
        g=s.Poly(expr,r)
        assert not g.is_zero
        while g.eval(0)==0:g=g.exquo(s.Poly(r,r))
        while g.eval(1)==0:g=g.exquo(s.Poly(r-1,r))
        return g.count_roots(0,1)
    b=1+r;L=2+r
    for d,poly in [(1,2*r**8+6*r**7-14*r**6-77*r**5-96*r**4-15*r**3+36*r**2+13*r+2),
                   (b,3*r**8+29*r**7+114*r**6+220*r**5+204*r**4+70*r**3-r**2-3*r-2)]:
        h=L-d
        rho=s.cancel(L**3*(3*L-4*h)/h**4)
        f=s.cancel(L/(2*(1+b**-2+rho/L**2)));e=s.cancel(rho*f)
        K=s.cancel(2*(2-2*(e/L**3+f/h**3))/L)
        x=[0,1,b,L];y=[0,u*d,t-v*d,t] if d==1 else [0,t-v*d,u*d,t]
        a,Q=jets(x,[e,f,f,e],y)
        zero(a[0]-L/2);zero(a[3]+a[0]);zero(a[1]+a[2])
        rem=s.cancel((a[1]-r/2)/poly)
        assert not interior(s.fraction(rem)[0])
        assert not interior(s.fraction(rem)[1])
        assert s.Poly(poly,r).count_roots(0,1)==1 and poly.subs(r,0)*poly.subs(r,1)<0
        assert interior(s.fraction(K)[0])==0 and not interior(s.fraction(K)[1]) and K.subs(r,s.Rational(1,2))>0
        # The constant term of Q must be computed with true accelerations.
        # All comparisons are in Q[r]/(poly), and all denominators are units.
        q=Q(0,3)
        for i,j in itertools.product([-1,1],repeat=2):
            target=1+K*(i*t-L) if i==j else -6*f*d**2*(1+b**-4)/L
            diff=s.together(q.subs({u:i,v:j})-target)
            n,den=s.fraction(diff)
            assert s.gcd(den,poly,r).as_poly(r).degree()==0
            assert s.rem(n,poly,r)==0
        print("Arms",d,"isolated root",s.polys.polytools.intervals(poly,eps=s.Rational(1,10**9),inf=0,sup=1),"all four signs passed",flush=True)

def check3():
    m=4*(1-l)
    a,Q=jets([-1,0,1],[m,l,m],[0,p+z,2*p])
    for h,k in zip(a,[1,0,-1]):zero(h-k)
    for i,j,g,h in [(0,1,14*l-12,32-31*l),(1,2,12-14*l,32-31*l),(0,2,0,-3*l)]:
        zero(Q(i,j)-p**2-g*p*z-h*z**2)
    L=1+r
    B=s.Symbol("B")
    A,C=s.symbols("A C")
    x=[0,1,L]
    a,Q=jets(x,[A,B,C],[0,p,p*L+r*z])
    sol=s.solve([a[0]-a[1]-1,a[1]-a[2]-r],[A,C],dict=True)[0]
    S=(A+C)/L**3
    q=Q(0,2)
    # First remove the pure constant. Only this part uses centrality.
    c=q.subs({p:0,z:0})
    zero(c.subs(sol))
    h=r/L*(2-S-B/r**3)
    k=r**2/L**2*(S+B*(r-3)/r**4)
    for i,j in [(0,1),(1,0),(1,1)]:
        zero(s.cancel((q-c).subs({p:i,z:j})-i*i-2*h*i*j-k*j*j).subs(sol))
    B0=r**2*(1+3*r+3*r**2)/(r**4+2*r**3+r**2+2*r+1)
    zero(sol[A].subs(B,B0))
    left=r**4*L/(r**4+2*r+3)
    right=r**2*L/(3*r**4+2*r**3+1)
    zero(r**3*left.subs(r,1/r)-right)
    zero(k.subs(sol).subs(B,left))
    zero(h.subs(sol).subs(B,left)-r/L*(2*r**4+r+3)/(r**4+2*r+3))
    assert s.factor(k.subs(sol).diff(B))!=0
    zero((1-2*h+k).subs(sol).subs(B,right))
    print("Symmetric rows, arbitrary-gap chord, cuts and reflection passed",flush=True)
check3()
check4()

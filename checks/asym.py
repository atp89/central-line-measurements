if not __debug__: raise RuntimeError("Enable assertions")
"""Newtonian triples, arbitrary gap ratio. Independent direct force reconstruction
and check of positivity charts in ZZ[u,t]. The script variable t denotes v in the manuscript."""
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ
from itertools import combinations
import csv
R,u,t=ring('u,t',ZZ)
one=R.one
r=1+u; L=1+r
a=L**2-r**2;b=L**2-1;F=L**4-a*b;P=L**2+a*r;W=r**2*L**2+a
den=F*W*(1+t)
A=P*L**2*W*t; B=P*r**2*F; C=r**3*den-B+r**2*b*(A.exquo(L**2))
assert A+B-C.exquo(r**2)+C.exquo(L**2)==den
assert B+C-r**2*b*A.exquo(L**2)==r**3*den
for p in [A,B,C,den]:assert min(p.values())>0
assert all(p.subs(u,0) for p in (A,B,C,den))
m=[A,B,C];x=[R.zero,one,L];w=[R.zero,R.zero,r]
V=den*r**2*L**6
def q(i,j,p,z):
    y=[p*s+z*a for s,a in zip(x,w)]
    def slope(a,b):return ((y[b]-y[a])*L).exquo(x[b]-x[a])
    e=slope(i,j)
    def f(j):
        total=R.zero
        for k in range(3):
            if k==j:continue
            v=slope(j,k)
            total+=(1 if k>j else -1)*(r**2*L**4*m[k]*(3*v*v-4*e*v)).exquo((x[j]-x[k])**2)
        return total
    return (f(j)-f(i)).exquo(x[j]-x[i])
M=[]
for i,j in [(0,1),(1,2),(0,2)]:
    assert q(i,j,1,0)==V
    k=q(i,j,0,1);h=(q(i,j,1,1)-V-k).exquo(2*one)
    assert q(i,j,-2,7)==4*V-28*h+49*k
    M.append((h,k))

# E(t,u) at t=N/D with positive denominator, cleared homogeneously.
def change(p,N,D):
    k=p.degree(t);a=R.zero
    for (i,j),v in p.items():a+=v*u**i*N**j*D**(k-j)
    return a
cert=csv.writer(open('asym_coefficients.csv','w'));cert.writerow(['check','power_u','power_y','coefficient'])
def check(name,v,zero=False,strict=False):
    for (i,j),a in sorted(v.items()):cert.writerow([name,i,j,int(a)])
    print(name,len(v),min(v.values()),'origin',v.get((0,0),0),flush=True)
    assert min(v.values())>0
    if strict:assert v.get((0,0),0)>0
    elif zero:assert v.get((2,0),0)>0
    else:assert v.subs(u,0)
for i,(h,k) in enumerate(M):
    for j,c in enumerate([0*L,L,r]):
        test=L**2*k-2*L*c*h+c*c*V
        if i==2 and j<2:
            if j==0:num=r**4*(1+r)*den-B*(r**4+2*r+3)
            else:num=r**2*(1+r)*den-B*(3*r**4+2*r**3+1)
            fac=test.exquo(num)
            check(f'exception-factor-{j}',fac)
        else:check(f'cut-{i}-{j}',-test if (i,j)==(2,2) else test)
for i,j in combinations(range(3),2):
    H,K=M[i];X=H-M[j][0];Y=K-M[j][1]
    G=V*Y**2-4*H*X*Y+4*K*X**2
    if i+j!=1:check(f'pair-{i}{j}',G,strict=True);continue
    U=change(G,1+t,6*one)
    S=change(G,one,6*(1+t))
    for f in [U,S]:
        axis=f.subs(u,0)
        assert min(axis.values())>0 and axis.get((0,2),0)>0
    assert change(X,1+t,6*one).get((0,0),0)==0
    check('pair-01-high',U,zero=True)
    check('pair-01-low-A',change(S,2*u+t,one),zero=True)
    check('pair-01-low-B',change(S,2*u,1+t),zero=True)
print('All cut tests, pure-fourth comparisons and axes passed.')


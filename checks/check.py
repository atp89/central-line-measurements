"""Recheck the rational definiteness certificates without SciPy, tabulate exceptions,
and cross-check the classifications for completeness. Reproduce the mixed
rank checks separately by running alt.py (instructions in README.md)."""
import csv
from collections import Counter
import itertools,math
from fractions import Fraction
from sympy import Matrix
from forms import derive,check
E=derive()
def flip(t):
    return tuple(sorted(k[0]+str(5-int(k[2]))+str(5-int(k[1])) for k in t))
seen=set()
need=set()
mixed=Counter()
with open('six_summary.csv') as f:
    for row in csv.DictReader(f):
        keys=tuple(row['channels'].split())
        check(keys not in seen)
        seen.add(keys)
        k=int(row['fourth_count'])
        check(k==sum(x.startswith('4') for x in keys))
        if row['test']=='full span':
            check(1<=k<=4 and int(row['rank_mod_p'])==int(row['columns'])==math.comb(2*k,k+1))
        elif row['test']=='no second-order anchor':
            check(k==5);need.add(keys)
        else:check(row['test'] in ['tree signs','singular'])
        mixed[row['test']]+=1
check(seen==set(itertools.combinations(sorted(E),5)))
unresolved=set()
counts=Counter()
with open('pure.csv') as f:
    for row in csv.DictReader(f):
        keys=tuple(row['panel'].split())
        need.remove(keys)
        w=list(map(int,row['weights'].split()))
        if row['certificate']=='unresolved':
            check(not w);unresolved.add(keys)
        else:
            check(len(w)==5 and sum(w)>0)
            B=Matrix(5,5,lambda i,j:sum(Fraction(-E[g][0][i][j]*a,E[g][1]) for g,a in zip(keys,w)))
            check(B.is_symmetric() and all(B[:i,:i].det(method='berkowitz')>0 for i in range(1,6)))
        counts[row['certificate']]+=1
check(not need)
check({flip(t) for t in unresolved}==unresolved)
orbits=sorted({min(t,flip(t)) for t in unresolved})
with open('exceptions.csv','w',newline='') as f:
    out=csv.writer(f);out.writerow(['representative','mirror','orbit_size'])
    for t in orbits:out.writerow([' '.join(t),' '.join(flip(t)),1 if t==flip(t) else 2])
print('All panels',len(seen),dict(mixed))
print('All fourth',dict(counts))
print('Structural tests account for',len(seen)-len(unresolved))
print('Outside structural tests',len(unresolved),'reflection classes',len(orbits))

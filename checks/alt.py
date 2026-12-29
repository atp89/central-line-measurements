"""Diagnostic for the six-body central line. No archived root data are used.
Compile rank.cpp first, then run in this directory. 
"""
import ctypes as C
from collections import Counter,defaultdict
from itertools import combinations as choose, combinations_with_replacement as power
from math import comb
from pathlib import Path
import numpy as np
from sympy import isprime
from forms import derive,elim,check,pairs
import csv
check(__debug__)
P=1000003
check(isprime(P))
dll=C.CDLL(str(Path(__file__).with_name('rank.so').resolve()))
arr=np.ctypeslib.ndpointer(np.int32, flags='C_CONTIGUOUS')
dll.batch.argtypes=[arr,C.c_int,C.c_int,C.c_int,C.c_int,arr,arr,C.c_int]
dll.batch.restype=C.c_int
eq=derive()
second=sorted(k for k in eq if k[0]=='2')
fourth=sorted(k for k in eq if k[0]=='4')
jac={k:tuple(sum(row) for row in a) for k,(a,c) in eq.items()}
def components(edges):
    label=list(range(6))
    for edge in edges:
        i,j=map(int,edge[1:]);s,t=label[i],label[j]
        if s==t:return None
        label=[s if v==t else v for v in label]
    return tuple(tuple(i for i,e in enumerate(label) if e==v) for v in dict.fromkeys(label))
def matrices(partition,k):
    # Vertical translations of each nonreference tree component in increment coordinates.
    R=np.array([[int(i+1 in U)-int(i in U) for i in range(5)] for U in partition[1:]],dtype=object)
    check(R.shape==(k,5))
    cols={mon:t for t,mon in enumerate(power(range(k),k+1))}
    factors=list(power(range(k),k-1))
    T=np.zeros((15,len(factors),len(cols)),np.int32)
    for idx,code in enumerate(fourth):
        B=R@np.asarray(eq[code][0],dtype=object)@R.T
        for i,j in power(range(k),2):
            c=((1 if i==j else 2)*B[i,j])%P
            for b,mon in enumerate(factors):
                T[idx,b,cols[tuple(sorted(mon+(i,j)))]]=c
    return T
def main():
    report=Counter()
    with open('six_summary.csv','w',newline='') as f:
        csvout=csv.writer(f)
        csvout.writerow(['fourth_count','channels','test','rank_mod_p','columns'])
        for k in range(6):
            groups=defaultdict(list)
            for s in choose(second,5-k):
                part=components(s)
                for ids in choose(range(15),k):
                    panels=s+tuple(fourth[i] for i in ids)
                    if not elim([jac[j] for j in panels],False): label='singular'
                    elif k==0: label='tree signs'
                    elif k==5: label='no second-order anchor'
                    else:
                        check(part is not None and len(part)==k+1)
                        groups[part].append((panels,ids))
                        continue
                    report[k,label]+=1
                    csvout.writerow([k,' '.join(panels),label,'',''])
            for part,items in groups.items():
                T=matrices(part,k)
                ids=sorted(set(b for a,b in items))
                query=np.asarray(ids,dtype=np.int32)
                result=np.zeros(len(ids),np.int32)
                check(dll.batch(T,T.shape[1],T.shape[2],k,len(ids),query,result,P)==0)
                table=dict(zip(ids,result))
                for panels,id0 in items:
                    r=table[id0]
                    label='full span' if r==T.shape[2] else 'undecided'
                    report[k,label]+=1
                    csvout.writerow([k,' '.join(panels),label,r,T.shape[2]])
            counts={b:v for (a,b),v in report.items() if a==k}
            print(k,counts,flush=True)
            check(sum(counts.values())==comb(15,k)*comb(15,5-k))
    print('Totals',sum(report.values()),'mixed full span',sum(report[k,'full span'] for k in range(1,5)))
if __name__=='__main__':main()

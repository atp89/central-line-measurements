from pathlib import Path
import sys,csv,collections
if not __debug__: raise RuntimeError('Enable assertions')
P=None
def reflect(key):return ' '.join(sorted('4'+str(5-int(w[2]))+str(5-int(w[1])) for w in key.split()))
A={};f=0
for row in csv.DictReader(open('polynomials.csv')):
    k=row['panel'];r=reflect(k);f+=int(k==r)
    assert r not in A and k not in A
    A[k]=A[r]=int(row['positive']),int(row['negative'])
assert len(A)==130 and f==10
B={a['panel']:(int(a['positive']),int(a['negative'])) for a in csv.DictReader(open(P/'classified.csv' if P else 'trace_counts.csv'))}
assert A==B
assert min(a for a,b in A.values())==2 and sum(2*(a-1) for a,b in A.values())==1560 and min(b for a,b in A.values())>=1
print('All 70 classes and 130 ordered-label panels match the archived counts.')
print('Positive counts',sorted(collections.Counter(a for a,b in A.values()).items()))
print('Negative counts',sorted(collections.Counter(b for a,b in A.values()).items()))
print('Nonrotating launches, with panel multiplicity',sum(2*(a-1) for a,b in A.values()))
print('All have negative value',all(b>=1 for a,b in A.values()))


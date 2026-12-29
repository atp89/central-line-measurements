"""Confirm at least two simple sign crossings per chart without the root counter.
All evaluations use integers, even when the endpoint is a rational number.
"""
import csv
from fractions import Fraction as F
from pathlib import Path
import sys
if not __debug__: raise RuntimeError("Enable assertions")
def evaluate(a,x):
    p,q=x.numerator,x.denominator
    y=0;z=1
    for b in a:
        y=y*p+b*z
        z*=q
    return (y>0)-(y<0)
def brackets(a):
    for k in (1,4,16,64,256):
        out=[];prev=None
        for e in range(-32,160):
            for j in range(k):
                x=(F(2)**e)*F(k+j,k)
                s=evaluate(a,x)
                if not s:continue
                if prev and prev[1]!=s:out.append((prev[0],x))
                if len(out)==2:return out
                prev=x,s
    raise ArithmeticError("Increase rational subdivision range")
base=Path(__file__).resolve().parent
def run():
    data=list(csv.DictReader((base/'expected/polynomials.csv').open()))
    assert len({r['panel'] for r in data})==len(data)==70
    table=base/'expected/brackets.csv'
    if '--create' in sys.argv:
        with table.open('w',newline='') as fp:
            wr=csv.writer(fp);wr.writerow(['panel','a','b','c','d'])
            for row in data:
                a=list(map(int,row['coefficients'].split(',')))
                U,V=brackets(a)
                wr.writerow([row['panel'],*U,*V])
    rows=list(csv.DictReader(table.open()))
    assert len(rows)==len(data)
    for row,r in zip(data,rows):
        assert r['panel']==row['panel']
        a=list(map(int,row['coefficients'].split(',')))
        x,y,v,w=[F(r[k]) for k in 'abcd']
        assert 0<x<y<=v<w
        assert evaluate(a,x)*evaluate(a,y)==evaluate(a,v)*evaluate(a,w)==-1
    print("70 characteristic polynomials, 140 disjoint open intervals in pairs with certified positive crossings")
if __name__=='__main__':run()

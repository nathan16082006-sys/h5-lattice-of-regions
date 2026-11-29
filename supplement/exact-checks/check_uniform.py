#!/usr/bin/env python3
"""Exact arithmetic check of the four witnesses in the manuscript.
The universal quantifier is established symbolically in the manuscript, not by sampling.
No dependencies outside the standard library. Run without -O.
"""
from itertools import product

def require(condition, label):
    if not condition:
        raise ValueError(label)

def dot(a, b):
    return sum(x*y for x,y in zip(a,b))

def canonical(n):
    return n if next(v for v in n if v) > 0 else tuple(-v for v in n)

N = {tuple(int(i==j) for i in range(5)) for j in range(5)} | {(1,*s) for s in product((-1,1), repeat=4)}
A = [(0,0,0,0,1), (-1,1,-1,1,1), (-1,1,1,-1,1), (1,-1,-1,1,1), (1,-1,1,-1,1)]
F = {canonical(a) for a in A}
z = (10,10,30,30,0)
W = {'P':(11,9,31,29,1), 'Q':(9,11,29,31,1), 'U':(9,11,31,29,-1), 'V':(11,9,29,31,-1)}
expected = {'P':(1,-3,1,1,5), 'Q':(1,5,1,1,-3), 'U':(-1,-1,3,-5,-1), 'V':(-1,-1,-5,3,-1)}
require(len(N)==21 and len(F)==5 and F<=N, 'arrangement or distinguished forms')
require({n for n in N if dot(n,z)==0}==F, 'hyperplanes through z')
require(min(abs(dot(n,z)) for n in N-F)==10, 'margin')
for k,w in W.items():
    require(sum(abs(a-b) for a,b in zip(w,z))==5, 'perturbation')
    require(all(dot(n,w)*dot(n,z)>0 for n in N-F), 'off-F signs')
    vals=tuple(dot(a,w) for a in A)
    require(vals==expected[k], 'table')
    require(all(dot(n,w)!=0 for n in N), 'generic witness')
    print(k,w,vals)
# For any 0 < b1 <= ... <= b5, express alpha_i in the nonnegative
# gaps (b1,b2-b1,...,b5-b4). Each row has positive first coefficient.
for a in A:
    suffix=tuple(sum(a[i:]) for i in range(5))
    require(suffix[0]>0 and min(suffix)>=0, 'base positivity')
    print('base gap coefficients:',suffix)
S={k:{i for i,v in enumerate(expected[k]) if v<0} for k in W}
lo=S['P']|S['Q']; hi=S['U']&S['V']
require(lo<=S['U'] and lo<=S['V'], 'upper bounds')
require({1,4}<=lo and not ({2,3}&hi), 'forced signs')
require(tuple(A[1][i]+A[4][i] for i in range(5))==tuple(2*a for a in A[0])==tuple(A[2][i]+A[3][i] for i in range(5)), 'identity')
print('PASS: 21 hyperplanes; 5 distinguished; 16 agreeing signs; all table values; positivity and join obstruction.')

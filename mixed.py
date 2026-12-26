"""Propagate sets of possible rounded scalars through both steps.

Combining coordinates independently can enlarge the attainable set. A
singleton at the end still proves agreement for every allowed choice.
Use a separate rounder based on the nearest of two adjacent grid points.
"""
from fractions import Fraction as Q
from itertools import product
from check import data

def rounded(x,p):
    if not x:
        return Q(0)
    a = abs(x)
    h = Q(2)**(a.numerator.bit_length()-a.denominator.bit_length())
    if h > a:
        h /= 2
    step = h / (1 << (p-1))
    j = a // step
    lo,hi = j*step, (j+1)*step
    chosen = lo if (a-lo, j%2) < (hi-a,(j+1)%2) else hi
    return -chosen if x<0 else chosen

def certify(p):
    def f(x):
        return rounded(x,p)
    def update(acc, left, right):
        poss = set()
        for s,a,b in product(acc,left,right):
            poss.update((f(s + a*b), f(s + f(a*b))))
        return poss
    def ratio(a,b):
        assert min(b)>0
        return {f(x/y) for x,y in product(a,b)}
    def dot(a,b):
        assert len(a)==len(b)==8
        s = {Q(0)}
        for x,y in zip(a,b):
            s = update(s,x,y)
        return s
    def change(x,a,y):
        return [update(v,a,w) for v,w in zip(x,y)]
    A = [[{v} for v in row] for row in data(p)]
    assert all(f(v)==v for row in A for entry in row for v in entry)
    t = 2**p
    R,P = 20*t+64, 100*t*t+640*t
    x,r = [{Q(0)}]*8, [{Q(1)}]*8
    h = r
    rho = dot(r,r)
    for k in range(2):
        q = [dot(row,h) for row in A]
        D = dot(h,q)
        if p==6 and k==1:
            assert max(D)<0
            return
        alpha = ratio(rho,D)
        x = change(x,alpha,h)
        r = change(r,{-a for a in alpha},q)
        new = dot(r,r)
        h = change(r,ratio(new,rho),h)
        rho = new
        assert x == [{512*t*t}]*8
        assert r == [{-R},{1},{R},{-7},{1},{1},{1},{1}]
        assert h == [{P}]*8
        assert rho == {8*P}

if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Assertions required")
    for p in range(6,114):
        certify(p)
    print("All fusion choices enclosed. Negative second curvature at 6, fixed at 7 through 113.")

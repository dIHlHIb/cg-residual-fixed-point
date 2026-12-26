"""Condition numbers, backward errors and the effect of pairwise summation.

Exact rational arithmetic. Eigenvalues come from Newton's method on the exact
characteristic polynomial, started below and above all of its (real) roots.
"""
from fractions import Fraction as F
from math import isqrt
from check import data, nearest

def pairwise(a, b, p):
    s = [nearest(F(x*y),p) for x,y in zip(a,b)]
    while len(s) > 1:
        s = [nearest(s[i]+s[i+1],p) for i in range(0,len(s),2)]
    return s[0]

def ordered(a, b, p):
    s = F(0)
    for x,y in zip(a,b):
        s = nearest(s+nearest(F(x*y),p),p)
    return s

def characteristic(A):
    """Faddeev-LeVerrier, leading coefficient first."""
    n = len(A)
    M = [[F(0)]*n for _ in A]
    c = [F(1)]
    for k in range(1,n+1):
        for i in range(n):
            M[i][i] += c[-1]
        M = [[sum(A[i][l]*M[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(M[i][i] for i in range(n))/k)
    return c

def extreme(c, x):
    x = F(x)
    for _ in range(200):
        f = g = F(0)
        for a in c:
            f, g = f*x+a, g*x+f
        y = F(round((x-f/g)*2**700),2**700)
        if y == x:
            return x
        x = y
    raise ArithmeticError("no convergence")

def root(q):
    return F(isqrt(int(q)*10**60),10**30)

def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    print("  p  condition number  |b-Ax|/|b|  backward error / u")
    for p in (7,24,53):
        t = 2**p
        A = data(p)
        c = characteristic(A)
        low, high = extreme(c,0), extreme(c,6)
        assert high/low > 768*t*t
        X = 512*t*t
        square = sum((1-X*sum(row))**2 for row in A)
        assert square == 2*(20*t+64)**2+104
        back = root(square)/((high*X+1)*root(8))
        assert back*t < F(1,140)
        print(f"{p:3d}  {float(high/low):.2e}          {float(root(square)/root(8)):.2e}    {float(back*t):.5f}")
    b = [F(1)]*8
    for p in range(7,114):
        A = data(p)
        assert ordered(b,[ordered(row,b,p) for row in A],p) == F(1,64*4**p)
        assert pairwise(b,[ordered(row,b,p) for row in A],p) == 0
        assert ordered(b,[pairwise(row,b,p) for row in A],p) == 0
        assert pairwise(b,[pairwise(row,b,p) for row in A],p) == 0
    print("First denominator is zero with pairwise sums for D, for the rows, or for both, at 7 through 113.")

if __name__ == '__main__':
    main()

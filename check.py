"""Independent exact experiment. Run with Python 3.9+ and assertions enabled."""
from fractions import Fraction as F
from functools import reduce
import struct

def nearest(x, p):
    """Round |x| to the closest multiple of its binade spacing, ties to even."""
    if not x:
        return F(0)
    a, b = abs(x.numerator), x.denominator
    k = a.bit_length() - b.bit_length()
    if a << max(-k, 0) < b << max(k, 0):
        k -= 1
    ulp = F(2)**(k - p + 1)
    return round(x / ulp) * ulp

def data(p, swap=True):
    t = 1 << p
    e = F(5*t + 16, 128*t*t)
    d = F(1, 64*t*t)
    A = [[F(0)] * 8 for _ in range(8)]
    for i in range(7):
        w = 2 if i == 0 else 1
        A[i][i] += w
        A[i+1][i+1] += w
        A[i][i+1] = A[i+1][i] = F(-w)
    for i, a in enumerate([e, -e, d], 1):
        A[i][7] = A[7][i] = a
    order = [1,0,2,3,4,5,6,7] if swap else range(8)
    return [[A[i][j] for j in order] for i in order]

def positive(A):
    """Sylvester test by unpivoted rational symmetric elimination."""
    assert list(map(list, zip(*A))) == A
    while A:
        pivot = A[0][0]
        assert pivot > 0
        A = [[v - row[0]*w/pivot for v, w in zip(row[1:], A[0][1:])]
             for row in A[1:]]

def run(p, fl, swap=True, fused=False):
    A = data(p,swap)
    positive(A)
    assert all(fl(v) == v for row in A for v in row)
    # Force even the hardware checks to begin with the intended operand type.
    A = [[fl(v) for v in row] for row in A]
    trace = []
    def op(z):
        v = fl(z)
        if v:
            trace.append(abs(v))
        return v
    def axpy(a,b,c):
        return op(a + (b*c if fused else op(b*c)))
    def dot(a, b):
        return reduce(lambda s, xy: axpy(s,*xy), zip(a,b), fl(0))
    def step(state, boundary=False):
        x,r,h,rho = state
        q = [dot(row,h) for row in A]
        denom = dot(h,q)
        if boundary:
            assert A[0][7]*h[0] == F(1155, 4)
            assert fl(A[0][7]*h[0]) == 288
            assert q == [-7936, 0, -288, F(55, 32), 0, 0, 0, 0]
            assert denom == -55 * 2**26
            return denom
        assert denom > 0 and rho > 0
        alpha = op(rho/denom)
        x1 = [axpy(v,alpha,y) for v,y in zip(x,h)]
        r1 = [axpy(v,-alpha,y) for v,y in zip(r,q)]
        rho1 = dot(r1,r1)
        beta = op(rho1/rho)
        h1 = [axpy(v,beta,y) for v,y in zip(r1,h)]
        return (x1,r1,h1,rho1), (q,denom,alpha,beta)
    b = [fl(1)] * 8
    s0 = ([fl(0)]*8, b, b, dot(b,b))
    s1, a0 = step(s0)
    if p == 6:
        return step(s1, boundary=True)
    s2, a1 = step(s1)
    assert s1 == s2
    t = 1 << p
    P, R = 100*t*t + 640*t, 20*t + 64
    r = ([-R,1] if swap else [1,-R]) + [R,-7,1,1,1,1]
    assert s1 == ([512*t*t]*8, r, [P]*8, 8*P)
    assert a1[-1] == 1
    assert all(F(2)**(-3*p-12) <= v <= F(2)**(3*p+16) for v in trace)
    return s1, a0, a1

def single(v):
    return struct.unpack('f',struct.pack('f',float(v)))[0]

def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable checks")
    for fused in (False, True):
        assert run(6,lambda x: nearest(F(x),6),fused=fused) < 0
    print("At p=6 the second curvature is negative in both modes.")
    for p in range(7, 114):
        def fl(x):
            return nearest(F(x),p)
        res = run(p,fl)
        assert run(p,fl,fused=True)[0] == res[0]
        run(p,fl,swap=False)
        if p in (8,11,24,53,113):
            print(f"p={p:3d}  R={res[0][1][2]}  P={res[0][2][0]}  "
                  f"second alpha={res[2][2]}  fixed")
        if p in (24,53):
            # Secondary check using host floating point. Single rounds through
            # binary64. Equality with the direct rational run is checked here.
            assert res == run(p,single if p == 24 else float)
    print("107 precisions passed for separate and fused steps and path-order separate steps.")
    print("Host checks agree at 24 and 53.")

if __name__ == '__main__':
    main()

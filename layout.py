"""Optional, needs NumPy. The same matrix stored by rows and by columns.

The outcome depends on the installed BLAS, so nothing is asserted.
"""
import numpy as np

def run(real, p, order, steps=8):
    t = 2.0**p
    e, d = (5*t+16)/(128*t*t), 1/(64*t*t)
    A = np.array([[ 3,-2,-1, 0, 0, 0, 0, e],
                  [-2, 2, 0, 0, 0, 0, 0, 0],
                  [-1, 0, 2,-1, 0, 0, 0,-e],
                  [ 0, 0,-1, 2,-1, 0, 0, d],
                  [ 0, 0, 0,-1, 2,-1, 0, 0],
                  [ 0, 0, 0, 0,-1, 2,-1, 0],
                  [ 0, 0, 0, 0, 0,-1, 2,-1],
                  [ e, 0,-e, d, 0, 0,-1, 1]], dtype=real, order=order)
    R, P = 20*t+64, 100*t*t+640*t
    target = [np.array(v,real) for v in ([512*t*t]*8, [-R,1,R,-7,1,1,1,1], [P]*8, 8*P)]
    r = np.ones(8,real)
    x, h, rho = 0*r, r.copy(), r @ r
    frozen = True
    for k in range(steps):
        q = A @ h
        D = h @ q
        if not D > 0:
            return f"denominator {D} in step {k+1}"
        alpha = rho/D
        x, r = x+alpha*h, r-alpha*q
        new = r @ r
        h, rho = r+(new/rho)*h, new
        frozen &= all(np.array_equal(u,v) for u,v in zip((x,r,h,rho),target))
    return "frozen state of the theorem" if frozen else "another trajectory"

print("NumPy", np.__version__)
for real, p in ((np.float32,24),(np.float64,53)):
    for order, name in (("C","by rows"),("F","by columns")):
        print(f"{real.__name__} stored {name}: {run(real,p,order)}")

/* C11 host check, compile with -ffp-contract=off and without fast-math.
   The matrix is given directly in the working order of the theorem. */
#include <assert.h>
#include <float.h>
#include <math.h>
#include <stdio.h>

#ifdef USE_FLOAT
typedef float real;
#define P FLT_MANT_DIG
#define FMA fmaf
#else
typedef double real;
#define P DBL_MANT_DIG
#define FMA fma
#endif

typedef struct {
    real x[8], r[8], h[8], rho;
} state;

static int fused;

static real update(real s, real a, real b) {
    if (fused)
        return FMA(a,b,s);
    volatile real product = a*b;
    return s + product;
}

static real dot(const real *a, const real *b) {
    real s = 0;
    for (int i = 0; i < 8; ++i)
        s = update(s,a[i],b[i]);
    return s;
}

static void step(real A[8][8], state *s) {
    real q[8];
    for (int i = 0; i < 8; ++i)
        q[i] = dot(A[i],s->h);
    real k = dot(s->h,q);
    assert(k > 0 && isfinite(k) && s->rho > 0);
    real alpha = s->rho / k;
    assert(alpha > 0 && isfinite(alpha));
    for (int i = 0; i < 8; ++i) {
        s->x[i] = update(s->x[i],alpha,s->h[i]);
        s->r[i] = update(s->r[i],-alpha,q[i]);
    }
    real old = s->rho;
    s->rho = dot(s->r,s->r);
    real beta = s->rho / old;
    for (int i = 0; i < 8; ++i)
        s->h[i] = update(s->r[i],beta,s->h[i]);
}

int main(void) {
    assert(FLT_RADIX == 2 && (P == 24 || P == 53));
    real t = (real)ldexp(1,P);
    real e = (5*t + 16)/(128*t*t), d = 1/(64*t*t);
    real A[8][8] = {
        {3,-2,-1,0,0,0,0,e},
        {-2,2,0,0,0,0,0,0},
        {-1,0,2,-1,0,0,0,-e},
        {0,0,-1,2,-1,0,0,d},
        {0,0,0,-1,2,-1,0,0},
        {0,0,0,0,-1,2,-1,0},
        {0,0,0,0,0,-1,2,-1},
        {e,0,-e,d,0,0,-1,1}
    };
    for (fused = 0; fused < 2; ++fused) {
        state s = {0};
        for (int i = 0; i < 8; ++i)
            s.r[i] = s.h[i] = 1;
        s.rho = dot(s.r,s.r);
        real R = 20*t+64, H = 100*t*t+640*t;
        real v[8] = {-R,1,R,-7,1,1,1,1};
        for (int k = 0; k < 2; ++k) {
            step(A,&s);
            for (int i = 0; i < 8; ++i) {
                assert(s.r[i] == v[i] && s.x[i] == 512*t*t && s.h[i] == H);
            }
            assert(s.rho == 8*H);
        }
        printf("p=%d fused=%d fixed\n",P,fused);
    }
    return 0;
}

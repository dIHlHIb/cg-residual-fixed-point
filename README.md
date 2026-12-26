# A fixed point of rounded conjugate gradients on an extremely ill-conditioned system

**dIHlHIb** · [Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Verification status](STATUS.md)

For each binary precision of at least seven bits this note gives an exactly representable 8 by 8 symmetric positive definite system on which **unrestarted conjugate gradients (CG), rounded in a fixed left-to-right order, is stuck after one step**. The whole state stays constant from then on, although the stored residual is large and every computed denominator is positive.

**We see no direct practical danger in it.** The condition number is about 3.66e17 at 24 bits and 1.05e35 at 53 bits, the normwise backward error is below the unit roundoff after the first step, and another order of summation destroys the example.

## Prior work and what is left as new

* [Greenbaum (1997)](https://doi.org/10.1137/S0895479895284944) analyzed the gap between true and recursively updated residuals.
* [Simons workshop Problem 2.15](https://arxiv.org/pdf/2602.05394v3#page=18) asks when the updated residuals in CG or steepest descent fall below machine precision, or for examples where they do not.
* [Sinha (2026), Theorem 1](https://arxiv.org/pdf/2609.08066#page=5) already answers this request with a two-cycle of steepest descent on a much milder 2 by 2 system. The CG example in [Proposition 5](https://arxiv.org/pdf/2609.08066#page=22) there stops at a zero first denominator.
* [Washizawa (2010), Theorems 4 and 5](https://arxiv.org/pdf/1301.4749#page=5) argues that loss of trailing digits does not stop the recursive residual of CG. That argument takes each computed residual to be within a relative roundoff of the exact one, which fails here from the first step on, since the exact first step length is half the computed one.

New is only the case of unrestarted CG with positive computed curvature in every step. We found no earlier example of this kind, but priority is not certified.

## The example

Let `p ≥ 7` count binary significand bits including the leading bit. Put `t = 2^p`, `e = (5t + 16)/(128t²)`, `d = 1/(64t²)`. Use the matrix below, start at zero and take the right-hand side to be all ones.

```text
 3 -2 -1  0  0  0  0  e
-2  2  0  0  0  0  0  0
-1  0  2 -1  0  0  0 -e
 0  0 -1  2 -1  0  0  d
 0  0  0 -1  2 -1  0  0
 0  0  0  0 -1  2 -1  0
 0  0  0  0  0 -1  2 -1
 e  0 -e  d  0  0 -1  1
```

Round to nearest, ties to even, with unrestricted exponents. Accumulate each dot product, including each matrix row, from zero in increasing index order. Any individual multiply-add may be fused or split. The CG formulas and the general proof are in the paper.

With `R = 20t + 64` and `P = 100t² + 640t`, every step returns the following state.

| Quantity | Value |
| --- | --- |
| Iterate | Every entry equals 512t² |
| Stored residual | (−R, 1, R, −7, 1, 1, 1, 1) |
| Direction | Every entry equals P |
| Stored squared residual norm | 8P |

In the second step the product 3P rounds upward by 128t, creating a large computed curvature. This makes the step so small that each coordinate rounds back to its previous value. At six bits the rounding goes the other way and the second curvature is negative. Seven is sharp for this construction.

## Reproduction

From this directory run the following command with Python 3.9 or newer. It requires only the standard library and takes a few seconds.

```sh
sh reproduce.sh
```

* [check.py](check.py) builds the path matrix and tests positive definiteness by rational elimination. It simulates two steps at each precision from 7 through 113 and the six-bit boundary, including the product eP = 288.75 and the second curvature there. It also checks the host's double and rounded single computations.
* [mixed.py](mixed.py) uses a second rounding implementation. It propagates sets enclosing all combinations of fused and separate updates at those precisions.
* [limits.py](limits.py) computes the condition numbers and backward errors, and shows that pairwise summation makes the first denominator zero.
* [native.c](native.c) gives an additional C11 check on binary32 and binary64 hardware. To run both versions with a C compiler, use `sh reproduce.sh native`.
* [layout.py](layout.py) is optional and needs NumPy. It runs the same recurrence with library products.
* Run `sh check-lean.sh` with Lean 4.19.0 to check [Fixed.lean](Fixed.lean), the real-number construction and the [extensions](lean/README.md). The distribution of Lean suffices.

## What Lean proves

* `frozen` covers every precision `p ≥ 7`, every number of steps and every choice of fused or separate multiply-adds, which may differ from step to step. After each step the state equals the one in the table, and both divisors are positive.
* `rn_nearest` and `rn_canon` show that the rounding function returns a nearest `p`-bit number and takes the even significand on ties.
* `matrix_values`, `start_values` and `target_values` show that the stored matrix, the start and the final state are exactly the numbers given here.
* `symmetric`, `square_completion` and `positive_definite` cover the matrix. These results in Fixed.lean concern integer coefficients and test vectors. `real_positive_definite` proves positivity on all nonzero real eight-vectors. `real_system` combines this with the exact stored matrix, symmetry, frozen iterates and positive divisors.
* `negative6` proves the negative second curvature at six bits for every choice of fusion, and `true_residual` gives the exact residual of the frozen iterate.
* `residual_size` gives both exact squared residual norms and the lower bounds relative to the initial norm. `backward_certificate` gives the squared estimate using 3‖x‖ for a denominator lower bound and the strict comparison with 1/(140t). `rayleigh` gives the two quotient witnesses and their ratio 768t² in integer coordinates.

The axiom reports use at most `propext`, `Classical.choice` and `Quot.sound`. The spectral and induced-norm interpretations of the certificates, pairwise summation and implementation tests remain outside Lean. Exponents are unbounded. The paper's "Formal proof" paragraph describes Fixed.lean alone, before these extensions.

## Limits

**Conditioning.** The condition number is at least 768t², far beyond the range in which an accurate solution is expected. The residual is large relative to the right-hand side, but the normwise backward error after one step is below 1/(140t), so a stopping test on the backward error can accept the first iterate. The example says nothing about well-conditioned systems and gives no frequency estimate.

**Order of summation.** Add only the terms of the first curvature in balanced pairs, and leave the rest unchanged. The first four terms give `(e + 0) + (−e + d)`. The spacing at e is `1/(16t²)`, four times d, so d is lost, the sum is zero and the first division is undefined. The same happens if the matrix rows are added in balanced pairs.

**Library calls.** Native float32 and float64 results depend on the matrix layout. In one test with NumPy 2.0.2 and the Accelerate BLAS on an arm64 processor, the matrix stored by columns gave the frozen state in both formats. The same matrix stored by rows gave a zero denominator in the first step. Other installations may differ.

**Scope.** No stopping test, restart, preconditioner or residual replacement is part of the theorem. The model excludes overflow and underflow. For example, the 11-bit simulation is not a binary16 run, since the iterate entry 2³¹ exceeds the binary16 range.

## Authorship and review

Proofs, programs and text were produced with heavy use of AI systems. For the original version, two further AI reviews, by sessions that did not write the work, re-derived the proof on paper and compared the Lean statement with the paper. The added real proofs, estimates and documentation used AI assistance. An independent AI reader compared the added Lean statements with the text. **No human expert or journal has reviewed this work.**

Code is under MIT. Text is under CC BY 4.0. See [LICENSE](LICENSE).

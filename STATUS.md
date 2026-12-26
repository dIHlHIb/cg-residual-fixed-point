# Verification status

## Mathematical coverage

The paper gives a hand proof for every integer precision p ≥ 7, all iteration counts and every per-operation choice of fusion in the stated order. It proves positive definiteness over the reals and negative second curvature for this formula at p = 6. The hand proof, the Lean proof and the executable checks are distinct evidence.

Python checks cover p = 6 through 113. The C test covers p = 24 and 53 with separate operations and with explicit fused operations. Finite checks by themselves do not establish the general theorem.

## Lean 4.19.0

[Fixed.lean](Fixed.lean) builds with `lean Fixed.lean`. It imports only Std and contains no sorry, no native_decide and no axiom of its own. The axiom reports list only propext, Classical.choice and Quot.sound.

* **Proven for every p ≥ 7.** `frozen` gives the state after every step and positive divisors, for every choice of fused or separate multiply-adds, also changing from step to step. The order of operations is that of the paper.
* **Definitions checked in Lean.** `rn_nearest` and `rn_canon` characterize the rounding as nearest, ties to even. `matrix_values`, `start_values` and `target_values` give the exact stored numbers.
* **Matrix.** `symmetric`, `square_completion`, and `positive_definite` for integer vectors. The step to real vectors uses that the completed square is a polynomial identity and is made on paper.
* **Also proven.** `negative6` for the second curvature at p = 6 with every choice of fusion, `true_residual` for the exact b - Ax, and direct kernel evaluation at p = 7, 24 and 53.
* **Only on paper or by program.** The bounds on the condition number, the residual norm and the backward error, the effect of pairwise summation, and the relation of unbounded exponents to a real floating-point format.
* **Mutation tests.** The build fails after R = 20t + 64 is replaced by 20t + 96 in the final state, and the kernel then finds the statement false at p = 7, 24 and 53. It also fails after p ≥ 7 is weakened to p ≥ 6 in `frozen`, a statement that `negative6` refutes.

## Review

Proofs, programs and text were produced with heavy use of AI systems. One AI review re-derived the paper proof and found a factor of two in an intermediate number of the six-bit case, now corrected. A second AI review recomputed that number, compared the Lean definitions and statements with the paper, rebuilt the file from a clean copy and ran the mutations above. Neither reviewer wrote the original work. The second one also merged the texts and added [limits.py](limits.py) and [layout.py](layout.py), which no further session has reviewed. No human expert or journal has reviewed it. Priority is not certified.

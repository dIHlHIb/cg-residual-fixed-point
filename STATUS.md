# Verification status

## Mathematical coverage

The paper gives a hand proof for every integer precision p ≥ 7, all iteration counts and every per-operation choice of fusion in the stated order. It proves positive definiteness over the reals and negative second curvature for this formula at p = 6. The hand proof, the Lean proof and the executable checks are distinct evidence.

Python checks cover p = 6 through 113. The C test covers p = 24 and 53 with separate operations and with explicit fused operations. Finite checks by themselves do not establish the general theorem.

## Lean 4.19.0

Run `sh check-lean.sh` for the full development with the standard Lean distribution. [Fixed.lean](Fixed.lean) alone imports only Std. The paper's verification section describes that earlier scope. The axiom reports list only propext, Classical.choice and Quot.sound.

* **Proven for every p ≥ 7.** `frozen` gives the state after every step and positive divisors, for every choice of fused or separate multiply-adds, also changing from step to step. The order of operations is that of the paper.
* **Definitions checked in Lean.** `rn_nearest` and `rn_canon` characterize the rounding as nearest, ties to even. `matrix_values`, `start_values` and `target_values` give the exact stored numbers.
* **Matrix.** `symmetric`, `square_completion`, and `positive_definite` for integer vectors. [Positive.lean](lean/Positive.lean) evaluates the same integer rows in the constructed real field and divides the quadratic form by 128t². `completion_real` and `real_positive_definite` prove the identity and positivity for every nonzero real test vector. `real_system` brings these results together with the matrix representation, exact scale, symmetry and iteration theorem.
* **Also proven.** `negative6` for the second curvature at p = 6 with every choice of fusion, `true_residual` for the exact b - Ax, and direct kernel evaluation at p = 7, 24 and 53.
* **Size estimates in [Estimates.lean](lean/Estimates.lean).** For all p ≥ 7, `residual_size` proves the stored and true squared norms 2R²+54 and 2R²+104, the scaled true residual identity and both squared lower bounds. `backward_certificate` compares the squared ratio with denominator 3‖x‖ to ((R+1)/(3072t²))² and proves the strict final comparison by cross multiplication. `rayleigh` evaluates the integer quadratic forms on the first coordinate vector and b. Their Rayleigh quotients have ratio 768t² for positive t.
* **Only on paper or by program.** The spectral condition number deduction, the induced matrix norm interpretation and the link from the squared estimate to the normwise backward error, pairwise summation and the transfer to bounded formats.
* **Mutation tests of the original file.** The build fails after R = 20t + 64 is replaced by 20t + 96 in the final state, and the kernel then finds the statement false at p = 7, 24 and 53. It also fails after p ≥ 7 is weakened to p ≥ 6 in `frozen`, a statement that `negative6` refutes.

## Review

Proofs, programs and text were produced with heavy use of AI systems. One AI review re-derived the paper proof and found a factor of two in an intermediate number of the six-bit case, now corrected. A second AI review recomputed that number, compared the Lean definitions and statements with the paper, rebuilt the file from a clean copy and ran the mutations above. Neither reviewer wrote the original work. The second one also merged the texts and added [limits.py](limits.py) and [layout.py](layout.py), which no further session has reviewed. The real-number and estimate extensions are AI-assisted. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed it. Priority is not certified.

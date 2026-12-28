# Checking the CG example

Author dIHlHIb. AI-generated work without human review.

From the package root run `sh check-lean.sh` with Lean 4.19.0 on PATH. This builds one source at a time in a temporary directory and prints the axiom dependencies. It requires no external packages.

* [Fixed.lean](../Fixed.lean) defines the rounded algorithm and proves its iteration and exact representation results.
* Positive.lean works with real vectors and the integer matrix `matz` from Fixed.lean. It uses the bundled MIT-licensed RelRoots arithmetic from the same author's reliability-roots-high-connectivity, including a powers and list excerpt. This supplies a complete field of Cauchy reals.
* Estimates.lean combines the iteration and real results and proves squared size bounds and Rayleigh quotient certificates. See [STATUS.md](../STATUS.md) for the remaining analytic interpretations.

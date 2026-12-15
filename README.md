# The moving-target Duffin–Schaeffer theorem in dimension two and quantitative approximation by systems of forms

Robin Gounder and Samuel Schmidt · 15 December 2026

[Paper](Gounder-Schmidt-Moving-Target-Duffin-Schaeffer.pdf) · [LaTeX source](moving.tex) · [Version 1.0.0](https://github.com/Kohze/moving-target-duffin-schaeffer/releases/tag/v1.0.0)

This preprint presents a proof of the two-dimensional moving-target Duffin–Schaeffer conjecture and quantitative counting estimates for systems of linear forms. For one form in two or more variables the divergence result uses radii depending on height. The main proofs are written. Lean 4 verifies the weighted four-cycle and label congruence arguments under their stated hypotheses.

## Guide to the results

- Theorem 1 addresses [Hauke and Ramírez, Conjecture 1](https://arxiv.org/abs/2407.05344v1). Each numerator coordinate is required to be coprime to the denominator. The two real shifts may change arbitrarily with the denominator.
- Theorem 2 counts admissible numerator tuples with multiplicity for at least two simultaneous forms. Each ordering of distinct signed coefficient vectors is fixed before sampling the matrix. The error depends on the maximum individual effective radius when this is unbounded.
- Theorem 10 treats a single form in at least two variables. It gives an error in terms of a radial upper bound and an asymptotic for radial radii. Together the results cover the two cases of [Allen and Ramírez, Conjecture 2](https://arxiv.org/abs/2109.03929) and the radial problem in [Beresnevich and Velani, Section 5](https://arxiv.org/abs/0811.0809).

## Reproducing the checks

Run from the root of the extracted package with Python 3.11 or later and Lean 4.34.1. The Python program uses the standard library. The Lean file imports only Std. The [toolchain file](lean-toolchain) pins the version for elan.

```text
python verify_files.py
python -B verify.py
lean -DwarningAsError=true FourCycle.lean
```

[Expected check output](checks.txt) · [SHA-256 manifest](SHA256SUMS)

The arithmetic checks include opposite signs, long intervals, the prime 2, a sharp example with four distinct common-neighbour labels and shell averages. These finite examples do not test the asymptotic prime regime.

In [FourCycle.lean](FourCycle.lean), `markedCycle` derives a vanishing integer from a weighted common divisor and an input bound on the cycle size. `labelCongruence` deduces the change of modulus given the cycle identity, divisibility and Bézout certificates. The analytic estimates and main theorems have not been formalized. The statements and proofs are in the paper.

Build the paper with XeLaTeX twice on `moving.tex`. The source uses Times New Roman and newtxmath. A different installation may give a different PDF hash. The immutable release includes the distributed PDF and separate asset checksums.

This is a research preprint without independent peer review. The paper describes the use of AI in its preparation.

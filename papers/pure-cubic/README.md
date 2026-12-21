# Minimal Selmer growth in pure cubic fields

Research draft of 20 December 2026. This is a proposed second application of the prime-switching argument. Its claims remain subject to mathematical verification.

## Reading guide

Read page 1 for the proposed result, then page 15 for the consequence for points of order eleven. Count distinct fields by absolute discriminant for the figures 11/13 and 2/13. Uniform sampling of positive cube-free integers has different weights. Both orders describe a special family among all cubic fields.

- Sections 1–3 develop the extra complex conjugation symmetry. Equations (4) and (8) are the first things to check. A matrix at each field separately is insufficient. All choices in one array must come from one presentation that gives the required leading coefficients.
- Sections 4–6 explain the averaging and the passage from finite precision to a bound on growth. The proof of the prime estimate uses the bounded-degree exceptional-field result of Lemke Oliver and Smith.
- Section 8 has a separate proposed result on the size of the group of obstructions killed by three. It uses the residual local calculations and the one-copy sampling and size bounds. It can be checked independently of the higher-order matrix comparison.
- Section 9 lists verification questions and references. The earlier research manuscript in reference/ is the input [S]. In particular the finite-coefficient construction in its Appendix A remains a dependency. No abelian distribution theorem is used as a black box.

AI reviews of the argument prompted clarifications to the local comparisons, sampling, ordering and Gaussian limit. These reviews are preliminary. No specialist verification or Lean proof of these new results is claimed. The literature comparison is selective.

## Rebuild and repeat the finite checks

Use a standard TeX Live installation with Latin Modern and the LaTeX packages listed in preamble.tex. Run in the directory containing this file.

```sh
pdflatex -halt-on-error Pure_Cubic.tex
pdflatex -halt-on-error Pure_Cubic.tex
python3 pure_check.py
```

The script uses only the Python 3.10+ standard library. CHECKS.txt gives the observed output. It verifies finite group counts, projected matrix spans for a small split and finite field counts from the stated discriminant formula. It does not compute Selmer groups or test the rank prediction. The finite proportion with 11 dividing the radicand is included to show that the limiting fractions need not describe small samples accurately.

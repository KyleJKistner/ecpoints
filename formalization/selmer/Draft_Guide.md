# Rank stability and Selmer groups in abelian extensions of the rationals

**Revised research draft, 20 December 2026**

Read **paper/Cyclic_Stability.pdf** first. It is identical to the standalone Selmer_Dichotomy.pdf. Page 3 gives the new general theorem and page 4 lists assumptions by conclusion. Selmer_Reviews.md summarizes the adversarial checks and corrections. The principal global claims remain paper proofs intended for specialist scrutiny.

## What changed

- **Theorem A** gives a residual criterion for every elliptic curve over the rationals and every odd prime. Fix a finite abelian \(p\)-group and one projection onto a nontrivial cyclic group. The proposed generator counts are tight exactly when the residual representation is semisimple. Otherwise they have a Poisson law up to vanishing total variation distance, with an explicit mean proportional to \(\log\log X\).
- **Sections 4 and 7** remove the ordinary, non-anomalous and bad-prime torsion conditions from the cyclic degree-\(p\) integral law. They replace residual surjectivity by irreducibility for that law and for stability in the full abelian conductor family. The corrected local model keeps the norm defects at the primes dividing \(pN\). These sections also cover irreducible images of order prime to \(p\).
- **Section 9** gives simultaneous Gaussian fluctuations for the fixed parts with arbitrary reduction and image, including \(p=2\). An odd prime and a nonidentity residual scalar suffice for a corrected integral diagram with both arrows. The end of that section proves a quadratic obstruction to simultaneous corank stability.
- **Section 12** treats rational isogenies. It distinguishes nonsplit extensions from two invariant lines and includes examples where the original Haar rule cannot extend. In the split case with trivial determinant kernel and no rational \(p\)-torsion the distribution theorem describes auxiliary spaces, with bounded error on the actual residual dimension.
- **Appendix B** and **lean/README.md** describe which deductions are checked in Lean. The arithmetic and analytic theorems have not been fully formalized.

The base curve, prime, group and each tested projection are fixed as the conductor bound grows. The paper makes no claim of independence across different projections. Rank stability is left open for reducible residual representations. The full integral module for general noncyclic groups and groups of higher exponent is also outside the proved scope. Specialized rare-event and finer estimates retain the hypotheses in their own statements.

## Reproduction

The paper sources are in the paper directory. With a standard TeX Live installation run pdflatex on Cyclic_Stability.tex three times there. The original title is retained in the master filename.

Run the following from the extracted top-level directory.

```bash
python3 audit.py
python3 check_images.py
cd lean
lake update
lake exe cache get
bash check.sh
```

The lightweight audit verifies the manifest, checks the transcript and reproduces the finite computations. The last command performs the source checks and kernel replay with the specified Lean environment. No compiled dependencies are bundled. The transcript is in lean/CHECKS.txt.

The preceding arithmetic, prime-selection and verification notes and their source folders are included for context. Files named Previous_release.md and reviews other than Selmer_Reviews.md refer to earlier versions. Their module counts, scope and page references are historical. Use the current paper and the current Lean guide when they differ.


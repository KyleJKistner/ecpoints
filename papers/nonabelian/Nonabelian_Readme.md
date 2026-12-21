# Nonabelian extensions and elliptic curves

Research snapshot for 20 December 2026. These are proposed proofs. Separate model reviews and finite algebra checks were performed. None of the new results has been verified end to end in Lean or reviewed by an external specialist. No claim of priority is intended.

## Main reading order

The combined PDF includes a plain-language guide on pages 1–3. Its contents page and outline are clickable. The papers retain their individual pagination.

| Dossier pages | Source | What to check |
| --- | --- | --- |
| 4–12 | Nonabelian_Stability.tex | Main result, weighted Hall criterion, tensor lattice, local graph correction and full descent |
| 13–20 | Class_Two_Stability.tex | Passing to projections under the original distribution, the order-p⁷ obstruction |
| 21–41 | Heisenberg_Discriminant.tex | Base case, including conditional exposures, noncentral inertia, higher switches and the alternative duality proof in Appendix A |
| 42–51 | Class_Two_Count.tex | Standalone count over the rationals for all class-two groups of odd prime exponent |
| 52–60 | Heisenberg_Count.tex | Smallest case of the counting proof, directed symbols and wild ramification |
| 61–75 | Heisenberg_Fiber.tex | Earlier fixed-quotient proof. Only the first two sections supply inputs for the new arguments |

The new density statement is for fixed Galois group, ordered by the absolute discriminant of the Galois field, with every isomorphism class counted once. It is stronger in family scope than a fixed-quotient statement. The original abelian paper permits prime powers in element orders, uses conductor order, and assumes only absence of a rational p-isogeny. The new stability argument requires full mod-p image, exponent p and the group conditions in Part I. It does not recover a distribution for the entire finite Selmer module.

## Additional investigations

These PDFs are in the archive separately. Their hypotheses and conclusions differ from the main result. They are not inputs to it.

- **Frobenius_Fields.pdf** proposes density-one stability over the rationals in degree p^d affine fields and relative stability over the cyclic quotient in the Galois closure, with both discriminant orderings specified. Its extension from one cyclic quotient to all of them uses the recent class-group torsion result identified in the appendix. That input is unnecessary in the main class-two papers.
- **Cubic_Transfer.pdf** proposes two positive lower proportions among ordinary cubic fields for curves with a rational 3-isogeny, specified kernel character and vanishing rational 3-Selmer group. The dimensions are zero and one. Actual rank one requires additional finiteness. See the comparison with Graham before assessing novelty.
- **Q8_Stability.pdf** proposes a 41.94% lower bound for stability of the last quadratic step in quaternion extensions, with a separate ground-field test. It assumes full mod-two image.
- **A4_Residual.pdf** proposes a residual moment bound and positive proportions in the degree-twelve Galois ordering. The X₁(11) example has a proposed lower bound of 1475/7056 for the joint stability event. This does not use quartic discriminant order.

## What was revised during review

The proof uses a bounded codimension correction for the relaxed conditions at fixed primes. The finite-level duality argument identifies left and right kernel reductions without an integral adjoint equation for the common matrix. Opposite-sign coordinates, which vanish identically in the mixed calculation, are excluded from the tuple dimension. The noncentral graph formula for commuting directions has an extra rank correction when the directions are independent. The local isogeny-ratio proof for cubic fields includes the prime two. The A₄ paper gives a separate rank-four transition estimate. Model reviews are correlated and may share blind spots.

## Reproduction

The source directory contains all new TeX files, the fixed-quotient source, a shared preamble and the PDF assembly script. From that directory run each main TeX file with pdfLaTeX at least twice, continuing until labels settle. A full TeX Live including Latin Modern, microtype and titlesec suffices. Build Dossier_Guide.tex and the six main inputs above before running `python3 make_dossier.py` with PyMuPDF installed. Earlier reference PDFs are included separately.

The checks directory uses the Python 3 standard library. Run each script from that directory. The text files record the expected outputs.

- `check_class_two.py` enumerates compatible local vector pairs, verifies the projected mass identity and computes the signed excess for the unbalanced examples. It also evaluates the proposed global lifting formula on three small cutoffs for p = 3. These numbers are derived from the formula itself and do not validate it against an independent field database.
- `check_balance.py` enumerates all nonzero isotropic subspaces for the displayed examples at p = 3 and 5. It checks that exactly one line fails in the three-leaf example and no subspace fails in the other listed cases.
- `check_tensor.py` computes nullspaces, parity dimensions, complementary subspaces for every tested nonorthogonal pair, and a case of a strict local inequality. It checks ranks 2 and 4 of the alternating commutator form. These checks do not verify arithmetic Selmer conditions or limiting frequencies.

## Recommended independent review

The first question for an arithmetic statistics specialist is whether the exceptional-support argument in Part IV, Proposition 3.1, is valid before the lifting equations are imposed. The first questions for a Selmer specialist concern Part III, Appendix A, and Part I, Lemma 3.1. A successful review of the class-two count would be useful even if one of the higher Selmer arguments required revision.

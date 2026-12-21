# Selmer growth beyond odd abelian extensions

Research snapshot, 20 December 2026. All three papers contain proposed arguments. None of the new density statements has a complete Lean proof or specialist certification.

## Suggested reading order

1. **Primitive_Two.pdf** has the shortest complete argument to check. It studies the contribution of the final index-two step in cyclic extensions of degree at least four, for a curve with full mod-two image. It proposes an explicit residual distribution and a 41.94% lower bound for simultaneous point and Selmer stability at that step. The lower bound counts the event of zero residual dimension. It does not estimate how many other fields are also stable.
2. **Dihedral_Layers.pdf** is the main result to scrutinize. First read §§1–2, the first two subsections of §3 and §§5–6, using only the first-order commutator of §4. This gives the shorter proposed lower bounds. For the density-one assertion read the rest of §§3–4 and §7. Section 8 separately describes the integral reconstruction, including nonzero twist corank. Section 9 explains the example over cubic fields with quadratic resolvent Q(√5). The theorem fixes an odd prime, a quadratic field and a curve with full residual image. It does not establish an asymptotic as the quadratic field varies.
3. **Heisenberg_Fiber.pdf** is exploratory. Here the nonabelian group itself has odd prime-power order. The quotient by its center stays fixed, and central characters are ordered by their own conductors. The statements about change of lattice, simultaneous dimension estimates, and the order-four adjoint deserve close scrutiny before relying on the conclusion.

## What changed from the input drafts

The pure cubic argument uses a cyclotomic quadratic resolvent at three. For a general quadratic field the auxiliary cup takes twisted values. Pairing a Frobenius value with its inertia marking gives a well-defined rational-prime test. A finite enlargement of the fixed set and the Poitou–Tate relations incorporate the class-group and unit constraints.

For the dihedral rank argument the proof asks only for variation of matrix digits along specified subspaces. It does not require skew symmetry of a whole compatible differential. The residual trace must still agree with the connecting calculation over the indicated coefficient rings. The higher argument gives a bound on long elementary divisors. This step alone does not recover a full Haar law.

The revised abelian draft supplies the local norm correction, the reconstruction via two isogenies and a way to vary unramified values at many active primes using a single silent prime. The sign decomposition in the dihedral calculation and the two distinct transverse lines at two are important changes.

## Scope of the checks

Separate model reviewers assessed each draft. These judgments are correlated and do not constitute peer review. The dihedral review requested an explicit distinction between the two supports, treatment of failed searches in the random experiment, and justification of descent in the modular example. The two-power review asked for the Cartier pairing to be distinguished from the restriction of the product Weil pairing, and for the order of conditioning in the last block to be explicit. These points were revised.

The Heisenberg review identified two proof gaps. The expression for descent originally used coordinates that could have denominators. It now uses the integral basis. The dimension drop for a full sign subspace originally omitted the self-annihilation argument for the interim systems. It now invokes that step explicitly. The revisions have not been independently certified. The Heisenberg note still relies on the more delicate compatible pairing argument in the earlier drafts.

## Reproduction

From the directory containing the TeX files run each main file twice with pdfLaTeX. The main files are Dihedral_Layers.tex, Primitive_Two.tex and Heisenberg_Fiber.tex. The preambles require the usual TeX Live distribution including Latin Modern, microtype, titlesec and enumitem. Run python3 verify_dihedral.py with no external Python packages. The expected output is in dihedral_checks.txt. The rational sums have tails bounded using consecutive weight ratios.

The finite checks cover the first-lift constants, residual widths for four primes, restrictions of the two matrix direction spaces to pairs of two-dimensional subspaces in three small ambient spaces, the two-line boundary at four powers of two and the Markov balance identity. They do not estimate the arithmetic frequencies in a finite sample. No Heisenberg result is certified by that script.

The references directory contains the two earlier research drafts for comparison. The working papers use [S] for the revised abelian paper and [PC] for the pure cubic paper. External references are linked inside the papers.

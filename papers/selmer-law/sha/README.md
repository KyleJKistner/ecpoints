# A random matrix law for Selmer groups in abelian extensions of the rationals

Revision 1, 20 December 2026. This is a proposed proof for specialist scrutiny. The statement of Theorem 1.1 and assumptions (H1)–(H3) are unchanged.

## Guide to the revision

The earlier draft did not give enough detail to follow the pairing through a change of both coefficients and places. Lemma 2.1 now distinguishes equality of projected matrices from compatibility of comparison maps up to homotopy.

- **Sections 2.1–2.2** give a single fibre convention, reduction of the Weil form, the compact support product (2.3), and an explicit check of residual perfectness and skew symmetry. The proof uses finite free models to cover nonflat coefficient changes.
- **Section 2.3** compares the two Selmer fibres via (2.5). The added scalar local terms can have cohomology. The class of invariant one supported at the original place p controls the trace on both sides. Projection to the fibre retaining just the ordinary quotient proves transitivity.
- **Section 2.4** identifies the left Galois action in Shapiro and the contragredient action on the cokernel. Simultaneous choices of bases come after the pairing comparisons.
- **Lemma 2.2 and Section 3** track both maps at the ends of the infinitesimal coefficient sequence. The sign in (3.5) is negative for (2.1)–(2.2). The projected entry in (2.6) retains the Hermitian diagonal. Section 3.1 uses the lower precision of each pair of cycles and then lifts the remaining error by a paired change of basis.
- **Sections 1 and 3** give additional references and identify which part of the cochain calculation comes from Shaibat. The file revision.diff records the TeX changes from the previous draft.

## Rebuild

Extract the archive and run the following from the directory containing the sha folder. A current TeX Live installation with Latin Modern, microtype, titlesec, enumitem and the AMS packages suffices.

```sh
pdflatex -halt-on-error -output-directory=sha sha/Selmer_Law.tex
pdflatex -halt-on-error -output-directory=sha sha/Selmer_Law.tex
pdflatex -halt-on-error -output-directory=sha sha/Selmer_Law.tex
```

## Reproduce the finite checks

Use Python 3.9 or later with the standard library, with assertions enabled. No database, downloaded curve tables or network access are needed.

```sh
python3 sha/verify18097.py
python3 sha/orders.py
python3 sha/nets.py
python3 sha/graded.py
python3 sha/pairing.py
```

The supplied CHECKS.txt gives the outputs. The two enumerations of admissible planes use independent parameterizations. The graded calculation computes the additional rank contributed by quadratic terms by linear algebra over the field with three elements. The order script evaluates two identities on a grid of rational numbers. The proof for all sizes uses the partition identity in Section 5. The base curve certificate checks the inputs of the modular argument in Section 8.

The new script pairing.py tests the local cochain sign in (3.5) on a finite group with unramified quotient of order six and inertia of order three. It evaluates the remainder on a bar cycle, without making a claim about a global trace. It also checks the correction in Section 3.1 on all 34 additive generators of the allowed Hermitian error for the base matrix \(0\oplus 3J\oplus 9J\) over \((\mathbf Z/27)[x,y]/(x,y)^2\), where \(J\) is the standard two-dimensional alternating block. The involution negates both variables.

## What to referee

- Section 2 constructs paired presentations at finite precision and takes compatible limits. Check the comparison of compact support traces under omission and inflation at auxiliary primes.
- Section 3 is the main new arithmetic step. Check the connecting map with twisted coefficients and its adjoint, including the diagonal and the reduction to pairwise precisions for arbitrary base torsion.
- Section 4 passes from prescribed mixed coefficients to Haar distribution. The order of choices matters. First choose the conductor and the array, then sample inertia images independently. The averaged change of basis affects no cokernels.
- Sections 5 to 7 include results conditional only on the presentation or the distribution as indicated. The cyclic fixed-degree example and the three-direction table use zero base differential. They do not need the generalization in Section 3.1.
- Section 8 uses a cited integral divisibility to certify one base curve. It does not enter the proof of the distribution.

Two independent AI readings of the revised pairing argument found no substantive gap and prompted clarifications on signs, local embeddings and reduction of the Weil form. Specialist review remains open. The scripts reproduce finite checks only. None computes a Selmer group over a new number field, verifies the paired comparison or establishes the asymptotic law.

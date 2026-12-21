# Rank growth for a fixed elliptic curve over fields of one degree

Research drafts, 20 December 2026. Fix E over the rationals and count degree-n fields up to isomorphism by absolute discriminant. Rank gain means the rank over the field minus the rational rank. An exact statement about a positive lower proportion need not determine a limiting proportion.

## Main question

Start with Rank_Distribution.pdf. Section 3 gives the proposed generating function. Sections 4 and 5 give an equivalence under explicit field counts and rank parity, followed by a sufficient estimate involving finite Selmer groups. The estimate is open already for general cubic fields. The field counts for all degrees are also open. The manuscripts do not establish the full law.

The distinction between inherited and new points matters even at positive density. A single very exceptional quadratic twist can supply points in a positive fraction of all quartic fields. A count confined to primitive fields cannot be used for the full quartic denominator.

## Reading guide

| File | Contribution and qualifications |
| --- | --- |
| Rank_Distribution.pdf | Main reduction, field weights, parity and predictions for a specific curve in degrees three and five. |
| Primitive_Growth.pdf | For every fixed E, lower counts for gains at least two in fields with full symmetric group. Sections 5–7 use prime norms to improve the exponent. Theorems A and C need no uniformity hypothesis. Read with Forced_Tail.pdf. |
| Forced_Tail.pdf | Height specialization, odd-degree pencils and towers that force large inherited gains. Contains separate results conditional on parity. |
| Cubic_Stability.pdf | Two positive lower proportions with exact ranks for a particular positive-rank example and a family of fixed twists. Sections 8–12 use a Heegner point and descent. Theorems A and B have different scope. |
| Cubic_Bounds.pdf | A finite three-Selmer comparison for every rational curve, and conditional bounds on large ranks. The quadratic class-group estimate (Q3) is isolated as an input. |
| Quartic_Mixture.pdf | The exact weight of each quadratic subfield, a large inherited gain and a restricted dihedral Selmer-corank law. |
| Local_Twists.pdf | Quadratic twists with at least two independent points and prescribed local data. Consequences for quartics. |
| Quadratic_Law.pdf | Consequences of Smith's work, with the separate converse input (C) explicitly marked. |
| Affine_Lifts.pdf | Finite Galois reformulation of a sufficient counting estimate and discussion of its limitations. |

## Verification status

The files are proposed proofs, deductions and conjectural reductions. There has been internal review of selected arguments. No independent specialist review or Lean verification of these new statements has been completed. Sources and comparisons are in the individual notes. Statements depending on recent preprints must be read with their stated qualifications. There is no claim of priority.

The checks below verify particular computations only. They do not certify any asymptotic argument.

- quartic_check.py verifies a lower bound on the rank of ICARM entry 4239 using the points supplied by Elkies, Klagsbrun and Li. It then computes rigorous one-sided bounds on the relevant field weights. It uses only Python's standard library.
- cubic_checks.py checks the isogeny formulas, small prime and discriminant data and the numerical coefficient for the explicit example. It requires SymPy.
- sign_checks.py enumerates local masses by ramification and residue degrees to check Section 6 of the main paper. It uses only the standard library.

## Reproduction

Use Python 3.10 or later with assertions enabled. The bundled transcripts are the expected outputs. Run from the unpacked directory.

    python3 sign_checks.py
    python3 cubic_checks.py
    python3 quartic_check.py

The TeX sources use the shared style.tex file. To typeset a paper run, for example, the following command in the same directory.

    tectonic Rank_Distribution.tex

Check the distributed files before recompiling with the following command.

    sha256sum -c SHA256SUMS


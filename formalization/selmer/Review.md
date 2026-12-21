# Guide for a mathematical referee

## The claim to try to disprove first

Theorem 5.1 and Corollary 5.4 predict that an elliptic curve over the rationals with surjective mod-p representation for an odd prime p acquires no new points in a density-one set of extensions with any fixed finite abelian p-group G. The order is by the conductor of the whole field, including wild factors. Every field has the same number of markings. The proof also predicts equality of the p-primary Selmer coranks. The group G and p stay fixed as the bound grows.

A relatively short first review can concentrate on the cyclic prime case. The potential gain over the discussion in Smith II, Example 3.9 is control of the diagonal in the symmetric pairing. The single-prime calculation in Shaibat is an important precedent. The new argument requires the same control in a ring already deformed at multiple primes, followed by cancellation in a family ordered by conductor.

## Five places worth a line-by-line check

1. **Lemma 1.3, §1.6 and Appendix A.** Is the scalar projection to degrees at least two consistent with the positive Kummer complexes, the trace and the skew projection under every finite change of coefficients used? The proof uses integral vanishing of positive cups, then projection to kill boundaries. At a forgotten silent prime only the representation terms are acyclic. The scalar comparison instead uses the degree-three trace. An error here affects all the higher-precision claims.

2. **Equation (6) and §1.4.** Starting with the fibre differential (A.1), recompute the connecting pairing with both local terms present. Check the sign, transpose, action of the involution and that a single reciprocity convention gives a common scalar for all marked primes. Inspect the assertion that every Hermitian matrix, including the diagonal, can be added by commutators while preserving Kummer readings. The issue is whether the arithmetic cochains realize the algebraic hypotheses under precisely the same choices.

3. **Lemmas 1.4 and 5.3.** Test the exceptional-field estimate after conditioning. A trial must have a valid conditional law given the past. Future good histories may not be imposed as a condition. The proof bounds the cost of failed histories in the original marginals, including a two-copy bound. The Fourier expansion is used to hold down the degree increment even when the total compositum has growing degree. Recheck the hypotheses of Lemke Oliver–Smith, Theorems 1.9 and 6.7.

4. **§§5.1, 5.4–5.6.** In higher exponent, ramification can leave the residual condition unchanged. Check the local kernel criterion, the separate count using a silent prime with full projected inertia, the order of revelation and the measurability of the starting cut. For an example where projections skip inertia subgroups, take G cyclic of order p² times a cyclic group of order p. The degree bound should depend only on fixed parameters and the number of classes tested at that step.

5. **Theorem 3.1.** This is a separate integral assertion. Verify that the restricted base and twisted subgroups have zero intersection on the detection event. Check dual-isogeny adjointness on reduced groups and the exact identification of the kernel. The length shifts by one use surjectivity, which cannot be inferred just from the rational decomposition.

## Status of review

Fresh AI reviewers evaluated the cyclic proof, arithmetic comparison, fixed parts, integral assembly, higher-exponent extension and integrated main argument. They identified several precision issues and no fatal obstruction. The present draft includes the following changes.

- The comparison of two residual classes now explicitly passes through the injection on first cohomology coming from the exact sequence on p-torsion of the restriction of scalars.
- The sampling functions have assigned values at already exposed primes, so every average makes sense even if the second draw repeats a baseline prime.
- The proof uses unit Kummer representatives component by component. It distinguishes the representation complexes at silent primes from the scalar trace comparison.
- The explicit residual parity and cyclic integral laws retain (H2) and (H3). The general rank argument needs (H1) alone.
- The law in Theorem 5.1 is for each cyclotomic twist. It gives no independence assertion for several twists or formula for their integral gluing over a general group ring.

The reviews share model-level sources of error and carry less weight than independent expert scrutiny. The highest priority is a specialist review of the paired-complex comparison and equation (6). Review of the Lean statements for mathematical meaning is separate from proof checking. Appendix B and the Lean README spell out their hypotheses.

## Boundaries of the claims

- No unrestricted full integral law for arbitrary G is asserted. In the setting of §6, Corollary 6.2 rules out convergence to a fixed distribution on finitely generated modules. An approximation depending on the conductor bound remains possible.
- For nonprime exponent no claim of density in discriminant order is made.
- The results give no finite bound for the exceptional fields and no effective cutoff for observing the proposed distributions.
- The reduced p-primary Tate–Shafarevich order is always used unless the finiteness hypothesis is stated. The draft makes no assertion on the full Birch and Swinnerton-Dyer conjecture.

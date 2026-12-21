# Points and Selmer groups in nonabelian extensions

Research drafts of 20 December 2026 for verification. None of the four arguments depends on the earlier conditional distribution theorem for abelian p-extensions. No priority claim is made. These papers are not peer reviewed or formalized in Lean.

## Reading order

1. **Tower_Fields.pdf** gives the main result. Fix any number field and any finite sequence of degrees two and three. Count final fields once by discriminant. Under a degree-three isogeny and vanishing of both full 3-Selmer groups, a positive lower proportion have no new points on either curve, and every subfield keeps both Selmer groups zero. For every elliptic curve, the other direction produces rank growth of at least the length minus one on a positive lower proportion. The new independent points are inherited from the earlier steps. The proof also treats the full iterated wreath product.
2. **Cubic_Points.pdf** treats the whole normal closure for a single cubic step over the rationals with a weaker base condition. It includes the explicit example, a bound above 1.05 percent of all cubic fields for that example, and lower counts for larger generalized dihedral groups. Its varying quadratic resolvent construction draws on Graham's 2026 preprint, cited in the paper.
3. **Cubic_Average.pdf** gives a different theorem, for any fixed elliptic curve admitting a two-isogeny over a number field. It computes a first moment of an isogeny Selmer group across all cubic fields and bounds rank growth. Check the omitted discriminant factors, the local mass with automorphisms and the cyclic contribution. The result for the sextic ordering concerns growth above the quadratic field.
4. **Uniform_Moments.pdf** bounds an exponential moment of the full rank and Selmer corank for curves admitting a two-isogeny when the last step is cubic. By Section 2 of Tower_Fields, all the preceding tower families satisfy its counting hypothesis. Review the quotient-lattice covolumes, coefficient multiplicities, and the summation over shapes. This supplement is independent of the exact first moment.

## Limits

For long towers the lower count fixes one successful penultimate field. A fixed field contributes a positive share in this discriminant ordering. No uniform lower bound as degree grows is claimed. There is no theorem here for all primitive extensions of arbitrary degree or all finite Galois groups. The complete cubic family and, over the rationals, the unrestricted quartic denominator are explained separately in the main paper. No conclusion about points over the full normal closure of a multiple-step tower follows from the iteration.

## Reproduction

Use Tectonic with its TeX bundle, Python 3 and SymPy. Run from the extracted directory with assertions enabled.

    tectonic Tower_Fields.tex
    tectonic Cubic_Points.tex
    tectonic Cubic_Average.tex
    tectonic Uniform_Moments.tex
    python3 check_cubic.py

The expected calculation output is in Checks.txt. The checks cover finite group identities, local unit groups, the example equations, several constants, an example of simple tangent ramification and several group orders. They do not prove the asymptotics or the general arithmetic statements. Each PDF gives references to its external inputs.

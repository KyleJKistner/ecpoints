# Elliptic curves over finite extensions
Research drafts for specialist review, 20 December 2026

## What changed

A field is stable when all its points on the curve were already defined over the base. Extra points can be independent, or they can have a nonzero multiple already defined over the base. The latter possibility is the integral obstruction. It includes torsion and division of existing points.

The results below have different quantifiers. Density one means a limiting share of one in the ordering specified in each paper. It allows exceptions. There is no general formula here for the rank of an arbitrary fixed curve in an arbitrary given field.

| Question | Proposed result | Where to read |
|---|---|---|
| Can the extension be prescribed? | Any finite extension, including the whole normal closure and all intermediate pairs. For almost every quadratic twist over the base, the only torsion in the relative point quotient is the change in two-torsion. | Integral_Descent, Theorem A |
| Can both curve and field be prescribed? | For every fixed curve and degree bound there is one finite list of subfields detecting all new points without rank increase. Applies to every field of bounded degree. The rank remains an input. | Integral_Descent, Section 4 |
| Can one curve have stable fields of every degree? | Yes for a density-one set of rational curves by height, over each fixed number field. Each even degree has a linear lower count by absolute discriminant, and each composite degree permits nonabelian normal closures. | All_Degrees, Theorem A and OddStep |
| Can the group be nonsolvable? | For each odd d at least five there are many primitive symmetric fields of degree d, each stable for almost every twist of a curve satisfying the two hypotheses. For each fixed positive a, almost every twist then has a linear lower count of stable fields of degree 2^a times d with nonsolvable normal closure. | Extension_Parity, Theorem 7.1 and Primitive_Twists, Theorem A |
| Is there a distribution for an arbitrary given extension? | For any curve and extension there is a joint parity law for the change in two-primary Selmer corank as base twists vary. If the degree is even and the base has a real place the two parities are equally likely. | Extension_Parity, Theorem A |
| Can a single field add an independent point on every twist? | Assuming finiteness of Tate–Shafarevich groups as specified in the paper, yes in every odd degree at least three for any rational elliptic curve. For the conductor-11 example the proposed exact shares are 369/1064 among cubic fields and 149213/844324 among quintic fields. | Extension_Parity, Theorem B and Sections 5–8 |

## Scope and dependencies

1. Integral_Descent is independent of the other drafts. The point group conclusion for twists uses the primes ramifying in the varying quadratic field. The fixed-curve criterion in Section 4 instead uses bounded-degree torsion and a finite set of division fibres.
2. All_Degrees uses OddStep for every odd prime, especially the separate unit argument at three. It uses Smith for the quadratic step. Its even-degree positive fraction is within all fields admitting a tower of cyclic prime steps. Over the rationals the quartic denominator can be unrestricted. The unrestricted sextic corollary takes a very recent counting preprint as an additional input. For prime degrees the construction is cyclic. The theorem concerns the final fields and their subfields. Stability over their full normal closures is a different assertion.
3. Extension_Parity uses the odd-degree part of Primitive_Twists for its density-one corank claims and for the converse in the exact examples. Theorem 7.1 also uses only the quadratic steps of All_Degrees. It does not require the new finiteness claim. Section 8 gives separate bounds independent of that claim. For the conductor-11 curve at least 695/1064 of cubic fields and 944277/1688648 of quintic fields have a positive proportion of twists with point equality, in the lower-density sense.
4. Primitive_Twists checks hypotheses for applying Smith to the trace kernel in odd degree and to an isogenous variety in degree four modulo eight. Its Section 6 treats every fixed finite extension with a varying cyclic prime-degree field. Integral_Descent proves the quadratic part by a second argument.
5. Solvable_Count is a separate counting supplement. Its Sections 1–8 are independent of its conditional Section 9. The earlier Uniform_Moments is included in prior/ solely as a dependency for one application in Section 7.
6. No result in the new drafts assumes the earlier proposed distribution theorem for abelian p-extensions. No inference interchanges a limit over fields with a limit over twists. No bound is uniform over all degrees.

The manuscripts give proofs and literature references. These are proposed deductions. They have not been verified in Lean, peer reviewed or established to be new. Internal checks included separate readings of the integral descent argument, odd-prime selection, counting estimates, examples and local factors. In particular the quintic local mass includes the degree-four biquadratic field paired with one linear factor. Nothing here certifies the December 19 finiteness preprint, the recent sextic count or the optional general field-counting hypotheses.

## Reproduction

From the extracted directory, with Tectonic and a TeX bundle, Python 3 and SymPy available, run the following commands.

    sha256sum -c SHA256SUMS
    python3 checks.py
    tectonic Integral_Descent.tex
    tectonic All_Degrees.tex
    tectonic OddStep.tex
    tectonic Primitive_Twists.tex
    tectonic Extension_Parity.tex
    tectonic Solvable_Count.tex

The prior supplement uses its own copy of style.tex. Build it from within prior/ if needed. The reference output in checks.txt covers local mass arithmetic, the two field polynomials, the example curve, small matrix counts and example wreath orders. The scripts do not prove field asymptotics, rank results, or the asserted universal properties of the examples.


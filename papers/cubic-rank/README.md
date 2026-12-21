# Cubic rank growth

Research drafts of 20 December 2026. Fix E over Q. Count cubic fields of either signature up to isomorphism in increasing absolute discriminant. The main question concerns the limiting probability of an actual Mordell–Weil rank gain of at least two. It remains open. No manuscript asserts the full distribution or claims external peer review or machine verification.

## Main arguments

Start with Cubic_Rank.pdf. The same base names identify the LaTeX sources. Each compiles independently with the common style.tex in the working directory.

| Manuscript | Role |
| --- | --- |
| Cubic_Rank | Four-page synthesis. Page 3 isolates the remaining set of fields. |
| Cubic_Signs | Uses general Gross–Zagier and Nekovář for simple zeros over complex cubic fields. Section 5 gives the sharp unconditional Selmer parity range. Theorem A uses hypothesis G and the analytic companion. |
| Local_Signs | Sharp bound for the negative sign in the complex signature, with detailed local checks at 2 and 3. This is independent of G. |
| Cubic_Analytic | Under G, upper mean 5/2 for relative analytic order and a separate exact gain argument for the split, fundamental-discriminant case. For the stronger constant use Theorem B here with Cubic_Signs. The recent preprint cited as a possible source for G has not been verified here. |
| Cubic_Heights | A uniform-in-the-field bound for each fixed E on the frequency of short new points and of pairs with small determinant. |
| Cubic_Pencils | Bounds the contribution of each fixed degree-three cover from genus at least two. The square-root exponent for unrestricted parameters assumes abc over Q. See Theorem B for unconditional variants. |
| Cubic_Lifts | A splitting test for the relative finite-level Selmer images. Section 3 explains the remaining order of limits. |

## Further investigations

| Manuscript | Role |
| --- | --- |
| Varying_Resolvents | Simultaneous Selmer modifications and a lower bound beyond a fixed quadratic resolvent for irreducible E[3]. Read alongside the following two drafts. |
| Inert_Primes | Local and global arguments for a fixed resolvent and separate conditional estimates with varying resolvents. |
| Balanced_Cubics | Positive lower proportions for certain rational three-isogenies. The hypotheses concern both endpoints. |
| Mirror_Cubics | Exploratory explicit construction for y² + y = x³ with rational three-torsion. |
| Twist_Quartets | Exploratory two-isogeny result for almost every twist with positive upper density of stable cubic fields. |

The last two drafts received fewer checks. The statements about a single Selmer dimension have distinct hypotheses from statements about an actual rank gain. A positive lower proportion on which the rank grows by at most one does not give the missing density-zero estimate.

## Reproduction

Use Python 3 with assertions enabled. Each script uses only the standard library. A matching text file records its output.

| Script | Scope |
| --- | --- |
| image_checks.py | Subgroups of GL2(F3), conductor-sign constants and the upper parity endpoint. |
| local_sign_checks.py | Dyadic residue cases in the local sign proof and a curve attaining the lower endpoint. |
| check_lines.py | Incidence and tangent-line identities for two curves at small primes. |
| mirror_checks.py | Local unit computation and rational lower estimates for the mirror example. |
| quartet_checks.py | Subspaces and choices in the two-isogeny argument. |

To check the archive and reproduce the finite outputs in an extracted copy, run

```sh
sha256sum --check SHA256SUMS
for f in *.py
do
    python3 "$f" | diff -u "${f%.py}.txt" -
done
for f in *.tex
do
    if [ "$f" != style.tex ]
    then
        tectonic "$f"
    fi
done
```

The verification commands compare the original files before rebuilding. PDF bytes can change when rebuilt. None of these scripts verifies the asymptotic or arithmetic arguments.

# Prescribed ranks, new points and primary Sha

These AI-assisted follow-up arguments still need mathematical review. The [original synthesis](../../SYNTHESIS.md) records the earlier deductions. This guide separates the extensions from the earlier claims and identifies which parts can be rerun.

## Three ways to obtain points

**Choose the rank.** For $B:y^2+y=x^3-9x-7$, [Primitive BSD, Theorem 10.1](../../papers/primitive-bsd/positive/Primitive_BSD.pdf#page=30) proposes rank $r$ in infinitely many fields of degree $2r+1$ for each positive $r$. The [follow-up, §1](Prescribed.md#1-a-quantitative-extension-to-arbitrary-odd-rotation-groups) proposes a count for fixed imaginary quadratic field $k$ and odd abelian rotation group $H$. It requires a non-CM rational curve, splitting of all conductor primes in $k$, analytic rank one over $k$, and full residual image for each prime dividing the order of $H$. The split-prime factors must normalize the same family of Heegner points used to descend to exact conductors. [Correction.lean](../../formalization/distribution/ECPoints/Correction.lean) proves the simultaneous finite-difference lemma given its inputs. Producing the arithmetic inputs is a separate step.

**Combine fields.** At degree 101, Corollary 10.2 allows orbit sizes $2,10,50$ and hence proposed ranks $50,10,2$ for $B$. Only the last choice enters the example of two rank-two fields with compositum of rank 204. The [orbit calculation](../../checks/test_synthesis.py) gives 102 lines with two orbits each. To infer 200 directions beyond the original four, every orbit must contribute exactly once in a single jointly constructed family. The ranks of two arbitrary fields give no such guarantee. The [audit, §2](Prescribed.md#2-what-survives-scrutiny-in-the-prescribed-rank-draft) identifies the outstanding comparisons of complex multiplication points and the separate residual propagation issue for high starting ranks.

**Force genuinely new points.** [Primitive fields, §§1–5](Primitive.md) uses a genus-three plane quartic with two independent maps to any fixed $E/\mathbf Q$. For quartic fields with symmetric normal closure and absolute discriminant at most $X$, it proposes at least a constant times $X^{1/6}/(\log X)^2$ fields with gain at least two. [Section 5](Primitive.md#5-independence-discriminant-and-full-systems-of-sections) explains how a separate uniform Mordell bound would raise the power to $1/4$ with no log loss. For the special rational two-torsion model with $ab(a^2-4b)\ne0$ in §7, the [follow-up review](PrimitiveReview.md) proposes $X^{1/5}/\log X$ without uniformity. All three counts permit density zero. Separately, [QuarticPrimitive.lean](../../formalization/distribution/ECPoints/QuarticPrimitive.lean) proves the degree, absence of intermediate fields and rank gain of at least two for a family on $y^2=x^3-x$. [QuarticGalois.lean](../../formalization/distribution/ECPoints/QuarticGalois.lean) checks the full symmetric group. [QuarticInfinite.lean](../../formalization/distribution/ECPoints/QuarticInfinite.lean) proves infinitude up to isomorphism. The [descent companion](QuarticDescent.md) explains the three local tests and a proposed two-prime lower count without uniform Mordell. The [separate count for that family](Primitive.md#10-a-direct-count-for-the-formalized-quartic-family) uses the external uniform bound to control repeats.

## Two separate upgrades in degree 30

Order fields by absolute discriminant and count each isomorphism class once. The starting curve is $B$ above. Each proportion below is a **positive lower proportion** conditional on the corresponding project arguments.

| Proposed improvement | Required argument | What would follow |
| --- | --- | --- |
| Original construction | [Seed, stable extensions and a common upper count](../../AUDIT.md) | Exact ranks $0,1,2,7$ in separate subfamilies of solvable degree-30 fields with a degree-15 subfield |
| Extra ranks | [§4](Prescribed.md#4-degree-30-and-two-extensions-of-the-synthesis), Smith's quadratic twist theorem and [Sha finiteness](../../VERIFICATION.md#external-theorems-in-family-386) | A last quadratic step of gain one also produces ranks $1,2,3,8$. The union gives six ranks in the same family. |
| Larger denominator | [Count, §1](Count.md#1-a-short-independent-check-for-degree-30), especially the quintic bound with no extra power of the cutoff | Each successful construction would retain positive lower proportion among **all solvable** degree-30 fields. The extensions of the count in §§2–4 are unnecessary here. |

An upper bound of $O_\epsilon(X^{1+\epsilon})$ alone cannot convert a linear lower count into a proportion. The table gives no such conclusion over all degree-30 fields. The extra ranks also change where the points come from. A point contributing to the final increment cannot be inherited from the degree-15 field.

## Preserving every point while changing Sha

[Relative BSD, Theorem 8.1](../../text/bsd/Relative_BSD.txt) starts with $p\ge5$ unramified in the base and full $p$-adic image. In selected cyclic extensions of degree $p^n$, the proposed prescription lengthens each existing primary cyclic factor by $n$ and adds a pair of copies of an arbitrary group killed by $p^n$. Exactly the added pair remains if the base primary part vanishes. [The follow-up, §3](Prescribed.md#3-entire-primary-sha-including-a-route-at-three) proposes allowing $p=3$ and ramified bases under residual image containing $\mathrm{SL}_2(\mathbf F_p)$ and a standard unipotent lift at level $p^n$. Residual surjectivity alone does not supply the higher lift at three.

- [Cyclic steps](OddStep.md) seeks a positive lower proportion preserving points for odd prime degree over a fixed number field, under the stated special linear image condition, in relative discriminant norm order. Check the realization of growing local data in §5. The [review](OddReview.md) adds fixed local characters, several curves under a joint image condition and a reduced Sha formula on the successful component. The stronger density-one draft over the rationals uses a different proof.
- [Integral control and twists, §§6–7](Prescribed.md#6-integral-control-and-a-common-proof-for-cyclic-fields) separates conductor ordering for varying cyclic fields from varying a twist of a fixed field. In the latter setting even parity alone permits a positive even gain.
- The [finite-level argument](FiniteValuation.md) proposes removing the cyclotomic µ assumption in Relative BSD Proposition 9.1 under the ordinary non-anomalous, image, local and main conjecture hypotheses in §1. The key checks are the involution convention, the relaxed local comparison and stabilization of the tame factors. The [earlier route](Valuation.md) preserves a different local determinant argument. Neither supplies an analytic extension to three.

## Can Sha have the same order and different structure?

The [orientation audit, §9](Prescribed.md#9-orientation-finite-heights-and-more-than-two-cyclic-directions) examines the normalization of tame heights and the finite pairing. A [three-direction extension](ThreeDirections.md) predicts two degree-27 fields for the same curve of conductor 18097. The two fields would preserve the entire rational point group and have matching primary Sha data on every proper subfield. At the top, the 3-primary groups would both have order $3^{30}$ but require **18 versus 22 or 24 generators**. The second case still has two possible group structures. The computation verifies the finite matrix and curve inputs. The arithmetic conclusion depends on the Selmer presentation and its comparison with tame heights. The density calculation uses an additional equidistribution hypothesis.

## What the finite checks establish

For $y^2+y=x^3-x^2$ over $\mathbf Q(\sqrt{401},\sqrt{617})$, [Relative BSD §17.7](../../text/bsd/Relative_BSD.txt#L3634-L3743) gives the descent and the fourth character's modular-symbol calculation. The [new analytic certificate](Prescribed.md#an-exact-analytic-rank-certificate-for-177) uses the functional equation and explicit integer bounds on Mellin integrals. Together with the stated analytic inputs, it provides a second route to exact order two for each prime twist. The companion nonvanishing and construction of the degree-10,976 extensions remain separate obligations.

| Test file | Reproducible evidence |
| --- | --- |
| [test_seed.py](../../checks/test_seed.py) | Point coordinates, valuation data, the modular-symbol sum 3,200 and positive scaled lower bounds 108,825 and 99,169 for the two prime twists |
| [test_prescribed.py](../../checks/test_prescribed.py) | Traces for Primitive BSD §8, local densities, unit corrections and a counterexample to the naive mixed-order cyclic-subgroup rule |
| [test_steps_and_counts.py](../../checks/test_steps_and_counts.py) | Unit classes, expected change in residual dimension, affine inertia and finite binary forms |
| [test_three.py](../../checks/test_three.py) | The two triples of primes, the residual matrices, the finite counts and a Mellin integral bound for the conductor-18097 example |
| [test_orientation.py](../../checks/test_orientation.py) | [BSD Orientation](../../text/bsd/BSD_Orientation.txt) modular symbols at conductor 563, signs, local units, character evaluations and small matrix pencils |

Run the checks from the repository root with Python 3.10 or newer, leaving assertions enabled.

~~~sh
python3 -B -m unittest discover -s checks -v
~~~

A different rank-three construction [varies the curve by quadratic twisting](../../papers/twists/README.txt). Its [review](../../text/bsd/Rank_three_referee_report.txt) credits Rubin and Silverberg for the underlying sections. The contribution under review is forcing two independent sections and a Selmer upper bound on the same thin family. The arithmetic implies existence of the third independent point under the stated inputs. The scripts identify its class without computing coordinates.

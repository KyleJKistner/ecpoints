# Rank frequencies, parity and explicit points

**What is still missing?** For a fixed rational elliptic curve, does the fraction of cubic fields adding two or more independent points approach zero? That one question separates a distribution of **parity** from the proposed distribution of **ranks**. The new arguments below sharpen what parity can tell us and give tests for the remaining fields. The question stays open.

Read the [rank distribution note](../RANK_DISTRIBUTION.md) for the baseline calculation and the [paper-by-paper guide](../RESULTS.md#how-often-do-cubic-fields-add-two-or-more-ranks) for the original manuscripts. This supplement preserves a later AI-assisted review and its proposed extensions. It contains arguments for specialist review, including possible improvements to earlier drafts. It makes no priority claim. The [distribution Lean project](../formalization/distribution/README.md) identifies exactly which statements have machine proofs.

## What changes in the cubic argument

Fix $E/\mathbf Q$. Unless specified otherwise, count cubic fields $F$ once up to isomorphism with absolute discriminant at most $X$. Write $g(F)$ for the increase in Mordell–Weil rank, $P$ for the limiting probability that $g(F)$ is odd, and $\mu_p$ for the local mean relative sign at each bad prime. A complex cubic has one real place. The two signatures have weights $1/4$ totally real and $3/4$ complex. The [external parity argument](../RANK_DISTRIBUTION.md#cubic-and-quintic-fields) uses finiteness of Sha over number fields.

| Question | What the argument gives | What it needs |
| --- | --- | --- |
| How often must some point appear? | $P=1/2+\prod_p\mu_p/4$ and $P\ge 11/28$. A gain of any positive size has lower density at least $P$. | [Elementary sign bound](../RANK_DISTRIBUTION.md#a-bound-for-every-curve-in-degree-three), local counts and parity. |
| Can the limiting shares of zero and one both be half? | For semistable curves every bad factor is nonzero. [Extension A](cubic/Signs.md) proposes $P\ne1/2$ for **every** rational elliptic curve and a sharp range $[6/13,3/4]$. | The general case needs the [weighted sign calculation](../papers/cubic-rank/Local_Signs.tex), especially the dyadic table. [MassTransfer.cubic](../formalization/distribution/ECPoints/MassTransfer.lean) proves the implication given its local data and product formula. |
| Can we bound the share gaining exactly one from below? | The proposed lower density is $33/416$ for all cubics. | [Analytic and arithmetic arguments](cubic/Moments.md) using twist GRH (hypothesis G), a mean estimate **within** complex odd-sign families and an implication from simple zeros to points. |
| Can finite tests detect two points? | [Extension B](cubic/Descent.md) proposes a common prime cutoff for all lift depths, up to an exceptional set of fields. | The lift space can contain elements of finite Sha. A common prime cutoff leaves the [problem of controlling lift depth across fields](../RESULTS.md#why-finite-selmer-tests-still-leave-a-gap). |

In particular, if $P<1/2$, the upper density of gaining **one** is at most $P$. If $P>1/2$, the upper density of gaining **zero** is at most $1-P$. Either conclusion survives without a limit for the fraction gaining two or more. For $y^2+y=x^3-x^2$, the first bound is $64/133$ in cubic fields. The [symmetric quintic calculation](Parity.md) instead gives $P=105572/211081>1/2$, so in that family it is the share gaining zero that is bounded strictly below half. These are consequences of local signs and field counts together with rank parity.

## Which fields are counted?

| Population | Interpretation and constraint |
| --- | --- |
| Degree $n$ with symmetric closure $S_n$ in its natural action | [Parity in all degrees](Parity.md) treats $n\ge3$ under the local mass law. It proposes nonzero mean sign when reduction is semistable at each odd conductor exponent. The cited counts apply in degrees 3–5, with a separate [sextic preprint, Proposition 50](https://hexagonmath.org/pdf/2612.02746#page=63) over $\mathbf Q$. Higher degrees retain the mass hypothesis. |
| Non-Galois cubics ordered by the discriminant of their $S_3$ closure | [Section 2](cubic/Signs.md) measures the gain over the **cubic**. It reweights the totally ramified local masses. This order preserves [density-zero events](../SYNTHESIS.md#which-conclusions-survive-changing-the-discriminant) but can change the probabilities. |
| All quartic fields | [One quadratic subfield](../RANK_DISTRIBUTION.md#thirty-two-inherited-points) accounts for a lower density above 4.2% with at least 32 inherited ranks on a specific curve. The weight calculation includes the dihedral fields. |
| Primitive quartics | For $y^2=x^3-x$, the [quartic Lean theorem](../formalization/distribution/ECPoints/QuarticPrimitive.lean) gives at least two new independent points and rules out intermediate fields for its parameters. [Lean also proves infinitude up to isomorphism](../formalization/distribution/ECPoints/QuarticInfinite.lean). The [quantitative bounds](prescribed/QuarticDescent.md#quantitative-consequences-on-paper) are on paper. Both permit density zero. |
| Fields in a specified tower | [Transfer](../TRANSFER.md) first weights the lower fields, dividing by the number of their automorphisms to forget markings. For the final step, bounded indicator estimates can pass through a summable tail. Passing unbounded moments needs more control. |
| Cubics above one fixed quadratic resolvent | [Section 13](cubic/Resolvents.md) proposes a joint limit for finite 3-Selmer and $\mathrm{Sha}[3]$ dimensions. The proof would need uniformity in the resolvent before yielding an all-cubic statement. |

A useful warning about **joint parity** comes from $y^2=x^3-2x+1$ and $y^2=x^3+x$. In ordinary cubic discriminant order the proposed dyadic calculation gives zero mean for the product of the two signs. In closure discriminant order the proposed reweighting makes that mean nonzero. The [two calculations](cubic/Signs.md) fit together because each individual mean may be nonzero even when the mean of the product is zero. The [general product argument](Parity.md) imposes an additional condition at odd total conductor exponents.

## Reading the proposed extensions

The letters and section numbers follow the underlying cubic review. A claim marked as an extension goes beyond the manuscripts it cites. The proof sketches below sometimes state intermediate deductions directly, always subject to their indicated arithmetic, counting and analytic inputs.

| Notes | Proposed advances | Principal check still needed |
| --- | --- | --- |
| [§§1–2 · A](cubic/Signs.md) | Individual parity bias, endpoints, a pair of curves with cancelling joint signs and the effect of changing discriminant. | Verify the root number table and local weights against the arithmetic cases. |
| [§§3–4 · B–D](cubic/Descent.md) | One prime cutoff for all depths, an equal-dimension case for split torsion, and a larger logarithmic exponent for varying resolvents. | Check uniformity in the exceptional fields and the simultaneous descent. A logarithmic improvement still gives a sublinear count. |
| [§§5–7 · E–H](cubic/Isogenies.md) | Refined proportions for $y^2+y=x^3$, a conditional moment in closure order, fewer exceptional twist labels for 2-isogenies and a larger family of starting twists. | Check the local Kummer images, the extra class-group bound for the moment, the quantifiers on twists and the trace calculation. |
| [§§8–9 · I–J](cubic/Moments.md) | A comparison weighted by quadratic 3-class numbers, and conditional tails for the **analytic** order in both discriminant orderings. | Check strict local matching, uniformity as the moment grows, and descent at varying level. The [external result on quadratic 3-torsion](https://github.com/google-deepmind/superhuman/tree/main/cohen_lenstra#lean-4-formalization) reports Lean coverage for imaginary fields. The real case uses reflection. |
| [§§10–11 · K–L](cubic/Heights.md) | Height bounds in further degrees and a logarithmic saving for a fixed pencil admitting a derangement of the simple branch values. | Check growing local specifications. A count for a fixed pencil cannot be summed over an unrestricted collection. |
| [§12 · M–N](cubic/Transfers.md) | A proposed integral representation for abelian 3-groups and, for the $-163$ twist of $19a3$, lower proportions above 1.178% for stable closures and 2.152% for the indicated corank-one cubic case. | Check local norms and distinctness in the nested ray construction. Both percentages use the all-cubic denominator. |
| [§13 · O](cubic/Resolvents.md) | A joint Gaussian candidate for several curves with irreducible mod-three representations at each fixed resolvent. | Check conditional prime estimates after each exposure and the comparison with full Selmer groups. The separate minimal-growth argument also needs a common arithmetic matrix. |

The [joint fluctuation proposal](cubic/Joint.md) goes beyond Extension O. It fixes one quadratic resolvent and any odd prime, and studies several curves with irreducible residual representations in the **same fields**. The proposed covariance uses the joint Galois image. This is a claim about Selmer dimensions and finite Sha, with separate moment bounds for rank. The argument needs review of the adaptive prime choices and the change to field ordering. It supplies no uniformity as the quadratic resolvent varies.

## Reproducible checks

The underlying review used the [cubic](../papers/cubic-rank/SHA256SUMS) and [rank distribution](../papers/rank-distribution/SHA256SUMS) packages preserved here. Their manifest SHA-256 digests are respectively `bb63d5517bf45af76675b0b3994e20d6a04d3d2e7947dfa9cf12f816629e9b20` and `352616497e0abc0535fd6abccb181563c45518daf7c43dd4e394baba210b4a74`. Earlier papers are linked by their [searchable copies](../text/cubic/). Use the [catalog](../catalog.csv) to locate the originals when text extraction obscures a formula.

From the repository root, run `python3 -B -m unittest discover -s checks -v` with assertions enabled. The additional tests cover the following finite calculations.

- [All degrees](../checks/test_all_degrees.py) compares coefficient formulas and recurrences and checks the conductor-11 examples.
- [Dyadic table](../checks/test_dyadic.py) checks 8,688 active residue cases and the boundary triples. [Sign profiles](../checks/test_sign_profiles.py) checks the two-curve example and the nine weights at 3.
- [Mirror sieve](../checks/test_mirror_sieve.py) and [nested conductor sieve](../checks/test_points_sieve.py) evaluate lower sums with exact rational arithmetic.
- [Twist configurations](../checks/test_twists.py) checks the finite symplectic cases and binomial bounds. [Resolvent images](../checks/test_resolvents.py) checks subgroups, covariance and contraction constants.

These tests assume the specified arithmetic inputs. None estimates an actual limiting density by sampling fields.

# Lean 4.34.1 · Joint arithmetic and probability checks

This feature branch combines [the arithmetic bridge](https://github.com/KyleJKistner/ecpoints/tree/6cd21aefef4e097232519d21b4bfbb37323e2fb2/formalization/lean4341) with [Antigravity’s analytic branch](https://github.com/KyleJKistner/ecpoints/tree/95a1800fa1a7be20a458e5882c13ffbec33258e8/formalization/lean4341). All 22 analytic modules have the original Git blob hashes.

```sh
python3 -B prepare.py --sha
lake exe cache get
lake build +Added:olean +Bridge:olean +Bridge.JointTest:olean
lake env lean --trust=0 -DwarningAsError=true JointAudit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Added Bridge Bridge.JointTest
```

The joint replay checks 2,305 modules and 54,710 distinct safe declarations, including 27,821 theorem entries with generated helpers. These totals include the bridge. The kernel replay reported only `propext`, `Classical.choice` and `Quot.sound`.

<details>
<summary>16 unsafe recursion helpers skipped by the replay</summary>

* `Selmer.Translation.word._unsafe_rec`
* `Selmer.ContinuousTail.argFilter._unsafe_rec`
* `Selmer.ContinuousTail.reindex._unsafe_rec`
* `Selmer.ContinuousTail.Args._unsafe_rec`
* `Selmer.ContinuousTail.internal._unsafe_rec`
* `_private.Selmer.ExcisionTraceProcyclic.0.Selmer.ExcisionTrace.Procyclic.partialSum._unsafe_rec`
* `Selmer.Drift.factor._unsafe_rec`
* `Selmer.Line.Poisson.Series.term._unsafe_rec`
* `ECPoints.Conductor.listDirichletConv._unsafe_rec`
* `ECPoints.Conductor.HaarFinite.rowDiff._unsafe_rec`
* `ECPoints.Conductor.dirichletInv._unsafe_rec`
* `ECPoints.Conductor.listCauchyConv._unsafe_rec`
* `ECPoints.Conductor.listDirichletConvC._unsafe_rec`
* `ECPoints.Conductor.listCauchyConvC._unsafe_rec`
* `ECPoints.Curve.Sampling.Moments.Counts.Tilt.decay._unsafe_rec`
* `ECPoints.Exclusion.PrimeIdeals.Scalar.Input.budget._unsafe_rec`

</details>

* [Primitive.all_codes](Bridge/PowerMarkedPresentation.lean) gives one presentation at every precision for each marked character. [Primitive.simultaneous](Bridge/PowerCanonical.lean) supplies a common matrix for quiet variations.
* [canonical_iff_realized](Bridge/HaarFiniteRealization.lean) compares the canonical action with all realizations carrying the prescribed inverse rotation. [Statement](Bridge/Statement.lean) also allows an arbitrary module action. Its universal law implies the realized version. No converse is claimed.
* [realized_of_three](Bridge/HaarFiniteThree.lean) is **conditional** on residual tightness, elementary mixed differences and cyclic signed moments. The current reductions below need fewer inputs.
* [stability_of_exposure](Bridge/PowerExposureInputs.lean) gives simultaneous stability and the realized joint law from two arithmetic inputs, the exposure counts and the mixed switch tests. [realized_of_exposure](Bridge/CyclicDiscRank.lean) additionally accepts signed moments, the integer-exponent estimate from [Smith II, Theorem 1.1](https://arxiv.org/pdf/2207.05143#page=2), or bounds at arbitrarily large real exponents. None of these rank inputs is proved here.

### Current proof boundary

* [stability_of_ideals](Bridge/PowerTrialStability.lean) derives simultaneous stability and the realized joint law from a prime-ideal estimate at every fixed degree. The [degree bound](Bridge/ProcyclicTiltDegreeCurveFree.lean) covers both residual cases for all odd primes. The alternative `stability_of_classes` takes single-class estimates instead.
* [realized_of_prime_and_smith](Bridge/PowerTrialRealized.lean) also gives the cyclic average under a normalized [outside-Selmer moment estimate](Bridge/CommonHistoryOutsideNormalized.lean). The prime and moment estimates are hypotheses in this snapshot. The cyclic conclusion also follows from any of the rank bounds in `RankInput`.
* The [fixed-degree prime law](Bridge/PowerLOSClass.lean) combines sparse exceptional fields with a uniform single-class Frobenius estimate. Compare [Lemke Oliver and Smith, Theorem 1.9](https://arxiv.org/pdf/2405.08383#page=3) and [Theorem 6.7](https://arxiv.org/pdf/2405.08383#page=39). The distribution theorems remain external. [Scalar induction](Bridge/PowerReplacementCommonInduction.lean) converts signed counts on subfields to the input of `stability_of_ideals`. The [prime-ideal comparison](Bridge/PowerReplacementRationalError.lean) makes the error from prime powers and ramification explicit.
* [redrawEquiv](Bridge/PowerCellActual.lean) identifies each ready record with its exact product of choices. [Pair.trials](Bridge/PowerPairTrial.lean) charges bad prefixes to both completed conductors. [offer](Bridge/PowerTrialOffer.lean) gives a success probability from the screened count margin. [Adaptive search](Bridge/CommonHistoryAdaptivePrime.lean) turns successful searches into the required prime trials. [Sites.prepared](Bridge/PowerTrialUniformity.lean) combines the estimates over the marked sample, removing the separate mixed-switch hypothesis.

* [Thin.marked](Bridge/PowerThinMarked.lean) discards all draws occupying an interval with too few rational primes. The total [reciprocal prime cost](Bridge/PowerThinSum.lean) is at most 2/log X. On retained intervals the [same prime-counting center](Bridge/PowerThinScale.lean) works for both counts. The [uniform screened bound](Bridge/PowerLOSUniform.lean) applies to support products up to X².
### Marked sampling and the proof boundary

* [Simultaneous counts and sampling](Bridge/HaarFiniteGoodSample.lean) apply to the original marked characters with their actual conductor cutoff. The conclusion includes the two width counts, the three sampling cuts, the conditional product law and an occupied full-projection silent site. [The exceptional set](Bridge/PowerBadConductor.lean) handles the wild prime.
* [The silent-site calculation](Bridge/PowerSiteArithmetic.lean) reduces a conditional reading to two cumulative prime estimates. [The prefix bound](Bridge/PowerReplacementCeiling.lean) keeps every tested conductor divisor within the sample cutoff. [The load bound](Bridge/PowerReplacementSilentPaid.lean) handles the coprime-image case on sufficiently accurate good draws. The [coprime reduction](Bridge/PowerLOSApplication.lean) supplies these estimates from the rational counting law.
* [The exposure tree](Bridge/ProcyclicTiltTreeLimit.lean) gives a tightness criterion with conditional total variation bounds. [Exposed support](Bridge/CommonHistoryExposed.lean) and [the packet test](Bridge/CommonHistoryMatrix.lean) identify which switch data are known at each stage. [A retained basis](Bridge/CommonHistoryLevel.lean) ties those tests to the geometric presentation.
* [stability_of_marked](Bridge/PowerMarkedStability.lean) requires the residual tests and mixed switch estimates. [realized_of_marked](Bridge/PowerMarkedStability.lean) also requires a rank moment input for the cyclic average. These conclusions remain conditional.

## Applying this integration

* [The conductor–discriminant identity](Bridge/CyclicDiscLower.lean) and [field_transfer](Bridge/CyclicDiscRank.lean) identify the average of every top-field statistic on cyclic degree-p markings of conductor at most X with its average on fields of absolute discriminant at most X^(p−1), for odd p and X ≥ 0.
* [marked_full_count](Bridge/HaarFiniteMarkedWidths.lean) proves convergence in probability of normalized inertia counts on the original marked sample for a specified nontrivial cyclic subgroup and width, excluding p and an arbitrary fixed finite set. [Logarithmic Chebotarev](Bridge/ProcyclicHarmonicChebot.lean) uses 31 additional locked OpenAI sources.

* [The exact conductor](Bridge/HaarFiniteCharacters.lean) gives an all-character counting formula. [Removing nonsurjections](Bridge/HaarFiniteOntoDensity.lean) preserves asymptotic event probabilities, even when the event varies with the cutoff. [Bounded tests](Bridge/HaarFiniteMarkedLimit.lean) have the analogous comparison.
* [Divisibility](Bridge/ConductorDivisibility.lean) and [label frequencies](Bridge/HaarFiniteLabelFrequency.lean) handle single primes and pairs in the central range. They bound sampling frequencies before the residual Selmer conditions are imposed.
* [Jet coefficients](Bridge/HaarFiniteJetFrobenius.lean) express a mixed test through a prescribed Frobenius pattern. [The array comparison](Bridge/HaarFiniteRealizedPrepared.lean) retains an actual arithmetic presentation.

* [simultaneous_supported](Bridge/HaarFiniteSupported.lean) permits Frobenius variation at unramified places outside the chosen support. [realized_profile](Bridge/PowerProfile.lean) identifies the residual dimension from the retained profile.
* [tight_of_counts](Bridge/PowerTight.lean) gives a width-one route from stopped exposure counts to tightness. In that alternative the required arithmetic partitions and frequency estimates are still hypotheses.
* [The weighted conductor asymptotic](Bridge/ConductorDirichlet.lean) and [the tame counts](Bridge/HaarFiniteTame.lean) supply the counting model. [The surjectivity calculation](Bridge/HaarFiniteCounted.lean) retains the original sample denominator.
* [Marked Kronecker–Weber](Bridge/HaarFiniteKW.lean) and [the marked sieve](Bridge/HaarFiniteSieve.lean) hold for the finite nontrivial abelian p-groups in this theorem. The sieve no longer needs an external hypothesis.
* [The switch expansion](Bridge/HaarFiniteExpansion.lean) gives the quotient matrix evaluated on every mask. Identifying the mixed coefficients with the required arithmetic tests remains necessary.
* [The width-two bound](Bridge/PowerWideTight.lean) applies to mixtures of exposure histories, given the one-class test, the rank budget, a comparison on profiles and small discarded mass.
* [The assigned-label bound](Bridge/PowerAssignedPlan.lean) derives the profile comparison on the actual marked sample from finite encodings. The table error is the sum of original missing mass, root-mean-square resampling costs and discarded histories.
* [Marking invariance](Bridge/CyclicFibres.lean) and [the field sample](Bridge/CyclicFields.lean) identify the conductor average of every top-field statistic with its unmarked counterpart.

## Arithmetic bridge and individual tests

[Coordination and ownership](https://github.com/KyleJKistner/ecpoints/issues/1) · [Target theorem](../selmer/paper/image-removal.tex#L3-L12) · [Archived 4.19 project](../selmer/lean)

This branch combines [rank-test](https://github.com/KyleJKistner/ecpoints/tree/f05f520401584025ff350feb588d379775d3547e/formalization/lean4341) and [prime-power](https://github.com/KyleJKistner/ecpoints/tree/e69e68abd122183b0278e8a1d200cf597626a20a/formalization/lean4341) and proves the Weil pairing normalization. Run from this directory with Lean 4.34.1, Git and Python 3.

```sh
python3 -B prepare.py
lake exe cache get
lake build +Added:olean +Bridge:olean
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Added Bridge
```

Use `python3 -B prepare.py --local /path/to/openai-math` with an existing checkout. Preparation verifies SHA-256 for the 657 selected [OpenAI sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) in `OAI.lock`. These stay under ignored `upstream/`. The optional conditional comparison is `lake build +OAI.NumberTheory.ShaAV.Selmer.Conclusion:olean`. Run the optional larger target below to include the full Sha theorem.

## Original Selmer library

For a port-only checkout, run the following commands from this directory.

```sh
python3 -B port.py
lake exe cache get
lake build +Selmer:olean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Selmer
```

[port.py](port.py) hashes the 433 [original modules and import root](../selmer/lean), applies [Selmer.patch](Selmer.patch) to a temporary copy and checks the new tree. The patch touches 166 modules. Local output goes to ignored `port/`. Repeating the command verifies existing files and refuses mismatches. Keep both the archive and generated files unchanged. Put new work under `Bridge/` and import only the required modules.

[Replay.lean](Replay.lean) imports the requested roots, replays all safe project declarations against their dependencies and traverses their axiom dependencies. It rejects new axioms and accepts only `propext`, `Classical.choice` and `Quot.sound`. It lists skipped unsafe and partial declarations and rejects skipped theorems. Use `Bridge` or `Selmer Bridge` in place of `Selmer` for a different scope, after building the requested targets. Archive files still emit linter and deprecation warnings under 4.34.1.

## What is checked

- [FiniteLevel](Bridge/FiniteLevel.lean) proves the image of the map from level pⁱ to OpenAI’s infinite Selmer group is the subgroup killed by pⁱ. Its kernel is the Kummer image of rational p-primary torsion. The proof imports the actual [multiplication theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Pow/Points.lean#L149) and needs no Sha finiteness.
- [Geometric](Bridge/Geometric.lean) packages the action on `A.Point (AlgebraicClosure K)`, locally constant orbits, divisibility and finite torsion for `A : SAV.AbVar k`. These are inputs to [TateData](../selmer/lean/Selmer/FrameTate.lean#L18-L27).
- [PointCount](Bridge/PointCount.lean) gives the size of M/nM for finitely generated abelian M with the torsion correction. [LiftProfile](ECPoints/LiftProfile.lean) counts full-order directions.

## Rational elliptic curves

For `E : WeierstrassCurve ℚ` with `[E.IsElliptic]` and `p : Nat.Primes`, use `import Bridge.Twist` and `open ECPoints.Tate`.

| Name | Verified content |
|---|---|
| [data, residual_action](Bridge/Tate.lean) | The archived `TateData` on actual geometric points, with the Galois action on E[p]. Uses [OpenAI’s realization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/XL/Reef/Tate.lean#L147-L162) and [p-adic coefficients](Bridge/Scalars.lean). |
| [levels, perfect](Bridge/Weil.lean) | Compatible alternating forms at every p-power level with trivial radical and cyclotomic multiplier. |
| [coordinates, matrix, integral, determinant](Bridge/Integral.lean) | One linear equivalence for the full tower. It recovers the OpenAI representation and determinant pairing. The action has cyclotomic determinant in any basis. |
| [simultaneous](Bridge/Norm.lean) | Applies the original [norm_family](../selmer/lean/Selmer/FrameNormSigned.lean) to this curve. The tuple transport formula is unconditional given the displayed coefficient and character inputs. See [Presentations](../selmer/lean/Selmer/FramePresentations.lean) for the nested arithmetic conditions. |
| [standard](Bridge/Model.lean) | `ECPoints.Coef.standard p k` constructs the coefficient ring at order p^(k+1). It [completes the cyclotomic integers](Bridge/Cyclotomic.lean) at ζ − 1, extends [conjugation](Bridge/Involution.lean), and proves the required [uniformizer and completeness properties](Bridge/Completion.lean). |
| [unique_frame](Bridge/Twist.lean) | At prime order, a locally constant character determines a unique frame with the two prescribed columns. The same frame gives tuple transport for every finite switch family. This conclusion requires no local site or cup-product tests. |
| [presentation](Bridge/Twist.lean) | Supplies the concrete curve, ring and forms to the conditional presentation at positive precision m ≤ (p − 1)r. |

The default arithmetic replay checks 1,281 project modules with 33,666 distinct safe declarations and 18,974 theorem entries, including generated helpers. The replay prints eight skipped unsafe helpers and checks that every matching base theorem has the same body before replaying it under a fresh name.

## One curve in both libraries

Use `import Bridge.SchemeTate` and `open ECPoints.Curve`. For any field k and `E : WeierstrassCurve k` with `[E.IsElliptic]`, [variety](Bridge/Variety.lean) gives a `SAV.AbVar k`. It uses the [OpenAI scheme realization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/EC/AV.lean#L68-L99).

| Name | Verified content |
|---|---|
| [points](Bridge/Variety.lean) | `(variety E).Point K ≃+ Pt (E.map (algebraMap k K))` for every field extension. |
| [points_map, points_act](Bridge/Points.lean) | The identification commutes with every field embedding over k and with the action of the absolute Galois group. |
| [points_onto_iff, points_rank](Bridge/Points.lean) | Surjectivity of the point map and the integral rank transfer separately. |
| [schemeData, schemeLevels, scheme_perfect](Bridge/SchemeTate.lean) | For k = ℚ the archived interfaces hold on the geometric point group used by SAV. This uses the same representation and forms as above. The identification respects Galois action and multiplication by p at each level. |

## Geometric Weil pairing

[Canonical](Bridge/Canonical.lean) identifies both archived forms with the [geometric Weil pairing](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/EC/WeilProof.lean). The grid determines the primitive root at each level. Use `ECPoints.Canonical.normalization` for `Tate.data` and `scheme_normalization` for `Curve.schemeData`. The exponents are the archived pairing values via a bijective coefficient map. `root_action` gives the cyclotomic action. `primitive_tower` and `change_level` prove compatibility under lowering precision by any number of levels, as needed in [paired.tex](../selmer/paper/paired.tex#L34-L37).

## Prime-power characters

Use `import Bridge.Power` and `ECPoints.Tate.at_power` for a rational elliptic curve and order n = p^(a+1). The level must satisfy 0 < m ≤ φ(n)r. The theorem gives both the [point presentation](../selmer-audits/PowerNorm.lean) and its [finite-test form](extensions/PowerCertificate.lean) with the actual coefficient ring and Tate data.

The frame is constructed before the site witnesses. The conclusions about simultaneous matrices still depend on those witnesses, duality, and the other hypotheses inside `ForFrame` or `CheckedFrame`. At prime-power order check m > p^a for injectivity of all character readings when there is at least one switch. For instance, at order 9 the readings of 0 and 3 coincide at m = 2 and m = 3.

[Preparation](audits.py) applies [a separate patch](Extensions.patch) to 14 existing [audits](../selmer-audits), verifies the result in ignored `audit-port/`, and uses [11 further modules and their import root](extensions/). The opening commands replay all 25, the full archive and the default bridge together.

## Stability and finite Selmer levels

The default build includes [SelmerCount](Bridge/SelmerCount.lean), [RankTest](Bridge/RankTest.lean), [Displacement](Bridge/Displacement.lean) and [Stability](Bridge/Stability.lean). It proves the Kummer count, the rank test under finite generation and finite Sha, and the deterministic descent in [stablepoints.tex](../selmer/paper/stablepoints.tex). With unchanged rank and torsion, new points modulo old points inject into additive characters of the Galois group valued in old points. This includes nonabelian groups.

For the unconditional number-field results use the larger target. It adds 5,391 sources from the same commit through [ShaAV.lock](ShaAV.lock). It imports [SAV.cor10](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV.lean#L18-L19), `SAV.mordellWeil` and `SAV.afterBaseChange`.

```sh
python3 -B prepare.py --sha
lake exe cache get
lake build +Added:olean +Bridge:olean +Bridge.SignedTest:olean
lake env lean --trust=0 -DwarningAsError=true RankAudit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Added Bridge Bridge.SignedTest
```

Use `import Bridge.InertiaTest` and `open ECPoints.Curve`.

* [corank_eq](Bridge/CurveRank.lean) equates the Selmer corank to the integral rank of the actual Weierstrass point group over every number field extension.
* [rank_le_iff](Bridge/Simultaneous.lean) says that rank at most r is equivalent to finding a j ≥ 0 for which the ratio of the two successive finite Selmer sizes at q^(j+1) and q^j is strictly below q^(r+1). Here q is any prime. The level j can depend on the field.
* [finite_witness](Bridge/Simultaneous.lean) applies when L/K is Galois with p-group and E(K)[p] = 0. Simultaneous stability over all intermediate fields is equivalent to unchanged torsion at the top and the above witness there with r = rank E(K). The [Stable](Bridge/Simultaneous.lean) conclusion includes surjectivity on points, equality of ranks and Selmer coranks at every prime, and finiteness of Sha. It does not assert equality of Sha groups.

## Passing to a family

For an elliptic curve over ℚ and a positive integer d, [finite_bound](Bridge/BoundedTorsion.lean) controls the torsion over every Galois extension of exponent dividing d. [outside](Bridge/Descent.lean) gives one finite list of cyclic degree-p fields to avoid. This list works for all finite Galois p-extensions of that exponent, including nonabelian groups. The [good reduction step](Bridge/GoodReduction.lean) uses the internal OpenAI lemma `Reef.link` via `import all` at the pinned revision.

Assume the [ordinary irreducibility](Bridge/Residual.lean) of E[p]. By [outside_iff](Bridge/Descent.lean), away from this list, stability at every intermediate field is equivalent to unchanged top rank. For nonnegative weights, if the weight of extensions containing each fixed cyclic degree-p field tends to zero, [same_frequency](Bridge/Density.lean) gives equivalence of the two limits for every value c. A counting theorem is still needed to establish this hypothesis for a chosen family.

## Removing the residual assumption from descent

Use `import Bridge.InertiaTest`. All results here concern elliptic curves over ℚ. The implication from a rank bound to point stability does not require an irreducible residual representation.

* [exact_obstructions](Bridge/DivisionFields.lean) gives a finite list T depending only on E and d > 0. For any Galois extension F in the chosen algebraic closure of exponent dividing d, E(ℚ) is saturated in E(F) exactly when F contains no field on T. Saturated means that if a nonzero integer multiple of a point is rational, the point itself is rational. The proof first excludes [new torsion](Bridge/TorsionFields.lean), then tests [division points](Bridge/Division.lean) modulo E(ℚ). It proves existence of T.
* [throughout](Bridge/DivisionFields.lean) applies to a finite F avoiding T. For each intermediate J separately, unchanged rank over J is equivalent to `Stable E ℚ J` and to a finite Selmer witness over J. This remains true when the top rank grows. [uniform_iff](Bridge/DivisionFields.lean) gives the single test at F for simultaneous stability. Neither statement bounds the degree in terms of d.
* [ramified_iff, generated_test](Bridge/InertiaTest.lean) give a different sufficient condition without a field list. For every rational prime p, take the images of inertia at all other good primes, with conjugates. These must [generate](Bridge/Ramification.lean) the Galois group. It suffices that each member of a generating set belongs to inertia at two distinct good primes. The primes may depend on the generator. This extends the division-point argument in [Mazur and Rubin, p. 25](https://arxiv.org/pdf/1503.04642#page=25).

## Marked families

Fix a finite group G and a finite generating set. Give each Galois field a marking and nonnegative weights. Suppose each generator occurs in inertia outside any fixed finite set with missing weight tending to zero. [saturation_error](Bridge/MarkedFamily.lean) gives vanishing weight of failures of saturation. [marked_frequency](Bridge/MarkedFamily.lean) identifies the limiting weights of unchanged rank and simultaneous stability. This uses [OpenAI’s inertia theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/RankCircuits/XL/Seed/Nest.lean#L206-L210).

[conductor_frequency](Bridge/MarkedFamily.lean) reduces that hypothesis to `Marked.Covered`. Its [sieve](Bridge/Sieve.lean) uses fixed primes q ≡ 1 modulo m, the scale limit D(X/q)/D(X) → 1/q and two exact local counting identities. D may include nonsurjections. The sample weight of avoiding finitely many local marks must be bounded by a constant times the corresponding fraction of D. The proof uses [prime reciprocal divergence](Bridge/PrimeReciprocal.lean) and [single-prime deletion](Bridge/Dilation.lean). For the family in [abelian.tex](../selmer/paper/abelian.tex#L128-L202), the conductor parametrization, total count and comparison with the marked sample still need to be supplied.

The combined replay above checks 1,455 project modules with 38,322 distinct safe declarations and 20,639 theorem entries, including generated helpers. It skips eight unsafe helpers. These totals include the default replay.

## Residual image and width-two steps

* [Shear](Bridge/Shear.lean) derives both elementary shears from an irreducible plane action and an order-p image element. `ResidualImage.image_dichotomy` also takes determinant surjectivity, a split involution in the chosen basis and odd characteristic.
* [Leading](Bridge/Leading.lean) computes the divided cocycle on the actual integral representation in the cyclotomic model. Given residual identity at both elements, `Leading.effective_graph` identifies its evaluated image with the graph of the reduced label. `graph_average` pushes the uniform prime-power label law to uniform scalar graphs. Matching this evaluation model to local cohomology still requires arithmetic input.
* [OneClass](Bridge/OneClass.lean) needs only a separate upper bound on the probability that each nonzero old class vanishes. It suffices to have probability at most `(1+4(q−1)/45)/q²` on each good history, where q is the residue field size. `localization` uses a two-dimensional isotropic relaxed image and permits arbitrary labels. [Survival](Bridge/Survival.lean) iterates on finite weighted histories. For initial height at most r and j ≥ r, the tail at n is at most the discarded mass plus `(13/2)·2^(−n)` times the starting mass. This is a bound on the tail. Computing the full transition law requires more input.

## The geometric residual representation

For a rational elliptic curve, odd p and irreducible E[p], [CurveImage](Bridge/CurveImage.lean) proves the image alternatives in a basis diagonalizing complex conjugation. `Curve.silent_abelian` finds a single element without nonzero fixed p-torsion that acts trivially on every abelian quotient. It uses the OpenAI diagonalization and cyclotomic determinant.

[CurveJoint](Bridge/CurveJoint.lean) gives vanishing of the first cohomology of the joint image with an abelian quotient. For independent classes in the archive's continuous cohomology, `Curve.geometric_joint_values` realizes prescribed geometric p-torsion values using one group element acting trivially on E[p] and every abelian quotient. This proves the group-theoretic input to sampling.

## Width-two transitions at arbitrary height

1. [PairTests](Bridge/PairTests.lean) reduces the comparison to single vanishing and simultaneous vanishing for independent pairs. Uniform-model probabilities are q⁻² and q⁻⁴. [PairRank](Bridge/PairRank.lean) recovers the rank distribution by quadratic interpolation of the normalized kernel size. For any test bounded by 1 the error is at most `PairRank.cost q * ε`, independent of height.
2. [Cells](Bridge/Cells.lean) transfers these bounds to the next height under the two local plane hypotheses and uniform label averaging.
3. [Mixing](Bridge/Mixing.lean), [Weights](Bridge/Weights.lean) and [Stationary](Bridge/Stationary.lean) prove the contraction, parity weights and convergence rate of the archived walk.
4. [Path](Bridge/Path.lean) proves `Path.residual_law` for finite histories. From height h with N total width, the error on any rational [0,1]-valued test is bounded by the sum of the step errors, the discarded probability and `(q^h+q+1)/((q²−1)q^N)`. The target has parity h+N. No dimension cutoff occurs.

## Recording fields

[CurveRecord](Bridge/CurveRecord.lean) realizes the uniform pair tests on each attained fibre in the finite group model. [CurveField](Bridge/CurveField.lean) constructs the Galois extension of ℚ attached to locally constant data. [CurveTower](Bridge/CurveTower.lean) identifies the torsion and cyclotomic fields. For odd p, irreducible E[p] and p not dividing the residual image order, two independent continuous classes require degree exactly |Δ|p⁴ over each cyclotomic level. Here Δ is the mod-p determinant kernel. Prime equidistribution and ramification estimates remain separate inputs.

## Local scalar tests

[Probe](Bridge/Probe.lean) and [Restriction](Bridge/Restriction.lean) detect each plane-valued cohomology class by a pair of additive characters. [LocalFields](Bridge/LocalFields.lean) realizes the two stabilizers over ℚ_q for the actual curve and proves a degree bound of (p²−1)(p−1) per field, including q=p. [ProbeColumns](Bridge/ProbeColumns.lean) converts separating scalar tests into columns for prescribed positive rows. [ProbeCup](Bridge/ProbeCup.lean) applies them to the existing local cup product. The arithmetic hypotheses are the scalar character tests and projection formula in `Frame.Columns`.

## Local duality at the residual prime

For every rational elliptic curve and every prime p, [CurveLocal](Bridge/CurveLocal.lean) proves `Curve.cup_at_p` and `Curve.finite_at_p` for the continuous cochains in the supplied archive. The form is the alternating determinant in any plane coordinates. `Curve.local_cycl` identifies the two cyclotomic characters.

* [LocalCup](Bridge/LocalCup.lean) uses the [OpenAI top-degree duality theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/Def/LocalDuality.lean#L182-L222). A class in the left radical gives a twist of the direct sum with the Tate line. Vanishing cups lift every 1-cocycle, so the inclusion is injective in degree two. The resulting retraction splits the twist and makes the class a coboundary.
* [LocalScalar](Bridge/LocalScalar.lean) identifies both H² quotients on representatives. `Curve.atPLine` gives one coordinate. For every injective coordinate, `Curve.perfectAtP` gives a linear equivalence with the dual and `Curve.cross_at_p` gives the [requested columns](extensions/HalfLocal.lean) for any positive subspace.

## All finite places

[AllPlaces](Bridge/AllPlaces.lean) allows the local prime q to vary independently of p. It uses the continuous archive cochains for the restriction of E[p] to the absolute Galois group of ℚ_q. Good reduction, irreducibility and oddness are unnecessary here.

| Result | Conclusion |
|---|---|
| `Curve.cup_at`, `Curve.finite_at` | Injectivity of the actual local pairing and finiteness of H¹. |
| `Curve.localLine` | Local scalar H² is a line over the prime field. |
| `Curve.perfectAt` | Every injective coordinate on this line gives an equivalence of H¹ with its dual. |
| `Curve.cross_at` | The columns of [HalfLocal](extensions/HalfLocal.lean) exist for any prescribed positive subspace. |

For reuse, [LocalCup](Bridge/LocalCup.lean) now accepts a `TateTarget`. `LocalCup.ofBase` supplies it from the original p-adic result and `LocalCup.ofField` from the two-prime result. The general argument uses [a patch](LocalDuality.patch) to four [OpenAI modules](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence) under [Apache 2.0](OpenAI-LICENSE.txt). The [preparer](local_duality.py) verifies the original and derived [digests](LocalDuality.lock), writes only ignored copies under `Bridge/Two*.lean` and preserves existing edits. The local power index contributes the base degree when p=q and zero to the exponent otherwise. This change is carried through the norm argument, the H² bound and top-degree duality.

## Fields used in the prime estimates

[CurveDescent](Bridge/CurveDescent.lean) descends every intermediate field of degree prime to p over the cyclotomic base into its compositum with the residual torsion field, including nonnormal intermediate fields. [CurveInertia](Bridge/CurveInertia.lean) identifies unramifiedness on inertia and on ideals. [CurveDiscriminant](Bridge/CurveDiscriminant.lean) bounds the absolute discriminant of any field of degree at most d, unramified outside S, by (d! × ∏ q in S)^d.

[CurveRadical](Bridge/CurveRadical.lean), [CurveModes](Bridge/CurveModes.lean) and [CurveRelative](Bridge/CurveRelative.lean) add one rational radical for each Fourier mode. `Curve.Record.Mode.recording` uses the residual and class ramification conditions to bound degrees, support and discriminants. For odd p and bounded cyclotomic level, `Mode.exceptional` gives a uniform threshold for the quadratic gap from the individual inequalities β < 1.

## Euler formula away from p

For any rational elliptic curve, odd p and finite prime q ≠ p, [Curve.euler_away](Bridge/CurveEuler.lean) gives

$$\dim H^1(\mathbf Q_q,E[p])=2\dim H^2(\mathbf Q_q,E[p]).$$

[The comparison](Bridge/EulerTail.lean) identifies the archive’s continuous second cohomology with the one in the OpenAI local theory. [EulerRank](Bridge/EulerRank.lean) computes the dimension after dividing continuous cocycles by coboundaries. The [character calculation](Bridge/EulerLines.lean) uses the two characters on an open subgroup fixing the roots of unity. The [irreducible argument](Bridge/EulerReadings.lean) rules out nonzero restriction by the invariant character from absolute degree. [EulerPlane](Bridge/EulerPlane.lean) also handles reducible local representations by additivity. Running `prepare.py` upgrades the hash-verified prior `TwoUpper.lean` automatically and rejects edited copies.

## Silent sampling at 3

For full residual image let K be the cyclotomic field of level p^h and take p^k-th roots of a finite set B of rational primes, 1 ≤ k ≤ h. [RadicalFields](Bridge/RadicalFields.lean) proves the radical field and K(E[p]) intersect in K for p ≥ 5. At 3, [ThreeCriterion](Bridge/ThreeCriterion.lean) characterizes full image by the absence of a rational root of the 3-division polynomial and a noncube discriminant.

For p = 3 the intersection is [K(∛Δ)](Bridge/CommonCubic.lean) of degree three over K precisely when B contains every prime whose discriminant exponent is nonzero modulo three. [Omitting one](Bridge/SilentSupport.lean) gives intersection K. In the cubic case [m independent silent draws](Bridge/SilentCurve.lean) from the finite group, m ≥ 1, give total variation distance 2/(3·5^m) from the uniform label law. Otherwise the distance is zero. When each independent input is within ε of the exact law, `silent_replacement` gives the upper bound 2/(3·5^m) + 5ε/4.

[Example37](Bridge/SilentExample.lean) verifies the curve y² + y = x³ − x directly, including full image, Δ = 37 and distance 2/15 for one draw with 37 in B. The analytic estimate needed to sample actual primes is separate.

## Euler formula at every finite prime

In [EulerAll](Bridge/EulerAll.lean), `Curve.euler_at` and `Curve.euler_fixed` give, for every rational elliptic curve, odd prime p and finite prime q,

$$\dim H^1(\mathbf Q_q,E[p])=2\bigl(\dim H^2(\mathbf Q_q,E[p])+[q=p]\bigr)
=2\bigl(\dim E[p]^{G_{\mathbf Q_q}}+[q=p]\bigr).$$

These spaces use the continuous cochains of the archive. For the new case q = p, the following are the reusable steps.

1. [EulerHere](Bridge/EulerHere.lean) proves `Classes.coprime` in every finite dimension for residual image of order prime to p. [Transfer](Bridge/Transfer.lean) and [LocalRead](Bridge/LocalRead.lean) identify H¹ by restriction to the joint kernel of the action and the Tate line.
2. [KummerClasses](Bridge/KummerClasses.lean) turns OpenAI’s Kummer witnesses into an equivariant quotient of the local multiplicative group. [LocalLattice](Bridge/LocalLattice.lean) embeds an integer summand and a regular p-adic lattice with finite index, using a scaled normal basis and the p-adic exponential.
3. [EquivariantIndex](Bridge/EquivariantIndex.lean) proves the finite-index correction, including p-torsion. [UnitDefect](Bridge/UnitDefect.lean) counts the three terms. [HomTrace](Bridge/HomTrace.lean) reverses the equivariant maps over the prime field.
4. For an irreducible plane, an image of order divisible by p would contain SL₂. A [double commutator](Bridge/LocalQuaternion.lean) would act as −I. [LocalGrade](Bridge/LocalGrade.lean) excludes this using inertia and the norm filtration, including at 3. [LocalPrime](Bridge/LocalPrime.lean) finishes this case. [Additivity](Bridge/EulerPlane.lean) handles a reducible plane.

## From local points to the positive condition

For a rational elliptic curve E and finite primes p and q, [CurveKummer](Bridge/CurveKummer.lean) uses the actual points over ℚq and its algebraic closure. [KummerExact](Bridge/KummerExact.lean) identifies the kernel and image of the connecting map. [KummerRank](Bridge/KummerRank.lean) puts the image in the archive’s local H¹. For every p and q the quotient E(ℚq)/pE(ℚq) is finite. Its [positive cohomology](Bridge/KummerCondition.lean) is additively equivalent to this quotient.

For odd p, `Curve.kummer_half_iff` proves exact half dimension is equivalent to the following point index.

$$\#(E(\mathbf Q_q)/pE(\mathbf Q_q)) = p^{[q=p]} \#E(\mathbf Q_q)[p].$$

The statement `Curve.condition_good_iff` reduces the archive’s goodness condition for this complex to vanishing of cup on its image. Both inputs are proved below.

## Unramified classes and the recording field

[UnramifiedPlace](Bridge/UnramifiedPlace.lean) computes the dimension of unramified H¹ as the dimension of invariants, including ramified actions. It uses the presentation by inertia invariants modulo Frobenius minus identity in [UnramifiedRank](Bridge/UnramifiedRank.lean). The result holds also for number field decomposition groups.

For odd p ≠ q, [UnramifiedCurve](Bridge/UnramifiedCurve.lean) identifies this subspace with its own orthogonal complement. Any good positive image containing it therefore equals it. At q = p, the unramified image is one dimension short of half. The comparison with the point condition below assumes good reduction and q ≠ p.

At Frobenius acting trivially on E[p], [UnramifiedRecord](Bridge/UnramifiedRecord.lean) proves that localization rank agrees with the existing finite evaluation test on any subspace restricting to unramified classes. It also supplies the equivalence with unramifiedness of the recording field at good primes away from p.

## Local Kummer self-duality

For a rational elliptic curve E, primes p and q and any basis of E[p], let W be the actual image of E(ℚq)/pE(ℚq) in continuous H¹(ℚq,E[p]).

| Checked statement | Scope |
|---|---|
| [`Curve.kummer_rank`](Bridge/KummerHalf.lean) | dim W = dim E(ℚq)[p] + [q = p], all p and q. |
| [`Curve.kummer_primitive`](Bridge/KummerIsotropic.lean) | An explicit existence proof of a continuous primitive for the cup of two Kummer cocycles, all p and q. |
| [`Curve.kummer_good`](Bridge/KummerIsotropic.lean) | The positive complex above satisfies the archive’s cochain condition, all p and q. |
| [`Curve.kummer_perp`](Bridge/KummerIsotropic.lean) | W equals its orthogonal complement under the local cup for odd p and every q, including p and bad reduction. |
| [`Curve.kummer_eq_unramified`](Bridge/KummerGood.lean) | At a prime q ≠ p of good reduction, W is precisely the unramified subspace. One finite exceptional set works for all p away from q. |

The [point index](Bridge/LocalPointIndex.lean) uses strict differentiability at infinity and compactness. The [theta lift](Bridge/ThetaLift.lean) translates quotients of OpenAI’s chord functions. Their commutator gives the Weil pairing. [Base change](Bridge/ThetaMap.lean) uses the pinned `EC.wf_map` and `EC.comm_map` proofs. The [resulting cochain](Bridge/ThetaCochain.lean) takes values in units. [Hilbert 90](Bridge/ThetaNinety.lean) descends the coboundary to the Tate line.

The arithmetic statement is classical. Compare [Poonen and Rains, Corollary 4.6 and Propositions 4.8 and 4.10](https://arxiv.org/pdf/1009.0287#page=16). The Lean proof uses the commutator convention of the pinned [OpenAI pairing](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/EC/Pairing.lean). Here the orthogonal complement uses the bilinear cup in scalar H².

The [good-reduction argument](Bridge/KummerReduction.lean) uses finite torsion and Frobenius to construct inertia-fixed primitives. [KummerPoints](Bridge/KummerPoints.lean) gives one bounded torsion subgroup that computes all p-power point quotients for a given good model away from p. These claims do not require the general point-index calculation.

At a good model, [KummerQuotient](Bridge/KummerQuotient.lean) identifies reduction modulo any n prime to q with the corresponding quotient on the special fibre. In particular W is nonzero exactly when p divides the order of that finite point group, for p ≠ q.

## Global Selmer comparison over ℚ

Let E be any rational elliptic curve, p a prime, and S the archive’s residual space of classes satisfying the elliptic Kummer condition at every finite q. Its [definition](Bridge/ResidualSelmer.lean) uses the actual residual representation of E.

* [ArchiveH1](Bridge/ArchiveH1.lean) compares continuous cycles and boundaries. [LocalLift](Bridge/LocalLift.lean) compares the two tests for local principality, including the choice of algebraic closure. At odd p the [real obstruction](Bridge/Archimedean.lean) vanishes. [RationalPlaces](Bridge/RationalPlaces.lean) matches the remaining completions.
* For odd p, [`Curve.archiveSelmer`](Bridge/ResidualSelmer.lean) gives S ≃+ Selₚ(E/ℚ) as defined by OpenAI. [`Curve.archiveTorsion`](Bridge/LevelComparison.lean) identifies S with Selₚ∞(E/ℚ)[p] under irreducibility. The [kernel of the map at each level](Bridge/FiniteLevel.lean) explains why the torsion condition matters.
* [SelmerHermite](Bridge/SelmerHermite.lean) proves finiteness of S, even at 2, by bounding the fields of all cocycles unramified outside any one finite set. For odd p and every n, [`Curve.sel_level_dvd`](Bridge/LevelDivisibility.lean) gives #Selₚⁿ(E/ℚ) ∣ p^(n dim S). These arguments require neither finite generation nor finiteness of Sha.
* With `--sha`, [ResidualRank](Bridge/ResidualRank.lean) uses OpenAI’s Mordell–Weil theorem. For odd p, rank E(ℚ) ≤ dim S. The exact factor p^(dim S − rank) is #E(ℚ)[p] · #Sha(E/ℚ)[p]. At an irreducible p, equality holds precisely when Sha(E/ℚ)[p] is trivial. Use `import Bridge.InertiaTest`.

## Cyclic twists at all finite places

For a locally constant character with values in ℤ/p, let Y be the rational points of the twisted zero-sum tuples. Write π for rotation minus identity. These results include q = p, bad reduction and trivial characters.

| Entry point | What Lean proves |
|---|---|
| [`PadicChart.Twist.localChart`](Bridge/LocalTupleChart.lean) | The archive’s local chart from a global character, including the [point lattice over finite extensions](Bridge/LocalExtensionPoints.lean). |
| [`Twist.phi_index`](Bridge/LocalTupleKummer.lean) | #Y/πⁿY = p^(n [q=p]) · #Y[πⁿ], with both sides finite, for every n. |
| [`Twist.pointsEquiv`, `Twist.dimension`](Bridge/LocalTupleKummer.lean) | Y/πY maps isomorphically to the twisted Kummer subspace. Its dimension is dim E(ℚq)[p] + [q=p]. |
| [`Twist.half`, `Twist.self_dual`](Bridge/TupleTheta.lean) | At odd p this subspace equals its orthogonal complement in H¹(ℚq,E[p]) for every residual frame. [Half the ambient dimension](Bridge/LocalTupleKummer.lean) and vanishing of the restricted pairing are checked separately. |

The self-duality theorem is classical. See [Mazur and Rubin, Proposition A.7](https://arxiv.org/pdf/math/0512085#page=21). Here [TupleMoment](Bridge/TupleMoment.lean) realizes the two input cocycles as first moments of tuples whose sums vanish. [TuplePairing](Bridge/TuplePairing.lean) weights each pair of indices by (i−j)², invariant under the simultaneous translation by χ. The two square terms vanish. This leaves −2 times the desired cup, with a continuous primitive supplied by the weighted product of theta comparisons. Dividing by −2 uses oddness.

## Scalar localization over number fields

[ProcyclicGlobal](Bridge/ProcyclicGlobal.lean) exports the first global input for the [signed frame](../selmer/lean/Selmer/FrameSigned.lean). Over ℚ at odd p, take any set S of finite places containing the place over p. Use the quotient unramified outside S, its actual Tate character and one chosen embedding for each v in S. `ECPoints.Global.Procyclic.injective_bot` proves `Primitive.InjectiveH₂` and `localization_bot` proves injectivity of the product of the archive’s scalar restriction maps. The same proof applies over number fields when the class number is prime to p or, more generally, when an exponent prime to p clears the idèle quotient outside the chosen support.

1. [AbsoluteScalar](Bridge/AbsoluteScalar.lean) first treats all finite embeddings on the absolute group, for **any** continuous one-dimensional prime-field character. After a prime-to-p restriction the character is trivial and the field contains i and μₚ. [CentralCocycle](Bridge/CentralCocycle.lean) tracks the constant term of an arbitrary cocycle. [CentralSplit](Bridge/CentralSplit.lean) applies OpenAI’s [central character extension](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Arith/CentralLift/Transfer.lean) with the Hasse norm theorem. [ScalarTransfer](Bridge/ScalarTransfer.lean) uses the archived transfer to descend.
2. [ProcyclicPowers](Bridge/ProcyclicPowers.lean) constructs an unramified primitive with prescribed Frobenius value. Subtract this from the global primitive at each omitted place. This difference is the local cocycle to which [Hilbert 90](Bridge/ArithmeticKummer.lean) applies.
3. [KummerMatch](Bridge/KummerMatch.lean) and [IdeleMatch](Bridge/IdeleMatch.lean) realize all the inertia values up to multiplication by the clearing exponent. [KummerCorrection](Bridge/KummerCorrection.lean) divides by that exponent. [ProcyclicDescent](Bridge/ProcyclicDescent.lean) descends the corrected primitive to the required quotient.

[LocalDimension](Bridge/LocalDimension.lean) proves the archive’s cohomological dimension bound locally. [GlobalDimension](Bridge/GlobalDimension.lean) reduces its global counterpart to explicit [scalar counts](Bridge/ScalarCounts.lean) on open subgroups. [SylowPower.cohomology](Bridge/SylowPower.lean) gives a conditional route to `ArithDual.Cohomology`. It includes the Euler and summand arguments. The following results supply the scalar sum and advance the remaining inputs.

## Scalar reciprocity and exactness

Import [CyclicHyperplane](Bridge/CyclicHyperplane.lean) and open `ECPoints.Global.Cyclic`. Work over any number field K in the OpenAI model, at an odd prime p, with any finite set S of finite places.

| Theorem | What Lean checks |
|---|---|
| [DegreeTest.exists_test](Bridge/CyclicTest.lean) | One cyclic character agrees with unramified degree modulo p at every embedding over S. It may ramify elsewhere. |
| [invariant_symbol](Bridge/CyclicInvariant.lean) | The local H² coordinate takes the Kummer cup with unramified degree to ord modulo p. The coordinate is unique and uses arithmetic Frobenius with value +1. |
| [absolute_exact](Bridge/CyclicHyperplane.lean) | Exactly one absolute Tate H² class supported in S realizes a given tuple if and only if the sum is zero. |
| [scalar_reciprocity](Bridge/CyclicHyperplane.lean) | If S contains all primes above p, the archive’s restriction maps on the quotient unramified outside S admit injective coordinates whose sum vanishes. |
| [descent_iff](Bridge/CyclicHyperplane.lean) | Surjectivity onto the hyperplane for this quotient is equivalent to lifting all supported absolute classes along inflation. [CyclicExact](Bridge/CyclicExact.lean) now proves this lifting. |

[LocalCyclicQuotient](Bridge/LocalCyclicQuotient.lean) identifies the local norm kernel. [ProcyclicSupported](Bridge/ProcyclicSupported.lean) produces a single Kummer cup representative for a supported absolute class. [CyclicReciprocity](Bridge/CyclicReciprocity.lean) uses OpenAI’s matched characters and norm index bounds, and [CyclicProduct](Bridge/CyclicProduct.lean) proves both the diagonal sum and the converse prescription of valuations.

[Detection.detected](Bridge/UnitDetection.lean) constructs a finite enlargement detecting a space of the required rank over fields containing the p-th roots of unity. [Support.cohomology](Bridge/SupportFinal.lean) passes compact injectivity through enlarged support conditionally on the indicated ordinary tests, counts, scalar exactness and local and representation data.

## Descent, class-group term and compact duality

[CyclicExact](Bridge/CyclicExact.lean) proves the converse for every odd prime p and every number field with finite support S containing all places above p. `Cyclic.localization_iff` identifies the range of localization on the restricted Tate H² with the sum-zero hyperplane.

1. [CyclotomicSplitting](Bridge/CyclotomicSplitting.lean) gives a single finite layer unramified off S over which the supported absolute classes split.
2. [CyclicOrbit](Bridge/CyclicOrbit.lean) and [CyclicTranslation](Bridge/CyclicTranslation.lean) transport one primitive at each omitted base place to the overfield. [CyclicComparison](Bridge/CyclicComparison.lean) proves that only finitely many inertia discrepancies occur.
3. [ProcyclicRamCorrection](Bridge/ProcyclicRamCorrection.lean) corrects the discrepancies simultaneously. [CyclicCompatibility](Bridge/CyclicCompatibility.lean) checks all conjugates. [CyclicOpen](Bridge/CyclicOpen.lean) and [CyclicDescent](Bridge/CyclicDescent.lean) descend the cocycle with continuity.

[Defect.localization_equiv](Bridge/ProcyclicClassRank.lean) identifies the kernel with the [divisor quotient](Bridge/ProcyclicClass.lean) modulo p and principal relations outside S. [Defect.tate_second_rank](Bridge/ProcyclicSizes.lean) proves the dimension formula |S| − 1 + dim ClassMod. [ProcyclicCounts](Bridge/ProcyclicCounts.lean) supplies the counts on open subgroups needed for the rational case.

[GKSTheorem](Bridge/GKSTheorem.lean) proves `ECPoints.Global.Arithmetic.cohomology` over ℚ with a finite marked support containing p. Its inputs include a two-dimensional plane diagram with a compatible perfect pairing, no fixed vectors, and the lower bounds on local positive dimensions. The result is the archive’s [ArithDual.Cohomology](../selmer/lean/Selmer/ArithDual.lean) including bijectivity of compact cup and surjectivity of H² restriction. [LocalRoots](Bridge/LocalRoots.lean) verifies the fixed-field and compatible-root data used in higher lifts.

## Local twist conditions beyond the residual line

At good q ≠ p for odd p, [TupleCharacter](Bridge/TupleCharacter.lean) identifies the unramified condition and the complementary ramified condition. The latter is the image of the character times a fixed vector. [TupleNorm](Bridge/TupleNorm.lean) identifies the ramified norm image with p times the local point group and computes its index.

[TupleKummerImage](Bridge/TupleKummerImage.lean) proves the size and self-annihilation criterion in the archive’s continuous H¹ at each level m ≥ 1 of the order-p twist, at every finite q. The test uses a continuous root-of-unity-valued primitive. [TupleAnnihilator](Bridge/TupleAnnihilator.lean) uses successive changes of level. [TupleWeilFrame](Bridge/TupleWeilFrame.lean) constructs a finite-level frame over the archive’s cyclotomic coefficient ring for each positive m. [WeilFrame.self_dual](Bridge/TupleFrameKummer.lean) proves self-duality with the ring-valued form for every odd p and every finite q. A simultaneous choice across levels and the global comparisons still require work.

## Arithmetic on the actual rational prime sites

1. [PrimeTheorem](Bridge/PrimeTheorem.lean) puts compact duality on the restricted rational Galois group with the actual local groups. [ProcyclicNorth](Bridge/ProcyclicNorth.lean) realizes the projection from the absolute group, the discarded inertia groups and the retained local maps.
2. [NorthSupport](Bridge/NorthSupport.lean) proves `NorthBridge.support_duality` for odd p and irreducible E[p]. Given any finite set and positive modulus, it supplies a finite enlargement containing p and all bad primes. Two new quiet primes are 1 modulo the given modulus. Their zero conditions preserve the untwisted Selmer group, which is identified with `(variety E).Sel ℚ p.val`.
3. [PrimeCanonical](Bridge/PrimeCanonical.lean) normalizes the mixed trace at a chosen site and proves uniqueness for a fixed generator. [PrimeIntegral](Bridge/PrimeIntegral.lean) gives the exact local-to-global test at every positive p-power precision. Local invariants are bijective, and a tuple of local H² classes is global exactly when its sum of invariants vanishes.
4. [ProcyclicWeil](Bridge/ProcyclicWeil.lean) descends the Tate data and Weil pairing and identifies the cyclotomic multiplier. [PrimeFamily](Bridge/PrimeFamily.lean) proves `Prime.rational_family`. Given a geometric frame with the indicated determinant, the diagrams and computed sites, positive rank at p, one zero site and a residual basis, it yields the archive’s [simultaneous presentation](../selmer/lean/Selmer/FrameFamily.lean#L43-L61). Compact duality, the normalized trace and the comparison of retained and discarded places are proved internally.

## Signed arithmetic families of order p

Start with [SwitchInput.absolute_family](Bridge/NorthAny.lean#L76-L92). For an elliptic curve over ℚ, odd p with irreducible E[p], a locally constant additive character to ℤ/p, any finite list of primes and a finite nonempty set of directions, it constructs a family with the following properties.

* The specialized characters are distinct and keep the prescribed character on the listed local Galois groups. [NorthSwitchInput](Bridge/NorthSwitchInput.lean) constructs the support. [NorthSwitchFields](Bridge/NorthSwitchFields.lean) proves cyclicity, the degree p and pairwise compositum degree p² for the paired switches.
* All specializations have exactly the same residual subgroup in absolute H¹. [NorthTwisted](Bridge/NorthTwisted.lean) defines it with the signed tuple conditions at every finite prime. [NorthLocalTest](Bridge/NorthLocalTest.lean) proves agreement with the computed positive conditions, using the actual first-kernel embedding. For zero initial character [untwisted](Bridge/NorthResult.lean#L81-L94) identifies this residual group with OpenAI’s Selmer group.
* The same support, local charts, basis and frame work at every positive precision. [AllLevels](Bridge/NorthResult.lean#L53-L58) uses the concrete [cyclotomic model](Bridge/Model.lean), [computed sites](Bridge/ProcyclicSites.lean) and [arithmetic assembly](Bridge/NorthAssembly.lean). Unfold [Prime.Presented](Bridge/PrimePresentation.lean) and [Simultaneous](../selmer/lean/Selmer/FrameFamily.lean#L43-L61) for the matrix, specialization, kernel and cokernel statements.
* [PrimeCoherent](Bridge/PrimeCoherent.lean) proves exactness and agreement up to homotopy of the normalized traces at adjacent precisions. Compatibility is for the traces. Existence of simultaneous matrices at all levels alone does not assert that independently chosen matrices reduce to one another.

## From the global pairing to a finite point test

Use [joint_switches](Bridge/NorthJoint.lean) for explicit pairs. The old character need only be locally constant. The pairs match at the bad primes, at p and at the active ramified primes. [NorthAdmissible](Bridge/NorthAdmissible.lean) allows silent ramification in the baseline. For irreducible E[p], [realize](Bridge/NorthExists.lean) constructs a new baseline and such pairs with the same residual subgroup as a given character. All specializations preserve any prescribed finite list of local restrictions.

* [absolute_mem_all](Bridge/ProcyclicAbsoluteReal.lean) treats the absolute Selmer group of the p-primary torsion of the geometric zero-sum tuples. It tests all places, including the real one. The [comparison](Bridge/ProcyclicAbsoluteDual.lean) identifies the supported group and its dual with these absolute objects. [dual_rotation](Bridge/ProcyclicAbsoluteRotation.lean) and [padic](Bridge/NorthCokernel.lean) give the contragredient action on characters into OpenAI’s ℚₚ/ℤₚ.
* For every positive m, [certificates](Bridge/NorthCertificate.lean) gives **one** skew-Hermitian group-ring matrix before the switches are chosen. Its size is the residual dimension. Each specialization presents the corresponding dual modulo π^m. For r < m, multiplication by π^r kills this finite cokernel exactly when it kills the entire discrete group. A determinant nonzero modulo π^m suffices with r = m − 1.
* With `--sha`, import `Bridge.SignedTest`. [field_test](Bridge/NorthFieldTest.lean) requires odd p and a baseline using the first inertia character and trivial second inertia in each of at least two pairs. Either finite certificate gives [Preserved](Bridge/NorthRank.lean) for the corresponding cyclic field of degree p. This includes all points, ranks, Selmer coranks at every prime and finiteness of Sha over the field and all its subfields. [NorthGeneration](Bridge/NorthGeneration.lean) supplies the two good inertia primes needed for descent.
* [PrimeSwitch.infinite](Bridge/NorthInfinite.lean) needs irreducible E[p] and **trivial rational p-Selmer group**. For any n ≥ 2 and d > 0 it gives infinitely many such fields with exactly n ramified primes, all good, away from p and 1 modulo d. A prescribed finite set splits completely. No ordering or density claim is needed here.
* [CyclicRank.top_probability](Bridge/CyclicSAV.lean) reduces rank stability for a fixed finite abelian p-group to cyclic quotient tests. All probabilities use the **same** original finite sample of marked extensions. The tests do not assume independence, or replace the projected fields by uniformly drawn cyclic fields.

## Geometric comparison and simultaneous integral presentations

* [exists_geometric](Bridge/NorthGeometric.lean) gives a family of surjective degree-p characters with prescribed local restrictions and a common residual Selmer subgroup. One skew-Hermitian group-ring matrix presents all the geometric Selmer duals by specialization. [The integral lift](Bridge/NorthIntegral.lean) uses every finite precision and requires no coherence assumption on the choices.
* [The geometric model](Bridge/ProcyclicSchemeModel.lean) realizes the twist by the image of the deck difference on a Weil restriction. [The Selmer comparison](Bridge/ProcyclicSchemeLimit.lean) transports the local Kummer conditions. [dual_unique](Bridge/ProcyclicSchemeCanonical.lean) identifies the cyclotomic module structure once the root acts by precomposition with inverse rotation.
* [certified_top and certified_tendsto](Bridge/CyclicCertificate.lean) use one finite determinant certificate per primitive cyclic layer on the original sample. [The higher-power construction](Bridge/PowerPresentation.lean) requires a coherent frame. [The prime case](Bridge/RelativePrimeCertificate.lean) relates its tuple model to the signed presentation.

## Arbitrary prime-power characters

* [First.presented](Bridge/FirstPresentation.lean) specializes at zero to recover the original order-p label, including a trivial character. [Adic.dimension](Bridge/IntegralResidual.lean) reads the dimension modulo (π,p) from any minimal integral presentation.
* [RelativeVariety.modelAll](Bridge/ProcyclicPowerInduced.lean) constructs an abelian variety even for a character of smaller image. [The point labels](Bridge/ProcyclicPowerResidues.lean) cover the trace-zero subgroup with the specified Galois action. [The comparison](Bridge/ProcyclicPowerSigns.lean) carries Selmer classes and rotation to the primitive tuples. [dual_unique](Bridge/ProcyclicPowerDual.lean) determines the action from inverse rotation at all orders.
* [Characters.finite_sav](Bridge/SAVGeneration.lean) in the larger target gives finite generation of the dual for **any** cyclotomic scalar action. It requires neither irreducibility nor a nontrivial character.
* [The width-one and width-two criteria](Bridge/PowerLocalClasses.lean) treat the positive local condition in explicit coordinates. [Higher.intrinsic_family](Bridge/PowerPresent.lean) reduces the higher arithmetic frame to local orthogonality at the chosen precision. [Excision.compare](Bridge/PrimeExcisionTrace.lean) compares scalar traces on nested supports.

## Local duality and rank growth at prime powers

* [Higher.family](Bridge/PowerFamily.lean) supplies the local orthogonality above from the arithmetic cup pairing, including the place over p. [Higher.integral](Bridge/PowerIntegral.lean) constructs a simultaneous geometric presentation from finite presentations at every precision.
* [abelian_effective](Bridge/PowerLocalEffective.lean) gives the positive local criterion under explicit hypotheses on the residual action. [The excision endpoint](Bridge/PrimeExcisionEndpoint.lean) records the comparison data needed to identify the mixed difference.
* [The integral cyclotomic action](Bridge/ProcyclicPowerIntegral.lean) is faithful. [The dual comparison](Bridge/ProcyclicPowerIndependent.lean) uses a geometric comparison compatible with the specified root.
* With `--sha`, [rank_growth](Bridge/CyclicRankGrowth.lean) bounds the rank increment over the preceding subfield by the cyclotomic degree times a residual dimension. [rank_first](Bridge/CyclicFirstBound.lean) gives the degree-p case over the rationals.

## One presentation for arbitrary quiet variations

* With `--sha`, [Higher.every](Bridge/PowerEvery.lean) takes an elliptic curve over the rationals with irreducible residual representation, an odd prime, a locally constant character of p-power target and any finite list of locally constant directions vanishing at every non-quiet place. One integral skew-Hermitian matrix works for **all** specializations. The residual subspace stays fixed and its dimension gives the size of the matrix. Neither a surjectivity hypothesis nor independence of directions is required.
* [marked_effective](Bridge/PowerLocalAll.lean) classifies the local condition for every active prime. [The rank comparison](Bridge/PowerLocalStep.lean) isolates the effect of changing one local condition.
* [Realization.dualLinear](Bridge/ProcyclicPowerRealization.lean) transports the dual when the geometric comparison respects the action. [The identity comparison](Bridge/ProcyclicPowerSelf.lean) realizes this requirement. [An abstract example](Bridge/ProcyclicPowerAmbiguityRank.lean) gives two actions on the same finite group with different residual dimensions. This example does not exhibit a Selmer group with those actions.

## Sampling and rank changes

* [range_eq](Bridge/ProcyclicInertiaGeneration.lean) identifies the image of a locally constant abelian representation over the rationals with the subgroup generated by all finite inertia images.
* [pair_count](Bridge/ProcyclicSamplingCount.lean) counts simultaneous localization zeros in each finite model of fixed width under abelian side conditions. [The recording field](Bridge/ProcyclicSamplingField.lean) has explicit degree and ramification bounds. These are group counts, with the prime approximation still to supply.
* [The marked coordinates](Bridge/PrimeMarkedCoordinates.lean) account for the sign change between the two cup-product orders. [SwitchInput.reading](Bridge/NorthRead.lean) gives the mixed coefficient conditional on the smaller marked calculation.
* [The exposure inequality](Bridge/PowerFrequencies.lean) takes two unconditional frequency bounds before exceptional histories are removed. [Screened.unconditional](Bridge/PowerScreen.lean) bounds the tail using the original sample denominator. Different initial histories may have different schedules.
* With `--sha`, [profile_selmer](Bridge/PowerIntrinsicProfile.lean) recovers the global subgroup from the retained local data. [initial_bound](Bridge/PowerInitialCounts.lean) gives the initial rank cost by width and [stage_drop](Bridge/PowerStageDrop.lean) proves the width-one drop for nonzero localization.

## Silent labels and width-two rank control

* [The silent group calculation](Bridge/ProcyclicSamplingRandomize.lean) gives uniform Frobenius labels under the stated disjointness hypotheses. [The marked invariant](Bridge/PrimeMarkedInvariant.lean) checks the sign and carry in the local calculation.
* With `--sha`, [frequently_realized](Bridge/PowerReplacement.lean) realizes every prescribed vector of final labels for a locally constant character. It preserves the active set and all inertia away from a new silent prime, for every odd p with irreducible residual action. This is an existence result. It does not count the realizations in conductor intervals.
* [The local balance](Bridge/PowerWide.lean) and [one-class test](Bridge/PowerWideHistory.lean) give a [tail bound](Bridge/PowerWideLaw.lean) for mixtures of width-two exposure histories. Each block needs the one-class probability bound and an initial rank budget of `2^start ≤ 3^m`. With total weight at most one, the mass above or at n is at most the original discarded mass plus `(13/2)/2^n`.

## Retained labels, moments and actual marked fields

* [Conditional sampling](Bridge/ProcyclicSamplingConditional.lean) gives the product probabilities on good primes while holding the other readings fixed. [Width counts](Bridge/ProcyclicSamplingGamma.lean) compute the unconditional proportions in the finite group model. Actual prime estimates are separate inputs.
* [Uniform replacement](Bridge/PowerResampleFibre.lean) preserves the original marginal on marked outcomes. In any row with N possible labels and root-mean-square error at most δ from a common weight, each event changes by at most Nδ/2 in original mass. The row bounds add even when the label sets differ.
* [The marked field](Bridge/PrimeMarkedRecord.lean) supplies local invariants and residue tests from one finite recording field. [The tame factorization](Bridge/PowerLocalTameCyclFactor.lean) uses rational inertia away from p.
* With `--sha`, [assigned labels](Bridge/PowerReplacementHistory.lean) produce the same final space as their global realization. [The exposure test](Bridge/PowerReplacementCondition.lean) uses only the visible local restrictions. [The block estimate](Bridge/PowerReplacementBlock.lean) converts a count window and the one-class tests into an unconditional tail bound.

## Prefix readings and interval trials

[SwitchInput.prefix_read](Bridge/NorthPrefixRead.lean) reads the mixed coefficient in a single marked presentation after an earlier prefix of directions. It requires the specified character values, vanishing and basis data. [Sampling](Bridge/ProcyclicSamplingSlice.lean) bounds conditional counts and [the correlated estimate](Bridge/ProcyclicSamplingCorrelated.lean) allows errors in the first and second moments.

In the optional rank build, [Strip.upper](Bridge/PowerReplacementStrip.lean) applies the width-two test to disjoint intervals of effective marks. [Recording the past](Bridge/PowerReplacementRecorded.lean) keeps the probability of discarded histories in the original sample. The conditional estimates for arithmetic primes remain a separate input.

## Discriminants and effective labels

For a prime-degree field, [prime_dvd](Bridge/DiscPrime.lean) deduces a discriminant factor from nontrivial inertia. [modulus_dvd](Bridge/DiscLower.lean) combines the tame factors and the wild bound at the degree prime. The [cyclotomic upper bound](Bridge/DiscBound.lean) supplies the opposite divisibility for subfields under its degree and conductor hypotheses.

[Column readings](Bridge/NorthColumnRead.lean) prescribe mixed coefficients from a basis. [Initial rank cuts](Bridge/ProcyclicSamplingRankCut.lean) transfer the stated moment and frequency estimates. With `--sha`, [array_bound](Bridge/PowerReplacementArray.lean) controls the tail over a random subset of effective labels given the local interval estimates and the window for retained patterns.

## Variable labels and harmonic counts

[A row bound](Bridge/PowerResampleBounded.lean) transfers estimates with varying sets of labels. With `--sha`, [RankStratum.budget](Bridge/PowerResampleStrata.lean) controls the weighted exponential moment across such strata from the local split counts and a deterministic size condition. [InertiaType.classify](Bridge/PowerReplacementOrder.lean) retains the full subgroup and its projection.

The optional build also includes the [fixed-field harmonic prime sum](Bridge/ProcyclicHarmonicChebot.lean), [width constants](Bridge/ProcyclicHarmonicConstants.lean), and [PrimeSwitch.chosen_field](Bridge/NorthColumnField.lean) for prescribed finite readings. The harmonic estimate concerns primes in a fixed Galois extension. Uniform estimates as the recording field varies need further input.

### Which histories require a prime estimate

[Previous columns](Bridge/PrimeHistoryTransfer.lean) can be transported across diagrams with the same local images. [The vanishing test](Bridge/NorthHistoryExist.lean) keeps the earlier basis fixed as the later data vary. [The associated field](Bridge/PrimeHistoryField.lean) satisfies the ramification and roots-of-unity conditions recorded there.

With `--sha`, [the supported split test](Bridge/PowerReplacementRestricted.lean) extends a partial row to a complete row of the same array. [The rank bound](Bridge/PowerResampleStrata.lean) therefore asks for split counts only at nonexceptional divisors of completed conductors. [Erasing the wild prime](Bridge/PowerBadWild.lean) adjusts the exceptional-field cutoff and preserves its divergence. Uniform prime estimates for the resulting fields remain hypotheses.

## Remaining inputs

The [irreducible theorem](../selmer/paper/image-removal.tex#L3-L12) still requires a compatible cyclotomic action in the statement, arithmetic control of the mixed differences and the statistical and conductor estimates. The joint Haar approximation and density-one conclusion remain open in this package.

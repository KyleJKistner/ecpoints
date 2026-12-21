# Lean 4.34.1 · Selmer bridge

[Coordination and ownership](https://github.com/KyleJKistner/ecpoints/issues/1) · [Target theorem](../selmer/paper/image-removal.tex#L3-L12) · [Archived 4.19 project](../selmer/lean)

Run from this directory with Lean 4.34.1, Git and Python 3.

```sh
python3 -B prepare.py
lake exe cache get
lake build +Bridge:olean
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Bridge
```

Use `python3 -B prepare.py --local /path/to/openai-math` with an existing checkout. Preparation verifies SHA-256 for the 255 selected [OpenAI sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) in `OAI.lock`. These stay under ignored `upstream/`. The optional conditional comparison is `lake build +OAI.NumberTheory.ShaAV.Selmer.Conclusion:olean`. Run the optional larger target below to include the full Sha theorem.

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

For the full library run `lake build +Selmer:olean +Bridge:olean`, then `lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Selmer Bridge`. This revision checks 13,225 distinct safe declarations and 8,501 theorem entries, including generated helpers. The replay prints eight skipped unsafe helpers and checks that every matching base theorem has the same body before replaying it under a fresh name.

## One curve in both libraries

Use `import Bridge.SchemeTate` and `open ECPoints.Curve`. For any field k and `E : WeierstrassCurve k` with `[E.IsElliptic]`, [variety](Bridge/Variety.lean) gives a `SAV.AbVar k`. It uses the [OpenAI scheme realization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Modularity/EC/AV.lean#L68-L99).

| Name | Verified content |
|---|---|
| [points](Bridge/Variety.lean) | `(variety E).Point K ≃+ Pt (E.map (algebraMap k K))` for every field extension. |
| [points_map, points_act](Bridge/Points.lean) | The identification commutes with every field embedding over k and with the action of the absolute Galois group. |
| [points_onto_iff, points_rank](Bridge/Points.lean) | Surjectivity of the point map and the integral rank transfer separately. |
| [schemeData, schemeLevels, scheme_perfect](Bridge/SchemeTate.lean) | For k = ℚ the archived interfaces hold on the geometric point group used by SAV. This uses the same representation and forms as above. The identification respects Galois action and multiplication by p at each level. |

## Stability and finite Selmer levels

The default build includes [SelmerCount](Bridge/SelmerCount.lean), [RankTest](Bridge/RankTest.lean), [Displacement](Bridge/Displacement.lean) and [Stability](Bridge/Stability.lean). It proves the Kummer count, the rank test under finite generation and finite Sha, and the deterministic descent in [stablepoints.tex](../selmer/paper/stablepoints.tex). With unchanged rank and torsion, new points modulo old points inject into additive characters of the Galois group valued in old points. This includes nonabelian groups.

For the unconditional number-field results use the larger target. It adds 5,407 sources from the same commit through [ShaAV.lock](ShaAV.lock). It imports [SAV.cor10](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV.lean#L18-L19), `SAV.mordellWeil` and `SAV.afterBaseChange`.

```sh
python3 -B prepare.py --sha
lake exe cache get
lake build +Bridge.Density:olean
lake env lean --trust=0 -DwarningAsError=true RankAudit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Bridge.Density
```

Use `import Bridge.Density` and `open ECPoints.Curve`.

* [corank_eq](Bridge/CurveRank.lean) equates the Selmer corank to the integral rank of the actual Weierstrass point group over every number field extension.
* [rank_le_iff](Bridge/Simultaneous.lean) says that rank at most r is equivalent to finding a j ≥ 0 for which the ratio of the two successive finite Selmer sizes at q^(j+1) and q^j is strictly below q^(r+1). Here q is any prime. The level j can depend on the field.
* [finite_witness](Bridge/Simultaneous.lean) applies when L/K is Galois with p-group and E(K)[p] = 0. Simultaneous stability over all intermediate fields is equivalent to unchanged torsion at the top and the above witness there with r = rank E(K). The [Stable](Bridge/Simultaneous.lean) conclusion includes surjectivity on points, equality of ranks and Selmer coranks at every prime, and finiteness of Sha. It does not assert equality of Sha groups.

## Passing to a family

For an elliptic curve over ℚ and a positive integer d, [finite_bound](Bridge/BoundedTorsion.lean) controls the torsion over every Galois extension of exponent dividing d. [outside](Bridge/Descent.lean) gives one finite list of cyclic degree-p fields to avoid. This list works for all finite Galois p-extensions of that exponent, including nonabelian groups. The [good reduction step](Bridge/GoodReduction.lean) uses the internal OpenAI lemma `Reef.link` via `import all` at the pinned revision.

Assume the [ordinary irreducibility](Bridge/Residual.lean) of E[p]. By [outside_iff](Bridge/Descent.lean), away from this list, stability at every intermediate field is equivalent to unchanged top rank. For nonnegative weights, if the weight of extensions containing each fixed cyclic degree-p field tends to zero, [same_frequency](Bridge/Density.lean) gives equivalence of the two limits for every value c. A counting theorem is still needed to establish this hypothesis for a chosen family.

The separate replay of `Bridge.Density` checks 7,041 safe project declarations with 4,626 theorem entries. It skips five unsafe helpers. The two replay scopes overlap.

## Remaining inputs

The determinant pairing satisfies the five archived axioms of `WeilLevels`. Its normalization against a specified canonical Weil pairing is open here. Local site witnesses, duality and both cup-product injectivity tests remain inputs to the presentation. The joint Haar estimate and density-one rank bound remain open in this package.

# Lean 4.34.1 · Prime-power Selmer bridge

[Coordination and ownership](https://github.com/KyleJKistner/ecpoints/issues/1) · [Target theorem](../selmer/paper/image-removal.tex#L3-L12) · [Archived 4.19 project](../selmer/lean)

Run from this directory with Lean 4.34.1, Git and Python 3.

```sh
python3 -B prepare.py
lake exe cache get
lake build +Bridge:olean
lake env lean --trust=0 -DwarningAsError=true Audit.lean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Bridge
```

Use `python3 -B prepare.py --local /path/to/openai-math` with an existing checkout. Preparation verifies SHA-256 for the 94 selected [OpenAI sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) in `OAI.lock`. These stay under ignored `upstream/`. The optional conditional comparison is `lake build +OAI.NumberTheory.ShaAV.Selmer.Conclusion:olean`. Larger dependencies for the unconditional Sha result are outside this small target.

## Prime-power characters

Use `import Bridge.Power` and `ECPoints.Tate.at_power` for a rational elliptic curve and order n = p^(a+1). The level must satisfy 0 < m ≤ φ(n)r. The theorem gives both the [point presentation](../selmer-audits/PowerNorm.lean) and its [finite-test form](extensions/PowerCertificate.lean) with the actual coefficient ring and Tate data.

The frame is constructed before the site witnesses. The conclusions about simultaneous matrices still depend on those witnesses, duality, and the other hypotheses inside `ForFrame` or `CheckedFrame`. At prime-power order check m > p^a for injectivity of all character readings when there is at least one switch. For instance, at order 9 the readings of 0 and 3 coincide at m = 2 and m = 3.

[Preparation](audits.py) applies [a separate patch](Extensions.patch) to 14 existing [audits](../selmer-audits), verifies the result in ignored `audit-port/`, and uses [11 further modules and their import root](extensions/). Run all 25 together with the bridge as follows.

```sh
lake build +Added:olean +Bridge:olean
lake env lean --trust=0 -DwarningAsError=true --run Replay.lean Added Bridge
```

The combined run checks 13,729 distinct safe declarations and 8,916 theorem entries, including generated helpers. It lists eight skipped unsafe helpers and accepts only the three standard axioms.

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

The [prime-order branch at e6f5ceb](https://github.com/KyleJKistner/ecpoints/tree/e6f5ceb94841aab7e45fd05f03216aafec18833c/formalization/lean4341) can be used separately. Its combined Selmer and bridge replay checked 13,062 distinct safe declarations and 8,378 theorem entries.

## Remaining inputs

The determinant pairing satisfies the five archived axioms of `WeilLevels`. Its normalization against a specified canonical Weil pairing is open here. Local site witnesses, duality and both cup-product injectivity tests remain inputs to the presentation. A scheme-theoretic `SAV.AbVar` and a Mathlib Weierstrass curve have distinct point types. The comparison between them, the joint Haar estimate and simultaneous stability remain open in this package.

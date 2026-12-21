# Lean companion to Rank stability and Selmer groups

This release contains 433 library modules plus the import root. It uses Lean and Mathlib 4.19.0. From this directory, with the matching toolchain and access to the pinned dependencies, run

```bash
lake update
lake exe cache get
bash check.sh
```

With dependencies already built, use `lake env bash check.sh prepared`. For a low-memory host set `SELMER_SERIAL=1`. The script builds the project, copies the sources into an empty directory, then checks them in dependency order under `--trust=0 -DwarningAsError=true`. It imports the combined root, replays declarations and traverses theorem dependencies. Run `python3 ../audit.py` to verify the packaged transcript, checksums and examples separately.

The supplied transcript preserves strict checks for all 247 unchanged modules. It adds 186 modules checked in dependency order with Lean 4.19.0 and the pinned external dependencies. Changed modules and their dependents were rechecked. All project declarations are considered by a fresh kernel replay. Repeated equation signatures are recorded in REPEATED_NAMES.txt. SKIPPED.txt lists the flags for unsafe and partial declarations in that order, followed by the name. Regenerate it with `lake env lean --run Skipped.lean`. No theorem can be skipped by the replay. The replay checks repeated types and new axioms. Reach.lean checks selected dependencies and prints the routes recorded in DEPENDENCIES.txt.

To see the elaborated signatures, consult Statements.txt. Regenerate them with `lake env lean --trust=0 -DwarningAsError=true Statements.lean` after building the project. The printed output may abbreviate proof arguments. The source is authoritative.

## Reading order

1. Start with ../Selmer_Point_Model.md and Selmer/FrameNormSigned.lean. For the construction read FrameTate, FrameTateWeil, FrameCoefficient, FrameMultiplier, FrameTupleOrder, FrameNormTower, FramePresentations, FrameOrbit and FrameTupleSign. For the matrix read FrameSigned, FrameCanonical, FrameFamily and TowerFamily.
2. For trace precision see TraceGenerator, ArithInvUnique, ArithInvExact and ArithInvCanonical. For the local scalar lift see RootSurjection, RootDescent, RootLifting and HilbertScalar.
3. For constructive site inputs see GeoRankPlace, WeilTowerFrame, FrameSite, AwayGood, GoodPlaceControl and FrameOmitted.
4. For the independent probabilistic bounds see PrimeAdvanceAdaptive, LineJoint, LineStrata, LineRelative, LineRetained, LinePoisson, LinePoissonExistence and LineLaw.
5. For the marked argument read ../Selmer_Proof_Risk.md as the preceding release's report.

## Existing marked comparison

- SwitchIntegral.lean proves the common presentation for binary switches and gives a version for the entire vector space.
- SwitchFrobenius.lean proves binary_frobenius. Its conclusion about the derivative concerns the same matrix as the binary cokernels.
- SwitchAny.lean proves frobenius_of_realization. It applies to any fixed normalized realization with compatible marked data. It factors constant coefficients through the residue field and uses a top-degree hypothesis in the target.
- MixedRigidity.lean and PairedRigidity.lean give the exact congruence and leading-term comparisons. OrdinaryControl.lean and KummerPreimagePlaces.lean contain the two local alternatives, with the silent option included in the latter.

## Earlier work

The following index covers the earlier sources. For the current verification boundary, use the report above.

## Results addressing the curve and prime conditions

| Start here | Checked result | Inputs to be supplied |
| --- | --- | --- |
| LocalNorm.lean | The two Kummer images intersect in the image of the norms. The cokernel of the norm on fixed points is the defect of the first image modulo the second. | The additive actions, norm and shift identities, and geometric divisibility. Continuous arithmetic realizations are external. |
| Coprime.lean | Vanishing of first cohomology by averaging and descent, scalar endomorphisms from the simple action, the joint cocycle values and their lift to allowed translations. | A finite image of order invertible in the field, the two-dimensional simple action with the specified involution, prime-field and inertia data. |
| WidthTwo.lean, WidthTwoGraphs.lean, WidthTwoLabel.lean, WidthTwoSampling.lean | Rank counts, transverse isotropic planes, dimension changes, the transition probabilities of two consecutive birth-death steps and a uniform spanning bound. | The arithmetic graph, local duality and sampling laws. No proof of convergence of the full Markov procedure. |

The fixed-part normal limit, integration of the local profile, residual growth and failures of the Haar law in the reducible case are paper proofs. These modules do not formally prove those limits.

## Continuous identification

Start at `Selmer.ActionSwitch.Sources.Origin.identify_of_descent` in SwitchDescent.lean. A field reduction of the old classes, the natural quotient of the enlarged group and compatible local charts yield the new global basis. The proof constructs the continuous presentation over the dual numbers. The output is a matrix \(M\) and coordinates \(U\) with

\[
       U^\dagger M U=\varepsilon(Z_1-Z_0)^t,\qquad
       U\equiv 1 \pmod{\mathfrak m}.
\]

For the prescribed entries annihilated by the maximal ideal the equality is exact, including along joined comparisons. The old zero matrix in this application comes from the induction at the preceding precision. The general variation in Variation.lean instead works with two tested old cycles. It compares the connecting homomorphism from the old kernel to the old cokernel and reads the tested entries under the indicated realization conditions.

- OldContinuous, OldContinuousModel, OldContinuousRecord and OldContinuousDescent pass from the old fibres to a finite record and prove descent by normal generation of the kernel. The old basis can come from a zero old model via Columns.classes_ofModel.
- CyclotomicProduct, CyclotomicInertia, the KummerAction files, MarkedMatching and MarkedCarry treat the local markings, restriction to inertia, signs and the carry. KummerActionRefine works on the original image before adding the unramified coordinate.
- ScalarRealization and the scalar trace files construct the needed linear trace from invariant data on continuous cochains. Scalar reciprocity and the normalized arithmetic invariant on carries are supplied.
- ContinuousFibre and ContinuousTail work with the continuous mapping fibre, its positive local subcomplexes, and the later degrees. The ProjectiveTables modules verify coefficient reduction and projectivity under their hypotheses. LocalCharts provides constructors for different local conditions.
- RowsPlaces reduces the dimension and Tate tests to each place. Surj derives the top restriction surjectivity from top-degree Poitou–Tate and a silent Frobenius. SurjCup expresses the needed injectivity for a cup-product map.
- SectionBar, SectionOmission and SectionHomotopy construct the chain section at silent places. SpanEndpoint proves the joined relation at the two endpoints. It needs the actual maps, presentations, invariant comparison and residual alignment. There is no intermediate presentation hypothesis.

The arithmetic realization of this construction for elliptic curves and the full distribution theorem remain open formalization tasks. Previous_release.md describes a still earlier release.

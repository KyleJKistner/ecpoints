# A single normalized Selmer matrix from geometric point data

**Lean verification supplement · 20 December 2026**

## What changed

The main result is `Selmer.SwitchRing.Frame.Arithmetic.signed_family` in `lean/Selmer/FrameSigned.lean`. It constructs a compatible integral basis from two sequences of division points and an untwisted lattice with a pairing. It verifies that the negative baseline sign in the point comparison and the inverse switch convention combine to give the prescribed twist at every specialization. For this same basis, given the local comparisons and duality inputs, Lean constructs a uniquely normalized scalar trace and a single matrix that works for every switch vector at the chosen precision. The proof also supplies the source normalization used in the marked comparison.

The other main result is `Selmer.Line.stratified` in `lean/Selmer/LineStrata.lean`. It compares the joint law of the retained local data and the Selmer dimension with a model in which a Poisson variable is independent of those data. The inputs include the joint approximation for the **prime count** and the retained data. The proof derives the comparison for the **dimension**. The transfer works across groups of samples with different relaxed cohomology spaces and different numbers of tests.

The previous release required a finite and a divisible model at each character. This made it possible to verify a theorem about a compatible family without explaining how the different members came from the same curve. The new proof builds these actions from a single tower. It derives compatibility, local control, and the splittings of the relevant positive cochain inclusions. One local calculation is needed at each unchanged place. Varying places use a separate vanishing argument.

**The claim is still conditional.** No Lean theorem here takes an elliptic curve over the rationals satisfying the paper’s hypotheses and returns the distribution law. The most consequential gap is now the construction of the actual arithmetic data, particularly the Weil and local reduction data and global duality. The manuscript has been preserved as a research draft. This supplement changes its verification status, without changing its stated family of curves, primes or extensions.

## What the matrix theorem says

Fix an odd prime \(p\), a coefficient ring \(J\) with a unitary root \(u\), uniformizer \(\pi=u-1\), and residue field \(k\) of size \(p\). Write \(R_m=J/(\pi^m)\), with \(m>0\). Let \(S\) be the finite set of sites, \(\iota\) the finite index set of directions, and \(G\) the elementary abelian switch group. The code uses a finite group algebra with convolution. Its involution conjugates coefficients and inverts group elements. A grid vector \(e\) evaluates the generator in direction \(i\) at the reduction of \(u^{e_i}\).

Choose a basis of the residual Selmer space and an integral local scalar class \(z\) at a specified site whose reduced invariant equals one. The theorem produces a trace that takes the value one on this very class. Any scalar trace datum for the same action and sites with that prescribed value coincides with it. For this trace the conclusion `Frame.Simultaneous`, defined in `FrameFamily.lean`, gives a matrix \(\Delta\) over \(R_m[G]\) satisfying

\[
  \Delta^{*}=-\Delta,\qquad \overline{\Delta}=0.
\]

The star on the matrix includes transposition. The bar is augmentation followed by reduction to \(k\). For every \(e\), the kernel after evaluation is isomorphic to the finite Selmer module defined by the evaluated cochains. The cokernel is isomorphic to the quotient modulo \(\pi^m\) of the conjugate character dual of the corresponding all-place subgroup. Lean also records a normalized paired realization of this **same** matrix. `signed_family` proves `Normalized` for every mixed input using its trace and these charts, relative to the specified residual local invariants. This is the source normalization in `frobenius_of_realization`. The marked theorem still needs a matching target, compatible supports, the preparation of the marked cochains, a direction, descent, and lower-degree agreement. Selecting primes to hit a prescribed matrix is a separate calculation.

The matrix is existential and the proof does not assert uniqueness of its entries. Distinct evaluation maps are proved for \(m\ge 2\). All directions collapse at \(m=1\). Distinct maps do not imply distinct specialized ranks, characters of the global Galois group, or fields. The theorem holds for a fixed level at a time. Compatibility of the scalar traces is a separate result from comparing matrices chosen at different levels.

## Four proof risks the new code addresses

### 1. Finite and divisible representations

`CycloQuotient`, `CycloDigits`, `CycloArithmetic`, `CycloRamification`, `CycloScalar` and `CycloBasis` construct the actual quotient rings, involutions and maps. They prove finiteness, the chain property, residue characteristic, the ramification relation between \(p\) and \(\pi^{p-1}\), and separation of the evaluation maps. The parent coefficient ring, its involution, root, uniformizer properties, completeness and residue map still have to be furnished.

`GeoBaseline` constructs the inverse limit of division points from compatible point actions, divisibility, and first-kernel coordinates. `GeoFrame` transports it through a chosen integral basis. `TowerScalars` defines the coefficient action on the union of geometric kernels by placing representatives at a common level. `TowerSequence` proves exactness and divisibility. `TowerAtPlace` proves that an equivariant embedding of points covering the first local kernel suffices at all higher levels and on compatible sequences. `ScalarTwists`, `FixedDiagram` and `BaselineControl` construct all evaluated actions and cochain images. `AutomaticSplit` derives the required splittings from projectivity already present in the charts.

Two details matter when instantiating these statements. For a global Galois group unramified outside a finite set, a natural global point group is the primary torsion, on which the action must factor. Locally one needs the full geometric points to test principality. Also, an arbitrary lift of a residual basis can destroy the explicit form of the pairing. `Frame.canonical_family` takes a compatible integral frame, its intertwining identity and `Frame.HasDet`. A basis obtained only by lifting residual coordinates does not establish those hypotheses.

`Frame.Arithmetic.signed_family` derives all three. The input lattice has rank two over a domain mapping into the star-fixed scalars. It carries a nonzero alternating pairing with multiplier \(d\). `Frame.weil_determinant` proves the determinant formula. `Frame.Arithmetic.ColumnsAgree` tests the actual point action on the two supplied columns at every finite level, using the geometric root and finite representatives of the untwisted matrix entries. It is a genuine compatibility hypothesis. `Frame.Arithmetic.of_columns` constructs the frame and identifies the integral, group algebra and divisible actions, with the same sign
\[
     u^{-(\chi+\sum_i e_i\psi_i)} .
\]
The negative baseline sign is part of the column hypothesis and the inverse directions are built into the definition of the switch. One must still show that these choices describe the arithmetic characters of the curve. The residual action is unchanged. The frame is chosen before the local comparisons. The theorem requires the local comparisons and cup injectivity for that frame. In particular it does not assert that compatible local comparisons exist just because the columns meet the finite-level test.

### 2. The local Kummer calculation

`Frame.ComputedSite` is an interface. It contains the positive complex comparison, divisibility, and a dimension bound. The following constructors prove these conditions from more concrete inputs. They are separate theorems and need to be applied at the actual sites.

| Case | Lean entry point | What still needs arithmetic evidence |
| --- | --- | --- |
| Arbitrary reduction | `Frame.chart_site` in `GeoRankPlace.lean` | The local point action and embedding, a finite-index additive chart, the Weil data, and the identifications of the two chosen positive complexes |
| Ordinary, including a ramified splitting field | `Frame.wild_site` in `WeilTowerFrame.lean` | The reduction diagram, lifting of first-kernel points, the point lattice and cyclotomic relation, separation of residual characters, and residual Tate and Euler data |
| Silent or changing | `Frame.zero_site` and `Baseline.changed_good` | Residual vanishing, the geometric realization of the twist and the indicated good-reduction and Frobenius data |
| Omitted good places | `GoodPlace.Omitted.preimage` and `Frame.Simultaneous.geometric` | The omitted-place model, inertia and restriction maps, good reduction, Frobenius density, and special-fibre Lang and finiteness facts |

For arbitrary reduction, the code proves saturation of the integral geometric subgroup, separation and finite generation, a minimal diagonal presentation, the comparison of finite and infinite Kummer conditions and the local rank count. The free summand count is one at \(p\) and zero away from \(p\) under the stated local chart hypotheses. The proof compares quotient growth after the torsion contribution stabilizes. Mixed cup primitives are obtained from untwisted finite Weil orthogonality, transfer and scalar invariant data. Those finite arithmetic inputs are substantive.

For ordinary reduction the proof first shows geometric inclusion in the ordinary subgroup. It then constructs a nonzero class and uses the residual line and duality to obtain equality. It proves that scalar extension gives the full ordinary cochain complexes. Distinct residual characters force diagonal vanishing in the mixed ring. In the changing case `AwayGood` uses the original reduction model to prove vanishing for the twisted action. At omitted places `GoodPlaceGlobal` and `FrameOmitted` allow inertia tests in the conclusion to be replaced by geometric Kummer tests when their local models are supplied.


### 3. Higher precision and normalization

The normalization issue matters for equation (A.2) of the paper. If \(r\ge 2\), multiplying every scalar invariant over \(\mathbf Z/p^r\) by \(1+p\) preserves its reduction modulo \(p\). It also preserves reciprocity and invertibility. It can change its value on the designated local generator. The earlier theorem `Frame.from_points` therefore cannot by itself certify this normalization.

The revised chain uses a **specified** local class at precision \(p^r\), with \(m\le(p-1)r\).

1. `HilbertScalar.primitive` proves multiplicative Hilbert 90 using finite descent. `RootDescent` constructs the finite quotient of the affine action attached to a continuous residual cocycle. `RootLifting` divides its primitive and checks the cocycle identity and reduction. `LocalRoots.surjective` gives the required map on local scalar \(H^1\). It assumes compatible root coordinates, divisibility in an ambient field, continuity, and separation by fixed fields of open normal finite-index subgroups.
2. `ArithInv.Control.construct_matching` constructs integral trace data matching the supplied residual invariant maps. `ArithInv.Matches.normalize` rescales by a unit reducing to one. This forces value one on the specified class, even if the earlier construction selected another generator. `Frame.from_generator` uses this trace before it constructs the matrix.
3. `ArithInv.Control.spans_at` proves generation of top compact cohomology. `ArithInv.Spans.data_eq` proves uniqueness of the normalized invariant data. Both occur in the dependency graph of `Frame.canonical_family`. Separate results `Spans.equiv` and `Spans.exact` identify the top group with the coefficient ring and give exactness of the integral product formula.
4. `ArithInv.Spans.canonical` and `canonical_support` compare the traces by a homotopy after a finite coefficient change. They allow the local representatives to agree in cohomology. An application needs compatible choices of generator classes and, for the support argument, the required map of sites with the distinguished place retained uniquely. These comparisons do not prove the arithmetic identification of a chosen class with the Brauer invariant \(1/p^r\).

### 4. Duality and the distribution argument

`ArithDual.Cohomology.of_euler` proves surjectivity of degree-two localization and bijectivity of the compact cup adjoint from injectivity, local duality, the Euler formulas and the indicated finiteness and dimension hypotheses. `MixedTrace.Data.Input.of_cohomology` supplies the residual comparison used in the mixed model. The arithmetic duality theorems over the actual Galois groups are still inputs.

The two sampling arguments have different hypotheses. The first uses a full special linear image and excludes quadratic subextensions in the relevant test. The nonsplit calculation is triangular and permits fixed quadratic subextensions. Applications must justify the two prime estimates separately.

- `PrimeWindow.adaptive` bounds the mass of the bad event, deliberate discards and unsuccessful target searches by less than \(\varepsilon + \operatorname{mass}(\mathrm{discard}) + s(1-1/(2D))^n\). The code handles the joint conductor counts, concentration, exposure of paired samples and the conditional search on whole history fibres. Here \(s\) counts stages, \(n\) bounds the trials at a stage, and \(D\) controls the success probability. It needs the actual encoding, summatory and prime estimates, bad-field hypotheses and tests attaching each search to the prime windows. The sum is over retained boxes, whose mass could be zero. An application must bound both the original mass lost and the discarded term.
- `Line.correction_bound` treats a nonsplit residual representation with distinct characters. It bounds the failure mass by the lost-profile mass, the failed-support mass, the transfer error and \(2/|k|^r\) for \(r\) surplus tests. This requires \(m\ge\dim_k(\mathrm{base})+|I|+r\) and \(m|k|\varepsilon\le 1/2\), with \(m\) the test count, \(I\) the initial inertia tests and \(\varepsilon\) the one-step error. This includes a finite-group probability computation, adaptive elimination, a cohomological lift and the dimension correction. It requires realizable profiles and tests, duality, Euler and lifting data, the specified injectivity case, and analytic comparison and transfer estimates.

## The nonsplit Poisson comparison

`Line.poisson_bound` in `LineJoint.lean` and `Line.stratified` in `LineStrata.lean` address the projected conclusion of Corollary 12.3. Let \(L\) denote the fixed local record, \(n\) the effective width-one prime count and \(d\) the dimension defined through the torsion cardinality in `DescentModel`. Let \(\lambda=b^2>0\) be the Poisson mean. Suppose the joint law of \((L,n)\) differs from a product of a specified record law and the Poisson law by at most \(\eta\) on every event. Under the local, global and prime-test hypotheses, the error on any event of \((L,d)\) relative to that same product is at most
\[
   \eta+\sum_h e_h + B/\sqrt{\lambda}.
\]
Here the correction \(s(L)\) has \(|s(L)|\le B\). A discarded stratum costs its entire mass. A tested stratum costs its mass times its conditional bound for failure of \(d=n+s(L)\). Different strata can use different numbers of tests, relaxed spaces, groups and local models. The shift has to be the **same function of the record** across strata. The count approximation is required only after pooling the strata.

The code separates four issues identified in checking the argument.

1. `LineFixedField` and `LineRelative` build on the explicit quotient recording a single surviving cocycle. Its degree is bounded by the old group size times \(|k|\). In the absolute version, an odd-order condition on the level character over the diagonal kernel allows quadratic characters to descend to the residual diagonal image. For the relative estimate one needs characters of the subgroup fixing the cyclotomic level. These might not extend to the full group. `Record.level_quadratic` proves descent directly on that subgroup. Its diagonal image depends on the level and the original two diagonal characters, independently of the test class. `Record.further` handles further surjections with odd-order kernel elements. `Line.stratified` uses this relative argument. The input `Process.RelativeInputs` still requires the class-count estimate on the actual quotient and the hypotheses on the old group and support.
2. `LineRetained` ties the \(m\) tests to distinct effective primes in a finite table. `Descent.dimension` and `Diagram.euler_of_places` are used in the correction proof. The correction depends only on the fixed local record and its size is bounded by the fixed local excess bound plus two. A transfer estimate on the event that any surviving class outside the cyclotomic line escapes suffices. One does not need to compare all events of an entire vector of Frobenius lifts.
3. `LinePoisson` and `LineLaw` prove the translation cost, including truncation at zero. The abstract probability law is defined by nonnegative masses \(w_i\) with \((i+1)w_{i+1}=\lambda w_i\), total mass one, and event probabilities given by suprema of partial sums. For an indicator \(f\), the proof telescopes the differences of \(i(i-\lambda+2b f(i))w_i\) and bounds the remaining square. At every cutoff \(K\ge\lambda\) the terminal term has the correct sign. One step costs at most \(1/b\). The proof iterates in either direction, passes to the supremum and averages over the independent record. The bound permits a shift that depends on \(L\). A bounded shift allowed to see the count itself can force even parity and would invalidate this argument.
4. `LineStrata` requires the probabilities for each tested stratum to agree with its conditional law pushed to the original sample, and the count, dimension and value of the shift to agree under this map. The stratum record itself need not equal the global record. The law `Trials.Law` permits subprobabilities, so the pooled count estimate has to account for any missing mass. Cells with too few tests may be discarded. The result remains true if one discards everything and is then uninformative.

This verifies a quantitative implication. Instantiating the Poisson mean as \(\xi\log\log X\), proving the joint profile and count approximation by thinning, bounding all costs by terms tending to zero, and deducing the full sampling law with both raw and thinned counts remain open in Lean.

## What a specialist should check first

| Priority | Remaining question | What would close it |
| --- | --- | --- |
| 1 | Does the baseline represent the actual twist, with the right sign and Weil pairing? | Construct the untwisted Weil lattice, the geometric order action and two division sequences. Prove the column identities, identify the actual characters and check the relation between the scalar character and the multiplier. |
| 2 | Can the local constructors all be applied to the same objects? | Instantiate the actual local embeddings and point charts, good reduction and wild reduction maps, and the untwisted Weil and invariant data. Supply the geometric comparison at every omitted or changing site. |
| 3 | Is the normalization the arithmetic one throughout the system? | Identify a compatible tower of local fundamental classes, prove the actual restriction and reciprocity hypotheses, and instantiate the support comparisons. |
| 4 | Does the calculated variation control a positive-density family? | Establish the marked support comparisons in the arithmetic model, the conductor and exceptional-field estimates, and the required uniform limiting argument. |

The signed matrix statement requires some site with zero positive residual degree-zero term, written `(G.pos s).u0 = ⊥`. Full vanishing of the positive complex at that site would be stronger. The statement also needs a site carrying a specified scalar class. The sites interface also has two distinct marked labels. A support without these features needs a separate enlargement and comparison argument. The coefficient field is of odd prime size. The framework concerns the abelian switch groups in this draft. It proves no new point from one Selmer dimension and makes no deduction of Tate–Shafarevich finiteness from weak BSD.

## Verification and reproduction

The archive includes the earlier paper and reviews for context. The file `lean/Statements.txt` contains the elaborated Lean signatures of the main results and input structures, with proof terms abbreviated by the printer. The current verification record is in `lean/CHECKS.txt`, `lean/DEPENDENCIES.txt` and `lean/REPEATED_NAMES.txt`. The prior 247 module sources are unchanged. There are **164 new modules** and **411 modules plus the import root** overall. The new source totals 20,717 lines. Counts include supporting infrastructure.

A first combined replay reported a collision between private helper names generated by the simplifier. The final sources replace the problematic automatic rewrites, and the affected modules and their dependents were rebuilt. The replay checks for conflicting types under repeated full names. The repeated compiler-generated equation signatures are recorded. The skip count consists of 14,320 unsafe and seven partial entries, all non-theorems. The latter seven are generated `_unsafe_rec` declarations. `lean/Skipped.lean` prints the flags and names for independent inspection. Run it with `lake env lean --run Skipped.lean` after building. The checker rejects any skipped theorem or new project axiom. It replays the safe project declarations against imported dependencies. The replay operates on unique declaration names and the theorem count includes compiler-generated helpers.

```text
Kernel replay passed for 11900 safe declarations. Skipped 14327 unsafe or partial declarations.
7620 theorem declarations including generated helpers. Dependencies #[propext, Quot.sound, Classical.choice]
```

The dependency audit checks 25 theorem routes. It distinguishes the main matrix calculation from local constructors, scalar comparisons, the marked variation, prime sampling and the nonsplit argument. It checks actual transitive uses in Lean. It cannot certify that the hypotheses are satisfied in arithmetic or that the definitions agree with every intended paper convention.

Use Lean and Mathlib 4.19.0. Run `python3 audit.py` at the archive root to verify the fingerprints, transcript, dependency schedule and finite examples. From `lean/`, run `lake update`, `lake exe cache get` and `bash check.sh`. With a prepared dependency cache use `lake env bash check.sh prepared`. Set `SELMER_SERIAL=1` for serial batches. The supplied transcript combines verified strict builds of unchanged modules with new strict builds and a fresh combined replay. The Python audit and finite examples are additional checks and do not run Lean.


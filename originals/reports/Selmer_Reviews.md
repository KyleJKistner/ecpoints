# Which hypotheses can be removed?

**Review record for the 20 December 2026 revision**

These are editorial summaries of independent GPT-6.3 reviews. The reviewers started with separate conversations and the manuscript or specified source files. They could see the same workspace and were instructed to exclude earlier reports. Some reviews concern an intermediate version. I have recorded the changes they motivated separately from their conclusions. These checks are correlated, especially where the arguments depend on the same earlier lemma. They do not replace human peer review or establish priority.

## Arithmetic scope

| Question | Outcome after revision | What the review relied on |
| --- | --- | --- |
| Is ordinary, non-anomalous reduction or vanishing of local torsion necessary for the proposed cyclic degree-\(p\) integral law? | Both restrictions have been removed. The refined law uses a sum of norm defects. | The earlier joint Haar theorem and its local Kummer comparison. |
| Does the rank argument require full image? | The revised proof takes irreducibility over \(\mathbf F_p\) at odd \(p\). | The common paired model, selection estimate and general rank argument for full image. |
| How far does the fixed-part statement go? | Every curve and prime for the joint Gaussian limit. A nonidentity scalar at odd \(p\) suffices for an integral diagram. | Finite-coefficient duality, the local norm calculation and fixed-field conductor counting. This part is independent of the mixed derivative calculation. |
| What happens with a nonsplit rational isogeny? | The residual dimension has a Poisson approximation. The joint Haar rule can fail in degree \(p\). For projected order at least \(p^2\) the marginal distance tends to one. | The local conditions, conductor sampling and bounded-degree Chebotarev estimate. These results do not rely on the original Haar conclusion. |
| Can simultaneous stability include quadratic fields? | The simultaneous claim is false because \(2^\infty\)-Selmer corank increases on a set of positive lower density. | The coprime twist root number formula, the unconditional 2-parity theorem over the rationals and isogeny invariance of corank. |

### 1. Removing the local reduction conditions

The reviewer of the added integral-law section checked the boundary map in the norm sequence. For \(pQ=P\), the diagonal point \(iQ\) lifts \(P\) through the norm. Its coboundary represents the original Kummer class in the twist kernel. This identifies the intersection even when local \(p\)-torsion is present. The reviewer also checked the Poitou–Tate dimension cancellation and parity in the quotient by that intersection.

The reviewer distinguished the lower bound on silent positions after conditioning from the estimate for the number of width-one tests before conditioning. The revised text gives both estimates, explains division on nonempty fibres and states the averaged nature of the Haar approximation. A bounded shift disappears in the marginal law by smoothing the width-one Poisson variable **before** applying the parity kernel. The correction remains when the good-prime count is retained.

### 2. Irreducible images of order prime to \(p\)

The reviewer checked the use of a single silent conductor factor, the independence of the radical coordinates, the fixed quadratic subfields in the analytic estimate, and the width-two graph calculation. The review found a scope error in the language about width one. The exclusion is only among good conductor primes. Other good primes can have width one. The revised statement also specifies that the entire marked prime is resampled. The asserted independence does not condition on that rational prime.

The reviewer obtained the same \(P^2\) transition and checked the two normalizing constants for the example \(y^2=x^3-x\). For an image of order prime to three in this example the active primes contribute in steps of two. An arbitrary odd shift cannot be removed by smoothing. The squared normalization in the central limit statement by itself gives no asymptotic for the actual variance of the logarithmic order.

### 3. Fixed parts and simultaneous projections

A separate referee examined the uniform length comparison, including rational torsion and the real place at two, and the corrected presentation with its projection and reverse arrows. Suggested clarifications are incorporated in the finite comparison, transition in the level and identity-class estimates. In particular the local norm quotient can be killed by the local degree without being killed by the exponent of the global quotient. The model keeps it as a separate factor.

A further review checked the improvement of the covariance remainder under the scalar condition. The proof uses a split good block at each relevant level and the mixed-moment estimate for the bounded local profile. For arbitrary curves the stated error is \(O(\sqrt T)\). The same reviewer checked the quadratic obstruction. Selmer parity alone does not identify the parity of the Mordell–Weil rank in this argument.


### 4. The nonsplit isogeny case

Two independent reviewers examined the residual growth argument. They checked the two line conditions at width one, both subtractions of global invariants, the exceptional cyclotomic line and the lifting via the symmetric degree-one pairing. The revision specifies that a whole marked prime is varied and uses the absolute Fourier error before summing over vectors. The proposed failure of the joint law for \(y^2=x^3+1\) at three concerns the data that the theorem retains. In this example they determine the character. It says nothing by itself about the marginal degree-three law.

A separate review checked the Poisson refinement. The original growth estimate would not suffice. The proof retains the labels at the bad places, uses inertia to give independent good-prime coordinates over that base and replaces the bad-place marginal by its actual distribution before averaging. Only then is the random thinning valid with those data retained.

One reviewer proposed a second-layer extension for projected order at least \(p^2\). A fresh reviewer checked its proof, including the boundary case \(p=3,\ a=2\). At an ineffective prime of width one it is enough for the unramified image of the submodule to lie in the second Kummer condition. In the Haar model the expected number of nonzero kernel vectors in the reduced symmetric matrix is at most one. Under the arithmetic law the second width instead grows at least linearly in \(\log\log X\) with high probability. This separates even the marginal laws.

### 5. Two invariant lines

The independent referee caught an incorrect intermediate dimension in the proof of tightness. For the relaxed image \(Y\) and the unramified line \(U\), the annihilator of \(Y+U\) has dimension \(b_0=1-\dim Y+a_0\). The correct dimension of \(Y\) is therefore \(1+a_0-b_0\). The case split and transition probabilities already used those dimensions. The referee checked the omitted prime, the cyclotomic exception, the drift and the tail comparison.


## Reviews of the continuous cochain formalization

Three separate reviewers examined successive sets of Lean statements. These were mathematical reviews of formal hypotheses and how they would be instantiated. The build record is a distinct check.

1. **Fibre and local arithmetic.** The first reviewer found a genuine problem with applying the inertia-kernel criterion after adding an unramified coordinate. If the original residue degree is prime to \(p\), the refinement can introduce a kernel of order \(p\) disjoint from inertia. The revised proof applies the criterion before refinement. It transports the comparison using the bijection on inertia. The normalization of the base valuation at the rational prime also has to be distinguished from the valuation on a ramified extension.
2. **Continuous switch.** The second reviewer checked the sign, ordinary transpose and basis convention and found no hypothesis simply asserting the target matrix. The reviewer emphasized that the residual field tests still require actual integral lifts and certain integral positive cup primitives. The revised formulation constructs the continuous square, derives the old cup primitive from the old data and descends the enlarged basis. The old model and chart data have arithmetic content.
3. **Comparison of supports.** The third reviewer identified a missing intermediate model in the old route to comparison. A new proof inserts the central Frobenius in the unramified bar cochains, divides by Frobenius minus one at silent sites, and uses the resulting section before inflation. The endpoint comparison is now proved under the actual pullback, scalar-invariant and residual-alignment assumptions. The same reviewer pointed out that the current site structure carries two distinguished places even for old diagrams. An application to a singleton finite support would require an auxiliary silent place or a change of encoding. This issue is specific to the formal setup.

These reviewer comments predate some of the final build and integration work. The reviewers did not independently establish every premise in the underlying number theory. In particular the global paired presentation over the mixed-characteristic group ring, the use of continuous Galois duality and the uniform analytic sampling estimates remain appropriate subjects for specialist review.


## Final cross-checks

- A further independent reviewer checked the split-case boundary process and the restoration at the omitted prime. For trivial determinant kernel and no rational \(p\)-torsion, the full residual distribution remains open in the draft. The bounded comparison with the auxiliary law still gives tightness. The manuscript now specifies the information used to choose coordinates and the convention on discarded histories.
- A separate referee read Theorem A and its dependencies in the assembled article. The reviewer found no omitted image type or misapplication of the stated prime estimates. In particular the growth proof needs the correction to be a function of the retained profile with high probability. A bounded error could otherwise conceal a parity bias. The reviewer also distinguished the single-projection result from any claim of across-projection independence. This is an assessment of a proposed proof, with no claim of priority.
- The package includes an exact finite test of 2,310 states in the split-case chain and of the determinant-kernel counts for the three mod-three images. Those tests check the finite formulas only.
- Strict Lean compilation and replay passed after refactoring a compact-cochain definition to avoid duplicate compiler-generated private names. There are 176 local source modules and one import root. The replay checked 7,181 safe declarations and skipped 7,853 compiler or runtime declarations classified as unsafe or partial. It rejects a skipped theorem. The 4,497 theorem entries include generated helpers. Their dependency set consists of propositional extensionality, classical choice and quotient soundness.

For orientation, the highest-value independent checks by a number theorist would be the conditional prime sampling for growing supports, the nonsplit quotient-line elimination and local graph arguments, and the compatibility of the common mixed-characteristic presentation with the finite specializations. The first two concern Theorem A. The last is required for the stronger Haar and rank statements.


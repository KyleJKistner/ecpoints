# One Selmer matrix across twists

**Proof-risk review and Lean verification supplement · 20 December 2026**

## Verdict

The algebraic core of Lemma 1.3 now has a conditional Lean proof. It produces one matrix whose specializations compute the specified Selmer subgroups and dual quotients. The same matrix gives the transposed difference of two marked Frobenius values under the comparison and degree conditions below. In particular, a proof can choose the matrix before applying the calculation to different successful marks.

The largest remaining uncertainty in this step is arithmetic. We have yet to build the input data in Lean for the elliptic curves and primes allowed by the paper. An arithmetic incompatibility could still prevent application of a correct abstract theorem. **The full distribution and stability theorems remain paper proofs.**

I selected the common presentation and its use in the marked calculation because a failure here would compromise the integral distribution argument, including the extension to arbitrary reduction and its use in Theorem 7.1. Theorem A concerns the residual generator count. It has a different argument and this work does not verify it.

The paper in the archive is the unchanged research draft. The main references are Lemma 1.3 in `paper/ranklocal.tex`, the marked calculation in `paper/rank.tex`, the change of local conditions in `paper/rankgeneral.tex` and the paired model in `paper/paired.tex`.

## Why this step was sensitive

Knowing that each twist has a matrix would leave a serious ambiguity. If its coordinates could be chosen after seeing the primes, a calculation of a matrix entry for one pair of primes could fail to constrain the matrix used for the other pairs. The paper needs a common choice and a precise rule for which entries survive a change of coordinates.

There is also a genuine algebraic trap. Consider the skew matrix

\[
A = \begin{pmatrix}0&3\\-3&0\end{pmatrix}
\quad\text{over }\mathbf Z/9.
\]

Modulo 3 the matrix is zero, so the first basis vector belongs to its kernel. Every vector in the original kernel has both coordinates divisible by 3. None reduces to that basis vector. Lean verifies this example in `NonflatExample.obstruction`. It refutes a possible shortcut involving lifts of kernel vectors. It gives no counterexample to the paper.

The checked argument works with the maps and homotopies of the complex. They descend to the quotient under the proved coefficient and positive-term conditions. Only then does the argument identify the new kernel with first cohomology. This permits specializations that lose exactness.

## The three statements to inspect

All source paths below are relative to `lean/Selmer/` and names have the common namespace `Selmer`.

| File and declaration | What the conclusion says | Main qualification |
| --- | --- | --- |
| `SwitchIntegral.lean` · `SwitchRing.binary_family` | One paired matrix works for every binary choice, including the all-zero vector. | Requires local and coefficient data for each binary vector. |
| `SwitchFrobenius.lean` · `SwitchRing.binary_frobenius` | One matrix has both those specializations and the calculated derivative for a specified pair of marks. | The actual Frobenius difference must be annihilated by the indicated ideal. |
| `SwitchAny.lean` · `SwitchRing.frobenius_of_realization` | The calculation applies to **any** fixed normalized realization. Constant coefficients factor through the residue field. | Each new application needs compatible marked data and a top-degree condition. |

### The binary family

Write \(R\) for the finite chain ring, \(k\) for the residual field, \(G=C_p^\iota\), and \(B=R[G]\) for the actual finite convolution algebra with inversion on group elements. Given the source diagram and a basis \(b\) of the residual global Selmer space, the result supplies a matrix \(\Delta\) satisfying

\[
 \Delta^\dagger=-\Delta,\qquad \bar\Delta=0,\qquad
 \operatorname{Realizes}(b,\Delta).
\]

The last predicate includes the comparison with the cochain complex and the chosen residual basis. For \(e\in\{0,1\}^\iota\), evaluation sends \(g_i\) to \(\zeta^{e_i}\). The proof constructs equivalences

\[
 \ker\Delta_e \simeq_R S^{\mathrm{fin}}_e,\qquad
 \operatorname{coker}\Delta_e
 \simeq_J (S_e^{\infty})^{\vee,*}/\pi^m(S_e^{\infty})^{\vee,*}.
\]

Here \(S^{\mathrm{fin}}_e\) is a subgroup of continuous global \(H^1\) for the finite diagram. The infinite subgroup is defined on the supplied full group, with the retained local conditions and vanishing on the supplied outside inertia groups. The star indicates the contragredient action. The character target is the \(p\)-primary subgroup of \(\mathbf Q/\mathbf Z\). The coefficient map \(J\to R\) gives the left side its \(J\)-module structure. The intended cyclotomic quotient and identification with the paper's \(X_\chi\) still need arithmetic construction.

The local data contain no matrix or identification of global cohomology with a matrix kernel. The earlier abstract specialization step accepted a kernel-to-torsion equivalence as an input. The new proof constructs it from the complex, the torsion sequence, vanishing of invariants and the local comparisons. `integral_family` treats all exponent vectors if supplied with correspondingly more data. The binary theorem only asks for the vectors used by the paper.

### The marked calculation

Let \(C\) be a finite coefficient algebra for the already selected directions. Send each \(g_i\) to \(1+t_i\) in \(C[\varepsilon]/(\varepsilon^2)\), with \(t_i^2=0\), \(t_h=\varepsilon\), and zero \(\varepsilon\)-component for the other \(t_i\). Products of different \(t_i\) may survive. The formal character evaluates a group element to the product of its individual factors. With \(\nu_h=-\psi_h\), its first-order part is minus the new exponent times its constant part. This sign is checked even in the presence of earlier switches.

The target in `ActionSwitch.Sources.target` in `SwitchOriginal.lean` is computed from prepared cochains and the two marked Frobenius elements. In the notation of the paper the conclusion is

\[
 \Delta\big|_{g_i=1+t_i} =
 \varepsilon\big(Z(\sigma_1)-Z(\sigma_0)\big)^t .
\]

`binary_frobenius` constructs the smaller marked comparison by descent and proves this equality for the matrix giving all the binary cokernels. The lower-level `binary_marked` takes the smaller comparison as input. A reader auditing circularity should start with the former and inspect `MixedExcisionMarked.lean`.

For reuse, choose the matrix once with `binary_family` and retain its realization witness. Apply `frobenius_of_realization` to that witness for each compatible choice of marks. This version uses \(I=\ker(C\to k)\), \(I^{n+1}=0\), and entries of the computed difference in \(I^n\). Multiplication by \(I\) therefore kills those entries. The comparison becomes a literal matrix equality. **Getting the marks to hit a prescribed matrix is a separate problem.**

## What protects the comparison

- **Change of coefficients.** `MixedModel`, `MixedRealization`, `QuotientKernel`, `FibreKernel` and `TwistFamily` construct the common model and the specialized cohomology comparison. The integral construction uses a residue map. It does not require a field section into a mixed-characteristic ring.
- **Pairing and coordinates.** `MixedTrace` and `MixedTraceModel` construct the trace from scalar cocycle invariants and reciprocity. `MixedRigidity` and `PairedRigidity` prove an exact congruence \(V^\dagger M'V=\phi(M)\), \(V\equiv 1\) modulo the residual ideal, for compatible realizations with a common normalization and an involution-preserving coefficient map. This works for singular matrices. In general equality of the raw matrices is stronger than the conclusion. The leading terms agree when lower terms vanish.
- **Local control.** `KummerPreimagePlaces`, `KummerPreimageTower` and `OrdinaryControl` handle geometric division towers, silent places and full ordinary positive cochains. `SwitchRing.Integral` allows the choice to vary by place.
- **Support changes.** `AllPlacesInflation`, `AllPlaces` and `AllPlacesDual` handle descent along a quotient with kernel topologically normally generated by the given inertia. The `MixedExcision` files compare different retained sets using the supplied local data. `SwitchSite` transports a marked calculation when the underlying sites, filters, diagram and trace data agree literally, including equality of dependently typed objects. Arbitrary isomorphic choices require a separate identification.

## What independent review changed

A reviewer found that the initial geometric and silent alternatives both forced the positive degree-two cochains to vanish. That excluded the full ordinary complex at \(p\) in Lemma 1.3. The revised proof has a third branch. If a primitive \(y\) corrects a cocycle into the infinite ordinary line \(W\), then \(\pi^m y\) is fixed modulo \(W\). Quotient invariant vanishing puts \(\pi^m y\) in \(W\). Dividing there lets us subtract an element of \(W\) from \(y\) and descend the correction to finite coefficients. This proves the finite preimage test. The identification of the infinite ordinary condition with the actual Kummer image for wild twists remains an input.

Other reviews led to the explicit all-binary quantifier, the use of the same matrix in both calculations, and the separate statement for an arbitrarily fixed realization. The source reviews checked the mathematical fit. The compiler and kernel checks are recorded separately below.

## Remaining proof risks

| Priority | What must still be established | Why it matters |
| --- | --- | --- |
| 1 | Instantiate the global representation, actual cyclotomic quotient, twists, sites and integral local models. Prove the local cochain images match at all switches, including the wild ordinary Kummer comparison or the saturated two-term model for arbitrary reduction. | This would connect the conditional theorem to the class of curves claimed in the paper. |
| 2 | Supply arithmetic scalar invariants with the required normalization, cup-product data, vanishing, Euler dimensions, local Tate duality, compact and global duality and the cohomological-dimension bounds. | These are substantive fields of `MixedTrace.Data.Input` and `ContinuousFibre.Chart.Family`. The code does not derive them from irreducibility. |
| 3 | Instantiate the truncated polynomial ring and all marked support comparisons. Prove the required lower-degree agreements and the supply of successful prime pairs for growing supports. | The computed derivative alone gives no distribution law or success probability. |
| Separate argument | Verify the nonsplit quotient-line elimination and the global probability limits. | These risks remain for the residual theorem and related claims. |

The general types permit degenerate cases, including zero modules and a root with order dividing \(p\). The site type uses two distinguished places. No nondegenerate elliptic-curve example satisfying the whole input package has been constructed here. No curve or prime restriction is removed by this verification supplement.

## Reproduction and evidence

The archive has 247 Lean library modules plus the import root. All 176 earlier library sources are unchanged. The 71 additional modules were checked in dependency order with Lean 4.19.0, trust level zero and warnings treated as errors. The transcript combines the successful strict batches for the final source versions and a new replay of the complete project. It is not a transcript of a single invocation of the release script.

```text
Kernel replay passed for 8618 safe declarations. Skipped 9844 unsafe or partial declarations.
5484 theorem declarations including generated helpers. Dependencies #[propext, Quot.sound, Classical.choice]
```

The replay imports the external dependencies separately and rechecks the project's safe declarations. It rejects any skipped theorem, project axiom or theorem dependency outside the reported standard set. Declaration totals include generated helpers. Three repeated compiler-generated equation names occur across modules. Replay uses unique names, while the theorem tally counts module entries.

A separate dependency audit in `lean/Reach.lean` traverses the declarations reached through types and proof terms. It confirms that `binary_frobenius` reaches the common construction, quotient comparison, both local proofs, duality, signed action, marked descent and excision. It also checks the marked path from `frobenius_of_realization`. The recorded output is in `lean/DEPENDENCIES.txt`. This checks the wiring. The mathematical fit of the hypotheses still calls for specialist review.

From the extracted archive root run `python3 audit.py` for checksums, the source and transcript checks, and the recorded finite examples. For a fresh Lean check follow `lean/README.md` with the pinned toolchain and Mathlib. No compiled libraries are bundled. The paper and prior reviews remain available for comparison.

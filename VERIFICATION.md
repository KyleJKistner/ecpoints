# Verification guide

## External theorems in family 386

The [December 19 release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/history.md) and [formal scope](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) distinguish the base fields. The links below point to solution files at the commit used for independent checking.

| Input | Scope and use |
| --- | --- |
| [Weak BSD](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L86-L104) | Every elliptic curve over $\mathbf Q$, including each rational quadratic twist. The order of vanishing at one equals the rank. The general leading coefficient and analytic rank equality over arbitrary number fields lie outside this theorem. |
| [Sha finiteness](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Comparator.lean#L67-L116) | Every abelian variety over every number field. This applies separately over the base, each intermediate field and the normal closure. It supplies [O] in Cubic Growth and (Fin) in Extension Parity. |
| [Selmer comparison](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Statement/Selmer.lean#L192-L209) and [proof](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV.lean#L17-L19) | Every prime and number field extension. It identifies the corank with the rank and compares the rational Tate module of the infinite Selmer group with the point representation over $\mathbf Q_p$, equivariantly. Integral group structure and finite-level statistics require further arguments. |

Andrew Sutherland's [independent export checks](https://math.mit.edu/~drew/openai-bsd/) report eight successful checks each for the weak BSD, elliptic Sha and general abelian-variety Sha challenges, as part of 48 successful checks on six challenges. The separate Selmer comparison is in the repository. The equality of coranks also follows directly from the Kummer sequence and the checked finiteness theorem. This review inspected the sources and the external check report. It did not rerun those kernels or audit every definition. The checks cover none of our field counts or distribution arguments.

**Which Riemann hypothesis?** [Family 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) also treats rational elliptic curves and thus their rational quadratic twists. [Family 384](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/384.md) includes Dedekind zeta functions. It can enter a least-prime estimate. Neither of these statements by itself covers twists of the elliptic curve by order-three Dirichlet characters or standard two-dimensional representations of $S_3$. The [cubic analytic argument](papers/cubic-rank/Cubic_Analytic.tex) keeps its full hypothesis G explicit. Its final discussion identifies a further preprint that would supply G if accepted. The [review](reviews/cubic/Moments.md) also identifies the remaining analytic estimates and the passage from simple zeros to points.

## What a single Selmer dimension tells us

For an elliptic curve over a number field $K$, subtract the rational $p$-torsion term when using the finite Selmer group. The Kummer sequence gives

$$
d_K=\dim_{\mathbf F_p}\operatorname{Sel}_p(E/K)-\dim_{\mathbf F_p}E(K)[p]
=\operatorname{rank}E(K)+\dim_{\mathbf F_p}\mathrm{Sha}(E/K)[p].
$$

The [Cassels–Tate pairing for an elliptic curve](https://math.mit.edu/~poonen/papers/sha.pdf#page=1) is alternating and nondegenerate after quotienting by the divisible subgroup. Finiteness makes the pairing perfect on the full primary part. Its elementary divisors come in pairs, so the last dimension is even.

| Information | Conclusion |
| --- | --- |
| $d_K=0$ or $1$ | The rank equals $d_K$ and the $p$-primary part of Sha vanishes. A raw Selmer dimension of one could still be accounted for by a torsion point. |
| $d_K=2$ | Rank two or rank zero with two dimensions of $\mathrm{Sha}[p]$ remain possible from these data. |
| $d_L-d_K=1$ for an extension $L/K$ | The rank gain is odd and hence positive. These dimensions alone give no general upper bound of one on the gain. |
| One class in a projected or auxiliary space | Check the comparison with the actual Selmer group, its torsion term and its pairing before using this calculation. |

This explains why a doubled primary group is the natural target in [Relative BSD §8](text/bsd/Relative_BSD.txt). Proving that a particular doubled group occurs while the point group stays fixed is an additional construction.

## Follow-up proofs and calculations

Use the following checks separately from the historical replay. The expanded source archives are left intact.

| Evidence | What a successful run verifies |
| --- | --- |
| [Distribution Lean package](formalization/distribution/README.md) | The rank inequality, primitivity and full symmetric action for the quartic family, plus infinitude up to field isomorphism. [Local kernel replay](formalization/distribution/REPLAY.txt) rechecked 767 safe declarations, including 564 theorem declarations with generated helpers. The other files prove implications under named hypotheses, including the cubic local-to-global calculation. The build and transitive axiom audit ran with cached mathlib 4.19.0. |
| [Selmer additions](formalization/selmer-audits/README.md) | Cup-product tests, primitive tuples, prime-power presentations and differences under explicit hypotheses. The [axiom check](formalization/selmer-audits/AXIOMS.txt) covers 420 theorem declarations across 14 additional modules. These were compiled and audited against matching compiled Selmer sources. Neither supplemental audit is an independent replay of mathlib. |
| [Quartic certificate](checks/test_quartic_family.py) | Discriminant identity, separability and factorization checks for the [written disjointness argument](QUARTIC.md#why-infinitely-many-fields-occur). The group and ramification deductions there require mathematical reasoning. |
| [Prescribed ranks](reviews/prescribed/README.md), [distributions](reviews/Distribution.md), [Selmer calculations](checks/selmer/) | Finite examples and bounds, including twist certificates, local sign cases and explicit field lists. Tests of finite identities do not establish an asymptotic. |

The research run passed 79 unit tests and seven standalone Selmer scripts. The separate paper run reproduced 12 transcripts. From the repository root, run the Python checks with assertions enabled. The paper transcripts require SymPy. The two Lean projects have their own pinned dependencies.

~~~sh
python3 -B tools/check_research.py
python3 -B tools/check_papers.py
(cd formalization/distribution && lake exe cache get && lake build && lake env lean -DwarningAsError=true Audit.lean && lake env lean --run Replay.lean)
bash formalization/selmer-audits/check.sh
~~~

The [original model replay](#reading-the-replay-record) is a separate, longer check.

## What would invalidate the main deduction?

The [same-degree rank argument](SYNTHESIS.md) and the abelian distribution law depend on different proofs. The [audit](AUDIT.md) details the arithmetic inputs and a shorter denominator argument for all five examples. The successful Selmer replay leaves the following three issues open.

| Input to the rank argument | What needs to hold | Effect if it fails |
| --- | --- | --- |
| [Primitive BSD §10](text/bsd/Primitive_BSD.txt) | The character projections must be nonzero with the claimed multiplicities for every character, including those of 3-power order. In §10 the auxiliary conductor is squarefree, away from 3 and 37. To obtain a factor of order $3^a$, an auxiliary prime $q$ must satisfy $3^{a+1}\mid q+1$ in (6). The fields must allow simultaneous avoidance of the finite division-field compositum over the quadratic base. | The rank of the initial field or the residual images required for the next step would be unknown. |
| [Odd Step](text/degrees/OddStep.txt) and [All Degrees §§3–5](text/degrees/All_Degrees.txt) | Verify the separate unit correction at three, preservation of all required images during iteration and a linear count of final quadratic extensions preserving the full point group over an arbitrary fixed base. | Infinitely many successful lower fields alone give no positive proportion. In the case of a single final quadratic step the synthesis also gives a route through Quadratic Layers. |
| [Solvable Count §§1–7](text/degrees/Solvable_Count.txt) | Check the uniform dependence on the base discriminant, especially the primitive solvable case. The quadratic summation needs an exponent strictly below $3/2$. | The constructed linear lower counts would remain, but the general positive proportions would need a different upper bound. The cubic tower case has its own upper bound. |

### Independent finite calculations

Run `python3 -B -m unittest discover -s checks -v` from the repository root. These are new checks for the synthesis. The [original programs](#checking-the-restored-packages) have a separate check.

- [Base curve](checks/test_base_curve.py) reconstructs the two 38-column systems in Primitive BSD, Proposition 9.1. Each has rank 37 modulo 101 and a nonzero integral kernel vector. Together those facts fix the matrix rank over $\mathbf Q$. The code evaluates the first character sums by continued fractions, including $J_0=-2$, and confirms the analytic tail bound $531/5120<1/8$. The checks assume the analytic and modular-symbol identities. This calculation makes no assertion about the Mordell–Weil rank.
- [Synthesis examples](checks/test_synthesis.py) test the character counts in the rank table, the two division cubics, the signed-discriminant counterexample, and the conversion of local masses into probabilities. They take the local masses and signs as inputs.
- [Counting checks](checks/test_counting.py) test the tame permutation indices at selected primes and across all 432 affine permutations in degree nine. They also check the endpoint exponents in both degree-nine counting cases.
- [Rank distribution](checks/test_rank_distribution.py) expands the cubic and quintic sign factors and checks the lower bound from the positive-rank cubic draft, conditional on its descent and field counts. It also checks the latest conversion of local means into the proposed odd and exact-one bounds, the projected determinant cutoff and the finite parity identity. It takes the new local sign bound and analytic estimate as inputs.
- [Rank witnesses](checks/test_rank_witness.py) reconstruct the 32 points in [ICARM entry 4239](https://elliptic-rank.icarm.cloud/curve/4239). The two-descent character rows through prime 479 have rank 32 over the field of two elements. These are the data of Elkies, Klagsbrun and Li. ICARM and NSF grant DMS 2425401 are acknowledged.
- [Quartic weights](checks/test_quartic_weight.py) use integer bounds for the Dirichlet series and the Euler product. They certify a lower bound of $13056825231/309200157211>0.042$ using the stated field-counting formulas. These two checks are independent implementations of the finite parts of [Quartic Mixture §7](text/distribution/Quartic_Mixture.txt).

These calculations cannot certify the character projections for every extension, the field counts, the limit laws or the prescribed-rank theorem.

## Which matrix can the abelian argument use?

The common-matrix argument has two different timing requirements. The sequence in [Selmer Dichotomy §§1.4–1.5](text/selmer/Selmer_Dichotomy.txt) and [Prime Selection, pp. 1–2 and 8](text/verification/Prime_Selection.txt) is as follows.

1. Draw the first tuple of marked primes. At each position in the second tuple, choose the test field and target using the first tuple and the history already revealed. They must be fixed before revealing the mark being tested. The sample counts degree-one prime ideals in the cyclotomic field. Counting once per rational prime can change the distribution. Inactive marks satisfying the cuts stay in the denominator alone. Conditioning on separate labels at each position preserves independence. A coupled constraint on positions would require another argument.
2. Once the pairs have been drawn, choose **one normalized matrix** with the given residual basis. Every successful array must work for this same matrix, even when the arrays overlap.
3. Draw the independent fair bits choosing which member of each pair to use. The matrix cannot depend on those bits. Allowing a separate choice for each outcome would break the comparison of different specializations.

For $T=\lceil\log\log X\rceil$, a list of up to $T^2+O(1)$ prescribed evaluations can have very small probability. Absolute error before conditioning is insufficient. The prime-selection argument seeks a conditional $\ell^1$ error of $o(T^{-2})$ and probability at least $1/(2D)$ for each feasible class event, outside histories of total mass $o(1)$, for fixed degree bound $D$. The reduction needs uniform estimates for conjugacy-class counts. Its older reference to Lemma 5.3 corresponds to Lemma 6.3 in the revised manuscript.

The [current Selmer source](formalization/selmer/README.md) includes the earlier comparisons. Use the current theorem statements when auditing which hypotheses still enter.

## What changed

| Source | Step addressed | What the calculation assumes |
| --- | --- | --- |
| [One-switch formula](text/verification/Verification_Update.txt) | A change of basis relates a deformed matrix to a transposed difference of Frobenius data. | Paired and normalized presentation, lifts and scalar inputs. The example on page 5 shows why entrywise equality can fail. |
| [Prime selection](text/verification/Prime_Selection.txt) and [review](reviews/Prime_Reviews.md) | Converts endpoint counts for conjugacy classes into a conditional sampling estimate. The history and the new test field may be dependent. | Arithmetic realization and uniform analytic estimates for the endpoint counts. A small probability in the denominator makes uniformity essential. |
| [Arithmetic identification](text/verification/Arithmetic_Identification.txt) and [review](reviews/Arithmetic_Reviews.md) | The indicated trace convention gives scalar $+1$. For a square-zero switch with vanishing old differential and aligned residual bases the formula is $V^\dagger M V=\varepsilon(Z_1-Z_0)^t$. | Cochain, local, duality and normalized trace data. Removing $V$ needs annihilation of the relevant entries. |
| [Proof-risk supplement](reviews/Selmer_Proof_Risk.md) | Constructs a common choice across binary specializations and a comparison for a fixed realization. | The local comparison and marked data must actually exist and agree. The construction does not supply the primes or prove their distribution. |

The supplement updates the verification account in Appendix B of [Selmer Dichotomy](text/selmer/Selmer_Dichotomy.txt). Its three entry points are in the namespace `Selmer.SwitchRing` in the recorded `Selmer_Proof_Risk.zip` project.

| Module under `lean/Selmer/` | Declaration | What to inspect |
| --- | --- | --- |
| `SwitchIntegral.lean` | `binary_family` | A common matrix for every binary vector, including zero. |
| `SwitchFrobenius.lean` | `binary_frobenius` | The same matrix also computes the marked derivative for one specified pair. |
| `SwitchAny.lean` | `frobenius_of_realization` | A fixed normalized realization can be reused for other compatible marks when the top-degree condition holds. |

The supplement reports that `binary_family` constructs the specialized kernel as a subgroup of continuous global $H^1$ and the cokernel as a truncated contragredient dual of the supplied infinite Selmer subgroup. An earlier step took a kernel comparison as input. This revision derives it from the complex and the stated local and coefficient data.

For reuse, write $I$ for the residual ideal in the marked coefficient algebra. The sufficient conditions $I^{n+1}=0$ and entries of the computed difference in $I^n$ make multiplication by $I$ kill those entries. This removes the basis ambiguity in the marked equality. The one-pair theorem assumes the requisite annihilation directly. Neither statement produces marks that realize a prescribed difference.

The archived switch group is a product of copies of $C_p$. The higher-precision step in [Selmer Dichotomy §6.6](text/selmer/Selmer_Dichotomy.txt) uses copies of $C_{p^a}$. Applying the result at that generality requires a separate check of the coefficient rings, characters and specialization argument.

[The later prime-power development](formalization/selmer-audits/README.md#what-the-additional-lean-proofs-do) separates the residue prime, the switch order and the precision. It proves a simultaneous presentation from supplied arithmetic data and gives a sharp threshold for distinct label specializations under the stated hypotheses. For the alternating differences, the readings must still come from one realization. The new results explain part of the comparison needed in §6.6. Verifying the concrete local sites and obtaining the marked arrays with the required probability are separate steps.

The obstruction in `NonflatExample.obstruction` is a useful sanity check. Over the integers modulo nine, the alternating two-by-two matrix with off-diagonal entries 3 and −3 has a kernel consisting entirely of vectors divisible by three. Its reduction modulo three is zero, so every vector is in the reduced kernel. A nonzero reduced kernel vector cannot be lifted to the original kernel. The proof instead compares maps and homotopies before identifying cohomology.

An earlier local model also forced the degree-two positive cochains to vanish. The newer ordinary branch addresses that issue. Identifying the infinite ordinary condition with the Kummer image for wild twists remains an arithmetic obligation.

## Checking the restored packages

Run these commands from the repository root. Use Python 3.10 or newer and Git. The twelve paper scripts were tested with Python 3.15.2 and SymPy 1.14.0. Two of them import SymPy.

```sh
python3 tools/verify_sources.py
python3 tools/check_papers.py
(cd formalization/selmer && python3 -B audit.py)
```

| Check | What was verified |
| --- | --- |
| [Source integrity](tools/verify_sources.py) | Compares the preserved files with their recorded SHA-256 digests and sizes, verifies ZIP integrity and checks each expanded file byte for byte. It also verifies the Git bundle in a temporary bare repository. The digests identify the imported bytes. The original catalog supplied names and sizes. |
| [Paper calculations](tools/check_papers.py) | Twelve scripts matched their transcripts byte for byte. The original nine span the cubic-rank, rank-distribution and all-degrees packages, with all 81 entries in their checksum manifests verified. Three more reproduce the [nonabelian checks](papers/nonabelian/Checks/), including the failing three-leaf example. Those counts use the proposed formula and cannot independently validate it. The local sign calculation included 8,688 residue cases. These tests do not establish the local sign classification or the global asymptotics. |
| [Selmer package](formalization/selmer/audit.py) | Both package audits passed. The new package checked 509 manifest entries, 2,310 split-chain states and 1,245 point comparisons. Reversing the sign above level one was detected in all 816 cases with nonzero shift. The earlier package checked 481 manifest entries. |
| [Source provenance](originals/README.md) | The Git bundle at `85dfba1c9f662a4c62f2548737a81678d5f55d66` and the point-model archive agree on all 510 files. The subtree at `formalization/selmer` is `6b6ae551aadfcc9bfe44a87c30a24c11d0a5751a`. |

For a fresh proof check, follow the [Lean instructions](formalization/selmer/lean/README.md) with Lean and Mathlib 4.19.0. The [elaborated statements](formalization/selmer/lean/Statements.txt) show which inputs the main results still require. Compare the [replay transcript](formalization/selmer/lean/CHECKS.txt) with the [dependency audit](formalization/selmer/lean/DEPENDENCIES.txt).

## Reading the replay record

The original archive verification recorded a Lean 4.19.0 run that on Apple Silicon checked **433 modules plus the import root**. All 448 tracked files under [lean](formalization/selmer/lean/) matched the replay workspace byte for byte. Lean commit `6caaee842e94` and Mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` reproduced the [point-model report](reviews/Selmer_Point_Model.md). The kernel accepted 12,354 safe declarations including 7,977 theorem entries with generated helpers. It skipped 14,633 unsafe and eight partial declarations, with no skipped theorem. All 29 selected dependency checks passed. The only reported axioms were `propext`, `Quot.sound` and `Classical.choice`.

Concatenating `CHECKS.txt` and `DEPENDENCIES.txt` reproduces the fresh log except for the platform in the first line. The remainder has SHA-256 `344ec0f9fbdb98aba14e8f04f1696bfeeb24fe87fb8afba4f180da3c4a48502e`. The [skipped list](formalization/selmer/lean/SKIPPED.txt) matched exactly. The Python audit separately checks transcripts and finite calculations. Run the Lean scripts to repeat the kernel check.

In `FrameNormSigned.lean`, `Selmer.SwitchRing.Frame.Arithmetic.norm_family` constructs two division sequences and derives the comparison of their translates at every level. The previous statement took these comparisons as inputs. The new point action is abstract. The matrix still depends on `ComputedSite` witnesses **for the same constructed frame**, local cup-product injectivity at every site and compact cup-product injectivity. An implication with these premises does not establish that any given curve supplies them. The separate construction in `LinePoissonExistence.lean` supplies the model law. The arithmetic prime-count approximation remains open in this formalization.

### Previous arithmetic checkpoint

The [arithmetic progress report](reviews/Selmer_Arithmetic_Progress.md) supersedes the earlier totals. It records **411 modules plus the import root**, including 164 new modules. The combined replay reports 11,900 safe declarations, of which 7,620 are theorems including generated helpers. It records 14,327 skipped unsafe or partial declarations and no skipped theorem. These are figures from the project transcript. The earlier package audit passed, and all 411 modules remain unchanged in the current source.

The reported result in `FrameSigned.lean` builds a common basis from division points and fixes the scalar trace across specializations. It still takes the arithmetic comparison and duality data as inputs. The `LineStrata.lean` result transfers a joint approximation for a prime count to a dimension law. Proving the prime-count input is a separate step. A complete arithmetic example establishing the distribution from the hypotheses on an elliptic curve remains outstanding.

### Earlier checkpoint

The [supplement](reviews/Selmer_Proof_Risk.md) reports Lean 4.19.0, 247 library modules plus the root, 8,618 replayed safe declarations and 5,484 theorem entries including generated helpers. It reports 9,844 skipped unsafe or partial declarations with no skipped theorems. The reported axiom dependencies are `propext`, `Quot.sound` and `Classical.choice`. These figures describe one cumulative snapshot. Adding totals from earlier snapshots would count the same modules repeatedly.

The documented reproduction procedure starts in the extracted proof-risk package. Run `python3 audit.py` there to check the recorded evidence and finite examples. For a fresh kernel replay follow its `lean/README.md` using the pinned toolchain and Mathlib. The supplement distinguishes the combined strict batch transcript from a single clean invocation. Inspect `lean/Reach.lean` and `lean/DEPENDENCIES.txt` for the dependency audit.

## What remains outside the checks

- Instantiate the global representation, cyclotomic quotient, actual local models, scalar invariants and duality for the curves and primes claimed. The supplement reports no nondegenerate elliptic-curve example instantiating the entire package.
- Check the top-degree and support comparisons, the supply of successful pairs of primes and the required uniform estimates. The residual dichotomy has a separate quotient-line argument.
- In [Cubic Growth](text/cubic/Cubic_Growth.txt) §9, a separate fresh run of [Transfer.lean](papers/cubic-growth/Transfer.lean) with Lean 4.19.0 and warnings treated as errors reproduced all five axiom reports. It checks a characteristic-three injection and dimension bound. Its inputs include two automorphisms with the required relations and zero joint invariants. The field counts, cohomological identifications and rank statements remain outside that proof.
- The [nonabelian dossier](text/extensions/Nonabelian_Dossier.txt) has its own finite-level duality argument. Its checks of finite tables, kernel dimensions and lifting formulas do not constitute a Lean verification of that argument or an enumeration of the relevant fields.

# Mazur–Rubin · Question A

[Question A, p. 2](https://arxiv.org/pdf/1910.12798#page=2) · [Lean theorem](Project/MRField/QuestionAnswer.lean#L22-L43) · [Statement audit](Audit/GoalFull.lean) · [Python and proof data](https://github.com/KyleJKistner/ecpoints/releases/tag/question-a-v1) · [Higher pairings and sources](#higher-pairings-and-sources)

| Source | Entry point |
| --- | --- |
| Point stability | [MRField](Project/MRField/QuestionAnswer.lean) |
| Arithmetic | [LayerConclusion](Project/MRField/LayerConclusion.lean) · [BudgetCounter](Project/MRField/BudgetCounter.lean) |
| Geometry | [LayerActual](Project/MRField/Release/MRGeometry/LayerActual.lean) |
| Auxiliary results | [MRChecks](Project/MRChecks) · [OAI](Project/OAI) |
| Dependencies | [Lean 4.34.1](Project/lean-toolchain) · [Pins](Project/pins.json) · [Vendor](Project/vendor) |
| Provenance | [File hashes](SourceIndex.json) · [Source changes](Audit/Revision.patch) · [OpenAI](Project/OpenAI-SOURCE.txt) · [Yao Xu](Project/Xu-SOURCE.txt) |

## Source audit

```sh
python3 -IB verify.py
```

## Clean Lean build and kernel replay

From a fresh checkout with the pinned toolchain installed.

```sh
python3 -IB verify.py --rebuild
```

## Higher pairings and sources

Barry Mazur and Karl Rubin ask [Question A on p. 2 of *Arithmetic conjectures suggested by the statistical behavior of modular symbols*](https://arxiv.org/pdf/1910.12798#page=2). For a fixed abelian variety over a number field, do the rational points stay the same in a density-one set of cyclic extensions of fixed odd prime-power degree, ordered by conductor norm?

### Varying a pairing while preserving auxiliary data

Peter Koymans, Carlo Pagano and Mark Shusterman (KPS) give a close precedent in §5 of [*Chowla’s non-vanishing conjecture over 𝔽<sub>q</sub>(T)*](https://arxiv.org/abs/2609.11855). Their expansion maps give primitives for cup products on a suitable subgroup ([Propositions 5.7](https://arxiv.org/pdf/2609.11855#page=37) and [5.9](https://arxiv.org/pdf/2609.11855#page=38)). In [Proposition 5.14](https://arxiv.org/pdf/2609.11855#page=42), nested inertia commutators separate one character from the span of the auxiliary characters.

KPS use two Frobenius evaluations in [Theorem 8.11](https://arxiv.org/pdf/2609.11855#page=74). As they explain on [p. 77](https://arxiv.org/pdf/2609.11855#page=77), the resulting symbol could cancel the symbol from the Artin pairing. Proposition 5.14 ensures that a bilinear term survives in the [proof of Theorem 9.7](https://arxiv.org/pdf/2609.11855#page=94).

Here the [scalar cochain](Project/MRField/Release/QAProbeTwin.lean#L97-L111) itself must vary. The [commutator calculation](Project/MRChecks/Inertia.lean#L99-L130) gives two terms. Comparing [consecutive orders](Project/MRChecks/Bipair.lean#L61-L75) on the [same coefficient spaces](Project/MRField/FiniteLayout.lean#L36-L81) reverses the sign of the second term. The two normalized increments therefore sum to twice the first term. At an odd prime, a nonzero first term guarantees that at least one order [changes the cochain values while preserving the prescribed Frobenius data](Project/MRField/FibreMovement.lean#L33-L53).

### Selmer groups and cyclic extensions

- Alexander Smith, *The distribution of ℓ<sup>∞</sup>-Selmer groups in degree ℓ twist families* [I](https://arxiv.org/abs/2207.05674) and [II](https://arxiv.org/abs/2207.05143). [Part II, Example 3.9](https://arxiv.org/pdf/2207.05143#page=16) identifies the obstruction to controlling diagonal entries of symmetric Cassels–Tate pairings.
- Bodi Shaibat, [*Selmer groups at one auxiliary prime and growth in cyclic fields*](https://hexagonmath.org/pdf/2612.03059v1#page=5), Theorem 3, [equation (13)](https://hexagonmath.org/pdf/2612.03059v1#page=7) and [Proposition 7](https://hexagonmath.org/pdf/2612.03059v1#page=9). The [earlier elliptic curve manuscript](https://github.com/KyleJKistner/ecpoints/blob/bd35249f94656d5456d14e63cef9a2742308fe94/formalization/selmer/paper/Cyclic_Stability.tex#L131-L143) adapts Shaibat’s cochain calculation from one auxiliary prime to several.
- Daniel Keliher and Sun Woo Park, [*Distribution of Selmer ranks in prime cyclic extensions*](https://arxiv.org/pdf/2607.01126#page=2). Theorem 1.1 gives related rank bounds under the extended Riemann hypothesis, ordering extensions by the product of ramified primes.

The [earlier manuscript’s bibliography](https://github.com/KyleJKistner/ecpoints/blob/bd35249f94656d5456d14e63cef9a2742308fe94/formalization/selmer/paper/reading.tex#L6-L24) lists the sources for its duality, moment and counting arguments.

### Lean sources

- [Effective sampling](Project/MRField/Effective.lean#L28-L64) uses the [critical-line theorem](Project/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean#L15-L22) from OpenAI’s [*The extended Riemann hypothesis for Dedekind zeta functions*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#family-384).
- The [geometric construction](Project/Adapted-SOURCE.txt) and [definition of points](Project/OAI/NumberTheory/ShaAV/Statement/AbVar.lean#L25-L72) use code from OpenAI’s [*The Mumford–Tate conjecture for abelian varieties*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#family-382) and [*Finiteness of Tate–Shafarevich groups of abelian varieties over number fields*](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md#family-386), respectively.
- The [Galois action on the geometric fiber](Project/Xu-SOURCE.txt) adapts proofs from Yao Xu’s [*The Mumford–Tate conjecture for abelian varieties in Lean*](https://github.com/cadamcat/mumford-tate-lean/tree/8b94b8cc9e0373a62f6c8957239a38a844401bb8/Bridge).

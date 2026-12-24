# Rational points over number fields

## [Mazur–Rubin, Question A](https://arxiv.org/pdf/1910.12798#page=2)

[**Lean theorem**](https://github.com/KyleJKistner/ecpoints/blob/ff0c8ba006b31924ece9b3a4f980b0b40326094e/Project/MRField/QuestionAnswer.lean#L22-L43) · [Statement audit](https://github.com/KyleJKistner/ecpoints/blob/ff0c8ba006b31924ece9b3a4f980b0b40326094e/Audit/GoalFull.lean) · [Lean 4.34.1 source](https://github.com/KyleJKistner/ecpoints/tree/question-a) · [**Download and verify**](https://github.com/KyleJKistner/ecpoints/releases/tag/question-a-v1) · [References](#question-a-references)

| Contents | Download |
| --- | --- |
| [algebra.py](formalization/question-a/algebra.py) · [verify.py](formalization/question-a/verify.py) | [Question_A.zip](https://github.com/KyleJKistner/ecpoints/releases/download/question-a-v1/Question_A.zip) · 8 KB |
| Proof data for `verify.py` | [proof.ndjson.xz](https://github.com/KyleJKistner/ecpoints/releases/download/question-a-v1/proof.ndjson.xz) · 331 MiB |

Download both files to the same directory.

```sh
unzip Question_A.zip
python3 -IB algebra.py
python3 -IB verify.py --fetch
```

Python 3.9+ · 4 GiB of temporary space · `--fetch` downloads [ConLeche](https://github.com/leanprover/con-leche) from [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0).

### Question A references

The higher-pairing argument has a close precedent in §5 of [Peter Koymans, Carlo Pagano and Mark Shusterman, *Chowla’s non-vanishing conjecture over 𝔽<sub>q</sub>(T)*](https://arxiv.org/abs/2609.11855) (KPS). In [Proposition 5.14](https://arxiv.org/pdf/2609.11855#page=42), they use nested inertia commutators to vary one character while keeping the auxiliary characters fixed.

In [Example 3.9 of his second paper on twist families](https://arxiv.org/pdf/2207.05143#page=16), Alexander Smith explains the difficulty of controlling diagonal entries of symmetric pairings. The [earlier elliptic curve manuscript](formalization/selmer/paper/Cyclic_Stability.tex#L131-L143) adapts [Bodi Shaibat’s calculation at one auxiliary prime](https://hexagonmath.org/pdf/2612.03059v1#page=5) to several primes and cites the [rank bounds of Daniel Keliher and Sun Woo Park](https://arxiv.org/pdf/2607.01126#page=2).

See [Higher pairings and sources](https://github.com/KyleJKistner/ecpoints/blob/question-a/README.md#higher-pairings-and-sources) for the comparison with KPS, the corresponding Lean proofs and the formal dependencies.

## Reading and reproducing the work

[Research overview](RESEARCH.md) · [Results and hypotheses](RESULTS.md) · [Manuscripts](INVENTORY.md) · [Verification](VERIFICATION.md)

| Topic | Sources |
| --- | --- |
| Primitive quartics | [Construction](QUARTIC.md) · [Lean proof](formalization/distribution/ECPoints/QuarticPrimitive.lean) · [Infinitude](formalization/distribution/ECPoints/QuarticInfinite.lean) |
| Rank distribution | [Cubic and quartic fields](RANK_DISTRIBUTION.md) · [Review](reviews/Distribution.md) · [Lean](formalization/distribution/README.md) |
| Prescribed ranks | [Synthesis](SYNTHESIS.md) · [Review](reviews/prescribed/README.md) |
| Selmer groups and extensions | [Formalization](formalization/selmer/README.md) · [Follow-up and reviews](formalization/selmer-audits/README.md) |
| Archive | [Original sources](originals/README.md) · [Catalog](catalog.csv) · [Reproduction commands](RESEARCH.md#working-with-the-sources) |

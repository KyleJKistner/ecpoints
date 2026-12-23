# Rational points over number fields

## [Mazur–Rubin, Question A](https://arxiv.org/pdf/1910.12798#page=2)

[**Lean theorem**](https://github.com/KyleJKistner/ecpoints/blob/ff0c8ba006b31924ece9b3a4f980b0b40326094e/Project/MRField/QuestionAnswer.lean#L22-L43) · [Statement audit](https://github.com/KyleJKistner/ecpoints/blob/ff0c8ba006b31924ece9b3a4f980b0b40326094e/Audit/GoalFull.lean) · [Lean 4.34.1 source](https://github.com/KyleJKistner/ecpoints/tree/ff0c8ba006b31924ece9b3a4f980b0b40326094e) · [**Download and verify**](https://github.com/KyleJKistner/ecpoints/releases/tag/question-a-v1)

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

## Reading and reproducing the work

[Research overview](RESEARCH.md) · [Results and hypotheses](RESULTS.md) · [Manuscripts](INVENTORY.md) · [Verification](VERIFICATION.md)

| Topic | Sources |
| --- | --- |
| Primitive quartics | [Construction](QUARTIC.md) · [Lean proof](formalization/distribution/ECPoints/QuarticPrimitive.lean) · [Infinitude](formalization/distribution/ECPoints/QuarticInfinite.lean) |
| Rank distribution | [Cubic and quartic fields](RANK_DISTRIBUTION.md) · [Review](reviews/Distribution.md) · [Lean](formalization/distribution/README.md) |
| Prescribed ranks | [Synthesis](SYNTHESIS.md) · [Review](reviews/prescribed/README.md) |
| Selmer groups and extensions | [Formalization](formalization/selmer/README.md) · [Follow-up and reviews](formalization/selmer-audits/README.md) |
| Archive | [Original sources](originals/README.md) · [Catalog](catalog.csv) · [Reproduction commands](RESEARCH.md#working-with-the-sources) |

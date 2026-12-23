# Mazur–Rubin · Question A

[Question A, p. 2](https://arxiv.org/pdf/1910.12798#page=2) · [Lean theorem](Project/MRField/QuestionAnswer.lean#L22-L43) · [Statement audit](Audit/GoalFull.lean) · [Python and proof data](https://github.com/KyleJKistner/ecpoints/releases/tag/question-a-v1)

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

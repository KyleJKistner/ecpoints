# Original files and working copies

Recovered **19 of 68** original downloads. The [catalog](../catalog.csv) records each file’s size, its SHA-256 digest when available, and the paths of its searchable copy, preserved original and expanded source. The ten Markdown reports are tracked separately. To check the downloads and expanded source files, run `python3 tools/verify_sources.py` at the repository root.

## Source packages

| Preserved download | Working copy |
| --- | --- |
| [Selmer_Point_Model.zip](archives/Selmer_Point_Model.zip) | [formalization/selmer](../formalization/selmer/) |
| [Selmer_Lean.bundle](archives/Selmer_Lean.bundle) | [Same source as the point model](../formalization/selmer/). The bundle also preserves the original commit. |
| [Cubic_Rank_Source.zip](archives/Cubic_Rank_Source.zip) | [papers/cubic-rank](../papers/cubic-rank/) |
| [Selmer_Arithmetic_Progress.zip](archives/Selmer_Arithmetic_Progress.zip) | Earlier checkpoint. All 411 library modules are unchanged in the [433-module project](../formalization/selmer/lean/Selmer/). |
| [Rank_Distribution_Source.zip](archives/Rank_Distribution_Source.zip) | [papers/rank-distribution](../papers/rank-distribution/) |
| [All_Degrees_Source.zip](archives/All_Degrees_Source.zip) | [papers/all-degrees](../papers/all-degrees/) |

The point-model ZIP and the Git bundle agree on every file after removing the ZIP’s enclosing folder. The bundle contains a single commit on `selmer-lean`. The [current paper](../formalization/selmer/paper/Cyclic_Stability.pdf) inside that package corresponds to the 79-page [Selmer Dichotomy](../text/selmer/Selmer_Dichotomy.txt). The historical 49-page [Cyclic Stability](../text/selmer/Cyclic_Stability.txt) is a different version.

## Standalone papers

The first 13 standalone PDFs overlap with the three paper archives. They differ in bytes from their archived versions. All 120 pages matched when rendered at 72 dpi and compared as layout-preserving text. The two versions are retained for provenance.

| Standalone PDF | Package source | Search copy |
| --- | --- | --- |
| [Varying_Resolvents.pdf](papers/Varying_Resolvents.pdf) | [TeX](../papers/cubic-rank/Varying_Resolvents.tex) | [Text](../text/cubic/Varying_Resolvents.txt) |
| [Cubic_Pencils.pdf](papers/Cubic_Pencils.pdf) | [TeX](../papers/cubic-rank/Cubic_Pencils.tex) | [Text](../text/cubic/Cubic_Pencils.txt) |
| [Cubic_Heights.pdf](papers/Cubic_Heights.pdf) | [TeX](../papers/cubic-rank/Cubic_Heights.tex) | [Text](../text/cubic/Cubic_Heights.txt) |
| [Cubic_Analytic.pdf](papers/Cubic_Analytic.pdf) | [TeX](../papers/cubic-rank/Cubic_Analytic.tex) | [Text](../text/cubic/Cubic_Analytic.txt) |
| [Local_Signs.pdf](papers/Local_Signs.pdf) | [TeX](../papers/cubic-rank/Local_Signs.tex) | [Text](../text/cubic/Local_Signs.txt) |
| [Cubic_Signs.pdf](papers/Cubic_Signs.pdf) | [TeX](../papers/cubic-rank/Cubic_Signs.tex) | [Text](../text/cubic/Cubic_Signs.txt) |
| [Cubic_Rank.pdf](papers/Cubic_Rank.pdf) | [TeX](../papers/cubic-rank/Cubic_Rank.tex) | [Text](../text/cubic/Cubic_Rank.txt) |
| [Quartic_Mixture.pdf](papers/Quartic_Mixture.pdf) | [TeX](../papers/rank-distribution/Quartic_Mixture.tex) | [Text](../text/distribution/Quartic_Mixture.txt) |
| [Cubic_Stability.pdf](papers/Cubic_Stability.pdf) | [TeX](../papers/rank-distribution/Cubic_Stability.tex) | [Text](../text/distribution/Cubic_Stability.txt) |
| [Primitive_Growth.pdf](papers/Primitive_Growth.pdf) | [TeX](../papers/rank-distribution/Primitive_Growth.tex) | [Text](../text/distribution/Primitive_Growth.txt) |
| [Rank_Distribution.pdf](papers/Rank_Distribution.pdf) | [TeX](../papers/rank-distribution/Rank_Distribution.tex) | [Text](../text/distribution/Rank_Distribution.txt) |
| [Solvable_Count.pdf](papers/Solvable_Count.pdf) | [TeX](../papers/all-degrees/Solvable_Count.tex) | [Text](../text/degrees/Solvable_Count.txt) |
| [Primitive_Twists.pdf](papers/Primitive_Twists.pdf) | [TeX](../papers/all-degrees/Primitive_Twists.tex) | [Text](../text/degrees/Primitive_Twists.txt) |

## Pending originals

19 ZIPs and 29 standalone PDFs are still pending along with the video. A paper supplied inside an archive can be read now even when its separate download is pending. The [inventory](../INVENTORY.md) gives the topics and original file sizes.

- `Nonabelian_Selmer.zip`, `Tower_Fields_Source.zip`, `Selmer_Proof_Risk.zip`, `Cubic_Growth_Source.zip`, `Selmer_Progress.zip`, `Selmer_Extensions.zip`, `Quadratic_Layers_Source.zip`, `Pure_Cubic_Source.zip`, `Selmer_Arithmetic.zip`, `Selmer_Sampling.zip`, `Selmer_Bridge.zip`, `Selmer_Research.zip`, `Selmer_Source.zip`, `Referee_Inputs.zip`, `BSD_Source.zip`, `Primitive_BSD_sources.zip`, `BSD_Sources.zip`, `Rank_three_review_materials.zip`, `Twists_and_BSD_source.zip`
- `OddStep.pdf`, `Extension_Parity.pdf`, `All_Degrees.pdf`, `Integral_Descent.pdf`, `Class_Two_Count.pdf`, `Nonabelian_Stability.pdf`, `Nonabelian_Dossier.pdf`, `Uniform_Moments.pdf`, `Cubic_Average.pdf`, `Cubic_Points.pdf`, `Tower_Fields.pdf`, `Cubic_Growth.pdf`, `Heisenberg_Fiber.pdf`, `Primitive_Two.pdf`, `Dihedral_Layers.pdf`, `Selmer_Dichotomy.pdf`, `Quadratic_Layers.pdf`, `Pure_Cubic.pdf`, `Arithmetic_Identification.pdf`, `Prime_Selection.pdf`, `Verification_Update.pdf`, `Cyclic_Stability.pdf`, `Independent_Referee_Report.pdf`, `Selmer_Law.pdf`, `BSD_Orientation.pdf`, `Primitive_BSD.pdf`, `Relative_BSD.pdf`, `Rank_three_referee_report.pdf`, `Twists_and_BSD.pdf`
- `Three_New_Points.mp4`

# Project inventory

All 78 items in the [catalog](catalog.csv) are present. The [source guide](originals/README.md) links 17 unpacked projects, seven earlier Lean snapshots, the Git bundle and the video. The [results guide](RESULTS.md) also covers manuscripts that appear only inside packages.

For the video, the path points to the three parts and the digest covers the complete MP4. The catalog is ordered by saved modification time in UTC. Each row gives the original byte count, path and SHA-256 digest. The reading copy is under `repository_path`. The columns `expanded_path` and `archive_prefix` map ZIP members to the working tree. The 760 page markers for 42 PDFs include repeated material across editions and dossiers. Text extraction can displace symbols or lose an exponent. An unrecovered character appears as ⟨glyph⟩ with a number.

## Research added after the archive

The catalog fixes the original submissions at [06f2e9f](https://github.com/KyleJKistner/ecpoints/commit/06f2e9f0c04f252b39129e19bfcbb8ccced52ab2). The later notes below are organized by question. They include the arguments, source comparisons, reviews, failed shortcuts and reproducible tests from the follow-up work. Superseded versions remain identified in the guides. These additions sit outside the byte-for-byte archive.

| Area | Reading order | Evidence |
| --- | --- | --- |
| A fixed curve over primitive quartics | [Explicit example](QUARTIC.md), [descent](reviews/prescribed/QuarticDescent.md), [field counts](reviews/prescribed/Primitive.md) and [review](reviews/prescribed/PrimitiveReview.md) | [Lean project and build instructions](formalization/distribution/README.md), [discriminant checks](checks/test_quartic_family.py) |
| Frequencies and parity | [Distribution guide and all fifteen cubic extensions](reviews/Distribution.md), [symmetric extensions](reviews/Parity.md) and [joint fluctuations](reviews/cubic/Joint.md) | [Local-to-global implications](formalization/distribution/ECPoints/MassTransfer.lean), [finite tests](checks/) |
| Prescribed ranks, stability, Sha and leading terms | [Review guide](reviews/prescribed/README.md), [detailed audit](reviews/prescribed/Prescribed.md), [solvable counts](reviews/prescribed/Count.md), [odd steps](reviews/prescribed/OddStep.md) and [review](reviews/prescribed/OddReview.md), [finite-level argument](reviews/prescribed/FiniteValuation.md) and [earlier valuation route](reviews/prescribed/Valuation.md), [equal orders and different groups](reviews/prescribed/ThreeDirections.md) | [Twist checks](checks/test_seed.py), [leading terms](checks/test_orientation.py), [correction lemma](formalization/distribution/ECPoints/Correction.lean) |
| Selmer models and extension laws | [Audit guide](formalization/selmer-audits/README.md), [full review](formalization/selmer-audits/selmer.md), [nonsplit layers](formalization/selmer-audits/selmer-layers.md), [split case](formalization/selmer-audits/selmer-split.md), [review](formalization/selmer-audits/review-split.md), [fourth layer](formalization/selmer-audits/split-fourth.md), [nonabelian criterion](formalization/selmer-audits/selmer-extension.md) | [Supplemental Lean proofs](formalization/selmer-audits/), [Python calculations](checks/selmer/) |

The [verification guide](VERIFICATION.md#follow-up-proofs-and-calculations) distinguishes finite checks, conditional implications and theorems about specific curves. The supplements capture the research available for review on December 20, 2026, through the primitive quotient and local site constructions. A draft included for review can still have open proof obligations. Build caches, duplicate excerpts and incomplete scratch calculations are excluded.

## Twists, prescribed ranks and leading terms

| Original | Search copy | Pages |
| --- | --- | ---: |
| [BSD_Orientation.pdf](originals/papers/BSD_Orientation.pdf) | [Text](text/bsd/BSD_Orientation.txt) | 48 |
| [Primitive_BSD.pdf](originals/papers/Primitive_BSD.pdf) | [Text](text/bsd/Primitive_BSD.txt) | 32 |
| [Rank_three_referee_report.pdf](originals/papers/Rank_three_referee_report.pdf) | [Text](text/bsd/Rank_three_referee_report.txt) | 7 |
| [Relative_BSD.pdf](originals/papers/Relative_BSD.pdf) | [Text](text/bsd/Relative_BSD.txt) | 71 |
| [Twists_and_BSD.pdf](originals/papers/Twists_and_BSD.pdf) | [Text](text/bsd/Twists_and_BSD.txt) | 27 |

## Abelian extensions

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Cyclic_Stability.pdf](originals/papers/Cyclic_Stability.pdf) | [Text](text/selmer/Cyclic_Stability.txt) | 49 |
| [Independent_Referee_Report.pdf](originals/papers/Independent_Referee_Report.pdf) | [Text](text/selmer/Independent_Referee_Report.txt) | 11 |
| [Selmer_Dichotomy.pdf](originals/papers/Selmer_Dichotomy.pdf) | [Text](text/selmer/Selmer_Dichotomy.txt) | 79 |
| [Selmer_Law.pdf](originals/papers/Selmer_Law.pdf) | [Text](text/selmer/Selmer_Law.txt) | 24 |

## Verification

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Arithmetic_Identification.pdf](originals/papers/Arithmetic_Identification.pdf) | [Text](text/verification/Arithmetic_Identification.txt) | 10 |
| [Prime_Selection.pdf](originals/papers/Prime_Selection.pdf) | [Text](text/verification/Prime_Selection.txt) | 9 |
| [Verification_Update.pdf](originals/papers/Verification_Update.pdf) | [Text](text/verification/Verification_Update.txt) | 7 |

## Quadratic, dihedral and nonabelian families

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Class_Two_Count.pdf](originals/papers/Class_Two_Count.pdf) | [Text](text/extensions/Class_Two_Count.txt) | 10 |
| [Dihedral_Layers.pdf](originals/papers/Dihedral_Layers.pdf) | [Text](text/extensions/Dihedral_Layers.txt) | 26 |
| [Heisenberg_Fiber.pdf](originals/papers/Heisenberg_Fiber.pdf) | [Text](text/extensions/Heisenberg_Fiber.txt) | 15 |
| [Nonabelian_Dossier.pdf](originals/papers/Nonabelian_Dossier.pdf) | [Text](text/extensions/Nonabelian_Dossier.txt) | 75 |
| [Nonabelian_Stability.pdf](originals/papers/Nonabelian_Stability.pdf) | [Text](text/extensions/Nonabelian_Stability.txt) | 9 |
| [Primitive_Two.pdf](originals/papers/Primitive_Two.pdf) | [Text](text/extensions/Primitive_Two.txt) | 10 |
| [Quadratic_Layers.pdf](originals/papers/Quadratic_Layers.pdf) | [Text](text/extensions/Quadratic_Layers.txt) | 18 |

## Cubic fields

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Cubic_Average.pdf](originals/papers/Cubic_Average.pdf) | [Text](text/cubic/Cubic_Average.txt) | 10 |
| [Cubic_Growth.pdf](originals/papers/Cubic_Growth.pdf) | [Text](text/cubic/Cubic_Growth.txt) | 23 |
| [Cubic_Points.pdf](originals/papers/Cubic_Points.pdf) | [Text](text/cubic/Cubic_Points.txt) | 9 |
| [Pure_Cubic.pdf](originals/papers/Pure_Cubic.pdf) | [Text](text/cubic/Pure_Cubic.txt) | 18 |

## Cubic rank and the frequency of larger gains

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Cubic_Rank.pdf](originals/papers/Cubic_Rank.pdf) | [Text](text/cubic/Cubic_Rank.txt) | 4 |
| [Cubic_Signs.pdf](originals/papers/Cubic_Signs.pdf) | [Text](text/cubic/Cubic_Signs.txt) | 7 |
| [Local_Signs.pdf](originals/papers/Local_Signs.pdf) | [Text](text/cubic/Local_Signs.txt) | 6 |
| [Cubic_Analytic.pdf](originals/papers/Cubic_Analytic.pdf) | [Text](text/cubic/Cubic_Analytic.txt) | 16 |
| [Cubic_Heights.pdf](originals/papers/Cubic_Heights.pdf) | [Text](text/cubic/Cubic_Heights.txt) | 7 |
| [Cubic_Pencils.pdf](originals/papers/Cubic_Pencils.pdf) | [Text](text/cubic/Cubic_Pencils.txt) | 7 |
| [Varying_Resolvents.pdf](originals/papers/Varying_Resolvents.pdf) | [Text](text/cubic/Varying_Resolvents.txt) | 9 |

## Towers

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Tower_Fields.pdf](originals/papers/Tower_Fields.pdf) | [Text](text/towers/Tower_Fields.txt) | 9 |
| [Uniform_Moments.pdf](originals/papers/Uniform_Moments.pdf) | [Text](text/towers/Uniform_Moments.txt) | 4 |

## Arbitrary degrees and quadratic twists

| Original | Search copy | Pages |
| --- | --- | ---: |
| [All_Degrees.pdf](originals/papers/All_Degrees.pdf) | [Text](text/degrees/All_Degrees.txt) | 9 |
| [Extension_Parity.pdf](originals/papers/Extension_Parity.pdf) | [Text](text/degrees/Extension_Parity.txt) | 10 |
| [Integral_Descent.pdf](originals/papers/Integral_Descent.pdf) | [Text](text/degrees/Integral_Descent.txt) | 5 |
| [OddStep.pdf](originals/papers/OddStep.pdf) | [Text](text/degrees/OddStep.txt) | 6 |
| [Primitive_Twists.pdf](originals/papers/Primitive_Twists.pdf) | [Text](text/degrees/Primitive_Twists.txt) | 10 |
| [Solvable_Count.pdf](originals/papers/Solvable_Count.pdf) | [Text](text/degrees/Solvable_Count.txt) | 11 |

## Rank distribution and last-step gains

| Original | Search copy | Pages |
| --- | --- | ---: |
| [Rank_Distribution.pdf](originals/papers/Rank_Distribution.pdf) | [Text](text/distribution/Rank_Distribution.txt) | 10 |
| [Primitive_Growth.pdf](originals/papers/Primitive_Growth.pdf) | [Text](text/distribution/Primitive_Growth.txt) | 10 |
| [Quartic_Mixture.pdf](originals/papers/Quartic_Mixture.pdf) | [Text](text/distribution/Quartic_Mixture.txt) | 9 |
| [Cubic_Stability.pdf](originals/papers/Cubic_Stability.pdf) | [Text](text/distribution/Cubic_Stability.txt) | 14 |

## Review records

The first two Selmer reports refer to the narrow law. Later reviews address the revised arguments. The point-model supplement supersedes the arithmetic progress and proof-risk reports for the latest module and replay counts.

- [Research_Review.md](originals/reports/Research_Review.md) · [Reading copy](reviews/Research_Review.md)
- [Referee_notes.md](originals/reports/Referee_notes.md) · [Reading copy](reviews/Referee_notes.md)
- [Referee_Report.md](originals/reports/Referee_Report.md) · [Reading copy](reviews/Referee_Report.md)
- [Independent_Referee_Report.md](originals/reports/Independent_Referee_Report.md) · [Reading copy](reviews/Independent_Referee_Report.md)
- [Prime_Reviews.md](originals/reports/Prime_Reviews.md) · [Reading copy](reviews/Prime_Reviews.md)
- [Arithmetic_Reviews.md](originals/reports/Arithmetic_Reviews.md) · [Reading copy](reviews/Arithmetic_Reviews.md)
- [Selmer_Reviews.md](originals/reports/Selmer_Reviews.md) · [Reading copy](reviews/Selmer_Reviews.md)
- [Selmer_Proof_Risk.md](originals/reports/Selmer_Proof_Risk.md) · [Reading copy](reviews/Selmer_Proof_Risk.md)
- [Selmer_Arithmetic_Progress.md](originals/reports/Selmer_Arithmetic_Progress.md) · [Reading copy](reviews/Selmer_Arithmetic_Progress.md)
- [Selmer_Point_Model.md](originals/reports/Selmer_Point_Model.md) · [Reading copy](reviews/Selmer_Point_Model.md)

## Source packages and media

The singular BSD archive concerns leading terms. The plural archive contains Relative BSD and four separate investigations. The [source guide](originals/README.md) identifies entry points for both.

| File | Topic | Bytes |
| --- | --- | ---: |
| [Twists_and_BSD_source.zip](originals/archives/Twists_and_BSD_source.zip) | Twists and the prime product | 43,685 |
| [Rank_three_review_materials.zip](originals/archives/Rank_three_review_materials.zip) | Rank-three descent and cross-checks | 206,783 |
| [BSD_Sources.zip](originals/archives/BSD_Sources.zip) | Relative BSD and subsidiary investigations | 3,087,120 |
| [Primitive_BSD_sources.zip](originals/archives/Primitive_BSD_sources.zip) | Prime-degree constructions | 588,785 |
| [BSD_Source.zip](originals/archives/BSD_Source.zip) | Leading terms and two cyclic directions | 80,808 |
| [Referee_Inputs.zip](originals/archives/Referee_Inputs.zip) | Inputs to the early Selmer review | 18,620 |
| [Selmer_Source.zip](originals/archives/Selmer_Source.zip) | Restricted integral law, revision 1 | 65,221 |
| [Selmer_Research.zip](originals/archives/Selmer_Research.zip) | Conductor-ordered stability | 799,475 |
| [Selmer_Bridge.zip](originals/archives/Selmer_Bridge.zip) | One-switch comparison | 1,197,381 |
| [Selmer_Sampling.zip](originals/archives/Selmer_Sampling.zip) | Prime selection | 1,648,529 |
| [Selmer_Arithmetic.zip](originals/archives/Selmer_Arithmetic.zip) | Arithmetic identification | 2,005,764 |
| [Selmer_Extensions.zip](originals/archives/Selmer_Extensions.zip) | Broader curve and prime hypotheses | 2,581,188 |
| [Selmer_Progress.zip](originals/archives/Selmer_Progress.zip) | Index-two, dihedral and Heisenberg papers | 2,637,154 |
| [Selmer_Proof_Risk.zip](originals/archives/Selmer_Proof_Risk.zip) | Common presentation and Lean replay record | 2,762,308 |
| [Quadratic_Layers_Source.zip](originals/archives/Quadratic_Layers_Source.zip) | Quadratic layers and quartic applications | 35,320 |
| [Pure_Cubic_Source.zip](originals/archives/Pure_Cubic_Source.zip) | Pure cubic switching | 701,833 |
| [Cubic_Growth_Source.zip](originals/archives/Cubic_Growth_Source.zip) | Varying resolvents and characteristic-three transfer | 1,131,991 |
| [Tower_Fields_Source.zip](originals/archives/Tower_Fields_Source.zip) | Towers, cubic points and moment estimates | 425,745 |
| [All_Degrees_Source.zip](originals/archives/All_Degrees_Source.zip) | Arbitrary degrees, solvable counts, parity, twists and descent | 725,385 |
| [Nonabelian_Selmer.zip](originals/archives/Nonabelian_Selmer.zip) | Class-two stability and counts | 8,136,870 |
| [Rank_Distribution_Source.zip](originals/archives/Rank_Distribution_Source.zip) | Rank distribution, primitive growth, cubic stability and quartic mixture | 984,432 |
| [Selmer_Arithmetic_Progress.zip](originals/archives/Selmer_Arithmetic_Progress.zip) | Arithmetic comparison and additional Lean verification records | 3,191,563 |
| [Cubic_Rank_Source.zip](originals/archives/Cubic_Rank_Source.zip) | Cubic signs, analytic rank, heights, pencils and varying resolvents | 1,218,326 |
| [Selmer_Point_Model.zip](originals/archives/Selmer_Point_Model.zip) | Point model, updated presentation and replay report | 3,313,516 |
| [Selmer_Lean.bundle](originals/archives/Selmer_Lean.bundle) | Git bundle for the Selmer formalization | 3,237,074 |
| [Three_New_Points.mp4](originals/media/Three_New_Points.mp4.parts/) | [Video assembly](originals/README.md#video) and revised ending | 33,604,993 |

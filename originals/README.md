# Original files and working copies

All **78 catalogued items** are preserved. The [catalog](../catalog.csv) records the original size, SHA-256 digest, reading copy and working directory for each item where applicable. Run `python3 tools/verify_sources.py` from the repository root to compare a checkout against these records, the ZIP contents and the Git bundle.

For the mathematical claims and their limits, read the [results guide](../RESULTS.md). For a short introduction see [Three New Points](#video). The [replay record](../VERIFICATION.md#reading-the-replay-record) gives the current verification status.

## Video

*Three New Points* runs for 1 minute 54 seconds and includes audio and subtitles. The [three parts](media/Three_New_Points.mp4.parts/) preserve the original MP4 byte for byte. To assemble it at the repository root, run

```sh
python3 tools/verify_sources.py --video
```

This checks the complete SHA-256 digest against the catalog and writes `Three_New_Points.mp4`. An existing file with different contents is left alone. Running without `--video` verifies the same bytes in memory.

## Working packages

The 17 packages below are expanded for direct use. Run the build instructions from the directory containing the named project folders. In particular, keep `positive/`, `sha/`, `cubic/` and `exploration/` in place for TeX inputs. The prompts in the two referee packets record how earlier reviews were conducted.

| Preserved ZIP | Start here | Subject |
| --- | --- | --- |
| [Twists_and_BSD_source.zip](archives/Twists_and_BSD_source.zip) | [papers/twists/Twists_and_BSD.tex](../papers/twists/Twists_and_BSD.tex) | Rank three and the prime product |
| [Rank_three_review_materials.zip](archives/Rank_three_review_materials.zip) | [reviews/packets/rank-three/README.txt](../reviews/packets/rank-three/README.txt) | Descent checks and [comparison with Rubin and Silverberg](../reviews/packets/rank-three/comparison/Comparison.pdf) |
| [BSD_Sources.zip](archives/BSD_Sources.zip) | [papers/relative-bsd/cubic/Research_Review.md](../papers/relative-bsd/cubic/Research_Review.md) | Relative rank, primary Sha and four independent questions |
| [Primitive_BSD_sources.zip](archives/Primitive_BSD_sources.zip) | [papers/primitive-bsd/positive/README.md](../papers/primitive-bsd/positive/README.md) | Prescribed gains in prime degree |
| [BSD_Source.zip](archives/BSD_Source.zip) | [papers/bsd-orientation/README.md](../papers/bsd-orientation/README.md) | Relative leading terms and two cyclic directions |
| [Referee_Inputs.zip](archives/Referee_Inputs.zip) | [reviews/packets/selmer-law/Scope.txt](../reviews/packets/selmer-law/Scope.txt) | Blind review of Selmer Law, revision 0 |
| [Selmer_Source.zip](archives/Selmer_Source.zip) | [papers/selmer-law/sha/README.md](../papers/selmer-law/sha/README.md) | Selmer Law, revision 1 and [changes](../papers/selmer-law/sha/revision.diff) |
| [Selmer_Progress.zip](archives/Selmer_Progress.zip) | [papers/selmer-progress/Selmer_Progress.md](../papers/selmer-progress/Selmer_Progress.md) | Index two, dihedral layers and the fixed Heisenberg quotient |
| [Quadratic_Layers_Source.zip](archives/Quadratic_Layers_Source.zip) | [papers/quadratic-layers/README.md](../papers/quadratic-layers/README.md) | Integral comparison at two |
| [Pure_Cubic_Source.zip](archives/Pure_Cubic_Source.zip) | [papers/pure-cubic/README.md](../papers/pure-cubic/README.md) | Pure cubics, with a fixed quadratic resolvent |
| [Cubic_Growth_Source.zip](archives/Cubic_Growth_Source.zip) | [papers/cubic-growth/README.md](../papers/cubic-growth/README.md) | Varying resolvents and [characteristic-three transfer](../papers/cubic-growth/Transfer.lean) |
| [Tower_Fields_Source.zip](archives/Tower_Fields_Source.zip) | [papers/tower-fields/README.md](../papers/tower-fields/README.md) | Towers, cubic points, averages and moments |
| [All_Degrees_Source.zip](archives/All_Degrees_Source.zip) | [papers/all-degrees/README.md](../papers/all-degrees/README.md) | Parity, solvable counts, twists and descent |
| [Nonabelian_Selmer.zip](archives/Nonabelian_Selmer.zip) | [papers/nonabelian/Nonabelian_Readme.md](../papers/nonabelian/Nonabelian_Readme.md) | Class-two groups, counting and [four companion papers](../papers/nonabelian/Additional/) |
| [Rank_Distribution_Source.zip](archives/Rank_Distribution_Source.zip) | [papers/rank-distribution/README.md](../papers/rank-distribution/README.md) | Inherited growth, last steps and quartic mixtures |
| [Cubic_Rank_Source.zip](archives/Cubic_Rank_Source.zip) | [papers/cubic-rank/README.md](../papers/cubic-rank/README.md) | Cubic signs, heights, analytic estimates and pencils |
| [Selmer_Point_Model.zip](archives/Selmer_Point_Model.zip) | [formalization/selmer/README.md](../formalization/selmer/README.md) | Current arithmetic model and kernel replay |

## Selmer versions

Use the [point model](../formalization/selmer/Selmer_Point_Model.md) for current work. Its 510 files agree with the [Git bundle](archives/Selmer_Lean.bundle) after removing the ZIP’s enclosing folder. The bundle contains a single commit on `selmer-lean`. Each earlier library module is present unchanged in the current tree. The seven older checkpoints are preserved as ZIPs, so a search through the working code returns each module once. Counts exclude the import root.

The filename `paper/Cyclic_Stability.pdf` was reused. The [standalone 49-page paper](papers/Cyclic_Stability.pdf), a second 49-page revision, the [50-page version](../papers/pure-cubic/reference/Cyclic_Stability.pdf) used by the two cubic packages and the [79-page Selmer Dichotomy](papers/Selmer_Dichotomy.pdf) are four different texts. For the original pure cubic citation to Appendix A, use the 50-page version.

| ZIP | Modules | Paper | Entry inside the package |
| --- | ---: | --- | --- |
| [Selmer_Research.zip](archives/Selmer_Research.zip) | 9 | 49 pages, standalone | `Review.md` |
| [Selmer_Bridge.zip](archives/Selmer_Bridge.zip) | 31 | 49 pages, standalone | `Verification_Update.pdf` |
| [Selmer_Sampling.zip](archives/Selmer_Sampling.zip) | 53 | 49 pages, revised | `Prime_Selection.pdf` |
| [Selmer_Arithmetic.zip](archives/Selmer_Arithmetic.zip) | 68 | 50 pages | `Arithmetic_Identification.pdf` |
| [Selmer_Extensions.zip](archives/Selmer_Extensions.zip) | 176 | 79 pages | `Selmer_Reviews.md` |
| [Selmer_Proof_Risk.zip](archives/Selmer_Proof_Risk.zip) | 247 | 79 pages | `Selmer_Proof_Risk.md` |
| [Selmer_Arithmetic_Progress.zip](archives/Selmer_Arithmetic_Progress.zip) | 411 | 79 pages | `Selmer_Arithmetic_Progress.md` |
| [Selmer_Point_Model.zip](archives/Selmer_Point_Model.zip) | 433 | 79 pages | `Selmer_Point_Model.md` |

## Standalone papers

The 42 standalone PDFs contain 760 pages including repeated material. Of 88 PDFs inside the ZIPs, 62 matched 35 standalone papers both as layout-preserving text and as pages rendered at 72 dpi. Only five of those archive members matched the standalone bytes exactly. These checks establish which editions to read together. Use the standalone PDF for pagination and the TeX for equations.

| Standalone PDF | Source | Search copy |
| --- | --- | --- |
| [All_Degrees.pdf](papers/All_Degrees.pdf) | [TeX](../papers/all-degrees/All_Degrees.tex) | [Text](../text/degrees/All_Degrees.txt) |
| [Arithmetic_Identification.pdf](papers/Arithmetic_Identification.pdf) | [TeX](../formalization/selmer/arithnote/Arithmetic_Identification.tex) | [Text](../text/verification/Arithmetic_Identification.txt) |
| [BSD_Orientation.pdf](papers/BSD_Orientation.pdf) | [TeX](../papers/bsd-orientation/exploration/BSD_Orientation.tex) | [Text](../text/bsd/BSD_Orientation.txt) |
| [Class_Two_Count.pdf](papers/Class_Two_Count.pdf) | [TeX](../papers/nonabelian/Source/Class_Two_Count.tex) | [Text](../text/extensions/Class_Two_Count.txt) |
| [Cubic_Analytic.pdf](papers/Cubic_Analytic.pdf) | [TeX](../papers/cubic-rank/Cubic_Analytic.tex) | [Text](../text/cubic/Cubic_Analytic.txt) |
| [Cubic_Average.pdf](papers/Cubic_Average.pdf) | [TeX](../papers/tower-fields/Cubic_Average.tex) | [Text](../text/cubic/Cubic_Average.txt) |
| [Cubic_Growth.pdf](papers/Cubic_Growth.pdf) | [TeX](../papers/cubic-growth/Cubic_Growth.tex) | [Text](../text/cubic/Cubic_Growth.txt) |
| [Cubic_Heights.pdf](papers/Cubic_Heights.pdf) | [TeX](../papers/cubic-rank/Cubic_Heights.tex) | [Text](../text/cubic/Cubic_Heights.txt) |
| [Cubic_Pencils.pdf](papers/Cubic_Pencils.pdf) | [TeX](../papers/cubic-rank/Cubic_Pencils.tex) | [Text](../text/cubic/Cubic_Pencils.txt) |
| [Cubic_Points.pdf](papers/Cubic_Points.pdf) | [TeX](../papers/tower-fields/Cubic_Points.tex) | [Text](../text/cubic/Cubic_Points.txt) |
| [Cubic_Rank.pdf](papers/Cubic_Rank.pdf) | [TeX](../papers/cubic-rank/Cubic_Rank.tex) | [Text](../text/cubic/Cubic_Rank.txt) |
| [Cubic_Signs.pdf](papers/Cubic_Signs.pdf) | [TeX](../papers/cubic-rank/Cubic_Signs.tex) | [Text](../text/cubic/Cubic_Signs.txt) |
| [Cubic_Stability.pdf](papers/Cubic_Stability.pdf) | [TeX](../papers/rank-distribution/Cubic_Stability.tex) | [Text](../text/distribution/Cubic_Stability.txt) |
| [Cyclic_Stability.pdf](papers/Cyclic_Stability.pdf) | [Research ZIP](archives/Selmer_Research.zip) | [Text](../text/selmer/Cyclic_Stability.txt) |
| [Dihedral_Layers.pdf](papers/Dihedral_Layers.pdf) | [TeX](../papers/selmer-progress/Dihedral_Layers.tex) | [Text](../text/extensions/Dihedral_Layers.txt) |
| [Extension_Parity.pdf](papers/Extension_Parity.pdf) | [TeX](../papers/all-degrees/Extension_Parity.tex) | [Text](../text/degrees/Extension_Parity.txt) |
| [Heisenberg_Fiber.pdf](papers/Heisenberg_Fiber.pdf) | [TeX](../papers/selmer-progress/Heisenberg_Fiber.tex) | [Text](../text/extensions/Heisenberg_Fiber.txt) |
| [Independent_Referee_Report.pdf](papers/Independent_Referee_Report.pdf) | [Review](reports/Independent_Referee_Report.md) | [Text](../text/selmer/Independent_Referee_Report.txt) |
| [Integral_Descent.pdf](papers/Integral_Descent.pdf) | [TeX](../papers/all-degrees/Integral_Descent.tex) | [Text](../text/degrees/Integral_Descent.txt) |
| [Local_Signs.pdf](papers/Local_Signs.pdf) | [TeX](../papers/cubic-rank/Local_Signs.tex) | [Text](../text/cubic/Local_Signs.txt) |
| [Nonabelian_Dossier.pdf](papers/Nonabelian_Dossier.pdf) | [Assembly](../papers/nonabelian/Source/make_dossier.py) | [Text](../text/extensions/Nonabelian_Dossier.txt) |
| [Nonabelian_Stability.pdf](papers/Nonabelian_Stability.pdf) | [TeX](../papers/nonabelian/Source/Nonabelian_Stability.tex) | [Text](../text/extensions/Nonabelian_Stability.txt) |
| [OddStep.pdf](papers/OddStep.pdf) | [TeX](../papers/all-degrees/OddStep.tex) | [Text](../text/degrees/OddStep.txt) |
| [Prime_Selection.pdf](papers/Prime_Selection.pdf) | [TeX](../formalization/selmer/samplingnote/Prime_Selection.tex) | [Text](../text/verification/Prime_Selection.txt) |
| [Primitive_BSD.pdf](papers/Primitive_BSD.pdf) | [TeX](../papers/primitive-bsd/positive/Primitive_BSD.tex) | [Text](../text/bsd/Primitive_BSD.txt) |
| [Primitive_Growth.pdf](papers/Primitive_Growth.pdf) | [TeX](../papers/rank-distribution/Primitive_Growth.tex) | [Text](../text/distribution/Primitive_Growth.txt) |
| [Primitive_Twists.pdf](papers/Primitive_Twists.pdf) | [TeX](../papers/all-degrees/Primitive_Twists.tex) | [Text](../text/degrees/Primitive_Twists.txt) |
| [Primitive_Two.pdf](papers/Primitive_Two.pdf) | [TeX](../papers/selmer-progress/Primitive_Two.tex) | [Text](../text/extensions/Primitive_Two.txt) |
| [Pure_Cubic.pdf](papers/Pure_Cubic.pdf) | [TeX](../papers/pure-cubic/Pure_Cubic.tex) | [Text](../text/cubic/Pure_Cubic.txt) |
| [Quadratic_Layers.pdf](papers/Quadratic_Layers.pdf) | [TeX](../papers/quadratic-layers/Quadratic_Layers.tex) | [Text](../text/extensions/Quadratic_Layers.txt) |
| [Quartic_Mixture.pdf](papers/Quartic_Mixture.pdf) | [TeX](../papers/rank-distribution/Quartic_Mixture.tex) | [Text](../text/distribution/Quartic_Mixture.txt) |
| [Rank_Distribution.pdf](papers/Rank_Distribution.pdf) | [TeX](../papers/rank-distribution/Rank_Distribution.tex) | [Text](../text/distribution/Rank_Distribution.txt) |
| [Rank_three_referee_report.pdf](papers/Rank_three_referee_report.pdf) | [Review packet](../reviews/packets/rank-three/README.txt) | [Text](../text/bsd/Rank_three_referee_report.txt) |
| [Relative_BSD.pdf](papers/Relative_BSD.pdf) | [TeX](../papers/relative-bsd/cubic/Relative_BSD.tex) | [Text](../text/bsd/Relative_BSD.txt) |
| [Selmer_Dichotomy.pdf](papers/Selmer_Dichotomy.pdf) | [TeX](../formalization/selmer/paper/Cyclic_Stability.tex) | [Text](../text/selmer/Selmer_Dichotomy.txt) |
| [Selmer_Law.pdf](papers/Selmer_Law.pdf) | [TeX](../papers/selmer-law/sha/Selmer_Law.tex) | [Text](../text/selmer/Selmer_Law.txt) |
| [Solvable_Count.pdf](papers/Solvable_Count.pdf) | [TeX](../papers/all-degrees/Solvable_Count.tex) | [Text](../text/degrees/Solvable_Count.txt) |
| [Tower_Fields.pdf](papers/Tower_Fields.pdf) | [TeX](../papers/tower-fields/Tower_Fields.tex) | [Text](../text/towers/Tower_Fields.txt) |
| [Twists_and_BSD.pdf](papers/Twists_and_BSD.pdf) | [TeX](../papers/twists/Twists_and_BSD.tex) | [Text](../text/bsd/Twists_and_BSD.txt) |
| [Uniform_Moments.pdf](papers/Uniform_Moments.pdf) | [TeX](../papers/tower-fields/Uniform_Moments.tex) | [Text](../text/towers/Uniform_Moments.txt) |
| [Varying_Resolvents.pdf](papers/Varying_Resolvents.pdf) | [TeX](../papers/cubic-rank/Varying_Resolvents.tex) | [Text](../text/cubic/Varying_Resolvents.txt) |
| [Verification_Update.pdf](papers/Verification_Update.pdf) | [TeX](../formalization/selmer/supplement/Verification_Update.tex) | [Text](../text/verification/Verification_Update.txt) |

## Reports and reviews

The [ten original Markdown files](reports/) retain the links and paths of the projects in which they were written. For reading in this checkout, the [inventory](../INVENTORY.md) pairs each with a repository copy. Use the expanded package for links that assume its directory structure.

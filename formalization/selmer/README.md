# A Selmer matrix from an untwisted group of points

[Selmer_Point_Model.md](Selmer_Point_Model.md) summarizes the theorem, the remaining arithmetic inputs and the numerical sign checks. This conditional formalization builds on a [research manuscript](paper/Cyclic_Stability.pdf) about rank stability and Selmer groups in abelian extensions of the rationals. The [guide to the draft](Draft_Guide.md) describes the larger program. Its claims about curves and families go beyond the results currently verified in Lean.

## Where to start

| Question | Source |
| --- | --- |
| What does the main theorem assume and return? | [FrameNormSigned.lean](lean/Selmer/FrameNormSigned.lean) and [FramePresentations.lean](lean/Selmer/FramePresentations.lean) |
| What are the kernel and cokernel assertions? | [FrameFamily.lean](lean/Selmer/FrameFamily.lean) |
| How is the signed action compared with a permutation? | [FrameTupleSign.lean](lean/Selmer/FrameTupleSign.lean) and [FrameOrbit.lean](lean/Selmer/FrameOrbit.lean) |
| What is still needed at each place? | [FrameSite.lean](lean/Selmer/FrameSite.lean), [WeilTowerSite.lean](lean/Selmer/WeilTowerSite.lean) and [FixedDiagram.lean](lean/Selmer/FixedDiagram.lean) |
| Where is the probability law constructed? | [LinePoissonExistence.lean](lean/Selmer/LinePoissonExistence.lean) |
| How do the prime estimates enter? | [Prime_Selection.pdf](Prime_Selection.pdf) and [Selmer_Arithmetic_Progress.md](Selmer_Arithmetic_Progress.md) |

## Verification

Run `python3 audit.py` here for the package hashes, dependency order, transcript checks and finite examples. Follow [the Lean instructions](lean/README.md) to recheck the proofs. The project has 433 library modules and one import root. The [transcript](lean/CHECKS.txt), [dependency audit](lean/DEPENDENCIES.txt) and [elaborated statements](lean/Statements.txt) are included.

Earlier reports and reviews retain their original scope and counts. The version-specific verification record is in [Selmer_Point_Model.md](Selmer_Point_Model.md).

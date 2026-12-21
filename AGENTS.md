# Research handoff

Start with [Results](RESULTS.md) to find the precise hypotheses of an individual claim. Read the [synthesis](SYNTHESIS.md) for deductions that depend on several drafts. The [inventory](INVENTORY.md) maps the original filenames to searchable copies.

## Later results and reviews

Use the [follow-up inventory](INVENTORY.md#research-added-after-the-archive) alongside the original packages. For a machine-checked rank gain on a specific curve, start with [the primitive quartics](QUARTIC.md). The [distribution project](formalization/distribution/README.md) includes the proofs of the rank inequality, full symmetric group and infinitude up to isomorphism. Its other arithmetic applications have explicit inputs. The written disjointness argument and quantitative counts have different dependencies.

Read the [three follow-up reviews](README.md#reading-and-reproducing-the-work) before interpreting any older “remaining step”. In particular the [degree-30 upgrades](reviews/prescribed/README.md#two-separate-upgrades-in-degree-30) have separate assumptions, and the [prime-power proofs](formalization/selmer-audits/README.md) extend the archived prime-order formalization without instantiating its arithmetic data. Leave the original packages unchanged so the archive check remains reproducible.

## Where the working sources live

Start with the [formalization](formalization/selmer/README.md), [cubic fields](papers/cubic-rank/README.md), [rank distribution](papers/rank-distribution/README.md) or [arbitrary degrees](papers/all-degrees/README.md). See the [package map](originals/README.md#working-packages) for the other working sources and the [version table](originals/README.md#selmer-versions) before following an older citation. The [referee packets](reviews/packets/) contain historical prompts and review inputs. The [catalog](catalog.csv) distinguishes standalone originals, archive paths and text copies. For equations and theorem numbers prefer the typeset paper and TeX. For the earlier pure cubic argument, use [Appendix A of the 50-page draft](papers/pure-cubic/reference/Cyclic_Stability.pdf). The current Selmer package calls its **79-page revision** [Cyclic_Stability.pdf](formalization/selmer/paper/Cyclic_Stability.pdf). That revision corresponds to [Selmer Dichotomy](text/selmer/Selmer_Dichotomy.txt). The [49-page Cyclic Stability](text/selmer/Cyclic_Stability.txt) is earlier.

## What can be used directly?

[OpenAI’s family 386](VERIFICATION.md#external-theorems-in-family-386) supplies weak BSD over the rationals and a separate finiteness theorem for the Tate–Shafarevich group (Sha) over every number field. The latter identifies the corank of the infinite Selmer group with the rank. A finite Selmer dimension can still count torsion and finite Sha. Equal ranks can hide new torsion or new divisions of old points.

Treat the original manuscripts and the follow-up mathematical proposals as drafts. For Lean results, state exactly what the theorem verifies. When reporting a result, identify the curve, base field, extensions, ordering and denominator. Cite the paper and section alongside any review that changes the argument.

## Where to resume

- **Prescribed ranks.** [Primitive BSD §§4–5 and 9–10](text/bsd/Primitive_BSD.txt) supplies the proposed starting fields. Follow the [audit](AUDIT.md) through the unit factor at three, simultaneous character nonvanishing and preservation of residual images. The degree-30 example also needs an upper count for the same solvable family as the lower count.
- **Rank frequencies.** Read the [four distribution drafts](RESULTS.md#what-the-four-distribution-papers-add) alongside the [tower argument](TRANSFER.md). Separate points inherited from a proper subfield from gains at the final step. The [missing estimate](RANK_DISTRIBUTION.md#the-remaining-question) asks whether a gain of at least two at that step has density zero. Start with the [latest cubic summary](text/cubic/Cubic_Rank.txt) and [local and analytic proof obligations](RESULTS.md#how-often-do-cubic-fields-add-two-or-more-ranks). Check the local signs at two separately from the analytic prime sum. Only the latter route to the exact-one bound assumes twist GRH. In the quartic mixture, all 32 witnesses come from one quadratic field. The [primitive quartics](QUARTIC.md) have no such subfield.
- **Cubic stability.** [Cubic Stability](text/distribution/Cubic_Stability.txt) begins with a rank-one curve. Check the descent bound and trace construction on the same fields before counting those that preserve every point or reach rank two.
- **Point stability and Sha.** [Relative BSD §8](text/bsd/Relative_BSD.txt) addresses prescribed primary groups in selected extensions. For frequencies, distinguish the restricted [Selmer Law](text/selmer/Selmer_Law.txt) from the later [Selmer Dichotomy, Theorem 7.1](text/selmer/Selmer_Dichotomy.txt) in conductor order. Check that one normalized matrix serves every specialization before the binary choices are drawn.
- **Nonabelian extensions.** Use the [dossier guide](RESULTS.md#how-far-does-the-nonabelian-argument-go) for corrected arguments and repeated sections. Check the weighted prime comparison in Part IV. The claim covering every subfield requires an additional group condition beyond the count.
- **Formalization.** The [point model](formalization/selmer/Selmer_Point_Model.md) supersedes the [arithmetic progress report](reviews/Selmer_Arithmetic_Progress.md) for the matrix inputs and replay totals. It records 433 modules plus the import root. For [norm_family](formalization/selmer/lean/Selmer/FrameNormSigned.lean), check the site witnesses for the constructed frame and the two injectivity conditions. The actual twist, local comparisons, global duality and uniform estimates still need arithmetic justification.

## Distinguish the field families

The [eight companion papers](RESULTS.md#what-the-companion-papers-change) separate varying the twist from varying the field. Check which discriminant orders the sample. In particular, a bound for the final quadratic step in a quaternion extension measures stability above the biquadratic subfield. The related alternating-group argument counts degree-twelve Galois fields. Neither gives a frequency over all quartics.

## Find evidence

The [catalog](catalog.csv) provides dates, copy status and paths. Use `python3 tools/paper.py --find "Theorem 7.1"` for page references, then `python3 tools/paper.py Selmer_Dichotomy 1-3` to read a range. Use `git grep -n -i "specialization" -- reviews` for review history.

## Reproduce the finite checks

From the repository root, run

```sh
python3 -B tools/check_research.py
```

The [verification guide](VERIFICATION.md#checking-the-restored-packages) separates the source integrity checks, twelve finite calculations, Selmer audit and Lean replay. Run `python3 tools/verify_sources.py` on an unmodified checkout to compare it with the originals. Use `python3 tools/check_papers.py` with SymPy for the paper calculations. Neither command proves the distribution results.

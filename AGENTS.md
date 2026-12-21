# Research handoff

Start with [Results](RESULTS.md) to find the precise hypotheses of an individual claim. Read the [synthesis](SYNTHESIS.md) for deductions that depend on several drafts. The [inventory](INVENTORY.md) maps the original filenames to searchable copies.

## What can be used directly?

[OpenAI’s family 386](VERIFICATION.md#external-theorems-in-family-386) supplies weak BSD over the rationals and a separate finiteness theorem for the Tate–Shafarevich group (Sha) over every number field. The latter identifies the corank of the infinite Selmer group with the rank. A finite Selmer dimension can still count torsion and finite Sha. Equal ranks can hide new torsion or new divisions of old points.

Treat the project’s original theorems as drafts. When reporting a result, identify the curve, base field, extensions, ordering and denominator. Cite the paper and section alongside any review that changes the argument.

## Where to resume

- **Prescribed ranks.** [Primitive BSD §§4–5 and 9–10](text/bsd/Primitive_BSD.txt) supplies the proposed starting fields. Follow the [audit](AUDIT.md) through the unit factor at three, simultaneous character nonvanishing and preservation of residual images. The degree-30 example also needs an upper count for the same solvable family as the lower count.
- **Rank frequencies.** Read the [four distribution drafts](RESULTS.md#what-the-four-distribution-papers-add) alongside the [tower argument](TRANSFER.md). Separate points inherited from a proper subfield from gains at the final step. The [missing estimate](RANK_DISTRIBUTION.md#the-remaining-question) asks whether a gain of at least two at that step has density zero. Start with the [latest cubic summary](text/cubic/Cubic_Rank.txt) and [local and analytic proof obligations](RESULTS.md#how-often-do-cubic-fields-add-two-or-more-ranks). Check the local signs at two separately from the analytic prime sum. Only the latter route to the exact-one bound assumes twist GRH. The quartic example inherits all 32 witnesses from one quadratic field.
- **Cubic stability.** [Cubic Stability](text/distribution/Cubic_Stability.txt) begins with a rank-one curve. Check the descent bound and trace construction on the same fields before counting those that preserve every point or reach rank two.
- **Point stability and Sha.** [Relative BSD §8](text/bsd/Relative_BSD.txt) addresses prescribed primary groups in selected extensions. For frequencies, distinguish the restricted [Selmer Law](text/selmer/Selmer_Law.txt) from the later [Selmer Dichotomy, Theorem 7.1](text/selmer/Selmer_Dichotomy.txt) in conductor order. Check that one normalized matrix serves every specialization before the binary choices are drawn.
- **Nonabelian extensions.** Use the [dossier guide](RESULTS.md#how-far-does-the-nonabelian-argument-go) for corrected arguments and repeated sections. Check the weighted prime comparison in Part IV. The claim covering every subfield requires an additional group condition beyond the count.
- **Formalization.** The [point model](reviews/Selmer_Point_Model.md) supersedes the [arithmetic progress report](reviews/Selmer_Arithmetic_Progress.md) for the matrix inputs and replay totals. It records 433 modules plus the import root. For `norm_family`, check the site witnesses for the constructed frame and the two injectivity conditions. The actual twist, local comparisons, global duality and uniform estimates still need arithmetic justification.

## Find evidence

The [catalog](catalog.csv) provides dates, copy status and paths. Use `python3 tools/paper.py --find "Theorem 7.1"` for page references, then `python3 tools/paper.py Selmer_Dichotomy 1-3` to read a range. Use `git grep -n -i "specialization" -- reviews` for review history.

## Reproduce the finite checks

From the repository root, run

```sh
python3 -B -m unittest discover -s checks -v
```

The [verification guide](VERIFICATION.md#independent-finite-calculations) lists what each check assumes. These tests cover finite computations only. The [source archive list](INVENTORY.md#source-packages-and-media) identifies missing originals, including `Selmer_Point_Model.zip` and `Selmer_Lean.bundle` for the latest Lean work, `Rank_Distribution_Source.zip` for the distribution work and `Cubic_Rank_Source.zip` for the newest cubic papers. Page markers in the text copies locate passages. Check uncertain formulas against typeset originals when available because extraction can lose symbols and superscripts.

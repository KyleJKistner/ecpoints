# Elliptic curve points over number fields

Keep an elliptic curve fixed and allow its coordinates to use a larger number system. How many independent solutions appear? That number is the increase in **rank**. A single independent point already gives infinitely many solutions by taking multiples.

## Start here

- [Research handoff](AGENTS.md) gives other agents a starting point and the unresolved step for each line of work.
- [Results and hypotheses](RESULTS.md) separates the individual claims from the [deductions across papers](SYNTHESIS.md).
- [Proof audit](AUDIT.md) and [verification guide](VERIFICATION.md) identify assumptions, independent calculations and checks reported by earlier authors.
- [Inventory](INVENTORY.md) and [machine-readable catalog](catalog.csv) link all 78 originals to the working sources and reading copies.

### Source code and papers

| Where to start | What is in the checkout |
| --- | --- |
| [Selmer formalization](formalization/selmer/README.md) | 433 library modules plus the import root. Read the [main theorem](formalization/selmer/lean/Selmer/FrameNormSigned.lean) and the [hypotheses still needed](formalization/selmer/Selmer_Point_Model.md). |
| [Cubic fields](papers/cubic-rank/README.md) | 12 papers on parity, exact rank, height and Selmer bounds. Start with [Cubic Rank](papers/cubic-rank/Cubic_Rank.pdf). |
| [Rank distribution](papers/rank-distribution/README.md) | Nine papers on new and inherited points. Start with [Rank Distribution](papers/rank-distribution/Rank_Distribution.pdf). |
| [Fields of arbitrary degree](papers/all-degrees/README.md) | Seven papers on stability, solvable counts and twists, including the earlier moments supplement. |
| [Prescribed ranks](papers/primitive-bsd/positive/README.md) and [relative BSD](papers/relative-bsd/cubic/Research_Review.md) | Prime-degree constructions, changes in Sha, and [four separate investigations](RESULTS.md#what-the-companion-papers-change). |
| [Towers](papers/tower-fields/README.md) and [nonabelian fields](papers/nonabelian/Nonabelian_Readme.md) | Distinguish new points in the final step from ones inherited from a smaller field. |
| [Original downloads](originals/README.md) | 42 PDFs, ten reviews, 24 ZIPs, the Lean Git bundle and a [subtitled video](originals/README.md#video). The source guide maps 17 unpacked packages and seven earlier Lean snapshots. |

## What we have learned

**A consequence of existing theorems.** A [published prediction](https://arxiv.org/pdf/1810.04018#page=3) suggests half of non-Galois cubic fields should give exactly one new independent point and half should give none. For the curve $y^2+y=x^3-x^2$, the upper limit for exactly one is at most **$64/133$** (about 48.12%) when we order fields by absolute discriminant. We can count odd increases exactly, and a gain of one is only one such possibility. The [calculation](SYNTHESIS.md#why-a-fifty-fifty-split-fails) also rules out this split for every semistable elliptic curve over the rationals. It uses known parity and counting results together with [Sha finiteness](VERIFICATION.md#external-theorems-in-family-386).

**The strongest proposals still need proof review.** They address how much control one can have over the answers.

- [Choosing the exact rank](SYNTHESIS.md#one-equation-and-two-very-different-outcomes). For one equation, the draft gives a way to choose any positive rank $r$ and achieve it in infinitely many fields of degree $2r+1$. For example, all 50 independent points would appear in a single step of degree 101. A different construction gives just two at that same degree.
- [Keeping every point fixed while changing Sha](SYNTHESIS.md#what-can-change-when-every-point-stays-fixed). Sha measures obstructions to solving related equations that pass every local test. One draft prescribes the exact structure of one prime's part of Sha while keeping the original curve's entire set of points unchanged. OpenAI's finiteness theorem allows the size and structure of that group to vary from field to field.

## From individual examples to frequencies

The [rank distribution note](RANK_DISTRIBUTION.md) separates inherited points from points appearing at the last step. One fixed curve gains at least 32 independent points in more than 4.2% of quartic fields in lower density, all inherited from $\mathbf Q(\sqrt{-3})$. We checked the rational witnesses of Elkies, Klagsbrun and Li and bounded the subfield's weight independently. The new [primitive construction](text/distribution/Primitive_Growth.txt) looks for two genuinely new points in fields with no intermediate field. Its lower counts are compatible with density zero.

For any fixed elliptic curve over the rationals, the [all-cubic calculation](SYNTHESIS.md#rank-growth-over-all-cubic-fields) gives a lower density of at least **$11/28$** (about 39.29%) for gaining at least one independent point. The [new local sign draft](RANK_DISTRIBUTION.md#what-the-latest-cubic-drafts-would-improve) raises the proposed lower bound for an odd increase to **$6/13$** (46.15%). A separate proposed bound for a gain of **exactly one** is $33/416$ (7.93%) under a specified generalized Riemann hypothesis for twists. Whether gains of two or more have density zero remains open.

**Can the same curve have many exact ranks in one degree?** The [research synthesis](SYNTHESIS.md) combines three drafts to give a proposed answer. For the $-3$ twist of $y^2+y=x^3-x$ it predicts exact ranks **0, 1, 2 and 7** on separate positive lower proportions in one family of degree-30 fields. The family consists of fields with solvable normal closure and a subfield of degree 15.

The idea is to construct the desired group over a smaller field and then count the extensions that preserve every point. The [tower calculation](TRANSFER.md) explains why a single lower field can matter and where this argument fails. The claim depends on the manuscript proofs and has not been formally verified. The [audit](AUDIT.md) traces the inputs and gives a shorter count for the numerical examples.

**Research status · December 2026.** These are AI-assisted drafts, computational studies and model-generated reviews. This collection makes no priority claim. [OpenAI's family 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) supplies weak BSD over $\mathbf Q$ and finiteness of Sha over all number fields. [Independent checks](https://math.mit.edu/~drew/openai-bsd/) cover those external Lean theorems. A [fresh Lean kernel replay](VERIFICATION.md#reading-the-replay-record) passed for the Selmer model. It verifies algebraic implications under stated assumptions. The arithmetic arguments and statistical claims still need independent review.

## Which arguments bear on each question?

| Question | Draft to read first | What the argument would give |
| --- | --- | --- |
| Can this work in every degree? | [Stable fields](text/degrees/All_Degrees.txt) and [solvable counts](text/degrees/Solvable_Count.txt) | For qualifying curves, the claimed constructions give infinitely many stable fields in every degree. The denominator and the strength of the lower bound depend on the family. |
| How often do points stay unchanged? | [Abelian extensions, Theorem 7.1](text/selmer/Selmer_Dichotomy.txt) | For a fixed odd prime, a fixed abelian group of prime-power order and irreducible residual representation, almost every field in conductor order preserves points over all subfields. |
| What changes for nonabelian groups? | [Nonabelian dossier, pp. 1–3](text/extensions/Nonabelian_Dossier.txt) | The proposed density-one theorem varies the entire Galois extension for a class of odd exponent-$p$ groups. It requires full mod-$p$ image and a group test. The associated count covers a larger class. |
| Can a positive share of fields gain rank? | [Towers, Theorem A](text/towers/Tower_Fields.txt) | In a fixed sequence of at least two quadratic or cubic steps, qualifying curves can have a positive lower proportion of stable fields and a disjoint positive lower proportion with rank growth. |
| What happens over all cubic fields? | [Parity and descent](text/cubic/Cubic_Growth.txt), [point equality](text/cubic/Cubic_Points.txt), [averages](text/cubic/Cubic_Average.txt) | The three arguments give different information. They address parity for every elliptic curve over $\mathbf Q$, exact point stability for certain 3-isogenies, and rank bounds for 2-isogenies. |
| Where does weak BSD enter? | [Relative BSD, §§17–18](text/bsd/Relative_BSD.txt) | The construction uses a rank-zero implication for auxiliary twists and absolute rank equality for the multiquadratic subfield. New nonlinear factors are arranged to have order zero. |
| Can an infinite point group stay unchanged? | [Cubic stability](text/distribution/Cubic_Stability.txt) | On a specific rank-one curve, the draft proposes positive lower proportions preserving the whole group and raising the rank to two. |
| What is missing for a complete distribution? | [Rank distribution](text/distribution/Rank_Distribution.txt) and [quartic mixture](text/distribution/Quartic_Mixture.txt) | Under the specified counting assumptions, the remaining question is how often the final step adds two or more independent points. |
| How much was checked in Lean? | [Point model](reviews/Selmer_Point_Model.md) | The new construction derives the division sequences and their coordinate identities at every level. The required arithmetic data and global duality remain inputs. |

## How to read the conclusions

For every prime $p$ and number field $K$, the $p^\infty$-Selmer corank equals the rank of $E(K)$. The dimension of the finite $p$-Selmer group can also include contributions from $E(K)[p]$ and $\mathrm{Sha}(E/K)[p]$. A rank gain of zero can still leave new torsion or a newly divisible old point. A claim that the **entire point group** stays the same therefore carries more information than a rank bound.

The choice of fields matters just as much. A statement for each fixed quadratic resolvent does not automatically average over all cubic fields. A statement about the final step of a tower can coexist with rank growth at every earlier step.

## Working with the sources

For proofs, use the TeX and typeset PDFs wherever available. The searchable extractions cover 42 papers and can lose symbols or displace exponents. Each page marker refers to the original individual paper. The ten reports and reviews describe specific revisions. See the [verification guide](VERIFICATION.md#checking-the-restored-packages) for package checks and Lean instructions.

From the repository root, use Python 3.10 or later. The source verification command also uses Git.

```sh
python3 tools/verify_sources.py
python3 tools/paper.py --list
python3 tools/paper.py Primitive_BSD 4-6
python3 tools/paper.py --find "Theorem 7.1"
python3 -B -m unittest discover -s checks -v
```

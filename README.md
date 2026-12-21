# Elliptic curve points over number fields

Fix one elliptic curve over the rationals. What new solutions appear when we allow coordinates in a larger field? The increase in **rank** counts independent new directions. The answer can depend on which subfields the field contains and how we order the fields we count.

**A concrete result checked in Lean.** For $E:y^2=x^3-x$, take a root $x$ of $9x^4-22x^3+15x^2-2x+1=0$ and put $h=(3x^2-3x+1)/2$. The points

$$
P=(x,h),\qquad Q=(x-1,h-1)
$$

are independent even after accounting for every rational point and all torsion. The field $\mathbf Q(x)$ has degree four and no proper intermediate field. Both points genuinely require the quartic field. The [Lean proof](formalization/distribution/ECPoints/QuarticPrimitive.lean) covers an entire family of lines and gives a gain of **at least two**. Lean also verifies the [full symmetric Galois group](formalization/distribution/ECPoints/QuarticGalois.lean) and proves that the family contains [infinitely many nonisomorphic fields](formalization/distribution/ECPoints/QuarticInfinite.lean). A [separate written argument](QUARTIC.md#why-infinitely-many-fields-occur) selects the fields so that each normal closure is linearly disjoint from all the previous ones combined. Exact rank and frequency remain separate questions.

[Work through the example](QUARTIC.md) · [Build the proof](formalization/distribution/README.md) · [Browse the manuscripts](INVENTORY.md) · [Check the evidence](VERIFICATION.md)

## What the evidence supports

The collection combines external theorems, AI-assisted research drafts, model-generated reviews, finite computations and Lean proofs. A checked statement can take substantial mathematical hypotheses as inputs. The links below distinguish conclusions from those inputs. No priority claim is made.

| Question | Best place to start | Status and scope |
| --- | --- | --- |
| Can two independent points appear without a smaller field explaining them? | [Explicit quartic construction](QUARTIC.md) | **Lean theorem** on the curve group. The disjointness argument is on paper. The [broader field counts](reviews/prescribed/Primitive.md) need review. |
| Do half the cubic fields add exactly one independent point and half add none? | [Parity calculation](RANK_DISTRIBUTION.md#why-a-fifty-fifty-prediction-fails) | **Deduction from external results.** For $y^2+y=x^3-x^2$ the limiting fraction with odd gain is $64/133$, so the upper density for exactly one is at most $64/133$ (about 48.12%). |
| Is there a bias for every rational elliptic curve? | [Cubic signs](reviews/cubic/Signs.md) and [symmetric extensions](reviews/Parity.md) | **Proposed extension.** The universal cubic argument needs the local sign classification, particularly at 2. Lean checks [implications from the local data](formalization/distribution/ECPoints/MassTransfer.lean). Higher degrees have separate counting and reduction hypotheses. |
| Can we prescribe arbitrary ranks on one fixed curve? | [Exact ranks and composita](SYNTHESIS.md#one-equation-and-two-very-different-outcomes) and [follow-up review](reviews/prescribed/README.md) | **Draft.** For $y^2+y=x^3-9x-7$, rank $r$ in degree $2r+1$ for each positive $r$. The crucial step is proving all specified character multiplicities at once. Degree varies with $r$. |
| Can the point group stay fixed while Sha changes? | [Selected extensions](SYNTHESIS.md#what-can-change-when-every-point-stays-fixed) and [statistical laws](formalization/selmer-audits/README.md) | **Drafts with different hypotheses.** The cyclic construction proposes prescribing a doubled primary group. [Two explicit examples](reviews/prescribed/ThreeDirections.md) would distinguish equal orders with different group structures. The arithmetic realization of the Selmer model needs proof. |

## How often do points appear?

**Cubic fields.** Count isomorphism classes by absolute field discriminant. For any fixed rational elliptic curve, [parity and field counts](SYNTHESIS.md#rank-growth-over-all-cubic-fields) give lower density at least $11/28$ for a positive gain. For semistable curves the same method rules out the simultaneous half shares suggested by [Lemke Oliver and Thorne, p. 3](https://arxiv.org/pdf/1810.04018#page=3). This concerns their heuristic. Their proved lower bounds stand.

The [follow-up audit](reviews/Distribution.md) separates three questions. The proposed sharper bound $6/13$ concerns **odd** gain. The proposed $33/416$ lower bound concerns **exactly one** and uses an additional [twist GRH and analytic argument](reviews/cubic/Moments.md). Neither settles whether the fraction gaining at least two tends to zero.

**Quartic fields.** A single quadratic subfield can account for [at least 32 independent points in over 4.2% of all quartics](RANK_DISTRIBUTION.md#thirty-two-inherited-points) in lower density on a different curve. The rational witnesses are due to Elkies, Klagsbrun and Li. That calculation counts inherited points. The quartic theorem above excludes inheritance.

**A common degree.** The [original synthesis](SYNTHESIS.md#main-deduction-conditional-on-three-drafts) proposes exact ranks **0, 1, 2 and 7** for the same curve on separate positive lower proportions of degree-30 fields with solvable normal closure and a degree-15 subfield. A [later argument, §4](reviews/prescribed/Prescribed.md) would also give **3 and 8** by changing the final quadratic step. A [separate counting estimate](reviews/prescribed/Count.md) would enlarge the denominator to all solvable degree-30 fields. Neither argument treats all degree-30 fields. The [proof audit](AUDIT.md) identifies the common dependencies.

## What comes from weak BSD?

[OpenAI's family 386](VERIFICATION.md#external-theorems-in-family-386) identifies analytic and algebraic rank for elliptic curves over $\mathbf Q$. A separate theorem gives finiteness of the Tate–Shafarevich group (Sha) over every number field. Consequently infinite Selmer corank gives rank. A finite Selmer group can also record torsion and finite Sha. [Small dimensions](VERIFICATION.md#what-a-single-selmer-dimension-tells-us) deserve special care.

Those results do not determine how the points or Sha vary as we change fields. Rank can stay constant while a new torsion point appears or an old point becomes divisible. A proof that **every point stays fixed** must exclude both possibilities. Attribution matters here too. The [rank-three review](text/bsd/Rank_three_referee_report.txt) traces the twist family back to Rubin and Silverberg. The proposed extra work is the upper bound on rank for the specified twists. The [prescribed-rank review](reviews/prescribed/README.md) separates earlier rank-growth results from the proposed simultaneous control.

## Reading and reproducing the work

- [Results and hypotheses](RESULTS.md) covers individual manuscripts. [Synthesis](SYNTHESIS.md) and [transfer](TRANSFER.md) combine them. [Research handoff](AGENTS.md) lists open steps.
- The three subsequent reviews cover [distribution and parity](reviews/Distribution.md), [prescribed ranks and counts](reviews/prescribed/README.md), and [Selmer groups and extensions](formalization/selmer-audits/README.md). Each links its supporting notes and checks.
- [Verification](VERIFICATION.md) distinguishes external inputs, numerical evidence, the original Selmer kernel replay and subsequent Lean builds and the [quartic replay](formalization/distribution/REPLAY.txt). The [catalog](catalog.csv) and [source guide](originals/README.md) preserve the 78 original items. Later research is linked separately.

### Source code and papers

| Where to start | What is in the checkout |
| --- | --- |
| [Quartic and distribution proofs](formalization/distribution/README.md) | The curve theorem, local sign calculations, and finite algebra for the later arguments. |
| [Selmer follow-up](formalization/selmer-audits/README.md) | Additional duality tests, prime-power switches and reviews of the abelian and nonabelian arguments. |
| [Selmer formalization](formalization/selmer/README.md) | 433 library modules plus the import root. Read the [main theorem](formalization/selmer/lean/Selmer/FrameNormSigned.lean) and the [hypotheses still needed](formalization/selmer/Selmer_Point_Model.md). |
| [Cubic fields](papers/cubic-rank/README.md) | 12 papers on parity, exact rank, height and Selmer bounds. Start with [Cubic Rank](papers/cubic-rank/Cubic_Rank.pdf). |
| [Rank distribution](papers/rank-distribution/README.md) | Nine papers on new and inherited points. Start with [Rank Distribution](papers/rank-distribution/Rank_Distribution.pdf). |
| [Fields of arbitrary degree](papers/all-degrees/README.md) | Seven papers on stability, solvable counts and twists, including the earlier moments supplement. |
| [Prescribed ranks](papers/primitive-bsd/positive/README.md) and [relative BSD](papers/relative-bsd/cubic/Research_Review.md) | Prime-degree constructions, changes in Sha, and [four separate investigations](RESULTS.md#what-the-companion-papers-change). |
| [Towers](papers/tower-fields/README.md) and [nonabelian fields](papers/nonabelian/Nonabelian_Readme.md) | Distinguish new points in the final step from ones inherited from a smaller field. |
| [Original downloads](originals/README.md) | 42 PDFs, ten reviews, 24 ZIPs, the Lean Git bundle and a [subtitled video](originals/README.md#video). The source guide maps 17 unpacked packages and seven earlier Lean snapshots. |

### Other research questions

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
| How much was checked in Lean? | [Point model](reviews/Selmer_Point_Model.md) | The point model derives the division sequences and their coordinate identities at every level. The required arithmetic data and global duality remain inputs. |

### Working with the sources

For proofs, use the TeX and typeset PDFs wherever available. The searchable extractions cover 42 papers and can lose symbols or displace exponents. Each page marker refers to the original individual paper. The ten archived reports and reviews describe specific revisions. See the [verification guide](VERIFICATION.md#checking-the-restored-packages) for package checks and Lean instructions.

From the repository root, use Python 3.10 or later. The source verification command also uses Git.

```sh
python3 -B tools/check_research.py
python3 tools/paper.py --list
python3 tools/paper.py Primitive_BSD 4-6
python3 tools/paper.py --find "Theorem 7.1"
```

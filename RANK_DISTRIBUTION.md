# Where do the new points first appear?

Fix an elliptic curve $E/\mathbf Q$. Count isomorphism classes of degree-$n$ fields $F$ with absolute discriminant $D_F\le X$. Write $g(F)$ for the increase in rank from $\mathbf Q$ to $F$. If $K$ is an intermediate field, then

$$
g(F)=g(K)+\big(\operatorname{rank}E(F)-\operatorname{rank}E(K)\big).
$$

The first term can be large even when the second vanishes. In a cubic field the only proper subfield is $\mathbf Q$. In degree four, a single quadratic field can carry a positive share of the whole population.

For the opposite quartic phenomenon, [the checked family](QUARTIC.md) has no intermediate field and gains at least two ranks. Its existence alone gives no proportion among quartics. The [subsequent distribution review](reviews/Distribution.md) extends the calculations below and distinguishes the remaining local, analytic and counting hypotheses.

## Cubic and quintic fields

The following calculation uses [Dokchitser and Dokchitser, Theorem 1.2](https://arxiv.org/pdf/0906.1815#page=2) with [finiteness of Sha over number fields](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md). Its finiteness hypothesis applies over each field enlarged by the 2-torsion of the curve. See the [independent Lean export checks](https://math.mit.edu/~drew/openai-bsd/). Rational weak BSD alone would give insufficient information over these extensions.

The relative root number $w(E/F)/w(E/\mathbf Q)$ equals $(-1)^{g(F)}$. Thus if the limiting mean of the relative sign is $a$, the limiting frequency of an odd gain is $(1-a)/2$. [Bhargava, Shankar and Wang, Theorem 2](https://arxiv.org/pdf/1512.03035) give the limiting product of local masses. Symmetric normal closures have density one in degrees three and five. Good primes give relative sign one.

### A bound for every curve in degree three

At infinity, totally real and complex cubics have limiting weights $1/4$ and $3/4$, and relative signs $+1$ and $-1$. At a bad prime $p$ let $\mu_p$ be the mean relative sign. Then

$$
P_E(\text{odd cubic gain})=\frac12+\frac14\prod_{p\mid N_E}\mu_p.
$$

The [five local splitting types](https://arxiv.org/pdf/2107.12819#page=3) have the following weights before division by $p^2+p+1$.

| Type | Weight | Split multiplicative sign | Nonsplit multiplicative sign |
| --- | ---: | ---: | ---: |
| Three linear factors | $p^2/6$ | +1 | +1 |
| Unramified linear and quadratic | $p^2/2$ | −1 | −1 |
| Unramified cubic | $p^2/3$ | +1 | +1 |
| Partially ramified | $p$ | −1 | +1 |
| Totally ramified | $1$ | +1 | +1 |

For every reduction type the first and third rows have sign $+1$ by splitting and [invariance in odd unramified degree](https://www.imo.universite-paris-saclay.fr/~kestutis.cesnavicius/constant-quadratic.pdf), respectively. Assigning $-1$ to all other types gives $\mu_p\ge -(p+1)/(p^2+p+1)\ge-3/7$. Any negative product has a negative factor and all factors have modulus at most one. Therefore

$$
\frac{11}{28}\le P_E(\text{odd cubic gain})\le\frac34.
$$

In particular the **lower density of any positive gain** is at least $11/28$. Positive even gains do not enter the parity count.

### What the latest cubic drafts would improve

Let $M_E=\prod_{p\mid N_E}\mu_p$. The elementary bound above gives every remaining local type the worst possible sign. [Local Signs](text/cubic/Local_Signs.txt) instead pairs contributions from ramified quadratic extensions. The draft claims $M_E\ge-2/13$. [Cubic Signs §5](text/cubic/Cubic_Signs.txt) gives examples at both ends of the resulting interval

$$
6/13\le h_E=1/2+M_E/4\le3/4.
$$

This is a proposed sharp range for the odd **Selmer corank** gain and the odd relative analytic order. The external Sha finiteness input transfers the corank calculation to rank. The delicate part of the improvement over $11/28$ is the local analysis at two. We retain the elementary argument above so the weaker bound can be used independently.

For **exactly one** new rank, the analytic argument assumes GRH for the indicated twists. Among all cubic fields, those with negative discriminant and odd relative analytic order have share $3(1+M_E)/8$. The [analytic draft, Theorem B](text/cubic/Cubic_Analytic.txt) proposes a limiting upper mean of $5/2$ within the local families making up this population. If the fraction at order one is $u$, the mean is at least $u+3(1-u)$. This forces a lower limiting share of at least $1/4$ at order one within that population. The proposed simple-zero implication in [Cubic Signs, Theorem B](text/cubic/Cubic_Signs.txt) then gives

$$
\liminf_{X\to\infty}\Pr_X(g=1)\ge\frac{3(1+M_E)}{32}\ge\frac{33}{416}.
$$

The [finite checks](checks/test_rank_distribution.py) verify this conversion of constants. The local sign table, uniform analytic estimate and arithmetic implication each require separate review.

## Why a fifty-fifty prediction fails

For semistable curves all bad primes are multiplicative. The two sign columns follow from the [local root number rules](https://doi.org/10.1112/blms.12931). Split multiplicative reduction stays split. Nonsplit multiplicative reduction becomes split precisely over an even residue degree. The two possible local means are $(1-p)/(p^2+p+1)$ and $(1+p)/(p^2+p+1)$. Neither is zero. The odd-gain share therefore differs from half for every semistable curve over the rationals.

[Lemke Oliver and Thorne](https://arxiv.org/pdf/1810.04018#page=3) suggested that zero and one gains might each occur half the time in fields with symmetric normal closure. Such a split leaves zero limiting mass for larger gains and forces parity to be balanced. The cubic calculation rules out that prediction while remaining compatible with their proven lower bounds.

### The same curve in degrees three and five

For $X_1(11): y^2+y=x^3-x^2$, the only bad prime is 11 and the reduction is split multiplicative. The following frequencies count odd increases in rank.

| Degree | Mean relative sign at infinity | Mean at 11 | Odd-gain frequency |
| ---: | ---: | ---: | ---: |
| 3 | $-1/2$ | $-10/133$ | $64/133$ (48.1203%) |
| 5 | $3/13$ | $-21/16237$ | $105572/211081$ (50.0149%) |

For degree $m$, the signature with $i$ complex pairs gets weight $1/((m-2i)!2^i i!)$ and sign $(-1)^{m-i-1}$. At 11 put $t=1/11$. The split multiplicative mean is

$$
-\frac{[x^m]\prod_{e=1}^{m}(1-t^{e-1}x^e)}
{[x^m]\prod_{e=1}^{m}(1-t^{e-1}x^e)^{-1}}.
$$

By the [local mass formula](https://doi.org/10.1093/imrn/rnm052), factors with ramification index $e$ and residue degree $f$ have mass $t^{(e-1)f}/f$. Combining multisets gives the reciprocal product. A minus sign per field factor gives the numerator, and dividing by the base sign gives the leading minus. [The arithmetic tests](checks/test_rank_distribution.py) expand both products exactly.

For cubic fields there is also a simultaneous statement. A fraction $369/1064$ gives **odd rank growth for every rational quadratic twist** of this curve. At originally good primes every twist acquires good reduction over an abelian extension, so [the local twisting theorem](https://arxiv.org/pdf/0802.4027) gives relative sign one. At 11 the sign is fixed at one for three linear factors or a single cubic field. For one linear and one quadratic factor the untwisted relative sign is negative. Twisting by a nontrivial quadratic character that stays nontrivial over the quadratic factor makes it positive. The two local character values at $-1$ cancel in the quotient, since the total degree is odd. Rational twists realize these local choices. Thus one needs a complex cubic and no quadratic factor at 11. The mass is

$$
\frac34\frac{1/2+11^{-2}}{1+11^{-1}+11^{-2}}=\frac{369}{1064}.
$$

Each odd-gain share bounds the frequency of a gain of exactly one from above and the frequency of any gain from below. Parity alone does not exclude further fields with positive even gains.

## Thirty-two inherited points

Take the curve $A$ of Noam Elkies, Zev Klagsbrun and Samuel Li in [ICARM entry 4239](https://elliptic-rank.icarm.cloud/curve/4239). We acknowledge ICARM and NSF grant DMS 2425401 for the public curve and point data. Put $E=A^{(-3)}$ and $K=\mathbf Q(\sqrt{-3})$. Splitting the rationalized points over $K$ into the two eigenspaces of conjugation gives

$$
g(K)=\operatorname{rank} A(\mathbf Q)\ge32.
$$

The independent [rank witness check](checks/test_rank_witness.py) recovers rational points from 32 abscissae. Reduction modulo 7 excludes rational 2-torsion. At odd good primes where the cubic splits, the usual two-descent characters send a point to the square class of $x-r$ for a root $r$. The resulting binary matrix has rank 32, using primes through 479. Any nonzero relation modulo torsion could be divided by its common power of two in the free quotient to contradict this independence. The calculation needs no upper bound on the rank.

Every quartic field containing $K$ inherits these points. To count them use [Bhargava's quartic counts](https://annals.math.princeton.edu/wp-content/uploads/annals-v162-n2-p10.pdf) and the [relative quadratic count](https://arxiv.org/pdf/1512.03035). Write $d$ for a signed fundamental discriminant of a quadratic field, and $\chi_d$ for the associated quadratic character. The coefficients of the linear counts are

$$
w(d)=\frac{L(1,\chi_d)}{2^{1+\mathbf{1}_{d<0}}d^2\zeta(2)L(2,\chi_d)},\qquad
W_D=\sum_d w(d),\qquad
W_S=\frac5{24}\prod_p(1+p^{-2}-p^{-3}-p^{-4}).
$$

The factor $d^2$ converts the discriminant cutoff to the relative one. The factor of two common to both signs forgets the two embeddings of the unique quadratic subfield in a dihedral quartic. Other quartic groups besides the dihedral and symmetric groups have zero density. [The uniform quadratic count, Lemma 5.8](https://arxiv.org/pdf/2110.07712#page=23), with the class number bound, gives a summable majorant proportional to $|d|^{-3/2+\epsilon}$ after dividing by $X$.

[An integer calculation with explicit tails](checks/test_quartic_weight.py) gives

$$
\frac{w(-3)}{W_D+W_S}
\ \ge\ \frac{13056825231}{309200157211}
\ >\ 0.042.
$$

Consequently the lower density of quartics gaining at least 32 ranks exceeds 4.2%. This concerns **all quartic fields**. The calculation gives no such bound for primitive quartics. The original rank record is external, and the deduction uses only inheritance and field counts.

## The remaining question

The proposed general law first weights the possible largest proper subfield $K$, including $\mathbf Q$ in the primitive case. It then adds the smallest increment allowed by relative rank parity. Fields without a unique such subfield require separate counting. Under the draft's counting assumptions they have density zero.

The logic is particularly simple once these weights have been justified. Call the predicted gain $B$ and the actual gain $g$. Then $g=B+2j$ with $j\ge0$ on the counted family. If the proportion with $j>0$ tends to zero, the two distributions converge to the same law. Conversely, for any fixed $T$, on $j>0$ and $B\le T$ the difference $2^{-B}-2^{-g}$ is at least $3\cdot2^{-T}/4$. Equality of the limiting distributions forces the average difference to zero. Tightness of the predicted distribution lets $T$ grow, proving that the exceptional proportion vanishes.

Thus the missing estimate is whether the **last step** adds two or more independent points with vanishing frequency. The draft uses known field counts through degree five and additional counting inputs beyond it. Even in degree three, where there is no intermediate field to average over, the required arithmetic estimate remains open here. Infinitely many exceptions could coexist with a limiting frequency of zero.

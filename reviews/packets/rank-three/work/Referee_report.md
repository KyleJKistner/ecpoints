# Referee report on exact rank three in quadratic twist families

## Recommendation

**Major revision, with a favorable view of publication in a specialist number theory journal.** I found no counterexample or fatal proof gap in either rank-three theorem under the stated hypotheses. My independent descent gives the claimed dimensions in all 50 cases. The main revision concerns the scope and attribution of the result. The entire genus-two twist is an explicit change of variables in Rubin and Silverberg's 2001 construction. The connection identifies precisely why the new pair of sections works in a two-descent. The introduction currently omits it.

The result worth publishing is a **simultaneous lower and upper bound on the same thin set of twists of a fixed curve**. The authors force two independent points and a 2-Selmer group of dimension five on at least a constant times $X^{1/3}/(\log X)^6$ positive squarefree parameters with six prime factors. They repeat this for infinitely many rational $j$-invariants using a recent additional prime theorem. Exact rational rank three follows under the Mordell–Weil parity conjecture. Exact analytic rank three uses rank equality. The distinction between the descent and the recently announced general rank result matters for evaluating the proof.

## What follows from which hypotheses

Let $E=B^{(d)}$, $r=\operatorname{rank}E(\mathbb{Q})$, $s=\operatorname{corank}_{\mathbb{Z}_2}\operatorname{Sel}_{2^\infty}(E/\mathbb{Q})$, and $r_{\rm an}=\operatorname{ord}_{s=1} L(E,s)$. The first row is unconditional for the fixed example. The conclusion for infinitely many distinct $j$-invariants uses Achenjang–Woo’s Theorem A throughout.

| Input beyond the construction | Consequence on all selected twists |
| --- | --- |
| Established descent, Selmer parity and Gross–Zagier–Kolyvagin | $2\le r\le3$, $\dim\operatorname{Sel}_2=5$, $s=3$, $w(E)=-1$, $r_{\rm an}\ge3$ odd |
| Mordell–Weil parity for the selected twists, or finiteness of their 2-primary Tate–Shafarevich groups | $r=3$, $\mathrm{Sha}(E)[2^\infty]=0$, and the fixed example's fifth class is represented by a rational point |
| Rank equality for the selected twists | All preceding conclusions and $r_{\rm an}=3$ |

Here $\mathrm{Sha}$ denotes the Tate–Shafarevich group. Write its 2-primary part as $(\mathbb{Q}_2/\mathbb{Z}_2)^a\oplus T$ with $T$ finite. By Kummer theory and the Cassels–Tate pairing,
$$
3=\dim\operatorname{Sel}_2-2=r+a+\dim T[2],\qquad s=r+a,
$$
and $\dim T[2]$ is even. Since $r\ge2$, one gets $T=0$ and $s=3$. The only alternative left by descent alone is $r=2$ and $\mathrm{Sha}(E)[2^\infty]\simeq\mathbb{Q}_2/\mathbb{Z}_2$. In particular, assuming mere finiteness of $\mathrm{Sha}[2]$ adds nothing. The 2-parity theorem gives the sign. Analytic rank one would force rational rank one, so the unconditional analytic lower bound follows.

The pairing input is recorded by [Poonen–Stoll, §1, p. 2](https://arxiv.org/pdf/math/9911267#page=2). Both parity references apply, namely [Dokchitser–Dokchitser, Theorem 4.19](https://arxiv.org/pdf/math/0610290#page=26) over $\mathbb{Q}$ and [Corollary 5.8](https://arxiv.org/pdf/0906.1815#page=13) for curves with rational 2-isogeny. Every selected twist has full rational 2-torsion. See also the [Gross–Zagier–Kolyvagin implication stated by Venerucci, p. 1](https://arxiv.org/pdf/1407.1816#page=1).

## How to read the December 19 rank and finiteness claims

The [OpenAI mathematics release history](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/history.md#december-19-2026) lists a group of manuscripts under the date 19 December 2026. I use that edition date for the bibliographic horizon. The [rank paper, Theorem 1.1](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L273-L278) states exactly the rank equality used here for every elliptic curve over $\mathbb{Q}$. The leading coefficient formula is unnecessary. In fact the direction [“Points from vanishing,” Theorem 1.3](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex#L290-L293) alone suffices. Combined with the first row above it gives
$$
3\le r_{\rm an}\le r\le3.
$$
The [finiteness paper, main theorem](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/Finiteness-of-Tate-Shafarevich-groups-of-abelian-varieties-over-number-fields-December-19-2026/build/main.tex#L176-L179) separately supplies the second row, including a rational representative for the fifth class. Finiteness alone gives no analytic upper bound. The manuscript can give these two deductions separately, even though the [rank paper's own description](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/README.md) refers to the finiteness paper.

The [formalization guide](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/docs/386.md) reports Lean coverage of rank equality, finiteness and elliptic RH. I inspected the stated targets, comparison configurations and the final proof entries for [rank equality](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/BSD/WeakBSD.lean#L85-L105) and [elliptic finiteness](https://github.com/openai/math/blob/da599f2cecbc41da346df8a6f7af76ef37f27771/lean/OAI/NumberTheory/ShaFiniteness/Comparator.lean#L112-L121). I did not rebuild the library, run the comparator, audit the dependencies or independently establish the papers' proofs. The problem statements in the challenge directory are separate from the solutions.

**Editorial interpretation.** Conditional here describes the dependence of the submitted argument on an external result. Accepting the December rank result removes any additional rank hypothesis from both claims. The result for infinitely many curves also uses Achenjang–Woo. The same release's elliptic RH claim would supply the analytic input for Naccarato below. The universal rank equality alone gives no six-prime Selmer computation or count for these twists. Its acceptance would strengthen the status of the conclusion without changing the original contribution of this manuscript. Present the descent as a separate theorem, then state explicitly which results are invoked for each corollary.

## The closest prior construction

[Rubin–Silverberg, *Rank frequencies for quadratic twists of elliptic curves*, Corollary 3.5 and Remark 3.6](https://arxiv.org/pdf/math/0010056#page=6) give the generic rank-two family attached to a rational 3-isogeny. The following calculation proves exact overlap, independently of any historical claim about how the authors found their formulas.

In `family.tex` put $t=z/h$, $K=k^2/h^4$, $x=h^4X$, and $y=h^3Y$. Since $abc=hk$ and $w=8h^2k^2$, the twist becomes
$$
\begin{aligned}
F_0(t)Y^2&=f_0(X),\\
F_0(t)&=t^2(t^2-9)^2-K(t^2-1)^2,\\
f_0(X)&=X(X+K)^2+(9X+K)^2 .
\end{aligned}
$$
Here $F_0(t)=F(ht)/h^6$. The two points are
$$
Q=(-K/t^2,K/t^3),\qquad
R=\left(-K(t-1)^2/(t+3)^2,8K/(t+3)^3\right).
$$
Define $B_0=8K(K+27)/3$, $C_0=16K^2(K+27)/27$. Then
$$
 f_0(T+K/3)=T^3+\frac{B_0^2}{4C_0}T^2+B_0T+C_0 .
$$
This is precisely the model of Corollary 3.5 with $(b,c)=(B_0,C_0)$. For its twisting polynomial $g$, put $u=3C_0/t$ and $S=4B_0^2 C_0^2 K/t^3$. Substitution gives $g(u)=S^2 F_0(t)$. The map $(T,Y_{\rm RS})\mapsto(T+K/3,SY_{\rm RS})$ takes their points, in order, to
$$
Q,\qquad Q-2R.
$$
I checked the last identity by the addition law on the twist. The earlier points coincide modulo doubling. The manuscript exhibits a half of their difference, exactly what is needed to see the second independent class modulo two. This explains a substantive feature of the choice of sections. It would be worthwhile to include this computation and avoid claiming priority for either the genus-two family or its generic rank.

The fixed example comes from $(m,n)=(1,2)$ before imposing the outer prime conditions. There $(a,b,c)=(30,12,2)$, and replacing $z,x,y$ by $2t,16x,8y$ recovers the fixed equation and both sections. The pair $(1,2)$ falls outside the varying theorem’s congruence class, so the fixed example uses separate prime conditions.

[Rubin–Silverberg, Theorem 5.4](https://arxiv.org/pdf/math/0010056#page=12) already give $\gg X^{1/3}$ squarefree twists of **odd rank at least three** under parity for every full split cubic here, counting both signs. Their bound is larger for that less restrictive event. The gain here is the upper bound, simultaneous control of the 2-primary group under parity and the six-prime restriction. Their [Theorems 5.5–5.6](https://arxiv.org/pdf/math/0010056#page=12) and later [rank-four and rank-five constructions, Theorems 3.2 and 5.1](https://www.math.uci.edu/~asilverb/bibliography/rankfour.pdf#page=12) also illustrate why an exact-rank theorem needs separate comparison.

## Attempts to falsify the descent

I reconstructed the algebra and both descent calculations before reading the supplied programs and introduction. I factored the differences as polynomials in $m,n$ and used all pairwise reciprocity constraints to enumerate the six unknown row bits at each stage. For the local equations I used the pairing
$$
((a,b),(c,d))\longmapsto (a,d)_v+(b,c)_v
$$
with additive Hilbert symbols. I checked isotropy and half-dimension of each listed local span. Its orthogonal complement then equals the span itself. This yields equations independently of the authors' use of ordinary binary annihilators. See [Pan–Tian, §§2.1.1–2.1.2](https://arxiv.org/pdf/2503.21462#page=11) for the local formulation and [Achenjang–Woo, equation (11.1)](https://arxiv.org/pdf/2611.16062#page=43) for the root convention after translation.

| Test | Independent outcome |
| --- | --- |
| Fixed matrices, 22 global columns | Both successive rank lists are $1,4,6,8,10,12,14,16,17,17,17$ |
| Proposed fifth class | Masks $(1062,172)$ lie in both kernels. The five projections have rank five |
| Varying matrices, 36 global columns | All 12 sectors give rank 31 for all four pairs of symbols. Global Hilbert reciprocity holds on every pair of generators |
| Fixed small places of the varying model | Maximal valuations of the listed differences, after the root convention, are $15,10,5,3$ at $2,3,5,7$, respectively |
| Supplied checkers, run afterwards | Both passed. In the supplied row order each specified fixed minor has integer determinant $3$, hence determinant one modulo two |

The moving primes give independent torsion valuation patterns. This excludes rational 4-torsion. The projections of the two displayed sections are independent modulo torsion. The change of sign at all other moving primes also changes the unit part of $d$ by one bit at each such prime, since five entries reverse. Both calculations account for it. The two generator types at the first six outer primes are valid. In the proposed choice $x=de_j+p^fz$ the close pair gives two nonsquare units after removal of $p^f$, and the third gives a square unit. Their product is a square because $f$ is even. The other generator has nonzero valuation projection. At the norm prime the three gaps have valuation one. These checks dispose of the main potential local obstructions.

For the fixed curve the two torsion classes, the two sections and the proposed class form a basis of the full 2-Selmer group. Under parity, surjectivity from rational points follows. The three free classes yield odd index. The actual index remains undetermined. The pullback-of-differentials proof of generic rank two is correct. Its kernel consists of constant anti-invariant maps, hence 2-torsion. The fifth class gives a conditional existence result on the selected fibers, with no point coordinates or height bound furnished.

I also tested actual prime tuples by direct integer squareclasses, bypassing both formal symbol tables. In addition to $(17,6)$, the pair $(34457,17646)$ realizes the opposite fixed symbol pattern. For $(m,n)=(34,65)$ the pair
$$
(u,v)=(417134039234129642041,361413154735920)
$$
realizes the required sector's masks. I verified primality by recursively factoring each $p-1$ and checking Lucas witnesses. The three direct tests give nullity five. They test the descent only and do not construct third points.

## Prime inputs and counting

**The six twist primes.** On either lattice coset the affine linear parts are pairwise independent over $\mathbb{Q}$. Their complexity is at most four by the partition into singletons. There is a convex box of area comparable to $H^2$ on which all six values are distinct, positive and comparable to $H$. The congruences remove local obstructions at primes dividing the modulus. At every other prime the vector $(u,v)=(1,0)$ is available modulo that prime. The quantitative prime theorem therefore applies. See [Green–Tao, Main Theorem, §1](https://arxiv.org/pdf/math/0606088#page=9), [Green–Tao, Möbius orthogonality, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v175-n2-p03-p.pdf#page=2) and [Green–Tao–Ziegler, Theorem 1.3 and the following paragraph](https://arxiv.org/pdf/1009.3998#page=4). The first reference alone is conditional. The last two supply its inputs. A labeling of the six distinct primes determines the pair, so the multiplicity bound $6!$ suffices. Setting $H=c_B X^{1/6}$ gives the claimed count. No uniformity in the base curve is proved or needed.

**The outer prime step.** [Achenjang–Woo v1, Theorem A, p. 3](https://arxiv.org/pdf/2611.16062v1#page=3) allows the separate affine substitutions $34+Mx,65+My$ in the norm form associated to the integral basis $1,(1+\sqrt{-3})/2$. The six divided forms are integral on this lattice. Their directions are pairwise independent. [Definition 3.1](https://arxiv.org/pdf/2611.16062v1#page=9) counts negative primes as needed. Outside a finite set there are $7+\chi_{-3}(p)$ distinct forbidden lines, giving the stated local factor. At every prime larger than seven there are enough projective directions, and at the other four primes the seed suffices. The singular series is positive. The quoted estimate for discarding prime powers and coincident or bounded values is negligible even after logarithmic weights. A common divisor of $m,n$ would contribute its square to $q$, so the coprime pairs give infinitely many ratios. The displayed cross-ratio identity is correct and proves that the map to $j$ is nonconstant.

**Masks.** The numbers of distinct branch residues at the seven outer primes are $3,3,3,3,3,3,2$. All prescriptions agree on collisions. For three distinct residues the count of acceptable $u$ with $v=1$ is at least $(p-15-2\sqrt p)/8$. In the character expansion the three linear sums vanish, each quadratic sum has absolute value one, and the cubic sum has absolute value at most $2\sqrt p$. Deleting the three roots costs at most $3/2$ in the normalized count. Two residues give the lower bound $(p-5)/4$. Thus $p>25$ suffices here. The reference primes smaller than this threshold need no asymptotic argument for the concrete example above. Its direct residue test succeeds. The signed outer generators and all twelve sectors in the manuscript are appropriate.

## Other prior work and the novelty boundary

- [Koymans–Pagano, Theorem 1.3 and §1.2](https://arxiv.org/pdf/2505.16910#page=3) obtain infinitely many rank-one twists under their genericity hypothesis. [Zywina, p. 3](https://arxiv.org/pdf/2502.01957#page=3) already describes the parity argument from ranks two or three and sign minus in a varying-$j$ family. [Zywina, Theorem 1.1](https://arxiv.org/pdf/2602.10865#page=1) proves exact ranks through four unconditionally while varying $j$. Those results do not give infinitely many rank-three twists of each selected curve.
- [Savoie, Lemma 4.1](https://arxiv.org/pdf/2608.13202#page=21) gives the residue graph or its complement over the Gaussian integers. [Aronow–Lopatto, §4.4, Lemma 4.12 and Corollary 4.14](https://hexagonmath.org/pdf/2610.00198v1#page=45) use a single undetermined sign for rational binary linear forms in their varying-$j$ work. The latter is a preprint. These precedents deserve attribution for the reduction to two matrices. The two stages with linked residue masks in the present varying family remain a distinct application.
- [Achenjang–Woo, Theorem 10.1 and Remark 10.3](https://arxiv.org/pdf/2611.16062v1#page=39) prove exact rank two for admissible quadratic twist families and suggest seeking exact rank three from a generic rank-three twist. The submission gives a conditional rank jump from generic rank two. Its fixed example uses only the linear prime theorem. The additional norm theorem enters solely to produce infinitely many different base curves.
- [Naccarato, dated 16 November, Theorems 1 and 2](https://arxiv.org/pdf/2611.21447#page=3) assumes RH for the relevant twists and obtains analytic rank two or four for every base curve, and odd analytic rank between three and seventeen for the congruent-number curve. The introduction describes Theorem 1 correctly. These hypotheses and conclusions are different from the present ones.
- [Wu–Zhu, dated 22 November, Theorem A](https://arxiv.org/pdf/2611.29541#page=1) state the same order of lower bound with six moving primes for exact rank two with a prescribed 3-primary group in **cubic** twist families. [Long, posted 14 December, Theorem 1](https://hexagonmath.org/pdf/2612.01930v1#page=1) gives infinitely many **quadratic** twists of a fixed curve of rank at least five and expressly leaves exactness open. Neither supersedes the rank-three assertion.

I found no earlier proof of the simultaneous rank and Selmer assertion, even under parity, among the records examined through 19 December 2026. That is a qualified assessment of novelty. Search indexing, unpublished work, and differently phrased results limit any priority conclusion.

## Revisions before publication

1. Recast the main theorems around the unconditional descent and the two conditional consequences above. Qualify the second sentence of `introduction.tex`, display (1) of `fixed.tex`, and the separate statement at lines 91–105 about the fifth class. Describe a prescribed Kummer class with conditional solubility. Retain the explicit extra prime input for the varying theorem.
2. Include the identification with Rubin–Silverberg, the relation $Q-2R$, and the comparison with Theorem 5.4. Cite the reciprocity precedents. Explain how the family and masks were selected so the arithmetic design can be reused.
3. Include a stable copy of both finite checkers and specify the local basis and row order for the minor. Correct the comment at lines 44–46 of `check_family.py` that calls the identities homogeneous in $m,n$. They are weighted homogeneous with weights $(1,1,3)$ on $(m,n,z)$. Thus setting $n=1$ with $z$ still varying is legitimate. The interpolation bounds suffice. The programs are short enough to audit.

## Publication level and limits

I would submit a revised, focused paper to the **Journal of Number Theory** or **Acta Arithmetica**. [Byeon–Yhee, *Journal of Number Theory* 131 (2011), 552–560](https://doi.org/10.1016/j.jnt.2010.10.005) gives a precedent for explicit rank-one twists. [Dokchitser–Dokchitser, *Acta Arithmetica* 137 (2009), 193–197](https://doi.org/10.4064/aa137-2-7) illustrates that journal's interest in root numbers and conditional statements across a twist family. For a more computational exposition, the [Rubin–Silverberg paper in *Experimental Mathematics* 10 (2001)](https://doi.org/10.1080/10586458.2001.10504676) is the closest subject comparator. Journal placement is a judgment about scope and contribution, with no prediction of acceptance.

I would recommend rejection at a leading generalist journal on present evidence. The strength is the quantified, repeatable Selmer upper bound for exceptional twists, including its extension to infinitely many $j$'s. The generic family, the parity step and the reduction to one undetermined sign have close antecedents. The paper relies on external rank or finiteness input for the last rational point. Even accepting the December release in full, I would maintain this journal assessment. A direct construction of the third point or a general criterion working for a substantially broader class of curves would materially change that assessment.

I checked the stated inputs and their application. I did not reprove the external prime theorems, audit the full Achenjang–Woo preprint, verify the general rank and finiteness proofs, verify every result in comparison papers or solve the fifth covering for the numerical examples. I used the accessible arXiv text of Rubin–Silverberg and bibliographic records for journal comparisons where publisher pages were inaccessible. The report concerns only the supplied rank-three sections, introduction and checkers.

### Reproduction

Run these commands from the directory containing the three independent scripts, with Python 3.11 or later, SymPy 1.14 and assertions enabled.

```sh
python3 referee_check.py
python3 rubin_silverberg_check.py
python3 integer_examples.py
```

The first script verifies the algebra, local data, symbol possibilities and all 50 ranks. The second checks the exact Rubin–Silverberg transformation and the point relation symbolically. The third verifies the three integer specializations. None imports the supplied checkers.

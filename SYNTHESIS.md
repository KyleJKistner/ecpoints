# One curve, many ranks at the same degree

The Weak BSD drafts ask two questions that look far apart. Can we build a field where a curve has a prescribed rank? How often does extending a field leave every point unchanged?

The second can turn the first into a statement about frequency. **Build the desired group in one lower field, then count the extensions that preserve it.** If those extensions are numerous enough compared with the entire family, a single example downstairs gives a positive proportion upstairs.

The first part gives the argument and follows the points through the subfields. The second compares two ways to count the same cubic fields and asks which conclusions survive a change of ordering. The [results guide](RESULTS.md) keeps the individual paper summaries separate. The [verification guide](VERIFICATION.md) lists the proof obligations.

The two parts have different dependencies. The [all-cubic rank bound](#rank-growth-over-all-cubic-fields) follows from external theorems, including finiteness of Sha over number fields. The following exact-rank construction needs three project arguments even after that input is available.

## One equation and two very different outcomes

Take $B:y^2+y=x^3-9x-7$, of rank zero over the rationals. The claims below come from [Primitive BSD, Theorem 10.1 and Corollary 10.2](text/bsd/Primitive_BSD.txt), independently of the later field counts. These are proposed existence proofs. They give no typical frequency among fields of degree 101.

| Allowed coordinates | Predicted rank | Reason in the draft |
| --- | ---: | --- |
| A field of degree 101 from Theorem 10.1 | 50 | The 100 nontrivial characters pair by inversion. |
| A field of degree 101 from Corollary 10.2 with orbit size 10 | 10 | The 100 characters fall into ten orbits. |
| Either of two selected degree-101 fields from Corollary 10.2 | 2 each | The same number of characters falls into two orbits of size 50. |
| The smallest field containing both selected rank-two fields | 204 | Its degree is $101^2$ and there are $(101^2-1)/50=204$ orbits. |

For the selected rank-two pair, the two original groups together span only four independent directions. Their intersection has rank zero since the two fields intersect in $\mathbf Q$. Thus 200 independent directions lie beyond their combined span. They have a concrete source in the proposed construction. The two-dimensional vector space over $\mathbf F_{101}$ has 102 lines, each indexing a degree-101 subfield of the joint field. Each line contributes two independent directions. The original pair accounts for just two lines.

The orbit counts are elementary. The hard claim is that the construction makes **every** required character contribute exactly once, simultaneously. The [review](reviews/Referee_notes.md) identifies the comparison of the constructed points with the hypotheses of Gross–Zagier and the rank upper bound as issues for specialist checking. The first row generalizes to rank $r$ in degree $2r+1$ for every $r\ge1$. Whenever that degree is prime, there is no intermediate field from which to inherit a point.

### What follows more directly from earlier work?

OpenAI's [family 386](VERIFICATION.md#external-theorems-in-family-386) converts any proved infinite-level Selmer corank to a rank. A separate [Goldfeld result in family 006](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/CONTENTS.md) gives the familiar quadratic case. The rank gain over $\mathbf Q(\sqrt d)$ equals the rank of the quadratic twist by $d$ over $\mathbf Q$, by splitting the point space into the two eigenspaces of conjugation. Thus the zero and one gains each have density half in signed squarefree radicand order. That conclusion belongs to the external inputs.

Even the broad assertion that many ranks occur in one degree has a simpler route. Take $R\ge1$ and use $R$ consecutive quadratic extensions of the rationals. For the rank-zero curve $B$ above, one can aim for each of $0,\dots,R$ by choosing increments zero or one. This comparison uses the following facts.

1. At each fixed base keep the full $S_3$ action on $B[2]$ by excluding the one quadratic extension inside its division field. The initial image is checked below. Multiplicative reduction at 37 persists. At one place above 37, choosing a split quadratic algebra or the unramified quadratic field reverses the relative sign. In the first case the local product is $+1$ and in the second case the curve has split multiplicative reduction and sign $-1$. Fix all other bad and infinite types. Good places give sign one. [Quadratic parity](https://arxiv.org/pdf/0906.1815) and Sha finiteness give opposite parities of the rank gain.
2. [Smith II, Theorem 2.14 and Example 3.3](https://arxiv.org/pdf/2207.05143) give the minimum corank compatible with each parity for almost all twists with the fixed local data. Thus either increment can be selected at each step. Fix all but the final step. [Quadratic counting with local conditions](https://arxiv.org/pdf/1512.03035) gives at least a constant times $X$ final fields for each desired rank. Forgetting the base embedding costs a bounded factor.
3. All degree-$2^R$ fields admitting such a tower number $O_R(X)$ by induction. For each penultimate field $K$, [Lemke Oliver–Wang–Wood, Lemma 5.8](https://arxiv.org/pdf/2110.07712) with the class number bound gives $O_{R,\epsilon}(X D_K^{-3/2+\epsilon})$. Summing by dyadic intervals converges by the previous step of the induction.

This gives a positive lower share for each rank from zero through seven in degree 128 among quadratic towers. The proposed degree-30 result below uses a different family, packs several of these ranks into a smaller degree and controls the entire group. The prime-degree examples above avoid inheritance altogether.

## Main deduction, conditional on three drafts

Let $E:y^2+y=x^3-x$ and let $B$ be its quadratic twist by $-3$. Completing the square gives the model $B:y^2+y=x^3-9x-7$. Its [entry 333d1 in Cremona’s tables](https://github.com/JohnCremona/ecdata/blob/master/allcurves/allcurves.00000-09999#L1341) independently records rank zero and trivial rational torsion. Fix an integer $m\ge1$. Order the following fields $F$ by absolute discriminant, counting each isomorphism class once.

- $[F:\mathbf Q]=2m$ and the Galois group of its normal closure is solvable.
- $F$ has some subfield $K$ with $[F:K]=2$. This means that $K$ has degree $m$ over $\mathbf Q$.

For each odd divisor $d$ of $m$, **a positive lower proportion of this same family** has

$$
B(F)\simeq\mathbf Z^{(d-1)/2}.
$$

A positive lower proportion means the fraction stays above some positive constant for all sufficiently large discriminant cutoffs. This is a prediction about the entire Mordell–Weil group, including absence of torsion. Each row below uses a single denominator. Other ranks might occur.

| Degree of $F$ | $m$ | Odd divisors used | Exact ranks with positive lower proportions |
| ---: | ---: | --- | --- |
| 6 | 3 | 1, 3 | 0, 1 |
| 18 | 9 | 1, 3, 9 | 0, 1, 4 |
| 30 | 15 | 1, 3, 5, 15 | 0, 1, 2, 7 |
| 42 | 21 | 1, 3, 7, 21 | 0, 1, 3, 10 |
| 210 | 105 | 1, 3, 5, 7, 15, 21, 35, 105 | 0, 1, 2, 3, 7, 10, 17, 52 |

Consequently **any finite list of nonnegative ranks can occur with positive lower proportions in one degree**. For ranks $r_1,\ldots,r_t$ take $m$ to be the least common multiple of the odd numbers $2r_i+1$. The degree depends on the list and the individual lower bounds could be tiny.

This deduction combines [Primitive BSD, Theorem 10.1](text/bsd/Primitive_BSD.txt), [All Degrees, §1 and Theorem A](text/degrees/All_Degrees.txt) and [Solvable Count, Theorem B](text/degrees/Solvable_Count.txt). The [proof audit](AUDIT.md) traces the exact inputs, including where the construction uses stability at three. This proposed consequence still needs independent source review. No claim of novelty or formal verification is made.

**Later extension for degree 30.** Keep the four seed ranks and change the final quadratic step. The [follow-up, §4](reviews/prescribed/Prescribed.md#4-degree-30-and-two-extensions-of-the-synthesis) proposes a positive lower share with increment one over each fixed degree-15 prefix, via quadratic twists and Sha finiteness. Adding one gives $1,2,3,8$, so the union would have **six** ranks $0,1,2,3,7,8$. The equality of point groups used below applies only to the stable step. A [separate estimate](reviews/prescribed/Count.md) would extend the denominator to all solvable degree-30 fields. Neither improvement is assumed in the proof below.

### Proof

**1. Build the lower field with the exact rank.** Write $k=\mathbf Q(\sqrt{-3})$. For $d>1$, use Primitive BSD with $H=C_d$. It supplies infinitely many Galois fields $N/\mathbf Q$, successively linearly disjoint over $k$, with group $H\rtimes\langle c\rangle$, where $c$ acts by inversion. Take $L=N^{\langle c\rangle}$, of degree $d$ over $\mathbf Q$. The one-dimensional constituent in the complexified Mordell–Weil space of $B(N)$ is the sign character, which has no $c$-invariants. Each inverse pair of nontrivial characters of $H$ gives one two-dimensional constituent of multiplicity one and contributes one $c$-fixed line. Thus $B(L)$ has rank $(d-1)/2$. For $d=1$ use $N=k$, $L=\mathbf Q$ and the rank-zero assertion in the same proof.

**2. Keep the residual images needed for the next step.** A high-rank example with small Galois image could fail the hypotheses of All Degrees. Put $q=2m/d$ and let $T$ be the compositum over $k$ of the fields $k(E[\ell])$ for primes $\ell$ dividing $q$. Choose $N$ with $N\cap T=k$. This is possible because a finite extension has finitely many intermediate fields and two distinct members of the disjoint sequence cannot contain the same nontrivial subfield over $k$.

Over $k$ the curves $B$ and $E$ are isomorphic. For odd $\ell$, §10.1 of Primitive BSD gives full image over $\mathbf Q$, hence image containing $\mathrm{SL}_2(\mathbf F_\ell)$ over $k$. For $\ell=2$, the nonzero 2-torsion of $E$ is cut out by $4x^3-4x+1=0$. The polynomial has no root modulo three and has discriminant $592=16\cdot37$. Its splitting field has group $S_3$ with quadratic subfield $\mathbf Q(\sqrt{37})\ne k$. Thus the image over $k$ is still $S_3$. By disjointness these required images persist over $N$, hence also over its subfield $L$. Finally $j(B)=48^3/37$ is nonintegral at the places above 37.

**3. Rule out torsion.** There is no nonzero 2-torsion over $N$ by Step 2. For every odd prime $\ell$, equation (5) in Primitive BSD excludes $\ell$-torsion on $E$ over every finite abelian extension of $k$, including $N$. Indeed the invariant subspace is stable under the image over $k$ and would have to be the whole space, forcing that image to be abelian. Transport across the isomorphism over $k$ and restrict to $L$. This proves $B(L)\simeq\mathbf Z^{(d-1)/2}$.

**4. Add degree without adding points.** Apply the explicit curve conditions of All Degrees over the fixed base $L$ in relative degree $q$. They allow arbitrary initial rank. Order the cyclic prime steps with two last. For each step before the last, choose one stable extension disjoint from the division fields needed later. Infinitely many choices suffice, since only finitely many prime-degree extensions are inside a fixed finite Galois extension. For the final quadratic step the construction gives at least $c_0X$ extensions $F/L$ of absolute discriminant at most $X$ with $B(F)=B(L)$, for some $c_0>0$ and all sufficiently large $X$. The relative and absolute discriminant cutoffs differ by the fixed factor $D_L^q$. This step uses [Odd Step](text/degrees/OddStep.txt) when odd primes occur and the quadratic stability argument for the last step.

**5. Put all the ranks in the same count.** The normal closure of $L$ is solvable and every subsequent step is cyclic. Passing to the compositum of the conjugate extensions at each step preserves solvability. The last step supplies an index-two subfield. Forgetting the chosen embedding of $L$ costs at most $d$ markings per final field, so the numerator for each rank is still bounded below by a positive constant times $X$. Solvable Count, Theorem B with base $\mathbf Q$, lower degree $m$ and final degree two gives the matching $O_m(X)$ upper bound on the common denominator. Different ranks give disjoint sets.

### Where every point comes from

For every $\mathbf Q\subseteq J\subseteq F$, coordinates give $B(J)=B(J\cap L)$. The same character calculation in Step 1, now retaining just the characters trivial on the corresponding subgroup of $H$, gives

$$
\operatorname{rank}B(J)=\frac{[J\cap L:\mathbf Q]-1}{2}.
$$

Thus $L$ is the smallest subfield carrying the entire point group. For example in the degree-30 construction the rank-two fields get all their points from a quintic. The rank-seven fields require a degree-15 subfield. This identifies a difference that the final degree alone cannot see.

### Which parts survive weaker assumptions?

The proof gives the linear **lower counts** without the solvable-field upper bound. The upper bound is what turns them into proportions. The [alternative count](AUDIT.md) recovers the same denominator for all five displayed rows without the full general induction in Solvable Count. It still uses the elementary orbit and ramification estimates. For arbitrary $m$ this shorter argument gives proportions among solvable fields admitting a tower of prime-degree steps ending in a quadratic extension. When $m$ is odd and neither 5 nor 9 divides it, [Solvable Count, Corollary 8.1](text/degrees/Solvable_Count.txt) gives the proportions even among **all solvable fields of degree $2m$**. Degree 42 is one example. For $m=3^a$, all lower fields used in the proof admit a tower of cubic steps through subgroups of the dihedral group. The subsequent odd steps are cubic too. The upper bound in [Tower Fields §2](text/towers/Tower_Fields.txt) therefore gives the same conclusion within the family of $a$ cubic steps followed by a quadratic, independently of the new solvable count.

The argument does not require the project's proposed odd-prime distribution law, weak BSD over all number fields, or the general Sha finiteness theorem. It relies on the actual rank calculation in Primitive BSD and the point-preserving extensions in All Degrees. It says nothing about the rank over the final normal closure.

## What can change when every point stays fixed?

[Relative BSD, Theorem 8.1](text/bsd/Relative_BSD.txt) proposes an exact construction. Fix a prime $\ell\ge5$ unramified in the base number field, with full $\ell$-adic image and trivial initial $\ell$-primary Sha. For any finite abelian group $P$ killed by $\ell^n$, the draft gives infinitely many cyclic extensions of degree $\ell^n$ with the same points and with **the entire $\ell$-primary Sha equal to $P\oplus P$**. For example, with $n=1$ the pair of cyclic groups of order $\ell$ can be repeated any prescribed number of times without varying the curve or the degree. This is a claim about selected fields. [Graham](https://hexagonmath.org/pdf/2612.00109v2) and [Shaibat](https://hexagonmath.org/pdf/2612.03059v1) give related preprint results with different hypotheses and control over the groups. No claim of priority is made.

The following separate argument asks how often a large group occurs.

Take $d=m>1$ odd. Only a quadratic step remains. Over the fixed field $L$ the mod-two image is $S_3$ and there is a real place. [Quadratic Layers, Theorem 2.1](text/extensions/Quadratic_Layers.txt) gives a second route. The zero corank-increment event has limiting probability $1/2$, and on it all points are preserved outside a negligible set. The [tower calculation](TRANSFER.md) assigns this $L$ a positive limiting weight $\lambda_L$ in the original family. The lower proportion for the largest displayed rank at that degree is therefore at least $\lambda_L/2$.

The [external Sha theorem](VERIFICATION.md#external-theorems-in-family-386) gives finiteness at every field in this family. It gives no uniform bound on the size as the field varies. The proposed concentration estimate in Quadratic Layers puts

$$
\frac{\log_2\#\mathrm{Sha}(B/F)[2^\infty]}{\log\log X}
$$

within any fixed tolerance of $5/6$ outside a negligible subset of the zero-increment event at cutoff $D_F\le X$. Replacing the relative cutoff by $X/D_L^2$ does not affect this ratio. Thus one can require the 2-primary group to exceed any fixed size and retain the same lower bound for the frequency of unchanged points over $L$. The estimate concerns only the 2-primary part.

**Even the order of Sha can miss a difference.** For the curve of conductor 18097, [Selmer Law §7](text/selmer/Selmer_Law.txt#L1105-L1120) proposes three possible top groups of order $3^{30}$ with matching data in all proper subfields. The [later calculation](reviews/prescribed/ThreeDirections.md) identifies two candidate degree-27 fields by their triples of prime conductors. One would require 18 generators for the 3-primary group, the other 22 or 24. The predicted point group is unchanged in both. The calculation needs the arithmetic comparison with tame heights. It illustrates how to tell two cases apart without determining every elementary divisor.

## A different test in degree six

In a sextic formed by taking a quadratic extension of a cubic field, fixing one particular cubic field keeps a positive fraction of the family. In an $S_3$ Galois sextic, fixing the quadratic subfield discards almost every field in the family. The next sections explain how to tell these cases apart. They also isolate which probabilities change when the very same fields are ordered differently.

### One extension, three different gains

Let $M/\mathbf Q$ be Galois with group $S_3$, let $K$ be its quadratic field, and let $L$ be one of its three conjugate cubic subfields. Write $u$ for either Mordell–Weil rank $r$ or $p$-primary Selmer corank $s_p$. Then

$$
u(M)-u(\mathbf Q)
=\big(u(K)-u(\mathbf Q)\big)+2\big(u(L)-u(\mathbf Q)\big).
$$

The rational representation decomposes into trivial, sign and standard constituents. The rational points see the trivial part. The quadratic field adds the sign part. A reflection fixes one line in each standard constituent, so the cubic sees one dimension where the closure sees two. The same argument applies to the rationalized dual Selmer group by restriction and corestriction. See [Cubic Average §7](text/cubic/Cubic_Average.txt) and [Cubic Growth, Corollary 3.2](text/cubic/Cubic_Growth.txt).

Thus a gain of three in the closure may consist of one inherited direction and a two-dimensional contribution. A claim about the step above $K$ cannot answer what happened below it. The same issue appears in dihedral quartics, where the corresponding two-dimensional contribution lives above the biquadratic field in the normal closure [Quadratic Layers §2.2](text/extensions/Quadratic_Layers.txt).

Two qualifications matter. First,

$$
s_p(J)=r(J)+\operatorname{corank}_{\mathbf Z_p}\mathrm{Sha}(E/J)[p^\infty].
$$

By [family 386](VERIFICATION.md#external-theorems-in-family-386), Sha is finite for every number field $J$. The last term vanishes, so $\Delta r=\Delta s_p$ for every extension here. The finite-level dimension still satisfies

$$
\dim_{\mathbf F_p}\mathrm{Sel}_p(E/J)
=r(J)+\dim_{\mathbf F_p}E(J)[p]+\dim_{\mathbf F_p}\mathrm{Sha}(E/J)[p].
$$

Second, rank cannot see new torsion or division of old points. Equality of the entire point group requires those issues to be addressed too.

## Rank growth over all cubic fields

For **every fixed elliptic curve over $\mathbf Q$**, count all cubic fields up to isomorphism by absolute discriminant. The limiting frequency $P_E$ of an odd increase in rank satisfies

$$
\frac{11}{28}\le P_E\le\frac34.
$$

Thus the lower density of **any** increase is at least $11/28$. The upper bound applies only to odd increases. A cubic field has no proper intermediate field between it and $\mathbf Q$, so a new independent point cannot be inherited from such a field.

Here is the deduction in [Cubic Growth §2](text/cubic/Cubic_Growth.txt). The normal closure is a 3-extension of an abelian extension of $\mathbf Q$. Apply [Dokchitser–Dokchitser, Theorem 1.11](https://arxiv.org/pdf/0906.1815) at 3 over the cubic and over $\mathbf Q$, then use Sha finiteness. The ratio of global root numbers is $(-1)^{\Delta r}$. At good primes the relative sign is one. Let $\mu_p$ be the mean local relative sign at each bad prime, using cubic local masses.

The [cubic count with prescribed completions](https://arxiv.org/pdf/2107.12819) gives a totally real field with probability $1/4$ and a field with one complex pair with probability $3/4$. Their respective signs at infinity are $+1$ and $-1$. The local factors are independent in the limit, giving

$$
P_E=\frac12+\frac14\prod_{p\mid N_E}\mu_p.
$$

The completely split and unramified inert types always contribute $+1$, the latter by [Česnavičius, Corollary 4.6](https://www.imo.universite-paris-saclay.fr/~kestutis.cesnavicius/constant-quadratic.pdf). Their combined probability is $p^2/(2(p^2+p+1))$. Even if every other local type contributes $-1$, we get $\mu_p\ge -(p+1)/(p^2+p+1)\ge-3/7$. A negative product contains a negative factor and all factors have absolute value at most one. This gives the claimed bounds.

**What would settle the cubic distribution?** Let $q_X$ denote the current odd-gain share and $T_E(X)$ the share gaining at least two ranks. Replace each gain by its parity. This moves exactly $T_E(X)$ of the probability from ranks at least two to zero and one. Consequently the total variation distance to the Bernoulli law of parameter $q_X$ equals $T_E(X)$. Replacing $q_X$ by its limit changes that distance by at most $|q_X-P_E|$.

The [new cubic papers](RESULTS.md#how-often-do-cubic-fields-add-two-or-more-ranks) target both quantities. The refined local argument proposes a sharp lower endpoint of $6/13$ for $P_E$. The separate analytic argument under twist GRH would force a positive share of exact gains of one. Neither controls the whole tail. The height argument would reduce the tail to fields where even the smallest area squared of an independent pair, after projection away from rational points, exceeds $(\log X)^2/108$. The [primitive construction](text/distribution/Primitive_Growth.txt) can still supply infinitely many exceptions without contradicting a zero limiting frequency.

**One set of fields works for every twist of a fixed curve.** Require a complex cubic and, at every bad prime of the original curve, either completely split or unramified inert type. These two types preserve the relative sign for every twist. At an originally good prime a quadratic twist acquires good reduction over an abelian extension, so [Dokchitser–Dokchitser, Theorem 2](https://arxiv.org/pdf/0802.4027) gives relative sign one there too. The resulting set has density

$$
\frac34\prod_{p\mid N_E}\frac{p^2}{2(p^2+p+1)}>0.
$$

Every rational quadratic twist gains odd rank over every field in this set. This sufficient condition depends on the original curve. The calculation for $X_1(11)$ below also includes total ramification at 11.

## Why a fifty-fifty split fails

[Lemke Oliver and Thorne](https://arxiv.org/pdf/1810.04018#page=3) suggested that zero and one new independent points might each have limiting frequency $1/2$ among fields with symmetric normal closure. In degree three this prediction forces $P_E=1/2$, since there would be no positive share left for other gains. Their proven lower bounds are compatible with the calculation below. Non-Galois cubics have density one among all cubic fields in absolute discriminant order, so both populations give the same limiting parity frequencies.

For any semistable elliptic curve over $\mathbf Q$, every bad prime $p$ has multiplicative reduction. The [local sign rules](https://doi.org/10.1112/blms.12931) give the following table for the relative sign. Multiply each sign by the weight in the first row and divide the sum by $p^2+p+1$.

| Quantity | Split completely | Unramified 1 + 2 | Unramified cubic | Partially ramified | Totally ramified |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weight | $p^2/6$ | $p^2/2$ | $p^2/3$ | $p$ | $1$ |
| Split multiplicative | $+1$ | $-1$ | $+1$ | $-1$ | $+1$ |
| Nonsplit multiplicative | $+1$ | $-1$ | $+1$ | $+1$ | $+1$ |

In the split case each place above $p$ contributes $-1$ and one divides by the base sign $-1$. In the nonsplit case reduction becomes split exactly at the factors with even residue degree. Only the unramified quadratic factor has even residue degree. Thus the respective means are $(1-p)/(p^2+p+1)$ and $(1+p)/(p^2+p+1)$. Neither can vanish. The product formula above gives **$P_E\ne 1/2$ for every semistable curve**.

For $X_1(11)$ the only bad prime is 11 and it is split multiplicative. The odd-gain fraction is $1/2-10/(4\cdot133)=64/133$. The upper density for a gain of exactly one is therefore at most $64/133$, while the lower density for any positive gain is at least $64/133$. This distinction requires no assumption on the frequency of higher gains. The argument is a short consequence of the external results above, with no reliance on our stability or matrix conjectures.

## Which conclusions survive changing the discriminant?

There is a bijection between non-Galois cubic fields up to isomorphism and their $S_3$ normal closures up to isomorphism. Order these same objects by the cubic discriminant $D_L$ or the sextic discriminant $D_M$, using absolute values $D_J=|\operatorname{disc}(J)|$ for the two cutoffs. They obey

$$
D_L=D_K f^2,\qquad D_M=D_K D_L^2=D_K^3 f^4.
$$

Here $f$ is the positive integer measuring the square factor relative to the fundamental discriminant. The **signed** discriminant gives $K=\mathbf Q(\sqrt{\operatorname{disc}(L)})$. Absolute value alone loses the signature. For instance $x^3-x^2+10x+2$ and $x^3-x^2-10x+2$ have discriminants $-4360$ and $4360$. Both cubics are irreducible by the rational root test. Since $4360=4\cdot2\cdot5\cdot109$, both are fundamental discriminants, so the orders are maximal. The fields have the same absolute discriminant and different quadratic resolvents. The identity $D_M=D_KD_L^2$ follows from the permutation characters, as in [Cubic Points, equation (4)](text/cubic/Cubic_Points.txt).

**Deduction A.** Any fixed property of these objects has density zero in one ordering if and only if it has density zero in the other. The same equivalence holds for density one and for having a positive lower proportion. The actual percentages can differ.

Compare $D_L\le Y$ with $D_M\le Y^3$. Both populations have size asymptotic to a positive constant times $Y$. The first is contained in the second. In the reverse direction, let $h$ be the product of totally ramified primes outside a fixed finite set containing 2 and 3. The sextic population with $h>R$ has size

$$
O_\epsilon(Y R^{-1/3+\epsilon}).
$$

This follows from the tail bound after equation (2.6) of [Taniguchi–Thorne](https://arxiv.org/pdf/1208.2170), also used in [Cubic Average §7](text/cubic/Cubic_Average.txt). The omitted local factors take only finitely many values. On $h\le R$ the second cutoff implies $D_L\le C_R Y$ for a fixed constant $C_R$. Consequently for any property $A$,

$$
N_3(A,Y)\le N_6(A,Y^3)
\le N_3(A,C_RY)+O_\epsilon(YR^{-1/3+\epsilon}).
$$

First let $Y$ grow at fixed $R$, then let $R$ grow. To transfer a positive lower proportion backwards choose $R$ so the tail is less than half the available lower bound and rescale $Y$. Taking complements transfers density one.

### Two populations for the same curve

Suppose the curve has a rational 3-isogeny whose kernel character is neither trivial nor the mod-three cyclotomic character, and its base 3-Selmer group is zero. Under the constructions of [Cubic Growth, Theorems 3.1 and 4.2](text/cubic/Cubic_Growth.txt), these two disjoint events each have a **positive lower proportion among all $S_3$ sextics ordered by their own discriminants**.

| $s_3(K)$ | $s_3(L)$ | $s_3(M)$ | What else follows |
| ---: | ---: | ---: | --- |
| 0 | 0 | 0 | The entire 3-Selmer group vanishes over $M$ and $E(M)=E(\mathbf Q)$, after discarding finitely many exceptional resolvents from the construction. |
| 1 | 1 | 3 | The dual of the infinite-level 3-Selmer group over $M$ is free of rank one over $\mathbf Z_3[C_3]$. The corank gain above $K$ is two. |

The cubic construction starts with quadratic twists of 3-Selmer dimension zero or one. Its local conditions identify the invariants over the quadratic field and force the same dimension over the cubic by an injection and parity. In the zero case, a nonzero finite module for a 3-group in characteristic three would have fixed vectors. The vanishing therefore propagates to $M$. By [Cubic Points §3](text/cubic/Cubic_Points.txt), only finitely many quadratic resolvents can occur among the closures gaining torsion. There are only finitely many torsion points of degree at most six. Any new one generates a field whose normal closure is either $K$ or $M$, so that normal closure contains $K$. The one case uses Corollary 3.2 and the multiplicity calculation for $S_3$ above.

One can see the field count directly. The construction keeps $f$ bounded by a fixed product $B$ while supplying linearly many distinct $K$. Taking $D_K\le (X/B^4)^{1/3}$ supplies at least a constant times $X^{1/3}$ closures in each case. This is the scale of the whole Galois sextic family. The two classes need not exhaust it.

By Sha finiteness, the positive row gives actual ranks **$(1,1,3)$** over the quadratic field, cubic field and normal closure respectively. The point and corank assertions still depend on the draft's descent and counting arguments. The zero row works independently of the finiteness theorem.

### A percentage that does change

For $X_1(11)$ take $E:y^2+y=x^3-x^2$. Consider the event that $s_3(L)-s_3(\mathbf Q)$ is odd. By the representation identity this also means that $s_3(M)-s_3(K)$ is congruent to two modulo four. The parity input is [Dokchitser–Dokchitser, Theorem 1.11](https://arxiv.org/pdf/0906.1815), applied at 3 to the standard representation. No 2-isogeny is required for this calculation.

**Deduction B.** Combining [Cubic Growth §2.1](text/cubic/Cubic_Growth.txt) with the discriminant change in [Cubic Average §7](text/cubic/Cubic_Average.txt) gives the following comparison.

| Order on the same objects | Limiting probability of odd cubic rank gain |
| --- | ---: |
| Cubic discriminant | $64/133 \approx 48.1203\%$ |
| Sextic discriminant | $\frac12+\frac{11^{-4/3}-11^{-1}}{4(1+11^{-1}+11^{-4/3})}\approx 48.8948\%$ |

The difference comes from the relative weight of total ramification at 11. The unnormalized local masses are

| Local cubic type at $q=11$ | Relative sign | Cubic order | Sextic order |
| --- | ---: | ---: | ---: |
| Completely split | $+1$ | $1/6$ | $1/6$ |
| Unramified, degrees 1 and 2 | $-1$ | $1/2$ | $1/2$ |
| Unramified cubic field | $+1$ | $1/3$ | $1/3$ |
| Partially ramified | $-1$ | $q^{-1}$ | $q^{-1}$ |
| Totally ramified | $+1$ | $q^{-2}$ | $q^{-4/3}$ |

Include 2, 3 and 11 in the finite set **before** fixing $h$ outside it. This leaves the type at 11 free to vary. For fixed $h$ and local data, converting the sextic cutoff to a cubic cutoff multiplies the count at $q$ by $D_q(L)/D_q(M)^{1/3}$, where $D_q$ denotes the local discriminant power. After dropping the common factor $1-q^{-1}$, the original local factor is $1/(\#\operatorname{Aut}(L_q)D_q(L))$ by [Bhargava–Shankar–Wang, Theorem 2](https://arxiv.org/pdf/1512.03035). Cancellation leaves the cubic algebra automorphism weight and the inverse cube root of the regular discriminant. Tame inertia of orders two and three has regular discriminant exponent three and four. The tail bound allows summation over $h$, and the local factors at 2 and 3 cancel in the normalized probability.

For the untwisted curve the relative sign at 11 is negative precisely for an even number of places above it. The three unramified signed masses cancel. The mean infinite sign is $-1/2$ from the real-to-complex ratio $1:3$, independent of the finite data. Writing $z$ for the last entry of either mass column therefore gives

$$
\Pr(\text{odd})=\frac12+\frac{z-q^{-1}}{4(1+q^{-1}+z)}.
$$

The two percentages count odd **rank** gains in the cubic field. A gain of two, four or any other positive even number would increase the total frequency of growth. Since $X_1(11)$ has rational rank zero, the first percentage also gives a lower density of $64/133$ for cubic fields supporting infinitely many distinct $j$-invariants of elliptic curves with a point of order eleven. Indeed, positive rank supplies infinitely many noncuspidal points, and the map to the $j$-line has finite fibers.

### Requiring odd gain for every quadratic twist

The [Extension Parity calculation, §§5–6](text/degrees/Extension_Parity.txt) uses the same curve after replacing $y$ by $-y$. Requiring the sign to be negative for **every rational quadratic twist** removes an entire group of the fields counted above. At good primes the relative signs still cancel by [Dokchitser–Dokchitser, Theorem 2 on local root numbers](https://arxiv.org/pdf/0802.4027), since the twist acquires good reduction over an extension of degree at most two. At 11 a local linear factor and a quadratic field allow the twist to switch the sign. For three linear factors or one cubic field the relative sign is always positive. Thus we must have a complex cubic with type 111, unramified cubic or totally ramified at 11. The two signs in the excluded cases are attained by prescribing the local quadratic character.

Using the same weights gives a fraction

$$
\frac34\,\frac{1/2+z}{1+1/11+z}.
$$

This is $369/1064$ (34.68%) in cubic order and about 35.84% in sextic order. By cubic parity and Sha finiteness this counts odd rank gain for **every rational quadratic twist simultaneously**. It requires no exchange of a limit over twists with one over fields.

For example, take $L=\mathbf Q(\alpha)$ with $\alpha^3-\alpha-3=0$. The cubic has discriminant $-239$ and no root modulo 11. Thus $L$ has one complex pair and 11 is inert. This single field works for every rational quadratic twist of $X_1(11)$, regardless of the twist's starting rank.

**Could every twist gain rank in additional fields?** These percentages give lower bounds for that event. The reverse bound still depends on [Primitive Twists, Theorem A](text/degrees/Primitive_Twists.txt). With that input, [Extension Parity §8](text/degrees/Extension_Parity.txt) gives a positive proportion of point-preserving twists for each field in the complement, apart from a set of fields of density zero.

- When the relative sign varies, [Dokchitser–Dokchitser, Corollary 1.6](https://arxiv.org/pdf/0906.1815) makes the relative 2-primary parity vary with it. Thus some positive-measure local profile has even relative corank, whichever value it starts at.
- In the remaining complement the cubic is totally real with constant positive relative sign. The same paper’s Theorem 1.7 applies because the $j$-invariant is nonintegral. The relative 2-primary corank is even for every twist.

For closures disjoint from the 2-division field, Primitive Twists makes the 2-primary corank gain at most one for almost every twist in each profile. On an even profile it is therefore zero, and almost all such twists preserve the full point group. The disjointness exceptions have density zero by Extension Parity §6 and Deduction A. Thus at least $695/1064$ in cubic order and about $64.16\%$ in sextic order have a positive share of stable twists. Under this draft argument the frequency of universal positive rank gain therefore equals the frequency of universal odd rank gain.

## Why fixing a field sometimes works

For any one quadratic resolvent $K$, the number of cubic fields in that class below $Y$ is at most $O_{K,\epsilon}(Y^{1/2+\epsilon})$ by the support bound in [Dihedral Layers §2.2](text/extensions/Dihedral_Layers.txt). Every finite list of resolvents has limiting mass zero. Even if the fixed-resolvent argument were verified for **every** $K$, the sum of its exceptional sets could still cover a positive proportion of all cubics.

The same curve illustrates the danger. With resolvent $\mathbf Q(\sqrt5)$ the relative sign for $X_1(11)$ is always positive. The dihedral draft predicts no new points almost surely there. With resolvent $\mathbf Q(\sqrt{-3})$ the pure cubic calculation gives an odd share $2/13$ in field order, or $12/133$ if one samples cube-free radicands. Neither calculation predicts the all-cubic share computed above. What is missing is a bound on the exceptional fields **summed over the moving resolvents**.

Now reverse the direction of the tower. Take a cubic $K$ and then a quadratic extension $F/K$, counting sextic fields $F$ once by absolute discriminant. Here $K$ is a subfield of $F$, unlike the quadratic resolvent of a cubic. Large $D_K$ costs at least $D_K^2$ in the top discriminant. The [tower calculation](TRANSFER.md) shows that each fixed cubic $K$ has a positive limiting weight

$$
\lambda_K \ \propto\ \frac{c_2(K)}{D_K^2\,\#\operatorname{Aut}_{\mathbf Q}K},
$$

where $c_2(K)$ is the leading constant for quadratic extensions of $K$ in relative discriminant order. These weights sum to one after normalization. A finite set of bases captures all but an arbitrarily small share. This is exactly the condition missing in the resolvent argument.

### A single cubic field controls a positive share of new torsion

For fixed $E/k$ and bounded extension degree, [Integral Descent, Theorem 4.1](text/degrees/Integral_Descent.txt) detects the torsion in $E(F)/E(k)$ using the intersection of $F$ with a single finite Galois extension. With equal ranks, new points occur exactly when one of a finite list of obstruction fields is present. For primitive fields this gives only finitely many exceptions. For towers, any one obstruction can recur with positive probability.

**Deduction C.** Return to $X_1(11)$. Its nonzero 2-torsion is defined by $4x^3-4x^2+1=0$, obtained by putting $y=-1/2$. This cubic has no root modulo 3 and discriminant $-176$, so its splitting group is $S_3$. Let $K_*$ be the cubic generated by one root. The field discriminant differs from the polynomial discriminant. Putting $t=2x$ gives $t^3-2t^2+2$ of discriminant $-44$. It is Eisenstein at 2, so the extension there is totally and tamely ramified with discriminant exponent two. No other prime square divides 44. Thus $D_{K_*}=44$, and the non-Galois cubic has trivial automorphism group.

Only one cubic isomorphism class acquires a nonzero 2-torsion point. But among the sextics just described the limiting probability of acquiring one is **exactly $\lambda_{K_*}>0$**, conditional on the tower-counting inputs. With probability tending to one there is a unique cubic subfield. Any new point of order two generates a copy of $K_*$, and conversely every field containing that cubic has such a point. An exception of density zero when sampling cubic fields becomes a positive fraction when sampling towers.

There is a complementary prediction from [Quadratic Layers, Theorem 2.1](text/extensions/Quadratic_Layers.txt). For every other cubic $K$, the mod-two image stays $S_3$ since its index divides three and an index-three subgroup fixes a nonzero 2-torsion point. Every cubic has a real place. Conditional on $K\ne K_*$, the last-step rank gain should therefore be zero or one with equal limiting probability, and on the zero side all points should be preserved over $K$ outside a negligible set. The mixture gives a lower proportion $(1-\lambda_{K_*})/2$ for this last-step equality. It says nothing comparable about equality over $\mathbf Q$ without information on $E(K)$.

**Even at the exceptional base the parity is fair.** For any cubic $K$, [Dokchitser–Dokchitser, Corollary 1.6](https://arxiv.org/pdf/0906.1815) gives $(-1)^{s_2(F)}=w(E/F)$ for every quadratic $F/K$. Fix the local types at the bad primes and all but one real place. At the remaining real place the split algebra gives sign $+1$ and the complex field gives $-1$. Their weights are equal by [Bhargava–Shankar–Wang, Theorem 2](https://arxiv.org/pdf/1512.03035). Subtracting the fixed base corank preserves the fair parity split. Summing over bases, the joint probability of acquiring 2-torsion and having odd final-step rank gain tends to $\lambda_{K_*}/2$. The size of the gain over $K_*$ remains open here.

These sextics and the $S_3$ Galois sextics counted above have the same degree. The latter have count of order $X^{1/3}$ among a tower family of order $X$. Their weights cannot be exchanged.

The [joint fluctuation manuscript](reviews/cubic/Joint.md) studies how several curves behave in the same fields at a fixed quadratic resolvent. Even if the proposed joint limit and all its moment estimates hold there, the lack of uniformity across resolvents is precisely the obstacle above.

## How the new distribution papers change the picture

The earlier tower argument explains how a rare quadratic base can become common in degree four. [Quartic Mixture §7](text/distribution/Quartic_Mixture.txt) makes this concrete. For the $-3$ twist of ICARM curve 4239, the one base $\mathbf Q(\sqrt{-3})$ supplies at least 32 independent points to more than 4.2% of all quartics in lower density. The [calculation](RANK_DISTRIBUTION.md#thirty-two-inherited-points) uses a new check of the 32 witnesses and a separate estimate of the field weight.

In a cubic field the entire increase must come from the last step. [Cubic Stability](text/distribution/Cubic_Stability.txt) treats a positive-rank curve and proposes positive shares for both point equality and a gain of exactly one. [Primitive Growth](text/distribution/Primitive_Growth.txt) instead aims to produce many exceptions with gain at least two. These statements can hold together even if the exceptions have density zero.

The distinction is the basis for [Rank Distribution §§3–5](text/distribution/Rank_Distribution.txt). Subject to the stated field counts, the remaining question is whether the last step adds two or more independent points on a set of positive upper density. The [comparison](RANK_DISTRIBUTION.md#the-remaining-question) gives both directions of this reduction. The parity argument already yields odd-gain shares of $64/133$ in degree three and $105572/211081$ in degree five for $X_1(11)$. These are different populations, unlike the two orderings of the same cubic fields above.

The [Lean quartic theorem](QUARTIC.md) gives a direct test of that distinction. In infinitely many quartics the curve $y^2=x^3-x$ acquires at least two independent points with no quadratic subfield available. This proves such exceptions occur infinitely often. It leaves their frequency open. The mixture argument gives a frequency for a different curve and a different source of points.

## What the project can and cannot generalize

**The earlier BSD constructions isolate where the rank originates.** In [Relative BSD §17](text/bsd/Relative_BSD.txt) the construction puts all new points into a multiquadratic field and forces the other Artin factors to have order zero. In [Primitive BSD, Theorem 1.1](text/bsd/Primitive_BSD.txt), selected nonlinear factors instead contribute simple zeros, one rank per constituent in a prime-degree field with no proper intermediate field. Neither of these two existence theorems gives a frequency among all fields of a given degree. The rational rank theorem supplies both inputs identified in Relative BSD §18, central nonvanishing for the auxiliary twists in (41) and the identification of inherited positive orders. The proposed construction then gives growth of at least $2b$ for a multiquadratic part of degree $2^b$ and rank equality throughout the subfields. The prime-degree construction starts from analytic rank zero or one and does not need a general rational rank theorem there. Its §6 also treats a proportion within a restricted family defined by the allowed ramification.

**Stable points can coexist with growing Sha.** For the conductor-18097 example, the restricted cyclic cubic law assigns positive relative probability to each prescribed group $(\mathbf Z/3^k)^6$. In the full conductor family the proposed Gaussian law for the logarithm to base three of the 3-primary order has center $(5/12)\log\log X$ and normalization $\sqrt{(\log\log X)/2}$. Each fixed finite target then has limiting mass zero even while the points typically stay fixed. Unlike the two discriminant orderings above, extending the allowed ramification changes the population in a way that can destroy positive proportions. See [Selmer Law §8](text/selmer/Selmer_Law.txt) and [Selmer Dichotomy, Corollary 3.4 and Theorems 4.1 and 7.1](text/selmer/Selmer_Dichotomy.txt).

**The nonabelian argument must account for lift counts.** Uniformly sampling a quotient discards information about how many full extensions lie over it. The [new dossier](text/extensions/Nonabelian_Dossier.txt) instead tries to retain the lifting constraints inside the sampling argument. Its field count treats every fixed class-two group of odd prime exponent. With full residual image, Part II predicts stable points and corank over the maximal abelian subfield $F^{[G,G]}$ for every such group. Part I adds a weighted matching condition to pass to all of $F$. Failure of that condition at order $p^7$ obstructs the proof. It does not imply new rational points.

**A universal prediction of unchanged points fails for a structural reason.** If even one lower field of positive weight has a new point, every tower over it inherits that point. In the [quadratic and cubic tower construction](text/towers/Tower_Fields.txt), the first $r-1$ steps can already supply $r-1$ independent points before the last step varies. Counting the top fields gives positive lower proportion for that gain. No improvement to a last-step stability theorem can make those inherited points disappear.

For all cubic fields of absolute discriminant at most $X$, the exact frequency of any rank gain equals the odd-gain percentage in the limit precisely if positive even gains occur in $o(X)$ fields. The stronger claim that gains of two or more occur in $o(X)$ fields would also give the exact frequencies of gains zero and one. Either estimate must account for varying resolvents. Deduction A transfers such a negligible exceptional set between the two orderings while the percentages can differ. For towers, determine the behavior over the finitely many lower fields carrying most of the weight, including exceptional bases such as $K_*$. The same fixed-field calculation can be inadequate for the first problem and decisive for the second.

---

[Proof audit](AUDIT.md) · [Proof of the tower comparison](TRANSFER.md) · [Results and hypotheses](RESULTS.md) · [Formal verification](VERIFICATION.md) · [Inventory](INVENTORY.md)

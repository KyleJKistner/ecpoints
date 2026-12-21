# Two points that cannot come from a smaller field

On $E:Y^2=X^3-X$, take a root $x$ of

$$
9x^4-22x^3+15x^2-2x+1=0.
$$

Put $h=(3x^2-3x+1)/2$. Two points over $K=\mathbf Q(x)$ are $P=(x,h)$ and $Q=(x-1,h-1)$. Substitution checks that they lie on the curve. Could any nontrivial integer combination be an old point?

**Lean proves that the answer is no.** In fact, even a rational first coordinate or the identity forces both coefficients to vanish. This remains true after multiplying a combination by any nonzero integer, so torsion cannot account for either direction. The field has degree four and no intermediate field strictly between it and $\mathbf Q$.

| Claim | Evidence |
| --- | --- |
| The two points are independent modulo old points and torsion | [Explicit example](formalization/distribution/ECPoints/QuarticExample.lean) and [injection of the old group times two copies of the integers](formalization/distribution/ECPoints/QuarticRank.lean) |
| A whole congruence family gives primitive quartics and a rank increase of at least two | [Lean theorem for every line](formalization/distribution/ECPoints/QuarticPrimitive.lean) and [build instructions](formalization/distribution/README.md) |
| Infinitely many distinct fields occur up to $\mathbf Q$-isomorphism | [Lean infinitude theorem](formalization/distribution/ECPoints/QuarticInfinite.lean) |
| Infinitely many such fields can have successively linearly disjoint $S_4$ normal closures | Written deduction below, with [exact arithmetic checks](checks/test_quartic_family.py). This part is outside the Lean rank theorem. |
| How many such fields occur up to discriminant $X$ for general $E$ | A separate [counting proposal](reviews/prescribed/Primitive.md) and [review](reviews/prescribed/PrimitiveReview.md) |

## What Lean checks

The example comes from the relation $y=x-1$ between **two first coordinates**. In the [general construction](formalization/distribution/ECPoints/QuarticFamily.lean) replace it by $vy=ux-w$, where $u,v,w$ are arbitrary integers congruent to $1$ modulo $715=5\cdot11\cdot13$. The two points lie on a common line of slope one on the elliptic curve. The three primes have different jobs.

1. **13 fixes the degree.** The [monic quartic](formalization/distribution/ECPoints/QuarticLines.lean) stays irreducible modulo 13.
2. **11 excludes a quadratic subfield.** There is [exactly one embedding](formalization/distribution/ECPoints/QuarticLineLocal.lean) into the 11-adic numbers. A quadratic intermediate field would give a nontrivial automorphism of the top quadratic extension and hence a second embedding.
3. **5 detects independence.** Two embeddings into the 5-adic numbers give [incompatible square classes](formalization/distribution/ECPoints/QuarticLineTests.lean) for $x+1$, $y$ and $1-x-y$. None can be a rational number times a square in the field. These tests rule out the three nonzero parity patterns for the coefficients of a relation. When both coefficients are even, [the doubling formulas](formalization/distribution/ECPoints/QuarticDescent.lean) and the absence of a quadratic subfield allow us to halve them. [Descent](formalization/distribution/ECPoints/QuarticGroup.lean) finishes the proof.

The curve group here is mathlib's group of nonsingular points. No assumption about BSD, Sha, rank parity or field frequencies enters. The geometry is related to [Mestre's symmetric plane quartics](https://arxiv.org/pdf/1002.4751#page=1). The [geometric comparison](reviews/prescribed/Primitive.md) explains the specialization.

See the [detailed descent](reviews/prescribed/QuarticDescent.md) for the local residues and the proof of the Galois action. It denotes the original quartic by $G$ and the monic polynomial by $H$. Below we use $F_t$ and $G_t$ for their respective specializations.

## Why infinitely many fields occur

**Infinitude is machine-checked.** Set $u=v=1+715a$ and $w=1$. Given any finite extension $F/\mathbf Q$, [the avoidance theorem](formalization/distribution/ECPoints/QuarticAvoid.lean) finds a quartic in this family that cannot embed into $F$. The proof chooses a prime at which $F$ embeds into the local field and the new quartic cannot. Taking $F$ to contain the normal closures of any finite list rules out exhaustion by that list. [The Lean statement](formalization/distribution/ECPoints/QuarticInfinite.lean) identifies two parameters exactly when their fields are isomorphic over $\mathbf Q$. The [descent companion](reviews/prescribed/QuarticDescent.md#infinitely-many-isomorphism-classes-checked-in-lean) gives the details.

**Disjointness is a stronger, written result.** We use a different pencil for this deduction.

Counting parameters can overcount fields. Scaling $u,v,w$ by the same integer congruent to $1$ modulo $715$ leaves the line unchanged. The following argument selects fields by ramification instead.

Set $u=v=1$ and $w=t=1+715c$ with $c\in\mathbf Z$. The equation becomes

$$
F_t(X)=(3X^2-3tX+t^2+t-1)^2-4(X^3-X)=0.
$$

The generator in the uniform Lean proof is $\theta=9x$. Its monic polynomial satisfies $G_t(9X)=9^3F_t(X)$, so $\operatorname{disc}(G_t)=9^6\operatorname{disc}(F_t)$.

**The normal closure group is $S_4$.** Lean proves [the full symmetric action](formalization/distribution/ECPoints/QuarticGalois.lean) for every line in the family. There is also a short check for this subfamily. At 13 the polynomial is irreducible. At 11 it has exactly one simple linear factor and an irreducible cubic. Both reductions are squarefree, and these factorizations hold for every allowed $t$ because $t\equiv1$ at both primes. By [Dedekind's cycle theorem](https://kconrad.math.uconn.edu/blurbs/gradnumthy/galois-Q-factor-mod-p.pdf#page=1) applied to $G_t$, the group contains a four-cycle and a three-cycle. Its order is divisible by 12. The only subgroup of index two in $S_4$ is $A_4$, which contains no four-cycle.

**A fresh prime can be made to ramify in the sign subfield.** Direct computation gives $\operatorname{disc}(F_t)=256D(t)$ with

$$
D(t)=27t^{10}-459t^8+1836t^6-4608t^4+6912t^2-2816.
$$

The [test](checks/test_quartic_family.py) verifies the identity by evaluating the Sylvester determinant at 29 integers. Its degree is at most 28. It also checks $\gcd(D,D')=1$ modulo 5, with the leading coefficient of $D$ nonzero there. Thus $D$ is squarefree over $\mathbf Q$, as is $f(c)=D(1+715c)$. The latter conclusion is over $\mathbf Q$ because the substitution collapses modulo 5.

The [Lean prime-divisor lemma](formalization/distribution/ECPoints/PrimeValue.lean) proves the general existence of a prime outside a prescribed finite set with a simple root after clearing denominators. Here is the elementary argument for our polynomial.

Let $M/\mathbf Q$ be any finite Galois extension, for example the compositum of the normal closures previously selected. Set $A=f(0)=892$. Let $m$ be the product of the primes ramifying in $M$ and those dividing $2\cdot3\cdot715\cdot A$, the leading coefficient of $f$ or its discriminant. The polynomial $f(Amn)/A$ has integer coefficients, is nonconstant and is $1$ modulo $m$. Choose $n$ making its absolute value exceed one. Any prime divisor $p$ is outside the excluded set. Then $c_0=Amn$ is a simple root of $f$ modulo $p$. At least one of $c_0,c_0+p$ gives $v_p(f(c))=1$ by expansion modulo $p^2$.

The square root of the polynomial discriminant transforms by the sign of the permutation of roots. Hence the sign subfield is $\mathbf Q(\sqrt{f(c)})$. It ramifies at this odd prime $p$, so it cannot lie in $M$. Every proper normal subgroup of $S_4$ is contained in $A_4$. A nontrivial intersection of the new normal closure with $M$ would therefore contain the sign subfield. The intersection is trivial. Since both extensions are Galois, they are linearly disjoint.

Repeating this choice yields infinitely many nonisomorphic primitive quartics with the checked rank gain. The proof makes no estimate for their density or their exact ranks. A [two-prime counting argument](reviews/prescribed/QuarticDescent.md#quantitative-consequences-on-paper) proposes a lower bound of order $X^{1/6}/(\log X)^2$ by absolute discriminant. A [separate proposal, §10](reviews/prescribed/Primitive.md#10-a-direct-count-for-the-formalized-quartic-family) uses a uniform Mordell bound and an estimate for the field discriminant to seek a lower count of order $X^{1/4}$. The argument above needs neither input. For a small check, $t=1$ gives $D(1)=4\cdot223$, while $D(716)$ is divisible by 193 exactly once.

## What happens on combining them?

For $m$ selected fields with successively disjoint normal closures as above, the degree of their compositum is $4^m$ and the rank gain is at least $2m$. Indeed, in a relation modulo rational points, group the terms as $R_i$ from the $i$th field. Each automorphism of its normal closure can act while fixing the other closures. Subtracting the transformed relation shows that $R_i$ is rational. The checked independence then kills both coefficients for each $i$.

This last argument preserves the independent points already constructed. It leaves open whether the compositum contributes any further independent directions. The [degree-101 draft](SYNTHESIS.md#one-equation-and-two-very-different-outcomes) makes a stronger, separate claim about the extra directions for a different curve.

# Why the local tests imply two new directions

The [quartic overview](../../QUARTIC.md) gives the example and a separate argument for infinitely many fields. This companion derives the finite tests and the descent for the whole congruence family. See the [Lean build guide](../../formalization/distribution/README.md) for machine-checked statements.

**Checked result.** Let $u,v,w$ be any integers all congruent to $1$ modulo $715=5\cdot11\cdot13$. Set
$$
 A=u^2+uv+v^2,\qquad B=v^2-uv-vw-2uw,\qquad C=w^2+vw-v^2.
$$
Let $x$ be a root of the quartic
$$
 G(X)=(AX^2+BX+C)^2-4v^4(X^3-X),
 \qquad y=(ux-w)/v,\qquad
 b=(x^2+xy+y^2+x-y-1)/2 .
$$
Over $K=\mathbf Q(x)$ put
$$
 E:Y^2=X^3-X,\qquad P=(x,b),\qquad Q=(y,b+y-x).
$$
Then $[K:\mathbf Q]=4$, the Galois group of the normal closure in its action on the four embeddings is $S_4$, and
$$
 E(\mathbf Q)\times\mathbf Z^2\hookrightarrow E(K),\qquad
 (R,i,j)\longmapsto R+iP+jQ .
$$
In particular the Mordell–Weil rank increases by at least two. This is an **individual-field** assertion for every allowed triple. There is no dependence on the sign, BSD, Sha, uniformity or the asymptotic number of fields.

[QuarticFamily.lean](../../formalization/distribution/ECPoints/QuarticFamily.lean) proves the degree and rank inequality and [QuarticGalois.lean](../../formalization/distribution/ECPoints/QuarticGalois.lean) proves bijectivity of the natural Galois action onto the permutations of the roots. The parameterization in Lean is $u=1+715a$, $v=1+715b'$, $w=1+715c$ with $a,b',c\in\mathbf Z$. To avoid an integral leading-coefficient assumption Lean uses the monic polynomial $H(T)=A^6G(T/A^2)$ and takes $\theta=A^2 x$. Its coefficients are specified in [QuarticLines.lean](../../formalization/distribution/ECPoints/QuarticLines.lean).

The simplest case $u=v=w=1$ has
$$
 G(X)=9X^4-22X^3+15X^2-2X+1,\qquad y=x-1,\qquad b=(3x^2-3x+1)/2.
$$
The single-field proof in [QuarticExample.lean](../../formalization/distribution/ECPoints/QuarticExample.lean) and [QuarticRank.lean](../../formalization/distribution/ECPoints/QuarticRank.lean) instead uses $\theta_0=1/x$. Like the family proof it checks that even a nonzero multiple of a nontrivial combination cannot have rational abscissa or be the identity. Both versions use the actual additive group of nonsingular points in mathlib.

## Why these fields are primitive

Modulo $13$ the monic polynomial is $T^4+4T^3+5T^2-6T+1$. No element is a root. To exclude a quadratic factor, write two monic quadratic factors with coefficients $(a,b)$ and $(c,d)$. The top two equations determine $c,d$ from $a,b$. None of the $13^2$ possibilities works in the remaining two equations. This is a finite kernel computation. Gauss's lemma gives irreducibility over $\mathbf Q$.

The reductions at the other primes are
$$
 \begin{array}{c|l}
 11 &(T-4)(T^3+4T^2-3T+2)\\
 5 &(T-2)(T+2)(T^2-2T-1).
 \end{array}
$$
Every root of $H$ in either local field is integral. Hensel uniqueness gives exactly one $\mathbf Q_{11}$ embedding and two $\mathbf Q_5$ embeddings. A quadratic subfield would make $K$ quadratic over it and provide a nonidentity automorphism of $K$, contradicting uniqueness of the first embedding. In particular $z\in K$, $z^2\in\mathbf Q$ implies $z\in\mathbf Q$.

There is a short group proof that avoids a table of transitive groups. The only root in $K$ is $\theta$, since another would give a second embedding into $\mathbf Q_{11}$. Remove its linear factor. The remaining separable cubic has no root in $K$ and is irreducible. Its root field has relative degree three and embeds into $\mathbf Q_5$ over the embedding sending $\theta$ to the first local root, by sending the new root to the second one. If this field were already the splitting field, all four roots would lie in $\mathbf Q_5$. Thus the splitting field has degree at least $4\cdot3\cdot2=24$. Its faithful action on four roots is the full symmetric group. [QuarticSymmetric.lean](../../formalization/distribution/ECPoints/QuarticSymmetric.lean) proves this criterion for general quartics.

## Why the points are independent

The quartic comes from the slope-one case of [the plane construction in §2](Primitive.md). Direct expansion gives $2v^2b=Ax^2+Bx+C$ and $b^2=x^3-x$. Subtracting the two curve equations gives the second point. The two abscissas are distinct by reduction modulo five. The line joining the points has slope one, so $x(P+Q)=1-x-y$.

Test whether an element has the form $r z^2$ with $r\in\mathbf Q$ and $z\in K$, including zero. The product of its two images in $\mathbf Q_5$ must be a square. For $x+1$, $y$, and $1-x-y$ we get the following contradictions.

| Element | Integral multiple used | Values for $\theta=2,3\bmod 5$ | Product mod 5 |
|---|---|---|---:|
| $x+1$ | $\theta+A^2$ | $1,2$ | 2 |
| $y$ | $u\theta-wA^2$ | $3,4$ | 2 |
| $1-x-y$ | $(v+w)A^2-(u+v)\theta$ | $4,2$ | 3 |

A rational multiple preserves the required form. The only nonzero squares modulo five are $1,4$. [QuarticLineTests.lean](../../formalization/distribution/ECPoints/QuarticLineTests.lean) checks these obstructions.

For $e=0,-1$ the test “identity or $X-e$ a rational multiple of a square” passes on rational points and on doubles and is closed under addition. In the distinct-abscissa case with points $(X,Y),(U,V)$ the key identity is
$$
 (X-e)(U-e)(X(P_1+P_2)-e)
 =\left(\frac{(U-e)Y-(X-e)V}{X-U}\right)^2.
$$
If $X=e$ the first two factors cannot be divided out. Instead use $X(P_1+P_2)-e=(3e^2-1)/(U-e)$. The vertical and tangent cases are checked in [QuarticGroup.lean](../../formalization/distribution/ECPoints/QuarticGroup.lean).

If $2R$ has rational abscissa then $R$ has rational abscissa. For $R=(X,Y)$, $Y\ne0$, the three numbers
$$
 a'=(X^2+1)/(2Y),\quad b'=(X^2-2X-1)/(2Y),\quad c'=(X^2+2X-1)/(2Y)
$$
square to $X(2R),X(2R)-1,X(2R)+1$. Thus all three are rational and $X=(c'-b')/(2a'-b'-c')$ with denominator $2/Y$. The zero-ordinate case has $X=0,1,-1$. See [QuarticDescent.lean](../../formalization/distribution/ECPoints/QuarticDescent.lean).

Now a combination with rational abscissa or equal to the identity passes both tests. Subtract its even part, which also passes. The three nonzero parity patterns leave $P,Q,P+Q$, respectively, each failing at least one test. Both coefficients must be even. Halve and repeat, descending on $|i|+|j|$. Only $i=j=0$ survives. The base-change map is injective, so adjoining these points gives the asserted injection. The Lean proof uses cardinal module rank over $\mathbf Z$ and therefore needs no finite-generation hypothesis for the inequality itself.

## Scope and relation to earlier work

The curve and the descent mechanism draw on [Mestre's symmetric quartics](https://arxiv.org/abs/1002.4751) and elementary full-2-torsion descent. The field-construction motivation comes from [Primitive Growth](../../text/distribution/Primitive_Growth.txt) and [Forced Tail, §§1–5](../../papers/rank-distribution/Forced_Tail.pdf). The proposed contribution here is a uniform congruence certificate for an explicitly specified two-parameter projective family, together with an executable formal proof. There is no priority claim for this curve model, the general descent method, or the mere existence of two new ranks. The manuscript's other rank-distribution statements do not follow from this result.

## Infinitely many isomorphism classes, checked in Lean

One pencil already suffices. Take $u=v=1+715a$, $w=1$. Let $F/\mathbf Q$ be any finite extension. There is a prime $p\nmid 715\cdot 4\cdot27$ and an embedding $F\hookrightarrow\mathbf Q_p$. Here is the elementary argument formalized in [PrimeValue.lean](../../formalization/distribution/ECPoints/PrimeValue.lean) and [LocalEmbedding.lean](../../formalization/distribution/ECPoints/LocalEmbedding.lean).

Choose a primitive element, clear denominators of its minimal polynomial to obtain $f\in\mathbf Z[T]$, and clear a Bézout identity for $f,f'$ to get a nonzero integer $m$ in their ideal. Multiply $m$ by the primes to avoid. Choose $s$ with $f(s)\ne0$. As $k$ varies, the integer
$$
 f(s+3m f(s)k)/f(s)=1+3m k t_k
$$
is nonconstant, by divisibility of differences of polynomial values. Choose a value different from one. It cannot be minus one or zero modulo three. A prime divisor $p$ avoids $m$ and gives a simple root modulo $p$. Hensel lifting and the power basis give the embedding.

Choose $a$ with $v=1+715a$ divisible by $p$ exactly once, adjusting $a$ by $p$ if needed. Put $z=9vx$. Its monic equation is
$$
 (z^2-9z+27(1+v-v^2))^2=4v(z^3-81v^2z).
$$
If $K$ embedded into $\mathbf Q_p$, its image of $z$ would be integral. Reduction shows that the quantity being squared is divisible by $p$ and that $z$ is a unit, since $p\nmid 27$. The right side has valuation one, a contradiction. Thus $K$ does not embed in $F$.

[QuarticAvoid.lean](../../formalization/distribution/ECPoints/QuarticAvoid.lean), theorem `fresh`, combines this exclusion with all three conclusions about the degree, rank and Galois group. [QuarticInfinite.lean](../../formalization/distribution/ECPoints/QuarticInfinite.lean), theorem `infinitely_many`, defines equivalence of parameters by existence of a $\mathbf Q$-algebra isomorphism between their fields. If there were finitely many classes, choose one representative per class and take $F$ to be the splitting field of the product of their polynomials. Every field would embed into $F$, a contradiction. In particular no uniform Mordell bound is used for infinitude.

## Quantitative consequences on paper

Let $N(X)$ count isomorphism classes arising from the congruence family with $|\operatorname{Disc}K|\le X$. The following estimates use additional geometric or asymptotic arguments. They lie outside the Lean proof.

**An elementary specialization with two marked primes.** Use $u=v=p$, $w$ variable with $p,w\equiv1\bmod715$. The monic equation for $z=9p x$ becomes
$$
 (z^2-9wz+27(w^2+wp-p^2))^2=4p(z^3-81p^2z).
$$
Its discriminant is
$$
 2^8\,3^{12}p^{12}D(w/p),\quad
 D(t)=27t^{10}-459t^8+1836t^6-4608t^4+6912t^2-2816.
$$
This follows by scaling $X$ by $9p$ in $G(X)/p^4$ and making the polynomial monic. The discriminant of the equation is an upper bound in absolute value for the field discriminant.

Choose $p,q$ distinct primes of size $[H,2H]$. Require $p\equiv1\bmod715$ and $q$ split completely in the splitting field of $D$. The polynomial is squarefree by the Euclidean algorithm. At $q$ choose any simple root modulo $q$ and impose $w/p$ congruent to that root modulo $q$, staying away from its unique lift modulo $q^2$. In addition require $w\equiv1\bmod715$ and $p\nmid w$. Three successive candidates after the first two congruences suffice, since each of the last two exclusions removes at most one. Choose positive $w\ll H$. At $q$ the equation discriminant has valuation one, hence so does the field discriminant by the square-index formula. At $p$ the same unit argument as above works in **every unramified local extension**, since the reduced constant becomes $27w^2\ne0$. Thus $p$ ramifies too.

There are $\gg H^2/(\log H)^2$ such ordered pairs by the ordinary prime number theorem in progressions and Chebotarev for a fixed field. All resulting fields have discriminant $O(H^{12})$. Each realizes boundedly many pairs of primes at least $H$, since both must divide its discriminant. No Hilbert exceptional set or rank specialization theorem is needed. Consequently
$$
 N(X)\gg X^{1/6}/(\log X)^2.
$$

**All the lines.** With a uniform bound on points on this fixed plane quartic over quartic fields one obtains
$$
 N(X)\gg X^{1/4}.
$$
For this stronger assertion, the exact external input is [Sernau, `mordell_uniform`](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Mordell.lean), for genus three and field degree four. See the interpretation and limits of the [independent checker report](https://math.mit.edu/~drew/abc-lean/). We did not build that external project. The remaining deduction can be made directly as follows.

There are $\gg H^3$ primitive triples in the box of side $H$ in the required congruence classes, by elementary Möbius inversion with positive product $\prod_{\ell\nmid715}(1-\ell^{-3})$. Restrict to positive entries so that no two triples give the same line. The quartic in the two abscissas is smooth by [the slope test](Primitive.md#2-a-lower-genus-curve-with-two-maps-to-the-prescribed-e), whose expression here is $1-18-27=-44$. Each geometric point in a degree-four intersection determines its line. Two distinct rational lines meet at a rational point. Thus the uniform point bound over a representative field gives a uniform bound on line multiplicities.

For clarity, bounding the discriminant directly from the very large coefficients of $H(T)$ would give a poor power. Instead take a reduced integral basis $U,V$ of the rank-two lattice in $\mathbf Z^3$ cut out by the primitive line. The product of their lengths is $O(H)$ by planar reduction and the covolume formula. Restrict the homogeneous quartic to $sU+tV$. Its binary discriminant has degree twelve separately in the coordinates of $U$ and of $V$, by the change-of-variables law, hence is $O(H^{12})$. Outside a fixed set of primes the smooth reduction contains no line, and the reduced basis vectors stay independent because the lattice is saturated. For $\ell>3$ a nonzero binary quartic has some nonzero value on $\mathbf P^1(\mathbf F_\ell)$. Choose it as the leading direction over $\mathbf Z_\ell$. This yields a polynomial of unit leading coefficient with the same discriminant valuation and gives a local order. The field discriminant divides its discriminant locally. At the remaining fixed primes use finiteness of the possibilities for a degree-four étale algebra over a fixed local field. This gives the asserted global bound, and $H\asymp X^{1/12}$ with small constant proves the claim. Neither lower count implies positive density among quartic fields.

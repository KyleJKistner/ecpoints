# A transfer principle for the last step of a tower

This argument combines the field count in [Tower Fields §§2 and 6](text/towers/Tower_Fields.txt), the special case of [Quadratic Layers §2.2](text/extensions/Quadratic_Layers.txt) and the distinction between bounded and unbounded statistics in [Uniform Moments §1](text/towers/Uniform_Moments.txt). It is a proposed consequence of the indicated inputs. No formal verification or novelty claim is attached to it.

## The measure on lower fields

Fix a number field $k$, a degree $d$, and a nonempty collection $\mathcal K$ of degree-$d$ fields over $k$, taken up to $k$-isomorphism. Suppose at most $O(B^\beta)$ of them have absolute discriminant $D_K\le B$, for a fixed $\beta<3/2$. The tower families have $\beta=1$. For all solvable degree-$d$ bases [Solvable Count, Theorem A and §6](text/degrees/Solvable_Count.txt) supplies an exponent strictly below $3/2$. Fix $e=2$ or $3$. Count $F/k$ once up to $k$-isomorphism if $D_F\le X$ and $F$ admits an embedding of some $K\in\mathcal K$ with $[F:K]=e$. The embedding is forgotten.

For a fixed $K$, let $c_e(K)>0$ be the coefficient of $Y$ in the asymptotic count of degree-$e$ extensions of $K$ by relative discriminant norm at most $Y$, counted once up to $K$-isomorphism. In [Bhargava–Shankar–Wang, Theorem 2](https://arxiv.org/pdf/1512.03035) one must undo the automorphism weighting for quadratic extensions. Non-Galois cubic fields have trivial relative automorphism group and cyclic cubics have lower order.

Set

$$
a_K=\frac{c_e(K)}{D_K^e\cdot\#\operatorname{Aut}_k(K)},\qquad
A=\sum_{K\in\mathcal K}a_K,\qquad \lambda_K=a_K/A.
$$

**Claim.** Assuming the two counting lemmas below, the number of final fields is $AX+o(X)$ with $0<A<\infty$. Outside a subset of size $o(X)$, $F$ has a unique maximal proper intermediate field $K$ of the indicated kind. For $d=1$ this means $k$ itself. The distribution of its isomorphism class converges in total variation to $(\lambda_K)$. The exceptional event can be counted as an additional outcome of limiting weight zero.

### Step 1. Bound the cost of ignoring large bases

By the discriminant formula the relative cutoff over $K$ is $X/D_K^e$. Lemma 2.1 of Tower Fields bounds the contribution, even with a chosen base, by

$$
O_\epsilon(XD_K^{-3/2+\epsilon})\quad(e=2),\qquad
O_\epsilon(XD_K^{-5/3+\epsilon})\quad(e=3).
$$

Take $0<\epsilon<3/2-\beta$. Group $D_K>B$ into dyadic intervals. Their combined contribution divided by $X$ is at most a constant times $B^{\beta-3/2+\epsilon}$ or $B^{\beta-5/3+\epsilon}$ respectively. The same summable majorants bound the coefficients $a_K$. In particular the estimate is uniform in $X$.

### Step 2. Count the top field once

For each fixed $K$, Lemma 6.1 of Tower Fields gives the full group $S_e^d\rtimes G_K$ on the embeddings outside a relative density-zero set. Here $G_K$ is the closure group of $K/k$ on its $d$ embeddings. The $d$ natural blocks of size $e$ are the fibers of restriction to $K$.

Any block meeting two natural blocks contains both in full. Indeed permutations supported on one of them fix a point in the other, so the image of the proposed block intersects it and hence equals it. Transitivity inside the first natural block fills it. Apply this reasoning to every block met. Inside one natural block, primitivity of $S_e$ leaves just singletons and the whole block. By the subgroup and block correspondence, every proper intermediate field lies inside $K$. In particular there is a unique subfield of index $e$.

A $k$-automorphism of $F$ induces a permutation commuting with the closure group. The stabilizer of a letter contains the independent symmetric groups in every other block. A commuting permutation must send the letter into its own block. Thus every $k$-automorphism of $F$ fixes the distinguished subfield pointwise.

A generic unmarked field with distinguished subfield isomorphic to $K$ therefore appears exactly $\#\operatorname{Aut}_k K$ times among the $K$-isomorphism classes. Its markings are the $k$-embeddings of $K$ into $F$ modulo $\operatorname{Aut}_k F$, and the latter acts trivially on them. This explains the automorphism factor in $a_K$. Counting embedded lower fields instead would change the convention.

### Step 3. Pass to the limit

Keep only $D_K\le B$. This set is finite. The exceptional counts for its members sum to $o_B(X)$ and their generic outputs are disjoint by uniqueness. Sum the fixed-$K$ asymptotics, divide by $X$, and bound the remainder by Step 1. Let $B$ increase. This proves the count and pointwise convergence of each weight. The same tail bound proves total variation convergence. No uniform error in Lemma 6.1 is needed.

One consequence is that the two sextic families with step orders $(2,3)$ and $(3,2)$ overlap in only $o(X)$ fields. A generic field in the first family has all proper subfields inside its quadratic base and cannot have a cubic subfield. The generic final wreath product is relative to the actual prefix group. Earlier steps need not be generic.

## Consequences for points and Selmer groups

**Torsion and division of old points.** There is a stronger statement independent of the rank gain. Write $T(J)=(E(J)/E(k))_{\rm tors}$. By [Integral Descent, Theorem 4.1](text/degrees/Integral_Descent.txt) choose a finite Galois field $D/k$ detecting $T(J)$ through $J\cap D$ in all degrees up to $de$. This works because Galois differences of any representative of a torsion class are torsion points of bounded degree. A common multiple kills all those differences. After translation by $E(k)$, only finitely many division points of representatives modulo that multiple need be retained.

For fixed $K$ the equality $F\cap D=K\cap D$ fails only finitely often. Otherwise an element of $F\cap D$ outside $K$ generates $F$ over $K$ by primeness of $e$, forcing $F\subseteq KD$. This leaves finitely many fields. By Step 3, $T(K)\to T(F)$ is an isomorphism with probability tending to one. In particular the limiting distribution of $T(F)$ is the mixture of the fixed $T(K)$ with weights $\lambda_K$. Torsion classes here include new divisions of old points, even if the points themselves have infinite order.

**Inherited points.** For any fixed $E/k$ and fixed $K$, only finitely many degree-$e$ extensions $F/K$ with equal ranks acquire a new point. Indeed for $P\in E(F)$ some multiple belongs to $E(K)$, hence $eP-\operatorname{Tr}_{F/K}P$ is torsion. There are finitely many torsion points of bounded degree. After translating by a point of $E(K)$, the trace ranges over representatives of the finite group $E(K)/eE(K)$. Multiplication by $e$ has finite fibers. Every remaining non-base point generates $F$ because $e$ is prime. At composite degree over $k$ a single exceptional subfield can recur infinitely often. The 2-torsion example in the [synthesis](SYNTHESIS.md) gives its limiting weight.

The bounded indicator of this exception can be summed by Step 3. Thus, outside $o(X)$ fields, equality of points over $k$ is equivalent to the conjunction of equality of points over the prefix and zero last-step rank gain. In particular

$$
\limsup_X\Pr(E(F)=E(k))\le \sum_{K:\ E(K)=E(k)}\lambda_K.
$$

If the last-step rank-stability probability has a limit $b_K$ over each of those bases, the left side has a limit and equals the same sum with terms $\lambda_K b_K$. This describes exactly why stability at the last step cannot eliminate an inherited gain.

**A transferable bound.** Take $e=3$ and an elliptic curve with a 2-isogeny defined over $k$. Put $s=s_2(F)-s_2(K)$ and let $m$ be the absolute value of the relative base-two isogeny ratio exponent in [Cubic Average §1](text/cubic/Cubic_Average.txt). Both statistics are intrinsic to the pair over $k$. Local specifications over $K$ can be grouped in orbits under $\operatorname{Aut}_k K$. The fixed-base local count and Step 3 give a limiting weight for each $m$. On every stratum of positive weight, for $j\ge1$,

$$
\limsup_X\Pr(s\ge m+2j\mid m)\le \frac{2^{-m}}{2^j-1}.
$$

Apply Proposition 4.1 of Cubic Average on a finite set of bases and then drop the remaining bases by Step 1. This works for bounded indicators. For the mean one must also control large values of $s$. The exponential moment in Uniform Moments, Theorem 1.1 for linearly counted bases, or the extension of its Hölder argument in [Solvable Count §7](text/degrees/Solvable_Count.txt) for $\beta<3/2$, gives uniform integrability of $s$ since $0\le s\le s_2(F)$. Truncate the observable, apply the same comparison, and then remove the truncation to obtain

$$
\limsup_X\operatorname{Avg}(s\mid m)\le m+2^{1-m}.
$$

This does not transfer the exact first moment of the **size** of a relative finite isogeny Selmer group. Finite Sha can make that size large without increasing the corank. This is the same loss of information that occurs when the abelian distribution papers pass from integral modules to ranks.

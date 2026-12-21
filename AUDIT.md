# Audit of the same-degree rank argument

The [synthesis](SYNTHESIS.md) predicts several exact Mordell–Weil groups in a single family. This audit isolates the inputs needed for that conclusion. It checks the inference from the manuscripts. It does not certify those manuscripts. This argument was initially audited from the text copies. The [source checks](VERIFICATION.md#checking-the-restored-packages) now cover the restored packages, including the numerical examples from All Degrees. The exact-rank construction still needs proof review.

The audit below concerns the original four degree-30 ranks. The [later comparison](reviews/prescribed/README.md#two-separate-upgrades-in-degree-30) gives two further tests. First, can the final quadratic step be made to add one rank with positive frequency? Second, can the upper count include solvable fields with no degree-15 subfield? The second question needs control of a terminal quintic step. The [new count](reviews/prescribed/Count.md) is a proposed proof of that control.

## What the deduction actually requires

| Step | Sufficient input | Stronger assertion that can be set aside |
| --- | --- | --- |
| Start with degree $d$ odd | One reflection field of degree $d$ with the required character multiplicities, no torsion and the residual images needed later | A positive density of starting fields |
| Reach degree $m$ | One stable extension at each intervening prime step that preserves the remaining images | Quantitative odd-prime counts and a prescribed wreath product |
| Reach degree $2m$ | Linearly many stable quadratic extensions of one fixed degree-$m$ field | Uniform estimates in the growing family of bases |
| Compare with the denominator | An upper bound $O(X)$ for the stated family of final fields | An asymptotic formula, a leading coefficient or an upper bound for all number fields |

Only the final quadratic step needs to supply a linear lower count. No averaging of an error term over varying intermediate fields occurs in this argument.

### Initial field and character multiplicities

Completing the square in $y^2+y=x^3-x$ gives $Y^2=x^3-x+1/4$. Twisting by $-3$ replaces the last two coefficients by $-9$ and $-27/4$. Translating back gives $y^2+y=x^3-9x-7$. This agrees with [Cremona 333d1](https://raw.githubusercontent.com/JohnCremona/ecdata/master/allcurves/allcurves.00000-09999), with rank zero and rational torsion order one. The original curve is [37.a1](https://www.lmfdb.org/EllipticCurve/Q/37/a/1), with rank one. The two records check the starting values over the rationals.

The following points are material to [Primitive BSD §§4, 5.1, 9 and 10](text/bsd/Primitive_BSD.txt).

- The relevant case has totally real ground field $\mathbf Q$ and imaginary quadratic field $k=\mathbf Q(\sqrt{-3})$. The level prime 37 splits in $k$ and the auxiliary conductors avoid 3 and 37. The first norm relation has a unit factor of three. The scaling $Y_1=P_1$, $Y_b=3P_b$ for $b>1$ absorbs it. Dropping it before constructing the integral points could invalidate the argument at three. See [Nekovář, Proposition 4.8](https://citeseerx.ist.psu.edu/document?doi=bb4d35a23c1b2ec8d55e67466e32933f4690ee37&repid=rep1&type=pdf).
- A factor of order $h=p^a$ uses auxiliary primes with $3h\mid q+1$. The quotient of order $h$ in the cyclic residue quotient kills the unit image of order three. Thus the argument includes $p=3$. The order of the character and its conductor are different quantities.
- Lemma 5.1 uses unnormalized character sums, so it does not divide by the order of the previously built group. The invariant lattice is saturated because the quotient by the invariants embeds through the difference maps into a sum of free lattices. The unit trace multiplier bounds the valuation of the augmentation independently of how many auxiliary primes are introduced. If the product vanished at every character of exact order $p^a$, Fourier inversion would make its coefficients constant on cosets of $p^{a-1}V$, contradicting that bound once the number of prime factors is large.
- The geometric inputs are the comparison of the exact-conductor character sums with derivatives in [Cai–Shu–Tian, Theorem 1.1](https://arxiv.org/pdf/1408.1733) and the non-torsion eigenspace conclusion of [Nekovář, Theorem 3.2](https://citeseerx.ist.psu.edu/document?doi=bb4d35a23c1b2ec8d55e67466e32933f4690ee37&repid=rep1&type=pdf). The curve is non-CM since its $j$-invariant is nonintegral. Checking the hypotheses and normalizations against those statements leaves the arithmetic realization of the CM points as a manuscript dependency. The [finite checks](checks/test_base_curve.py) cover the arithmetic certificates of Proposition 9.1 only.

### Keeping the residual images through the tower

The synthesis chooses the initial normal closure disjoint over $k$ from finitely many division fields. At every later prime-degree step over $J$, fix the finite Galois compositum of the division fields over $J$ needed in the remaining steps. Infinitely many stable cyclic extensions of the next prime degree suffice. Discard those contained in the compositum. There are finitely many, and a remaining extension intersects it in $J$ by primality of the degree. Thus the required images persist. Nonintegrality of $j$ persists because an extension multiplies a negative valuation by a positive ramification index.

The prime 3 needs care. In the full-image case $\mathrm{SL}_2(\mathbf F_3)$ has a quotient of order three. Hypothesis (H.5) in [Mazur–Rubin §9](https://arxiv.org/pdf/1503.04642) cannot be taken for granted. In [Odd Step §§1–3](text/degrees/OddStep.txt) the detection of Selmer classes by critical primes is separate from correction of unit characters. In the latter argument a lift $a$ of $-I$ fixes $\mu_p$. Its $p$th power fixes the $p$th roots of the specified units and still acts by $-I$ on $E[p]$. Multiplication by $a^p$ therefore changes an element with both eigenvalues one to one with no fixed vector while preserving the prescribed unit action. The identity holds at $p=3$. This avoids treating the two extensions as independent. The rank step still uses the local Kummer comparisons and duality in the manuscript.

At the end [All Degrees, Lemma 3.1](text/degrees/All_Degrees.txt) uses the local parity rule of [Klagsbrun–Mazur–Rubin §§7–8](https://arxiv.org/pdf/1111.2321) to choose an even profile. The full mod-two image is the case of [Smith II, Theorem 2.14 and Example 3.3](https://arxiv.org/pdf/2207.05143) over a number field. With the local data fixed the two heights differ by a fixed factor, and [Bhargava–Shankar–Wang, Theorem 2](https://arxiv.org/pdf/1512.03035) supplies a linear count. Only finitely many quadratic extensions of the fixed base with equal rank can still gain points by the trace argument in [TRANSFER.md](TRANSFER.md).

## A shorter check of the denominator for the examples

This second proof is a check on the broadest counting input. It uses the elementary orbit and ramification arguments in [Solvable Count §§1–4](text/degrees/Solvable_Count.txt). It avoids the general induction through arbitrary prime powers in Theorem A for all five rows of the synthesis. It also shows exactly which family can be retained in other degrees if that general induction is set aside.

Write $D_J$ for the absolute discriminant and $\delta(L/J)$ for the norm of the relative discriminant. All degrees below are bounded in terms of the fixed $m$. In particular ramification over any fixed finite set of rational primes costs only bounded discriminant factors by local finiteness. Constants may depend on $m$ and $\epsilon$.

### 1. Count a solvable step of prime degree

Let $L/J$ have prime degree $p$ and solvable normal closure, with $\delta(L/J)\le Y$. The quadratic and cubic counts are bounded respectively by

$$
D_J^{1/2+\epsilon}Y,\qquad D_J^{4/3+\epsilon}Y
$$

up to constants, by [Lemke Oliver–Wang–Wood, Lemma 5.8 and Corollary 3.2](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/average-size-of-3torsion-in-class-groups-of-2extensions/6AABE169B5BA8192FE036455DE4F806F) and the elementary cyclic count below for cyclic cubics.

For a cyclic degree-$h$ extension with $h\ge2$, a tame ramified prime has regular permutation index at least $h/2$. The possible squarefree tame supports therefore have norm $O(Y^{2/h})$. For any specified support, a character of order dividing $h$ has boundedly many possibilities on units per prime. Once the unit and infinite characters are fixed, two choices differ by a class group character. The divisor bound and the class number estimate give a count

$$
\ll D_J^{1/2+\epsilon}Y^{2/h+\epsilon}.
$$

This use of the cyclic count by itself loses a small power of $Y$, which is why the final quadratic summation below uses Lemma 5.8.

Now let $p\ge5$ and assume the extension is noncyclic. The solvable primitive action has an elementary abelian regular normal subgroup, here $C_p$, and the point stabilizer is a subgroup of $\mathbf F_p^\times$ of order $h>1$ dividing $p-1$. In the normal closure take the cyclic degree-$h$ fixed field $C$ of the translation group. Let $T\le\delta(C/J)<2T$. Write $\mathfrak a$ for the product of tame ramified primes outside the fixed exceptional set whose inertia acts by a nonidentity translation.

An affine element with multiplier of order $u>1$ fixes one point and has index $(p-1)(1-1/u)$. Its projection on the regular action of the cyclic quotient has index $h(1-1/u)$. A translation has index $p-1$. Hence

$$
T^{(p-1)/h}(N\mathfrak a)^{p-1}\ll Y.
$$

For fixed dyadic $T$, the cyclic bound counts the possibilities for $C$. There are at most a constant times $(Y/T^{(p-1)/h})^{1/(p-1)+\epsilon}$ supports $\mathfrak a$. The normal closure over $C$ is cyclic of degree $p$ with ramification supported above the known primes. The same character argument now costs at most $D_C^{1/2+\epsilon}Y^\epsilon$, where $D_C<2D_J^h T$. Forgetting which degree-$p$ subfield was chosen costs a bounded factor.

Combining the three bounds and absorbing arbitrarily small powers gives

$$
\ll (D_JY)^\epsilon D_J^{(h+1)/2}
Y^{1/(p-1)}T^{1/h+1/2}.
$$

Use $T\ll Y^{h/(p-1)}$ and sum the dyadic intervals. The resulting exponent of $Y$ before the small loss is $(2+h/2)/(p-1)\le1$ since $h\le p-1$ and $p\ge5$. The exponent of $D_J$ is at most $p/2$. This proves the needed upper bound $O_\epsilon(D_J^{p/2+\epsilon}Y^{1+\epsilon})$.

### 2. Sum over towers

For a fixed chain of prime degrees with solvable closures at each step, the count up to absolute discriminant $X$ is $O_\epsilon(X^{1+\epsilon})$. Indeed apply the preceding bounds at the last step, with $Y=X/D_J^p$. The power of $D_J$ is at most $-3/2+\epsilon$ in the quadratic case, $-5/3+\epsilon$ in the cubic case and $-p/2+\epsilon$ otherwise. A count $O(Z^{1+\eta})$ of the earlier fields is sufficient for dyadic summation with $\epsilon,\eta$ chosen small. The induction starts over $\mathbf Q$ and duplicate presentations only increase this upper bound.

Appending a final quadratic step now gives $O(X)$ with **no loss** by the quadratic estimate. There are only finitely many orders of the prime factors. Every constructed field in the synthesis occurs in this common family, since a reflection field with cyclic odd rotation group has a chain of subfields from the subgroups containing the reflection. Every step in that chain has solvable closure. For squarefree $m$, this family is the entire denominator in the synthesis. Indeed a maximal chain through a solvable degree-$m$ field has primitive solvable steps, whose degrees are prime powers. Squarefreeness forces each to be prime. This covers $m=3,15,21,105$.

### 3. The extra case of degree 18

For $m=9$, a solvable degree-nine base outside the preceding count must be primitive. Its closure acts on $V=\mathbf F_3^2$ by translations and an irreducible linear subgroup $H$. We only need an exponent below $3/2$ for the number of bases with discriminant at most $Y$.

Every orbit on nonzero dual vectors spans the dual. An orbit of size two would give an invariant line through the sum of the two basis vectors. Size three would give a faithful transitive subgroup of $S_3$, whose normal subgroup of order three fixes a nonzero proper line in characteristic three. Size one is impossible. Consequently the orbit sizes are $4+4$ or $8$.

Use the crude upper bound $O_\epsilon(T^{3/2+\epsilon})$ for quartic fields up to $T$. For imprimitive solvable quartics Step 2 suffices. For primitive quartics the cubic resolvent calculation in [Solvable Count §3](text/degrees/Solvable_Count.txt) gives this bound even with the ordinary class number estimate in place of a saving on 2-torsion.

- **Two orbits.** For the orbit fields of discriminant scales $T_1,T_2$, let $a$ be the product of the additional pure-translation primes. Then $T_1T_2 a^6\ll Y$ by the index comparison in §3. For each fixed $a$ either orbit bounds the count by $O_\epsilon(T_i^2Y^\epsilon)$ using the quartic estimate and the class number bound in Lemma 2.1. The geometric mean and the number of choices of $a$ give $O_\epsilon((T_1T_2)^{5/6}Y^{1/6+\epsilon})$, at most $O_\epsilon(Y^{1+\epsilon})$ per pair of ranges.
- **One orbit.** The four projective lines give a quartic field of scale $T$. The index comparison in §4.2 yields $T^2(a')^4\ll Y$ for the extra primes invisible on the lines. The scalar lift costs $O_\epsilon(Y^\epsilon)$ over $\mathbf Q$ for specified support. The affine lift costs $O_\epsilon(Y^{1/2+\epsilon})$ using the degree-eight vector orbit and Lemma 2.1. Counting supports and quartic fields gives $O_\epsilon(T^{3/2}Y^{1/2+\epsilon}(Y/T^2)^{1/4})=O_\epsilon(Y^{5/4+\epsilon})$ since $T\ll Y^{1/2}$.

The losses from dyadic summation can be absorbed into $\epsilon$. The bound $O_\epsilon(Y^{5/4+\epsilon})$ suffices to append a quadratic step. This covers the remaining row. The [finite permutation checks](checks/test_counting.py) test the index inequalities for all 432 affine maps in degree nine. This shorter argument still depends on the local ramification formulas and the orbit character bound. For general nonsquarefree $m$ the original unrestricted solvable-base argument still needs a bound such as Theorem A. Here “unrestricted” concerns the solvable base alone. The final quadratic step remains part of the family.

# Dihedral transfers and new sieve constants

**Proposed extensions for review.** The choice of prime is fixed at 3. Section 12 distinguishes the order used for reflection fields from the order used for Galois closures. The numerical example uses **all cubic fields** as denominator. Its new percentages are proposed bounds subject to the local norm, isogeny and counting arguments.

[Distribution guide and notation](../Distribution.md) · [Previous part](Heights.md) · [Next part](Resolvents.md)

## 12. Earlier transfer papers and a regular representation at every 3-power level

The original source names in this section refer to the searchable [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) and [`Cubic_Growth`](../../text/cubic/Cubic_Growth.txt). Compare the later [`Cubic_Bounds`](../../papers/rank-distribution/Cubic_Bounds.tex) in [§8 of this audit](Moments.md).

**Existing ingredients and checks.** [Graham, §§1 and 5](https://hexagonmath.org/pdf/2612.00556v1#page=2) is a direct precursor on conductor-19 twists, including varying quadratic fields and the ring-class choice. [Bhargava–Klagsbrun–Lemke Oliver–Shnidman, Theorem 2.1, Lemma 9.1, (9.2), §§10–11](https://arxiv.org/pdf/1709.09790) supply the isogeny means, ratio identities and positivity of appropriate profiles. The proposed larger group and finite-Selmer comparison require separate arguments. Retain the nontriviality of **both** kernel characters. In [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) §2, counting $\dim(3^{a-1}B)[3]$ before and after killing the local constraints is valid for a finite abelian 3-group $B$. Quotienting by a subgroup on $t$ generators loses at most $t$ dimensions since the kernel is contained in its 3-torsion. The anti-invariant residue-unit subgroup gives the needed lower bound after taking the finite unit image. A lift of the quadratic involution squares to an element of odd order fixed by inversion, necessarily trivial. The regular-character relation in §3 gives $|D_M|=|D_K|\,|D_F|^2$ with $F$ fixed by a reflection. In the rank-zero case a proper normal subgroup of the generalized dihedral group lies in the rotation group, since reflections normally generate. This plus bounded-degree torsion finiteness justifies equality of points on all subfields after finitely many quadratic exclusions.

In [`Cubic_Growth`](../../text/cubic/Cubic_Growth.txt) §§3–4 the difference operator $\sigma-\sigma^{-1}$ uses the absence of joint invariants to make the trace vanish on the reflection-fixed subspace. The injection of Theorem 3.1 and parity then give equality for dimensions zero and one. In fact [`Cubic_Bounds`](../../papers/rank-distribution/Cubic_Bounds.tex) §§1–3 give equality of finite Selmer dimensions at **all** $t$ in the constructed families. The exceptional set there includes 2, so choose the extra splitting at 2 when constructing the fields. At the good auxiliary primes both residual modules have zero local cohomology.

In [`Cubic_Growth`](../../text/cubic/Cubic_Growth.txt) §5 the tangent slopes, split Tate quotient at 3 and inert local field at 3 for the $-10$ twist are consistent. The class group argument uses the Minkowski bound below 4.1 and the ramified prime above 2 of square principal. In §6 the unit norm kernel has dimension one in an odd-class-number complex cubic. The relative isogeny bounds and parity give finite dimension and corank gain one. The modal distinction matters for the modular-curve conclusion. Odd corank alone does not supply infinitely many parameters without rank parity. The sharper local first moment of [`Cubic_Average`](../../text/cubic/Cubic_Average.txt) is discussed above.

### Extension M. The rank-one analogue of [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) for any finite abelian 3-group

Let $E$ satisfy Theorem 1 of [`Cubic_Points`](../../text/cubic/Cubic_Points.txt). Fix a nontrivial finite abelian 3-group $A$ of order $n$. In addition to the stated stable fields, there should be

$$
 \gg_{E,A} X^{1/n}\quad\text{generalized dihedral closures }M,\qquad
 \gg_{E,A} X^{2/(n-1)}\quad\text{reflection fields }F,
$$

each in its own discriminant ordering, with

$$
 \operatorname{Sel}_{3^\infty}(E/M)^\vee\simeq\mathbb Z_3[A],
 \qquad
 \dim\operatorname{Sel}_3(E/F)=s_3(F)=(n-1)/2.
$$

The dual is free over the indicated group ring, and a reflection acts by inversion on $A$ and minus one on a chosen generator. Here $s_3$ denotes corank. Actual ranks require the separate finiteness input. This assertion concerns a varying quadratic subfield, the fixed prime three and exact integral dimensions. Compare the different hypotheses and analytic conclusions for larger primes in [`Primitive_BSD`](../../text/bsd/Primitive_BSD.txt) §7.

Use the same fixed splitting requirements at the auxiliary primes as in [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) Lemma 4. On the ratio-$3$ or $1/3$ profiles of [`Cubic_Growth`](../../text/cubic/Cubic_Growth.txt) §4 take $K=\mathbb Q(\sqrt D)$ with $t_D=1$. Such $K$'s have a linear lower count since the smaller isogeny Selmer group has mean $4/3$ in size and the two exceptional torsion twists can be discarded. Thus $E(K)[3]=0$, $\dim\operatorname{Sel}_3(E/K)=1$ and $s_3(K)=1$ by parity of the reduced finite term.

Choose $M/K$ by Lemma 4, splitting all primes over $3N_E$. For $U=\operatorname{Sel}_3(E/M)$, the proof of Lemma 5 still gives $E(M)[3]=0$ and $\dim U^A=1$. Now invoke [Mazur–Rubin, Theorems 7.1 and 7.2, pp. 14–15](https://arxiv.org/pdf/math/0512085#page=14). Their exceptional set of ramified primes fixed by the involution is empty, since ramification occurs only over split rational primes. Thus the rationalized dual contains the regular representation, of dimension $n$. This lower bound is an existing theorem. Their Theorem 7.3 imposes additional ordinary and non-anomalous hypotheses at 3. Here splitting at 3 suffices. Indeed the integral dual $X_M$ has $X_M/(3,I_A)X_M=(U^A)^\vee$, where $I_A$ is the augmentation ideal. This uses the absence of 3-torsion. Lift the generator in the minus eigenspace of the reflection by averaging. Nakayama gives a surjection $\mathbb Z_3[A]\to X_M$. Its kernel has rank zero and lies in a torsion-free lattice, hence vanishes. Modulo 3 the dual of the same module gives $U$. Taking reflection invariants is exact, and inversion on $A$ has only the identity fixed, giving the dimension $(n-1)/2$. More generally, for any subgroup $H$ put $m=[A:H\cap A]$. The corank over $M^H$ is $m$ when $H\subset A$, and $(m-1)/2$ otherwise. The discriminant and distinctness bounds are unchanged. Thus this proposed strengthening is an application of the older rational lower bound plus local descent, integral control and the varying-resolvent count.

### Extension N. Better explicit proportions for the $-163$ twist of $19a3$

Let $E=(y^2+y=x^3+x^2+x)^{(-163)}$. Using all cubic fields as denominator, the nested ray construction below yields the following proposed lower proportions.

| Outcome on non-Galois cubics $F$ with closure $M$ | Strict lower bound |
|---|---:|
| $\operatorname{Sel}_3(E/M)=0,\ E(M)=E(\mathbb Q)$ | 1.178% |
| $\dim\operatorname{Sel}_3(E/F)=s_3(F)=1,\ s_3(M)=3$ | 2.152% |

The second conclusion on actual ranks uses finiteness as before. The bounds are disjoint because the coranks differ. The first improves the draft's 1.05% by using more local options. [Brau, Proposition 5.9, pp. 16–17](https://arxiv.org/pdf/1401.3304#page=16) is needed for the ordinary local comparison at 3. At 19 the fixed curve is multiplicative of type $I_1$, becoming $I_2$ on ramified quadratic base change. At 163 its geometric component group has order prime to three. Thus unramified local norms at both primes still surject even when $19\mid D$. The base vanishing argument in [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) §4 uses the ramified class $-163$, with 2, 3, 5 and 7 inert, giving the requisite class number one. At 3 the fixed curve has two residue points, so non-anomalous ordinary reduction persists at a split or ramified quadratic place.

1. Let $D$ run over signed fundamental quadratic discriminants. The ratio for the twist by $D$ of the **fixed** $E$ is one at 3 by [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) §§4, 6. At 19 a ramified twist has ratio one because both kernel characters ramify and their local cohomology vanishes. An unramified twist has ratio 3 if $(D/19)=-1$ and 1 if $(D/19)=+1$. Infinity contributes $1/3$ exactly for $D<0$. Thus ratio one has conditional mass $19/40$ at 19 for negative $D$, $21/40$ for positive $D$. Their complements have ratio $1/3,3$ respectively. On each fixed joint profile the lower success fractions for $t_D=0,1$ are $1/2,5/6$ respectively, by the isogeny means and parity already discussed. Partition by the local condition at 2 to convert from squarefree to discriminant cutoffs.
2. Make a list of costs. At 3 use no entry for inert $K=\mathbb Q(\sqrt D)$, one entry 9 for split $K$, one entry 3 for noncyclotomic ramification, and two entries 3,3 for cyclotomic ramification. These four probabilities are $3/8,3/8,1/8,1/8$. In the split case the minus part of $((\mathbb Z/9)^\times)^2$ contributes one dimension, and the ordinary norm comparison holds at both copies of $\mathbb Q_3$. The ramified entries come from the calculations of [`Cubic_Points`](../../text/cubic/Cubic_Points.txt) §6. In particular in the cyclotomic case the successive moduli 3 and 9 have minus dimensions one and two. For each prime $q\le503,\ q\equiv1\bmod3,\ (-163/q)=-1$, append $q$ if it splits in $K$, independently with limiting probability $q/(2q+2)$. These primes satisfy the silent condition. Sort the entries increasingly.
3. Put $u=0$ for negative $D$ and 1 for positive $D$. For the product $f_j$ of the first $j$ costs the minus ray group of modulus $f_j\mathcal O_K$ has 3-rank at least $j-u$, from its residue subgroups after the unit loss. The dual spaces inject on enlarging the modulus. For $j>u$ select nested subspaces of characters of dimensions $j-u$, each containing the previous selection. Their new lines number $3^{j-u-1}$. Each line gives one distinct cubic field of absolute discriminant at most $|D|f_j^2$. This avoids double counting unramified characters that may be present at many moduli.
4. For every selected line the invariant computation $U^{C_3}=\operatorname{Sel}_3(E/K)$ applies. At 3, ramification occurs only at the non-anomalous profiles just checked. For the $t_D=1$ case in Extension M, [Mazur–Rubin, Theorem 7.1(b)](https://arxiv.org/pdf/math/0512085#page=14) also permits these ordinary ramified places, so Theorem 7.2 and the same upper bound apply. The rank-zero conclusion about all points again discards only finitely many $D$.

For each sign average $S_u=\sum_{j>u}3^{j-u-1}/f_j^2$ over the listed split and ramification conditions, and put $A_u=9\zeta(3)\mathbb E S_u/\pi^2$. The strict lower bounds use respectively

$$
       \frac12\left(\frac{19}{40}A_0+\frac{21}{40}A_1\right),
 \qquad
       \frac56\left(\frac{21}{40}A_0+\frac{19}{40}A_1\right).
$$

The normalization divides the signed fundamental-discriminant count $3Y/\pi^2$ by the all-cubic count $X/(3\zeta(3))$. Each term is summed at its own cutoff, so there is no subtraction of two lower-density estimates. The independent script [`test_points_sieve.py`](../../checks/test_points_sieve.py) uses rational arithmetic and checks the recurrence against direct enumeration on a smaller list. Its rounded-down constant inputs give $0.01178178\ldots$ and $0.02152906\ldots$.

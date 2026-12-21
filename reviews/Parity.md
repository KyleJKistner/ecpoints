# Parity bias over symmetric extensions in all degrees

**Proposed argument for specialist review.** This note extends [Rank Distribution §6](../text/distribution/Rank_Distribution.txt) and the cubic discussion in the [synthesis](../SYNTHESIS.md). It applies to products of curves and, at the level of root numbers, to abelian varieties. The field count, local sign theorems, and any passage to ranks are external inputs. See [the distribution guide](Distribution.md) for the competing field orderings and the scope of the finite checks.

## 1. Statement and scope

Fix a number field $K$, an abelian variety $A/K$ of dimension $g$, and $n\ge3$. Count extensions $L/K$ of degree $n$ with normal closure group $S_n$ in its natural action, once per $K$-isomorphism class, ordered by $N_{K/\mathbf Q}\mathfrak d_{L/K}\le X$. Assume the joint law of completions at any fixed finite list of places is the product of the usual local masses. Suppose that

> at every finite place where the conductor exponent of $A$ is odd, $A$ has semistable reduction.

Then the mean of $w(A/L)/w(A/K)$ exists and **is nonzero**. The same holds with any fixed archimedean signatures. At a place of even conductor exponent no restriction on the signs over ramified field extensions is necessary. In particular this covers any abelian variety whose conductor ideal is a square.

For elliptic curves, assume rank parity over $K$ and the counted fields. Then the limiting probability $P$ of **odd** Mordell–Weil rank gain differs from $1/2$. It is impossible for the proportions of gains 0 and 1 to tend simultaneously to $1/2$. An asymptotic for gain exactly one requires more. For example, a proof that gains of at least two have density zero would suffice. The result alone gives no such upper bound.

* For $3\le n\le5$ the mass hypothesis follows from [Bhargava, Shankar and Wang, Theorem 2](https://arxiv.org/pdf/1512.03035#page=2). The automorphism weight is constant 1 since the centralizer of $S_n$ on its $n$ letters is trivial.
* For $n=6$ over $\mathbf Q$ use [Bhargava and Lemke Oliver, Proposition 50](https://hexagonmath.org/pdf/2612.02746#page=63), a recent preprint. For other cases the statement here assumes the mass law. All sextic fields, all quartic fields and fields ordered by the discriminant of the **normal closure** have different denominators.
* For elliptic curves the precise parity input of [Dokchitser and Dokchitser, Theorem 1.2](https://arxiv.org/pdf/0906.1815#page=2) is finiteness of the 2- and 3-primary parts of Sha over each corresponding 2-division field. The released [family 386](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md) includes the stronger finiteness assertion over all number fields. See the [separate external checks](https://math.mit.edu/~drew/openai-bsd/). This review treats that theorem as an identified input. The [verification guide](../VERIFICATION.md) separates the external results from the checks on this project.
* If $A$ is a product of semistable elliptic curves, each subproduct is semistable. Thus for a fixed finite list of such curves, **every nonempty sum of rank gains modulo two is biased**. Equivalently every nontrivial Fourier coefficient of the joint parity distribution is nonzero. This leaves dependence between coordinates unrestricted. For a product with additive reduction it is the condition on the product at the places of odd **total** conductor exponent that matters. A pair of arbitrary curves whose conductor ideals have the same square class satisfies the even-exponent condition for its product.

When the signature varies, a real place in odd dimension forces exact archimedean cancellation at degree two. The local calculations themselves do not require this threshold.

## 2. The local mass and the real sign

For a finite place write $q=Nv$, $t=1/q$. An étale algebra has weight the reciprocal of its discriminant norm times the reciprocal of its automorphism order. Give a field factor $F/K_v$ the sign $s(F)=w(A/F)$, and multiply over factors. Repetitions give a factorial divisor. Hence the generating series for signed weights is

$$
 S(z)=\exp\left(\sum_{F/K_v}
  \frac{s(F)z^{[F:K_v]}}{|\mathrm{Aut}(F/K_v)|\,N\mathfrak d_{F/K_v}}\right).
$$

Only degrees through $n$ are needed. Write $U_n=[z^n]U(z)$ for the unsigned analogue. Single fields with ramification index $e$ and residue degree $f$ have total unsigned mass $t^{(e-1)f}/f$. Indeed, work over the unique unramified subextension of degree $f$, apply Serre's totally ramified mass formula, then divide by $f$ by orbit–stabilizer on the choices of this subextension's marking. See [Wood and Yasuda §2.4](https://arxiv.org/pdf/1309.2879#page=5) and [Bhargava](https://doi.org/10.1093/imrn/rnm052). Thus

$$
 U(z)=\prod_{e\ge1}(1-t^{e-1}z^e)^{-1},\qquad
 \mu_v=\frac{[z^n]S(z)}{w(A/K_v)U_n}.
$$

The global mean is the product of the $\mu_v$ and the archimedean means. Good places contribute 1. At a real or complex place the local sign is $(-1)^g$ by [Bisatt, Remark 1.8](https://research-information.bris.ac.uk/ws/files/198735914/explicit_root_numbers.pdf#page=6). Complex places therefore give a fixed sign. For odd $g$ at a real place the mean is

$$
 (-1)^{n-1}\frac{H_n}{I_n},\quad
 H_n=\sum_{j=0}^{\lfloor n/2\rfloor}(-1)^j {n\choose 2j}(2j-1)!!,
 \qquad I_n=\sum_j{n\choose 2j}(2j-1)!! .
$$

Here the empty pairing count is 1. The factors are the numbers of involutions with $j$ transpositions, as required by the inverse automorphism weights. For even $g$ the real mean is 1.

For $n\ge3$ choose an odd prime $p$ dividing the odd member of $n,n-1$. In each summand with $j>0$, either $2j\ge p$ and the pairing factor is divisible by $p$, or $2j<p$ and the falling factorial of length $2j$ contains both $n,n-1$ while $(2j)!$ is a unit modulo $p$. Hence $H_n\equiv1\bmod p$. This is an elementary observation about the classical Hermite/involution sequence, of interest here for its use in a field count. Compare [Kim's combinatorial discussion](https://www.mat.univie.ac.at/~slc/wpapers/s60vortrag/kim.pdf#page=18).

## 3. Semistable places

For semistable reduction, let $r$ be the toric rank and $\eta\in\{\pm1\}$ the determinant of Frobenius on the toric character space. After extension of residue degree $f$ the sign is $\delta\eta^f$, with $\delta=(-1)^r$. Indeed inertia on the toric character space is trivial. In the semistable case [Bisatt, Theorem 1.5](https://research-information.bris.ac.uk/ws/files/198735914/explicit_root_numbers.pdf#page=5) determines the sign from the parity of the multiplicity of 1 in Frobenius to the power $f$. Nonreal eigenvalues occur in inverse pairs, giving exactly the displayed formula. For multiplicative elliptic reduction $\delta=-1$, with $\eta=1$ for split and $-1$ for nonsplit. Thus

$$
 S(z)=\prod_{e\ge1}(1-\eta t^{e-1}z^e)^{-\delta}.
$$

The numerator expansion uses partitions with distinct parts if $\delta=-1$, all partitions if $\delta=1$. After multiplying the degree-$n$ coefficient by $q^{n-1}$ the contribution of a partition of length $\ell$ is $(\delta\eta)^\ell q^{\ell-1}$. Only the one-part partition survives modulo $q$. It contributes a unit. Consequently $|[z^n]S|\ge q^{1-n}$. This argument works for composite residue sizes.

## 4. Even conductor, including wild ramification at two

Set $w=w(A/K_v)$. The sign on the unramified field of degree $f$ is $w^f$ by [Česnavičius, Corollary 4.6](https://arxiv.org/pdf/1402.2939#page=10). Put $z\mapsto wz$, so that all unramified field signs become positive. Define

$$
 B(z)=\sum_{F\ \mathrm{ramified}}
 \frac{(1+s(F)w^{[F:K_v]})z^{[F:K_v]}}
 {|\mathrm{Aut}(F/K_v)|\,N\mathfrak d_{F/K_v}} .
$$

It has nonnegative coefficients and zero constant term. Subtracting the unsigned ramified logarithm gives the identity

$$
 S(wz)=\frac{1}{1-z}\prod_{e\ge2}(1-t^{e-1}z^e)\exp B(z).
$$

The key point is positivity **before** multiplication by the exponential. Let $c_{m,j}$ be the coefficient of degree $j$ after keeping $2\le e\le m+1$ in the product with $(1-z)^{-1}$. Initially $c_{0,j}=1$ for $j\ge0$. With negative indices valued at zero,

$$
 c_{m+1,j}=c_{m,j}-t^{m+1}c_{m,j-m-2}.
$$

Inductively $t^m\le c_{m,j}\le1$ for $j\ge0$, since $t^m-t^{m+1}\ge t^{m+1}$ for $0<t\le1/2$. Truncating at $m=n-1$ suffices. The exponential has constant 1 and nonnegative coefficients, so

$$
 w^n[z^n]S(z)\ge q^{1-n},\qquad
 \operatorname{sgn}(\mu_v)=w^{n-1}.
$$

This proof allows arbitrary ramified signs, even any conditional means in $[-1,1]$. A comparison of total ramified and unramified masses alone would lose some dyadic cases.

Combining §§2–4 proves the proposed theorem. If $T$ is the set of bad finite places, $b$ is the number of real places for odd $g$ and zero for even $g$, and ranks obey parity, a quantitative consequence is

$$
 |P-\tfrac12|\ \ge\ \frac12\left|\frac{H_n}{I_n}\right|^b
      \prod_{v\in T}\frac{q_v^{1-n}}{U_n(q_v)} .
$$

The factors use the **unsigned** local mass, which is explicitly the partition sum. This is a conservative bound. The [cubic argument](cubic/Signs.md) proposes a separate estimate for every rational elliptic curve, subject to the local analysis at 2 and 3.

## 5. Quintic fields and the wild place 3

For an elliptic curve over $\mathbf Q$ odd additive conductor can occur only at 2 and 3. See [Local Signs §§2–3](../text/cubic/Local_Signs.txt) for the inertia arguments. At 3 the following observation removes that restriction in degree five.

Write $R_{e,f}$ for the signed single-field mass of the indicated type over $\mathbf Q_3$. If the conductor exponent is odd and the reduction is additive, the unramified series is $1+wz$ by the unramified sign formula. For the odd additive case under consideration, the two tamely ramified quadratics have opposite signs and equal masses. Indeed a ramified quadratic twist preserves the nontrivial wild inertia, its Swan conductor and the vanishing of inertia invariants. The two twists differ by an unramified twist, hence have opposite signs. Their induction factors at $-1$ agree. Thus $R_{2,1}=0$. In degree five the exponential gives exactly
$$
 [z^5]S=R_{5,1}+w(R_{4,1}+R_{2,2}).
$$

These three types are tame. Over the unramified base of degree $f$, tame totally ramified extensions of degree $e$ are given by $e$-th roots of a uniformizer times a residue unit. This follows by extracting an $e$-th root of a principal unit by Hensel's lemma. The unit classes have order $\gcd(e,3^f-1)$ as a group, and the same number counts automorphisms. Hence $R_{5,1}=\pm1/81$, $R_{4,1}=a/54$, $R_{2,2}=b/36$ for integer $a,b$, including division by $f$ in the last case. The signed sum multiplied by 324 is $\pm4+w(6a+9b)$, nonzero modulo 3. Even if conjugate marked fields are identified, the marking argument in §2 gives these same masses.

**Conclusion for rational elliptic curves.** In the $S_5$ family, the bias holds for every $E/\mathbf Q$ except possibly those with **odd additive conductor exponent at 2**. The same limiting conclusion holds for all quintic fields since other groups are negligible by [Bhargava's quintic count](https://arxiv.org/abs/1005.5578). A uniform result for every $E$ would require treating the remaining wild dyadic weights. The argument here leaves those signs open.

## 6. Comparison and numerical example

[Lemke Oliver and Thorne, after Theorem 1.5, p. 3](https://arxiv.org/pdf/1810.04018#page=3) discuss an equal split between gains zero and one in the same $S_n$ discriminant family. Their discussion is heuristic. Their proved lower counts are compatible with all the conclusions above. [Keliher and Park](https://arxiv.org/abs/2502.05705) work with a fixed quadratic resolvent. Quadratic-twist parity distributions such as [Klagsbrun, Mazur and Rubin](https://arxiv.org/abs/1111.2321) use a different family.

The draft already has the semistable elliptic generating function and examples. Its cubic synthesis already rules out an equal split for important cases. The extensions here are the uniform nonvanishing proof, the even-conductor argument, the product and abelian-variety versions and the quintic application at 3. These notes make no priority claim.

For $E:y^2+y=x^3-x^2$ the sole bad prime is 11, split multiplicative. Here are the exact probabilities of odd gain assuming parity, always within the indicated symmetric family.

| Degree | Archimedean mean | Relative mean at 11 | $P$ |
|---|---:|---:|---:|
| 3 | $-1/2$ | $-10/133$ | $64/133$ |
| 4 | $1/5$ | $-2/295$ | $1477/2950$ |
| 5 | $3/13$ | $-21/16237$ | $105572/211081$ |
| 6 | $-4/19$ | $100/178751$ | $3396669/6792538$ |

## 7. Verification boundary

* [AllDegrees.lean](../formalization/distribution/ECPoints/AllDegrees.lean) verifies the signed involution congruence and the singleton-partition obstruction. [EvenMass.lean](../formalization/distribution/ECPoints/EvenMass.lean) proves the coefficient inequality by finite recurrence and convolution from the factored series.
* [MassTransfer.lean](../formalization/distribution/ECPoints/MassTransfer.lean) proves the quintic arithmetic, the finite product transfer, and the cubic bound using the normalized dyadic table. Its theorem `all_degrees` takes an explicit list of sufficient local cases and the expression for the mean. Theorems asserting the density of fields, the classification of local root numbers and their equality with rank parity are outside this Lean proof.
* [Exact test script](../checks/test_all_degrees.py) evaluates the archimedean recurrence through degree 500, compares two local expansions at 12 residue sizes through degree 30 and checks all 32 assignments of the five tame signs used at 3. It also prints the four rows above.

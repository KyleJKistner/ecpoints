# Individual cubic parity and joint signs

**Proposed extensions for review.** The hypothesis needing the closest arithmetic review is the weighted cancellation at 2. Section 2 changes the ordering to the discriminant of the normal closure. It still measures the gain over the cubic field. The conclusion for products of signs depends on this choice.

[Distribution guide and notation](../Distribution.md) · [Next part](Descent.md)

## 1. Local signs, rank parity and a stronger obstruction

### What the existing results already give

The local mass formula and independence at any fixed finite set of places are consequences of [Bhargava–Taniguchi–Thorne, Theorem 1.3 and Table 1, pp. 3–4](https://arxiv.org/pdf/2107.12819#page=3). The relative local sign at an unramified quadratic factor is $(-1)^{f_p}$, with $f_p=v_p(N_E)$, by [Česnavičius, Theorem 1.6 and Corollary 4.6](https://arxiv.org/pdf/1402.2939#page=2). The quadratic base change formula used for ramified factors is exactly [Česnavičius–Imai, p. 1, note 1](https://arxiv.org/pdf/1504.02546#page=1). The sign gives the parity of the difference in $3^\infty$-Selmer coranks by [Dokchitser–Dokchitser, Theorem 1.11, p. 4](https://arxiv.org/pdf/0906.1815#page=4). Apply it to the normal closure, which is Galois and of degree a power of 3 over an abelian base. It covers each subfield. Analytic parity uses the functional equation. Actual rank parity follows, for instance, from finiteness of the relevant 3-primary Tate–Shafarevich groups.

The distinctive candidate in [`Local_Signs`](../../papers/cubic-rank/Local_Signs.tex) §§2–6 is cancellation on the partially ramified stratum for **odd additive** conductors, followed by optimization including the sharp example. At 3 a tame quadratic twist preserves wild inertia and its Swan conductor. The two equal-mass ramified quadratic characters differ by the unramified one, which reverses their twisted signs. At 2 the two pairs of weights are $1/4$ for each discriminant-exponent-two class and $1/8$ for each of the four exponent-three classes. Cancellation here does require work. A lower bound inferred just from the unramified mass would be considerably weaker.

The potentially good rows were transcribed separately from [Cowland Kellock–Dokchitser, Appendix A, pp. 26–27](https://arxiv.org/pdf/2303.07883#page=26). The auxiliary [`test_dyadic.py`](../../checks/test_dyadic.py) enumerates the triples before imposing the draft's list, then recovers both alternatives in [`Local_Signs`](../../papers/cubic-rank/Local_Signs.tex) §3 on 8,688 active cases. For the normalized triple $d,b,a$, potential good reduction gives $d\le3a$. If $d\ge12$ the identity $c_4^3-c_6^2=1728\Delta$ forces $a\ge4,\ b\ge6$, contrary to normalization. Thus $d\le11$. Terms with $a\ge7$ or $b\ge9$ can be capped in the valuation test and the sign branches. The two equal-valuation boundary triples requiring six bits of cancellation, $(0,0,0)$ and $(6,3,2)$, give unchanged sign after twisting by 5. All active valuation tests lose at most five bits. Where the odd part of $\Delta$ modulo 4 enters they lose at most three. This also explains why the residual finite test covers the tails. The arithmetic classification and root number table remain cited inputs.

In [`Cubic_Signs`](../../papers/cubic-rank/Cubic_Signs.tex) §5 the endpoint examples check out. At 3 on $y^2+182xy+27\cdot91^2y=x^3$ the tangent cone splits and the other bad primes 7 and 13 have positive signs for all the extension types in question. At 4129 on $y^2+xy=x^3-86x+227$ the discriminant valuation becomes $2e<12$, and both $-1,-3$ are squares in the residue field. The local signs used in these checks agree with [Cowland Kellock–Dokchitser, Corollary 2.4](https://arxiv.org/pdf/2303.07883). Subject to this local argument, the resulting interval $[6/13,3/4]$ is for odd corank gain and odd relative analytic order.

### Extension A. Every fixed rational elliptic curve has a parity bias

Write $S$ for the bad primes, $D_p=p^2+p+1$, $\mu_p$ for the mean local relative sign, $M=\prod_{p\in S}\mu_p$, and $P$ for the limiting probability of odd corank gain. The following strengthens the semistable observation in the repository synthesis.

$$
  P=\tfrac12+\tfrac14 M,\qquad
  \left|P-\tfrac12\right|\ \ge\
  \frac{1}{4\cdot27^{[3\in S]}\prod_{p\in S}D_p}>0.
$$

**Proof.** The signed numerator $D_p\mu_p$ for even $f_p$ is at least $p^2-p-1\ge1$. In the split and nonsplit multiplicative cases it is respectively $1-p$ and $1+p$. Odd additive conductor can occur only at 2 and 3. Potentially multiplicative additive conductor is even, and potential good reduction is tame for $p\ge5$. In the remaining cases the unramified part vanishes and the preceding quadratic cancellation leaves only total ramification. At 2 there is a unique totally ramified cubic field. At 3 the conditional weights are

$$
 (9,9,3,1,1,1,1,1,1)/27
$$

by [Taniguchi–Thorne, §6.2, p. 26](https://arxiv.org/pdf/1102.2914#page=26). Every signed numerator is odd because reversing signs subtracts twice an integer. Thus $|D_p\mu_p|\ge 1/27$ at 3 and at least 1 elsewhere. In fact the factor 27 is necessary in this argument only for odd additive reduction at 3. For just nonvanishing at 3 one can even skip quadratic cancellation. The equal-mass partial contribution is one of $0,\pm3$ and the nonzero total contribution has absolute value at most 1. Multiplying the inequalities and averaging the signatures proves the claim.

Both signature-specific limits $(1-M)/2$ and $(1+M)/2$ therefore also differ from one half. Removing cyclic cubics changes none of these limits. Under rank parity, the two simultaneous half-density expectations for gains 0 and 1 in [Lemke Oliver–Thorne, p. 3](https://lemkeoliver.github.io/papers/21-RankGrowth.pdf#page=3) cannot hold for **any** fixed $E$ in degree three. The source presents them as an expectation. Its proved lower counts stand. The argument does not determine the density of gain 1 or exclude a positive tail at gain at least 2. In particular, a positive odd-parity bias alone need not exclude density $1/2$ for gain 1 taken separately.

If reduction at 3 is not split multiplicative then $\mu_p\ge-1/7$ at every prime, so $P\ge13/28$. The curve $y^2=x^3-x$ attains this refined endpoint by the dyadic argument below. The bottom $6/13$ requires split multiplicative reduction at 3 and every other finite factor 1. The top $3/4$ requires every finite factor 1. Each condition suffices. The product argument works with multiple negative factors since all factors have absolute value at most 1.

**Formal scope.** [MassTransfer.cubic](../../formalization/distribution/ECPoints/MassTransfer.lean) reduces the claim to the local inputs and the product formula for the mean. [DyadicLaw.lean](../../formalization/distribution/ECPoints/DyadicLaw.lean) and [Discriminant.lean](../../formalization/distribution/ECPoints/Discriminant.lean) address the finite table calculation. Its connection to actual local signs remains external. [`ECPoints/LocalProduct.lean`](../../formalization/distribution/ECPoints/LocalProduct.lean) verifies signed integer nonvanishing, all displayed local inequalities under `LocalLaw`, product control, the gap, signature bias, both endpoint characterizations, the refined lower bound and the arithmetic of the conditional simple-zero proportion. Its explicit `wild_three` and `wild_two` permit every sign assignment with the listed weights. It assumes the arithmetic interpretation of the branches, including the odd additive cancellations. It does not prove local root number formulas, a field count, a limit passage, rank parity or the analytic estimate.

### Dyadic total ramification and a limit on joint generalizations

For potentially good reduction at 2 with nontrivial wild inertia,

$$
 \frac{w(E/T)}{w(E/\mathbb Q_2)}=(-1)^{f_2},
 \qquad T=\mathbb Q_2(\sqrt[3]{2}).
$$

Indeed let $H$ be the splitting field and $K=\mathbb Q_2(\zeta_3)$ the unramified quadratic subfield. This is a tame $S_3$-extension. Wild inertia survives over both $H$ and $K$, hence the reduction stays additive. Its nontrivial finite 2-group image on the 3-adic Tate module injects modulo 3 since the kernel is pro-3. A nonidentity element has determinant 1 and order prime to 3, so cannot fix a nonzero vector in $E[3]$. Thus neither field has rational 3-torsion. On the subgroup $E_0$ of points reducing nonsingularly, multiplication by 3 is bijective by the additive residue group and pro-2 formal group. A component of order 3 would then lift to 3-torsion. Consequently both Tamagawa numbers are prime to 3, and differential norms contribute powers of 2 only. [Dokchitser–Dokchitser, Theorem 6.3, p. 14](https://arxiv.org/pdf/0906.1815#page=14) gives $w(E/\mathbb Q_2)w(E/K)w(E/T)=1$. The unramified formula finishes the proof. For $y^2=x^3-x$ the triple is $(6,\infty,4)$ with odd $c_4$-part 3, and the twist by 5 reverses the sign. This gives odd additive conductor and $\mu_2=-1/7$ as claimed.

The analogous assertion for a **product of two signs in cubic discriminant order is false**. Take $E_1:y^2=x^3-2x+1$ and $E_2:y^2=x^3+x$. At 2, use classes $(-1,-5,2,10,-2,-10)$ for ramified quadratic extensions. The table and the quadratic base change formula give the following local data.

| Model | Normalized $(d,b,a)$ | $(-1)^{f_2}$ | Six relative signs for partial ramification | Total sign |
|---|---|---|---|---|
| $E_1$ | $(4,5,5)$ | − | − − + + + + | − |
| $E_2$ | $(6,\infty,4)$ | + | − − + − − + | + |

Wild inertia for $E_1$ follows from odd additive conductor. For $E_2$, tame inertia for potentially good reduction at 2 would be cyclic of odd order dividing 24, hence of order 1 or 3. Good reduction after an extension of such ramification index would require $12\mid6e$, impossible. Thus the preceding dyadic argument applies to both. The three signed masses for the product, scaled by 7, are now 0 unramified, $+1$ partially ramified and $-1$ totally ramified. Therefore the limiting probability that their relative signs disagree is exactly $1/2$, in either signature, although each individual parity is biased. The independent [`test_sign_profiles.py`](../../checks/test_sign_profiles.py) checks this arithmetic and the 3-adic weights.

## 2. Changing the order to discriminant of the normal closure

These are further deductions for review. Count $S_3$-sextic Galois fields $L/\mathbb Q$ by $|\operatorname{Disc}L|\le X$, each once, and measure signs and gains **over their cubic subfield** $F$, unique up to isomorphism.

### Transfer of local masses

For each local cubic algebra of discriminant exponent $d$, multiply its cubic mass by $p^{d-e/3}$, with $e$ the exponent for $L$, and renormalize. [Taniguchi–Thorne, Lemma 2.1, equations (2.4)–(2.6) and tail after (2.6), pp. 2–3](https://arxiv.org/pdf/1208.2170#page=2) give $e=3d$ off total ramification, $e=4$ on total ramification away from 3, and $e=7,8,11$ for $d=3,4,5$ respectively at 3. To justify independence with an additional fixed finite list of local conditions, first fix the algebra at 3 and the exact product $r$ of totally ramified primes away from 3. For these fixed data the cubic cutoff is $X^{1/3}r^{2/3}3^{d-e/3}$ where $d,e$ here refer to 3. Impose the remaining exclusions initially at finitely many primes and use the cubic local theorem. The omitted total-ramification primes above $Z$ cost $O(Y\sum_{p>Z}p^{-2+\epsilon})$ at the fixed cubic cutoff $Y$, by [Wang, Theorem 4.1](https://arxiv.org/pdf/1705.00044#page=10). Cyclic fields have negligible mass for each fixed cutoff as $X\to\infty$. Now sum in $r$. The tail $r>R$ costs $O_\epsilon(X^{1/3}R^{-1/3+\epsilon})$ even without the extra local restrictions. The main sum factors absolutely, since the altered total probabilities are $O(p^{-4/3})$. This proves the claimed local rule with the same signature ratio $1:3$.

In the units used above, the new mass denominator is $p^2+p+T_p$, where

$$
 T_p=p^{2/3}\quad(p\ne3),\qquad
 T_3=(2\cdot3^{2/3}+3^{4/3})/3.
$$

In the 3-adic table the first two entries with exponent 3 have combined mass $2/3$, the remainder $1/3$. Their respective multipliers are $3^{2/3}$ and $3^{4/3}$.

### Every product of signs has nonzero mean in this order

Fix any finite list of rational elliptic curves and take a product of any subset of their relative signs. At a finite prime let $t=\sqrt[3]{p}$. The signed numerator has form $A+Ct^2$ away from 3 and $A+Ct^2+Bt^4$ at 3, with rational coefficients. The old total-ramification contribution is $C$ or $C+B$, respectively. It cannot vanish. Away from 3 the conditional weights are 1 or three equal weights $1/3$, by [Taniguchi–Thorne, §6.2, pp. 25–26](https://arxiv.org/pdf/1102.2914#page=26), and the odd-denominator argument applies at 3 as well. Since $1,t,t^2$ are linearly independent over $\mathbb Q$ by Eisenstein and $t^4=pt$, every local numerator is nonzero. The archimedean average is 1 or $-1/2$. Thus every such product has nonzero limiting average, also after fixing either signature. This needs no dyadic cancellation for nonvanishing. It does not imply stochastic independence.

### Sharp single-curve interval in this order

Let $a=2^{2/3}/(6+2^{2/3})>1/5$. The probability $P_6$ of odd corank gain over the cubic subfield satisfies

$$
                   \tfrac12-\tfrac a4\le P_6\le\tfrac34 .
$$

Even conductor gives positive signed mass $p^2-p-T_p>0$ as a lower bound. Multiplicative reduction gives at least $(T_p-p)/(p^2+p+T_p)>-1/5$, since $p^2-4p+6T_p>0$. The partial contributions for odd additive conductor still cancel. At 3 the magnitude is at most $T_3/(12+T_3)<1/5$, since $T_3<3$. At 2 the lower bound is $-a$. The usual product argument gives the result, attained below by $y^2=x^3-x$ and above by the 4129 example.

If the analytic and simple-zero arguments of [`Cubic_Analytic`](../../papers/cubic-rank/Cubic_Analytic.tex) Theorem B and [`Cubic_Signs`](../../papers/cubic-rank/Cubic_Signs.tex) Theorem B hold under G as discussed next, the corresponding lower proportion with $g(F)=r_{\rm an}(F)=1$ is at least $3(1-a)/32$ in this ordering. Apply the $1/4$ lower bound on fixed positive-mass complex odd local families before either tail passage. Approximate each exact $r$ by finite exclusions, subtract the bounded event on the discarded fields and then sum finitely many $r$ before passing to the limit. No transfer of an unbounded analytic rank moment is needed.

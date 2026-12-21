# Review of the two-prime split proposal

**AI-assisted review.** This compares [selmer-split.md](selmer-split.md) against [Selmer Dichotomy §§6–7 and 12.7](../../text/selmer/Selmer_Dichotomy.txt). The reviewer found no blocking gap in the proposed residual law or its 11.15% lower bound, conditional on the inputs. The order of exposure and the application of the analytic estimates still warrant independent scrutiny. The finite and Lean checks do not settle global duality, prime samples, or Kummer images.

A separate proposed use of the fourth layer for the same example is in [split-fourth.md](split-fourth.md). It would improve the lower bound to $g_\infty=0.7603327958\ldots$ if its additional arguments pass review. It has no bearing on the validity of the residual law.

## Conditional draws and the two-prime interaction

1. In this case all the good projected ramification primes have width two, and both designated factors have full projected order. Their effectiveness and contributions to counts are deterministic. The retained upper-endpoint conductor cut is important. A cut using the actual product alone could couple the two draws. With the §6.2 cuts the retained types and other factors leave product-uniform marked-prime laws. Recording each outgoing vector to the **old** support is a separate condition on one draw. The old local data and counts are determined by the sum of these vectors. Its joint total variation error against the independent replacement law is bounded by the error for the first vector alone because it is convolved against a probability measure, conditional on the old data. This only supplies the auxiliary state distribution after averaging. It cannot be used to fix the outgoing vectors and then mix the chain within each fibre.
2. The extra omitted full-order factor leaves a growing number of other active positions and the same asymptotic bound for the starting strict dimension. The chain for the auxiliary spaces has the same last fixed number of transitions as §12.7. The truncation on $r\le R$ is measurable before observing the two marks given their vectors. Formula (39) bounds both old strict and relaxed dimensions. The detecting primes in $T_0$ exist because restriction is injective over $\mathbb Q(\mu_p)$, and a nonzero homomorphism there has nonzero reading at a split prime by Chebotarev. A class vanishing at the old active primes is unramified there. Hence greedy detection on $T_0$ and that support works. The chosen set $T$ uses no information on the two unknown prime values beyond the old data.
3. The opposite strict space after relaxation at $T$ is zero. By Poitou–Tate, relaxing either new unramified condition surjects onto the single inertia coordinate. Subtracting both normalized lifts then leaves an old class, giving the asserted direct sum. For the reverse reading, the two determinants with rows $(F,\tau)$ contribute $-y_1(F_0)$ and $x_0(F_1)$ at the respective marks. They are multiplied by their own $\kappa_i$. Thus the reciprocity identity in §3 has the indicated signs. The pairings outside $\Sigma\cup T\cup\{q_0,q_1\}$ vanish by duality of the old conditions. The ramified self-readings are functions of their respective marks alone. The saved table suffices to reconstruct the strict space and boundary for any scalar pair. One may extend the test arbitrarily, bounded by one, on non-realizable tables.
4. Expanding this bounded table into atoms leaves a bounded number of terms for fixed $R$. After Cauchy–Schwarz the arbitrary functions of the first mark disappear. Restricting the second mark’s two lifts to $G_{K_h}$ gives additive maps of types $L,M$. Their values on the first mark are Frobenius readings there since the second lift is unramified at the first prime. The opposite conductor phase is read by the radical of $q_1/q'_1$ with exponent $1/p$ using the same marked cyclotomic basis. These statements use degree-one primes of $K_h$. Sampling only the underlying rational primes while discarding the markings would require an additional argument.
5. The four types $1,\omega,L,M$ are distinct on the prime-to-$p$ subgroup. The conductor difference restricted to $G_{K_h}$ remains nontrivial by inertia at $q_1$. The radical difference is independent of the old radicals by the fresh valuation there. Thus both phases remain independent uniforms conditionally on the old vector and four cross readings in the group model. This is the required vanishing of every nonzero Fourier test. It allows $u=0$ or $v=0$. No uniformity of a self-reading was used. Upon replacement, one can integrate the first mark, choose the first graph, then evaluate the second mark. Its outgoing vector omits the first prime. Therefore the second localization law is still uniform on the two line spaces and the stationary kernel applies twice.


## Rates and exceptional support

Here are explicit estimates that also suffice for allowing more entries in the test table. With $T=\log\log X,\ \eta=1/20$, first make the standard interval and size cuts of §6.2. Count discarded outcomes with mass zero. For the support argument the laws of both completed conductor copies are bounded by the respective original marginals, even after restricting to $r\le R$ by an indicator. Their union is sufficient, since $T_0$ is fixed. For any squarefree $d$ outside the enlarged fixed support, the Cauchy–Schwarz bound in §4 using (16) gives $\Pr(d\mid mm')\ll d^{-1/3}$. With one Fourier projection the absolute degree is $\le D_*=p^{6+a}[K_h:\mathbb Q]$ for the two-prime argument. The dyadic exceptional cost using [Lemke Oliver–Smith, Theorem 1.9](https://arxiv.org/pdf/2405.08383#page=3) is
$$
 \ll Y^{\varepsilon-1/(3D_*)+o(1)},\qquad \varepsilon<1/(12D_*).
$$
Thus the total exceptional mass from $Y\ge \exp((\log X)^{\eta/3})$ is $O(\exp(-c(\log X)^{\eta/3}))$. This already holds for all fields of the bounded degree supported by the known primes. There is no union bound over possible choices of old lifts.

The two endpoint conditions in [Theorem 6.7](https://arxiv.org/pdf/2405.08383#page=39) hold because $H\ge\exp((\log X)^\eta)$, $\log\Delta\ll1+\log X$, and the smaller bad fields satisfy $(\log(3\Delta_U))^2=o(\log H)$. There is no quadratic extension of $K_h$ inside an odd $p$-extension. Subtracting endpoints, omitting higher residue degrees and the known support, and normalizing by the interval prime count cost at most the stated $O(\exp(-c'(\log X)^{\eta/2}))$ after decreasing $c'$. The old vector indicator has Fourier coefficient absolute sum one and every term adds degree at most $p^a$. Dividing by the probability of a feasible vector costs $p^{O(T^2)}$. Off the exceptional event the coincidence probability of the two second marks’ rational primes is $O(p^{O(T^2)}(\log X)^2\log H/H)$, using the sampling estimate on the second-mark cell. Its excluded histories are charged using just its old support. Cauchy–Schwarz once more on the retained-data average costs only a square root of these bounds. Even $p^{O(T^2)}$ atoms can be accommodated. The initial $o(1)$ interval cuts and the state truncation loss are taken **outside** the atom sum.

For the auxiliary chain I checked the rank moves against the table in Theorem 12.6. If both strict localization ranks are one, $r,s$ drop together. If both full ranks vanish, a matching independent graph raises both together. In the exchange move the two descended kernels specify an intersection and sum, and the $p$ graphs give the $p$ alternative intermediates. The detailed balance ratios agree with (42). At a fixed $r$, $J$ can be generated as the kernel of a uniform map $H\to\mathbb F_p^{r+t}$. This gives the proposed normalizing factor and also the following further numerical check.

## An elementary certificate for the 275.b2 inputs

The [LMFDB curve](https://www.lmfdb.org/EllipticCurve/Q/275/b/2) lists the reported adelic generators. Only the second reduces to a nonidentity element modulo 5, with diagonal $4,3$, lower-left $1$ and determinant 2. The two neighbors [275.b1](https://www.lmfdb.org/EllipticCurve/Q/275/b/1) and [275.b3](https://www.lmfdb.org/EllipticCurve/Q/275/b/3) indeed have type $I_1$ at 11. The following direct proof removes the dependence on these classifications.

On $E_0:y^2+y=x^3-x^2-10x-20$ use
$$
 x(2P)=\frac{x^4+20x^2+158x+21}{4x^3-4x^2-40x-79}.
$$
This interchanges $5,16$ and also interchanges the two roots of $5x^2+5x-29$, via $x\mapsto-1-x$ in the second pair. The denominator on the second pair reduces to $-11(4x+57)/5$, nonzero. Since $x(4P)=x(P)$ and $x(2P)\ne x(P)$, each such point has order 5. The two pairs therefore give two Galois-stable lines. The first contains $(5,5)$, so the characters are $1,\omega$ by the Weil pairing. The twist map is
$$
 x'=5x-2,\qquad 2y'+1=5\sqrt5(2y+1).
$$
It gives the stated model and characters $\omega^2,\omega^3$. The original discriminant is $-11^5$ and the tangent cone at the node $(5,5)$ modulo 11 splits since its slopes square to $3$. Both quadratic polynomials $(x-5)(x-16)$ and $5x^2+5x-29$ have double root $5\bmod 11$. Thus nonzero points of both lines reduce to the node. The toric subgroup of order five specializes to the smooth multiplicative group, so it is neither line. Twisting preserves this calculation since $5$ is a local square at 11.

At $5$ the original curve has five points over the residue field and is good ordinary. The local field killing the two twists has degree 2 or 10 and does not contain $\mu_5$. The étale quotient is $L$ since the other character is nontrivial on inertia. Projecting the restricted Kummer classes onto that quotient yields unramified classes, and a central quadratic involution acts by $-1$ on the coefficients and trivially on unramified arguments. Inflation–restriction gives the desired zero projection. At 11 a nontrivial character, including an unramified one, forces invariants of the twist to be precisely its $\pi$-kernel, by the unit-times-$\pi$ calculation in §7. For a trivial character the local toric line projects onto both residual lines, as shown above.


## Further prediction for the residual generator count

Let $g=g_\infty$ for $p=5$. Then $n=3,\ t=2$ and $R$ has weights $g5^{-r(r+2)}/(g_rg_{r+2})$. Given $R=r$, write $U$ for the kernel of a uniform map $Z\to\mathbb F_5^{r+2}$ with $Z=\operatorname{pr}_H W_\Sigma$. Indeed this is the law of $J\cap Z$. In the split-at-11 stratum the form on $Z$ has rank two, since the toric line projects bijectively onto both lines. In the complementary stratum $Z$ has dimension one and its form is zero. Thus §6 yields the full limit
$$
 d_\chi\ \sim\
 \begin{cases}
 2R+2\,1_{U\ne0} & 11\text{ split},\\
 2R+1+2\,1_{U\ne0} & 11\text{ nonsplit}.
 \end{cases}
$$
Here “nonsplit” includes ramification. In the second case the conditional probability of $U\ne0$ is $5^{-r-2}$. Combining the two contributing values $R=k,k-1$ gives
$$
 \lim\Pr(d_\chi=2k+1\mid 11\text{ nonsplit})
      =\frac{g5^{-k(k+1)}}{g_k g_{k+1}}.
$$
Consequently $\Pr(d_\chi=1\mid 11\text{ nonsplit})\to5g/4=0.9504159948\ldots$. The split-at-11 mass is $11/75$, and $\Pr(d_\chi=0\mid11\text{ split})\to g$ by multiplying the $R=0$ mass by the probability that a $2\times2$ matrix is invertible. Combined, the predictions are
$$
 \Pr(d_\chi=0)\to11g/75=0.1115154767\ldots,\qquad
 \Pr(d_\chi\le1)\to91g/75=0.9225371256\ldots.
$$
Only the zero-generator event directly certifies stability of coranks. The stronger application in [split-fourth.md](split-fourth.md) uses a further lifting obstruction on the second event.

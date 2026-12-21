# Height thresholds and fixed cubic pencils

**Proposed extensions for review.** The projected height minimum is taken as $+\infty$ if there are no points of positive projected height. Bounds for small heights and for the image of one fixed pencil allow a positive proportion of fields with larger witnesses coming from a growing set of pencils.

[Distribution guide and notation](../Distribution.md) · [Previous part](Moments.md) · [Next part](Transfers.md)

## 10. Heights and a degree extension

[`Cubic_Heights`](../../papers/cubic-rank/Cubic_Heights.tex) §§1–4 compares the projected height minimum with the splitting statistics of **fields** and **lines**. The trace translation, pullback of the incidence hyperplane and canonical-height comparison give $h(\ell)=3h_\perp(P)+O_E(1)$ with the draft's normalization. This proves the naive vector bound $O_E(Xe^u)$ at $9h_\perp(P)\le\log X+u$. The local weight $w_p=a_p/p$ is important. Using $a_p/\sqrt p$ instead would destroy summability of the third powers. The variance calculation gives $V=\log\log X+O_E(\log\log\log X)$ even for CM by the simple Rankin–Selberg pole.

The cumulatively shifted mean for lines and the field comparison appear to be the distinctive contribution. [Le Boudec, Theorems 1 and 2, p. 4](https://arxiv.org/pdf/1404.7738#page=4) gives related lower bounds for heights on quadratic twists, with an exponential height normalized by the canonical height. That is a different family. A uniform lower bound from a single field generator alone would miss the local-mean shift. In the manuscript the positive exceptional value at a bad reduction of the **section** is needed to keep the field statistic bounded above by the line statistic. The moment expansion on $j\le5L$, $L=\log\log X$, uses only $X^{o(1)}$ tuples of $X^{o(1)}$ modulus. After centering, taking $2k\sim t^2V$ in the cosh bound yields $\exp(-t^2V/2+O(\log V))$. The two-tail split balances since $c-(1-\theta)^2/2=-\theta^2/2$ for $\theta=1/2-c$. In the central window the gap $\eta\sqrt L$ dominates $O(\log L)$. The determinant estimate is the two-dimensional reduced-basis inequality and the fixed-$\lambda$ exponential estimate has its stationary point at $c=1/2-\lambda$. It cannot be used at a varying $\lambda$ tending to zero without additional estimates.

### Extension K. Quadratic, symmetric quartic and quintic fields

Let $d=2,4,5$. Use degree-$d$ fields of group $S_d$, counted once by absolute discriminant, and define

$$
 \mu_d(F)=\min_{h_\perp(P)>0}h_\perp(P),\qquad
 h_\perp(P)=d^{-2}\widehat h([d]P-\operatorname{Tr}P).
$$

Then the same argument gives both

$$
 \Pr\{d^2\mu_d\le \log X+cL\}
     \ll_{E,d,c}(\log X)^{-(1/2-c)^2/2+o(1)}
       \quad(-1/2<c<1/2)
$$

and

$$
 \limsup_X\Pr\{d^2\mu_d\le\log X+L/2+b\sqrt L\}\le\Phi(b).
$$

All quintic fields can be used in the denominator and numerator as well. The quartic statement requires a restriction because a positive proportion of quartics may inherit points from quadratic subfields. Here are the changes to the proof.

1. Primitivity makes the conjugates of a positive relative height point distinct. Translate its trace to a fixed representative $T$ of $E(\mathbb Q)/dE(\mathbb Q)$. The divisor determines one rational section of $|(d-1)O+T|$. Over $\overline{\mathbb Q}$ translate by a fixed $U$ with $dU=T$. On $E^{d-1}$, append the negative sum and pass to the unordered divisor in $|dO|$. The pullback of the hyperplane of sections through $O$ is the sum of the $d$ divisors obtained by setting the individual entries to $O$, with multiplicity one for $d\ge3$. At $d=2$ the two entries coincide at $O$, with multiplicity two for the degree-two quotient by negation. Thus the parameter height is $d h_\perp(P)+O_{E,d}(1)$. The box has $O_{E,d}(Xe^u)$ vectors at cutoff $d^2h_\perp(P)\le\log X+u$.
2. For $d=4,5$, the degree-$d$ elliptic normal embedding gives, with $n=p+1-a_p$, the hyperplane incidence formulas

$$
 \mathbb E N=n\frac{p^{d-1}-1}{p^d-1},\qquad
 \mathbb E N(N-1)=n(n-1)\frac{p^{d-2}-1}{p^d-1}.
$$

For $d=2$ use the double cover of the line, with $\mathbb E N=n/(p+1)$ and $N=0$ or 2 outside the branch set. In each case nontransverse sections cost $O_d(1/p)$. With exceptional value $(d-1)|w_p|$, the local statistic has mean $-w_p^2+O_d(|w_p|/p)$ and variance $w_p^2(1+O_d(p^{-1/2}))$. This majorizes the field score as in §2 of the draft.
3. On the field side the number of degree-one primes minus one, set to zero on ramification, has mean zero and variance $1+O_d(p^{-1})$ in the local model. This follows from the two orbits on ordered pairs for $S_d$. For the required joint laws use [Ellenberg–Pierce–Wood, Theorem 4.1, pp. 1752–53, and Theorem 5.1, pp. 1758–59](https://msp.org/ant/2017/11-8/ant-v11-n8-p01-s.pdf#page=15). For radical $q$, the errors are $O_\epsilon(q^{1/2+\epsilon}X^{23/24+\epsilon})$ for non-dihedral quartics and $O_\epsilon(q^{1/2+\epsilon}X^{79/80+\epsilon}+X^{199/200+\epsilon})$ for all quintics. The constants are independent of the prime set. To restrict to $S_d$, first make the comparison on those larger families. All other transitive groups present lack a single transposition. In degree five primitivity and a transposition imply full symmetry by the graph of conjugate transpositions. In degree four the non-dihedral proper groups are cyclic, Klein four or alternating. Applying the same estimates to exclusion of a transposition at the first $\lfloor C\log\log X\rfloor$ primes gives an exceptional proportion $O((\log X)^{-A})$ for any fixed $A$ by choosing $C$ large. This step is needed for the stated logarithmic rate and avoids transferring growing moments through an unspecified density-zero error. In degree two, squarefree sieving residue classes at the odd primes gives an error $O(q\sqrt X)$ by inserting $\sum_{j^2\mid n}\mu(j)$ and counting each residue modulo $4q$ or $8q$.
4. With $Y=X^{1/L^2}$ and $j\le5L$ each modulus and the total number of tuples still have size $X^{o(1)}$. The box reduction error is $O_d(q/H)$ where $H=X^{1/d+o(1)}$. Thus a fixed power saving replaces $X^{-1/10}$ in the moment comparison. The same two-tail split, normal limit and determinant implication $\det G_\perp\ge3\mu_d^2/4$ follow. A rank-gain upper-tail conclusion still needs a separate upper bound on witness heights.

## 11. Fixed cubic pencils

For one fixed degree-three map $\pi:C\to\mathbb P^1$ over $\mathbb Q$, with $C$ smooth and geometrically integral of genus at least two, [`Cubic_Pencils`](../../papers/cubic-rank/Cubic_Pencils.tex) counts the distinct cubic fields supplied by rational parameters, irrespective of the height of the points on $E$. [König–Legrand, Theorems 2.2 and 3.1, pp. 9 and 11](https://arxiv.org/pdf/1904.05051#page=9) already provide the specialization inertia method and an $abc$-based bound on Galois specialization fields. Their discriminant is that of the **Galois** extension. Here the two indices in the degree-three permutation action are 1 and 2. The sharp use of the two weights, and the diagonal-cubic argument at three or more total branch values, are plausible contributions beyond that source.

- §§1–3. For geometric group $S_3$, let $r,s$ count simple and total branch values. Then $r+2s=2g+4$, $r$ is even and positive. With $u,v$ the products of good primes respectively with inertia orders 2 and 3, $uv^2\le X$. The Belyi reduction of $abc$ has $m+2$ points over three values for a degree-$m$ map. Subtracting the extra $m+2-r-s$ points and applying the two prime-valuation inequalities gives

$$
 H^{r/2+2s/3-2-\eta}\ll X^{1/2}v^{-1/3}.
$$

Here $H$ is naive parameter height. The exponent before $\eta$ is at least one. For $s=0$ the box count suffices. For $s=1$ the linear-form estimate gives $X^{2/5+O(\delta)}\sum_{v\ll X^{1/4+\delta}}v^{-3/5}$. For $s=2$ the norm-form estimate gives $X^{1/4+O(\delta)}\sum_{v\le\sqrt X}v^{-1/2}$. Both have the required $1/2+O(\delta)$ exponent. The case of constant quadratic resolvent uses the fixed-resolvent count separately. As a dependency check, ordinary $abc$ over $\mathbb Q$ is all this step needs. [The external theorem list](https://math.mit.edu/~drew/abc-lean/) includes a corresponding `Statements.abc` entry. That project has not been replayed here.
- §§4–5. The independent result for $s\ge3$ requires the logarithmic parameter-height cutoff. At a pole the valuations of $z,1-z$ agree, so their sum remains nonzero modulo three whenever one is. Thus the marked primes ramify in $k(\sqrt[3]{\alpha\beta})$, even when both individual classes vary. A diagonal automorphism acts by $\zeta^{i+j}$ on $dU/V^2$. Passing to differences on the Jacobian eliminates translations. A nontrivial order-three automorphism fixing the origin has finite fixed subgroup, so a nontorsion difference generates precisely that degree-three extension when it is nontrivial. This gives the discriminant lower bound for each vector. The kernel of $1-\zeta$ is pointwise invariant and the index on the free lattice is $3^{\operatorname{rank}/2}$. These are enough for the stated packing bound. No estimate follows for the union over all moving pencils.

### Extension L. Quantitative version of the derangement test

In Theorem B(i) let $\delta>0$ be the proportion of Galois elements fixing no simple branch value in the splitting field of the branch set. Then

$$
                N_\pi(X)\ll_\pi X(\log X)^{-\delta+o(1)}
$$

without the height cutoff or $abc$. Take the good derangement primes up to $Y=X^{1/L^2}$, $L=\log\log X$, and put $b_p=p/(p^2+p+1)$. None can be simply ramified in a specialization. By Chebotarev and partial summation, $\sum b_p=(\delta+o(1))L$. In the model of independent local events the probability of avoiding all these events is $\prod(1-b_p)=\exp(-(\delta+o(1))L)$.

Use the upper Bonferroni bound through the even order $k=2\lfloor5L\rfloor$ for the actual fields. [BTT, Theorem 1.3](https://arxiv.org/pdf/2107.12819#page=2) replaces every intersection by the product law with total normalized error $X^{-1/6+o(1)}$ since $Y^k=X^{o(1)}$, also bounding the number of terms, and the secondary factors are bounded. In the independent model the truncation error is at most $(\sum b_p)^{k+1}/(k+1)!$, exponentially smaller than $\exp(-L)$ by Stirling. This proves the claimed rate. A fixed finite union takes the smallest applicable $\delta$.

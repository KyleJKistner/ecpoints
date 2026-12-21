# A candidate positive-proportion theorem for stable cyclic steps

**Status.** This is a proposed extension for independent review. It is a paper proof under audit, without a Lean verification of the arithmetic. Its main new step is §5, where one large silent prime realizes a growing list of independently sampled local choices. Every application of an effective Chebotarev estimate uses a Galois extension of **bounded degree over the fixed base**. No argument asks for uniform Chebotarev in the full extension realizing that list.

See also the [review and proposed extensions](OddReview.md), especially §§5–7 for fixed local characters, simultaneous stability and reduced Sha.

## 1. Statement and comparisons

Fix a number field $K$, an elliptic curve $E/K$ of any rank, and an odd prime $p$. Put $V=E[p]$, $h=[K(\mu_p):K]$, $b=(p-1)/h$. Suppose

$$
 \rho(G_K)\supseteq\mathrm{SL}_2(\mathbf F_p)
 \quad\text{on } V.
$$

Fix finite sets of places to split and rational primes to exclude from ramification, and a finite extension $H/K$. Let $D(L/K)=N_{K/\mathbf Q}\mathfrak d_{L/K}$. The proposed bound is

$$
 \#\{L/K \text{ cyclic of degree }p,\ D(L/K)\le X,\
      E(L)=E(K),\ [LH:H]=p,\ \text{the fixed local conditions hold}\}
 \gg X^{1/(p-1)}(\log X)^{b-1}.
$$

Count each field once up to $K$-isomorphism. The fields counted can each have a ramified prime of absolute degree one, norm $\gg X^{3/(4(p-1))}$, alone ramified above its rational prime, which is unramified in the normal closure of $H/\mathbf Q$. All constants may depend on the fixed data. By the upper count of [All Degrees §6](../../text/degrees/All_Degrees.txt), or Wright's cyclic count quoted in [Mazur–Rubin, Theorem 11.1](https://arxiv.org/pdf/1503.04642#page=27), this gives a positive **lower** proportion of all cyclic extensions of degree $p$ in relative discriminant order. It gives no claim of density one or of a specified limiting fraction.

The [OddStep draft](../../text/degrees/OddStep.txt) fixes the critical primes and varies only silent primes. The resulting logarithmic exponent is $b(1-p/(p^2-1))-1$ as in [Mazur–Rubin, Theorem 11.2 and Example 11.3](https://arxiv.org/pdf/1503.04642#page=27). [Keliher–Park, Theorem 1.1, (3)](https://arxiv.org/pdf/2607.01126#page=2) give a positive lower bound for equal ranks in radical order under ERH. The construction here seeks an unconditional lower bound, with specified splitting and marked inertia. [Smith II, Example 3.9](https://arxiv.org/pdf/2207.05143#page=15) distinguishes the odd-prime case and discusses the bound of $p-1$ on growth. The project's [Selmer Dichotomy, §7](../../text/selmer/Selmer_Dichotomy.txt#L2194-L2465) aims for a stronger density-one result over $\mathbf Q$ through the full integral Selmer theory. The present proof uses only the first residual dimension over $K$.

The construction combines the local changes of [Klagsbrun–Mazur–Rubin, §§6–7](https://arxiv.org/pdf/1303.6507#page=17), the finite unit correction of OddStep §2, the sampling strategy of [Varying Resolvents §§4–6](../../text/cubic/Varying_Resolvents.txt#L187-L391), and the single-evaluation ideas in [Selmer Dichotomy §§6–7](../../text/selmer/Selmer_Dichotomy.txt#L1930-L2440). The latter references are internal antecedents. The analytic input used below is [Lemke Oliver–Smith, Definition 1.8 and Theorems 1.9 and 6.7](https://arxiv.org/pdf/2405.08383#page=3), written LOS.

## 2. What a successful local profile means

Choose a finite set $S$ containing the specified places, all places over the excluded rational primes, the archimedean places, the bad places of $E$, the places over $2p$ and finite primes generating the class group of $K$. Impose splitting at all of $S$. Write $U=\mathcal O_{K,S}^\times$. Outside $S$ only use primes $v$ with $Nv\equiv1\bmod p$. Fix a uniformizer at each. A ramification choice is any one of the $p-1$ nonzero homomorphisms $\lambda_v:\kappa(v)^\times\to\mathbf F_p$. A full local character also has a value $z_v\in\mathbf F_p$ at the chosen uniformizer.

Let the width be $d_v=\dim V^{\mathrm{Fr}_v}$. Among elements of determinant one the proportions of widths $1$ and $2$ are

$$
  \alpha=1/p,\qquad \gamma=1/[p(p^2-1)]
$$

respectively. Indeed there are $p^2-1$ nonidentity unipotents and one identity. Call the remaining primes silent. Let $A=\ker(\operatorname{Res}_{L/K}E\to E)$ be the trace kernel for a cyclic $p$-extension. For a generator $\sigma$ take $\lambda=\sigma-1$ on $A$, so $A[\lambda]=V$ diagonally.

Consider the following local conditions on $H^1(K,V)$ even before a global character has been constructed.

* Use the ordinary $p$-Kummer condition at $S$ and at all unselected primes. At a good unramified place away from $p$ this is $V/(\mathrm{Fr}_v-1)V$.
* At a selected prime use the image of $P\mapsto(g\mapsto a_v(g)P)$ for $P\in V^{G_{K_v}}$, where $a_v$ is the local character with prescribed $\lambda_v,z_v$ via local reciprocity. The character can be changed by a common nonzero scalar. At width zero $H^1$ vanishes. At width one this is a ramified line independent of $z_v$, since the fixed line is $(\mathrm{Fr}_v-1)V$ and the difference of two normalized characters is unramified. At width two it is a plane which can depend on $z_v$. We keep **all** those labels.

For a global character matching the data, the resulting Selmer group is $\operatorname{Sel}_{\lambda}(A/K)$. Here are details of the local comparison, also in [Relative BSD, Lemma 3.1](../../text/bsd/Relative_BSD.txt#L338-L414), specialized to $h_{\rm loc}=p$. At split places the sum-zero lattice has difference matrix with cokernel $\mathbf Z/p$, giving the ordinary condition by Smith normal form. At unramified good places the trace kernel has good reduction by descent over the unramified extension. The prime-to-residue-characteristic isogeny gives unramified classes of the full required size. At a ramified place a diagonal point $P$ has a preimage with coordinates $0,P,\ldots,(p-1)P$ up to signs. Their sum vanishes because $p$ is odd. Its cocycle is $a_vP$ up to scalar. The classes are distinct by restriction to inertia. They exhaust the image since $\lambda$ is invertible on a small formal subgroup and the finite quotient gives index equal to the kernel size. Invertibility follows from divisibility of $[p]$ by $\lambda$ on $A$ and invertibility of $p$ on the formal subgroup. The Weil cup pairing is zero on the proposed subspace since $a_v\cup a_v=0$. The local Euler characteristic and duality give dimension $2d_v$ for the ambient group. Thus these conditions are self-annihilating and transverse to the ordinary conditions.

Write $r$ for the dimension of this Selmer group with any current selections, all later places still ordinary. At a new width-one place the relaxed localization image is a maximal isotropic line by Poitou–Tate duality. The strict kernel is common to both conditions. Hence the dimension drops by one if some current class localizes nontrivially, and rises by one otherwise. At a new width-two place the dimension can rise by at most two, by comparison to the strict kernel. This last bound needs no distribution theorem for local matrices.

If the final dimension is zero then $A(K)/\lambda A(K)=0$. The free quotient would have determinant of $\lambda$ a positive power of $p$ in positive rank, since the norm polynomial vanishes and $\mathbf Q[\sigma]$ acts through $\mathbf Q(\zeta_p)$ there. Consequently the rank does not grow. Only finitely many rank-stable degree-$p$ fields add a point. For $P\in E(L)$ the point $pP-\operatorname{Tr}P$ is torsion, hence in a finite list by bounded degree. After subtracting a base point the trace also belongs to a fixed finite set of representatives modulo $p E(K)$. The fibers of $[p]$ are finite and a non-base point generates $L$. We drop those finitely many fields at the end.

### The fixed correction set

Use [OddStep Lemma 2.1](../../text/degrees/OddStep.txt#L115-L151) to reserve a finite set $R$ of silent primes outside $S$ detecting $U/U^p$. Every functional on $U/U^p$ is the sum of residue characters on $R$, allowing zero. For a nonzero class $u$ it stays nonzero over $K(\mu_p)$. Choose an element there moving a $p$th root. If its matrix has eigenvalue one, multiply by $a^p$ for a lift $a$ of $-I$ on $V$. This factor fixes the root because $a$ fixes $\mu_p$, and sends both eigenvalues to $-1$. Chebotarev gives the required detection. The same argument applies at $p=3$ even when the unit radical extension meets the division field. All later random primes avoid $S,R$ and their rational residue characteristics.

## 3. Sampling, cutoffs and the exceptional fields

Let $C_R=\prod_{v\in R}Nv$ and $Y=X^{1/(p-1)}/C_R$. Fix a sufficiently small **constant** $\eta>0$ and a sufficiently large **constant** $H_0$. Their order of choice is specified in §6. Independently in each complete dyadic interval $[H,2H)$ contained in $[H_0,Y^\eta]$ choose at most one prime ideal of absolute degree one. Give the empty choice weight $1$ and each eligible $v$ with a specified nonzero $\lambda_v$ weight $1/Nv$. At width two further split that weight equally among the $p$ values of $z_v$. The independent choices within each interval are normalized using

$$
  1+w_H,\qquad w_H=(p-1)\sum_{v\ \mathrm{eligible\ in}\ [H,2H)}1/Nv.
$$

Here eligibility means $Nv\equiv1\bmod p$, absolute degree one and avoidance of the fixed exceptional residue characteristics. With $M$ the squarefree ideal product selected, $m=NM$, $J$ the subset of width-two primes and $j=|J|$, the exact probability of a profile including its assigned characters and labels is

$$
 \frac{1}{Z m p^j},\qquad Z=\prod_H(1+w_H)\asymp(\log Y)^b.
$$

Indeed $w_H\ll_{K,p}1/\log H$ and the sum of $w_H$ is $b\log\log Y+O(1)$ by [Mertens for Chebotarev sets, Theorem A](https://arxiv.org/pdf/2103.14747#page=2) applied to splitting in $K(\mu_p)$. The higher absolute degrees removed have convergent reciprocal sum. Also $\mathbf E\log m\ll_{K,p}\eta\log Y$ and $\mathbf E\,\omega(M)\ll_{K,p}\log\log Y$, by the prime ideal theorem and partial summation. We can thus discard

$$
 m>Y^{1/4}\quad\text{or}\quad\omega(M)>A_0\log\log Y
$$

at arbitrarily small fixed probability by choosing $\eta$ small and $A_0$ large. These are restrictions on the final sample. We do **not** condition earlier draws on success at these cutoffs.

### Uniformity before a stop

Let $C=K(V,U^{1/p})$, including $\mu_p$ via the Weil pairing. For every nonzero present class a single cocycle and the representation on $V$ cut out a Galois extension of degree at most $|\rho(G_K)|p^2$. For §5 each test field has degree at most $p[C:K]$. Fix $d$ equal to the maximum of these bounds and $[C:K]$. Take $0<\xi<1/(4d)$. Enlarge a fixed set of primes $S_*$ to contain all primes over rational primes $\le d$, all primes ramified in $C/K$ and the finite primes of $S$ and $R$. We omit all their residue characteristics in sampling.

Use the $\xi$-bad Galois extensions $W/K$ of [LOS, Definition 1.8 and Theorem 1.9](https://arxiv.org/pdf/2405.08383#page=3). Among degrees $\le d$ and absolute discriminants $\le T$ there are $\ll T^{\xi+o(1)}$ such fields as $T\to\infty$. Write $\mathfrak r_W$ for the squarefree product of the primes of $K$ ramified in $W$ outside $S_*$. Then $|D_W|\ll_{K,d,S_*}(N\mathfrak r_W)^d$ by tame ramification outside $S_*$ and bounded local discriminants at the fixed places. Stop if at any time $\mathfrak r_W$ divides the product selected so far for some such bad $W$ with $|D_W|\ge T_0$.

For a fixed ideal the probability of that divisibility at any time is at most its probability at the end, for the original independent sampling. This is at most $(p-1)^{\omega(\mathfrak r_W)}/N\mathfrak r_W$, with probability zero for incompatible choices. The numerator is $(N\mathfrak r_W)^{o(1)}$ in fixed degree. Summing over $T\le |D_W|<2T$ costs $\ll T^{\xi-1/d+o(1)}$. Thus the total stopped mass can be made arbitrarily small uniformly in $Y$ by a **fixed** large $T_0$. This is the only almost-all exception concerning varying fields. There is no union over the total number of possible histories or Fourier vectors.

Before a stop, in an interval starting at $H$, every Galois field $D/K$ of degree at most $d$ ramified only inside $S_*$ and the previous selections has $\log |D_D|\ll 1+(\log H)^2$. Here $D_D$ denotes the absolute discriminant of that field. There are $O(\log H)$ previous selections and each prime has norm at most $H$. All $\xi$-bad Galois subextensions have absolute discriminant below $T_0$. There are finitely many such fields. Take $H_0$ large enough that the extra hypotheses of [LOS, Theorem 6.7, p. 39](https://arxiv.org/pdf/2405.08383#page=39), on their discriminants and any fixed exceptional zeros, hold for all endpoints $x\ge H_0$. The main size hypothesis $x>(\log\Delta)^{2+d/(2\xi)}$ holds at $H\le x\le2H$ since $\log\Delta$ can be taken a constant times $1+(\log H)^2$. For every union of classes in the field under test the prime count through $x$ is the group fraction times $\pi_K(x)$ with absolute error

$$
 \ll \frac{x}{\log x}\exp(-c_\xi\sqrt{\log x}).
$$

All constants are uniform since the degrees are bounded. Subtract endpoints and use partial summation to obtain the corresponding fraction with weights $1/Nv$ on the interval, with error $o_{H_0\to\infty}(1)$ uniformly before a stop. Removing higher absolute degrees costs $O_K(\sqrt x)$ in unweighted counts. The same statement for the large terminal interval in §5 has $\log\Delta\ll 1+\log Y$ and endpoints $\gg Y^{3/4}$, hence the same size condition.

## 4. Getting dimension zero with fixed positive probability

When the current dimension $r$ is positive, choose **one** nonzero class and expose the next prime conditionally on a nonempty interval. Its affine Galois group over the residual field contains all translations by $V$. Indeed the central $-I$ gives $H^1(\rho(G_K),V)=0$ by the inner action, and the nonzero restricted homomorphism has full image by irreducibility. Therefore at a fixed unipotent matrix of width one the reading in the one-dimensional coinvariants is uniform under group counting. Its nonvanishing is conjugacy invariant. The allowed determinant-one fraction is $1/h$, so conditioning on eligibility costs only a fixed factor in §3. At a given history before a stop the class is unramified outside $S$ and previous selections, since a cocycle representing a locally unramified class vanishes on inertia where the module is unramified.

The conditional expectation of $z^{r_{\rm next}-r}$ for $z>1$ is at most

$$
 1-\alpha-\gamma+
 \alpha\big((1-1/p)z^{-1}+z/p\big)+\gamma z^2+o_{H_0\to\infty}(1).
$$

This uses a worst-case increase of two at **every** width-two prime. The derivative of the displayed main term at $1$ is $-(p-2)/p^2+2/[p(p^2-1)]<0$, equal to $-1/36$ at $p=3$. Choose fixed $z>1$, $\rho<1$ and then $H_0$ large enough to bound the expectation by $\rho$ whenever $r>0$. From $r=0$ the next exponential moment is at most $z^2$. For bookkeeping set $r=0$ forever at the first stop. This can only lower these upper estimates. After any prescribed sequence of empty and nonempty intervals, without revealing the types of the primes in advance, the expectation of $z^r$ is bounded by

$$
  z^{r_{\rm initial}}+\frac{z^2}{1-\rho}.
$$

The conditioning here is harmless because the interval occupancies are independent and the next nonempty choice is still weighted by $1/Nv$. Equivalently iterate the inequality at each occupied slot, retaining the old dimension at the others.

Choose an integer $B$ large enough that this bound times $z^{-B}$ is at most $1/4$. Reserve the final $B$ blocks with endpoints $Y^{\eta/2^B},Y^{\eta/2^{B-1}},\ldots,Y^\eta$. Use only complete dyadic intervals in each block, omitting the at most $B$ intervals crossing those internal cutoffs from the outset. This preserves all estimates of §3. With probability at least $3/4$ the continued process has dimension at most $B$ when entering these blocks.

In a block from $u$ to $u^2$ the total $w_H$ is $b\log 2+o(1)$. The probability of the empty block is bounded below by a constant. If the current dimension is positive and there has been no stop, the probability of exactly one prime, of width one detecting the chosen class, is also bounded below. In fact the probability is the empty-block probability times the sum of weights of those good choices. In computing that sum there are no previous selections in this block, so the bound from §3 applies in every interval. An artificial stop after that choice is harmless for this auxiliary process. Require this single decrease when positive, and the empty choice when zero. The final dimension of the continued process is zero with probability at least $c_0=(3/4)c_1^B>0$ for a constant $c_1$ depending only on the fixed data. The lower bound can be chosen independently of $\eta,T_0,H_0$ once $Y$ is sufficiently large for the fixed choices. Subtract the stopped mass and the two discarded tails of §3. A fixed positive fraction of the **original** profiles are then successful with no stop.

## 5. Realizing the sampled labels with one large silent prime

This is the part to challenge first. Fix any successful profile of §4 that passed both cutoffs. Seek a final prime $q$ with norm in $[Y/(2m),Y/m]$ and a nonzero tame character $\lambda_q$. Require absolute residue degree one and exclude the finitely many rational primes ramified in the normal closure of $H/\mathbf Q$. In $C=K(V,U^{1/p})$ require Frobenius to be the element $\tau$ acting by $-I$ on $V$ and fixing every $p$th root of every $S$-unit. Such an element exists by taking the $p$th power of a lift of $-I$. The prescribed restrictions define a single conjugacy class, since both fields are normal and the restrictions are central. This makes $q$ silent, of norm $1\bmod p$, and **every** possible $\lambda_q$ is zero on $U$.

First choose the characters on $R$ so that the prescribed inertia characters on $M$ together with those on $R$ sum to zero on $U$. Fix any deterministic solution. This step is independent of $q$ and of the uniformizer labels at $J$, since $U$ consists of units at $J$. Keep the *full* assigned local characters at $J$. For each $v\in J$ choose $b_v\in K^\times$ with valuation $1$ at $v$ and $0$ at all other places outside $S$, possible since $\mathrm{Cl}(\mathcal O_{K,S})=0$. They form a basis of $\mathcal O_{K,S\cup J}^\times/U$ by valuations.

The only remaining constraints are

$$
       \lambda_q(b_v)=t_v\qquad(v\in J),
$$

where $t_v$ is the negative total evaluation on $b_v$ of the already fixed local choices, including all prescribed uniformizer values. All $b_v$ are units at $q$. Imposing these equalities makes the character zero on $\mathcal O_{K,S\cup J}^\times$. Hence the idèle description with full local groups at $S\cup J$ and unit groups elsewhere gives a global character, zero on full local groups at $S$ and with all the desired restrictions. Indeed these groups times $K^\times$ generate the idèles, with intersection the displayed unit group. The unspecified unramified values away from $S\cup J$ do not change the Selmer test of §2.

### Uniformity of all the equations at once

Count pairs $(q,\lambda_q)$ with $q$ as above and one of its $p-1$ nonzero residue characters. Before prescribing the $t_v$ their number is $\asymp Y/(m\log Y)$ by fixed-field Chebotarev. Give these pairs uniform weight. For any $0\ne a\in\mathbf F_p^J$ take integer representatives and form $\beta=\prod b_v^{a_v}$. The extension

$$
 C(\beta^{1/p})/K
$$

is Galois, has degree $p[C:K]$ and is unramified outside $S_*$ and the selected primes. For the degree, one of the valuations is nonzero modulo $p$, and $C$ is unramified there. For the ramification claim, outside those places $\beta$ is a unit and $p$ is invertible. Of the $p$ lifts of $\tau$ to this field, exactly one fixes a root of $\beta$, hence all its roots because $\tau$ fixes $\mu_p$. The property is conjugacy invariant. At an eligible $q$ it is equivalent to $\beta$ being a $p$th power in the residue field.

Consequently the proportion of these $q$ with $\lambda_q(\beta)=0$ is $1/p+O(\exp(-c\sqrt{\log Y}))$, uniformly in $a$ and the successful history. This is §3 with just the single degree-$p[C:K]$ field above. If $\beta$ is a residue $p$th power, the average of $\exp(2\pi i\lambda_q(\beta)/p)$ over $\lambda_q$ is $1$. Otherwise it is $-1/(p-1)$, since all nonzero scalar multiples occur. Thus every nonconstant Fourier coefficient of the law of $(\lambda_q(b_v))_{v\in J}$ is $O(\exp(-c\sqrt{\log Y}))$. Fourier inversion on $\mathbf F_p^J$ gives each vector probability

$$
  p^{-j}+O(\exp(-c\sqrt{\log Y}))=(1+o(1))p^{-j}.
$$

The final relative estimate uses $j\le A_0\log\log Y$. No assertion about independence of different test fields is needed. Their exceptional subfields have already been handled **simultaneously** by the single divisibility test of §3. If $J$ is empty the assertion is direct.

### Counting fields

Each successful profile therefore has $\gg Y/(m p^j\log Y)$ realizations. Tame ramification bounds the relative discriminant norm by $(C_R m Nq)^{p-1}\le X$. The final prime has $Nq\ge Y^{3/4}/2$, while every other nonreserved ramified prime has norm $\le Y^{1/4}$. It is recoverable and alone ramified over its rational prime. In particular $L\not\subset H$ and $[LH:H]=p$. A global character recovers the selected primes outside $R$ other than $q$, their inertia characters, the uniformizer values at $J$ and the final pair. A field accounts for at most $p-1$ nonzero characters. Summing by the exact profile weights in §3 yields

$$
 \#L\gg (Y/\log Y) Z
       \gg X^{1/(p-1)}(\log X)^{b-1}.
$$

The point argument in §2 survives the removal of finitely many exceptions. This completes the proposed proof for prime cyclic extensions.

## 6. Quantifiers, consequences and remaining review

First fix $K,E,p,H,S,R,C,d,\xi$. Fix the moment parameters $z,\rho$ with slack, then $B$ and a conservative $c_1$ using half of the fixed limiting lower bounds on detection and on block weights. This fixes $c_0$. Choose $T_0$ so that stopped mass is below $c_0/8$, then $H_0$ so that LOS and the one-step moment bounds hold throughout. Choose fixed $\eta<1/4$ sufficiently small and $A_0$ sufficiently large that each discarded tail has probability below $c_0/8$ for large $Y$. Only then take $X\to\infty$. No limit interchanges field degree, number of curves, number of tower steps or the residual prime with $X$. The bad-field cutoff is **constant** because a positive lower proportion suffices. Sending the minimum sampled prime to infinity without compensating for its weight could lose the desired order.

The direct consequence for [All Degrees §§4–7](../../text/degrees/All_Degrees.txt#L181-L405) is the proposed sharpened lower count

$$
 \#\mathcal T_n^{\rm st}(X)\gg
 X^{1/(p-1)}(\log X)^{(p-1)/[k(\mu_p):k]-1}
$$

for every fixed odd $n$ satisfying the draft's curve hypotheses, $p$ the smallest prime divisor of $n$. Take one fixed successful prefix and apply the cyclic result over its top field $K$. The degree $[K:k]$ has no factor below $p$, so $[K(\mu_p):K]=[k(\mu_p):k]$. The specified inertia and avoidance allow the same wreath-product argument as in the draft. The denominator remains the union of prime-cyclic towers, ordered by absolute discriminant, counting the final field once. Even degrees retain the separate quadratic argument. For example the conjectured improvement over $\mathbf Q$ for stable cyclic cubics is from $\gg X^{1/2}(\log X)^{-3/8}$ to $\gg X^{1/2}$.

**Review priorities.** Check that the auxiliary-variable probability in §3 counts each specified $z_v$ with weight $1/p$, that the local condition at width one really is independent of its missing unramified value, that the exceptional-field union is over ramification products and controls every projection, and that the comparison in §5 counts character pairs before dividing by $p-1$. The proof gives no change to the denominator for unrestricted fields of composite degree.

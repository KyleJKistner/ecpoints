# A proposed extension of the nonsplit isogeny theorem

**A paper argument for review.** See [the scope and checks](README.md). This note strengthens the proposed second-layer inequality in [Selmer Dichotomy, Theorem 12.4](../../text/selmer/Selmer_Dichotomy.txt#L4075-L4153) using the manuscript's local Kummer identifications, its conditional prime estimates and a new use of its one-dimensional drift argument. The arithmetic assertions below have not been verified in Lean. They are conditional on the indicated inputs. No priority claim is intended.

## Statement

Fix an elliptic curve $E/\mathbf Q$, an odd prime $p$, a **nonsplit** sequence of $G_{\mathbf Q}$-modules
$$
0\to L\to V=E[p]\to M\to0,\qquad \dim L=\dim M=1,\qquad M=L^\vee(1),
$$
a finite abelian $p$-group $G$ and a surjection $\ell:G\twoheadrightarrow\mathbf Z/p^a$ with $a\ge1$. Use uniform marked $G$-extensions of $\mathbf Q$ of finite conductor at most $X$ as in [§6](../../text/selmer/Selmer_Dichotomy.txt#L1718-L1752). Let $\chi$ be the projected character, $\zeta=\zeta_{p^a}$, $\mathcal O=\mathbf Z_p[\zeta]$, $\pi=\zeta-1$, $\nu=\zeta^{-\chi}$, $e=(p-1)p^{a-1}$. Write $X_\chi$ for the contragredient dual of the $p^\infty$-Selmer group of the cyclotomic twist in §6. Set
$$
d_j=\dim_{\mathbf F_p}\pi^{j-1}X_\chi/\pi^jX_\chi,\qquad
s_{\max}=p^{a-1},\qquad J=e-s_{\max}=(p-2)p^{a-1}.
$$

At a good prime $q\nmid pN_E$ ramified in $\chi$, write $p^k$ for the projected inertia order and $s=p^{a-k}$. Call $q$ effective if $\nu(F_q)$ belongs to the inertia image, with $F_q$ any arithmetic Frobenius lift. Its width is the fixed dimension of untwisted residual Frobenius on $V$. Write $B_k$ for the number of **effective width-one** primes of projected inertia order $p^k$. Put
$$
n(j)=\sum_{k:\ p^{a-k}\ge j}B_k.
$$

**Proposed refinement.** Under the inputs specified below, simultaneously for $1\le j\le J$,
$$
d_j=n(j)+O_{\mathbf P}(1). \tag{1}
$$
The error is bounded in probability as $X$ tends to infinity. For $p\ge5$ one obtains the same conclusion for all $j\ge1$, uniformly in $j$, since $J\ge s_{\max}+1$ and the $d_j$ decrease. In particular the number of elementary divisors of **exact** length $p^{a-k}$ is $B_k+O_{\mathbf P}(1)$ whenever $p^{a-k}<J$. For $p=3$ the endpoint $s_{\max}=J$ only counts the summands surviving that far. Terms of greater length and free summands cannot be separated at this endpoint.

For the fluctuations put $T=\log\log X$, $\Delta=\ker(\det|\operatorname{im}(G_{\mathbf Q}\to\operatorname{Aut}V))$, and $N_k=\#\{C\le G:C\text{ cyclic},\,|\ell(C)|=p^k\}$. Write
$$
\alpha_k=\frac{p-1}{|\Delta|}N_kp^{k-a},\qquad
\mu_j=\sum_{k:\ p^{a-k}\ge j}\alpha_k .
$$
By [Corollary 12.3](../../text/selmer/Selmer_Dichotomy.txt#L4009-L4074), the $B_k$ have asymptotically the law in total variation of independent Poisson variables of means $\alpha_k T$. Consequently
$$
\left(\frac{d_j-\mu_jT}{\sqrt T}\right)_{1\le j\le J}
\ \Longrightarrow\ \mathcal N(0,\Sigma),\qquad
\Sigma_{ij}=\mu_{\max(i,j)}. \tag{2}
$$
This allows degeneracies. The bounded-in-probability errors alone do **not** give total variation for the unscaled widths, convergence of all moments, or any positive lower bound on the Mordell–Weil rank.

For instance take $E:y^2=x^3+1$, $p=3$, $G=C_9$ and the identity projection, using the nonsplit image in §12.4. Here $N_1=N_2=1$, $|\Delta|=3$, $J=3$. The predicted widths divided by $T$ tend to $(8/9,2/9,2/9)$, and $d_2-d_3$ is tight. This gives both sides of the second-layer estimate in a case where the paper supplies a lower bound.

## 1. One residual auxiliary space controls all errors

Write $S_0=\{\infty\}\cup\{v:v\mid pN_E\}$. At each effective width-one or width-two prime both $L$ and $M$ are locally trivial. Choose a tame inertia generator $\tau$ and a Frobenius lift $F$. On **each** of the two residual lines use the one-dimensional subspace of $H^1$ generated, in coordinates $(F,\tau)$, by
$$
\left(\frac{\nu(F)-1}{\pi^s},\frac{\nu(\tau)-1}{\pi^s}\right)\bmod\pi. \tag{3}
$$
The inertia coordinate is a unit modulo $\pi$. This line is transverse to the unramified subspace. At width one this is an **auxiliary** condition. The actual residual preimage on $L$ there is unrestricted and the projection on $M$ is zero. At the other good primes impose unramified conditions. At $S_0$ allow everything on $M$. Let $R_\chi$ be the dimension of this auxiliary Selmer space on $M$. The dual choices on $L$ are zero at $S_0$, the same graph at (3), and unramified elsewhere. Indeed in the two local trivial lines the Tate pairing is alternating in the two cohomology coordinates after identifying each line with $\mathbf F_p$ and choosing roots of unity. A line is its own annihilator in these coordinates.

The crucial probabilistic assertion is
$$
R_\chi=O_{\mathbf P}(1). \tag{4}
$$
Assume for now (4). The intervening steps prove a deterministic bound by a constant times $1+R_\chi$.

## 2. Local comparisons at precision $j\le J$

Set $\mathcal O_j=\mathcal O/\pi^j$, $V_j=V\otimes_{\mathbf F_p}\mathcal O_j(\nu)$ with $L_j,M_j$ defined likewise. This coefficient description is valid since $j\le e$. The maps $V_{j-1}\to V_j$ and $V_j\to V_{j-1}$ in these coordinates are multiplication by $\pi$ and reduction, respectively. Under $V_j=D_\chi[\pi^j]$ these are inclusion and multiplication by $\pi$. Let $W_{j,v}$ be the inverse image of the infinite local Kummer condition. Pullback along an inclusion gives exactly the condition at lower precision, and reduction takes it into that condition.

At a good ramified prime of positive width the infinite Kummer condition is zero. The local invariants of $D_\chi$ are killed by $\pi^s$. For an invariant $z/\pi^t$ with $t\le s$, the connecting cocycle is $dz/\pi^t\bmod\pi^j$. This uses the twisted action on the lattice as in [Lemma 6.2](../../text/selmer/Selmer_Dichotomy.txt#L1752-L1807). Let
$$
D^{\rm sc}=(\operatorname{Frac}\mathcal O/\mathcal O)(\nu)
$$
locally. On either locally trivial residual line write $C_j$ for the kernel of $H^1(\mathbf Q_q,\mathcal O_j(\nu))\to H^1(\mathbf Q_q,D^{\rm sc})$. It is the connecting image of $(D^{\rm sc})^{G_q}/\pi^j(D^{\rm sc})^{G_q}$. With $b=\min(s,v_\pi(\nu(F)-1))$ it has dimension $\min(b,j)=h_q^0(L_j)$. Its reduction $C_1$ is (3) at effective primes and the unramified line at ineffective primes. More precisely the inverse image of $C_j$ under the first-level inclusion on $H^1$ equals $C_1$ by the defining map to $D^{\rm sc}$.

There are three useful facts.

**The scalar subline and scalar quotient.** At every such prime the image of $C_j$ from $L_j$ lies in $W_{j,q}$, and the projection of $W_{j,q}$ to $H^1(\mathbf Q_q,M_j)$ lies in $C_j$. Choose a basis of $T_pE$ lifting the residual line and quotient. The untwisted local matrices are upper unipotent modulo $p$ at these primes. Their first column and last row therefore differ from those of the identity by multiples of $p$. The inequality
$$
e-t\ \ge\ e-s_{\max}\ \ge\ j
$$
shows that these errors vanish even after division by $\pi^t$ and reduction modulo $\pi^j$. For the first assertion, lift an invariant of $D^{\rm sc}$ into the first coordinate and use its connecting cocycle. For the second, project any invariant $z/\pi^t$ to the last coordinate. That coordinate is scalar-invariant and the projected cocycle is its scalar connecting cocycle. This argument includes ineffective width-one primes. It avoids imposing unramifiedness of the entire $W_{j,q}$ beyond the residual level.

**Effective width one.** Put $r=\min(j,s)$. The scalar line and quotient each have $h^0=r$ and the full module has $h^0=r$ by the width-one invariant calculation of Lemma 6.2. The local Euler characteristic and Tate duality give $\dim H^1(\mathbf Q_q,L_j)=2r$. For the dual invariant dimension one may use $\mathbf F_p$-duality and coinvariants, since $q\equiv1\bmod p$ and the scalar differences generate $(\pi^s)$ locally. The kernel of $H^1(L_j)\to H^1(V_j)$ has dimension $r$ by the cohomology sequence. The image thus has dimension $r$. The first column of the lattice supplies a generator of exact length $s$ in $D_\chi^{G_q}$ by its denominator $\pi^s$. That group is cyclic of length $s$, again by Lemma 6.2. The resulting scalar connecting classes lie in the image from $L_j$ and span $W_{j,q}$ of dimension $r$. Hence the preimage on $L_j$ is the entire local space and the projection on $M_j$ is zero.

**Reduction of the line at an effective width-one prime with $s<j$.** Every $L_j$-valued cocycle reduces to the residual graph (3), in the sense of containment. Indeed the local representation is tame, and a cocycle vanishes on wild inertia since its restriction there is a homomorphism from a pro-$q$ group to a $p$-group. Apply the tame relation $F\tau=\tau^q F$ to a cocycle $z$. The geometric sum $\sum_{i=0}^{q-1}\nu(\tau)^i$ is one in $\mathcal O$, since $\nu(\tau)\ne1$ and $\nu(\tau)^{q-1}=1$. One obtains
$$
(\nu(F)-1)z(\tau)=(\nu(\tau)-1)z(F)\pmod{\pi^j}.
$$
Divide by $\pi^s$ and reduce modulo $\pi$. This gives (3). For $s\ge j$ no such division is available and we use the full residual line cohomology.

At effective width two the residual preimage on $L$ is (3) by the scalar graph calculation of §12.1. At ineffective primes it is unramified. Good unramified places have the usual unramified comparisons, since all the finite modules there are unramified and inertia restriction is injective on the subline. At ramified width zero both residual line characters are nontrivial with product one, so the local $H^1$ of the two twisted finite lines vanishes by Euler characteristic and duality.

## 3. Global dimension bounds

Let $P_j$ be the global Selmer space on $L_j$ with the inverse image of $W_{j,v}$ everywhere. Let $Q_j$ be the space on $M_j$ with the projected condition at all good primes outside $S_0$ and no restriction at $S_0$. Write
$$
A_j=\sum_{i=1}^j n(i)=\sum_{\text{effective width one }q}\min(j,s_q).
$$

* **Lower bound.** At effective width one the excess $\dim P_{j,q}-h_q^0(L_j)$ is $\min(j,s_q)$. At all other good primes it is nonnegative by the scalar subline and unramified comparisons. Greenberg–Wiles therefore gives $\dim P_j\ge A_j-O(1)$. Passing to the Selmer space on $V_j$ costs at most $h^0(M_j)\le j$. Passing to the $\pi^j$-torsion of the infinite Selmer group costs at most $2j$ by the invariant term $D_\chi^{G_{\mathbf Q}}/\pi^jD_\chi^{G_{\mathbf Q}}$. These invariants are finite by finiteness of rational torsion. The dimension of the result is $\sum_{i=1}^j d_i$ by duality. All constants can depend on the fixed $E,p,G,\ell$.
* **The quotient space.** Reduction $Q_j\to Q_{j-1}$ is well-defined. Its kernel lifts from $H^1(\mathbf Q,M)$ by the cohomology sequence. Every such lift satisfies the auxiliary residual conditions. At effective or ineffective primes this follows from the scalar quotient and the inverse-image assertion for $C_j$. Elsewhere use unramifiedness on inertia or local vanishing. Thus $\dim Q_j\le j R_\chi$ by induction, starting with $Q_1$ contained in the auxiliary space.
* **The subline.** Reduction $P_j\to H^1(\mathbf Q,L)$ has kernel equal to the image of $P_{j-1}$ by exactness and pullback of the defining Kummer conditions. Its image satisfies the residual conditions (3) at all effective primes **except** those of width one with $s\ge j$, where we allow everything. Use the unramified condition at other good places and allow everything at $S_0$ for this upper estimate. The dual residual Selmer space is a subspace of the auxiliary space on $M$. The newly unrestricted positions contribute exactly $n(j)$ to Greenberg–Wiles, and their dual condition is zero. It follows that $\dim P_j-\dim P_{j-1}\le n(j)+R_\chi+O(1)$, with $P_0=0$.

The kernel of the map from the $V_j$ Selmer space to $Q_j$ is the image of $P_j$, by the definition of the local preimage. Together these bounds give
$$
A_j-O(1)\ \le\ \sum_{i=1}^j d_i\ \le\ A_j+2jR_\chi+O(1).
$$
Subtract the corresponding estimates at $j-1$ to obtain (1) from (4).

## 4. Tightness of the residual graph space

This step needs the arithmetic averaging in [§§6.2–6.4](../../text/selmer/Selmer_Dichotomy.txt#L1808-L1999), extended to this image exactly as in [§12.2](../../text/selmer/Selmer_Dichotomy.txt#L3862-L3952). The proof uses only bounded lists of old line classes at a time. The presence of a nonsplit extension creates a bounded space of inflated classes. It does not require an independent uniform law on that bounded space.

1. Designate one interval position of fixed full projected order and width one, as in §12.2. Denote its prime by $q_0$. This position exists with probability $1-o(1)$. Replace its graph by the unramified condition, changing the final auxiliary dimension by at most one. The resulting space no longer needs to know $q_0$ except through its contributions to the other labels.
2. Exposing the **entire marked prime** $q_0$ randomizes the values of $\chi(F_q)$ at all remaining good active primes. Here no labels at $S_0$ need to be preserved. Inertia above each other good prime gives a full independent radical coordinate over $K_h(E[p])$, with $K_h=\mathbf Q(\zeta_{p^h})$ for the order $p^h$ of the designated inertia. The absolute errors in Lemma 6.3 summed over $p^{aT^2}$ possible vectors tend to zero before division by the positive width-one probability. Thus the joint law of the other marked primes and these labels changes by $o(1)$ in total variation upon replacing the labels by independent uniforms. This is precisely the step in §12.2 **before** discarding all information except effectiveness. No individual condition on the rational prime $q_0$ is imposed. It can be resampled with unused labels to restore the original support marginal.
3. In this replacement experiment choose the effectiveness bits first. They are independent with probabilities $p^{k-a}$. For the effective primes the remaining labels can be drawn after their own marked prime is known. This is enough for the next graph to be transverse and for the preceding graph conditions to be independent of future prime identities. In particular, the local ratio in (3) is a function of the own inertia marking and the current label. Draw the effective width-one **and** width-two positions in the intervals. From the counts in §12.2 the numbers inside and outside are asymptotic in probability to $(1-\eta)cT$ and $\eta cT$, respectively, where $c=p\sum_k N_kp^{k-a}/|\Delta|>0$ and $\eta=1/20$.
4. Begin with the outside graphs fixed, unramified conditions at all unexposed places, and unrestricted local conditions on $M$ at $S_0$. The initial dimension $r_0$ is bounded by $\dim H^1(G_{\mathbf Q,S_0},M)$ plus the number of outside graphs by localization on inertia. If there are $m$ selected positions, we can require $r_0\le m/4$ at cost $o(1)$. Throughout the process the dual space on $L$ differs in dimension by a fixed constant by Greenberg–Wiles, since each graph and each unramified condition has the same local dimension.
5. On each side, restriction to $G_{K_h(E[p])}$ has kernel of dimension bounded by $\dim H^1(\operatorname{Gal}(K_h(E[p])/\mathbf Q),L)$ or the corresponding dimension for $M$. There are finitely many $h$. For all sufficiently large current dimensions choose three classes on each side independent modulo this kernel. Their restrictions on the relevant side are independent homomorphisms into a prime-field line. They fill $\mathbf F_p^3$ jointly on that side. The record field has degree bounded in terms of the fixed data, has $p$-group kernel over $K_h(E[p])$, and is ramified only on known support and $pN_E$. At either positive width the two line characters are trivial on the sampled Frobenius. Zero localization of all three selected classes on a side is conjugacy invariant and has group probability $p^{-3}$. Lemma 6.3 with no prescribed evaluation vector gives $p^{-3}+o(T^{-2})$ off exceptional histories. A union bound suffices for the two sides.
6. Whenever both old unramified localizations are nonzero, the relaxed image on $M$ contains the entire unramified line and annihilates the old dual unramified line by global reciprocity. It equals the unramified line. Imposing a transverse graph decreases dimension by one. Otherwise the dimension increases by at most one. The preceding bounds give a drop probability greater than $7/8$ for large dimensions. Thus the conditional multiplier of $2^r$ there is at most $11/16$. Below a fixed threshold the next $2^r$ is bounded. As in [§12.7](../../text/selmer/Selmer_Dichotomy.txt#L4154-L4300), test only the known support before each draw and charge failed histories zero weight. Iteration gives an expectation on survival at most $(11/16)^m 2^{r_0}+O(1)=O(1)$. The exceptional histories, discarded configurations, approximation of the labels and imposing surjectivity cost $o(1)$ in probability. Restoring the omitted graph costs at most one in dimension. This proves (4).

## Scope and independent checks to request

The extension uses the same $G$-conductor measure and one fixed projection throughout. No independence among different projections is needed. Its sensitive new steps are the scalar **quotient** after division by $\pi^t$, the reduction of the full line cohomology for $s<j$, exactness for the two opposite coefficient filtrations, and the use of auxiliary graphs at width one. The upper and lower bounds are conditional on the local Kummer and prime inputs. The extraction of the joint normal limit additionally uses Corollary 12.3. For $p=3$, pushing past $s_{\max}$ by simply repeating these estimates would divide away too much of the precision in the integral Frobenius matrix.


### Finite local regression

Running `python3 -B checks/selmer/nonsplit_local.py` from the repository root with assertions enabled checked 6,204 combinations. The cases $(p,a)=(3,1),(3,2),(3,3),(5,1),(5,2)$ include both positive widths, every projected inertia order, all scalar Frobenius exponents, both signs of an inertia generator and every $j\le J$. The script uses the truncated polynomial ring through degree $s+j-1$. It constructs connecting cocycles from the kernel on two-coordinate invariants and compares them by linear elimination modulo principal cocycles. It checks the scalar subline, projection, residual pullback, width-one exhaustion and graph reduction in §2. The integral lift errors divisible by $p$ are outside this computation, which relies on $s+j\le e$. It does not test global duality or sampling.

# Restoring both designated primes in the remaining split residual case

**Proposed extension, for independent review.** See [the scope and checks](README.md). This note gives a paper argument for the last split case in [Selmer Dichotomy, §12.7, Theorems 12.5–12.6](../../text/selmer/Selmer_Dichotomy.txt#L4154-L4409). It uses the draft’s conductor sampling, residual local comparisons, and stationary law for the auxiliary spaces. It does not assert the integral Haar comparison, simultaneous laws for distinct projections, or an end-to-end Lean proof. The boundary formula and its line count are checked separately in Lean. A concrete predicted consequence is a point-stable lower proportion above $11.15\%$ for the curve [275.b2](https://www.lmfdb.org/EllipticCurve/Q/275/b/2) in cyclic quintic fields.

## 1. Statement and scope

Keep the fixed odd $p$, finite abelian $p$-group $G$, fixed projection $\ell:G\twoheadrightarrow\mathbf Z/p^a$, and uniform marked conductor family of [§6](../../text/selmer/Selmer_Dichotomy.txt#L1718-L1864). Let $V=E[p]=L\oplus M$, $M=L^\vee(1)$. Assume the determinant-one subgroup $\Delta$ of the residual image is trivial and neither invariant line is trivial. Write $\omega$ for the mod-$p$ cyclotomic character. The determinant identifies the image with $\mathbf F_p^\times$ and
$$
 L=\mathbf F_p(\omega^u),\qquad M=\mathbf F_p(\omega^{1-u}).
$$
The four characters $1,\omega,L,M$ are pairwise distinct. The last two are distinct because complex conjugation has opposite eigenvalues. This distinction is crucial below.

Keep the data $\mathcal D$ from [§7.4](../../text/selmer/Selmer_Dichotomy.txt#L2470-L2509), consisting of local projected characters at $\Sigma=\{v:v\mid pN\}$ and the active and effective counts for each projected inertia order. With $H=\bigoplus_{v\in\Sigma}H^1(\mathbf Q_v,L)$, $n=\dim H$, let $t=\sum_{v\in\Sigma\cup\{\infty\}} h^0_v(L)$ as here $h^0(L)=h^0(M)=0$. Write $W_\Sigma\subset H\oplus H^\vee$ for the actual residual Kummer condition there. Set $g_j=\prod_{i=1}^j(1-p^{-i})$, $g_\infty=\prod_{i\ge1}(1-p^{-i})$.

**Claim.** Keep the original law of $\mathcal D$. Independently sample $r\ge0$ and an individual subspace $J\subset H$ with $y=\dim J$, $s=r+t-n+y\ge0$ by
$$
 \mathbf P(r,J)=g_\infty\,\frac{p^{-(r+t)(r+y)}}{g_r g_s}.
$$
Then the law of
$$
 \left(\mathcal D,\quad r+s+\dim((J\oplus J^\perp)\cap W_\Sigma)\right)
$$
has total variation distance $o(1)$ from that of $(\mathcal D,d_\chi)$. This is the same uncorrected output as for $|\Delta|>1$ in Theorem 12.6. For a trivial line the draft's separate correction involving $\bar\chi$ remains necessary.

The scope for elliptic curves over $\mathbf Q$ is concrete. Two distinct invariant lines yield a rational cyclic $p^2$-isogeny from $E/L$ to $E/M$ by composing the dual of the first quotient with the second. The kernel cannot be all $(E/L)[p]$ since the dual maps that subgroup onto $L\ne M$. The [Mazur–Kenku list as stated in Daniels–Lozano-Robledo–Najman–Sutherland, Theorem 4.4](https://alozano.clas.uconn.edu/wp-content/uploads/sites/490/2014/01/torsion_over_Q3_v38.pdf#page=8) leaves $p=3,5$. At $3$ the two distinct characters cannot both avoid $1,\omega$. At $5$ the missing pair is $\omega^2,\omega^3$. It occurs for the quadratic twist by $5$ of [11.a2](https://www.lmfdb.org/EllipticCurve/Q/11/a/2).

## 2. Why use two primes

Keeping one designated prime outside the chain lets its outgoing residue symbols randomize the labels elsewhere. The omitted prime then has a graph scalar and a relaxed local Selmer image that both depend on that prime. Assigning the scalar independently at that point would need a separate argument. Instead omit **two** primes and exploit the two opposite evaluations between them. A Cauchy–Schwarz comparison makes both graph scalars uniform for computing the restored state. It allows arbitrary functions of either single prime, including its own ramified localization data.

Before conditioning on surjectivity, make the cuts in [§§6.2–6.3](../../text/selmer/Selmer_Dichotomy.txt#L1808-L1958). Choose a fixed type $C_0$ of full projected order $p^a$, write $|C_0|=p^h$, $K_h=\mathbf Q(\zeta_{p^h})$, and use its first two interval positions. They exist with probability $1-o(1)$, have width two and are automatically effective. Label their marked primes $\mathfrak q_i\mid q_i$ for $i=0,1$, identified with degree-one primes of $K_h$ as in §6.2. Let $\eta_i$ denote the resulting conductor-$q_i$ character to $\mathbf Z/p^h$. Its projection is $\eta_i\bmod p^a$ because of the generator convention there.

Retain the occupied intervals and types and all marked factors except these two. Call these retained data $\mathcal B$. They specify
$$
 B=\Sigma\ \cup\ \{\text{other active good primes}\}.
$$
Record both individual vectors $v_i=(\eta_i(\mathrm{Fr}_r)\bmod p^a)_{r\in B}$. Given $\mathcal I=(\mathcal B,v_0,v_1)$ the two marked primes are still independent with their respective conditional laws. All old local conditions, including $W_\Sigma$, and $\mathcal D$ are now determined. Neither vector contains an evaluation at the other designated prime.

With both designated places unramified, write $P_L\subset Q_L$ and $P_M\subset Q_M$ for the strict and unrestricted spaces at $\Sigma$ using the old good conditions. Write $r=\dim P_L$, $J=\operatorname{im}(Q_L\to H)$. These are functions of $\mathcal I$ without observing either prime. Their joint law with $\mathcal D$ is the auxiliary law in Theorem 12.6 up to $o(1)$. To verify the change from one to two omissions, condition first on $\mathcal B$. The sum $v_0+v_1$ is asymptotically uniform by applying [Lemma 7.3](../../text/selmer/Selmer_Dichotomy.txt#L2325-L2369) to the first vector alone and using independence. Width two is automatic here. Randomizing the labels at $B$ gives the same auxiliary chain with two omitted positions, and changes the number of effective interval positions by at most two. The linear growth, initial bound and last fixed number of mixing steps in §12.7 are unchanged. The real state and $\mathcal D$ use only the sum of the two vectors. This argument gives their joint approximation after averaging over $\mathcal I$. It gives no assertion of mixing after fixing $\mathcal I$.

Truncate to $r\le R$ with arbitrarily small limiting loss. The dimensions of all four old spaces are then bounded in terms of $R,E,p$ by [equation (39)](../../text/selmer/Selmer_Dichotomy.txt#L4207-L4241). From now through the comparison, work with the **original** conditional laws given $\mathcal I$.

## 3. Graph coordinates and the data needed for restoring them

At $\mathfrak q_i$ choose the local embedding compatible with the marked prime of $K_h$. Choose a Frobenius lift $F_i$ with $\eta_i(F_i)=0$ and a tame inertia generator $\tau_i$ with $\eta_i(\tau_i)=1$, using surjectivity on inertia. These choices depend on the single mark only. In coordinates $(F_i,\tau_i)$ on each local cohomology plane the prescribed graph is $\{(b_i z,z)\}$. The [calculation in §7.4](../../text/selmer/Selmer_Dichotomy.txt#L2493-L2509) gives
$$
 b_0=c_0(\mathfrak q_0)+\bar\eta_1(\mathrm{Fr}_{q_0}),\qquad
 b_1=c_1(\mathfrak q_1)+\bar\eta_0(\mathrm{Fr}_{q_1}).
$$
Bars mean reduction modulo $p$. The functions $c_i$ are the known other conductor factors evaluated at the respective prime. The own conductor factor is zero on the chosen Frobenius lift. The local duality pairing between the $L$ and $M$ planes is a nonzero scalar $\kappa_i$ times the coordinate determinant, after choosing bases. Allow the scalar to depend arbitrarily on the single mark. These coordinates and scalars use no data from the other mark.

We need a bounded description of the dependence of the restored state on the two primes. The following construction avoids an extra ramification set depending on unknown primes.

1. Fix once and for all a finite set $T_0$ of good primes detecting every nonzero class of $H^1(G_{\mathbf Q,\Sigma\cup\{\infty\}},L)$ and of the analogous group for $M$. These are finite groups. Restriction to $G_{\mathbf Q(\mu_p)}$ is injective by prime-to-$p$ degree, and Chebotarev supplies a detecting split prime for each nonzero class. All primes in $T_0$ are outside the two chosen intervals for sufficiently large $X$.
2. The maps on the old strict spaces given by localizing at $T_0$ together with the old active primes are injective. A class vanishing there is unramified outside $\Sigma$ and vanishes at the fixed detecting set. Greedily retain a subset $T$ of at most $\dim P_L+\dim P_M$ primes with the same property. Fix choices using only $\mathcal I$.
3. Relax the $Q$ spaces also at $T$, writing the results $Q_L^*,Q_M^*$. Their dimensions remain bounded. Their dual strict spaces are zero by injectivity. By Poitou–Tate the further relaxation at $q_i$ therefore maps onto the one-dimensional local quotient by the unramified line. Choose $x_i$ on $L$ and $y_i$ on $M$ with inertia coordinate $1$ there. Choose the lifts from the old data and $\mathfrak q_i$ only. They are unramified at the other designated prime and outside the old support, $T_0$ and their own prime. The space on $L$ relaxed at $T$ and both new primes is
$$
 Q_L^*\ \oplus\ \mathbf F_p x_0\ \oplus\ \mathbf F_p x_1 .
$$
This follows by subtracting the two inertia coordinates. All ordinary good conditions away from these relaxations are unchanged.
4. Keep the localizations of a fixed basis of $Q_L^*$ at $\Sigma,T$ and record its unramified readings at each $q_i$. Keep also the localizations of $x_i,y_i$ at $\Sigma,T$ and at their own $q_i$, and $\kappa_i$. Apart from the old data, this is a bounded list of data from each single marked prime separately. The list takes only boundedly many values for fixed $R$ after choosing local bases, including at $T$. No equidistribution of these data is needed.
5. The remaining entries needed for the two graphs are $x_1(F_0)$ and $x_0(F_1)$. Reciprocity for $x_0,y_1$ yields
$$
 -\kappa_0 y_1(F_0)+\kappa_1 x_0(F_1)
       +\sum_{v\in\Sigma\cup T}\langle x_{0,v},y_{1,v}\rangle_v=0 .
$$
The old good conditions elsewhere are dual and the archimedean contribution is zero. Thus it suffices to add the two readings $Z(\mathfrak q_0;\mathfrak q_1)=(x_1(F_0),y_1(F_0))$. For fixed $\mathfrak q_1$ these are Frobenius readings of classes unramified at $q_0$ over $K_h$.

From this list and arbitrary graph scalars one imposes the old conditions at $T$, imposes the two graphs and computes the resulting strict dimension and image in $H$ by linear algebra. The dual image is its annihilator by Poitou–Tate. This proves the bounded description, including arbitrary dependence on each lift at its own prime.


## 4. Replacing both graph scalars

Test the restored state jointly with $\mathcal D$ against any function bounded by one. Given $\mathcal I$, expand its dependence on the two scalar inputs in the finite Fourier basis on $\mathbf F_p^2$, keeping the list in §3 fixed. The zero mode averages the graphs as two independent uniform scalars. Every other mode, after expanding bounded single-prime and $Z$ data into atoms and absorbing the phases from $c_i$, is a bounded sum of expressions
$$
 A=\mathbf E_{0,1}\, f_0(\mathfrak q_0) f_1(\mathfrak q_1)
 F(Z(\mathfrak q_0;\mathfrak q_1))
 e_p\!\left(u\bar\eta_1(\mathrm{Fr}_{q_0})+v\bar\eta_0(\mathrm{Fr}_{q_1})\right),
 \qquad (u,v)\ne(0,0),
$$
where $e_p(x)=\exp(2\pi i x/p)$, all test factors have modulus at most one and the expectation is conditional on $\mathcal I$. The number of terms is bounded solely in terms of the fixed data and $R$. In particular $f_0$ may involve an arbitrary ramified reading at $q_0$.

Apply Cauchy–Schwarz in the first variable to eliminate $f_0$, and take an independent copy $\mathfrak q'_1$ of the second variable under the same conditioning. Then
$$
 |A|^2\le \mathbf E_{1,1'}\left|\mathbf E_0
 F(Z(\mathfrak q_0;\mathfrak q_1))
 \overline{F(Z(\mathfrak q_0;\mathfrak q'_1))}
 e_p(uD+vK)\right|,
$$
where
$$
 D=(\bar\eta_1-\bar\eta'_1)(\mathrm{Fr}_{q_0}),\qquad
 K=\bar\eta_0(\mathrm{Fr}_{q_1})-\bar\eta_0(\mathrm{Fr}_{q'_1}).
$$
The two second-variable rational primes agree with probability $o(1)$ in total mass. Indeed by [Lemma 6.3](../../text/selmer/Selmer_Dichotomy.txt#L1880-L1958) the number of marks with each feasible recorded vector grows faster than any fixed power of $\log X$ off negligible exceptional histories. There are at most $\varphi(p^h)$ marks above each rational prime.

For $q_1\ne q'_1$ evaluate the inner expectation by the same lemma at the **first** marked prime. All the following fields are abelian $p$-extensions over $K_h$.

| Quantity read at $\mathfrak q_0$ | Source | Conjugation type over $\mathbf Q$ on the order-$p$ part |
|---|---|---|
| $D$ | the difference of the two conductor characters, restricted to $G_{K_h}$ | $1$ |
| $K$ | the radical $(q_1/q'_1)^{1/p}$ by the mark definition | $\omega$ |
| the two $L$ readings in $Z,Z'$ | restrictions of $x_1,x'_1$ | $L$ |
| the two $M$ readings in $Z,Z'$ | restrictions of $y_1,y'_1$ | $M$ |
| the conditioned vector $v_0$ | the old radicals $r^{1/p^a}$, $r\in B$ | $\omega$ |

For the cohomology classes, restriction to $G_{K_h}$ gives additive homomorphisms. Conjugating their arguments multiplies their values by the respective line character, by the cocycle identity. Hence their kernels are normal over $\mathbf Q$. The radical fields are normal over $\mathbf Q$ as well. Different types above have no common nonzero equivariant quotient. Indeed a common nonzero finite abelian $p$-quotient has a nonzero reduction modulo $p$, and the prime-to-$p$ subgroup of $\mathrm{Gal}(K_h/\mathbf Q)$ acts semisimply there with the indicated characters. This argument also separates a single type from the compositum of all the other types, by taking character projections for that prime-to-$p$ subgroup on the finite abelian $p$-groups.

The character defining $D$ has order $p$ after restriction because it ramifies at $q_1$ and $K_h$ is unramified there. The radical defining $K$ is independent of all the old radicals, by its fresh valuation $1$ at $q_1$ while the old fields are unramified there. Thus in the group model $D,K$ are two independent uniform values, even given the old vector and all four readings $Z,Z'$. The group expectation in the Cauchy–Schwarz bound is zero. This is where the two nontrivial lines and their distinction from $\omega$ are both used.

**Uniformity of the comparison.** The unconditioned test field for the four readings and two phases has degree at most $p^6$ over $K_h$. The old vector is handled by the Fourier projection in Lemma 6.3, one radical at a time. The fixed ramification set can be enlarged by $T_0$. The variable support consists solely of the old conductor and $q_1,q'_1$. Under the original joint law the conductor with $\mathfrak q_1$ replaced by $\mathfrak q'_1$ has the original marginal, since the copy is resampled conditionally on the actual vector and retained data. For a squarefree $d$ outside fixed support and these two conductor products $m,m'$,
$$
 \mathbf P(d\mid mm')
 \le \sum_{ef=d}\sqrt{\mathbf P(e\mid m)\mathbf P(f\mid m')}
 \ll_G 2^{\omega(d)}\sqrt{w_G(d)/d}\ll_G d^{-1/3}
$$
by [equation (16)](../../text/selmer/Selmer_Dichotomy.txt#L1850-L1883). The restrictions to bounded old states can be imposed as indicators of mass at most one. The support argument in Lemma 6.3 thus applies to the copied law. In detail, for each fixed degree bound $D_*$ over $\mathbf Q$ after one Fourier projection, take $\varepsilon<1/(12D_*)$. [Lemke Oliver–Smith, Theorem 1.9](https://arxiv.org/pdf/2405.08383#page=3) gives a dyadic exceptional cost $\ll Y^{\varepsilon-1/(3D_*)+o(1)}$ at discriminant $Y$ since $\Delta_U\ll d^{D_*}$ for supported fields. Sum above $\exp((\log X)^{\eta/3})$, where $\eta=1/20$ here. Every remaining bad subfield satisfies the size bound of [Theorem 6.7](https://arxiv.org/pdf/2405.08383#page=39) at either interval endpoint. The extensions over $K_h$ have odd $p$-power degree so there is no quadratic subextension. The bounded number of extra primes and the two conductor products give $\log\Delta\ll1+\log X$. The absolute interval error $\ll\exp(-c(\log X)^{\eta/2})$ absorbs division by the probability of the feasible vector, at least $p^{-a|B|}$ in this group model, with $|B|\le(\log\log X)^2+O(1)$.

Consequently the right hand side of the Cauchy–Schwarz bound tends to zero **after averaging over the retained data**, uniformly in the bounded tests above. Applying Cauchy–Schwarz once more to this outer average proves the same for the absolute first moment of $A$. Summing the bounded atom and Fourier expansions shows that the two graph scalars can be replaced by fresh independent uniforms for computing the restored state jointly with $\mathcal D$. This does not assert independence from the complete marked primes, which would be impossible.

## 5. Rejoining the chain

After that replacement, forget the auxiliary lists and lifts from §3. Given $\mathcal I$ draw $\mathfrak q_0$, impose the first independent uniform graph, then draw $\mathfrak q_1$ and impose the second. For each step the old $Q_L,Q_M$ have bounded dimensions on the truncation. Their independent basis classes restrict to a full product over $K_h$. Indeed $H^1(\mathrm{Gal}(K_h/\mathbf Q),L)$ and the corresponding group for $M$ vanish by the nontrivial scalar action of a central element. Restriction is injective. A proper image on either isotypic component would give a vanishing linear combination, and the two components are distinct.

The basis-reading fields have types $L,M$ and are disjoint from the old radical fields of type $\omega$. Thus the conditional uniformity in Lemma 6.3 gives the same two independent uniform localization functionals as in Theorem 12.6, including after the first graph has been imposed. The support at the second step now includes $q_0$, which is known. Crucially the second vector was prescribed only on $B$, and there is no condition involving its value at $q_0$ after replacement. The old marked-prime marginals are unchanged, so exceptional histories still have total mass $o(1)$.

These are precisely two further transitions of the stationary chain [in the proof of Theorem 12.6](../../text/selmer/Selmer_Dichotomy.txt#L4302-L4390). Its input state already has the claimed law jointly with $\mathcal D$ to $o(1)$, and the kernel preserves that law. Let the dimension cutoff grow after the limit in $X$. Restoring both primes yields the claim. Imposing surjectivity costs $o(1)$ by §6.2.

For completeness the normalizing constant follows by taking a uniform linear map $H\to\mathbf F_p^{r+t}$ at fixed $r$. The probability its kernel is a specified $J$ equals $p^{-(r+t)y}g_{r+t}/g_s$. Summing the proposed weights over $J$ therefore leaves $g_\infty p^{-r(r+t)}/(g_rg_{r+t})$. The sum over $r$ is one by splitting each integer partition at its largest rectangle with $r$ rows and $r+t$ columns. The two remaining partitions have at most $r$ rows and at most $r+t$ columns respectively. Evaluation of their generating series at $1/p$ gives the identity.


## 6. Extracting a zero-dimension probability

For any self-annihilating $W=W_\Sigma$ write $Z=\operatorname{pr}_H W$, $l=\dim Z$. Then $W\cap H^\vee=Z^\perp$ and $W$ induces an alternating form $A$ on $Z$ by evaluating the second coordinate of a lift on $Z$. For $U=J\cap Z$,
$$
 \dim((J\oplus J^\perp)\cap W)
 = n-\dim(J+Z)+\dim\operatorname{rad}(A|_U).
$$
Indeed the first-coordinate image is exactly the radical, because an extension of the given form-value functional on $Z$ can be required to vanish on $J$ exactly when it vanishes on $U$. The kernel is $(J+Z)^\perp$.

Since $d=r+s+\dim((J\oplus J^\perp)\cap W)$, zero requires $r=s=0$, $y=n-t$, $J+Z=H$, and $A|_U$ nondegenerate. For each nondegenerate $(l-t)$-dimensional subspace $U$ of $Z$, there are $p^{t(n-l)}$ choices of $J$ with these constraints, by counting complements of $Z/U$ in $H/U$. Thus the model probability at fixed local data is
$$
 \boxed{g_\infty\,p^{-t(l-t)}
 \#\{U\subseteq Z:\dim U=l-t,\ A|_U\ \text{nondegenerate}\}} .
$$
It is zero for $l<t$ and equals $g_\infty$ for $l=t$. As usual the total variation conclusion holds jointly, and therefore conditionally on any fixed event of asymptotically positive probability.

## 7. An explicit cyclic quintic prediction

Take $E=[0,1,1,-258,-2981]$, [LMFDB 275.b2](https://www.lmfdb.org/EllipticCurve/Q/275/b/2), $G=C_5$ and $\ell$ the identity. The listed mod-$5$ image is `5Cs.1.3`. Directly reducing the displayed adelic generators gives a cyclic image generated by
$$
 \begin{pmatrix}4&0\\1&3\end{pmatrix},\qquad
 \det=2\bmod5 .
$$
Thus $L=\omega^2$, $M=\omega^3$. Here $\Sigma=\{5,11\}$. At $5$ neither line nor its Tate dual is trivial, so local Euler characteristic gives $\dim H^1(\mathbf Q_5,L)=1$. At $11$ both are trivial and $\dim H^1(\mathbf Q_{11},L)=2$. The even character $L$ contributes one at infinity to $t$, and the place $11$ contributes one. Therefore $n=3,t=2$. Only $l=2$ gives a positive zero-dimension probability. For $l=3$ the required one-dimensional alternating form would be degenerate.

**The projection at $5$ has rank zero for every local character.** Let $F/\mathbf Q_5$ be the compositum of the quadratic field generated by $\sqrt5$ and the cyclic field of the prescribed character. Over $F$ the curve becomes [11.a2](https://www.lmfdb.org/EllipticCurve/Q/11/a/2), of good ordinary reduction at $5$. For example its reduction has five points and $a_5=1$, computed from $y^2+y=x^3-x^2-10x-20$ modulo $5$. The cyclotomic twist also becomes a split product. The $\pi$-Kummer map there is the ordinary $5$-Kummer map up to scalar by the elementary divisors of multiplication by $\zeta_5-1$. Under this identification $L|_{G_F}$ is the étale quotient of the ordinary residual representation. Indeed $F$ has degree $2$ or $10$ and does not contain $\mu_5$. The nontrivial inertia line is $M|_{G_F}=\omega|_{G_F}$, and the reduction quotient is trivial. For a division point of any local point, its inertia differences reduce to zero by good reduction. Hence the projection of every restricted Kummer class to $L$ is unramified. The quadratic involution acts by $-1$ on $L$, and acts trivially by conjugation on the unramified quotient of $G_F$. Thus the unramified subspace has no invariant vector. Restriction to $F$ on $H^1(\mathbf Q_5,L)$ is injective because that involution is central in $\mathrm{Gal}(F/\mathbf Q_5)$ and acts by $-1$. This proves the vanishing of the projection.

**The rank at $11$ is two for the trivial local character and one otherwise.** For the trivial character, use the ordinary $5$-Kummer condition. The curve is split multiplicative of type $I_5$. Under Tate uniformization every Kummer class lands in the toric line $\mu_5$, by taking a fifth root of a representative. The local image has dimension two since $V$ is trivial here. The toric line differs from $M$. Indeed quotient by the toric subgroup would give type $I_{25}$ by [Dokchitser–Dokchitser, Theorem A.1](https://arxiv.org/pdf/1208.5519#page=19), whereas the two rational degree-five quotient curves [275.b1](https://www.lmfdb.org/EllipticCurve/Q/275/b/1) and [275.b3](https://www.lmfdb.org/EllipticCurve/Q/275/b/3) each have type $I_1$. Hence projection to $L$ is an isomorphism on this toric-line cohomology.

For a nontrivial local character, choose a local element on which its value is $1$. The untwisted representation is trivial modulo $5$ on the entire local group. On the twisted lattice the difference of this element from the identity is $\pi$ times an invertible matrix since $v_\pi(5)=4$. All differences are divisible by $\pi$. The local invariants in the divisible twist are consequently exactly its $\pi$-kernel. The residual Kummer image is the connecting image of these invariants since the infinite local Kummer condition is zero away from $5$. Dividing the difference cocycles by $\pi$ and reducing gives exactly the local character times $V$, up to sign. Its projection to $L$ is one-dimensional. This covers unramified nontrivial characters too.

Combining the local ranks, $l=2$ exactly when $11$ splits in the cyclic field. The conductor mass gives probability $11/(11+4)$ of being unramified at $11$ by the Euler factor $1+4/11$ in [§6.2](../../text/selmer/Selmer_Dichotomy.txt#L1808-L1864). Conditional on this event its Frobenius value is uniform up to $o(1)$ by the old-vector comparison of §2. There is no restriction at $5$. Consequently the proposed limit is
$$
 \lim_{X\to\infty}\mathbf P(d_\chi=0)
 =\frac{11}{75}\prod_{j\ge1}(1-5^{-j})
 =0.1115154767\ldots .
$$
Conditional on splitting at $11$ the value is $0.7603327958\ldots$. Each field has four markings, all giving the same vanishing event. For cyclic quintic fields the discriminant is the fourth power of the conductor, so the same limits hold in discriminant order. Vanishing gives a zero twist Selmer module by Nakayama. The rational isogeny decomposition gives stability of Mordell–Weil rank and of the $5^\infty$-Selmer corank. Only finitely many prime-degree fields with stable rank can add new points by [All Degrees §4](../../text/degrees/All_Degrees.txt#L204-L224). Thus the number $0.1115154767\ldots$ is a proposed **lower bound on the liminf** for equality of point groups. The exact density for that event remains open here. The [follow-up review](review-split.md) gives direct calculations for the two residual lines. A [separate fourth-layer proposal](split-fourth.md) attempts a stronger lower bound under additional assumptions.

## 8. Review priorities

The most sensitive step is the comparison of the actual ramified lifts with two fresh graph scalars, especially the order of conditioning in §§3–5. Verify independently that the old data fix both individual outgoing vectors without a cross condition, that the auxiliary set $T$ comes only from old or fixed support, and that the reciprocity identity recovers the reverse reading with the correct local scalar. The numerical example uses the database identifications of the two neighboring curves and their reduction types. The finite check in [split_boundary.py](../../checks/selmer/split_boundary.py) with its sibling [plane_weights.py](../../checks/selmer/plane_weights.py) confirms the character projections, local scalar identity and zero-count formula for all 312 maximal isotropics in dimension six over $\mathbf F_5$, checking 19,968 intersections. The scripts do not certify the analytic estimates or global duality.


### Lean and comparison scope

The standalone [SplitBoundary.lean](../distribution/ECPoints/SplitBoundary.lean) uses Lean 4.19.0 and Mathlib at that release. It passed `lake env lean -DwarningAsError=true`. The six principal declarations in `ECPoints.SplitBoundary` report only `propext`, `Classical.choice` and `Quot.sound`. The input `SelfDual W` equates membership with orthogonality under the hyperbolic symmetric pairing. `mem_radical`, `dimension` and `zero_criterion` prove the projected radical, the rank formula and the vanishing criterion in §6. `zero_iff_small_sum`, `split_zero` and `split_zero_count` treat the case $n=t+1$ over fields with $2\ne0$. In particular the last theorem counts the admissible lines over a finite field. There are $|\mathbf k|^t$ when the local image has dimension $t$ and zero otherwise. The arithmetic identification of that image, the analytic law and the limiting constant are outside those declarations.

For comparison [Keliher–Park, Theorem 1.1](https://arxiv.org/pdf/2607.01126#page=2) assumes ERH and a residual image containing $\mathrm{SL}_2$. [Ray, Theorems A–B](https://arxiv.org/pdf/2109.00830#page=2) concern rank-zero curves, infinitely many extensions and large sets of varying primes. Neither cited theorem supplies this split-image residual law for fixed $p=5$. This targeted comparison leaves priority open.

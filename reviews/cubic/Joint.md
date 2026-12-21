# Joint Selmer fluctuations in dihedral families with a fixed quadratic field

**Research proposal for independent review.** The statements below are proposed theorems with proofs. All constants may depend on the prime, the quadratic field and the finite list of elliptic curves. The proposed proof seeks to avoid any unproved analytic hypothesis. The prime sampling and the transfer to field order need independent scrutiny. No finiteness conjecture for Tate–Shafarevich groups is used.

## Abstract

Let $p$ be odd and fix a quadratic field $K$. We study elliptic curves over $\mathbb Q$ along the same degree-$p$ fields with dihedral closure and quadratic subfield $K$. For every fixed list with irreducible residual representations, we give a joint Gaussian law for the $p$-Selmer dimensions and the dimensions of Tate–Shafarevich $p$-torsion, with covariance computed in the joint finite Galois image. The assertion extends to truncated logarithmic orders, convergence of exponential transforms, the normal closures and fixed local specifications. The auxiliary Selmer dimensions controlling rank gains have bounded exponential moments of every fixed order. A single argument covers the case in which no permitted ramification prime has a one-dimensional Frobenius fixed space. The main device is to read the effect of the remaining primes on a new local condition only after choosing the new prime.

## 1. Statements

Fix an odd prime $p$, a quadratic field $K/\mathbb Q$ with character $\eta$, and $E_1,\ldots,E_s/\mathbb Q$ with $V_i=E_i[p]$ irreducible over $\mathbb F_p$. The $E_i$ need not be distinct. Let $L$ run uniformly over degree-$p$ fields up to isomorphism with $|\operatorname{Disc} L|\le X$, whose normal closure $F$ has group $D_{2p}$ of order $2p$ and quadratic subfield $K$. Write $C=\operatorname{Gal}(F/K)$ and choose a reflection $\tau$ fixing $L$.

Put $T=\log\log X$. Write $\omega$ for the mod-$p$ cyclotomic character, $\delta=\omega\eta$, and
$$
 G=\operatorname{Gal}\big(K\mathbb Q(V_1,\ldots,V_s)/\mathbb Q\big),\qquad
 w_i(g)=\dim_{\mathbb F_p} V_i^g.
$$
Both $\omega$ and $\eta$ factor through $G$ by the Weil pairing. Define
$$
 \mu_i=(p-1)\mathbb E_G[1_{\delta=1}w_i],\qquad
 \Sigma_{ij}=(p-1)\mathbb E_G[1_{\delta=1}w_iw_j].                 \tag{1}
$$
The average uses the uniform measure on the actual joint image. In particular no product assumption on division fields enters (1).

For a number field $D$, use the discrete groups
$$
 U_i(D)=\operatorname{Sel}_{p^\infty}(E_i/D),\qquad
 B_i(D)=\mathrm{Sha}(E_i/D)[p^\infty],\qquad
 B_i^{\rm red}(D)=B_i(D)/B_i(D)_{\rm div}.
$$
The subscript denotes the maximal divisible subgroup. Write $s_i(D)$ for the $\mathbb Z_p$-corank of $U_i(D)$.

**Theorem 1.** For each $i$ choose one of $U_i,B_i,B_i^{\rm red}$, say $P_i$, one of $D_i=L,F$, and positive integers $a_i=a_i(X)=o(\sqrt T)$. Set
$$
 Z_i=\frac{1}{c(D_i)}\log_p\#P_i(D_i)[p^{a_i}],
 \qquad c(L)=1,\quad c(F)=2.
$$
Then
$$
 \frac{Z-T\mu}{\sqrt T}\ \Longrightarrow\ \mathcal N(0,\Sigma).
                                                               \tag{2}
$$
All mixed moments converge. The exponential transforms converge locally uniformly for $z\in\mathbb C^s$ to $\exp(z^t\Sigma z/2)$. The limiting Gaussian may be singular. For $a_i=1$ the first choice gives the ordinary $p$-Selmer dimension divided by $c(D_i)$. The assertions remain true after conditioning on any realizable fixed list of local completions, and also with the discriminant cutoff on $F$ in place of $L$.

For a single curve put $R=\operatorname{Res}_{F/K}E$ and $J=\ker(R\xrightarrow{N}E)$, with $N$ the trace. On $J$ a generator $\sigma$ of $C$ acts as $\zeta_p$, and we put $\pi=\sigma-1$. Define
$$
 d(E,F)=\dim_{\mathbb F_p}\operatorname{Sel}_{\pi}(J/K).
$$

**Theorem 2.** In the same families, for every fixed $\lambda>0$,
$$
 \limsup_{X\to\infty}\mathbb E\exp\!\left(\lambda\sum_i d(E_i,F)\right)<\infty . \tag{3}
$$
In particular the same holds for the sum of $p^\infty$-Selmer corank gains and for the sum of Mordell–Weil rank gains, over either $L$ or $F$.

The proof has no estimate uniform in $K$, no assertion of minimal corank in a prescribed parity, and no control of the full order of $B_i^{\rm red}$ as the truncation is removed. Uniformly bounding the number of generators is compatible with arbitrarily long finite cyclic factors.


### Context and prior overlap

[**Cohen–Morra, Theorem 1.1**](https://arxiv.org/pdf/1003.1869#page=2) and [**Cohen–Thorne, Theorem 7.3 and Corollary 7.5**](https://arxiv.org/pdf/1609.09153#page=22) treat fixed-resolvent field counts. [**Mazur–Rubin, §§3–5 and Appendix A**](https://arxiv.org/pdf/math/0512085#page=7) supply the cyclotomic constituent, self-duality and local norm comparison. [**Brau, Proposition 5.2**](https://arxiv.org/pdf/1401.3304#page=12) and [**Paterson, Lemmas 4.7–4.11**](https://arxiv.org/pdf/2106.02486#page=17) are precedents for invariant Selmer groups and local norm sums. A distributional precedent is [**Morgan–Paterson, Theorem 1.1 and Corollary 6.7**](https://arxiv.org/pdf/2011.04374#page=2) on quadratic twists over a fixed quadratic field. [**Keliher–Park, Theorems 1.1–1.2**](https://arxiv.org/pdf/2502.05705#page=2) use a fan ordering, an admissible quadratic resolvent disjoint from the 3-division field, and a large image. Their [**prime cyclic theorem**](https://arxiv.org/pdf/2607.01126#page=2) concerns a different family and assumes ERH.

This note builds on proposals in the [**ecpoints** repository at f019efa](https://github.com/KyleJKistner/ecpoints/tree/f019efa55ef629ac9f5ed942a178de7f2cc2b8b0). In particular [**Pure Cubic, §8**](../../text/cubic/Pure_Cubic.txt#L774-L872) treats the full-image pure cubic case, [**Cubic Growth, §§8.1–8.4**](../../text/cubic/Cubic_Growth.txt#L637-L857) includes proper-image pure cubic proposals, and [**Dihedral Layers, §§2, 5 and 8.2**](../../text/extensions/Dihedral_Layers.txt) already proposes the single full-image discriminant law and truncations for all odd $p$. Its further claims concern higher precision. [**Selmer Dichotomy, §7.3**](../../text/selmer/Selmer_Dichotomy.txt#L2380-L2456) uses a spanning test for two-dimensional localizations in an abelian replacement law. Here we treat arbitrary irreducible residual images at every fixed resolvent, joint statistics including entangled representations, and exponential integrability. We expose actual local data adaptively and bound the first and later torsion layers directly. We do not invoke a common matrix, the higher comparisons in those drafts or any unpublished arithmetic distribution theorem. Priority beyond these comparisons remains open.

## 2. A parametrization with independent choices of inertia

Let $A=\mathbb F_p(\eta)$, $B=\mathbb F_p(\delta)=A^\vee(1)$ and $H=K(\mu_p)$. For a finite set of places $S$ containing $\infty$, the primes over $p$, the bad primes of all curves and those dividing $\operatorname{Disc}K$, put
$$
 H_S(D)=H^1(G_{\mathbb Q,S},D),\qquad
 \mathcal L_S(D)=\bigoplus_{v\in S} H^1(\mathbb Q_v,D).
$$
Here $G_{\mathbb Q,S}$ is the Galois group of the maximal extension unramified outside $S$. Enlarge $S$ to include any desired fixed local specifications. The images of $H_S(D)$ and $H_S(D^\vee(1))$ under localization are exact annihilators under the sum of local Tate pairings. We use this form of Poitou–Tate throughout, also over $K$. See [**Česnavičius, Proposition 4.10(b)–(c)**](https://arxiv.org/pdf/1410.2621#page=20). All coefficient groups have order invertible off $S$. Real-place cohomology contributions in degree one vanish by oddness.

Enlarge $S$ once more so that localization is injective for both $A,B$. Indeed $H_S(D)$ is finite by the bounded degree and ramification of the cocycle fields. Restriction to $G_H$ is injective on cohomology since $[H:\mathbb Q]$ is prime to $p$. A nonzero class therefore gives a nonzero homomorphism there. Chebotarev supplies a detecting prime splitting in $H$ for each nonzero class. Add the finitely many primes so obtained. A class locally zero at the new primes is unramified there, proving injectivity for the enlargement and every subsequent enlargement.

Nonzero classes in $H^1(\mathbb Q,A)$ modulo nonzero scalars parametrize our $L$. Indeed restriction to $K$ identifies these classes with anti-invariant additive characters of $G_K$ by inflation–restriction. Each nonzero character cuts out a cyclic degree-$p$ extension of $K$ inverted by conjugation. The resulting dihedral group has conjugate reflection subgroups. Conversely its kernel over $K$ determines the character up to a scalar. Count nonzero classes with $p-1$ markings per field. The zero class may be included in intermediate counts at negligible cost.


**Lemma 3.** For a finite set of primes $U$ outside $S$ there is an exact sequence
$$
 0\to H_S(A)\to H_{S\cup U}(A)\to
 \bigoplus_{q\in U} H^1(\mathbb Q_q,A)/H^1_{\rm ur}(\mathbb Q_q,A)\to0.       \tag{4}
$$
The quotient at $q$ is one-dimensional exactly for $\delta(q)=1$ and zero otherwise. The same sequence holds on interchanging $A$ and $B$, with the corresponding dual eligibility condition.

*Proof.* The annihilator of the image in the right side, viewed locally as zero at $S$ and unramified at $U$ on the dual side, comes by duality from $H_{S\cup U}(B)$. Such a class belongs to $H_S(B)$ and vanishes by injectivity. The local quotient is dual to unramified $B$-cohomology, namely $B/(\operatorname{Fr}_q-1)B$. This also proves the other assertions. $\square$

Call primes outside $S$ with $\delta(q)=1$ eligible. Fix a left inverse $P:\mathcal L_S(A)\to H_S(A)$ to localization. For each nonzero inertia slot $a$ at $q$, let $\alpha_{q,a}\in H_{S\cup\{q\}}(A)$ be the unique lift with $P(\operatorname{loc}_S\alpha_{q,a})=0$. By (4) a marked class is uniquely
$$
 \kappa=\kappa_0+\sum_{q\mid n}\alpha_{q,a_q},
 \qquad \kappa_0\in H_S(A),                                      \tag{5}
$$
where $n$ is squarefree on eligible primes. In the auxiliary **support order** $n\le Y$ the weight is $(p-1)^{\nu(n)}$, with $\nu$ the number of distinct primes. Given $n$, the inertia slots are independent uniforms on their $p-1$ nonzero values and the base class is independently uniform.

We use the following description of the local data of one summand. Let $q\notin S\cup U$ be eligible. Identify its slot with a scalar $a$ by pairing against an unramified $B$-class of Frobenius value one. For a basis of $H_{S\cup U}(B)$ the list
$$
                 a\,y(\operatorname{Fr}_q) \qquad(y\text{ in this basis})       \tag{6}
$$
is equivalent to $\operatorname{loc}_{S\cup U}\alpha_{q,a}$. Indeed it gives the negative pairings of this tuple with the dual global classes, by reciprocity. Two tuples giving the same pairings differ by a global class on $S\cup U$. It is unramified at $U$, belongs to $H_S(A)$ and is killed by $P$, so it is zero. This proves the equivalence even for summands at different primes. The length of the list is $O_S(1+|U|)$ by (4). For a conjugating element $h$, the value $y(\operatorname{Fr}_q)$ changes by $\delta(h)$ because $\delta(q)=1$. Transport the marking by $\delta(h)^{-1}$. The contraction (6) is then invariant.

Every prime in the support is tamely totally ramified in $L$, since the inertia group acts as a $p$-cycle. Hence, with $v=\operatorname{loc}_S\kappa$,
$$
 |\operatorname{Disc} L|=c(v)n^{p-1},\qquad
 |\operatorname{Disc} F|=c'(v)n^{2(p-1)}.                           \tag{7}
$$
The positive functions $c,c'$ on the finite local space are determined by the local permutation actions. A local coboundary conjugates the action, so the cohomology class suffices. We establish the order transfer in §4.

## 3. Support estimates

Write $m=|\operatorname{im}\delta|$, $\ell=(p-1)/m$. The image of $\omega$ on $G_K$ has index at most two. Thus $\ell=1$ except when $K$ is the quadratic subfield of $\mathbb Q(\mu_p)$ and $p\equiv3\bmod4$, when $\ell=2$. In the latter calculation $\delta=\omega^{(p+1)/2}$. Let $a(n)$ be the squarefree support weight of (5), zero elsewhere, and set $A_0(Y)=\sum_{n\le Y}a(n)$.

**Lemma 4.** For some $\theta>0$ and polynomial $Q$ of degree $\ell-1$ with positive leading coefficient,
$$
 A_0(Y)=YQ(\log Y)+O(Y^{1-\theta}).
$$
Moreover, for squarefree $r$,
$$
 \Pr(r\mid n)\ll \frac{(p-1)^{\nu(r)}}r.                             \tag{8}
$$

*Proof.* Factor the Dirichlet series as
$$
 \prod_{\delta(q)=1,\ q\notin S}(1+(p-1)q^{-s})
 =\zeta(s)^\ell \prod_{\substack{\psi\in\widehat{\operatorname{im}\delta}\\\psi\ne1}}
 L(s,\psi\circ\delta)^\ell\,G_0(s).
$$
The equality of linear terms off $S$ follows by character orthogonality, so the last product is absolutely convergent for $\Re s>1/2$. The coefficient of the pole is positive by nonvanishing at one of nonprincipal Dirichlet $L$-functions and the local factors on the real axis.


Here are elementary error details. For the convolution of $b\ge1$ nonprincipal character sequences, split each tuple according to its first largest factor. The product of the other $b-1$ factors is $\le Y^{1-1/b}$. Their number is $O_b(Y^{1-1/b}(1+\log Y)^b)$ by the divisor bound for sums, and the remaining character sum on an interval is bounded. For $b=1$ use bounded partial sums directly. After convolution with the coefficients of $G_0$, the coefficients $h$ of the factor besides $\zeta^\ell$ satisfy
$$
 \sum_{j\le Y}h(j)\ll Y^{1-\theta_0},\qquad
 \sum_{j\le Y}|h(j)|\ll Y(1+\log Y)^b
$$
for some $\theta_0>0$, also if $b=0$ by absolute convergence. Apply the hyperbola decomposition at $\sqrt Y$ to $h*d_\ell$, where $d_\ell$ has series $\zeta^\ell$. In the range $j\le\sqrt Y$ use the summatory formula for $d_\ell$ with error $O(\sqrt{Y/j})$, from the ordinary divisor hyperbola if $\ell=2$. This costs $O(Y^{3/4}(1+\log Y)^b)$. The tails in the main coefficients $\sum h(j)/j$ and $\sum h(j)\log j/j$ cost $O(Y^{1-\theta_0/2}(1+\log Y))$ after multiplication by the main factors. Summing the complementary range first in $j$ gives the same type of power saving by the first bound. Shrink $\theta$ to absorb logarithms. Finally (8) follows from $a(r)A_0(Y/r)/A_0(Y)$ as an upper bound. $\square$

Put $T_Y=\log\log Y$. For any nonnegative function $f$ on primes bounded by a fixed constant $D$, possibly depending on $Y$, we have the uniform estimate
$$
 \mathbb E \prod_{q\mid n} f(q)
 \ll_D \exp\left(\sum_{\substack{q\le Y,\ q\notin S\\\delta(q)=1}}
                   \frac{(p-1)(f(q)-1)}{q}\right).                   \tag{9}
$$
To see this, put $b(n)=a(n)\prod_{q\mid n}f(q)$. For $n>\sqrt Y$ multiply by $2\log n/\log Y$. Expanding $\log n$ and summing over the extracted prime uses $\sum_{q\le t}b(q)\log q\ll_D t$ by Chebyshev. This part of $\sum b(n)$ is bounded by $O_D(Y/\log Y)\sum_{j\le Y} b(j)/j$. For the smaller $n$ replace $Y/\log Y$ by $\sqrt Y$. Bound the latter harmonic sum by its Euler product and use Lemma 4 together with
$$
 \sum_{q\le Y,\ \delta(q)=1,\ q\notin S}\frac{p-1}{q}
      =\ell T_Y+O(1).
$$
We use throughout the corresponding fixed-field estimate for any class function $b$ on a fixed finite Galois group $G'$,
$$
 \sum_{q\le Y,\ q\ {\rm unramified}} b(\operatorname{Fr}_q)/q
     =\mathbb E_{G'} b\cdot T_Y+O_b(1),                             \tag{10}
$$
by effective Chebotarev and partial summation. It also follows from the fixed-field case of [**Lemke Oliver–Smith, Theorem 6.7**](https://arxiv.org/pdf/2405.08383#page=39).

## 4. Transfer to field order and local conditioning

**Lemma 5.** For every $v\in\mathcal L_S(A)$ and every function $|f(n)|\le1$,
$$
 \mathbb E\big[f(n)\,1_{\operatorname{loc}_S\kappa=v}\big]
  =\frac{\mathbb E f(n)}{|\mathcal L_S(A)|}
       +O((\log Y)^{-c_0})                                         \tag{11}
$$
for some $c_0>0$ independent of $f$.

*Proof.* Conditional on the base class, the orientation sum of (5) lies locally in $\ker P$. Extend a nonzero linear functional there to $\mathcal L_S(A)$ by composing with $1-\operatorname{loc}_S P$. The extension annihilates the image of $H_S(A)$, so Poitou–Tate represents it by a nonzero $y\in H_S(B)$. Its restriction to $G_H$ is nonzero. Hence the eligible primes with $y(\operatorname{Fr}_q)\ne0$ have positive density by fixed-field Chebotarev. For every such prime dividing $n$, averaging over its nonzero mark multiplies the Fourier coefficient by $-1/(p-1)$, by (6). The mean absolute value after averaging the marks is $O((\log Y)^{-c_0})$ by (9) with $f(q)=1/(p-1)$ on the detecting primes and one elsewhere. Fourier inversion on the fixed finite space and the independent uniform base class prove (11). $\square$

It follows that the local vector among marked fields in discriminant order has limiting weights proportional to $c(v)^{-1/(p-1)}$, or $c'(v)^{-1/(2(p-1))}$ for closure ordering. A list of specified completions is a union of the corresponding local events, stable under rescaling the marking. For each such vector (7) imposes the support cutoff $Y=(X/c(v))^{1/(p-1)}$ or the analogous closure cutoff. In every case $T_Y=T+O(1)$. Thus bounded support statistics have the same limits after conditioning and order transfer, with these cutoffs. Uniform upper bounds on expectations of nonnegative quantities transfer by division by the limiting positive local mass at each cutoff. This distinction will allow unbounded observables in (2) and (3).


## 5. Residual arithmetic

Fix one $E$, write $\rho$ for its action on $V=E[p]$, and let
$$
 V_+=V,\qquad V_-=V\otimes\eta,\qquad
 \Gamma=\operatorname{im}(\rho,\eta),\qquad H_0=K\mathbb Q(V).
$$
For either sign $V_\pm$ is simple with scalar commutant. Indeed complex conjugation has distinct eigenvalues $1,-1$. A commuting nonscalar endomorphism would preserve its two eigenlines and give two invariant eigenspaces. The same argument applies to the twist.

**Lemma 6.** For either sign, $H^1(\Gamma,V_\pm)=0$, and there is $\gamma\in G_H$ such that $\rho(\gamma)-1$ is invertible. Also $E(F)[p]=0$ for every field under consideration.

*Proof.* If $p\mid|\Gamma|$, the image on $V$ contains a transvection. Irreducibility supplies a conjugate with another fixed line. In the basis of these lines their powers generate both elementary subgroups, hence $\mathrm{SL}_2(\mathbb F_p)$. The transvections lift with $\eta=1$ by taking $(p+1)$st powers of any lifts. Thus $(-I,1)$ is central in $\Gamma$, kills first cohomology by the usual scalar argument and lifts to a suitable $\gamma$.

Otherwise averaging kills the cohomology. The image of $G_H$ on $V$ is nontrivial, since an abelian image would preserve the two complex-conjugation eigenspaces. A nonidentity element of this prime-to-$p$ group has determinant one and is semisimple, hence has no eigenvalue one. In either case $E(K)[p]=0$. A nonzero $C$-stable space $E(F)[p]$ would have a nonzero $C$-fixed vector by the $p$-group property, a contradiction. $\square$

Over $K$, the cyclotomic constituent $J$ of §1 is the connected trace kernel, with the integral augmentation lattice of $\mathbb Z[C]$. Write $\mathcal O=\mathbb Z_p[\zeta_p]$. The action of $\sigma$ on $J$ factors through this cyclotomic ring on $p$-primary groups. Under $J\hookrightarrow R$ one has $J[\pi]=E[p]$ diagonally. The Kummer image for $\pi$ at $v$ of $K$ gives a self-annihilating local condition on $V$. These statements are [**Mazur–Rubin, Theorem 3.4, Remark 4.2 and Proposition 4.4**](https://arxiv.org/pdf/math/0512085#page=8). In particular the self-duality here uses their Appendix A and is not automatic from a chosen polarization of $J$.

The local condition is invariant under the reflection, exchanging places as necessary. Indeed $\sigma\mapsto\sigma^{-1}$ preserves the ideal of $\pi$, and the diagonal identification is equivariant. It depends only on the local class of $\kappa$. The local cyclic algebra over $K_v$ and its trace kernel are determined by the restriction of the character, with a change of generator preserving the Kummer image. In particular locally cohomologous representatives give identical conditions.

On summing over places above each rational prime, descent splits the cohomology into the two eigenspaces on $V_+$ and $V_-$. This is restriction and the quadratic-twist restriction isomorphism, since 2 is invertible. The two summands are orthogonal for the sum of local pairings. Each restricted pairing is twice the one over $\mathbb Q_q$ by corestriction, including at a split pair. Hence the induced conditions on each sign separately are self-annihilating. If their Selmer dimensions over $\mathbb Q$ are $d_+,d_-$, then $d=d_++d_-$.

At $q\notin S$ not dividing $n$, these are the unramified conditions. At $q\mid n$, the new conditions are transverse to the unramified ones. Indeed [**Mazur–Rubin, Proposition 5.2 and Lemma 5.5**](https://arxiv.org/pdf/math/0512085#page=10) identify the intersection over $K_v$ with the local norm subgroup modulo $pE(K_v)$, and for good totally ramified degree $p$ away from $p$ this subgroup is zero modulo $p$. In the unramified case the full ordinary Kummer condition is recovered. Descent preserves both statements. At eligible primes the two widths coincide. For $\eta(q)=1$ this is immediate. For $\eta(q)=-1$ eligibility gives determinant $-1$, so the eigenvalues $1,-1$ occur together or neither occurs. Thus both unramified local conditions have dimension $w(q)$, the ordinary Frobenius width. The ambient space has dimension $2w(q)$ by duality. Width zero needs no further data.

Changing a single positive-width condition alters the corresponding global dimension by at most $w$. More precisely, use the relaxed global group with no condition there. Its local image is isotropic by reciprocity because all other imposed conditions are isotropic. If the old global space surjects onto the unramified local condition, this image equals the unramified condition, which is its own annihilator. Imposing **any** transverse replacement then cuts the old space down to the strict kernel and drops its dimension by exactly $w$. For the general bound compare both spaces to this strict kernel. These facts apply also to partial sets of local conditions assembled during exposure.

Finally
$$
 d_\pm\le C_1+2\nu(n)                                               \tag{12}
$$
by starting with unramified conditions everywhere outside $S$. The initial space lies in the fixed finite $H_S(V_\pm)$. The same proof gives the bound with $\nu(n)$ replaced by the number of positive-width conditions already imposed.


## 6. Marked prime sampling after previous local readings

We need a conditional estimate uniform across the histories used below. Fix $0<\gamma<1$, $D_1>1$, both independent of $Y$. Partition
$$
 [\exp((\log Y)^\gamma),Y^{1/4}]
$$
into consecutive intervals with endpoint ratio $1+(\log Y)^{-D_1}$, discarding a final incomplete interval. Make three cuts. Require $\nu(n)\le T_Y^2$, at most one support prime per interval, and that replacing every occupied prime in the intervals by its upper endpoint still leaves product at most $Y$. For every fixed $A_1>0$ the discarded probability is
$$
 O_{A_1}((\log Y)^{-A_1})+
 O\!\left((1+T_Y)^2(\log Y)^{-D_1}\right).                           \tag{13}
$$
The first cut follows from (9) with constant $f>1$. For collisions use (8) on pairs, summing the reciprocal of other integers in the interval of a prime $q$, which costs $O((\log Y)^{-D_1}+1/q)$. For the last cut use Lemma 4 at $Y$ and $Y/(1+(\log Y)^{-D_1})^{T_Y^2}$. The power saving there permits arbitrary fixed $D_1$.

Select every positive-width support position in the intervals for this one curve. Record the occupied intervals with widths, all nonselected marked factors, and the base class. The selected oriented primes are now independent uniform draws of their specified widths within the respective intervals, since the endpoint cut is determined by this information. One can further record separately for each selected prime its list (6) on a fixed set $S\cup U$ of known primes. This preserves conditional independence. After any draw one may enlarge $U$ by its prime and refine the lists separately on all future positions, again preserving conditional independence. The data at every stage are functions of the original marked sample.

**Lemma 7.** Fix a degree bound $D_0$. At a draw consider a Galois extension $M_0/\mathbb Q$ of degree $\le D_0$ containing $H_0$, with $p$-group kernel over $H_0$, ramified only at $S$ and known support primes. It may depend on the known history. For a bounded conjugacy-invariant test of modulus at most one on its Galois group, the conditional Frobenius average at the next prime given eligibility, its width and its marked list (6) agrees up to $o(1)$ with the uniform marked group average using the same restrictions. Here the group for the comparison includes all the readings. The error tends to zero uniformly outside histories with total original probability $O_{A_1}((\log Y)^{-A_1})$ for every fixed $A_1$, across all draws. The histories discarded in (13) are separate.

*Proof.* A mark is uniform in $\mathbb F_p^\times$ after a Frobenius representative has been chosen. Expand an exact vector indicator on the readings in additive characters. The coefficient absolute sum is one. Each term uses a single linear combination $y$ of the dual classes. Over $H\subset H_0$ its field adds degree at most $p$, since the restriction is additive. It is a Galois compositum over $\mathbb Q$ because the cocycle has scalar action through $\delta$. Average the phase of $a\,y(g)$ over all nonzero marks, taking zero off the eligibility and width conditions. The result times the test is a class function by the conjugation rule after (6). Thus each term needs Chebotarev for a field of degree at most $D_*=pD_0$. The same argument with the constant test one handles the denominator.

For such fields the logarithm of the discriminant is $O_{S,D_*}(1+\log Y)$. More generally a degree-$\le D_*$ field $U'$ with product $r$ of ramified primes outside $S$ has
$$
 |\operatorname{Disc}U'|\ll_{S,D_*} r^{D_*}.
$$
Indeed the large residue primes are tame and the finitely many others have bounded possible differents in bounded degree. Take $0<\epsilon<1/(8D_*)$. Exclude a history **before a draw** if its known support contains the outside ramification of an $\epsilon$-bad field in the sense of [**Lemke Oliver–Smith, Theorem 1.9**](https://arxiv.org/pdf/2405.08383#page=3) of degree $\le D_*$ and discriminant $\ge\exp((\log Y)^{\gamma/3})$. In a dyadic discriminant range $[Z,2Z)$ there are $\le Z^{\epsilon+o(1)}$ such fields. Encountering any one of them forces $r\mid n$ in the original sample, of probability $\ll r^{-1/2}$ by (8). The total cost in this range is therefore
$$
 \ll Z^{\epsilon-1/(2D_*)+o(1)}.
$$
Summing gives the claimed exceptional bound. The argument uses only one completed support, without conditioning any future draw on success of a later test.


For any remaining bad subfield the square of the logarithm of three times its discriminant is $O((\log Y)^{2\gamma/3})=o(\log H')$ at either interval endpoint $H'$. Every quadratic subfield factors through the fixed $H_0$ since $p$ is odd. Its exceptional zero, if present, has a fixed positive gap from one, eventually at least $1/(40\sqrt{\log H'})$. Also $H'$ exceeds every fixed power of the logarithm of the full discriminant. Hence [**Lemke Oliver–Smith, Theorem 6.7**](https://arxiv.org/pdf/2405.08383#page=39) applies. Differencing endpoints and dividing by the interval prime count gives absolute error
$$
 O\!\left(\exp(-c(\log Y)^{\gamma/2})\right)
$$
for some $c>0$. The prime number theorem with classical error term gives interval size $\asymp H'/((\log Y)^{D_1}\log H')$, so logarithmic losses and the omission of known support are absorbed. The error survives Fourier inversion. Before division the feasible denominator in the group model is at least
$$
 \left((p-1)D_0 p^{O_S(1+|U|)}\right)^{-1}
$$
by bounding the full compositum degree, since each basis class adds degree at most $p$. Feasibility is witnessed by the sampled marked prime on the linear and reading field, whose group elements lift to every further compositum. As $|U|\le T_Y^2+O_S(1)$, division preserves $o(1)$. $\square$

## 7. Adaptive exposure and exponential moments

Fix one sign $V'=V_\pm$. Write $k$ for the number of selected primes and $b$ for the number of other positive-width support primes. In the initial data of §6 record each selected prime's list (6) at $S$ and the $b$ outside positive-width primes. Thus the conditions at these places are fixed, including their dependence on every selected prime. Initialize the Selmer space with these actual conditions and unramified conditions at all other primes. By (12) its dimension satisfies $r_0\le C_1+2b$.

At each step draw one selected marked prime in interval order. **Only after the draw**, record separately for each still unexposed prime its reading on the enlarged set including the newly chosen prime. These data, the base class and all exposed marked summands determine $\kappa$ locally at the new prime. Impose the resulting actual transverse condition there and denote the new dimension by $r_j$. Earlier determined conditions stay fixed. At step $j$ the preceding space of dimension $r_{j-1}$ was known before drawing the prime because it used unramified conditions everywhere else. In particular the preceding space is defined without knowing the future support. These successive refinements are exactly the conditional experiments in Lemma 7. No independence between the actual transverse condition and the relaxed local image will be needed.

**Lemma 8.** Suppose the preceding space contains $h$ independent classes, for fixed $h$. In the group model of Lemma 7 their unramified localizations at the next prime of width $w$ are independent uniform vectors in dimension $w$, for each fixed admissible linear action and orientation, even given all preceding readings. The probability that they fail to span at the sampled prime is at most $p^{w-h}+o(1)$ off the exceptional histories.

*Proof.* Choose cocycles for the $h$ classes before the draw. Their joint values on $G_{H_0}$ fill $(V')^h$. Indeed restriction is injective by Lemma 6 and inflation–restriction. The image is a submodule for the joint linear action. If proper it would be annihilated by a nonzero equivariant map to $V'$, by semisimplicity of a direct sum of copies of one simple module. Such a map is a scalar linear combination of the coordinates, a contradiction. This argument uses semisimplicity of this particular module, including when $p\mid|\Gamma|$.

For $\gamma$ from Lemma 6 and $u\in G_{H_0}$, the tuple value on $\gamma u\gamma^{-1}u^{-1}$ is $(\rho(\gamma)-1)$ times its value on $u$. Both elements are in $G_H$, on which the reading cocycles are additive. Their commutator contributes zero to every reading. Its action on $V'$ is trivial, and these commutators still supply every translation of the tuple. Left multiplication therefore acts transitively on the possible tuple values in any nonempty fibre of fixed linear action and reading data, with equal fibre sizes. Project to $V'/(g-1)V'$, of dimension $w$, for the fixed Frobenius action $g$.

Failure of spanning is invariant under conjugation, since cocycle coboundaries vanish in the Frobenius quotient. The field recording the linear action and the $h$ cocycles has degree $\le [H_0:\mathbb Q]p^{2h}$ and $p$-group kernel over $H_0$. Its variable ramification is confined to the known support. Indeed unramified cohomology at a good prime means actual cocycle vanishing on inertia there since inertia acts trivially. Apply Lemma 7. In the group model each nonzero linear functional on the quotient kills the tuple with probability $p^{-h}$ and there are fewer than $p^w$ such functionals. The union bound proves the assertion. $\square$


**Proof of Theorem 2.** First work in support order. Fix $s_0>0$ and let $\rho_0=(1+e^{-s_0})/2<1$. Choose $h$ large enough that
$$
 e^{-s_0}+e^{2s_0}p^{2-h}<\rho_0 .
$$
For $r_{j-1}\ge h$ the conditional multiplier of $\exp(s_0 r_{j-1})$ is at most $\rho_0$ for large $Y$ outside the excluded histories, by Lemma 8 and the drop of exactly $w$ on spanning. For smaller dimensions the next exponential is at most $e^{s_0(h+2)}$. Stop before an exceptional draw, giving discarded paths weight zero. With $I_j$ the indicator of passing the cuts and surviving through $j$ and $\mathcal F_j$ the history, this gives
$$
 \mathbb E[e^{s_0r_j}I_j\mid\mathcal F_{j-1}]
 \le I_{j-1}\big(\rho_0 e^{s_0r_{j-1}}+e^{s_0(h+2)}\big).
$$
Both $k$ and $b$ are initial data. Iteration bounds the final surviving expectation by
$$
 e^{s_0 C_1}\mathbb E[e^{2s_0 b}\rho_0^k]
          +\frac{e^{s_0(h+2)}}{1-\rho_0}.                            \tag{14}
$$
For this upper bound we may use the counts of all positive-width support primes inside and outside the intervals even on discarded samples.

Set $\alpha=(p-1)\mathbb E_{\Gamma}[1_{\delta=1}1_{w>0}]>0$, as the identity contributes. By (9)–(10), applied separately to the two prime ranges,
$$
 \mathbb E[e^{2s_0 b}\rho_0^k]
 \ll_{s_0}\exp\left(
 \alpha T_Y\big[\gamma(e^{2s_0}-1)+(1-\gamma)(\rho_0-1)\big]\right).
$$
The upper tail beyond $Y^{1/4}$ contributes $O(1)$ to the logarithm and the last incomplete interval is harmless. Choose $\gamma>0$ so small that the bracket is negative. A positive density of width-one primes is unnecessary.

It remains to bound the discarded contribution. From (12) and (9) its square is at most a constant times
$$
 \Pr(I_k=0)\, \mathbb E e^{4s_0\nu(n)}
       \ll_{s_0}\Pr(I_k=0)\,(\log Y)^{\ell(e^{4s_0}-1)}.
$$
Choose $D_1>\ell(e^{4s_0}-1)+3$ and use (13) and Lemma 7. Thus both surviving and discarded expectations are bounded. These auxiliary constants may depend on the desired fixed moment. Hölder's inequality over the two signs and finitely many curves proves (3) in support order without any independence between their arguments. Lemma 5 transfers it to field order and to the indicated local specifications. The corank and rank comparisons follow below. $\square$

## 8. From the invariant group to every truncated layer

For one curve write $U=\operatorname{Sel}_{p^\infty}(E/F)$, $U_0=\operatorname{Sel}_{p^\infty}(E/K)$ and $W=\operatorname{Sel}_{p^\infty}(J/K)$. Use $\dim$ for dimension over $\mathbb F_p$ when applied to groups killed by $p$. Define
$$
 b_E(n)=\sum_{q\mid n}w(\operatorname{Fr}_q).
$$

**Lemma 9.** Uniformly over the fields, for $D=L$ or $F$ and the three groups $P$ of Theorem 1,
$$
 0\le\operatorname{rank} E(D)-\operatorname{rank} E(\mathbb Q)
       \le s_E(D)-s_E(\mathbb Q)\ll 1+d,
$$
$$
 \big|\log_p\#P(D)[p^a]-c(D)b_E(n)\big|\ll a(1+d)
 \qquad(a\ge1).                                                     \tag{15}
$$

*Proof.* Shapiro identifies $U$ with the infinite Selmer group of $R/K$. The trace kernel gives $R\sim E\times J$ over $K$ by summing the diagonal and kernel inclusions. Also $J(K)[\pi]=0$ by Lemma 6, so $W[\pi]$ is the finite $\pi$-Selmer group by the Kummer comparison and $\dim W[\pi]=d$. In particular
$$
 \dim W[p]\le(p-1)d,\qquad
 s_E(F)-s_E(K)=(p-1)\operatorname{corank}_{\mathcal O} W\le(p-1)d .
$$
See also [**Mazur–Rubin, Proposition 3.1 and Corollary 3.7**](https://arxiv.org/pdf/math/0512085#page=7). Rationalized $p$-Selmer duals recover the groups over subfields on taking invariants, by restriction and corestriction. Equivalently, the kernel and cokernel of restriction to invariants are killed by the extension degree. Applying the Kummer exact sequence after rationalization bounds point gains by the corresponding Selmer gains by semisimplicity. This proves the first part and completes the application of Theorem 2 to ranks.


Since $E(F)[p]=0$, $U[p]=\operatorname{Sel}_p(E/F)$. Inflation–restriction identifies $U[p]^C$ with the Selmer group on $E[p]$ over $K$ obtained by taking at each place $v$ the preimage of the Kummer condition over $F$. Its local quotient by the ordinary condition is
$$
 D_v=\ker\left(H^1(K_v,E)[p]\to\prod_{w\mid v}H^1(F_w,E)[p]\right).
$$
The map to $\bigoplus_v D_v$ has kernel the fixed $\operatorname{Sel}_p(E/K)$ and cokernel of dimension at most that same fixed dimension, by Poitou–Tate comparison with the self-dual ordinary structure. Explicitly the local tuples lift precisely when their pairings with every base Selmer class sum to zero. The maps are reflection-equivariant, and taking either reflection sign is exact.

The terms over $S$ are bounded. At unramified good places outside $S$ the quotient vanishes. At a ramified good place above $q\mid n$, the extension over $K_v$ is totally ramified of degree $p$. Local Tate duality identifies $D_v^\vee$ with the quotient by norms, equal by reduction to $\widetilde E(k_v)/p\widetilde E(k_v)$. Indeed the norm induces multiplication by $p$ over the unchanged residue field and the formal group is uniquely $p$-divisible. At split $q$ there are two exchanged summands of dimension $w(q)$. At inert $q$ the full contribution is $\dim V^{g^2}=2w(q)$ for $g=\operatorname{Fr}_q$ of determinant $-1$. Indeed eigenvalues $1,-1$ occur together and are distinct. The positive sign of the residue quotient has dimension $w(q)$ by descent from $\mathbb F_{q^2}$ to $\mathbb F_q$ since 2 is invertible. Therefore
$$
 \dim U[p]^C=2b_E(n)+O(1),\qquad
 \dim (U[p]^C)^{\tau=1}=b_E(n)+O(1).
$$
The map $\sigma-1$ on $R$ factors through $J$. On $U[p]$ its image thus has dimension $\le (p-1)d$ by functoriality. This controls the difference between the full and invariant groups. In particular $U[p]^{\tau=1}=\operatorname{Sel}_p(E/L)$ by coprime descent, giving (15) for the first layer of $U$.

Here is a bound on all higher layers without an integral reconstruction. The endomorphism $p-\sum_{h\in C}h$ belongs to the ideal generated by $\sigma-1$ in $\mathbb Z[C]$. Since $\sum h$ is diagonal inclusion after trace, one has
$$
 pU\ \subset\ \operatorname{im}(U_0\oplus W\longrightarrow U).
$$
An image of a cofinitely generated discrete $p$-primary group cannot increase its $p$-rank, by dualizing to a submodule over the DVR $\mathbb Z_p$ and using the elementary divisor theorem. Hence
$$
 \dim(pU)[p]\le \dim U_0[p]+(p-1)d .
$$
For every $j\ge2$, multiplication by $p^{j-1}$ injects $U[p^j]/U[p^{j-1}]$ into $(pU)[p]$. The same bound applies to $U_E(L)$ since that group is the reflection-fixed subgroup. Finally the kernels in passing from $U_E(D)$ to $B_E(D)$ and to $B_E^{\rm red}(D)$ are divisible of corank at most $s_E(D)$. For the reduced quotient this follows by splitting the divisible Kummer subgroup and then removing the remaining divisible part. Each $p^a$-torsion logarithm thus changes by $O(a(1+d))$. This proves (15). $\square$

## 9. The joint limit

Apply (15) and (3). In support order each normalized statistic differs from $b_{E_i}(n)$ before centering by $O(a_i(1+d_i))$, with the closure statistic divided by two. After division by $\sqrt T$ this error goes to zero in every fixed $L^r$, and its absolute exponential at any fixed rate has expectation tending to one. The same holds after the order and local transfers. We prove the remaining probability calculation.

Write $b(n)$ for the vector of width sums. In support order use
$$
             \exp(T_Y^{1/3})<q<Y^{\exp(-T_Y^{1/3})}.
$$
By (8) and Mertens' estimate, omitted widths have expected sum $O(1+T_Y^{1/3})=o(\sqrt{T_Y})$. For a product $r$ of at most $h$ distinct eligible primes in this range, $h$ fixed,
$$
 \Pr(r\mid n)=\frac{(p-1)^{\nu(r)}}r\big(1+O_h(e^{-T_Y^{1/3}})\big).
$$
Indeed use Lemma 4 at $Y/r$ and $Y$, noting that $\log r/\log Y\le h e^{-T_Y^{1/3}}$, and remove repeated factors of $r$ using (8) at the reduced cutoff. The centered moments through order $h$ of any fixed real linear combination on this range therefore differ from the independent Bernoulli model, with inclusion probabilities $(p-1)/q$, by $O_h(e^{-T_Y^{1/3}}(1+T_Y)^h)$ before scaling. This follows by expanding products, grouping repeated primes and summing reciprocal weights.


The independent model has mean $T_Y\mu+o(\sqrt{T_Y})$ and covariance $T_Y\Sigma+o(T_Y)$ by (10). The sum of the squares of its inclusion probabilities is bounded, explaining the raw second moment in (1). Each higher fixed cumulant of a linear combination is $O_h(T_Y)$ since the weights are bounded and each summand is nonzero with probability $O(1/q)$. Dividing by the corresponding power of $\sqrt{T_Y}$ gives Gaussian moments. Moment determinacy, Cramér–Wold and the negligible omitted widths give (2) for $b(n)$ in support order. Use (11) on bounded tests and (7) to transfer this limit to the stated field orders and local events.

For uniform integrability, for any fixed real vector $u$ use (9) with $f(q)=\exp(u^tw(q)/\sqrt{T_Y})$. Taylor expansion and (10) give
$$
 \sup_{Y\text{ large}}\mathbb E
   \exp\!\left(u^t(b(n)-T_Y\mu)/\sqrt{T_Y}\right)<\infty .
$$
The linear term cancels the centering and the quadratic terms have bounded sum. Apply the estimate for all choices of coordinate signs at any fixed absolute rate to bound exponentials of the $\ell^1$ norm. These bounds transfer by §4. Hölder with (3) and (15) yields the corresponding bounds for the centered and normalized $Z$. This implies convergence of mixed moments and of the transforms, locally uniformly by truncating to a large compact box and bounding the tails at a larger real rate. This completes the proof of Theorem 1.

## 10. Constants and test cases

For a full image on a single curve define
$$
 u_+=\frac{p^2+1}{p(p^2-1)},\qquad v_+=\frac{p^2+3}{p(p^2-1)},\qquad
 u_-=v_-=\frac1{p-1}.
$$
These are the means and raw second moments of $w$ at determinant $1,-1$, respectively. In $\mathrm{SL}_2$ the identity has width two and the $p^2-1$ nonidentity unipotents have width one. At determinant $-1$ the single conjugacy class with eigenvalues $1,-1$ has $p(p+1)$ elements and width one. If $K$ is disjoint from the division field, (1) gives $((u_++u_-)/2,(v_++v_-)/2)$ for the mean and variance coefficients. Otherwise $K$ is the cyclotomic quadratic field, since elementary transvections generate the commutator subgroup of $\mathrm{GL}_2(\mathbb F_p)$. For $p\equiv1\bmod4$ only determinant one is eligible, giving $(u_+,v_+)$. For $p\equiv3\bmod4$ both are eligible, giving $(u_++u_-,v_++v_-)$.

**Two curves in the same pure cubic field.** At $p=3$ take $K=\mathbb Q(\mu_3)$ and
$$
 E_1:y^2+y=x^3-x^2,\qquad E_2:y^2+y=x^3-x .
$$
They have discriminants $-11$ and $37$. At 2 each has five points, so $x^2+2x+2$ is an irreducible Frobenius polynomial modulo 3. At the respective multiplicative primes of valuation one, Tate uniformization gives a transvection on the ramified curve and trivial inertia on the other. A possible unramified quadratic twist for the split node does not alter inertia. Conjugating by the joint image produces two distinct fixed lines in each factor, hence $\mathrm{SL}_2\times\mathrm{SL}_2$ independently. The determinant is diagonal and onto. Thus the joint image is the full fibre product over the determinant. Formula (1) becomes
$$
 \mu=(11/12,11/12),\quad
 \Sigma=\begin{pmatrix}1&61/144\\61/144&1\end{pmatrix}.
$$
In fact the off-diagonal coefficient is $(5/12)^2+(1/2)^2$. For any other quadratic resolvent both $\mu$ and $\Sigma$ halve, since in this joint image every homomorphism to a group of order two kills both $\mathrm{SL}_2$ factors. In particular the limiting correlation for these two curves is the same $61/144$ in both cases.

**A proper image with no eligible width one.** At $p=3$ take $E:y^2=x^3-x$ and $K=\mathbb Q(\sqrt3)$. Multiplication by $i$ over $\mathbb Q(i)$ equips $E[3]$ with a one-dimensional $\mathbb F_9$-structure. The image over $\mathbb Q(i)$ lies in $\mathbb F_9^\times$. Frobenius at 5 is in that subgroup, has determinant $-1$ and hence has multiplicative order eight by the norm formula $\det(\alpha)=\alpha^4$. Complex conjugation inverts $i$ and acts semilinearly, so the full image has order 16 and is irreducible. Since $\mathbb Q(\mu_3)=\mathbb Q(\sqrt{-3})$, here $\delta$ is the character of $\mathbb Q(i)$. The eligible elements are precisely the eight linear multiplications. Only the identity has positive width, equal to two. Thus $\mu=1/4,\ \Sigma=1/2$. This concrete family illustrates the need for a method that can use two-dimensional localizations alone.


## 11. Cube-free radicand order

A separate consequence of the proof is useful when a pure cubic field is sampled by an integer representative rather than by its discriminant. For $p=3$, $K=\mathbb Q(\mu_3)$ take the uniform cube-free integers $1<m\le X$ and $L=\mathbb Q(\sqrt[3]m)$. In this order (3) holds and (2) holds with **both coefficients divided by two** relative to pure cubic discriminant order. This includes the same local conditioning for events of positive limiting probability. The two curves in §10 thus again have limiting correlation $61/144$.

Here are the modifications. Identify $A$ with $\mu_3$ and use the Kummer class of $m$. At each prime outside $S$ the summand is the class of $q$ or $q^2$, and the other factors at $S$ are fixed initially. In the selected interval range remove the event of any squared prime, of probability $O(\exp(-(\log X)^\gamma))$ by summing $q^{-2}$. Thus every selected summand is $q$. Its mark is the fixed valuation one, and $\delta=1$, so (6) is conjugacy invariant without averaging orientations. One can read the unit class of $q$ directly at each known prime $r$. At $r\ne3$ this uses the cubic residue character modulo $r$ when $r\equiv1\bmod3$ and is trivial otherwise. At 3 use the cubic quotient of $(\mathbb Z/9)^\times$. Every linear combination is an abelian character of order dividing three over $\mathbb Q$, and the commutators of Lemma 8 preserve it. Thus the proof of Lemma 7 applies verbatim to these direct readings, including ramification bounds.

The cube-free count $X/\zeta(3)+O(X^{1/3})$ follows by Möbius inversion. Squarefree joint support divisibility has the upper bound $O(1/r)$ by counting multiples. The interval cuts (13) hold by the same proof. Estimate (9) holds with prime weight one and all primes outside $S$, by the same log argument including the prime squares, whose extra terms in the harmonic product have bounded sum. More explicitly $b(q)=b(q^2)=f(q)$ and extracting all exact prime powers from $\log m$ uses $\sum_{q^e\le t,\ e=1,2}e\,b(q^e)\log q\ll_D t$. Removing the selected-range squares thus preserves (14) and the discarded exponential estimate, with $\ell=1$.

For fixed local completions, prescribe the valuations at $S$ and residue classes of the remaining unit factor modulo a fixed integer supported at $S$. The union of such prescriptions describes the desired event. Indeed the local Kummer classes determine the local algebras and their unit coordinates are finite congruences as just noted. For a fixed unit class modulo $M$ the cube-free count to $Y$ is
$$
 \frac{Y}{M}\prod_{q\nmid M}(1-q^{-3})+O_M(Y^{1/3}),
$$
again by Möbius inversion. Dividing a representative by a squarefree product $r$ of middle primes only changes the unit class, the length to $Y/r$, and the requirement that the cofactor be free of $q^2$ for $q\mid r$. The latter loss is $O_h(\sum_{q\mid r} q^{-2})$ relatively. Hence the fixed-order joint estimates of §9 hold with $1/r$ in place of $2^{\nu(r)}/r$. This proves the claim, including the exponential moment bounds by restriction to positive-mass events. This sampling rule weights a field by the number of its two representatives that satisfy the cutoff.

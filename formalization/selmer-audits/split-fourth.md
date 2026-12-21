# A proposed fourth-layer obstruction for 275.b2

**Draft for review.** This is a further research proposal using the two-prime residual argument in [selmer-split.md](selmer-split.md). It requires independent verification of the finite Kummer conditions, conductor sampling and residual chain. No integral random-matrix law or finiteness conjecture enters. The conclusions below are not formally verified.

Write $s_5(F)$ for the corank of the $5^\infty$-Selmer group of $E$ over $F$. Take $E=[0,1,1,-258,-2981]$ and range over cyclic quintic fields $F/\mathbb Q$ in conductor or discriminant order. Let $g=\prod_{j\ge1}(1-5^{-j})$. The proposed stronger bound is
$$
 \liminf\Pr\big(E(F)=E(\mathbb Q),\ s_5(F)=s_5(\mathbb Q)\big)
 \ \ge\ g=0.7603327958\ldots .
$$
The argument tests lifting to $\pi^4$ when the generator count $d_\chi$ is one. An explicit obstruction can be randomized even though the full character is determined by its ramification data. The argument fixes an even number of designated primes and lets this number grow after taking the field limit. Just two designated primes and a single final test already predict the weaker bound $311g/375$.

## 1. Arithmetic input

Use the split [275.b2](https://www.lmfdb.org/EllipticCurve/Q/275/b/2) example of [selmer-split.md](selmer-split.md), with the elementary verification in [review-split.md](review-split.md). The residual lines are $L=\mathbb F_5(\omega^2)$, $M=\mathbb F_5(\omega^3)$. Fix a basis $e_L,e_M$ with Weil value $\zeta_5$, and lift it to the 5-adic lattice. For the full Tate representation $\rho$, set
$$
 \beta(\sigma)=\frac{\rho_{12}(\sigma)}5\bmod5\ \cdot\ M(\sigma)^{-1}.
$$
Here $M(\sigma)$ denotes the scalar action. Matrix multiplication makes this a cocycle of type $LM^{-1}=\omega^3$, the **same character as $M$**. It is unramified outside $5,11$. It is nonzero on inertia at 11. Indeed the [Tate parameter](https://arxiv.org/pdf/1208.5519#page=19) has valuation 5. In a toric basis the inertia action is unipotent with upper-right image $5\mathbb Z_5$. This follows by taking compatible fifth-power roots of the period. Its unit part has those roots over the maximal unramified extension by Hensel, and the uniformizer supplies the full tame quotient. Thus after subtracting identity, dividing by 5 and reducing on a suitable inertia generator, the nilpotent has image and kernel both the toric line. That line differs from $M$. The image of $e_M$ is consequently nonzero with nonzero $L$-coordinate.

Write $K=\mathbb Q(\mu_5)$ and fix a surjective marked character $\chi:G_{\mathbb Q}\to\mathbb F_5$ cutting out $F$. Use
$$
 \pi=\zeta_5-1,\qquad \mathcal O=\mathbb Z_5[\zeta_5],\qquad
 T=T_5 E\otimes_{\mathbb Z_5}\mathcal O(\zeta_5^{-\chi}),\qquad
 D=T[1/5]/T.
$$
For $1\le n\le4$, $T/\pi^n=L_n\oplus M_n$ with $L_n=L\otimes_{\mathbb F_5}(\mathcal O/\pi^n)(\zeta_5^{-\chi})$ and similarly for $M_n$, since $v_\pi(5)=4$. Use division by $\pi^n$ to identify this with $D[\pi^n]$. The global invariants of $D$ vanish by its $\pi$-torsion. Therefore the finite Kummer Selmer group for this quotient is the $\pi^n$-kernel of the infinite one, compatibly with reduction by one layer and multiplication by $\pi$, by [Selmer Dichotomy §§1.6 and 6.1](../../text/selmer/Selmer_Dichotomy.txt).

Until §6 assume the local character at 11 is **nontrivial**, allowing both ramification and unramified nonsplitting. Write $A$ for all good ramified primes other than 5 and $B=A\cup\{11\}$. At each $v\in B$ both residual lines are trivial on $G_{\mathbb Q_v}$, and $\chi_v\ne0$. At 5 the residual local condition is the whole $M$-cohomology and zero on $L$. At $v\in B$ it is $\chi_v V$, and elsewhere it is unramified at finite places. The residual Selmer group thus splits as $S_L\oplus S_M$, with
$$
 \dim S_M=\dim S_L+1 .
$$
For example, the Greenberg–Wiles formula on $L$ has contribution $-1$ at infinity and zero elsewhere. Both global invariants vanish. When $d_\chi=1$, $S_L=0$ and every generator lies in $S_M$.


## 2. Derivation through the fourth layer

**At 5.** The $L_n$-projection of the local Kummer image is zero for every $n\le4$. It suffices to prove this for $n=4$, since integral local Kummer classes generate every finite image. Over the compositum $J$ of $\mathbb Q_5(\sqrt5)$ and the field killing the local $\chi$, the curve is good ordinary and the twist is a product. The fourth layer is the usual 5-Kummer group up to a cyclotomic unit. In each coordinate reduction of a division point shows the étale quotient of the cocycle is unramified. The étale quotient here is the projection onto $L$, since $L$ is trivial over $J$ and $M$ is nontrivial on inertia there. The quadratic involution in $\operatorname{Gal}(J/\mathbb Q_5)$ is central, kills the order-five twist character and acts by $-1$ on $L_4$. The only invariant unramified class on this projection is zero. Inflation–restriction gives injectivity on $H^1(\mathbb Q_5,L_4)$ since the same involution kills the cohomology of the finite quotient by the central element argument.

**At $v\in B$.** The local invariants $D^{G_v}$ equal $D[\pi]$, since a local element of nonzero character acts with difference from identity equal to $\pi$ times an invertible matrix. The infinite local Kummer condition vanishes. For a lifted vector $w$ the connecting cocycle at precision $n$ is therefore represented by
$$
 h_w(\sigma)=\frac{(\zeta_5^{-\chi_v(\sigma)}\rho(\sigma)-1)w}{\pi}\bmod\pi^n .
$$
It arises by lifting $w/\pi$ through multiplication by $\pi^n$ on $D$. For $n\le3$ only the scalar
$h(\sigma)=(\zeta_5^{-\chi_v(\sigma)}-1)/\pi$
remains in this formula since $\rho\equiv1\bmod5$ locally. These local Kummer spaces split into the two lines generated by $h$ on the two coordinates. At $n=4$ their projection onto the preceding level is unchanged, but the contribution from $\rho-1$ enters in degree three.

**Descent on $L_n$.** At levels $1,2,3$ impose the resulting line conditions on $L_n$, i.e. zero at 5, $\langle h\rangle$ at each $v\in B$, and unramified elsewhere. If $S_L=0$ the global group with these conditions vanishes through level three. Indeed reduce a class by one layer. If its image vanishes globally, it comes from an $L$-class under multiplication by $\pi^{n-1}$ in $L_n$. At $v\in B$ the line $\langle h\rangle$ maps injectively to the preceding layer because its residual class $-\chi_v$ is nonzero and $\pi h$ is a coboundary. Hence the $L$-class maps to zero locally in $L_n$. The kernel on $H^1$ of this inclusion is precisely $\langle\chi_v\rangle$, by the connecting image of the invariants in $L_{n-1}$, generated by $\pi^{n-2}$. At 5 the inclusion on $H^1$ is injective since $L_{n-1}$ has no invariants. At the other good primes inertia acts trivially, so the preimage of the unramified condition is unramified. This proves the induction.

**An obstruction.** For $d_\chi=1$ take a nonzero residual generator $z\in S_M$, writing its localizations at $v\in B$ uniquely as $a_v\chi_v e_M$. Suppose that $z$ lifts to a class in the fourth-layer Selmer group. Its projection onto $H^1(\mathbb Q,L_4)$ reduces to zero at level three by the preceding argument. It therefore comes from $x\in H^1(\mathbb Q,L)$ under multiplication by $\pi^3$. In particular $x_5=0$, and $x$ is unramified outside $B$ and 5. At $v\in B$, the fourth-layer local class must be represented by $h_w$ for $w=-a_v e_M$, because the residual connecting image identifies the generators uniquely. Since $5/\pi^4\equiv-1\bmod\pi$, its $L_4$-component is $\pi^3 a_v\beta_v e_L$. Thus
$$
 x_v\equiv a_v\beta_v e_L \pmod{\langle\chi_v e_L\rangle}.
$$
Here $\beta_v$ is viewed as a scalar homomorphism at places where both lines are trivial. Apply global reciprocity to $x\cup z$, using the chosen Weil pairing. A scalar character cups with itself to zero. The necessary obstruction is
$$
 \boxed{\quad B_\chi(z)=\sum_{v\in B}a_v^2\,
   \operatorname{inv}_v\big((\beta_v e_L)\cup(\chi_v e_M)\big)=0.\quad}                 \tag{1}
$$
Identify $\frac15\mathbb Z/\mathbb Z$ with $\mathbb F_5$. The vanishing test is independent of the choice of generator. If it fails then the infinite Selmer group has corank zero, since a positive-rank dual with one generator over a DVR is free of rank one and the residual generator would lift to every level.


For a good ramified prime $q\in A$, choose the marked prime of $K$ and inertia generator $\tau_q$ from [selmer-split.md](selmer-split.md), so $\chi(\tau_q)=1$. In these coordinates $a_q=z(\tau_q)$ in the $e_M$ basis. The invariant in (1) is $\beta(\operatorname{Fr}_{\mathfrak q})$ with a common sign convention. Indeed the unramified part of $\chi_q$ does not contribute. Write $\eta_q$ for its single conductor factor. For a rational integer $b$ prime to $q$, the Kummer class of $b$ at $q$ is $\eta_q(b)$ times the unramified generator with Frobenius value $\zeta_5$, by the marking. Away from $q$, summing invariants of $\eta_q\cup\kappa_b$ gives $\eta_q(b)$ by the unramified invariant formula. Reciprocity and a choice of $b$ with nonzero reading give local scalar $-1$ in this order, hence $+1$ in the reversed order in (1). This is also the sign calculation of [Selmer Dichotomy §1.5](../../text/selmer/Selmer_Dichotomy.txt#L724-L739). The scalar does **not** vary arbitrarily with the mark.

## 3. Extending the two-prime comparison to the obstruction

Work in the nonsplit-at-11 stratum. Keep (1) simply as a test on the residual Selmer data. For artificial graph scalars at good primes, retain the formula using their actual inertia normalizations and the original $\beta$-values. At 11 use the fixed local character. The deduction that nonzero obstruction excludes a lift is used only in the original family.

The comparison of [selmer-split.md](selmer-split.md) §§3–4 applies with two additions to the data table.

- Record the inertia coordinates of old basis classes and of each individual new lift at **all** old good ramified primes. At the fixed places retain their existing localizations. Use the $M$-side analogue of the relaxation to compute the new $M$-space and its residual generator if unique. Reciprocity with the opposite $L$-lift gives the reverse cross reading by the same determinant identity, with the roles swapped. Thus each direction still uses just the $L,M$ readings of second-mark lifts at the first mark.
- Record $\beta(\operatorname{Fr}_{\mathfrak q_i})$ for each mark as its own single-prime data. By (1) the test of nonvanishing is now a function of the augmented lists, the cross readings and the two graph scalars. The additional products of entries from different lists are taken after passing to list atoms.

For a bounded old state and $T_*=\log\log X$, the number of these atoms is $5^{O(T_*^2)}$ on the standard size cut. The first-variable atoms are removed by Cauchy–Schwarz as in the two-prime argument, and the oscillatory inner expectation still uses only $L,M$ cross readings, the two conductor phases, and the old vector. In particular no extra condition on the first mark’s $\beta$-value remains there. The explicit errors in [review-split.md](review-split.md), prior to multiplying by this atom count, are $O(\exp(-c(\log X)^{1/60}))$ with a suitable $c>0$, after averaging over retained data and after the square-root losses. This dominates the atom count. Initial $o(1)$ cuts and bounded-state truncation are taken before this expansion.

For any **fixed even $k\ge2$** designate the first $k$ active interval positions and apply this replacement by disjoint pairs. During one comparison keep all other marks fixed, including the other designated marks, and record the two outgoing vectors at all of them. Any independent graph scalars already introduced can be retained as extra independent randomness. Actual graphs outside the pair are fixed by the retained information. The old dimensions with one pair omitted are tight in the original family by the auxiliary chain. Changing the graphs at at most $k-2$ previous positions changes the dimensions by at most $2(k-2)$. Thus the same truncation argument works at every comparison. The finitely many errors telescope. After the replacements forget the temporary outgoing vectors at the other designated primes and retain, separately for each of the $k$ marks, just its outgoing vector at the common old support and $5,11$. Then all $k$ prime draws are independent conditional on these data, and the $k$ independent uniform graph scalars are independent of all marks. Every graph on the common old support and the local characters at $5,11$ remain known.

For these comparisons the two-prime grouping is essential. One may subsequently reveal only one mark last because its graph scalar has already been replaced.


## 4. Testing the last nonzero inertia coordinate

Order the designated positions. In the replacement law let $E_i$ be the event that $d_\chi=1$, the residual generator has nonzero inertia at position $i$, and its inertia vanishes at all earlier designated positions. All probabilities in this section are conditional on nonsplitting at 11. I claim, for each fixed $i,k$,
$$
        \Pr(E_i,\ B_\chi\ne0)=\tfrac45\Pr(E_i)+o(1).                 \tag{2}
$$
Here and below $d_\chi$ in a replacement law denotes the dimension of the artificial residual space.

Reveal all marks and uniform graph scalars except those at $i$, still retaining the outgoing vector of $i$ at the common old support and $5,11$. Write $q$ for the remaining prime. Let $S$ consist of $5,11$ and all other good ramified primes. Put unramified conditions at $q$, hence everywhere outside $S$, and write $U_L,U_M$ for these global line spaces. Still $\dim U_M=\dim U_L+1$.

**Necessary configuration.** On $E_i$ the old $M$-space has dimension one, generated by $y$, and $y(\operatorname{Fr}_{\mathfrak q})\ne0$. Indeed the kernel of this unramified localization is retained by every new graph and has zero inertia. On $E_i$ it must vanish, so the old dimension is at most one and hence exactly one. Conversely in this configuration $U_L=0$. Relaxing $M$ at $q$ then surjects onto the inertia coordinate by duality. Since the old generator evaluates nontrivially, imposing any new graph gives a unique class with inertia one. The resulting $M$-space has dimension one and the $L$-space is zero. Earlier inertia conditions can be tested on this normalized class.

**Which old localizations can occur?** Fix this configuration. As the independent graph scalar varies uniformly, the normalized class $z$ is uniform on the affine line of relaxed $M$-classes with inertia one. Indeed adding $c y$ changes the Frobenius coordinate bijectively. The tuple $(z_v)_{v\in S}$ is therefore uniform on its possible image. It suffices to know the old conditions and the readings $u(\operatorname{Fr}_{\mathfrak q})$ for $u$ in a basis of $H^1(G_{\mathbb Q,S},L)$ to describe this image. To see this, impose the given $M$-conditions at $S$. By Poitou–Tate the remaining necessary and sufficient equations for the tuple are
$$
 \sum_{v\in S}\operatorname{inv}_v(u_v\cup z_v)
       +u(\operatorname{Fr}_{\mathfrak q})=0
       \qquad (u\in H^1(G_{\mathbb Q,S},L)),                  \tag{3}
$$
using the same local scalar as in §2. Indeed project the localization image for $S\cup\{q\}$ to the old places and the inertia quotient at $q$. Its annihilator consists of the dual global localizations unramified at $q$, i.e. those coming from $H^1(G_{\mathbb Q,S},L)$. At $q$ their pairing sees exactly the prescribed inertia coordinate one. This removes dependence on any self-evaluation of a newly ramified lift. Each fibre of the affine projection has the same size, including if the class $y$ vanishes at all old places.

**Fresh $\beta$-value.** Outside histories of mass $o(1)$, $\beta$ is independent of $y$ as classes with coefficients $M$. Indeed $\beta$ remains nonzero over $K$ by its inertia at 11. A positive proportion of primes splitting in $K$ have $\beta(\operatorname{Fr}_{\mathfrak r})\ne0$ by Chebotarev. Nonvanishing is independent of the mark. By the one- and two-prime estimates of §6.2 their number among the good ramified positions tends to infinity in probability. Removing the $k$ chosen positions leaves such a prime. There $\beta$ is unramified with nonzero value, violating every transverse graph. Thus $\beta\notin U_M$. This exclusion can be made using only the common old support.

In the group model $y(\operatorname{Fr}_{\mathfrak q}),\beta(\operatorname{Fr}_{\mathfrak q})$ are now independent uniform scalars. They remain so given the entire list of readings in (3) and the saved outgoing vector. In fact restriction to $G_K$ is injective on both line cohomologies since $[K:\mathbb Q]=4$, independent classes on each line supply the full additive product, and the three types $M=\omega^3,\ L=\omega^2,\ \omega$ are distinct. For the analytic comparison expand the joint indicator of the $L$-readings and outgoing vector in additive characters. Every Fourier term adds degree at most five to the $y,\beta$ field over $K$. The rank of $H^1(G_{\mathbb Q,S},L)$ is $O(1+|S|)$ by localizing on inertia outside $5,11$. Thus the number of values is $5^{O(T_*^2)}$, and the same exceptional-support and interval estimates as in §3 give $o(1)$ error in averaged total variation. Ramification of every test field is supported on $S$, which is known. The graph replacements did not change the marginal conductors.

After integrating the uniform graph scalar, equations (3) show that the old tuple and the earlier zero-inertia tests are independent of this uniform $\beta(\operatorname{Fr}_{\mathfrak q})$ in the model. All terms of (1) except the new one are functions of the old tuple and fixed data. The new term is precisely this fresh uniform coordinate since $a_q=1$. This proves (2), without dividing by the probability of $E_i$.


## 5. Removing the missed-inertia event

If $d_\chi=1$ but every designated inertia vanishes on the residual generator, it is a nonzero element of the $M$-space with all $k$ positions unramified. Further, its localization is zero at all $k$ primes by transversality. For each fixed $k$ this old space has the same limiting tight dimension law as for one omission. To see this, use one of the omitted outgoing vectors to supply independent Frobenius labels at the common old support and $5,11$ as in §2 of [selmer-split.md](selmer-split.md). The other omitted vectors only translate this uniform law. In this comparison all omitted prime values are forgotten. The number of effective interval positions still tends to infinity and removing $k$ fixed positions preserves the initial bound and last fixed number of mixing steps. In particular for every $\varepsilon>0$ a bound $R$ can be chosen independently of the later choice of fixed $k$, with limiting truncation loss at most $\varepsilon$.

Return to the actual outgoing vectors on the common old support. Conditional on those vectors and that support, the old space is known and its nonzero elements have uniformly distributed individual readings up to the averaged errors above. Each is of type $M$ and is independent of the radical type. The $k$ primes remain conditionally independent. The union bound on the dimension cut gives
$$
 \limsup_{X\to\infty}\Pr(d_\chi=1,\ \text{all designated inertias zero})
 \le\varepsilon+5^{R-k}.
$$
Sum (2) over the disjoint $E_i$. For each fixed even $k$, §3 transfers the joint obstruction test back to the true family. First pass to the field limit, then choose $k$ large compared to $R$, and let $\varepsilon$ tend to zero. This gives
$$
 \Pr(d_\chi=1,\ B_\chi\ne0\mid \chi_{11}\ne0)
       \ \longrightarrow\ \tfrac45\cdot\tfrac54 g=g .
$$
As a simpler fallback with $k=2$, test only the last restored prime and drop the earlier zero-inertia requirement. The old space with that last prime unramified has dimension one on $M$ with probability tending to $5g/4$ by the stationary auxiliary chain and the first restored uniform graph. Its generator evaluates nontrivially with probability $4/5+o(1)$. The last independent obstruction test then yields the weaker conditional lower bound $4g/5$.

## 6. Conclusion and open checks

When $\chi_{11}=0$, the proposed residual calculation alone gives $d_\chi=0$ with probability tending to $g$. In both strata the events just used force zero corank of the twist. The rational isogeny decomposition of restriction of scalars then gives equality of the $5^\infty$-Selmer coranks and Mordell–Weil ranks over $F$ and $\mathbb Q$. A rank-stable field of prime degree can add a point for only finitely many fields, by bounded-degree torsion and taking the trace modulo $5E(\mathbb Q)$. The marking multiplicity is four and $|\operatorname{Disc}F|$ is the fourth power of the conductor. The proposed lower bound $g$ follows. Using only the single last-prime test gives $(11/75)g+(64/75)(4/5)g=311g/375$.

The [finite tests](../../checks/selmer/split_fourth_checks.py) check the explicit twist, two order-five lines, upper-right cocycle, fourth-layer coefficient, affine averaging and probability identities. They leave the arithmetic and analytic steps open.

Important review points are the precise $5/\pi^4$ term at nontrivial local characters, surjectivity after projecting the Poitou–Tate localization in (3), and preservation of the estimates for the enlarged test lists. The argument supplies a necessary condition for lifting and a lower bound on stability. It gives no sufficiency criterion when (1) vanishes. It makes no claim about uniformity of full Selmer modules given complete ramification data.

# Removing the µ input from the relative valuation argument

**Earlier route.** Read the [later finite-level argument](FiniteValuation.md) first. This note retains the distinct local logarithm and determinant comparison for review.

**Proposed alternate proof for independent checking.** This targets [Relative BSD, §§9–13](../../text/bsd/Relative_BSD.txt#L1644-L2646). It uses the integral cyclotomic main conjecture over $\mathbf Q$ and the one-sided equivariant determinant theorem of Bullach–Burns. It does not require the December 2026 Geng–Zhai claim. The most important comparisons to check are the determinant lattice in Step 2 and its relation to the singular localization in Step 3. This is a mathematical proposal, not a formal verification of either input.

## 1. Statement

Let $E/\mathbf Q$ be non-CM. Take $p>5$ sufficiently large for this fixed curve, of good ordinary non-anomalous reduction, with image on $T_pE$ containing $\mathrm{SL}_2(\mathbf Z_p)$. In particular $p$ exceeds all bad primes, their geometric component group orders, and the sizes of the nonsingular reduction groups at those primes. Fix a finite abelian $p$-extension $L/\mathbf Q$, possibly ramified above $p$. Let $S$ be the set of finite ramified primes other than $p$ and keep it fixed for every subfield. These are good primes. Let $X^S_F$ be the contragredient dual of the $p^\infty$-Selmer group over $F$ relaxed at $S$.

The proposed substitute for Proposition 9.1 is a single square presentation over $\mathbf Z_p[\operatorname{Gal}(L/\mathbf Q)]$, specializing to square presentations of $X^S_F$ over each $F\subseteq L$. Write $d$ for its determinant. For every character $\chi$, taken in primitive form, put $f_\chi=\operatorname{cond}\chi$ and $P_q(x)=1-a_qx+qx^2$. Then, with $v_p(p)=1$ and $v_p(0)=+\infty$,
$$
 v_p\big(\chi(d)\big)
 =
 v_p\!\left(\frac{\tau(\chi^{-1})L(E,\chi,1)}{\Omega_E}
       \prod_{\substack{q\in S\\q\nmid f_\chi}}
         P_q(\chi(q)^{-1}/q)\right).                                      \tag{1}
$$
Here $\Omega_E$ is the total real Néron period. The Gauss-normalized algebraic value is interpreted using fixed complex and $p$-adic embeddings. Inversion of every character has no effect on (1). Each conjugate lies in the same $p$-power cyclotomic field and there is one prime above $p$.

The common presentation and (1) suffice for the corank comparison, relative leading valuation, fixed central-valuation asymptotics and the abelian applications in those sections. The claim is weaker than proving association to Kurihara's generator in the integral group ring. Characterwise valuations alone would not identify an integral group-ring unit. No oriented leading congruence follows from (1).

## 2. The global determinant over the tame and cyclotomic directions

Write $K$ for the field cut out by the local factors of the Dirichlet characters of $L$ at primes other than $p$. Here the prime-to-$p$ part refers to the conductor. The characters themselves have $p$-power order. Let $K_\infty=K\mathbf Q_\infty=L\mathbf Q_\infty$ where $\mathbf Q_\infty$ is cyclotomic. Write
$$
 H=\operatorname{Gal}(K/\mathbf Q),\qquad
 \Lambda=\mathbf Z_p[[\operatorname{Gal}(\mathbf Q_\infty/\mathbf Q)]],
 \qquad R=\Lambda[H].
$$
Thus $R$ is local and $S$ is exactly the set of primes ramified in $K$. Put $\Sigma=S\cup\{p,\infty\}\cup\{q:q\mid N_E\}$, $T=T_pE$, and $\mathbb T=T\otimes R$ with inverse tautological twist. Use
$$
 A=R\Gamma(\mathbf Z[1/\Sigma],\mathbb T)
$$
for the global complex, with archimedean terms in the usual odd-prime convention. Use $A_F$ for the base change to $R_F=\mathbf Z_p[\operatorname{Gal}(F/\mathbf Q)]$. By derived Shapiro this is global cohomology over $F$ with the same primes inverted. Equivalently form the usual continuous cochain complexes of the induced representations at each level.

The global complex has a free model $R^{b+1}\xrightarrow{D}R^b$ in degrees $1,2$. Indeed it is perfect, its residue has zero $H^0$ by irreducibility, the $p$-cohomological dimension is two, and the Euler characteristic is $-1$ by oddness. In these bases a generator of the inverse determinant maps into $H^1(A)$ by the signed column minors of $D$. Denote that vector by $c$. This polynomial construction commutes with specialization even when $D$ loses rank.

We use [Bullach–Burns, Theorems 9.2 and 9.4, pp. 128–129](https://dominikbullach.github.io/bb.pdf#page=128). Their image hypothesis holds and $E$ has good reduction at $p$. In this rank-one setting their conclusion is
$$
             z^{\mathrm{Kato}}_{K_\infty}=u\,c,\qquad u\in R.                 \tag{2}
$$
To unpack the determinant convention, their $C_\Sigma$ is the dual of compact supports shifted by $-2$, with the archimedean free quotient $Y$ retained. Global duality identifies the remaining factor with global cohomology shifted by one. The dual Tate coefficient is identified by the Weil pairing, using inverse action on the induced coefficient as in [§8, (8.17)](https://dominikbullach.github.io/bb.pdf#page=109). The free quotient has rank one here since every finite layer is totally real. Trivializing it by their Betti basis gives $\det^{-1} A$. More explicitly the two-term model with the free quotient retained has one extra free target row which can be split off, and evaluating at its generator gives the alternating minors of the remaining $b$ rows. This is exactly passage to cohomology over the total quotient ring. A different integral basis multiplies the vector by a unit. The generic rank is one on every character component by weak Leopoldt, or by Kato reciprocity and the nonvanishing of all but finitely many cyclotomic twists as used in the proof of [Bullach–Burns, Corollary 9.7](https://dominikbullach.github.io/bb.pdf#page=130). Equality of the vectors holds integrally since $H^1(A)\subset R^{b+1}$. Only the inclusion of Theorem 9.4 is used. Assuming the equality in Corollary 9.7 via BSD in the base field would introduce the positive-rank leading coefficient one wants to avoid.

**Claim that $u$ is a unit.** Project $R\to\Lambda$ by killing $H$. The determinant specializes with the **same** $\Sigma$. The Kato class specializes to the usual class over $\mathbf Q_\infty$ multiplied by the Euler factors of $S$, by Theorem 9.2(i). So does the inverse-determinant lattice. In fact adding a good $q\ne p$ to the set of inverted primes over $\mathbf Q_\infty$ gives the localization triangle with quotient $R\Gamma(\mathbf F_q,\mathbb T_{\Lambda}(-1))[-1]$. Its differential has determinant, up to a unit,
$$
       \det(1-q^{-1}\operatorname{Fr}_q(T)[q]^{-1})
        = P_q([q]^{-1}/q).
$$
Here $[q]$ denotes arithmetic Frobenius in the cyclotomic group. This complex has degrees $1,2$, so its **inverse** determinant maps to the ideal generated by that polynomial. This can equally be checked by a block-triangular basis computation over the fraction field. The factors are nonzero in the domain $\Lambda$, hence cancel even if they are nonunits. At bad primes the residue local complexes are acyclic by the size exclusions, duality and the local Euler characteristic. The omitted bad Euler factors have unit augmentation. It remains to prove the unit assertion on $\mathbf Q_\infty$ with $S=\varnothing$.

For this last assertion take the mapping fibre of the global complex to $R\Gamma(\mathbf Q_p,T^-\otimes\Lambda)$, with $T^-$ the ordinary unramified quotient. The local residue $H^0,H^2$ vanish by non-anomaly and local duality, so this quotient complex is free of rank one in degree one. The resulting square differential appends one localization row to $D$ and has determinant the image of $c$ under that row. Its $H^2$ is the classical cyclotomic Selmer dual by ordinary local comparison and Poitou–Tate. This module is torsion by [Burungale–Castella–Skinner, Theorem 1.1.2(b)](https://web.math.ucsb.edu/~castella/BCS.pdf#page=2), so the square differential is injective and its determinant generates the characteristic ideal. Their integral hypothesis (im) follows from the standard unipotent in $\mathrm{SL}_2(\mathbf Z_p)$. The same theorem identifies this ideal with the ordinary $p$-adic $L$-function.

For clarity, the image of $z^{\mathrm{Kato}}_{\mathbf Q_\infty}$ under a choice of generator of that same local row is the ordinary $p$-adic $L$-function up to a unit. Use [Kataoka, Theorems 3.2 and 6.1, pp. 12–13 and 40](https://arxiv.org/pdf/2008.02422#page=13) **only for $K=\mathbf Q$, $S=\varnothing$**, projecting to the trivial tame branch. His Assumption 3.7 in this case follows from $a_p\not\equiv1\bmod p$ by Proposition 3.9. Trace his local points down by the group of order $p-1$ and multiply the level of conductor $p^j$ by $\alpha^{-j}$, with $\alpha$ the ordinary root. The trace relation makes these compatible from $j\ge1$, and they generate by Theorem 3.2(2). Tate duality thus gives an integral basis of the singular row. At each nontrivial character $\psi$ of conductor $p^j$ the logarithm resolvent of this generator is $\alpha^{-j}\tau(\psi)$, by Theorem 3.2(3). The dual exponential resolvent of the Kato element with inverse weights is $L_{\Sigma}(E,\psi^{-1},1)/\Omega_E$ by explicit reciprocity, as in [Bullach–Burns, Theorem 9.2(iii)](https://dominikbullach.github.io/bb.pdf#page=128) or [Kataoka, (6.1)](https://arxiv.org/pdf/2008.02422#page=40). Their product is precisely the Tate pairing resolvent, by the trace formula in Step 4. The real period choices differ by at most a power of two. The additional bad factors are units as above. Equality of the resulting bounded measures follows from equality on all nontrivial finite-order characters, since a nonzero element of $\Lambda$ has only finitely many such zeros. A simultaneous inversion convention changes the ordinary series by its functional-equation unit.

Thus the two elements of the singular row generate the same nonzero ideal. The image of $u$ in $\Lambda$ is a unit, proving the claim in $R$ since $H$ is a finite $p$-group. No equivariant Coleman map over the tame extension $K$ was invoked. In particular the stronger non-anomaly condition over the full field of roots of unity of the tame conductor, required for the direct use of Kataoka there, has not been assumed.

## 3. From one global matrix to the relaxed Selmer presentation

At finite level $F$ use the mapping fibres
$$
 D'_F=\operatorname{fib}\big(A_F\longrightarrow R\Gamma(\mathbf Q_p,\mathbb T_F^-)\big),
\quad
 D_F=\operatorname{fib}\left(A_F\longrightarrow
 R\Gamma(\mathbf Q_p,\mathbb T_F^-)\oplus
 \bigoplus_{q\in S}R\Gamma(\mathbf Q_q,\mathbb T_F)\right).
$$
The second fibre imposes zero compact local condition at $S$, hence **relaxed** discrete local condition there. Omitting the full complexes at $S$ without a comparison would be a mistake. At the bad primes the local complexes are acyclic. At $p$ the residual local ordinary quotient has no $H^0$ or $H^2$, the quotient complex is free rank one in degree one and its $H^1$ identifies integrally with the singular quotient by the ordinary Kummer condition. Indeed the ordinary positive submodule has $H^2=0$ by duality. On the discrete side the unramified ordinary quotient has no invariants, and the unramified condition on it is zero. The formal and reduction Kummer sequences then give the same local condition, also over ramified layers. Non-anomaly persists since all residue degrees are $p$-powers.

The residual complex $D_F$ has cohomology only in degrees $1,2$, by the global $H^0$ vanishing and duality at $H^3$. The Euler characteristic is zero. Minimal free models over the local ring $R_F$ give a square presentation and
$$
                         H^2(D_F)=X_F^S .
$$
This last identification is finite-level Poitou–Tate followed by inverse limit, with no global torsion term since $E(F)[p]=0$. All these complexes commute with derived change of group ring, including the full terms at $S$. Thus one differential at $L$ specializes to the claimed presentations at every $F$, with right exactness at the cokernel. Write $d'_F$ for the determinant of the square model of $D'_F$ and $d_F$ for that of $D_F$, defined up to units.

Appending the singular row to the specialized global matrix shows by expansion along the last row that $d'_F$ is, up to a unit, the singular localization of the specialized Kato class. By (2) this holds also at characters where some minors vanish. At finite levels where primes of $S$ drop out, the specialized class retains their Euler factors by the norm relation.

For every $q\in S$ the full local complex is acyclic after inverting $p$. Integrally $H^0=0$, $H^1$ is the sum of the local $p$-primary point groups, and $H^2$ is the sum of their duals. The last two groups have equal order. This follows from the local Kummer sequence and Tate duality, since $q\ne p$. Consequently
$$
 \chi(d_F)=0 \quad\Longleftrightarrow\quad \chi(d'_F)=0 .
$$
On a nonvanishing character the quotient of the two determinants is, up to an integral unit, the rational determinant of the full local terms or its inverse. This is the determinant identity for the exact triangle $D_F\to D'_F\to\bigoplus_{q\in S}R\Gamma(\mathbf Q_q,\mathbb T_F)$. One can choose compatible integral bases for the triangle before specializing. The product of the local determinants over **all** characters has $p$-valuation zero by the equal orders just noted. The same holds for the characters factoring through any $M\subset F$, by derived specialization and the identical calculation over $M$. In particular, if all characters of $F$ new over $M$ are nonvanishing, then
$$
  v_p\!\prod_{\chi\ {\rm new}}\chi(d_F)
   =v_p\!\prod_{\chi\ {\rm new}}\chi(d'_F).                                   \tag{2a}
$$
This subtracts valuations of local determinants only. It remains valid if some of the old global specializations vanish. No individual local determinant is being asserted to be a unit in a nonmaximal order.

## 4. The singular row and the discriminant factor

Take $P_F=E(F\otimes\mathbf Q_p)^{\wedge}_p$, using $p$-adic completion of the point groups, and write $G_F=\operatorname{Gal}(F/\mathbf Q)$. Local duality identifies the singular row with $\operatorname{Hom}_{\mathbf Z_p}(P_F,\mathbf Z_p)$, with contragredient action. Thus $P_F$ is free of rank one over $R_F$, since the integral group ring is self-dual and the singular row is free. One can check this also by local norm surjectivity. There is no local $p$-torsion by non-anomaly and the $p$-group invariant argument. Choose a point with norm generating the completed group over $\mathbf Q_p$. Its image modulo $p$ generates a free copy of $\mathbf F_p[G_F]$, since a nonzero kernel would contain the socle generated by the norm, and the base generator remains nondivisible upstairs by absence of $p$-torsion. The dimensions agree. For the norm statement, use unramified surjectivity and [Mazur–Rubin, Appendix B, Proposition B.2 and (B.1)](https://arxiv.org/pdf/math/0512085#page=24) for totally ramified cyclic order-$p$ steps in good ordinary non-anomalous reduction. In (B.1), $1-u$ is invertible.

Fix a basis point $P\in P_F$. Write $b=\log_E(P)\in F\otimes\mathbf Q_p$ and let $a$ be the dual exponential of the localized Kato class with respect to the Néron differential. The coordinate of its singular localization in $R_F$ can be taken to be
$$
                     \sum_{g\in G_F}\operatorname{Tr}(a\,gb)\,g .
$$
Here the trace is that of the local product over $\mathbf Q_p$. This is the logarithm–dual exponential formula for local Tate duality. For example, the coordinate of a functional $w$ is $\sum_g w(gP)g$, which is equivariant. For any fixed embedding of the local product into the split algebra, expanding the trace gives the character value
$$
     \left(\sum_h \chi^{-1}(h)\,h a\right)
     \left(\sum_g \chi(g)\,g b\right).
$$
The first factor is the incomplete $L$-value divided by the real period as in Step 2. For the second factor we only need a product over characters.

The resolvents of $b$ are all nonzero. Their product, up to sign, is the determinant of the matrix of embeddings of the basis $g b$ of the logarithm lattice. Its valuation is
$$
                  \tfrac12 v_p(|\operatorname{disc}F|)+\sum_{v\mid p} f_v,
                                                                            \tag{3}
$$
where $f_v$ is the residue degree. Indeed, the embedding determinant of an integral basis supplies the first term. The logarithm lattice has the volume of $\prod_{v\mid p}\mathfrak m_v$ because reduction has order prime to $p$, the formal logarithm has trivial kernel and it is an isometry onto the corresponding additive ideal at sufficiently deep levels. The indices down to the first level are then the same by successive residue quotients. This gives exactly the second term, including at wild primes. For the factors through $M$, replace $b$ by its trace. The norm of the basis point is a basis over $M$ by norm surjectivity, or by specializing the dual of the singular row. The same formula holds with $F$ replaced by $M$.

Among all characters of $F$ exactly $\sum_{v\mid p} f_v=[G_F:I_p]$ are unramified at $p$. For each such character the omitted good Euler polynomial at $p$ has valuation $-1$. Its numerator after multiplying by $p$ reduces to $1-a_p\ne0\bmod p$, in the residual field of the character values. For ramified characters there is no such factor. Consequently the second term of (3) cancels exactly for the new characters. The first term gives the Gauss-sum contribution by conductor–discriminant and inverse pairing of even characters. The omitted bad Euler factors are units. The remaining omitted factors are the good Euler polynomials at the unramified members of $S$.

Apply (2a) first to a cyclic quotient $F$ and its index-$p$ subfield $M$. The new characters form a single Galois orbit. The character values of the determinant on this orbit have equal valuations. The same holds for the Gauss-normalized central values and for the products of omitted tame factors. Hence the equality of valuations of their products gives (1) for each faithful character. Vanishing is equivalent by Step 3 and nonvanishing of the logarithm resolvents. Taking all cyclic quotients handles every nontrivial character. The trivial character follows from the same calculation with all factors over $\mathbf Q$, or by projecting to the ordinary cyclotomic line first. This completes the proposed argument.

## 5. Exact scope and checks still appropriate

This route uses the claimed determinant inclusion in a preprint. It exchanges one external input for another with a distinct proof. The full proof of [Geng–Zhai, Theorem 1.1](https://arxiv.org/pdf/2612.29268#page=2) is unnecessary if the comparisons above are accepted. Neither external theorem is independently certified here.

The points worth a second check are the section and orientation of the archimedean free quotient in (8.17), the Euler normalization under global localization and the identification of the ordinary quotient with the local singular lattice. The computation of (3) avoids a freeness claim about the different of a wildly ramified extension. It also avoids a common invalid step of inferring an integral equivariant equality from equality on each character. The one integral matrix is built before evaluation and its characteristic-zero projections are used only for (1).

The case of $L=\mathbf Q$ has no new characters. For a totally ramified cyclotomic extension the local logarithm lattice contributes one additional unit of $p$-valuation over the discriminant term, canceled by the single unramified character. For a completely unramified extension at $p$ it contributes $[L:\mathbf Q]$, canceled by all characters. These end cases provide normalization checks. A different omission set at some intermediate field would spoil the matrix comparison.

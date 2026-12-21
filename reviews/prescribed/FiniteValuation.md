# A shorter finite-level route around the cyclotomic µ input

**Status.** Proposed deduction for independent scrutiny. This note supersedes the [longer local determinant route](Valuation.md) for the applications considered here. Its external inputs are [Bullach–Honnor, §§2–4](https://dominikbullach.github.io/MazurTate.pdf#page=8), including their use of [Bullach–Burns, Corollary 9.6(i)](https://dominikbullach.github.io/bb.pdf#page=129), and an integral cyclotomic main conjecture over the rational base alone. No vanishing of the cyclotomic µ-invariant is used. The two possible involution conventions on the group ring matter in the relaxed case. I spell them out below.

## 1. Statement and scope

Let $E/\mathbf Q$ be an elliptic curve and $p>3$. Assume

* good ordinary reduction at $p$ and $p\nmid\#\widetilde E(\mathbf F_p)$,
* image on $T=T_pE$ containing $\mathrm{SL}_2(\mathbf Z_p)$,
* $E(\mathbf Q_v)[p]=0$ and $p\nmid\#\widetilde E_{\rm ns}(\mathbf F_v)$ at every bad prime $v$,
* the integral ordinary cyclotomic main conjecture at $\mathbf Q$ for the trivial tame branch, with the Néron-period normalization.

The local nonsingular order assumption makes the bad Euler factors units, and the local torsion assumption removes the remaining bad local complexes. These are finite exclusions for a fixed non-CM curve. For the last input one can use [Burungale–Castella–Skinner, Theorem 1.1.2(b)](https://web.math.ucsb.edu/~castella/BCS.pdf#page=2), with (im) supplied by a standard unipotent in the determinant kernel. The semistable case in [BSD Orientation §6](../../text/bsd/BSD_Orientation.txt#L1657-L1667) also has [Skinner–Urban, Theorem 3.6.9](https://www.math.columbia.edu/~urban/eurp/MC.pdf#page=45).

Fix a squarefree $m$ of good primes away from $p$, write $S=\{q:q\mid m\}$, and let $K/\mathbf Q$ be an abelian $p$-extension of conductor $m$ (possibly $m=1$). Let $\Gamma$ be the cyclotomic $\mathbf Z_p$-group, $H=\mathrm{Gal}(K/\mathbf Q)$, $R=\mathbf Z_p[H][[\Gamma]]$, $\Lambda=\mathbf Z_p[[\Gamma]]$. Let $\#$ act by inversion on group elements, and let $\sigma_v$ be arithmetic Frobenius in any quotient where it is defined. A character of conductor $f$ is identified with its primitive Dirichlet character by arithmetic reciprocity. Use the contragredient action on the Pontryagin dual. Write
$$
 D_q(X)=1-a_qX/q+X^2/q,\qquad
 M_E(\chi)=\tau(\chi)L(E,\chi^{-1},1)/\Omega_E .
$$
Here $\Omega_E$ is the total real period. The analytic normalization in Bullach–Honnor uses a primitive real period, differing by a power of two independent of the field. All characters of a $p$-group are even in this setting.

**Claim.** There is a square matrix $D$ over $R$ which in every finite quotient $G$ of $H\times\Gamma$ presents the dual of the $p^\infty$-Selmer group over the corresponding field, relaxed at every prime over $S$, with $S$ kept unchanged. Up to a single $R$-unit its determinant is the element $Z^\#$ for which
$$
 \chi(Z)=e_p(\chi)\, M_E(\chi)
             \prod_{\substack{q\in S\\ q\nmid f}}
              (-\chi(q))D_q(\chi(q)^{-1}).
 \tag{1}
$$
Here $e_p(\chi)=\alpha^{-v_p(f)}$ for $p\mid f$, and otherwise
$e_p(\chi)=(1-\alpha^{-1}\chi(p))(1-\alpha^{-1}\chi(p)^{-1})$,
where $\alpha$ is the unit root. For the primitive Néron period one can put that period in (1) and absorb the constant unit afterwards. In particular all **orbit products** have exactly the same valuations and vanishing as in [Relative BSD, Proposition 9.1](../../text/bsd/Relative_BSD.txt#L1662-L1689). The end of the proof below compares the elements themselves.

This would dispense with Geng–Zhai's recent µ assertion in the relative comparison, and with the µ hypothesis at $p>3$ in the silent-prime applications of BSD Orientation. It would also dispense with the auxiliary non-anomalous large-prime µ assertion in Corollary 9.2 of that draft. It retains the assumptions on rank and Sha needed to identify the parameter as the analytic rank. Bullach–Honnor and Bullach–Burns impose $p>3$. This route says nothing new about $p=3$.

## 2. A common square presentation

With universal inverse tautological twist $T_R$, take global cochains unramified outside $pNm\infty$ and use local conditions as follows. Use the ordinary positive submodule at $p$, the zero compact condition at every $q\mid m$, and zero at the bad primes, where the full local complex is acyclic. Use modified cochains at infinity. Let $C_R$ be the resulting mapping fiber. The zero compact condition is dual to the fully relaxed discrete one. It is important to keep the **whole** local complex as the target at $q\in S$, even if $q$ is unramified in a later quotient.

Continuous cochains here are perfect with derived change of coefficients, as in [Nekovář, Selmer complexes, §§3, 6, 8–9](https://www.numdam.org/item/AST_2006__310__R1_0.pdf). Equivalently work with the minimal free model and its derived reduction to the residue field. The global residual invariants vanish by irreducibility, the global and local residual cohomological dimensions are at most two, and the residual third cohomology of the mapping fiber vanishes by duality since the dual invariant group vanishes. At $p$ non-anomaly persists in $p$-power residue degree, and the positive residual line has nontrivial inertia. The ordinary condition agrees with the Kummer condition, with no extra invariant term. Acyclicity at each bad prime follows from residual local torsion vanishing, local duality and the local Euler characteristic. Equivalently compare [BSD Orientation, Lemma 2.3](../../text/bsd/BSD_Orientation.txt#L689-L737) with the indicated extra full local targets. The difference at $q\in S$ has residual Euler characteristic zero. At the base the ordinary Selmer complex has residual dimensions equal by self-duality. Thus the minimal free complex has equal ranks in degrees 1 and 2 and no other terms. Call the differential $D$.

By Shapiro and Poitou–Tate, the second cohomology of each finite specialization is exactly the stated discrete dual. Right exactness gives a presentation and coinvariants even at singular specializations. At the cyclotomic projection $H=1$, put $D_{\Gamma}$ for the specialized differential. The determinant ideal there is
$$
 (\det D_\Gamma)=
 \left(\mathcal L_E\prod_{q\in S}D_q(\sigma_q)\right)
       \quad\text{in }\Lambda.
 \tag{2}
$$
Indeed, the compact strict complex maps to the usual complex with cone the sum of the unramified local complexes at $q\in S$. On this line all those places are unramified. Each cone term is in degrees 0 and 1, with differential Frobenius minus one on $T\otimes\Lambda^\#$. Its determinant is
$$
 1-a_q\sigma_q^{-1}+q\sigma_q^{-2}
        =q\sigma_q^{-2}D_q(\sigma_q).
$$
This is nonzero since $\sigma_q$ has infinite order and the Euler polynomial is nonzero. The determinant triangle, or a calculation over the height-one localizations of $\Lambda$, now gives (2) from the integral cyclotomic main conjecture. For clarity, the triangle identifies the strict second cohomology up to ranks with an extension by the degree-one local cokernels. All generically acyclic ordinary differentials are injective over $\Lambda$. The characteristic and zeroth Fitting ideals agree for such square presentations. If the cyclotomic convention uses $\mathcal L_E^\#$, it generates the same ideal by the ordinary functional equation. In particular $\det D_\Gamma\ne0$, irrespective of µ.

## 3. An integral containment before correcting tame Euler factors

For $j\ge0$ put $F_j=\mathbf Q(\mu_{mp^j})$, $G_j^{\rm full}=\mathrm{Gal}(F_j/\mathbf Q)$, and $L_j=K\mathbf Q_{j-1}$ if $j\ge1$, where $\mathbf Q_a$ is the degree $p^a$ cyclotomic layer. Put $L_0=K$ as well. Use $A_j=\mathrm{Gal}(L_j/\mathbf Q)$. In the notation of [Bullach–Honnor, Lemma (2.7), Theorems (2.8) and (2.10)](https://dominikbullach.github.io/MazurTate.pdf#page=10), define
$$
 Y_j=\pi_{F_j/L_j}\mathcal P_{F_j}
               (y^{\rm Kato}_{mp^j},\,k_{mp^j}).
$$
The $k$-element is integral in the formal group by (2.10)(b) and non-anomaly. The $y$-element is obtained by dividing the global $z$-element by the bad Euler factors, as in (2.8)(b). These factors may fail to be units over the full cyclotomic field, so perform the division **after projection**. They are units over $\mathbf Z_p[A_j]$, since their augmentations are units and this is a local ring.

The crucial finite containment is
$$
   Y_j^\#\ \in\ (\det D_{A_j}) .
   \tag{3}
$$
This concerns the **uncorrected pairing**, not the raw Mazur–Tate symbol at imprimitive characters. To see it use [Bullach–Honnor, Theorem (3.6)](https://dominikbullach.github.io/MazurTate.pdf#page=25) for $z^{\rm Kato}_{F_j}$. The theorem applies to the full field, even if it contains $\mu_p$, by potential good reduction. Its no-$p$-torsion condition in the following step holds over all abelian extensions by their Remark (2.9). Apply [Proposition (4.6), (29)](https://dominikbullach.github.io/MazurTate.pdf#page=31) with $\Pi=\varnothing$, $\Sigma=S(F_j)$, $Q=k_{mp^j}$, and $\nu=1$. This places the pairing with $z$ in the involuted Fitting ideal of $H^2(\widetilde D_{F_j,\Sigma,\varnothing,Q})$. By [Lemma (4.4)(b)](https://dominikbullach.github.io/MazurTate.pdf#page=29) the projection gives the same assertion downstairs with $Q'=\mathrm{Tr}_{F_j/L_j}Q$, keeping $\Sigma$ fixed.

In that auxiliary compact complex the condition away from $p$ is zero at all finite places of $\Sigma$, exactly as required. At $p$ the local map factors from the single free module in degree one via the Kummer class of $Q'$, then through the full finite condition. Replacing this local source by the full finite condition gives a surjection on second cohomology. Indeed the comparison cone is the cone from the single free module in degree one to $E(L_{j,p})^\wedge_p[-1]$, which has zero $H^2$. This is the proof of Lemma (4.4)(a) applied at $p$ only. The resulting second cohomology is the relaxed dual presented by $D_{A_j}$. Fitting ideals increase under a surjection. Removing the projected bad Euler factors now gives (3). Applying only Theorem (1.4) of Bullach–Honnor without this step would give a containment for the ordinary dual, insufficient at nonsilent primes.

## 4. Stabilization and finite-character values

Use $\mathrm{cor}$ for the additive sum over all lifts in a group ring. For $j\ge2$ put
$$
 Z_j=\alpha^{-j}\left(Y_j-\alpha^{-1}
              \mathrm{cor}_{A_{j-1}}^{A_j}Y_{j-1}\right).
$$
These elements still satisfy (3) in place of $Y_j$. In fact $D_{A_{j-1}}$ is obtained by projection of $D_{A_j}$, and multiplying any lift by the norm element realizes transfer. Inversion commutes with transfer. Thus any transferred multiple of the downstairs determinant is a multiple of the upstairs determinant.

The norm relations for $y$ in (2.8), the trace relations of (2.10)(c), and the pairing compatibilities in (2.7)(b),(c) give
$$
 \pi_{A_j/A_{j-1}}Y_j
  =a_pY_{j-1}-\mathrm{cor}_{A_{j-2}}^{A_{j-1}}Y_{j-2}
      \quad(j\ge3).
$$
Here corestriction of $y$ adds no $p$-Euler factor because the defining set always includes $p$. In the term with the lower $k$-element, pair with that element pulled up to the higher field. The coefficient is constant on each coset of the kernel and equals its lower-field value by trace duality, which gives the additive transfer. Projecting the full-field transfer commutes with the indicated transfer because the respective kernels have order $p$ and project isomorphically. At $j=2$ the lower transfer instead projects to $(p-1)Y_0$ because the full step from $F_0$ to $F_1$ has order $p-1$ and its image on $A_1$ is trivial. Also
$$
 Y_1=(a_p-\sigma_p-\sigma_p^{-1})Y_0.
$$
Since $a_p=\alpha+p/\alpha$, the $Z_j$ are compatible and their projection to $H$ is
$$
 (1-\alpha^{-1}\sigma_p)(1-\alpha^{-1}\sigma_p^{-1})Y_0 .
$$
These computations also follow by taking the pairings of Lemma (2.7) before projection and summing the resulting coset coefficients. They explicitly account for the prime-to-$p$ cyclotomic branch in the first step. Write $Z=\lim Z_j\in R$.

To see the character formula, first consider a primitive character of conductor $f=d p^s$, $d\mid m$, using $m=d$. At $s>0$ we have $s\ge2$, since all characters have $p$-power order. At level $s$ the lower transfer evaluates to zero, so the multiplier is $\alpha^{-s}$. At $s=0$ use the projection to $H$ just computed. At each $q\mid d$ the extra factor in (2.10)(a) evaluates to 1. Indeed the formula for $\lambda^{(q)}_1(X)$ just before [Lemma (2.15)](https://dominikbullach.github.io/MazurTate.pdf#page=14) is $D_q(X)$ plus a multiple of the inertia norm, since $c^{(q)}_1=1$ and $\omega^{(q)}_{1,1}=1$. The inertia norm vanishes under the character. Thus on the primitive conductor the pairing gives exactly the Mazur–Tate symbol. Its primitive value is $M_E(\chi)$ up to the constant period choice by Remark (2.3)(c). One can do this computation on the full cyclotomic field of that conductor, so a subfield of $K$ isolating every chosen tame component is unnecessary.

For an omitted $q\mid m/d$, comparison after removing this $q$ from the full conductor uses
$$
 \mathrm{cores}\, y^{\rm Kato}_{qf'}=D_q(\sigma_q^{-1}) y^{\rm Kato}_{f'},
 \qquad \mathrm{Tr}\,k_{qf'}=-\sigma_q^{-1}k_{f'}.
$$
The first input is linear and the second input conjugate-linear for the group action by (2.7)(b). This yields $-\sigma_qD_q(\sigma_q^{-1})$ on the pairing. Hence (1), including the imprimitive characters and the case of trivial character. These extra factors are generally **not** units when $q$ is nonsilent, which is why the full strict local comparison in (2) is needed.

## 5. Upgrading the containment to equality

Each $Z_j^\#$ is in the specialization of $(\det D)$ by (3). Passing to the inverse limit gives $Z^\#\in(\det D)$ in $R$. For example take the nested nonempty sets of all possible lifts of multipliers from the finite group algebras. These sets are closed in the compact ring $R$, so they have a common point. Write $Z^\#=W\det D$.

By (1), the cyclotomic projection of $Z^\#$ is
$$
 \mathcal L_E^\#\prod_{q\in S}(-\sigma_q^{-1})D_q(\sigma_q)
$$
up to the harmless period unit. This follows by evaluation at every finite cyclotomic character, or directly from the norm relations. Comparison with (2) shows that the projection of $W$ is a unit in $\Lambda$, by cancellation of a nonzero element of this domain. Since $R$ is local with the same residue field, $W$ is a unit in $R$. This gives the promised common matrix and determinant. There is no division by a power of $p$, no assertion that the projection modulo $p$ of $\mathcal L_E$ is nonzero, and no assumption that a particular finite specialization is regular.

For the precise normalization in Relative BSD equation (18), the ordinary functional equation gives
$$
 M_E(\chi^{-1})= w(E)\chi(N) M_E(\chi)
$$
for the even characters here, as their conductors are prime to the conductor $N$ of $E$. Use the arithmetic Frobenius $\sigma_N$ and, for $q\in S$, the element
$$
 U_q=1+\frac{q-1}{|I_q|}\sum_{g\in I_q}g\ \in R,
$$
where $I_q\le H$ is inertia. This is integral because $|I_q|\mid q-1$, and is a unit by augmentation. It acts by $q$ precisely on the unramified characters and by 1 otherwise. Equation (1) now shows that
$$
 w(E)\sigma_N^{-1}\Big(\prod_{q\in S}U_q\Big) Z^\#
$$
has exactly the evaluations $\chi^{-1}(\xi_{L,S})$ of (18) at every finite quotient, after adopting the total real period. Indeed $\chi^{-1}(Z^\#)=\chi(Z)$ and $D_q(\chi(q)^{-1})=P_q(\chi(q)^{-1}/q)$ in the draft's notation. If the reciprocal character convention is chosen, invert that convention throughout (1)–(3). For the applications involving orbit norms only, the distinction disappears since inversion permutes each full orbit. No equality of absolute complex leading coefficients is obtained.

## 6. Simplification for BSD Orientation

For the silent-prime case of [BSD Orientation, Lemma 2.5](../../text/bsd/BSD_Orientation.txt#L824-L872) there is a still shorter proof when $p>3$. Work over the tame field $K$ and its cyclotomic finite layers. All the tame local terms are acyclic, so the ordinary dual is already presented by the specialized matrix. [Bullach–Honnor, Theorem (1.4)(b), Remark (1.5)(a) and Definition (2.2)](https://dominikbullach.github.io/MazurTate.pdf#page=3) give containment of the **raw** Mazur–Tate element at each conductor in its Fitting ideal. The conductor is coprime to $N$, so $\delta(m)=1$ and the involution can be removed. The odd symbol disappears in a totally real quotient. The period scale is a fixed $p$-unit.

For $j\ge2$ the conductor is $mp^j$ on $K\mathbf Q_{j-1}$. Transfer of the raw symbol at $mp^{j-1}$ gives another multiple of the same determinant when $j\ge3$. Taking $j\ge3$ suffices for the inverse limit and avoids the first-conductor convention at $mp$. Thus the stabilized bounded system in that draft is divisible integrally by the common determinant by compactness as above. Its cyclotomic projection (H5) differs from $\mathcal L_E$ by units because the tame primes are silent. The cyclotomic main conjecture and locality give the unit comparison with the **exact** raw projected systems of the draft. One can retain the chosen comparison of paired bases in (H3) and the same argument for the common scalar. In particular neither the µ input nor the delicate characteristic-zero comparison of individual twisted periods in Lemma 2.5 is needed for $p>3$.

## 7. Checks a referee should make first

1. Match the contragredient action and the occurrence of $\#$ on the right of Bullach–Honnor (29) with the inverse tautological action on compact coefficients. The cyclotomic Euler factor test in (2) detects a one-sided inversion.
2. Check the $p$-only version of the auxiliary-to-classical map of complexes. Projecting directly to a primitive Fitting ideal at this point would lose the desired relaxation.
3. Verify the two distinct uses of the norm elements. The projected full transfer at the first tame $p$-step has multiplicity $p-1$, and a missing tame inertia group contributes $D_q$ on the pairing before the unit $U_q$ adjusts (18).
4. Treat Bullach–Honnor and its determinant input as external mathematical results requiring their own specialist review. This note is a reduction to them. It does not establish them or replace an independent check of the ordinary Selmer complex.

# Independent referee report

**Manuscript** *A random matrix law for Selmer groups in abelian extensions of the rationals*, research draft, revision 1, 20 December 2026, 24 pages.

**Recommendation** Request a focused revision and a second specialist check of the arithmetic argument. I would support publication in a leading arithmetic geometry or general mathematics journal if that check concurs. I found no counterexample, contradictory consequence, or missing mathematical step that I believe invalidates the main theorem. This is a positive report with specific requests for clarification. The proof is ambitious enough that neither agreement of the numerical examples nor one reading of the cochain argument should be treated as certification.

## 1. What the paper would establish

The main result is Theorem 1.1, pp. 2–3. Fix $E/\mathbb Q$, an odd prime $p$, and a finite abelian $p$-group $G$. Assume full residual image, good ordinary non-anomalous reduction at $p$, and no local $p$-torsion at bad primes. Require every ramified prime to be good, away from $p$, and to have no residual fixed vector. For marked fields ordered by conductor, a single Haar skew-Hermitian perturbation of an alternating presentation of the base Selmer dual gives the limiting joint law over all subfields. The topology is total variation on module isomorphism classes, with the indicated quotient actions. There is no assertion of a joint law of chosen restriction maps, pairings, or bases.

The especially compelling consequence is fixed degree with unbounded exponent. For one explicit rank-three curve the draft gives cyclic cubic fields with full 3-primary Tate–Shafarevich group $(\mathbb Z/3^k)^6$ and unchanged rank, with relative density $(52/81)3^{-9k}$ for each fixed $k$. Another strong consequence is the sharp exponent in Theorem 6.1, including groups with unequal cyclic factor orders. Theorem 7.1 shows that even the first derivatives and all proper subfield **abstract groups** can miss information about the top group.

The family restriction matters mathematically. Among tame conductors of the specified type the restricted fields have density zero. No result on the unrestricted distribution follows by conditioning in reverse. The proof also gives no uniformity as $k$ grows with the conductor. The manuscript largely states both qualifications well.

## 2. Originality and closest comparisons

I searched the research literature for cyclic and abelian base change, higher Selmer pairings, fixed-degree growth of the exponent, and ramified Hermitian matrix laws. These are the most consequential comparisons I could verify.

- **The closest arithmetic predecessor is [B. Shaibat, *Selmer groups at one auxiliary prime and growth in cyclic fields*](https://hexagonmath.org/pdf/2612.03059v1)**, especially Proposition 2, Theorem 3, equations (9)–(13), Proposition 7 and Theorem 1. It already has a finite abelian presentation, the cup-product primitive, Frobenius correction and commutator mechanism including diagonals, uniform symmetric tangents after averaging over generators, higher precision on independently lifting classes, and the nonsingular cyclic calculation. It treats one varying prime for its distribution, with $p\ge5$ and hypotheses distinct from those here. It does not supply the simultaneous mixed coefficient assertion with old twists, the unequal-precision correction, or uniformity of integral presentations over varying conductors. The draft credits the preprint prominently. It is a recent proposed proof, and the present argument appropriately reconstructs the needed arithmetic.
- [Mazur–Rubin, §§6–7, especially Theorems 7.5 and 7.7](https://www.math.uci.edu/~krubin/preprints/organization.pdf), [Nekovář, *Selmer complexes*](https://www.numdam.org/item/AST_2006__310__R1_0/), and [Burns–Kurihara–Sano, §5.3](https://arxiv.org/pdf/2103.11535#page=21) supply important antecedents for self-dual complexes, specialization, and Bocksteins. [Burns–Macias Castillo–Wuthrich, Proposition 3.1, Remark 3.2 and Theorem 2.7](https://arxiv.org/pdf/1505.04642) deserves an additional citation for coinvariant control and integral Galois structure. Their torsion-free lattice and norm diagrams should be distinguished from the present random torsion and integral presentations.
- [A. Smith, Part I](https://arxiv.org/pdf/2207.05674) develops the use of grids and higher pairings. [Part II, Example 3.9, pp. 15–16](https://arxiv.org/pdf/2207.05143#page=15) explicitly identifies the diagonal obstruction for odd self-dual twists. The present approach handles those entries in a family where every new ramified prime has acyclic local cohomology. It does not address the general obstruction in Smith's larger family. [Keliher–Park](https://arxiv.org/pdf/2607.01126) study residual twist Selmer ranks and give conditional rank-growth bounds under the Extended Riemann Hypothesis. [Kriz–Nordentoft, Definition 4.1 and Corollary 5.2](https://arxiv.org/pdf/2310.20678) use the same orderly primes for compatible analytic elements. [Fischer–Nordentoft](https://arxiv.org/pdf/2606.31646) prove existence results for abelian rank stability in analytic rank zero. These comparisons leave room for the proposed integral law.
- [Ouyang–Xie](https://doi.org/10.1112/S0010437X22007734) obtain unbounded $p$-rank in cyclic degree $p$. I checked the publisher's abstract. [Clark–Sharif, Theorem 3](https://arxiv.org/pdf/0811.3019#page=3) obtain elements of order $P$ in degree $P$. [P. Graham, Theorems 1 and 9](https://hexagonmath.org/pdf/2612.00109v2) study fixed parts and entire groups on constructed sufficiently large degree fields in analytic rank zero. None of these statements gives arbitrary exponent at one fixed odd prime and one fixed degree, with bounded generator number, fixed positive rank and the indicated densities. [Bartel, (2.5) and §4](https://arxiv.org/pdf/1204.1166) gives useful order relations. An order relation alone cannot yield the distinctions in Theorem 7.1.
- For context add [Bhargava–Kane–Lenstra–Poonen–Rains](https://arxiv.org/abs/1304.3971) on probabilistic Selmer models and [Jungin Lee, §2](https://arxiv.org/pdf/2205.09368#page=5) on Haar Hermitian matrices over quadratic extensions of $\mathbb Q_p$. In particular the ramified Hermitian elementary-divisor constraints have antecedents. Lee's asymptotic is in the matrix dimension. Here the dimension is fixed and arithmetic fields vary. I would reserve priority claims for the arithmetic law and its applications. I did not establish priority of the local determinant generating function in isolation.

**My assessment of novelty.** The decisive new steps appear to be the deformation at previously chosen primes, the entrywise precision argument in Lemma 3.2, and the combination of square-free coefficient prescription with the finite-difference and conductor argument. They change the scope of the one-prime result substantially. I found no prior theorem giving this combination or its joint limiting law. A search cannot rule out an unindexed or contemporaneous treatment.

## 3. Technical assessment of the main theorem

### 3.1 Presentations and duality, pp. 4–9, Lemmas 2.1 and 2.2

I tested whether the proof inadvertently tensors a quasi-isomorphism with a nonflat ring, loses the trace at a forgotten prime, reverses the marked action, or uses an unproved strict choice of bases. The construction addresses these risks.

**Local conditions.** At a bad or permitted ramified place the residual $H^0$ is zero. Weil self-duality and the local Euler characteristic away from $p$ give vanishing in degrees two and one. The filtration argument applies to the full twisted coefficient module. At $p$ the extensions are unramified of $p$-power degree. The residual ordinary quotient has Frobenius eigenvalue different from one, and raising to a $p$-power preserves this property. Inertia on the positive line has nontrivial residual cyclotomic action even at $p=3$. The formal point argument gives containment of the Kummer image in the ordinary image, and both have order $p^{a[K:\mathbb Q_p]}$. This agrees with [Nekovář, Lemma 9.6.7.3(i) and its proof](https://www.numdam.org/item/AST_2006__310__R1_0.pdf#page=299). The direct finite-level calculation is important here.

**Minimal complexes and traces.** Cochains with finite free coefficients are filtered unions of finite free function modules. Over the finite local rings used here flat modules are free. The lifted residual decomposition splits off an acyclic contractible summand degreewise, with nilpotence of the maximal ideal handling infinite rank. A bounded finite free replacement then permits nonflat base changes of the homotopies. The trace to $B[-3]$ is fixed on the top cokernel by the class of invariant one at $p$. This works because the bounded model ends in degree three. It does not require the new coefficient ring to be self-injective.

**Signs and forgetting places.** For (2.3) the extra term in the product rule vanishes by isotropy. In the skew-symmetry check, the original local expression minus the expression with $a,b$ interchanged as on p. 7 is $(-1)^{i-1}d(h\cup h')$. The cup homotopy then gives the restriction of the global homotopy modulo local coboundaries. Thus the skew projection retains the perfect residual pairing. I compared the duality and change-of-set claims with [Nekovář, Theorem 6.3.4, Corollary 6.6.3, §§6.7.6–8 and Proposition 7.8.8(i)](https://numdam.org/item/AST_2006__310__R1_0.pdf#page=195). In (2.5) the two local complexes for $W$ are acyclic, while the scalar complexes need not be. The kernel of scalar omission is the shifted unramified complex and has zero $H^3,H^4$. The generator at $p$ therefore identifies the traces. Projection to the fibre with only the quotient at $p$ gives the required transitivity.

**Markings and compatibility.** With inverse twist, restriction followed by the identity coefficient gives $c_{g^{-1}}=g c_1$ in cohomology. The coefficient-of-identity trace therefore pairs the desired action with its contragredient. Congruence normalizes the alternating augmentation using its elementary divisors at each precision. The diagonal subsequence argument needs only finitely many homotopy classes between bounded finite models at each fixed stage. These classes, and the literal projected matrices, can be stabilized. For (2.6), multiplication by $\varepsilon$ identifies the subcomplex of multiples with the reduction, and a comparison over the dual numbers induces the same reduced map on the two ends. The conjugate-linearity sign is essential. It gives the plus in $(T_{ih}+T_{hi}^*)/2$.

### 3.2 The arithmetic step, pp. 9–13, Lemmas 3.1 and 3.2

This is where I would concentrate an additional specialist review. Successive Frobenius choices would be circular if the old cochains needed information from the new prime. They can indeed be fixed first.

1. Over the truncated old ring the differential is zero, or $D$ in the adjusted bases. At a precision where two specified vectors are cycles, their representatives can be made positive at $p$ by a global coboundary. The local cup classes vanish. The kernel of global-to-local $H^2$ for the scalar Tate twist is dual to constant-valued characters unramified outside $S$ and locally trivial on $S$. Over $\mathbb Q$ these are zero. The ring in the calculation is free over the relevant scalar quotient. This justifies (3.3).
2. Writing $x_i=du_i$ locally gives $c_{hi}^*-c_{ih}=d[u_i,u_h]$. Thus the valuation matrices are Hermitian, and global Kummer cocycles of the old primes correct their valuations separately, including the one at $p$. The character of the new prime is unramified at the old primes. Unit Kummer classes pair trivially with that character there.
3. The inverse infinitesimal twist gives global differential variation $-\chi_q\cup x_i$. The fibre sign turns the local homotopy variation into $+\chi_q\cup u_{iv}$. Subtracting the compact-support differential with first entry $\chi_q\cup b_{ih}$ gives (3.5) with the indicated minus. At $q$, Frobenius minus one is a unit on the old module. The corrected local cocycle is unramified. As $q\equiv1\bmod p^n$, its Frobenius value and the tame character of units yield a perfect cyclic pairing at precision $b\le n$. A marking varies one common unit. Entrywise freedom comes from commutators.
4. The image of the joint restriction to $U_0$ is additive. Inertia at each old prime acts by $1-t_\ell$ alone, so the image is a submodule over the truncated ring. In the action quotient the kernel over the residual image is a $p$-group. Raising a lift of $-I$ to a large $p$-power gives an involution which is $-I$ on the old Tate coefficients and trivial on the other coordinates. It is central there. Sah's argument kills inflated $H^1$, and independence modulo the maximal ideal and Nakayama give joint surjectivity. This does not require semisimplicity of the entire group algebra. The target modulo the maximal ideal is a direct sum of copies of one simple representation with scalar endomorphisms.
5. The commutator shift is $-[X_i,Y_h]-[X_h,Y_i]^*$. On the diagonal it ranges over all fixed elements since division by two is allowed. For conjugation put $\sigma'=\tau\sigma\tau^{-1}$ and $v_i=x_i(\tau)$. Comparing $b_{ih}(\sigma'\tau)$ and $b_{ih}(\tau\sigma)$ gives
   $$
   b_{ih}(\sigma')-\tau b_{ih}(\sigma)
   =[x_i(\sigma'),L_{\sigma'}v_h]-[v_i,L_\tau x_h(\sigma)].
   $$
   Substitution of $u'_i=L_\tau u_i-v_i$ cancels these terms in $Z$. This verifies that the ambiguity is one cyclotomic scalar and can be absorbed by the new marking.
6. In Lemma 3.2 the joint map has target $\bigoplus W_i$, with differing precisions. Reducing the two cocycles to $m_{ih}$ uses the power map on the Weil pairing. The local invariant identification reduces by the same map. One can lift two chosen coordinates from their common precision and set the other coordinates to zero. Products of the resulting commutators control all pairs in a single quotient. The remaining Hermitian error has entries in $p^{\min(c_i,c_h)}R$. Assign each pair to a row with smaller precision and split the diagonal. The resulting $Y$ satisfies $Y=DC$ because the nonzero rows of $D$ are scaled signed coordinate vectors and its zero rows require zero error there. Then $Y+Y^\dagger=DC-C^\dagger D$. This proves the asserted correction without assuming that the old cohomology is free.

I found no need for higher image surjectivity on $E[p^b]$ in this proof. The argument needs the residual hypothesis, the central involution just described, and inertia at the old good primes.

### 3.3 From prescriptions to the intrinsic law, pp. 13–15

**Fourier estimate.** The group-ring relations do not justify treating different powers of one augmentation generator as independent variables. The manuscript avoids that mistake. For a character of last nontrivial depth $j$, $p^n I^j\subset I^{j+1}$ and the involution acts on the graded quotient by $(-1)^j$. Odd skew projection therefore detects some product as in (4.1). For each group basis element the row difference has linear term $\sum e_{ik}([x^0_{ik}-x^1_{ik}]-1)$. Multiplying $j$ row differences puts every error into $I^{j+1}$. One index from each row gives exactly the square-free mixed coefficient. This verifies (4.2) even at $j\ge p$, including the disappearance of the fixed outside factors and both multipliers congruent to one.

The independent uniform basis change is important when $D\ne0$. Conditional on $f$, replacing the source matrix by its chosen congruence multiplies the random change of basis by a fixed element. The resulting distribution is unchanged. One may then work with the new source matrix, fixing the new uniform multiplier and outside images. Picking the array after seeing the images would invalidate the estimate, and the paper explicitly avoids doing so. Repeated Cauchy–Schwarz gives the usual box bound. Differences of two independent nonzero elements have full support because $|G|\ge3$. Each column phase therefore takes both the value one and a different value with positive probability. This proves the strict contraction needed for each fixed Fourier test.

**Counting.** The weights in §4.2 count homomorphisms nonzero on every inertia factor, prior to imposing surjectivity. They have bounded prime weights and vanish on higher powers, so the [nonnegative form of Wirsing's theorem, (a1)–(a2)](https://encyclopediaofmath.org/wiki/Wirsing_theorems) applies by Chebotarev and partial summation. Omitting a fixed list of Euler factors gives the stated independent Bernoulli probabilities. In the limiting product process every fixed successful prefix has infinitely many available continuations almost surely. There are countably many finite prefix choices at the given precision. Restricting to finitely many primes first, then increasing this finite set, transfers the existence statement. The proof needs neither Chebotarev uniform in the prefix nor independence of a growing list at finite conductor. Many factors admit all nonzero images in $G$, making nonsurjectivity negligible by the finite maximal-subgroup bound.

**Additional check on thinness.** The restriction cost can be quantified without changing the proof. For odd $p$, the commutator subgroup of $\mathrm{GL}_2(\mathbb F_p)$ is $\mathrm{SL}_2(\mathbb F_p)$, as seen by conjugating elementary shears by diagonal matrices. Consequently $\mathbb Q(E[p])$ intersects $\mathbb Q(\mu_{p^n})$ in $\mathbb Q(\mu_p)$. Among primes $1\bmod p^j$, the residual action is distributed in $\mathrm{SL}_2(\mathbb F_p)$. Exactly $p^2$ of its $p(p^2-1)$ elements have trace two, by writing the diagonal as $1+a,1-a$ and counting $bc=-a^2$. Writing $c(G)$ as in §6, the two prime means are
$$
\tau_{\mathrm{tame}}
=\sum_{j=1}^{n}\frac{|G[p^j]|-|G[p^{j-1}]|}{\varphi(p^j)}
=c(G),\qquad
\tau_{\mathrm{restricted}}=\left(1-\frac{p}{p^2-1}\right)c(G).
$$
Thus the relative number up to conductor $X$ is $(\log X)^{-pc(G)/(p^2-1)+o(1)}$. In the cubic example this costs $(\log X)^{-3/8+o(1)}$. This is my deduction from the counting argument. It is independent of the order distribution within the restricted family.

**Integral passage.** Perturbation by $z([g]-[-g])$ times the identity gives a nonzero determinant polynomial at each nontrivial character, since its order is odd. Rational invertibility there implies the image contains $p^c I_G^{\oplus d}$ for some $c$. The perturbed image in §4.3 is a submodule of the old image and equals it modulo $p$ times the old image. Nakayama then gives equality, also after projection. The finite-cylinder argument indeed upgrades convergence to total variation for the whole tuple. This is stronger than separate convergence of each reduction. The Kummer sequence gives unchanged rank. When the base $p$-primary group is finite, it also identifies the torsion in the dual at every subfield with the dual of the finite Tate–Shafarevich group at $p$.

## 4. Applications and independent tests

### 4.1 Cyclic extensions, pp. 15–18

The augmentation ideal evaluates bijectively onto $\pi\mathcal O$ because the kernel on the whole ring is generated by the norm, of nonzero augmentation. For $D=0$, the image from the whole domain evaluates to $\pi H\mathcal O^r$. On the augmentation ideal domain there is an extra factor of $\pi$. This distinction explains both (5.1) and the $d$ term in (5.3). With general $D$, the augmentation of $\ker M$ is $p\ker D$ on the full-measure locus, accounting for $-\rho$. Since $p\mid D$ and $\pi^*=-\pi$, the fixed translation $\pi^{-1}D$ is integral Hermitian.

After eliminating a nonsingular block, the remaining block is Haar in the divisible lattice of the relevant symmetry. Dividing by $\pi$ switches the two symmetry types. This gives the nullity process of Proposition 5.1 and the even multiplicity of odd lengths. The two determinant recursions and the Durfee square argument in (5.5) agree with (5.4). In (5.2) the lattice rank is $r^2(p-1)/2$. For $r=p=3$ the nonsingular mass is $(1-1/3)(1-1/27)=52/81$. The divergence assertion correctly uses truncated expectations. Total variation alone would not justify interchanging an unbounded first moment and the limit.

I also counted determinant residues directly at $p=3$, where $\pi^2=-3$. In size two the determinant is $ad-b^2-3c^2$ for off-diagonal $b+c\pi$. With $a,b,d$ modulo 27 and $c$ modulo 9, the probabilities of divisibility by $3,9,27$ were respectively $1/3,1/9,1/27$. In size three I used all $9^6 3^3$ equally weighted effective coefficient choices for the determinant modulo 9. Its three diagonal and three real off-diagonal coefficients run modulo 9, the three $\pi$ coefficients modulo 3. The determinant is fixed by conjugation, so the latter enter in pairs with a factor of 3. I obtained $29/81$ and $263/2187$ for divisibility by 3 and 9, agreeing with (5.3).

### 4.2 The exponent, pp. 18–19

A primitive character of order $p^j$ yields a nonzero direction modulo $p$ after dividing by $\zeta_{p^j}-1$. Each rational orbit contributes exactly $r$ to the determinant valuation on the augmentation ideal. The passage from $MI^{\oplus r}$ to $MR^r$ subtracts $kr$ because the kernel consists of norm vectors. To check injectivity of the sum-of-lifts map on cokernels, suppose $Mv$ is $H$-invariant. Then $([h]-1)v$ belongs both to the augmentation ideal and the kernel, hence is zero. This proves the norm assertion without assuming integral splittings of the character decomposition.

For an elementary abelian group the two $H^1$ groups in the proof give the lower bound $p^{s-1}$, and summing hyperplane norms gives the same upper bound. In (6.3) the sole potential denominator has order $p$. The fibre of multiplication by $p$ over a liftable generator of an order-$p$ subgroup has size $p^s$, with $p$ such elements in each cyclic child. Thus its coefficient is integral for $s\ge2$. The argument compares the image of $p^{k-2}$ with a nonzero group of exponent $p$, which proves exactness.

For an independent check, I used the regular permutation matrices $S,T$ of the two generators and the presentation
$$
(S-S^{-1})\otimes I_2+(T-T^{-1})\otimes
\begin{pmatrix}0&1\\1&d_0\end{pmatrix}
$$
with $d_0=1$ for $p=3$ and $d_0=2$ for $p=5$. In both cases $x^2-d_0x-1$ is irreducible modulo $p$. I repeated each calculation after adding $(S-S^{-1})(T-T^{-1})$ tensored with the standard alternating matrix. Successive unit elimination modulo $|G|$, followed by division of the residual block by $p$, gave the same results for both choices.

| Group | Torsion in the test cokernel | $\log_p$ order | Exponent |
|---|---|---:|---:|
| $C_3\times C_3$ | $(\mathbb Z/3)^4$ | 4 | 3 |
| $C_9\times C_3$ | $(\mathbb Z/9)^4$ | 8 | 9 |
| $C_9\times C_9$ | $(\mathbb Z/3)^{12}\oplus(\mathbb Z/27)^4$ | 24 | 27 |
| $C_{27}\times C_3$ | $(\mathbb Z/27)^4$ | 12 | 27 |
| $C_{25}\times C_5$ | $(\mathbb Z/25)^8$ | 16 | 25 |

### 4.3 Three directions, pp. 19–21

The power series elimination is legitimate. Modulo $(Y,Z)$ the lifted matrix is $X$ times a unit matrix in the sense of an invertible matrix over the power series ring. The map from the direct sum of the domain and the constant vectors to the range, given by the presentation plus the constants, is bijective on each associated graded piece for the finite $(Y,Z)$ filtration. This proves freeness before quotienting by $X^3$. The column convention gives $\sum W^iP_i=0$ with the factors in that order. In the commuting case, the only surviving term in $W^3$ has degree four. Formula (7.1) follows, and switching the evaluation from $-L_i$ to $-L_h$ changes the product by a multiple of $(L_i-L_h)^3=0$. The socle multiplication pairing gives three independent alternating output coordinates after scalar extension. Rank descends, so the image has 27 elements, of which 26 have matrix rank two.

I made a third check independent of both supplied enumerators. Evaluation at $v=(1,1,1)^t$ is an isomorphism on an admissible plane. I parameterized triples by requiring $Bv=e_1,Cv=e_2,D'v=e_3$. The nine off-diagonal entries determine the diagonal entries by row sums. Testing the thirteen projective directions among these $3^9$ possibilities gave **288 planes**.

I then worked in the regular group basis, using $81$ by $81$ matrices over $\mathbb Z/27$ and $X_i=14(S_i-S_i^{-1})$, where $S_i$ shifts coordinate $i$. The three coordinates of $\mathbb F_3^3$ index the regular representation and $14=1/2\bmod27$. The table lists Smith pivot counts at valuations $0,1,2$, followed by the dimension still zero modulo 27. There are three forced free summands.

| Test | Counts $(0,1,2,\ge3)$ | Number |
|---|---|---:|
| Linear only, first type | $(54,18,6,3)$ | 144 |
| Linear only, second type | $(60,6,12,3)$ | 144 |
| First type plus one elementary alternating quadratic | $(56,14,8,3)$ | 2,592 |
| Second type plus one elementary alternating quadratic | $(60,6,12,3)$ | 2,592 |

Each quadratic test used one of six quadratic monomials and one of three elementary alternating matrices. One additional randomly chosen skew-Hermitian higher-degree perturbation per plane, with zero quadratic term, preserved the linear-only result. These tests are finite checks. The argument in (7.1) and the supplied graded enumeration handle all linear combinations.

For a concrete witness one may take
$$
B=\begin{pmatrix}0&0&1\\0&2&1\\1&1&1\end{pmatrix},\quad
C=\begin{pmatrix}2&0&1\\0&2&2\\1&2&0\end{pmatrix},\quad
D'=\begin{pmatrix}0&1&2\\1&1&1\\2&1&1\end{pmatrix}.
$$
The linear presentation has the first Smith counts in the table. Adding $Z^2(E_{12}-E_{21})$ gives the third line. These are model matrices with identical first derivatives. Their realization by actual fields depends on Theorem 1.1. Weighting the planes by the number of ordered bases gives $13312/1594323$ for the conditioning event, and conditional probabilities $1/54,13/27,1/2$, as printed.

### 4.4 The explicit curve, pp. 22–23

The invariants, nonsplit multiplicative reduction, small Frobenius polynomials and independence calculation agree with the supplied script. At $N=18097$, the Tate parameter has valuation one. The nonsplit quadratic twist is unramified there. Tame inertia gives the full unipotent parameter over $\mathbb Z_3$. Irreducibility modulo three gives a conjugate with different residual fixed line. The two primitive fixed lines form an integral basis in which the two unipotent subgroups generate $\mathrm{SL}_2(\mathbb Z_3)$. This stronger image check is needed for the curve certificate.

[Mazur, Theorem 4](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf#page=3) and the small-prime tests exclude rational prime cyclic isogenies. Any non-isomorphic rationally isogenous optimal curve would give such an isogeny after removing full multiplication factors. [Česnavičius, Theorem 1.2](https://arxiv.org/pdf/1703.02951#page=2) gives the required Manin constant. The root number and two cusps at prime level justify the period argument. I checked the Fricke substitution and the outward-rounding and tail estimates in the supplied calculation.

Independently, I recomputed the coefficients by point counts and a prime-power sieve through 15,300, then evaluated the Fricke series at reciprocal relative heights $1.07$ and $1/1.07$. The primitive real period from the arithmetic-geometric mean was about $1.85405383695234$. The nine normalized values were within $4\cdot10^{-12}$ of the listed integers. This floating-point check supplements the supplied interval proof. For the listed integer polynomial $f(U)=\sum_j J(4^j/27)U^j$ I also obtained the exact resultant
$$
\operatorname{Res}(f,U^6+U^3+1)=27.
$$
The ninth cyclotomic extension at 3 is totally ramified with residue degree one, so this independently verifies $v_{\zeta_9-1}(f(\zeta_9))=3$.

I checked the delicate direction and integrality of the Iwasawa input. In the [linked Skinner–Urban manuscript](https://www.math.columbia.edu/~urban/eurp/MC.pdf), the standing prime is odd. The relevant places are §3.3.6 and Theorem 3.3.7, Proposition 3.3.19 and Corollary 3.3.20(iii), Theorem 3.5.6, and §3.6.7. One should explicitly take the ordinary stabilization with underlying newform level $N_f=18097$ and unit root at 3. The lattice after the determinant twist is the Tate module, and the ordinary characters are distinct mod 3. The imprimitive Euler factor is a unit. Residual irreducibility identifies the period normalizations up to a unit. The integral Kato divisibility gives $(\mathcal L_E^\Sigma)\subseteq\operatorname{char}X^\Sigma$, and the no-finite-submodule result gives the Fitting equality. [Kato's original Theorem 17.4(1),(3), §17.5 and condition (12.5.2)](https://www.numdam.org/article/AST_2004__295__117_0.pdf) permit $p=3$. The cyclotomic-kernel image condition follows here from the cyclotomic determinant and full special linear image. The Columbia manuscript's reference to “17.14” preceding Theorem 3.5.6 appears to be a cross-reference error. The present draft cites the correct Skinner–Urban statement.

Absence of residual global torsion over the cyclotomic pro-3 extension ensures injectivity of restriction, including passage from $E[3]$ to $E[3^\infty]$. The ordinary condition is satisfied at 3 and the other problematic prime is relaxed. Thus $X^\Sigma/(3,T)$ has dimension at least $d$. Its zeroth Fitting ideal lies in $(3,T)^d$, and specialization sends this ideal into $(\zeta_9-1)^d$. The direction of the inclusion gives $d\le3$. Combined with the three independent points, this proves rank three and vanishing of the 3-primary base group using established inputs. The full two-sided main conjecture is unnecessary.

## 5. Verification record and requested revisions

I read the entire PDF and TeX text, inspected the five Python scripts and ran them with assertions enabled. All passed.

| Supplied check | What I reproduced |
|---|---|
| pairing.py | The local sign check on 324 ordered pairs for each of four entries and all 34 stated correction generators |
| orders.py | 1,200 rational recurrence tests across five primes and sizes 1 through 24 |
| nets.py | 33,880 planes, with 33,592 failing and 144 of each admissible type |
| graded.py | Both graded rank profiles and, for every one of the 144 relevant planes, one zero output and 26 rank-two outputs |
| verify18097.py | Curve invariants, reduction rows, nine cusp integers and the six reported residue coefficients |

The extra modular, determinant and group-ring calculations described above were performed separately. I did not compute a global Selmer group over an actual nontrivial extension in this family, carry out a second independent 3-descent over $\mathbb Q$, or formally verify the global cochain constructions. The finite checks cannot test Chebotarev equidistribution or the existence of compatible arithmetic presentations. My confidence is highest in the finite algebra and conditional consequences. The greatest residual risk is whether all duality and base-change identifications used together in §§2–3 are compatible. I have explained why I believe they are.

### Changes I would request before acceptance

1. **Make the arithmetic comparison easier to audit.** On pp. 8–12 give a single commutative diagram showing the comparison of the deforming short exact sequence, its old specialization after forgetting $q$, and reduction to the pairwise precision. State explicitly which maps commute on cochains and which only up to homotopy. Include the short conjugation identity above and the compatibility of the three local identifications under reduction. These details would reduce the main burden on the reader.
2. **Clarify the claims on pp. 3, 16 and 19.** The fully explicit cyclic elementary-divisor process assumes zero base $p$-torsion in $\operatorname{Sha}$. For general $D$, §5.1 gives the order law and Theorem 1.1 gives the module model. The phrase “full cyclic distribution” could obscure this distinction. Restrict “first failure of uniqueness” to the elementary abelian sequence under (6.1). With singular first derivative one already gets nonuniqueness in degree $p$, for example the distinct positive-mass cases $H=pH_0$ and $H=p^2H_0$ with $H_0$ unimodular and $D=0$. Keep the distinction between abstract proper-subfield groups and marked modules or diagrams of maps.
3. **Document the curve input and precedents.** Name the ordinary stabilization, include the direct Kato reference, and add the antecedents on integral Galois structure and local Hermitian matrix laws discussed above. A short expansion of the Gauss-sum cancellation would make the normalization independently checkable. Preserve the existing qualification about the zero-density family.
4. **Check the source archive.** In the review copy the main TeX file refers to twelve inputs in a subdirectory named “sha”, while all twelve files are adjacent to the main file. Check the directory structure in the submission archive. The issue may be specific to how this review copy was assembled. The PDF is complete.

### Editorial judgment

If the arithmetic argument survives independent specialist scrutiny, this is a substantial result at the level of **Compositio Mathematica** or **Algebra & Number Theory**, with a credible case for a broader journal such as **Duke Mathematical Journal** or **JEMS**. The strongest case is the unconditional passage from one auxiliary prime to a complete integral law in every fixed abelian $p$-group, coupled with unbounded exponent in fixed degree. The restricted family still contains a meaningful distribution problem at every precision. Its zero density, the absence of uniformity in the exponent, and the dependence on a very recent one-prime idea temper the case for the very highest generalist venues. I would seek revision and another expert opinion on Lemmas 2.1–3.2 before a final acceptance decision.


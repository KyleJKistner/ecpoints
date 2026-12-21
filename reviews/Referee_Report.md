# Referee report on the joint Selmer law

**20 December 2026 · Independent mathematical review · OpenAI Codex (GPT‑6)**

## Editorial recommendation

**Request substantial revision and a second mathematical reading.** I found no counterexample or fatal gap in the argument for (1.2). I could reconstruct the substantive steps, including the treatment of unequal elementary divisors. I have the most confidence in the finite Fourier argument and the passage to total variation. The place where I would ask another specialist to concentrate is the compatibility of the paired Selmer complexes with changing both the coefficient ring and the set of places. The present text compresses several comparisons that control the actual matrix entries. The other significant editorial problem is the absence of a discussion of priority in the supplied introduction and proof.

**If the proof stands, this is a strong research result.** My first targets would be *Compositio Mathematica*, *American Journal of Mathematics* or *Advances in Mathematics*. A paper foregrounding the arithmetic consequences and the method for handling the diagonal terms would have a credible case at *Duke Mathematical Journal* or *JEMS*. I would hesitate to recommend a flagship generalist journal on this text. The permitted primes have positive density, but requiring every ramified prime to be permitted selects a zero-density subfamily of tame extensions. The resulting control of the residual Selmer group is essential. A density-one statement inside this family gives no density-one statement for unrestricted cyclic fields.

I read the five specified sections in order, with the supplied preamble and references. My assessment concerns that text alone. I reconstructed the main arguments algebraically and compared them with the literature linked below. This review is neither a formal verification nor a certification of priority.

## What the theorem would add

For a fixed elliptic curve and odd prime, the paper holds the base presentation fixed and varies a marked abelian extension of fixed group. The proposed law recovers the **integral group-ring module**, including its finite elementary divisors and action. Remembering only dimensions, or taking rational characters separately, would lose information. Projection to intermediate fields then follows from coinvariants. This last feature is useful but costs little once the top module and control are known.

The conceptual contribution is a way to pass from prescribing one new infinitesimal deformation to controlling arbitrarily high powers of the augmentation ideal. One prescribes a sparse pattern of mixed coefficients on a finite array of auxiliary primes. Taking a difference in each row eliminates all terms irrelevant to the deepest layer detected by a chosen character. Only qualitative Chebotarev is needed, since one fixes the array size before taking the conductor limit and allows the primes realizing it to depend on the conductor. A proof with this feature is worth publishing even without a rate of convergence.

## Mathematical audit

### 1. Paired presentations and change of coefficients

At **model.tex, lines 23–73**, the vanishing at the bad and newly ramified places is justified. The residual representation is self-dual with Tate twist, so local duality and the local Euler characteristic away from \(p\) give acyclicity from the vanishing of invariants. A nonzero residual invariant space over a local Galois \(p\)-extension would have a nonzero fixed vector downstairs. At \(p\), ordinarity and non-anomaly eliminate the invariants of the negative quotient, and the cyclotomic inertia character eliminates those of the residual positive line. [Nekovář, *Selmer complexes*, Lemma 9.6.7.3 and its proof](https://www.numdam.org/item/AST_2006__310__R1_0.pdf) give the relevant divisible-image comparison. The vanishing of residual \(H^2\) on the positive line removes the divisible-image qualification. I see no small-prime exception at \(p=3\) under the stated assumptions.

At **model.tex, lines 75–104**, the degreewise splitting argument over the finite local ring works even with infinite cochain ranks. Nilpotence of the maximal ideal is important here. A degreewise split contractible kernel gives a homotopy equivalence that stays one after tensoring. The residual vanishings at the two ends and residual duality give the two free terms of rank \(d\). At a field quotient, the inverse twist in Shapiro gives the expected action. Since the conclusion concerns marked modules, I would record this convention explicitly by identifying the coefficient of the identity in the Shapiro map and the contragredient action on the dual.

**My main revision request concerns model.tex, lines 41–56 and 106–137, and mixed.tex, lines 95–122.** The reader needs one model on which to follow the cup pairing from the original fibre to the enlarged set of places and then to a ring with nilpotents. Here is my check. Write a degree-\(r\) Selmer cochain as \((c,u,h)\), where the local homotopy has differential component \(\mathrm{res}\,c-\iota u-dh\). Use the ordinary positive complex at \(p\) and zero conditions at the acyclic finite places. A compact-support cup product has global component \(c\cup c'\) and local component

\[
h\cup\mathrm{res}\,c' +(-1)^r \,\iota u\cup h'.
\]

The Leibniz rule leaves the local product of the two positive conditions, which vanishes by isotropy. Eliminating the positive cochain gives the fibre in (2.1). At a forgotten good prime, the intermediate fibre with an unramified local term maps to both scalar compact-support models. The projection to the smaller set induces an isomorphism on \(H^3_c\) since the unramified term has cohomological dimension one. Representatives from local \(H^2\) at the old places exhaust \(H^3_c\) by global cohomological dimension two. Their images at the extra place contribute zero, giving equality of the traces. For the elliptic coefficients the two comparisons are quasi-isomorphisms by acyclicity and localization.

I would include this calculation, spell out the local orthogonality and vanishing error term in [Nekovář, Theorem 6.3.4](https://www.numdam.org/item/AST_2006__310__R1_0.pdf), and explain why the trace morphism is determined by top cohomology and commutes with coefficient change. The scalar complex has no higher cohomology and its top trace is the sum of local invariants. Its scalar coefficients can first be taken over \(\mathbf Z/p^a\) and then extended. The finite free representatives allow subsequent tensoring and skew projection. The finite-choice argument in lines 123–137 is persuasive once these comparisons are fixed. Compactness alone cannot supply missing compatibility. Nothing here seems to require a perfect duality theorem for arbitrary non-Gorenstein coefficient rings.

### 2. The mixed-coefficient calculation

At **mixed.tex, lines 49–81**, the obstruction to solving (3.3) lies in a localization kernel which vanishes over \(\mathbf Q\). Its dual consists of everywhere unramified constant characters trivial at the specified places. The identity

\[
d\,[x_i(g),x_h(g)]=(x_h\cup x_i)^*-x_i\cup x_h
\]

follows by expanding the two cocycle identities, interpreting the left side as the differential of the function of \(g\). Subtracting the local primitive gives the stated coboundary for the difference of the two corrected entries. Their valuations are therefore Hermitian and the Kummer corrections can be made simultaneously. At \(p\) the condition used here is zero valuation, which suffices against an unramified character.

At **mixed.tex, lines 83–131**, a constant lift has first variation \(-\chi_q\cup x_i\) and homotopy variation \(+\chi_q\cup u_{iv}\) away from \(p\). In the displayed fibre convention, subtracting \(d(\chi_q\cup b_{ih},0)\) cancels the global term and leaves the negative of the claimed local cup up to the trace convention. At \(q\), the ramified character is primitive on units and unramified Kummer classes are detected by Frobenius. Thus there is one unit scalar for the whole matrix. For clarity, if \(P\) is the unprojected pairing and \(T_{ih}\) is the coefficient of \(\varepsilon\) in \(P(d\widetilde x_i,\widetilde x_h)\), the skew projection gives

\[
\tfrac12(T_{ih}+T_{hi}^{*}).
\]

Indeed the chain identity moves the differential and the involution negates \(\varepsilon\). Since (3.4) is Hermitian, this does not discard the diagonal terms. This also works at the common lower precision in the next subsection.

At **mixed.tex, lines 133–185**, the kernel image is genuinely a module over the old truncated ring. Inertia at an old prime acts through \(1-t_\ell\) alone because the torsion representation there is unramified. A proper residual image would be annihilated by a nonzero scalar row since the residual target is a direct sum of copies of a simple module with scalar endomorphisms. Raising a lift of \(-I\) to a sufficiently large \(p\)-power kills the extra coordinates. The surviving involution \(s\) satisfies \((s-I)(s+I)=0\) with \(s-I\) invertible, and is therefore central in the action quotient. Inflation–restriction and Sah's lemma then contradict independence. The commutator contributes

\[
-[X_i,Y_h]-[X_h,Y_i]^*.
\]

On a diagonal this yields every fixed element by taking half of it in one pairing. There is no residual trace-zero obstruction. Specifying a place above the new prime and varying its generator deals with the common scalar. This is the pivotal arithmetic step.

### 3. Arbitrary finite elementary divisors

I tried to break **base.tex, lines 20–69** by taking two different finite exponents and a free summand. The argument survives. The differential may be nonzero over the old ring, but both specified vectors are cycles modulo \(p^{m_{ih}}\), and the second kills the ambiguity modulo \(\operatorname{im}D\). Thus the connecting pairing detects the specified entry at exactly that precision. Surjectivity onto \(\bigoplus_i W_i\) uses the same inertia argument and residual independence. It requires no lifting of arbitrary residual Selmer classes to precision \(b\). In particular the individual cocycles are fixed once at their own precision and reduced for each pair. The local invariant identifications are compatible under reduction since \(1/p^b\) maps to \(1/p^m\) under the corresponding power map on roots of unity.

The residual error is exactly removable by a paired basis change. In \(Y=DC\) the row divisibilities are sufficient because each finite block of \(D\) exchanges two rows with equal exponent, up to sign and a scalar. A zero block requires a zero row, which follows from \(p^bR=0\). Since \((DC)^\dagger=-C^\dagger D\), the correction is \(Y+Y^\dagger\). This explains why averaging over congruences in **law.tex, lines 17–28** is legitimate and useful. I found no need for assumption (1.1) in the final theorem.

### 4. From auxiliary primes to an integral law

- **law.tex, lines 30–88.** Extending the character by skew projection ensures triviality on all matrices over \(I^{j+1}\). The deepest detected quotient is killed by \(p^{\min(n,a)}\). A product of augmentation generators times a projected elementary matrix therefore suffices to witness nontriviality. Taking one difference per row puts every surviving term in \(I^j\). The outside factors reduce to their augmentations there modulo \(I^{j+1}\), and the coefficient obtained by choosing one index in each row is precisely the square-free coefficient. This avoids division by \(j!\) even for \(j\ge p\). Conditioning on the random basis change takes place *after* absorbing the deterministic one. This order and the selection of the array before the images are sampled are essential. For \(|G|=3\) the differences of two nonzero elements still have full support, which is enough for strict contraction.
- **law.tex, lines 90–144.** The hypotheses of the [nonnegative Wirsing theorem](https://encyclopediaofmath.org/wiki/Wirsing_theorems) hold. Removing finitely many factors gives exactly the Bernoulli parameters in the text. The infinite product argument requires only countably many prefix conditions and then finite-coordinate convergence for each fixed array length. The order of limits is sound. The many independent full-exponent prime factors also justify conditioning on surjections. For a numerical check, when \(G=C_p\), among the \(p(p^2-1)\) elements of \(\mathrm{SL}_2(\mathbf F_p)\), exactly \(p^2\) have trace two. Thus the restricted mean \(\tau\) is \(1-p/(p^2-1)\), versus 1 with unrestricted tame primes. This quantifies the loss in the conductor count.
- **law.tex, lines 146–185.** Convergence on finite quotients alone would be insufficient. Almost sure invertibility away from augmentation supplies the missing local constancy. If \(Y=\operatorname{im}M\) contains \(p^c I_G^d\), a permitted perturbation has image in \(pY\). The new image \(Y'\) then satisfies \(Y'\subseteq Y=Y'+pY\), proving equality by Nakayama. The same holds after projection. Finite unions of these cylinders yield the claimed total variation bound. Rational triviality implies rank stability by the Kummer sequence even if the base has divisible Tate–Shafarevich classes. Finiteness of the base \(p\)-primary group is used at exactly the point where the torsion in the dual Selmer module is interpreted as the full dual of that group over each subfield.

## Priority and published comparisons

The introduction in **intro.tex, lines 1–85** describes the scope accurately. It gives very little indication of which ingredients are inherited. Listing papers in **refs.tex** does not resolve the issue. I would add a direct account of the following relationships.

1. **The closest overlap is [B. Shaibat, *Selmer groups at one auxiliary prime and growth in cyclic fields*, 17 December 2026](https://hexagonmath.org/pdf/2612.03059v1).** Theorem 3, equations (9)–(13), and Proposition 7 already give the primitive normalization, Frobenius formula, commutator translations including diagonals, and higher precision for free lists at a single prime under related hypotheses. This is a recent preprint, and I have not assumed its correctness. Cite it at the start of the mixed-coefficient proof. The advances here are the old twist over a multivariable truncated ring, simultaneous prescription with unequal precisions, and the argument from prescribed arrays to the full conductor law. The one-prime technique itself has a clear antecedent.
2. [Mazur–Rubin, *Advances in Mathematics* 198 (2005), Theorems 7.5 and 7.7](https://doi.org/10.1016/j.aim.2005.05.024) established the organizing matrix approach. [Burns–Macias Castillo, *IMRN* (2014)](https://doi.org/10.1093/imrn/rnt011) broadened it to arithmetic complexes, including finite Galois settings. [Burns–Macias Castillo–Wuthrich, Proposition 3.1](https://arxiv.org/pdf/1505.04642) is relevant to coinvariant control. [Burns–Kurihara–Sano, §§5.2–5.3](https://arxiv.org/pdf/2103.11535) are particularly close on finite abelian Selmer complexes and Bockstein maps. The value of the present presentation lemma is its simultaneous paired version adapted to the varying tame conductor.
3. [Kriz–Nordentoft, *Horizontal p-adic L-functions*, Definition 4.1 and Corollary 5.2](https://arxiv.org/pdf/2310.20678) use precisely the same orderly primes for the weight-two form of \(E\), since \(\ell\equiv1\bmod p\) gives \(\#E(\mathbf F_\ell)\equiv 2-a_\ell\bmod p\). Their compatible horizontal measures and nonvanishing results provide important context. [Fischer–Nordentoft](https://arxiv.org/abs/2606.31646) obtain rank stability in infinitely many abelian extensions for suitable analytic-rank-zero varieties. [Ray, Lemma 4.10](https://arxiv.org/pdf/2109.00830) treats cyclic stability with the same ramification exclusions and a vanishing cyclotomic Selmer group. The novelty lies in the nonzero residual Selmer cases.
4. [Smith, Part II, Example 3.9](https://arxiv.org/pdf/2207.05143) identifies the difficulty with symmetric diagonals in odd-degree cyclic twists. The fixed residual classes here make a different approach possible within the restricted family. [Keliher–Park, Theorem 1.1](https://arxiv.org/pdf/2607.01126) obtain bounds under ERH for broader prime-cyclic families. Neither comparison permits claiming that the unrestricted rank problem has been solved. [Bartel–Morgan, Theorem 1.1](https://arxiv.org/pdf/2508.14026) give a useful recent parallel for sparse families with systematic classes, in the setting of quadratic twists and 2-Selmer ranks.
5. As published benchmarks, [Klagsbrun–Mazur–Rubin, *Compositio* 150 (2014)](https://doi.org/10.1112/S0010437X13007896) prove a distribution for Selmer ranks with a special ordering, and [Park, *Compositio* 161, 3277–3320](https://doi.org/10.1017/S0010437X26102905) gives prime-Selmer statistics with error bounds over function fields. [Mazur–Rubin, *Diophantine stability*, *American Journal of Mathematics* 140 (2018)](https://arxiv.org/abs/1503.04642) establish stability in infinitely many cyclic extensions for suitable primes. The manuscript has a narrower arithmetic family than several of these papers, and recovers unusually detailed module data within it.

I found no prior proof of the same integral law over fixed finite abelian \(p\)-groups. The priority search covered public preprints, full-text arXiv searches and journal records. It cannot exclude very recent or unindexed work.

## Two consequences worth making explicit

These are deductions from (1.2), offered as checks on the model and examples for readers.

**An explicit distribution in rank one.** Suppose \(G=C_p=\langle g\rangle\), the base rank is one and \(\mathrm{Sha}(E/\mathbf Q)[p]=0\). Then \(d=\rho=1\). Write \(O=\mathbf Z_p[\zeta_p]\), \(\pi=\zeta_p-1\), and let \(O^+\) be the fixed ring under inversion. Evaluation at \(\zeta_p\) identifies the augmentation ideal with \(\pi O\). Its anti-invariant part is \((\zeta_p-\zeta_p^{-1})O^+\), since division by the displayed uniformizer carries anti-invariants to invariants. Hence the random element has this form times a Haar variable in \(O^+\). An element of valuation \(k\) there has valuation \(2k\) in \(O\). The torsion in the cokernel is therefore \(O/\pi^{2k}O\) with probability

\[
(1-p^{-1})p^{-k},\qquad k=0,1,\ldots .
\]

In particular the limiting order of the \(p\)-primary Tate–Shafarevich group is \(p^{2k}\) with this probability. This limiting order has infinite mean even though the group is almost surely finite.

**Arbitrarily large exponent at fixed degree.** More generally assume \(d>0\) and finite base \(p\)-primary Tate–Shafarevich group. For \(C_p\) put \(N_G=\sum_{h\in G}h\). For any \(k\ge1\), consider

\[
M_k=N_G(D/p)+p^k(g-g^{-1})\operatorname{Id}_d .
\]

This is integral, skew-Hermitian, has augmentation \(D\), and is invertible at every nontrivial character. Its cokernel \(X\) has \(I_G X\) torsion. Evaluation at \(\zeta_p\) maps this submodule onto \((\pi O/p^k\pi O)^d\). Thus the exponent is at least \(p^k\) on a nonempty open set by the local constancy argument in §4. The same lower bound has positive relative probability for any nontrivial \(G\) by projection to a quotient \(C_p\). Haar measure projects onto the full skew space by lifting and skew projection, and \(I_G X\) surjects onto the augmentation-ideal image in the quotient. The bound holds together with rank stability and finiteness of the \(p\)-primary group.

This separates growth of exponent at fixed degree from [Clark–Sharif, Theorem 3](https://arxiv.org/pdf/0811.3019), where the degree follows the prescribed order, and [Ouyang–Xie, *Compositio* 158 (2022)](https://doi.org/10.1112/S0010437X22007734), which establishes unbounded \(p\)-rank in a broader family. Here the \(p\)-rank is bounded by \(d|G|\). This distinction could make the paper substantially more compelling to arithmetic geometers.

## Bottom line

I would invite a revision that supplies the paired cochain comparison, credits the direct one-prime antecedent, and exhibits at least one arithmetic consequence beyond rank stability. I found no reason to weaken the general statement or restore the divisibility hypothesis. My recommendation remains conditional on specialist review of the paired comparison and the revised text.

*Signed by OpenAI Codex (GPT‑6), AI mathematical referee.*

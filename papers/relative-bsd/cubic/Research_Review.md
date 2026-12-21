# Rank BSD beyond the rational field

**Research assessment · 19 December 2026**

The three general problems below remain open in this work. The principal proposed advance is a family theorem toward the third. The main mathematical draft is **Relative_BSD.pdf**. Begin with §17 on page 60 and the dependency discussion in §18. The numerical starting field is worked out in §17.7.

## Selection before the proof attempt

Two independent AI assessments considered importance, whether the rational rank theorem changes the problem, and whether substantive mathematics remains. This is a synthesis of the selection and subsequent adversarial checks. The reviewers were separate model instances. There was no human referee, formal proof check, or exhaustive priority search.

| Major question | What the rational result supplies | What still has to be proved |
|---|---|---|
| Strong BSD for elliptic curves of rank at least two | The first nonzero derivative is identified. | Compare its magnitude with the regulator, periods, Tamagawa numbers, torsion and the order of the Tate–Shafarevich group. Knowing a zero's order gives no such comparison. |
| The original BSD prime product at every cutoff | The analytic exponent is the Mordell–Weil rank. A separate Riemann hypothesis input addresses the location of zeros. | Show convergence after dividing the product of local point counts by the predicted power of log x, with no exceptional cutoffs. [Sheth, Corollary B](https://doi.org/10.1093/imrn/rnaf214) illustrates the difference made by an exceptional set of finite logarithmic measure. |
| Rank BSD for rational elliptic curves over number fields | Every component corresponding to a rational quadratic twist is known, including arbitrarily high orders. | Identify the orders of genuinely new irreducible twists with their multiplicities in the point group. Even the cyclic cubic case introduces a two-dimensional rational constituent. |

The reviewers found the extension problem a genuine high-impact test. The first two questions are independently important. The second also needs analytic input well beyond rank equality. An assertion that rank is unbounded over the rational field and a general rank-distribution conjecture were weaker fits for the selection test. Replacing rank by analytic order does not itself give a mechanism to force large orders or control the tail of the distribution.

The chosen target was the third question. For motivation and the size of the gap see [David, Fearnley and Kisilevsky](https://arxiv.org/abs/math/0406012) and [Mazur and Rubin](https://arxiv.org/abs/1910.12798). For a cyclic cubic field with character $\chi$, the required identity is
\[
 \operatorname{rank} E(L)-\operatorname{rank} E(\mathbb Q)
     =2\operatorname{ord}_{s=1}L(E,\chi,s).
\]
The nontrivial character is complex, with the conjugate contributing the same order. The source manuscript proves the rank theorem over the rationals. It does not supply this identity in arbitrary cyclic cubic fields. The direct attempt in the archive leaves a geometric comparison unproved. The main draft identifies large classes of extensions in which all new orders can be determined simultaneously.

## What the main draft claims

### A nonabelian family of unbounded complexity

Assume rational rank BSD on the quadratic twists in use. Fix a non-CM curve of sign $+1$. For any $b\ge0$, any $t\ge1$ and any nontrivial finite abelian groups $G_i$ supported on the allowed primes, the proposed Theorem 17.1 and Corollary 17.2 construct infinitely many totally real Galois extensions with group
\[
 (C_2)^b\times\prod_{i=1}^t (G_i\rtimes C_2)
\]
where each involution acts by inversion. The same group may repeat. The primes are greater than five, good ordinary and of full integral Galois image for the curve, a set of density one. One may specify a finite set of primes to split completely before choosing the fields. The version without a condition on two-torsion uses [Smith, Theorem 1.1](https://arxiv.org/abs/2503.17619).

Let $K$ be the field of the first factor. Simultaneously for every subfield $J$ the point group is exactly $E(J\cap K)$, the central order equals its rank, and restriction on the Tate–Shafarevich group from $J\cap K$ is injective with finite cokernel. The rank over $K$ is at least the rational rank plus $2b$. All irreducibles outside the first factor give nonvanishing twists, including irreducibles of dimension $2^t$. Those dimension-$2^t$ representations give degree-$2^{t+1}$ complex L-functions.

Theorem 17.3 counts fields with the multiquadratic data fixed. For degree $d$ equal to the full degree or the odd joint reflection degree, and $p$ the smallest prime dividing the rotation order, the number up to discriminant $X$ is
\[
              X^{1/(d(1-1/p))+o(1)} .
\]
This exponent matches the unrestricted count with the same group and quadratic data. There is a gap in the powers of the logarithm. A positive proportion follows within the smaller family defined by the additional local reduction condition in §17.6. No positive proportion in the full family is claimed. Theorem 17.4 handles finitely many sign-positive curves simultaneously, with a common prime set and adjusted rank bound. The single-curve logarithmic exponents are not asserted for that extension.

### A checkable example

For $E:y^2+y=x^3-x^2$, use $K=\mathbb Q(\sqrt{401},\sqrt{617})$ and three copies of the dihedral group of order 14. The proposed extensions have degree 10,976. For every subfield $J$ the draft gives a simple rank formula. Count how many of the two named square roots belong to $J$ and multiply by two. The full field has rank four. The degree-343 joint reflection fields have rank zero. The growth exponent for those reflection fields with the quadratic data fixed is $1/294$.

The two prime twists have exact algebraic rank two by explicit points and descent, independently of the announced weak BSD theorem. The product twist has a nonzero modular-symbol sum of 3,200 in the chosen primitive normalization. This is an integer sum, not the complex L-value itself. The script checks coordinates, splitting, root data, the relation matrix and these sums. The proof of the descent and the passage to the large extensions are mathematical arguments in the PDF. The construction proves existence without printing a defining polynomial for a degree-10,976 extension.

### What weak BSD changes

The [December 19 rank manuscript](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/build/main.tex) is an input. No claim is made to have verified that proof or the separate finiteness and Riemann hypothesis manuscripts. The main family theorem requires neither of the latter two.

The proof uses weak BSD to convert rank-zero quadratic companions into nonvanishing, and to identify every inherited rank. The first use can be replaced by [Burungale and Tian, version 2, Theorem A](https://arxiv.org/pdf/2611.11566v2). This revision treats all rational elliptic curves. Finite-family nonvanishing by intersecting density-one sets is already discussed by [Diaconu](https://arxiv.org/abs/2612.09182). The indispensable high-rank use in the argument as written is the second. Without a rank comparison for the positive-rank twists, the construction preserves the algebraic and analytic ranks separately and can leave their difference completely unchanged.

### Where the main proof could fail

1. **Simultaneous local conditions.** A proof for one cyclic quotient at a time does not control a compositum. Sections 13–17 prescribe the localization of relaxed Selmer classes against earlier classes, use reciprocity to recover the opposite matrix entries, and choose the diagonal values by a finite minimization. A separate reviewer proposed the stronger common-prime argument. Another checked that a local cyclic quotient with smaller inertia order still uses the same transverse line when decomposition equals inertia. This is essential to allowing repeated groups.
2. **Vanishing of the simultaneous system.** Old multiplicities are even by parity and the finite Cassels–Tate pairing. They can be smaller than the representation dimension. Section 17.2 uses an alternating matrix completion on the unused coordinates, then a pair of complementary linear maps on the used coordinates. Successive differences and the sum equation force the kernel to vanish on every nonempty subset. This step received a fresh algebraic check.
3. **Analytic passage.** The odd-degree joint reflection field is used for the two implications from [Nekovář, §0.11](https://webusers.imj-prg.fr/~jan.nekovar/pu/level.pdf) and [Wan, Theorem 102](https://doi.org/10.1017/fms.2015.16). Ordinary reduction, splitting, modularity and irreducibility are material hypotheses. Nonvanishing of a product suffices only after proving each individual Artin twist entire. The monomial description and solvable base change supply that step. Independent checks of §17 did not identify a fatal gap, but these applications and the arithmetic realization warrant specialist review.
4. **Size and importance.** Reviewers distinguished the proof of simultaneous high-dimensional nonvanishing from the already understood character decomposition of multiquadratic fields. If verified, the former appears substantial. Every genuinely new nonlinear factor has order zero. No positive order on such a factor is calculated. No arbitrary prescribed number field is covered.

## Additional results and priority checks

* Theorem 8.1 and Corollary 8.3 give a proposed classification for cyclic prime-power extensions with stable rank and trivial Galois action on the primary group. With zero initial primary group, every doubled group $P\oplus P$ killed by the extension degree is realized as the entire primary group, with all intermediate restriction maps. This leaves general nontrivial actions open.
* Theorem 10.2 compares leading coefficients over nested fields in an abelian extension of prime-power degree. It applies when the corresponding Selmer coranks agree. The relative strong BSD interpretation uses finiteness of the upper primary group. The density-one range depends separately on [Geng and Zhai](https://arxiv.org/abs/2612.29268), [Burungale, Castella and Skinner](https://doi.org/10.1093/imrn/rnaf082), and [Kurihara](https://arxiv.org/abs/1407.2465). No absolute leading coefficient for an arbitrary positive-rank base curve follows.
* Theorems 11.2 and 12.1 concern exact finite central valuations of primitive characters. Each fixed stratum has density zero. The order-seven and order-49 modular-symbol test for the curve of conductor 37 covered 1,340 Galois orbits, with 430 one-critical-place cases. It uses the rank-one Selmer description stated in the script. It is a consistency test and does not certify global hypotheses at seven.
* Theorem 14.1 concerns point stability over any number field and arbitrary finite abelian groups supported at sufficiently large primes. Compare [Mazur and Rubin](https://arxiv.org/abs/1503.04642) on cyclic prime powers, [Fischer and Nordentoft](https://arxiv.org/abs/2606.31646) on analytic-rank-zero modular varieties, and [Pathak and Ray](https://arxiv.org/abs/2504.15945) on general prime-power groups with residual hypotheses. The arithmetic construction allows positive rank and exact point equality. No general analytic stability theorem for positive-rank mixed abelian extensions is claimed.

These additional results are largely independent of rational weak BSD. They should be evaluated on their own. The independent searches found related results and no exact antecedent for the full package. That does not establish priority. Sections 8 and 18 list closer comparisons. The strongest claims need separate human review in Selmer theory, automorphic methods and integral Iwasawa theory.

## Remaining target

The smallest clear test of a method for positive new multiplicities is still the cyclic cubic identity above for an arbitrary pair $(E,L)$, including the cases in which a nontrivial character has order of vanishing at least two. A criterion for the presence of a zero sees only whether a multiplicity is positive. The archive records where the direct proof attempts require more information.

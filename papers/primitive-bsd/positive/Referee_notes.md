# Adversarial review of Prescribed ranks over fields of prime degree

20 December 2026

## Verdict

Several separate AI reviewers checked the draft, individual arguments and cited results. The assessment below is an editorial synthesis. There has been no external peer review or formal proof verification.

The final independent reviewer rated the manuscript **B+ in its current form and A− for significance if verified**. The reviewer judged the central claim substantial enough for a full paper in a strong arithmetic geometry journal and found no fatal gap. The main open verification tasks are the comparison of CM point conventions in Section 4 and the propagation of residual classes in Section 7. The grade is a subjective judgment from one reviewer.

The primary candidate for novelty is the exact prescribed increase for a fixed curve in prime degree, with the primes of positive density and simultaneous control of composita. The field degree and the dimension of each new Artin representation can tend to infinity while the gain stays fixed. The other candidate is the construction in arbitrary starting rank where every nontrivial character of a prescribed finite abelian p-group contributes exactly one simple zero over the quadratic base.

## Scope of the independent assessment

The following was the initial prompt for the final reviewer, who received no earlier conclusions.

> Independent adversarial review request. Read positive/Primitive_BSD.tex and included TeX files in the working directory. Assess correctness, originality, prior art and how consequential this would be by research journal standards (or whether merely a note). Look for fatal errors and overclaiming, searching the literature independently. Send a concise candid verdict with references and grade. Don’t edit files.

After two corollaries and the numerical example were added, the same reviewer was asked to assess their effect on that judgment. Other reviewers received proof sketches or sections for targeted checking. Some contributed improvements. Those follow-up checks are collaborative and should not be counted as independent replications of the whole argument.

## What was challenged

| Issue | Defense in the draft | Further scrutiny |
|---|---|---|
| Does Sakamoto apply to long products of auxiliary primes? | Section 2 uses the integral main conjecture to produce a basis, then Lemma 4.4 for every allowed product. The valuation induction covers even subsets too. | Check the modular-symbol normalization against the cited version. |
| Can a previously chosen algebraic central value be highly divisible at a later prime? | The Walsh argument chooses the size of a new family after measuring the old valuations. It includes all nontrivial powers, including imprimitive powers. | The exponent of each local character on its active support must be the same. This is enforced by the binary choices. |
| Does the growing cyclic degree require a bound on a class number or a Heegner index? | Section 5 fixes the field first, then increases the number of fresh primes. The class group and unit losses are bounded for that field. Saturation is used integrally. | Verify the identification of the relative class group, the central quotient, Hecke translation and Hodge normalization in Section 4. |
| Are all the new twists really simple zeros? | The exact-conductor sums are paired with their conjugates in the Gross–Zagier formula. Nekovář supplies the independent upper bound and finiteness. | A specialist should match the chosen parametrizations in both theorems. |
| Is the density statement about all fields? | Section 3 concerns primes serving as degrees. Section 6 gives two-sided bounds within a family with fixed cyclic subfield, action and allowed ramification. | No positive proportion is asserted among unrestricted fields of degree p. |
| Does one nonzero Kolyvagin class suffice in arbitrary starting rank? | Section 7 uses Lemma 2.2.4 of BCGS and equations (2.9) and (2.10) for all the selected products of primes. The two signs are prescribed simultaneously. | Check the residual local conditions and the passage from the normalized Kolyvagin system to the raw mixed coefficient. |
| Might traces through a larger conductor vanish? | Section 7 descends separately through the exact field of each character before summing unnormalized character operators on the Tate–Shafarevich group. | The proof never needs all imprimitive Heegner traces to be nonzero in that section. |
| Does the large numerical example verify the theorem by itself? | Section 8 has a short separate argument. Two implementations check primality or traces. The rank conclusion uses the CM reduction, trace, Gross–Zagier and Euler system steps. | The computation does not enumerate a million independent points. The field is defined by class field theory. |

## Prior work most relevant to credit

- [Darmon and Tian, Heegner points over towers of Kummer extensions](https://www.math.mcgill.ca/darmon/pub/Articles/Research/47.Tian/paper.pdf), Theorems 1.8 and 1.9. Their conditional results give exact ranks tied to tower depth. The first layer already has an affine group.
- [Mazur and Rubin, Growth of Selmer rank in nonabelian extensions](https://arxiv.org/abs/math/0703363). General lower bounds for Selmer ranks are important precedent.
- [Burns and Macias Castillo, On refined conjectures of Birch and Swinnerton-Dyer type](https://arxiv.org/abs/1909.03959), Section 12. Their refined formulas and trace indivisibility assumptions give close comparisons for the dihedral examples.
- [Choi and Im, Larsen’s conjecture for elliptic curves over Q with analytic rank at most one](https://arxiv.org/abs/2502.18761), Section 4.1. The growing trace argument is prior work.
- [Kriz and Nordentoft, Horizontal p-adic L-functions](https://arxiv.org/abs/2310.20678), especially Remark 1.6. The authors announced related results for ring class characters and derivatives. This leaves real uncertainty about priority.
- [Fischer and Nordentoft, Diophantine rank stability and non-vanishing of L-functions](https://arxiv.org/abs/2606.31646), Theorem 3.2. Finite correction of horizontal character families is established there. Section 6 adapts this method to point-valued sums with prescribed action.
- [Mazur, Rubin and Silverberg, Twisting commutative algebraic groups](https://arxiv.org/abs/math/0609066), Section 6. The trace-zero construction is standard. Its arithmetic here follows from the proposed rank formulas.

The literature search found no exact earlier statement of the main theorem. The absence of a match cannot establish priority.

## Limits

- The rank over the rational field is fixed. The large example and the general theorem vary the number field.
- The general arbitrary-gain construction assumes starting analytic rank zero or one and excludes CM curves.
- At arbitrary starting rank the unconditional output is an equality of increments and a finite corestriction kernel. Absolute rank equality uses rational rank BSD for the indicated base twists. Absolute finiteness also needs base finiteness.
- The simple varieties in Section 7 split geometrically. Their rank over the rational endomorphism field is one.
- No general leading-coefficient formula, full BSD over all number fields or arbitrary prescribed rank for elliptic curves over the rational field is claimed.


# Adversarial review of the conditional prime-selection estimates

20 December 2026

Three separate GPT-6.3 Astra reviewers received fresh contexts. Each received the prompt printed for its review below. The later rebuild instructions identified the executable and dependency paths. No reviewer was given another review, the lead author's verdict or a list of expected defects. The findings below are edited summaries of the independent returns, followed by the disposition. These are model reviews. They do not constitute independent human certification or an assessment of priority.

## 1. Manuscript and applications

> Act as an independent adversarial mathematical referee. Read the manuscript in /workspace/scratch/30c0089c4bef/newlaw/checkpoint/paper/ (Cyclic_Stability.pdf and its LaTeX sources). Assess the correctness of its conditional prime-selection estimates and their use throughout the manuscript. Check primary sources independently. Give your verdict, precise locations, reasoning and any necessary corrections. Read only this manuscript and public sources, without reading prior reviews or other work in the workspace. Do not modify the manuscript or contact anyone. Return a single self-contained report.

The referee found no substantive gap in Lemmas 1.4 and 5.3 or their use in the longer sequence of Section 4.2. The report did not certify the Selmer complexes or residual-moment inputs.

- Fixing the conductor data, using upper endpoints and discarding collisions makes the retained tuple law a product. Prescribing separate values preserves that product. The two copies may be correlated after mixing. The allocation of the ramification support uses their marginals alone. Every support encountered divides the completed product, which bounds the union without a separate cost per history.
- Theorem 6.7 of Lemke Oliver and Smith tests bad fields **contained in** the small field. The analytic theorem is invoked only for one scalar radical at a time. The absence of a quadratic quotient includes the case of characteristic three. The discriminant thresholds fit both endpoints and the normalization survives the shrinking intervals.
- In the cyclic case a lift of minus the identity fixes the prescribed readings and gives the lower bound for silent primes. In the general case the smaller torsion and radical field gives a compatible lift even for a mark omitted from the numerator. Uniformity on a coset implies the lower bound for a possible event.
- The report checked the use of bounded test dimension during the long drift, the later test of all classes after bounding dimension, the distinction between exposures for counting and for drift, and the use of a silent prime outside the prescribed set. The tuple field in the array argument records the successful directions, so failed attempts do not force its degree to grow.

Two requests for precision were made. In the proof in rankanalytic.tex, give a quantitative fixed-field count strong enough to take endpoint differences. In residual.tex state that the kernel for bounded height is a limit, with an error at finite conductor and no downward transition at height zero.

**Disposition.** Both changes are in the enclosed revision. The first explicitly cites [Thorner and Zaman, equation (1.2)](https://arxiv.org/pdf/1803.02823). The other mathematical changes to the earlier article are confined to clarifying the scope of Appendix B. The signed inversion and the stronger conditional statement are given in Prime_Selection.pdf.


## 2. Finite modeling and the first combined Lean theorem

> Act as an independent adversarial mathematical and formalization referee. Read the manuscript in /workspace/scratch/30c0089c4bef/newlaw/checkpoint/paper/ and the Lean sources in /workspace/scratch/30c0089c4bef/newlaw/prime/Selmer/ concerning its conditional prime-selection estimates, including PrimeSelection.lean and its dependencies and the related support, sampling and group arguments. Check correctness, fidelity of the statements to the mathematics, and the scope of the verification. Check public primary sources as needed. Return a self-contained report with your verdict, precise issues and necessary corrections. Do not read prior reviews or other work in the workspace, edit the sources or contact anyone.

The second reviewer found no mathematical error and regarded the Lean development as a substantial conditional finite proof. The reviewer checked that the signed scalar probe works on nonprimitive vectors, that the application to the growing sequence is valid under the stated assumptions, and that the union over supports avoids conditioning on future choices.

Four qualifications mattered for the next revision.

1. A rational sign test on the difference of the two label measures proves an ℓ¹ bound. The same bound controls complex class functions by the triangle inequality.
2. The first statement accepts a surjective label map and integer witnesses for pairs of labels. An arithmetic use must identify these labels with genuine conjugacy classes and justify the scalar quotients.
3. The interval structure contains strict growth as a field. One may use the independent base-field increment theorem before constructing that structure. The logarithmic integral may be approximated by rationals within the available remainder.
4. The support and exposure theorems have separate arithmetic inputs. The history lemma requires past measurability, a bijection to the right marked cell, and pointwise identification of success.

**Disposition.** The sign argument is now checked in Discrepancy.lean. ClassCounts.lean and PrimeLaw.lean take actual abstract conjugacy-class counts and prove the passage to the scalar atoms using restriction maps. The remaining arithmetic identifications are listed on pages 6–9 of the supplement.

The reviewer initially did not see Lean on the default executable path. I supplied the local toolchain and dependency locations and requested an independent temporary build. The reviewer then reported a clean build and replay of the 12-module import closure of PrimeSelection.lean with 423 safe declarations, skipping 206 unsafe or partial declarations. Both principal results depended only on the three standard Lean axioms. This check precedes the stronger combined theorem.

## 3. Final combined statement

> Act as a fresh adversarial referee of the conditional prime-selection theorem. Review the manuscript in /workspace/scratch/30c0089c4bef/newlaw/manuscript/ and Selmer/PrimeLaw.lean and its relevant dependencies in /workspace/scratch/30c0089c4bef/newlaw/sampling/lean/. Independently assess the correctness, mathematical scope and fidelity of the result, including potential failure cases. Check public sources as needed. Do not read any reviews or other work, edit files or contact anyone. Return one self-contained report.

The final referee found no counterexample or material mismatch and recommended accepting the result as a finite, conditional theorem. The referee verified that conjugators lift, the scalar reading is fixed under conjugation, and the two restrictions jointly determine an element. One conjugacy class or the empty set accounts for each scalar and class pair. The reviewer also checked both alternatives for conditioning mass, the total error over all labels, and the arithmetic use of the exceptional-field theorem.

The most important failure cases were as follows.

- The empirical measure counts **marks**. Omissions can make its total mass less than one. Applying unconditional counts to a population already filtered by width would change the calculation.
- Bounds must hold simultaneously for every scalar test used in the average. A choice of field made after seeing the draw, or conditioning on future success, is outside the theorem.
- Feasibility alone does not justify arbitrarily rare conditions. In the mass alternative, a second scale parameter larger than the first allows small masses. Equality requires mass one. A smaller parameter eventually makes that alternative impossible.
- The cyclic silent bound uses a separate group symmetry. The generic lower bound on possible events would not by itself give one half.
- The field-theoretic and analytic matches to the finite hypotheses and the estimate for exceptional histories remain separate from the top-level statement.

**Independent replay.** After being given the same local toolchain locations, this reviewer rebuilt the 17-module import closure of PrimeLaw.lean from a temporary copy. The reported kernel replay covered 493 safe declarations, including 302 theorem declarations counting generated helpers. It skipped 215 unsafe or partial declarations, including no theorem. Both the aggregate audit and the final theorem used only propext, Classical.choice and Quot.sound.

The lead build separately checked all 53 source modules and the root. The full transcript is in lean/CHECKS.txt. All replays use the Lean kernel and the cached public dependencies. They do not independently validate the kernel implementation.

## Primary inputs for a human check

- [R. J. Lemke Oliver and A. Smith, Faithful Artin induction and the Chebotarev density theorem](https://arxiv.org/pdf/2405.08383), Definitions 1.8 and 6.3 and Theorems 1.9 and 6.7.
- [J. Thorner and A. Zaman, A unified and improved Chebotarev density theorem](https://arxiv.org/pdf/1803.02823), equation (1.2) for the base field. The contribution of any fixed exceptional zero is absorbed in the fixed-field remainder.


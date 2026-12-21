# Independent reviews of the arithmetic identification

20 December 2026

Five GPT-6.3 reviewers received separate conversations with no inherited history. They shared the filesystem. Each prompt restricted the reviewer to the relevant sources and excluded prior reports. These are AI reviews of the mathematics and the meanings of the Lean declarations. The source build and kernel replay are separate checks. The assessments below are my summaries. Prompts are reproduced in full.

## Overall assessment

The reviewers found the formula sound for the stated square-zero specialization. The two marked edge evaluations are +1 and −1, in baseline and replacement order. Compact subtraction gives the opposite signs. The paired matrix uses an ordinary transpose. No reviewer claimed an unconditional Lean proof about elliptic curves or a human referee’s certification.

The crucial qualification is the basis. Residual agreement up to boundaries gives a near-identity change of coordinates. It does not identify an arbitrary basis over the entire old ring. The annihilator condition on the prescribed coefficient makes that change invisible. Transfer between separately constructed models needs an actual comparison.

## 1. Initial manuscript and Lean comparison

> Act as an independent adversarial mathematical referee. Assess the arithmetic identification between the paired Selmer complex and the Frobenius matrix in the manuscript at /workspace/scratch/30c0089c4bef/newlaw/sampling/paper/ and the Lean sources in /workspace/scratch/30c0089c4bef/newlaw/sampling/lean/Selmer/. Check primary sources independently. Give a self-contained verdict, precise reasoning, locations and corrections if needed. Read only the article and Lean sources in those two directories and public sources. Do not read other files or prior reviews, change the files or contact anyone.

The reviewer found no sign or transpose defect. It distinguished equality of old cohomology classes from agreement at the residue field. It recommended spelling out how the two extra primitives enter change of support and how to choose lifts in the deformed minimal model. It also flagged the need to record the unramified character on each finite local image.

**Disposition.** Section 1 of the article now gives the basis comparison in the connecting-pairing argument, together with the comparison between finite recording groups and continuous cochains. The supplement gives the contraction and the precise matrix congruence.

## 2. Arithmetic of the marked symbols

> Act as an independent adversarial mathematical referee for the arithmetic step in /workspace/scratch/30c0089c4bef/newlaw/arith/Selmer/{Reciprocity,Residue,LocalQuotient}.lean and its application to the paper at /workspace/scratch/30c0089c4bef/newlaw/sampling/paper/. Examine the conventions and arithmetic instantiation, check relevant primary sources, and state your verdict with precise reasoning and any corrections. Read only the manuscript, Lean source files in arith/Selmer/ and public sources. Do not read prior reviews or edit files.

The reviewer obtained the same positive carry convention and the same two signs using Milne’s local invariant and global exact sequence. At the place p, only the first factor has to be unramified. The reviewer recommended a finite Galois splitting field for the ordinary multiplicative computation, so that the rule about arbitrary coboundaries applies to all cochains in its domain. It confirmed the unramified degree-p refinement at the two marks and emphasized that the comparison group records the new direction, independently of the field used for prime selection.

**Disposition.** See pages 2, 7 and 10 of the supplement. The article now computes the scalar with this convention.

## 3. Revised paper and cochain construction

> Act as an independent adversarial referee of the arithmetic identification of the paired Selmer differential with a Frobenius matrix. Examine the revised manuscript at /workspace/scratch/30c0089c4bef/newlaw/updated/ and the Lean proofs in /workspace/scratch/30c0089c4bef/newlaw/arith/Selmer/, in particular Arithmetic.lean and its dependencies. Check correctness, the actual scope of the formalization, and applicability to the intended arithmetic situation. Check relevant primary literature independently. Please provide your own verdict, precise locations, and corrections if needed. Only read those manuscript and Lean source files and public sources. Do not consult prior reviews, change source files, or contact anyone. The build is being checked separately. Focus on what the statements mean and whether the inputs hold.

The reviewer endorsed the paper argument conditionally on the duality and local constructions. It pointed out that Nekovář’s Proposition 6.7.6(iv) describes certain coefficient-complex conditions. The short Kummer complexes should be handled by the actual two exact sequences, with compact duality and the general comparison as in 5.4.3 and 6.3.4. It also requested an updated formalization boundary. The version it saw still used a separate Brauer sum and an explicit comparison with an old scalar model.

**Disposition.** Appendix A now distinguishes the general duality statement from the special coefficient description. Appendix B records the cochain theorem. The later auxiliary argument removes the separate Brauer sum from the main theorem.

## 4. Direct trace argument

> Independently referee the identification between the paired Selmer differential and the Frobenius matrix. Read /workspace/scratch/30c0089c4bef/newlaw/updated/ and /workspace/scratch/30c0089c4bef/newlaw/identifier/lean/Selmer/ (especially Arithmetic.construct, its dependencies and hypotheses). Take an adversarial approach. Assess correctness, mathematical applicability and the scope of the Lean argument. Check primary sources as needed. Give your verdict, precise reasons and any corrections. Consult only these manuscript and Lean sources and public sources. Do not read prior reviews, change files or contact anyone. Compilation is checked separately.

The reviewer found no circularity in the direct trace argument. It emphasized that the scalar normalization, availability of traces for every auxiliary support, and compatibility on inflated local cycles remain substantial. It noted that the constructed presentation does not, on its own, identify the specialization of a pre-existing group-ring presentation.

**Disposition.** The article now treats both directions of a comparison. A new Lean module proves equality on the socle along arbitrary finite zigzags and turns a compatible cochain arrow with minimal source into a comparison step. The arithmetic arrows themselves are still needed.

## 5. Transfer and reader-facing supplement

> Act as an independent adversarial mathematical referee. Review /workspace/scratch/30c0089c4bef/newlaw/arithnote/Arithmetic_Identification.tex against the Lean sources in /workspace/scratch/30c0089c4bef/newlaw/identifier/lean/Selmer/ and the paper in /workspace/scratch/30c0089c4bef/newlaw/updated/. Examine the mathematical argument and what is actually formalized, including the transfer statement. Give an independent verdict and any necessary corrections or improvements with reasons. Consult only these sources and public sources. Do not read prior reviews, modify files or contact anyone. Compilation is being checked separately.

The reviewer found the conditional identity and bidirectional transfer sound. It requested explicit vanishing of the new direction at all fixed places and zero positive conditions at all silent places. It requested the tame-inertia justification for detection, plus the distinction between exact representatives for the auxiliary map and residual alignment for an existing presentation.

**Disposition.** These points appear on pages 2, 3, 6 and 9. The last review preceded the wording changes implementing these clarifications. The reviewer did not inspect the Python example.

## What remains open in Lean

The principal external work is to construct the actual global and local Galois objects and prove their cohomological properties. This includes existence of the normalized traces on the varying supports, local invariant compatibility, global localization injectivity, the positive Kummer data, residual duality, and the change-of-support comparisons. The scalar input still has deep arithmetic content. The auxiliary trace argument derives the sum for the specified symbols using this input. It does not reprove class field theory. The reviewers assessed neither the entire distribution theorem nor publication priority in this round.

## Primary references

- J. S. Milne, [Class Field Theory](https://www.jmilne.org/math/CourseNotes/CFTc.pdf), III §1, especially the construction preceding Theorem 1.7, and VIII Theorem 4.2.
- J. Nekovář, *Selmer complexes*, Astérisque 310 (2006), Proposition 5.4.3, Theorem 6.3.4, Proposition 6.7.6(iv), and Proposition 7.8.8(i).


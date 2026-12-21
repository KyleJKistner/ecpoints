# Elliptic curve points over number fields

When does passing to a larger number field give an elliptic curve a new point? The Weak BSD project approaches this question in two ways. One builds fields where the rank can be prescribed. The other orders an entire family of fields by size and asks how often the rank changes.

**Research status · December 2026.** These are AI-assisted drafts, computational studies and model-generated reviews. This collection makes no priority claim. The reported Lean checks cover particular algebraic steps. The arithmetic and distribution theorems still need independent review.

## Start here

| Question | Draft to read first | What the argument would give |
| --- | --- | --- |
| How often do points stay unchanged? | [Abelian extensions, Theorem 7.1](text/selmer/Selmer_Dichotomy.txt) | For a fixed odd prime, a fixed abelian group of prime-power order and irreducible residual representation, almost every field in conductor order preserves points over all subfields. |
| What changes for nonabelian groups? | [Nonabelian dossier, pp. 1–3](text/extensions/Nonabelian_Dossier.txt) | The proposed density-one theorem varies the entire Galois extension for a class of odd exponent-$p$ groups. It requires full mod-$p$ image and a group test. The associated count covers a larger class. |
| Can a positive share of fields gain rank? | [Towers, Theorem A](text/towers/Tower_Fields.txt) | In a fixed sequence of at least two quadratic or cubic steps, qualifying curves can have a positive proportion of stable fields and a different positive proportion with rank growth. |
| What happens over all cubic fields? | [Parity and descent](text/cubic/Cubic_Growth.txt), [point equality](text/cubic/Cubic_Points.txt), [averages](text/cubic/Cubic_Average.txt) | The three arguments give different information. They address parity for every rational curve, exact point stability for certain 3-isogenies, and rank bounds for 2-isogenies. |
| Where does weak BSD enter? | [Relative BSD, §§17–18](text/bsd/Relative_BSD.txt) | In the constructed family it identifies ranks already supplied by a multiquadratic subfield. New nonlinear factors are arranged to have order zero. |
| How much was checked in Lean? | [Proof-risk review](reviews/Selmer_Proof_Risk.md) | A shared matrix and a compatible formula for changing a marked prime, conditional on arithmetic input data. |

## How to read the conclusions

A larger Selmer group can reflect new rational points or a contribution from the Tate–Shafarevich group. A rank gain of zero can still leave new torsion or a newly divisible old point. A claim that the **entire point group** stays the same therefore carries more information than a rank bound.

The choice of fields matters just as much. A statement for each fixed quadratic resolvent does not automatically average over all cubic fields. A statement about the final step of a tower can coexist with rank growth at every earlier step.

- [Research synthesis](SYNTHESIS.md) compares the arguments, their assumptions and what remains open.
- [Verification guide](VERIFICATION.md) follows the revisions to the matrix argument and records what a fresh check would need.
- [Inventory](INVENTORY.md) lists the saved manuscripts, review records, source packages and explainer.

The snapshot contains searchable extractions from 25 PDF documents and eight Markdown reviews. The inventory also records the source archives and video, which are absent from this edition. The page-numbered text copies are for searching. PDF extraction can reorder displayed equations, lose superscripts and omit symbols. Check the typeset originals for mathematical use. Historical reviews refer to the versions available to their authors.

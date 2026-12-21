# Lean 4.34.1 · Selmer bridge

[Coordination and ownership](https://github.com/KyleJKistner/ecpoints/issues/1) · [Target theorem](../selmer/paper/image-removal.tex#L3-L12) · [Archived 4.19 project](../selmer/lean)

Run from this directory with Lean 4.34.1, Git and Python 3.

```sh
python3 -B prepare.py
lake exe cache get
lake build +Bridge:olean
lake env lean -DwarningAsError=true Audit.lean
```

Use `python3 -B prepare.py --local /path/to/openai-math` with an existing checkout. Preparation verifies SHA-256 for the 34 selected [OpenAI sources](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) in `OAI.lock`. These stay under ignored `upstream/`. The optional conditional comparison is `lake build +OAI.NumberTheory.ShaAV.Selmer.Conclusion:olean`. Larger dependencies for the unconditional Sha result are outside this small target.

## What is checked

- [FiniteLevel](Bridge/FiniteLevel.lean) proves the image of the map from level pⁱ to OpenAI’s infinite Selmer group is the subgroup killed by pⁱ. Its kernel is the Kummer image of rational p-primary torsion. The proof imports the actual [multiplication theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ShaAV/Pow/Points.lean#L149) and needs no Sha finiteness.
- [Geometric](Bridge/Geometric.lean) packages the action on `A.Point (AlgebraicClosure K)`, locally constant orbits, divisibility and finite torsion for `A : SAV.AbVar k`. These are inputs to [TateData](../selmer/lean/Selmer/FrameTate.lean#L18-L27).
- [PointCount](Bridge/PointCount.lean) gives the size of M/nM for finitely generated abelian M with the torsion correction. [LiftProfile](ECPoints/LiftProfile.lean) counts full-order directions.

## Remaining inputs

The choice of two coordinates on geometric p-torsion and compatibility of the Weil pairings still require proofs. A scheme-theoretic `SAV.AbVar` and a Mathlib Weierstrass curve have distinct point types. The comparison between them, the joint Haar estimate and simultaneous stability remain open in this package.

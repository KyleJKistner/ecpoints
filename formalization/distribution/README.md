# Two new points over primitive quartic fields

This is a standalone Lean 4.19.0 project. Its [quartic theorem](ECPoints/QuarticPrimitive.lean) concerns the point group of the elliptic curve $E:Y^2=X^3-X$. The other modules check parts of the arguments about rank frequencies, prescribed ranks and Selmer groups. The [Selmer point model](../selmer/README.md) has a separate build and separate hypotheses.

## A result on the actual curve

Choose **any** integers $a,b,c$ and set $(u,v,w)=(1+715a,1+715b,1+715c)$. Define

$$
A=v^2+uv+u^2,\qquad B=v^2-uv-vw-2uw,\qquad C=w^2+vw-v^2.
$$

Take a root $x$ of $(Ax^2+Bx+C)^2=4v^4(x^3-x)$. The [field construction](ECPoints/QuarticLines.lean) uses the monic polynomial in $\theta=A^2x$. Write $K=\mathbf Q(\theta)$. With $y=(ux-w)/v$ and $h=(x^2+xy+y^2+x-y-1)/2$, the two points are

$$
P=(x,h),\qquad Q=(y,h+y-x).
$$

[Line.independent](ECPoints/QuarticFamily.lean) proves that no nonzero pair of integral coefficients gives a combination of $P,Q$ with rational abscissa or equal to the identity. Thus the points remain independent modulo the rational points and torsion. [Line.primitive_rank_gain](ECPoints/QuarticPrimitive.lean) packages the consequences for every triple.

- $[K:\mathbf Q]=4$, and $K$ has no proper intermediate field.
- $\operatorname{rank} E(K)\ge\operatorname{rank} E(\mathbf Q)+2$.

The proof uses irreducibility modulo 13, [uniqueness of an embedding into the 11-adics](ECPoints/QuarticLineLocal.lean) and [two embeddings into the 5-adics](ECPoints/QuarticLineTests.lean). A proper intermediate field would make the top extension quadratic, giving a second embedding at 11. The tests at 5 and [descent on the integer coefficients](ECPoints/QuarticGroup.lean) prove independence. [QuarticRank](ECPoints/QuarticRank.lean) uses mathlib's base-change homomorphism to compare the two point groups. The result uses neither BSD nor a field-counting assumption.

[Line.full_symmetric](ECPoints/QuarticGalois.lean) also proves that the Galois group of the normal closure is $S_4$ for **every triple**. After adjoining one root, the residual cubic is irreducible by uniqueness at 11. The two roots at 5 give a root of that cubic over the 5-adics without full splitting. The [degree argument](ECPoints/QuarticSymmetric.lean) forces the splitting field to have degree at least 24 over the rationals. Its faithful action on the four roots is therefore the full permutation group.

For $a=b=c=0$ the equation reduces to $9x^4-22x^3+15x^2-2x+1=0$ and $y=x-1$. [QuarticExample](ECPoints/QuarticExample.lean) gives these points separately, using a root of the reciprocal polynomial.

**Infinitely many fields.** [Lines.fresh](ECPoints/QuarticAvoid.lean) constructs a field that fails to embed into an arbitrary given finite extension of $\mathbf Q$. Taking $u=v=1+715a$ and $w=1$ suffices. [Lines.infinitely_many](ECPoints/QuarticInfinite.lean) proves that the quotient of the integer parameters by $\mathbf Q$-isomorphism of the resulting fields is infinite.

**Scope.** The parameters can repeat fields. Even multiplying $u,v,w$ by the same integer congruent to 1 modulo 715 leaves the line unchanged. Lean checks a lower bound for each field constructed. The [separate argument for infinitely many disjoint normal closures](../../QUARTIC.md) uses the [Schur lemma on prime divisors of polynomial values](ECPoints/PrimeValue.lean). The discriminant, ramification and disjointness argument remains on paper. Exact ranks and density estimates require further arguments.

## What the other modules establish

| Start here | Checked implication | Inputs or conclusions still outside Lean |
| --- | --- | --- |
| [QuarticPlane](ECPoints/QuarticPlane.lean) | Factorization, nonsingularity tests and a Gram matrix estimate for the general plane model. | Projective geometry, specialization, multiplicities and discriminant counts for a general curve. |
| [MassTransfer.cubic](ECPoints/MassTransfer.lean) | The specified local data and product average imply $6/13\le P\le 3/4$ and an explicit gap from $1/2$ for odd gain. [Discriminant](ECPoints/Discriminant.lean) checks the dyadic table implication. | Identifying actual root numbers with the inputs, the field count and parity. [LocalProduct.conditional_exact_one](ECPoints/LocalProduct.lean) checks the arithmetic of $33/416$ given the analytic and counting bounds. |
| [MassTransfer.all_degrees](ECPoints/MassTransfer.lean) | For $n\ge3$ the signed product is nonzero under the listed hypotheses. [AllDegrees](ECPoints/AllDegrees.lean) and [EvenMass](ECPoints/EvenMass.lean) supply coefficient arguments. | Local mass identities for the chosen curve, joint distribution of completions, and the interpretation as rank parity. |
| [Correction](ECPoints/Correction.lean) | Under local Fourier expansion and nondivisibility hypotheses, at most $2^t$ shifts suffice for simultaneous nonvanishing. | Constructing the arithmetic modules, character sums and initial bound, then counting fields. |
| [Defect](ECPoints/Defect.lean) | Strict weighted inequality under nilpotence, commutator, movement and balance conditions. | Realizing the operators and verifying the weights in the nonabelian problem. |
| [SplitBoundary](ECPoints/SplitBoundary.lean) | Dimension, vanishing and finite line counts for a self-dual subspace. | Identifying the arithmetic image and proving the sampling law. |

## Reproduce the checks

From the repository root with Elan installed, run

```sh
cd formalization/distribution
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run Replay.lean
```

The first Lake command downloads cached mathlib artifacts and can be skipped if the dependencies are already built. The [manifest](lake-manifest.json) pins mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. A local build using cached dependencies passed. [Audit.lean](Audit.lean) checks that the [import root](ECPoints.lean) covers all 30 source modules and checks transitive axiom dependencies of their theorem declarations, including private and generated theorems. Only `propext`, `Classical.choice` and `Quot.sound` appeared. This checks the compiled statements with Lean's own dependency collector. It does not independently replay mathlib or validate external arithmetic hypotheses.

[Replay.lean](Replay.lean) rechecks the local declarations against imported dependencies and rejects skipped theorems or new axioms. The [replay transcript](REPLAY.txt) records 767 safe declarations, including 564 theorem declarations with generated helpers. It skips 398 unsafe or partial declarations, none of them theorems. Mathlib remains an imported dependency.

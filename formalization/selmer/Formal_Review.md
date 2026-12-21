# Mathematical review of the Lean statements

This is a synthesis of separate AI reviews of the source and the revisions made in response. It records the scope of the results for a human reader. The build log is independent evidence about proof checking. The reviewers did not verify the main arithmetic theorem.

## Changes prompted by inspection

| Issue | What was changed or checked | What still has to be supplied |
|---|---|---|
| A four-term contraction makes the last differential onto. | The tail is split using residual exactness. Degree three of the bounded reduction is identified with the cycles in degree three of the original complex. | Termwise projectivity, the low-degree residual decompositions and the vanishing range. |
| The projected matrix could be singular. | The projected block reduces to the unprojected one by the residual cup-one formula. Residual nondegeneracy gives the unit used to construct the dual bases. | Boundary descent, cochain comparison with residual cups and arithmetic duality on cohomology. |
| A new ramified direction cannot factor through a quotient killing its entire inertia. | The unramified hypothesis at a fresh mark is imposed only on the old tuple, including the Kummer corrections. The new direction can ramify. | Compatible finite quotients and chosen markings. Keep the old governing quotient separate from the enlarged one used after selection. |
| Frobenius generates the unramified quotient only topologically on the local absolute group. | The calculation is made on a finite quotient. The unramified degree-p quotient can be retained as an extra local factor. The generator existence criterion is proved. | Factorization of the actual input cochains and consistency of the local and global restrictions. |
| The ordinary and truncated scalar products might be compared with unrelated traces. | Scalar truncation gives an H³ equivalence. On the same set of places use the actual reduction of the deformed trace for the strict formula on arbitrary cochains. When comparing two sets of places only cycles enter the trace comparison. | Strict compatibility of the particular inflation, differential and cup maps. Homotopy uniqueness alone is insufficient for the formula on noncycles. |
| Agreement over the entire old ring was stronger than the fixed residual basis. | Project the old lifts by the contraction. The resulting matrix is invertible and reduces to the identity. The proof gives congruence, then equality when the target is annihilated by the maximal ideal. | The old cycles and their residual alignment. The counterexample in Precision explains the hypothesis. |
| A matrix comparison for excision could inadvertently assume the coordinates it ought to prove. | The comparison maps on cochains induce both matrices. Duality determines the degree-two action modulo the ideal. The backward arrow of the span also transmits the order bound. | Actual restriction and inflation maps, their arithmetic properties, and preservation of the residual cup pairing. |

## Three separate tests

1. The finite group witness checks the local calculation with nonzero ramification and a nonzero diagonal. Direct evaluation uses a separate proof from the compact subtraction argument.
2. The two-column witness checks the transpose convention with a nontrivial involution. Testing only over a prime field could conceal that error.
3. The order witness shows exactly why the stronger basis-independent statement fails. Congruence by a matrix reducing to the identity need not preserve a lower-degree term exactly through all higher degrees.

These tests do not jointly instantiate every hypothesis of the one-switch theorem in one arithmetic example.

## Most useful specialist checks

1. On the original global group, verify local positive-cup exactness at active primes and the scalar local–global injection. Normalize the cup primitive at the old silent primes before recording the quotient used for prime selection.
2. Compare the local character values with the conventions in (A.2) and (6). The theorem requires one star-fixed unit for the two marks. Uniformity of this scalar in the arithmetic family needs justification.
3. For a given set of switches, check that the normalized presentation and each specialization have the same cochain comparison and duality data required in the proof. In particular reconcile degree-one kernel identification with the contragredient scalar action on its character dual.
4. Verify the excision span before allowing unused silent primes into the argument. The local vanishing assumption on the varying character holds at the fixed places and need not extend to all unused primes.
5. Evaluate the conditional prime-selection estimates separately. The finite group translation theorem, even with a degree bound, does not give arithmetic sampling in conductor order.


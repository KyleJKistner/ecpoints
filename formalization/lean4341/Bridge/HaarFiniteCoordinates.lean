import Bridge.HaarFiniteGenerators

/-!
# Selecting an array inside a common family of switch coordinates

A single expansion gives the matrix for every setting of the global bits.
Each elementary residue target needs only an injection of its array into
the switch coordinates, together with the degree-j coefficient check on
those coordinates. The different injections may overlap.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement Selmer.Difference
open scoped Classical

variable {p : Nat.Primes} {k d m j l : ℕ} {A I : Type}

/-- The coordinates held fixed when applying the row differences. -/
abbrev Outside (u : Fin j × Fin l ↪ I) := {i : I // i ∉ Set.range u}

/-- The complement and the selected array together give every switch coordinate. -/
def splitPositions (u : Fin j × Fin l ↪ I) : Outside u ⊕ (Fin j × Fin l) ≃ I :=
  (Equiv.sumCongr (Equiv.refl (Outside u)) (Equiv.ofInjective u u.injective)).trans
    ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range u)))

/-- Reindex independent bits without additional choices. -/
def placeBits (u : Fin j × Fin l ↪ I) :
    (Outside u → Bool) × BitRows j l ≃ (I → Bool) :=
  ((Equiv.prodCongr (Equiv.refl (Outside u → Bool))
    (Equiv.curry (Fin j) (Fin l) Bool).symm).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
      (Equiv.arrowCongr (splitPositions u) (Equiv.refl Bool))

theorem placeBits_apply (u : Fin j × Fin l ↪ I) (w : Outside u → Bool)
    (x : BitRows j l) (q : Outside u ⊕ (Fin j × Fin l)) :
    placeBits u (w, x) (splitPositions u q) = Sum.elim w (Function.uncurry x) q := by
  change Sum.elim w (Function.uncurry x) ((splitPositions u).symm (splitPositions u q)) = _
  rw [Equiv.symm_apply_apply]

variable [Fintype I]

/-- Factor a single group-basis term into its outside weight and row factors. -/
theorem row_placeBits {R : Type*} [CommRing R] (π : R) (n : I → ℕ)
    (u : Fin j × Fin l ↪ I) (w : Outside u → Bool) (x : BitRows j l) :
    row π n (placeBits u (w, x)) =
      (∏ i : Outside u, ((1 + π) ^ (w i).toNat) ^ n i.1) *
      ∏ i, row π (fun h => n (u (i, h))) (x i) := by
  unfold row
  rw [← (splitPositions u).prod_comp
    (fun i => ((1 + π) ^ (placeBits u (w, x) i).toNat) ^ n i)]
  simp only [placeBits_apply, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

variable [Fintype A]

/-- A group-basis expansion with one exponent per original switch. -/
def switchEvaluation {R : Type*} [CommRing R] (π : R)
    (C : A → Matrix (Fin d) (Fin d) R) (n : A → I → ℕ) (b : I → Bool) :
    Matrix (Fin d) (Fin d) R :=
  ∑ a, row π (n a) b • C a

/-- Selecting an array in a common expansion realizes the prescribed target. -/
theorem realizesShape_of_embedding (hj : j < m)
    (code : (I → Bool) → SkewHermMod p k d m)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → I → ℕ)
    (he : ∀ b, quotientEmbedding p k d m (code b) = switchEvaluation (finitePi p k m) C n b)
    (u : Fin j × Fin l ↪ I) (V : ResidualMatrix p d)
    (hr : ResidualPattern
      (fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt hj)))
      (fun a i h => n a (u (i, h))) V) :
    RealizesShape hj l code V := by
  refine ⟨A, Outside u, inferInstance, inferInstance, C, fun a i h => n a (u (i, h)),
    fun a q => n a q.1, placeBits u, hr, fun w x => ?_⟩
  rw [he, switchEvaluation, evaluated]
  exact Finset.sum_congr rfl fun a _ => by rw [row_placeBits]

/-- The coefficient check on an injected set of j rows and l columns. -/
def SupportsShape (j l : ℕ) (C : A → ResidualMatrix p d) (n : A → I → ℕ)
    (V : ResidualMatrix p d) : Prop :=
  ∃ u : Fin j × Fin l ↪ I, ResidualPattern C (fun a i h => n a (u (i, h))) V

/-- It suffices to verify elementary coefficient identities for subarrays of
one global expansion. Coordinates may be shared between different targets. -/
theorem elementaryArrays_of_embeddings (l : ℕ)
    (code : (I → Bool) → SkewHermMod p k d m)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → I → ℕ)
    (he : ∀ b, quotientEmbedding p k d m (code b) = switchEvaluation (finitePi p k m) C n b)
    (hs : ∀ j, 1 ≤ j → ∀ hj : j < m,
      let C₀ := fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt hj))
      (∀ i r : Fin d, i < r → SupportsShape j l C₀ n (pairShape p j i r)) ∧
      (Odd j → ∀ i : Fin d, SupportsShape j l C₀ n (Matrix.single i i 1))) :
    ElementaryArrays l code := by
  intro j hpos hj
  obtain ⟨hpairs, hdiag⟩ := hs j hpos hj
  constructor
  · intro i r hi
    obtain ⟨u, hu⟩ := hpairs i r hi
    exact realizesShape_of_embedding hj code C n he u _ hu
  · intro ho i
    obtain ⟨u, hu⟩ := hdiag ho i
    exact realizesShape_of_embedding hj code C n he u _ hu

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.placeBits_apply
#print axioms ECPoints.Conductor.HaarFinite.row_placeBits
#print axioms ECPoints.Conductor.HaarFinite.realizesShape_of_embedding
#print axioms ECPoints.Conductor.HaarFinite.elementaryArrays_of_embeddings

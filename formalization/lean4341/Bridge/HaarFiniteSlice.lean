import Bridge.HaarFiniteAssembly
import Bridge.HaarFiniteArrayTransfer
import Bridge.TwistGeneration

/-!
# The irreducible statement from the concrete finite quotient estimates

This combines the finite Fourier comparison, the analytic construction of
Haar probability and the geometric finite generation theorem. The arithmetic
estimates, twists, and rank comparison are explicit parameters.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite

open Filter Topology MeasureTheory
open ECPoints.Statement ECPoints.Curve
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]

private theorem changeGroup {H : Type} [CommGroup H] [Fintype H]
    (e : G ≃* H) (s : ConductorSieveHyp G) :
    (∀ ψ : MarkedExt H, ∃ f : ℕ, 0 < f ∧ fixedField ψ ≤ cyclotomicSubfield f) ∧
    ∀ᶠ X : ℝ in atTop, (MarkedSpace H X).Nonempty := by
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology H := ⟨rfl⟩
  constructor
  · intro ψ
    let φ : MarkedExt G := ⟨e.symm.toMonoidHom.comp ψ.1,
      (continuous_of_discreteTopology (f := (e.symm : H → G))).comp ψ.2.1,
      e.symm.surjective.comp ψ.2.2⟩
    have hf : fixedField φ = fixedField ψ := by
      unfold fixedField
      congr 1
      ext x
      simp [φ, MonoidHom.mem_ker]
    rw [← hf]
    exact s.kw φ
  · filter_upwards [s.nonempty] with X hX
    obtain ⟨φ, hφ⟩ := hX
    let ψ : MarkedExt H := ⟨e.toMonoidHom.comp φ.1,
      (continuous_of_discreteTopology (f := (e : G → H))).comp φ.2.1,
      e.surjective.comp φ.2.2⟩
    have hf : fixedField ψ = fixedField φ := by
      unfold fixedField
      congr 1
      ext x
      simp [ψ, MonoidHom.mem_ker]
    refine ⟨ψ, ?_⟩
    change (kwConductor (fixedField ψ) : ℝ) ≤ X
    rw [hf]
    exact hφ

/-- A uniform exponential bound is needed only for the cyclic group of order p. -/
def CyclicBound (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) : Prop :=
  ∃ B : MarkedExt (Multiplicative (ZMod p.val)) → ℝ,
    (∀ φ, ((Module.rank ℤ ((variety E).Point (fixedField φ))).toNat : ℝ) -
      ((Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ) ≤ B φ) ∧
    ∀ v : ℝ, 0 < v → ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
      uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X)
        (fun φ => Real.exp (v * B φ)) ≤ M

/-- Transfer from the given marked group to the cyclic moment statement. -/
theorem cyclic_of_stable
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hSieve : ConductorSieveHyp G) (hStab : TheoremSimultaneousStability E p G)
    (hCp : Nonempty (G ≃* Multiplicative (ZMod p.val))) (hB : CyclicBound E p) :
    TheoremCyclicExpMoments E p := by
  obtain ⟨B, hDom, hExp⟩ := hB
  obtain ⟨e⟩ := hCp
  obtain ⟨hKW, hNE⟩ := changeGroup e hSieve
  exact theoremCyclicExpMoments_of_stability_and_cor10 E p SAV.cor10 hKW hNE
    (theoremSimultaneousStability_of_mulEquiv E p e hStab) B hDom hExp

/-- All three conclusions for a given curve, prime and group. -/
theorem theoremIrreducible_slice_of_quotient_arrays
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible)
    (hGp : IsPGroup p.val G)
    (hSieve : ConductorSieveHyp G)
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (ε : ℝ), 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
        uniformProb (MarkedSpace G X) (fun φ =>
          let tw := twist φ
          letI := tw.dualMod
          D < residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) < ε)
    (hArrays : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ), ∃ n ≥ m,
        letI := quotientGroup p k d n
        ArrayInput ℓ twist (quotientCodes p k d n))
    {ι : Type*} (I : Finset ι)
    (ks : ι → ℕ)
    (ℓs : ∀ i, G →* Multiplicative (ZMod (p.val ^ (ks i + 1))))
    (hℓs : ∀ i, Function.Surjective (ℓs i))
    (twists : ∀ i (φ : MarkedExt G), CyclotomicTwistData E p (ks i) ((ℓs i).comp φ.1))
    (hDecomp : ∀ φ : MarkedExt G,
      (∀ i ∈ I,
        let tw := twists i φ
        letI := tw.dualMod
        ∃ m : ℕ, KilledByPiPow p (ks i) m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) →
      Module.rank ℤ ((variety E).Point (fixedField φ)) = Module.rank ℤ ((variety E).Point ℚ))
    (hCpBound : Nonempty (G ≃* Multiplicative (ZMod p.val)) → CyclicBound E p) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    TheoremJointHaar E p G := by
  have hJoint : TheoremJointHaar E p G := by
    refine theoremJointHaar_of_quotient_fourier E p hp hSieve.kw hSieve.nonempty
      (twist_finite E p) hTight ?_
    intro k ℓ hℓ twist d m
    obtain ⟨n, hmn, hA⟩ := hArrays k ℓ hℓ twist d m
    let := quotientGroup p k d n
    exact ⟨n, hmn, markedFourierEstimate_of_arrays ℓ twist (quotientCodes p k d n) hSieve.kw hA⟩
  have hStab := theoremSimultaneousStability_of_jointHaar_unconditional_haar E p hp hi hGp
    SAV.cor10 hSieve hJoint I ks (fun i d => skewHermHaar p (ks i) d)
    (fun i d => skewHermHaar_spec p (ks i) d) ℓs hℓs twists hDecomp
  refine ⟨hStab, ?_, hJoint⟩
  intro hCp
  exact cyclic_of_stable E p hSieve hStab hCp (hCpBound hCp)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.theoremIrreducible_slice_of_quotient_arrays

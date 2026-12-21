import Bridge.HaarFiniteCofinal
import Bridge.SkewHermFiniteModel

/-!
# Fourier comparison on the actual finite group of skew-Hermitian reductions

The finite additive group and the Haar law are those of the analytic branch.
Only the arithmetic estimates for the marked sample remain as inputs to the
Fourier comparison. The matrix size and character profile stay in the event.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite

open Filter Topology MeasureTheory SAV
open ECPoints.Statement
open scoped Classical

/-- The code type carries the quotient group law, with no choice of lifts. -/
def quotientCodes (p : Nat.Primes) (k d m : ℕ) : Codes p k d m where
  T := SkewHermMod p k d m
  finite := by
    letI := finite_skewHermMod p k d m
    exact Fintype.ofFinite _
  matrix q := (skewHermModEquivRange p k d m q).1
  encode := skewHermQuot p k d m
  correct U := skewHermModEquivRange_apply p k d m U

@[instance_reducible] def quotientGroup (p : Nat.Primes) (k d m : ℕ) :
    AddCommGroup (quotientCodes p k d m).T :=
  inferInstanceAs (AddCommGroup (SkewHermMod p k d m))

theorem quotient_uniform (p : Nat.Primes) (k d m : ℕ) :
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    ∀ μ : Measure (SkewHerm p k d),
      IsProbabilityMeasure μ ∧ Measure.IsAddLeftInvariant μ →
      UniformReduction (quotientCodes p k d m) μ := by
  intro μ hμ P
  exact measure_skewHermQuot_preimage_eq_uniformProb p k d m μ hμ.1 hμ.2 P

variable {G : Type} [CommGroup G] [Fintype G]

/-- The odd-prime case with the actual quotient. Neither a Haar tail estimate
nor uniform reduction on arbitrary test sets is an additional hypothesis. -/
theorem theoremJointHaar_of_quotient_fourier
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (hFG : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)) (φ : MarkedExt G),
      let tw := twist φ
      letI := tw.dualMod
      Module.Finite (CycloRing p k) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (ε : ℝ), 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
        uniformProb (MarkedSpace G X) (fun φ =>
          let tw := twist φ
          letI := tw.dualMod
          D < residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) < ε)
    (hMix : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ), ∃ n ≥ m,
        letI := quotientGroup p k d n
        ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
          MarkedFourierEstimate ℓ twist (quotientCodes p k d n) X ε) :
    TheoremJointHaar E p G := by
  refine theoremJointHaar_of_cofinal_fourier E p hKW hNE hFG hTight ?_ ?_
  · intro k μ hμ d ε hε
    have h := tendsto_measure_not_killedByPiPow_zero p k d hp (μ d) (hμ d).1 (hμ d).2
    exact (h.eventually (Iio_mem_nhds hε)).exists
  · intro k ℓ hℓ twist d m
    obtain ⟨n, hmn, hF⟩ := hMix k ℓ hℓ twist d m
    exact ⟨n, hmn, quotientCodes p k d n, quotientGroup p k d n,
      quotient_uniform p k d n, hF⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.quotient_uniform
#print axioms ECPoints.Conductor.HaarFinite.theoremJointHaar_of_quotient_fourier

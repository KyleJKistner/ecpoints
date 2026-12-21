import Bridge.HaarFiniteCofinal
import Bridge.HaarFiniteArrays

/-!
# Arithmetic array criterion for the locked joint Haar theorem

The dimension, the retained profile and the presentation condition are the
ones used for the actual marked extension. No quantitative character bound
is part of the input. A retained experiment may depend on the conductor
cutoff, the precision, the array length and the allowed discarded mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Filter Topology MeasureTheory SAV
open ECPoints.Statement
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k d m : ℕ}

section Fixed

variable (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
    (C : Codes p k d m) [AddCommGroup C.T]

/-- Retained experiments at one cutoff. Only active histories are required
to carry arrays or valid presentations. Each matrix is chosen by the same
code function for all characters, even if the selected arrays overlap. -/
def MarkedArrays (l : ℕ) (X η : ℝ) : Prop :=
  ∃ (H B : Type) (_ : Fintype H) (_ : Fintype B)
    (D : Switches (MarkedSpace G X) C.T H B)
    (active : H → Prop) (seen : H → LocalProfile E p k),
    (∀ h b, dimension ℓ twist (D.draw h b) = d ↔ active h) ∧
    (∀ h b, active h → profileOf E p k (ℓ.comp (D.draw h b).1) = seen h) ∧
    (∀ h b, active h → Presents ℓ twist C (D.draw h b) (D.code h b)) ∧
    D.discarded (fun φ => dimension ℓ twist φ = d) < η ∧
    ∀ ψ : AddChar C.T ℂ, ψ ≠ 0 → ∀ h, active h → HasArray m l ψ (D.code h)

/-- The required arithmetic construction. It suffices to have arbitrarily
long arrays, with arbitrarily small discarded mass for each fixed length. -/
def ArrayInput : Prop :=
  ∃ᶠ l : ℕ in atTop, ∀ η : ℝ, 0 < η →
    ∀ᶠ X : ℝ in atTop, MarkedArrays ℓ twist C l X η

theorem markedFourierEstimate_of_arrays
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hA : ArrayInput ℓ twist C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, MarkedFourierEstimate ℓ twist C X ε := by
  obtain ⟨l, hl, hbound⟩ := (hA.and_eventually (arrays_supply_fourier C.T m hε)).exists
  filter_upwards [hl (ε / 2) (half_pos hε)] with X hX
  obtain ⟨H, B, _, _, D, active, seen, hd, hp, hv, hdisc, ha⟩ := hX
  exact hbound (markedSpace_finite hKW X) D (fun φ => dimension ℓ twist φ = d)
    (fun φ => profileOf E p k (ℓ.comp φ.1)) active seen (Presents ℓ twist C) hd hp
    (fun h b hh => hv h b ((hd h b).mp hh)) hdisc ha

end Fixed

/-- At cofinally many precisions, the retained arithmetic arrays and a
uniform finite Haar reduction suffice. The proof supplies all Fourier
estimates and all joint tests on isomorphism classes of truncated cokernels. -/
theorem theoremJointHaar_of_cofinal_arrays
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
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
    (hHaarTail : ∀ (k : ℕ),
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
        (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
        (d : ℕ) (ε : ℝ), 0 < ε → ∃ m : ℕ,
        (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε)
    (hArrays : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ), ∃ n ≥ m, ∃ (C : Codes p k d n) (_ : AddCommGroup C.T),
        (letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
         letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
         ∀ (μ : Measure (SkewHerm p k d)),
           IsProbabilityMeasure μ ∧ Measure.IsAddLeftInvariant μ →
           UniformReduction C μ) ∧
        ArrayInput ℓ twist C) :
    TheoremJointHaar E p G := by
  refine theoremJointHaar_of_cofinal_fourier E p hKW hNE hFG hTight hHaarTail ?_
  intro k ℓ hℓ twist d m
  obtain ⟨n, hmn, C, hgrp, hU, hA⟩ := hArrays k ℓ hℓ twist d m
  exact ⟨n, hmn, C, hgrp, hU, markedFourierEstimate_of_arrays ℓ twist C hKW hA⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.markedFourierEstimate_of_arrays
#print axioms ECPoints.Conductor.HaarFinite.theoremJointHaar_of_cofinal_arrays

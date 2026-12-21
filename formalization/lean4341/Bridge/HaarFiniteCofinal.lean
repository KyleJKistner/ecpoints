import Bridge.HaarFiniteTransfer
import Bridge.HaarFiniteFourier

/-!
# Cofinal precisions suffice for the joint Haar theorem

The specialized arithmetic models in the paper are constructed at precisions
divisible by a ramification index. Truncating a second time gives the exact
test at an arbitrary requested precision, with no additional error.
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

/-- Isomorphisms descend through truncation. -/
def modPiPowEquiv (p : Nat.Primes) (k m : ℕ) {M N : Type}
    [AddCommGroup M] [Module (CycloRing p k) M]
    [AddCommGroup N] [Module (CycloRing p k) N]
    (e : M ≃ₗ[CycloRing p k] N) :
    modPiPow p k m M ≃ₗ[CycloRing p k] modPiPow p k m N :=
  Submodule.Quotient.equiv _ _ e (by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range])

/-- Reduction at a finer precision followed by a coarser one agrees with
direct reduction. No finite generation is required. -/
def modPiPowTwice (p : Nat.Primes) (k : ℕ) {m n : ℕ} (hmn : m ≤ n)
    (M : Type) [AddCommGroup M] [Module (CycloRing p k) M] :
    modPiPow p k m (modPiPow p k n M) ≃ₗ[CycloRing p k] modPiPow p k m M := by
  let S := Ideal.span {piPow p k n} • (⊤ : Submodule (CycloRing p k) M)
  let T := Ideal.span {piPow p k m} • (⊤ : Submodule (CycloRing p k) M)
  have hST : S ≤ T := Submodule.smul_mono_left
    (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hmn))
  refine (Submodule.quotEquivOfEq _ (T.map S.mkQ) ?_).trans
    (Submodule.quotientQuotientEquivQuotient S T hST)
  unfold T
  rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]

section Fixed

variable (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))

/-- The inputs at one precision, expressed using only nontrivial characters. -/
def MarkedFourierEstimate (C : Codes p k d m) [AddCommGroup C.T] (X ε : ℝ) : Prop :=
  FourierEstimate (MarkedSpace G X) (fun φ => dimension ℓ twist φ = d)
    (fun φ => profileOf E p k (ℓ.comp φ.1)) (Presents ℓ twist C) ε

theorem MarkedFourierEstimate.markedEstimate {C : Codes p k d m} [AddCommGroup C.T]
    {X ε : ℝ} (hS : (MarkedSpace G X).Finite) (h : MarkedFourierEstimate ℓ twist C X ε) :
    MarkedEstimate ℓ twist C X ε :=
  FourierEstimate.matrixEstimate hS h

/-- A matrix estimate and uniform Haar pushforward at any finer precision
give the exact original test at the requested precision. -/
theorem finite_precision_of_markedEstimate_ge {n : ℕ} (hmn : m ≤ n) (C : Codes p k d n)
    [MeasurableSpace (SkewHerm p k d)] {μ : Measure (SkewHerm p k d)}
    (hU : UniformReduction C μ) {X ε : ℝ} (hS : (MarkedSpace G X).Finite)
    (hM : MarkedEstimate ℓ twist C X ε)
    (B : LocalProfile E p k →
      (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
    (hIso : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B prof M ↔ B prof N)) :
    |uniformProb (MarkedSpace G X) (fun φ =>
        let tw := twist φ
        letI := tw.dualMod
        residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d ∧
        B (profileOf E p k (ℓ.comp φ.1))
          (modPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) -
      uniformExpect (MarkedSpace G X) (fun φ =>
        let tw := twist φ
        letI := tw.dualMod
        if residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d then
          (μ {U : SkewHerm p k d |
            B (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k m (skewCoker U))}).toReal
        else 0)| < ε := by
  let B' : LocalProfile E p k →
      (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop :=
    fun prof M _ _ => B prof (modPiPow p k m M)
  have hIso' : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B' prof M ↔ B' prof N) := by
    rintro prof M _ _ N _ _ ⟨e⟩
    exact hIso prof _ _ ⟨modPiPowEquiv p k m e⟩
  have h := finite_precision_of_markedEstimate ℓ twist C hU hS hM B' hIso'
  have htwice (prof : LocalProfile E p k) (M : Type) [AddCommGroup M]
      [Module (CycloRing p k) M] :
      B' prof (modPiPow p k n M) ↔ B prof (modPiPow p k m M) :=
    hIso prof _ _ ⟨modPiPowTwice p k hmn M⟩
  simp only [htwice] at h
  exact h

end Fixed

/-- Apply the original joint theorem with a cofinal family of specialized
matrix models and the bounds for their nontrivial characters. -/
theorem theoremJointHaar_of_cofinal_fourier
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
    (hMix : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ), ∃ n ≥ m, ∃ (C : Codes p k d n) (_ : AddCommGroup C.T),
        (letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
         letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
         ∀ (μ : Measure (SkewHerm p k d)),
           IsProbabilityMeasure μ ∧ Measure.IsAddLeftInvariant μ →
           UniformReduction C μ) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, MarkedFourierEstimate ℓ twist C X ε) :
    TheoremJointHaar E p G := by
  refine theoremJointHaar_of_tight_and_finite_precision E p hKW hNE hFG hTight hHaarTail ?_
  intro k μ hμ ℓ hℓ twist d m ε hε
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  obtain ⟨n, hmn, C, _, hUniform, hFourier⟩ := hMix k ℓ hℓ twist d m
  filter_upwards [hFourier ε hε] with X hX
  have hS := markedSpace_finite hKW X
  exact finite_precision_of_markedEstimate_ge ℓ twist hmn C
    (hUniform (μ d) (hμ d)) hS (MarkedFourierEstimate.markedEstimate ℓ twist hS hX)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.modPiPowEquiv
#print axioms ECPoints.Conductor.HaarFinite.modPiPowTwice
#print axioms ECPoints.Conductor.HaarFinite.finite_precision_of_markedEstimate_ge
#print axioms ECPoints.Conductor.HaarFinite.theoremJointHaar_of_cofinal_fourier

import Bridge.HaarFiniteCoker
import Bridge.HaarFiniteLaw

/-!
# Transfer from matrix counts to the finite-precision joint Haar tests

The finite probability input concerns individual matrix values and retained
profiles. The only Haar input concerns the reduction map. The test used in
the conductor theorem may depend on the whole local profile and the
isomorphism class of the truncated module.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Filter Topology MeasureTheory SAV
open ECPoints.Statement
open scoped Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
    {G : Type} [CommGroup G] [Fintype G] {k d m : ℕ}

/-- The index type can be the image of entrywise reduction or any equivalent
finite parametrization. -/
structure Codes (p : Nat.Primes) (k d m : ℕ) where
  T : Type
  [finite : Fintype T]
  matrix : T → Matrix (Fin d) (Fin d) (CycloRing p k ⧸ Ideal.span {piPow p k m})
  encode : SkewHerm p k d → T
  correct : ∀ U, matrix (encode U) = reduce m U

attribute [instance] Codes.finite

/-- Canonical choice, once finiteness of the entrywise image has been proved. -/
def imageCodes (p : Nat.Primes) (k d m : ℕ)
    [Finite (Set.range (reduce (p := p) (k := k) (d := d) m))] :
    Codes p k d m where
  T := Set.range (reduce (p := p) (k := k) (d := d) m)
  finite := Fintype.ofFinite _
  matrix := Subtype.val
  encode U := ⟨reduce m U, U, rfl⟩
  correct _ := rfl

/-- Uniformity of the finite pushforward, stated independently of any module test. -/
def UniformReduction (C : Codes p k d m) [MeasurableSpace (SkewHerm p k d)]
    (μ : Measure (SkewHerm p k d)) : Prop :=
  ∀ P : C.T → Prop, (μ {U | P (C.encode U)}).toReal = uniformProb Set.univ P

theorem UniformReduction.truncated_test (C : Codes p k d m)
    [MeasurableSpace (SkewHerm p k d)] {μ : Measure (SkewHerm p k d)}
    (h : UniformReduction C μ)
    (B : (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
    (hIso : ∀ (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B M ↔ B N)) :
    (μ {U | B (modPiPow p k m (skewCoker U))}).toReal =
      uniformProb Set.univ (fun t => B (reducedCoker (C.matrix t))) := by
  rw [← h]
  congr 2
  ext U
  change B (modPiPow p k m (skewCoker U)) ↔ B (reducedCoker (C.matrix (C.encode U)))
  rw [C.correct]
  exact hIso _ _ ⟨skewCokerModEquiv m U⟩

section Fixed

variable (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))

/-- Residual generator count used in the locked statement. -/
def dimension (φ : MarkedExt G) : ℕ :=
  let tw := twist φ
  letI := tw.dualMod
  residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)

/-- A proposed finite matrix presents the actual specialized truncated module. -/
def Presents (C : Codes p k d m) (φ : MarkedExt G) (t : C.T) : Prop :=
  let tw := twist φ
  letI := tw.dualMod
  SameIsoClass (R := CycloRing p k)
    (modPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
    (reducedCoker (C.matrix t))

/-- The counting task on the original marked sample. It has no quantification
over measures or isomorphism-invariant tests. -/
def MarkedEstimate (C : Codes p k d m) (X ε : ℝ) : Prop :=
  MatrixEstimate (MarkedSpace G X) (fun φ => dimension ℓ twist φ = d)
    (fun φ => profileOf E p k (ℓ.comp φ.1)) (Presents ℓ twist C) ε

theorem finite_precision_of_markedEstimate (C : Codes p k d m)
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
  let act (φ : MarkedExt G) : Prop :=
    let tw := twist φ
    letI := tw.dualMod
    B (profileOf E p k (ℓ.comp φ.1))
      (modPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
  let test (prof : LocalProfile E p k) (t : C.T) := B prof (reducedCoker (C.matrix t))
  have hmodel (prof : LocalProfile E p k) :=
    hU.truncated_test C (B prof) (hIso prof)
  simp only [hmodel]
  have h := MatrixEstimate.transfer hS hM act test (by
    intro φ _ _ t ht
    let tw := twist φ
    let := tw.dualMod
    exact hIso (profileOf E p k (ℓ.comp φ.1))
      (modPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
      (reducedCoker (C.matrix t)) ht)
  convert h using 1
  congr 4
  funext φ
  congr 1

end Fixed


/-- Feed the finite matrix input directly to the locked joint Haar reduction.
The arithmetic estimates do not depend on the choice of Haar probability. -/
theorem theoremJointHaar_of_matrix_estimates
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
    (C : ∀ k d m, Codes p k d m)
    (hUniform : ∀ (k d m : ℕ),
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μ : Measure (SkewHerm p k d)),
        IsProbabilityMeasure μ ∧ Measure.IsAddLeftInvariant μ →
        UniformReduction (C k d m) μ)
    (hCounts : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X : ℝ in atTop,
        MarkedEstimate ℓ twist (C k d m) X ε) :
    TheoremJointHaar E p G := by
  refine theoremJointHaar_of_tight_and_finite_precision E p hKW hNE hFG hTight hHaarTail ?_
  intro k μ hμ ℓ hℓ twist d m ε hε
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  filter_upwards [hCounts k ℓ hℓ twist d m ε hε] with X hX
  exact finite_precision_of_markedEstimate ℓ twist (C k d m)
    (hUniform k d m (μ d) (hμ d)) (markedSpace_finite hKW X) hX

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.UniformReduction.truncated_test
#print axioms ECPoints.Conductor.HaarFinite.finite_precision_of_markedEstimate
#print axioms ECPoints.Conductor.HaarFinite.theoremJointHaar_of_matrix_estimates

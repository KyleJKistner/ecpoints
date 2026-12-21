import Bridge.HaarFiniteFamily
import Bridge.ProcyclicPowerObservables

/-!
# Invariance of the joint law under a change of presentation

The profile is fixed by the projected character. The model dimension
is preserved because the linear equivalence descends modulo (π,p).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200

namespace ECPoints.Conductor.HaarFinite
open Filter Topology MeasureTheory
open ECPoints.Statement
open scoped Classical

theorem residualDim_eq (p : Nat.Primes) (k : ℕ)
    {M N : Type} [AddCommGroup M] [Module (CycloRing p k) M]
    [AddCommGroup N] [Module (CycloRing p k) N]
    (e : M ≃ₗ[CycloRing p k] N) :
    residualDim p k M = residualDim p k N :=
  Global.RelativeVariety.StatementComparison.residualDim_eq e

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
    {G : Type} [CommGroup G] [Fintype G] {ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))}
    {a b : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)}

/-- One linear isomorphism for each extension suffices. -/
theorem JointAt.congr (h : JointAt ℓ a)
    (same : ∀ φ : MarkedExt G,
      letI := (a φ).dualMod
      letI := (b φ).dualMod
      SameIsoClass (R := CycloRing p k)
        ((a φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
        ((b φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) :
    JointAt ℓ b := by
  intro μ hμ ε hε
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  filter_upwards [h μ hμ ε hε] with X hX
  intro B hB
  have event (φ : MarkedExt G) :
      (letI := (a φ).dualMod
       B (profileOf E p k (ℓ.comp φ.1)) ((a φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) =
      (letI := (b φ).dualMod
       B (profileOf E p k (ℓ.comp φ.1)) ((b φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) := by
    let := (a φ).dualMod
    let := (b φ).dualMod
    exact propext (hB _ _ _ (same φ))
  have dim (φ : MarkedExt G) :
      (letI := (a φ).dualMod
       residualDim p k ((a φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) =
      (letI := (b φ).dualMod
       residualDim p k ((b φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) := by
    let := (a φ).dualMod
    let := (b φ).dualMod
    exact residualDim_eq p k (same φ).some
  let prob (φ : MarkedExt G) (d : ℕ) : ℝ :=
    (μ d {U : SkewHerm p k d | B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}).toReal
  have mod_eq (φ : MarkedExt G) :
      (letI := (a φ).dualMod
       prob φ (residualDim p k ((a φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) =
      (letI := (b φ).dualMod
       prob φ (residualDim p k ((b φ).abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) :=
    congrArg (prob φ) (dim φ)
  exact (congrArg₂ (fun (P : MarkedExt G → Prop) (F : MarkedExt G → ℝ) =>
      |uniformProb (MarkedSpace G X) P - uniformExpect (MarkedSpace G X) F| < ε)
      (funext event) (funext mod_eq)).mp (hX B hB)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.residualDim_eq
#print axioms ECPoints.Conductor.HaarFinite.JointAt.congr

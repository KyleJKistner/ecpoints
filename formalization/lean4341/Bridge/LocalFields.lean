import Bridge.ProbeCup
import Bridge.CurveField

/-!
# The two local fields for a rational elliptic curve

Restrict the actual representation to the local Galois group. Each
probe subgroup fixes the cyclotomic character modulo p and one torsion
point. Pass to the corresponding finite local extension, without
requiring that the extension be Galois.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5600

namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.FibreSubgroup Module IntermediateField ECPoints.Probe
open scoped Topology

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
  (b : Coordinates p)
local notation "V" => (ZMod p × ZMod p)

abbrev localRep := (residual E p).comp (loc q)

def localFrame : Probe.Frame (localRep E p q) where
  b := b
  ρ := (plane E p b).comp (loc q)
  act := by
    intro g x
    change b (residual E p (loc q g) x) = plane E p b (loc q g) (b x)
    rw [plane_apply,b.symm_apply_apply]

abbrev probeSubgroup (v : V) := Probe.subgroup (localFrame E p q b).ρ v

def probeField (v : V) : IntermediateField ℚ_[q] (QL q) :=
  fixedField (probeSubgroup E p q b v)

def probePoint (v : V) := ((schemeData E p).first (b.symm v)).val

theorem probe_fixes (v : V) (g : GLoc q) :
    g ∈ probeSubgroup E p q b v ↔
      Bridge.action (variety E) ℚ (loc q g) (probePoint E p b v) = probePoint E p b v ∧
        cycl₁ p (loc q g) = 1 := by
  change plane E p b (loc q g) v = v ∧ LinearEquiv.det (plane E p b (loc q g)) = 1 ↔ _
  rw [plane_det,plane_apply,probePoint,geometric_action]
  refine and_congr_left' ?_
  rw [← Subtype.ext_iff,(schemeData E p).first.injective.eq_iff]
  exact (b.toEquiv.eq_symm_apply).symm

theorem probe_open (v : V) : IsOpen (probeSubgroup E p q b v : Set (GLoc q)) := by
  have h : IsLocallyConstant ((plane E p b).comp (loc q)) :=
    fun s => ((Record.residual_lc E p).comp_continuous (continuous_loc q))
      ((planeTransport p b) ⁻¹' s)
  let S : Set (Scalar.Plane (ZMod p)) := {u | u v = v ∧ LinearEquiv.det u = 1}
  exact h S

theorem probe_fixing (v : V) :
    (probeField E p q b v).fixingSubgroup = probeSubgroup E p q b v :=
  InfiniteGalois.fixingSubgroup_fixedField
    (⟨probeSubgroup E p q b v,(probeSubgroup E p q b v).isClosed_of_isOpen
      (probe_open E p q b v)⟩ : ClosedSubgroup (GLoc q))

theorem probe_finite (v : V) : FiniteDimensional ℚ_[q] (probeField E p q b v) := by
  rw [← InfiniteGalois.isOpen_iff_finite,probe_fixing]
  exact probe_open E p q b v

theorem probe_degree {v : V} (hv : v ≠ 0) :
    finrank ℚ_[q] (probeField E p q b v) ≤ (p.val^2-1)*(p.val-1) := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,probe_fixing]
  exact (Probe.index _ hv).2

/-- No restriction is made on the decomposition group, the reduction
type or the equality of the two primes. -/
theorem two_local_fields :
    let β : Coordinates p := LinearEquiv.finTwoArrow _ _
    let F := localFrame E p q β
    ∃ e f : V, bracket e f = 1 ∧
      finrank ℚ_[q] (probeField E p q β e) ≤ (p.val^2-1)*(p.val-1) ∧
      finrank ℚ_[q] (probeField E p q β f) ≤ (p.val^2-1)*(p.val-1) ∧
      Function.Injective ((F.readings (𝓝) e).prod (F.readings (𝓝) f)) := by
  let β : Coordinates p := LinearEquiv.finTwoArrow _ _
  obtain ⟨e,f,ef,inj⟩ := (localFrame E p q β).sufficient (𝓝)
  have he : e ≠ 0 := by rintro rfl; simp [bracket] at ef
  have hf : f ≠ 0 := by rintro rfl; simp [bracket] at ef
  exact ⟨e,f,ef,probe_degree E p q β he,probe_degree E p q β hf,inj⟩

end ECPoints.Curve
#print axioms ECPoints.Curve.probe_fixes
#print axioms ECPoints.Curve.probe_fixing
#print axioms ECPoints.Curve.probe_finite
#print axioms ECPoints.Curve.two_local_fields

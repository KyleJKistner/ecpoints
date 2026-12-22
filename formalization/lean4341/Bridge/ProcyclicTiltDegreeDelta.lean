import Bridge.ProcyclicTiltDegreeUniform
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# An explicit upper bound for the determinant-one image
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree
open Filter Finset
open scoped Topology Classical



open ECPoints.Curve.Record
open OAI.NumberTheory.RankCircuits.XL North Reef

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
local notation "V" => Module.End (ZMod p) (Leaf p)
local notation "D₀" => Units.map (LinearMap.det : (V) →* ZMod p)

theorem linear_order :
    Nat.card (V)ˣ = (p.val^2 - 1) * (p.val^2 - p.val) := by
  let e : (V)ˣ ≃* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
    Units.mapEquiv LinearMap.toMatrixAlgEquiv'.toMulEquiv
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = _
  rw [Matrix.card_GL_field,Fin.prod_univ_two,ZMod.card]
  simp

include E in
theorem det_order :
    Nat.card (D₀).ker = p.val * (p.val^2 - 1) := by
  have sur : Function.Surjective (D₀) := by
    intro a
    obtain ⟨u,_,hu⟩ := cycl₁_onto_inertia p a
    exact ⟨(residual E p).asGroupHom (loc p u), (residual_det_unit E p _).trans hu⟩
  have h := (D₀).ker.card_mul_index
  rw [Subgroup.index_ker,MonoidHom.range_eq_top.mpr sur,Subgroup.card_top,
    Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units_eq_totient,
    Nat.totient_prime p.property, linear_order] at h
  apply Nat.mul_right_cancel (Nat.sub_pos_of_lt p.property.one_lt)
  rw [h, mul_comm p.val, mul_assoc, Nat.mul_sub p.val p.val 1, mul_one, ← sq]

theorem delta_le :
    Nat.card (Delta E p) ≤ p.val * (p.val^2 - 1) := by
  let _ := units_finite p
  exact (Subgroup.card_le_of_le (show Delta E p ≤ (D₀).ker from inf_le_right)).trans_eq
    (det_order E p)

theorem delta_full (hf : Function.Surjective (residual E p).asGroupHom) :
    Nat.card (Delta E p) = p.val * (p.val^2 - 1) := by
  rw [Delta,MonoidHom.range_eq_top.mpr hf,top_inf_eq]
  exact det_order E p

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.linear_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.det_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.delta_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Degree.delta_full

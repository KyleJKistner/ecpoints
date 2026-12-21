import Bridge.AllPlaces

/-!
A half-dimensional isotropic subspace in the actual local H¹
is its own orthogonal complement under the scalar-valued cup.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ECPoints.Curve
open Module
open scoped ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p

theorem self_perp (b : Coordinates p) (U : Submodule k (classesAt E p q))
    (isotropic : ∀ z ∈ U, ∀ y ∈ U, localPairing E p q b z y = 0)
    (half : finrank k (classesAt E p q) = 2 * finrank k U) (x : classesAt E p q) :
    x ∈ U ↔ ∀ y ∈ U, localPairing E p q b x y = 0 := by
  have := finite_at E p q
  let e := perfectAt E p q b (localLine p q).toLinearMap (localLine p q).injective
  have iso (z : classesAt E p q) (hz : ∀ y ∈ U, localPairing E p q b z y = 0) :
      e.toLinearMap z ∈ U.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro y hy
    change localLine p q (localPairing E p q b z y) = 0
    rw [hz y hy,map_zero]
  have inc : U.map e.toLinearMap ≤ U.dualAnnihilator := by
    rintro _ ⟨z,hz,rfl⟩
    exact iso z (isotropic z hz)
  have dim := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have h : finrank k (classesAt E p q) = finrank k U + finrank k U :=
    half.trans (two_mul _)
  have d := Nat.add_left_cancel (dim.trans h)
  have rank := (Submodule.equivMapOfInjective e.toLinearMap e.injective U).finrank_eq
  have eq := Submodule.eq_of_le_of_finrank_le inc (d.trans rank).le
  refine ⟨isotropic x,fun hx => ?_⟩
  have mem : e.toLinearMap x ∈ U.map e.toLinearMap := eq.symm ▸ iso x hx
  obtain ⟨z,hz,he⟩ := mem
  exact (e.injective he : z = x) ▸ hz

end ECPoints.Curve
#print axioms ECPoints.Curve.self_perp

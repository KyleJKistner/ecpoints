import Bridge.ThetaCochain

/-!
# Local Kummer self-duality for every rational elliptic curve

The theta cochain, followed by Hilbert 90, gives an actual continuous
primitive of the cup of two Kummer cocycles. This includes the coefficient
prime and bad reduction. For odd p the point index and Euler formula
give equality with the annihilator.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5600

namespace ECPoints.Curve
open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar ContinuousFibre ResidualRows KummerPreimage
open Filter Function
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "j" => Rat.castHom (QL q)
local notation "i" => localEmbed E p q

open ArithDual ArithDual.Audit
variable (b : Coordinates p)

theorem kummer_primitive (x y : placeCycles (localRep E p q) (𝓝))
    (hx : Principal (localAction E q) (i ∘ x.val))
    (hy : Principal (localAction E q) (i ∘ y.val)) :
    ∃ z, LC₁ (𝓝) z ∧ s1 (localScalar p q) z =
      cup11 (volume p b) (localRep E p q) x.val y.val := by
  obtain ⟨A,hA⟩ := hx
  obtain ⟨B,hB⟩ := hy
  obtain ⟨u,hu,hw⟩ := local_weil_coord E p q b
  let d := cup11 (volume p b) (localRep E p q) x.val y.val
  have hc (g h : GLoc q) :
      thetaCochain E p q A B x y g * (atPrime p q).act g (thetaCochain E p q A B x y h) /
        thetaCochain E p q A B x y (g*h) = Base.root q p (u * d g h) :=
    (theta_cup E p q A B x y hA hB g h).trans (hw _ _)
  obtain ⟨z,hz,eq⟩ := (atPrime p q).descend_unit _ (theta_lc E p q A B x y)
    (fun g h => u * d g h) hc
  refine ⟨fun g => u⁻¹ * z g,?_,?_⟩
  · exact (IsLocallyConstant.iff_eventually_eq _).mp (hz.comp (u⁻¹ * ·))
  · funext g h
    change localScalar p q g * (u⁻¹ * z h) - u⁻¹ * z (g*h) + u⁻¹ * z g = d g h
    rw [scalar_at,mul_left_comm,← mul_sub,← mul_add]
    exact (congrArg (u⁻¹ * ·) (eq g h)).trans (inv_mul_cancel_left₀ hu _)

theorem kummer_isotropic (x : classesAt E p q) (hx : x ∈ kummerSpace E p q)
    (y : classesAt E p q) (hy : y ∈ kummerSpace E p q) :
    localPairing E p q b x y = 0 := by
  obtain ⟨a,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective x
  obtain ⟨c,rfl⟩ := (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective y
  rw [kummer_principal] at hx hy
  exact ((scalar_conditions p q).cls_zero
    (localCycle (local_lc E p q) (volume_sim E p q b) a c)).mpr
      (kummer_primitive E p q b a c hx hy)

theorem kummer_good :
    (kummerCondition E p q).Good (volume p b) (localScalar p q) :=
  (condition_good_iff E p q b _).mpr (kummer_isotropic E p q b)

theorem kummer_perp (hp : 3 ≤ p.val) (x : classesAt E p q) :
    x ∈ kummerSpace E p q ↔
      ∀ y ∈ kummerSpace E p q, localPairing E p q b x y = 0 :=
  self_perp E p q b _ (kummer_isotropic E p q b) (kummer_half E p q hp) x

end ECPoints.Curve

#print axioms ECPoints.Curve.kummer_primitive
#print axioms ECPoints.Curve.kummer_isotropic
#print axioms ECPoints.Curve.kummer_good
#print axioms ECPoints.Curve.kummer_perp

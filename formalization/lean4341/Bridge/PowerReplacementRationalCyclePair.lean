import Bridge.PowerReplacementRationalCycles

/-!
# A width-one event recognized by two fixed fields

The linear observation, the prescribed abelian side conditions and the
affine cocycle tuple may all be read through a common finite quotient.
Only their agreement on its kernel is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs
open Filter
open scoped Topology Classical
open ECPoints.Curve.Record OAI.NumberTheory.RankCircuits XL North Reef
open ECPoints.Exclusion.PrimeIdeals
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module IntermediateField NumberField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n : ℕ) {B : Type} [CommGroup B] (ψ : (ECPoints.Curve.Record.level p n).ker →* B)
    {m : ℕ} (z : Fin m → Cycle E p)
local notation "W₀" => (Fin m → Leaf p)
local notation "L₀" => residual E p
local notation "π₀" => MonoidHom.rangeRestrict (plane E p n ψ)

def capacity (p : Nat.Primes) (m : ℕ) := (p.val + 1) * p.val ^ (2*m)

variable {V : Type} [Group V] (r : ψ.ker →* V) (R : V → Prop) (test : Bool)

theorem hide_common (hide : ∀ g ∈ r.ker, (L₀) g.val.val = 1 ∧ values E p z g.val.val = 0) :
    let _ := move E p n ψ z
    r.ker ≤ ECPoints.Exclusion.PrimeIdeals.Affine.common (π₀) (W₀) := by
  let _ := move E p n ψ z
  change r.ker ≤ ECPoints.Exclusion.PrimeIdeals.Affine.common (π₀) (W₀)
  intro g hg
  obtain ⟨he,hv⟩ := hide g hg
  apply (ECPoints.Exclusion.PrimeIdeals.Affine.common_iff (π₀) (W₀) g).mpr
  refine ⟨(plane_one E p n ψ g).mpr he,?_⟩
  intro x
  funext i
  change (L₀) g.val.val (x i) - values E p z g.val.val i = x i
  rw [he,Module.End.one_apply,hv,Pi.zero_apply,sub_zero]

def cycleTest (restrict : ∀ y, R y → ∃ g, r g = y)
    (hide : ∀ g ∈ r.ker, (L₀) g.val.val = 1 ∧ values E p z g.val.val = 0)
    (event : ∀ g, R (r g) ↔ width p ((L₀) g.val.val) = 1 ∧
      (test = true → Vanish E p z g.val.val))
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) : OrbitTest R (capacity p m) := by
  let i : Sylow p.val (plane E p n ψ).range := Classical.choice Sylow.nonempty
  cases test
  · refine linearTest p (π₀) (plane_size E p n ψ) r R _ restrict
      (plane E p n ψ).rangeRestrict_surjective ?_ ?_ ?_ i
    · exact fun g hg => (plane_one E p n ψ g).mpr (hide g hg).1
    · intro g
      rw [event,plane_width]
      simp only [Bool.false_eq_true,false_implies,and_true]
    · exact Nat.le_mul_of_pos_right _ (pow_pos p.property.pos _)
  · let _ := move E p n ψ z
    refine affineTest p (π₀) (plane_size E p n ψ) r R _ restrict (W₀)
      (transport E p n ψ z hp hi hz) (hide_common E p n ψ z r hide) ?_ ?_ i 0
    · intro g
      rw [event,plane_width]
      simp only [true_implies]
      exact and_congr Iff.rfl (fixed_iff E p n ψ z g).symm
    · rw [capacity,tuple_card,Fintype.card_fin]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.hide_common
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.cycleTest

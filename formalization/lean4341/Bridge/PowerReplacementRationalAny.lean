import Bridge.PowerReplacementRationalLine
import Bridge.PowerReplacementRationalBasis

/-!
# Two fields for arbitrary prior classes

The original recording quotient is unchanged. A subtuple selected once
for all places controls the vanishing condition. No linear independence
assumption on the supplied data is necessary.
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
variable {V : Type} [Group V] (r : ψ.ker →* V) (R : V → Prop) (test : Bool)

variable (restrict : ∀ y, R y → ∃ g, r g = y)
    (hide : ∀ g ∈ r.ker, (residual E p) g.val.val = 1 ∧ values E p z g.val.val = 0)
    (event : ∀ g, R (r g) ↔ width p ((residual E p) g.val.val) = 1 ∧
      (test = true → Vanish E p z g.val.val))
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)


def cost (p : Nat.Primes) (m : ℕ) (check : Bool) :=
  (p.val + 1) * p.val ^ (if check then m else 0)

theorem cost_mono {b : ℕ} (hb : b ≤ m) :
    cost p b test ≤ cost p m test := by
  unfold cost
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right p.property.pos
  split <;> first | exact hb | exact Nat.le_refl _

theorem cost_independent (hz : LinearIndependent (ZMod p) (classes E p z)) :
    Nat.card (cycleTest E p n ψ z r R test restrict hide event hp hi hz).idx ≤
      cost p m test := by
  cases test
  · simp only [cost,Bool.false_eq_true,↓reduceIte,pow_zero,mul_one]
    exact sylow_count p (plane_size E p n ψ)
  · exact line_count E p n ψ z hp hi hz

def anyTest : OrbitTest R (cost p m test) := by
  let b := (subtuple E p z).choose
  have hb : b ≤ m := (subtuple E p z).choose_spec.1
  let j : Fin b → Fin m := (subtuple E p z).choose_spec.2.choose
  have hj : LinearIndependent (ZMod p) (classes E p (z ∘ j)) :=
    (subtuple E p z).choose_spec.2.choose_spec.1
  have ev (g : ψ.ker) : R (r g) ↔ width p ((residual E p) g.val.val) = 1 ∧
      (test = true → Vanish E p (z ∘ j) g.val.val) := by
    have e : Vanish E p z g.val.val ↔ Vanish E p (z ∘ j) g.val.val :=
      (subtuple E p z).choose_spec.2.choose_spec.2 _
    rw [event,e]
  have hd (g : ψ.ker) (hg : g ∈ r.ker) :
      (residual E p) g.val.val = 1 ∧ values E p (z ∘ j) g.val.val = 0 :=
    ⟨(hide g hg).1,funext fun i => congrFun (hide g hg).2 (j i)⟩
  let Q := cycleTest E p n ψ (z ∘ j) r R test restrict hd ev hp hi hj
  have cap : Nat.card Q.idx ≤ cost p m test :=
    (cost_independent E p n ψ (z ∘ j) r R test restrict hd ev hp hi hj).trans
      (cost_mono p test hb)
  exact { Q with cap := cap }

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.cost_mono
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.cost_independent
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Pairs.anyTest

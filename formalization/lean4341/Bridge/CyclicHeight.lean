import Bridge.CyclicFields
import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Comparing cyclic fields in conductor and discriminant order

The conductor–discriminant formula is an explicit input. The sample
equality and the transport of every top-field expectation are exact
at each nonnegative cutoff.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace ECPoints.Conductor.Fields
open ECPoints.Statement OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable (p : Nat.Primes)

def discriminant (F : IntermediateField ℚ QB) : ℕ :=
  if _ : NumberField F then (NumberField.discr F).natAbs else 0

def discSample (H : ℝ) : Set (IntermediateField ℚ QB) :=
  {F | hasGroup (Multiplicative (ZMod p.val)) F ∧ (discriminant F : ℝ) ≤ H}

/-- The classical arithmetic formula, separated from the measure comparison. -/
def ConductorDiscriminant : Prop :=
  ∀ F : IntermediateField ℚ QB, hasGroup (Multiplicative (ZMod p.val)) F →
    discriminant F = kwConductor F ^ (p.val - 1)

theorem degree_pos : 0 < p.val - 1 := Nat.sub_pos_of_lt p.property.one_lt

theorem cutoff (formula : ConductorDiscriminant p) {X : ℝ} (hx : 0 ≤ X) :
    sample (Multiplicative (ZMod p.val)) X = discSample p (X^(p.val-1)) := by
  ext F
  rw [mem_sample]
  refine and_congr_right fun h => ?_
  rw [formula F h,Nat.cast_pow]
  constructor
  · exact fun he => pow_le_pow_left₀ (Nat.cast_nonneg _) he _
  · exact fun he => le_of_not_gt fun hlt =>
      (pow_lt_pow_left₀ hlt hx (degree_pos p).ne').not_ge he

theorem transfer (formula : ConductorDiscriminant p) {X : ℝ} (hx : 0 ≤ X)
    (hfin : (MarkedSpace (Multiplicative (ZMod p.val)) X).Finite)
    (f : IntermediateField ℚ QB → ℝ) :
    uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X) (f ∘ fixedField) =
      uniformExpect (discSample p (X^(p.val-1))) f := by
  rw [expect hfin,cutoff p formula hx]

end ECPoints.Conductor.Fields
#print axioms ECPoints.Conductor.Fields.cutoff
#print axioms ECPoints.Conductor.Fields.transfer

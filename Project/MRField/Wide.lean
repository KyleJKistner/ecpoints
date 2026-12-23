import MRField.SlotScale
import MRField.Varying

/-!
# Discharge the uniform estimates at every growing scale
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Frobenius
theorem wide (K : IntermediateField ℚ ℂ) [NumberField K] [IsTotallyComplex K]
    (n : ℕ) [NeZero n] {H : ℝ} {J : ℕ} (hh : 2 ≤ H) (hj : 0 < J) :
    Wide K n H J := by
  intro W hw
  exact varying K n hh hj hw

end Sites
end MRField
#print axioms MRField.Sites.wide

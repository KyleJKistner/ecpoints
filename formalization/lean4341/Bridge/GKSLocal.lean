import Bridge.GKSSupport
import Bridge.SylowOrdinary
import Bridge.LocalCyclic

import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# Actual local fields and reciprocity for the enlarged Tate line

Identify the Tate line and the actual base field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 90000
set_option maxRecDepth 8200

namespace ECPoints.Global.Arithmetic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Selmer Primitive Boundary
open Function Procyclic ECPoints.Local.Unramified
open ScalarRealization
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open scoped Topology
attribute [local instance] factInterp

variable {K : IntermediateField ℚ ℂ} [NumberField K] {S T : Set (FinPlace K)}
variable {p : Nat.Primes} (i : S ⊆ T)
  (hs : ∀ v ∉ S, ¬v.resPrime.val ∣ p.val) (ht : ∀ v ∉ T, ¬v.resPrime.val ∣ p.val)

abbrev base (p : Nat.Primes) (v : FinPlace K) :
    ECPoints.Local.FieldBase p v.resPrime.val (localGal K (pointAt v)) :=
  LocalCyclic.base K p (pointAt v)

theorem agree (v : FinPlace K) (g : localGal K (pointAt v)) :
    quotientTate S p hs (quotientLoc S (pointAt v) g) = ((base p v).w g).val := by
  have e := LocalCyclic.line_apply K p (pointAt v) g 1
  change ((base p v).w g).val * 1 = quotientTate S p hs (quotientLoc S (pointAt v) g) * 1 at e
  simpa only [mul_one] using e.symm

theorem projection_mk :
    (projection i).comp (QuotientGroup.mk' (ramKernel T)) = QuotientGroup.mk' (ramKernel S) := rfl

theorem projection_tate :
    (quotientTate S p hs).comp (projection i) = quotientTate T p ht := by
  apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective (ramKernel T))).mp
  rw [MonoidHom.comp_assoc,projection_mk,quotientTate_comp,quotientTate_comp]

theorem enlargedConditions :
    Conditions ((quotientTate S p hs).comp (projection i)) (𝓝) :=
  by
    have ht' : ∀ v ∉ T, ¬v.resPrime.val ∣ p.val := fun v h => hs v (fun a => h (i a))
    rw [projection_tate i hs ht']
    exact quotientConditions T ht'

include hs in
theorem away (M : Marks S) (v : T) (hv : v ∉ Set.range (support i M).old) :
    (base p v.val).deg = 0 := by
  have ne : p.val ≠ v.val.resPrime.val := fun e =>
    hs v.val (outside i v hv) (dvd_of_eq e.symm)
  exact ite_eq_right ne

end ECPoints.Global.Arithmetic

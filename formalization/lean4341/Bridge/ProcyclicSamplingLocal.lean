import Bridge.ProcyclicSamplingZero
import Bridge.UnramifiedRecord

/-!
# The finite vanishing test is exactly simultaneous localization to zero

The test uses the chosen arithmetic Frobenius lift, is invariant under
global conjugation and works for a nonidentity unipotent as well as
identity. Only unramifiedness is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A B ι : Type*} [CommGroup A] [CommGroup B] (χ : GQ →* A)
local notation "L" => residual E p
local notation "V" => Leaf p

variable (q : Nat.Primes) (z : ι → Cycle E p)

theorem vanish_iff_restrict
    (hρ : ∀ g ∈ inertia q, (L) (loc q g) = 1)
    (hu : ∀ i, UnramClass E p q (z i)) :
    Vanish E p z (loc q (frob q)) ↔
      ∀ i, restrictAt E p q (classes E p z i) = 0 := by
  apply forall_congr'
  intro i
  obtain ⟨w,hw⟩ := hu i
  have van : ∀ g ∈ inertia q, (restrictedCycle E p q (z i)).val g = 0 := by
    intro g hg
    change (z i).val (loc q g) = 0
    rw [hw g hg,hρ g hg,Module.End.one_apply,sub_self]
  unfold classes
  rw [restrictAt_mk,unramified_zero_iff p q (local_constant E p q) _ van]
  refine ⟨fun ⟨v,h⟩ => ⟨v,?_,h⟩,fun ⟨v,_,h⟩ => ⟨v,h⟩⟩
  intro g hg
  change (L) (loc q g) v = v
  rw [hρ g hg,Module.End.one_apply]


theorem localization_test (hne : q ≠ p) (hq : Ramification.Good E q)
    (hu : ∀ i, restrictAt E p q (classes E p z i) ∈ unramifiedAt E p q)
    (a : GQ) :
    Vanish E p z (a * loc q (frob q) * a⁻¹) ↔
      ∀ i, restrictAt E p q (classes E p z i) = 0 := by
  rw [vanish_conj]
  exact vanish_iff_restrict E p q z (fun _ hg => residual_unram E p q hne hq hg)
    (fun i => (restrictAt_unramified E p q (z i)).mp (hu i))

theorem localization_width (hne : q ≠ p) (hq : Ramification.Good E q) :
    width p ((L) (loc q (frob q))) = Module.finrank (ZMod p) (unramifiedAt E p q) :=
  (unramified_good_frob E p q hne hq).symm

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.vanish_iff_restrict
#print axioms ECPoints.Curve.Sampling.localization_test
#print axioms ECPoints.Curve.Sampling.localization_width

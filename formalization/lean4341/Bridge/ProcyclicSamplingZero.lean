import Bridge.ProcyclicSamplingFibre

/-!
# The zero test and its invariance under conjugation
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

variable (z : ι → Cycle E p)

/-- The criterion works in every width. -/
def Vanish (g : GQ) : Prop :=
  ∀ i : ι, ∃ w : V, (L) g w - w = values E p z g i

lemma readTuple_zero (g : GQ) :
    readTuple p ((L) g) (values E p z g) = 0 ↔ Vanish E p z g := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change (LinearMap.range ((L) g - 1)).mkQ (values E p z g i) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,LinearMap.mem_range]
  rfl

lemma vanish_of_conj (a g : GQ) (h : Vanish E p z g) :
    Vanish E p z (a*g*a⁻¹) := by
  intro i
  obtain ⟨w,hw⟩ := h i
  let t := a*g*a⁻¹
  have ht : t*a = a*g := inv_mul_cancel_right _ _
  have hr : (L) t ((L) a w) = (L) a ((L) g w) := by
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,ht]
  have hv := values_mul E p z t a i
  rw [ht,values_mul,← hw,map_sub] at hv
  refine ⟨(L) a w - values E p z a i,?_⟩
  change (L) t _ - _ = values E p z t i
  rw [map_sub,hr,eq_sub_iff_add_eq.mpr hv.symm]
  abel


theorem vanish_conj (a g : GQ) :
    Vanish E p z (a*g*a⁻¹) ↔ Vanish E p z g := by
  refine ⟨fun h => ?_,vanish_of_conj E p z a g⟩
  have ht := vanish_of_conj E p z a⁻¹ _ h
  rwa [show a⁻¹ * (a*g*a⁻¹) * a⁻¹⁻¹ = g by group] at ht

theorem vanish_iff_zero (g : GQ) (hr : (L) g = 1) :
    Vanish E p z g ↔ values E p z g = 0 := by
  unfold Vanish
  rw [funext_iff]
  simp [hr,eq_comm]


end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.readTuple_zero
#print axioms ECPoints.Curve.Sampling.vanish_conj
#print axioms ECPoints.Curve.Sampling.vanish_iff_zero

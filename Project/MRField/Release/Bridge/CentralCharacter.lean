import MRField.Release.Bridge.CentralSplit
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Prime-field characters of locally split central extensions

The roots-of-unity coordinates can be chosen arbitrarily here. The
Galois group of the field used in the vanishing test fixes them all.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4200
namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Topology Filter Subgroup

def rootEquiv (m : ℕ) [NeZero m] : Multiplicative (ZMod m) ≃* rootsOfUnity m qbar := by
  refine mulEquivOfCyclicCardEq ?_
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar m
  exact (Nat.card_zmod m).trans hz.card_rootsOfUnity.symm

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem locally_constant_of_one {M : Type} [Group M] (α : E →* M)
    (he : ∀ᶠ g in 𝓝 (1 : E), α g = 1) : IsLocallyConstant α := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have ht : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa using (continuous_id'.const_mul x⁻¹).tendsto x
  filter_upwards [ht.eventually he] with y hy
  rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hy

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  (P : E →* GQ) {m : ℕ} [Finite P.ker]

theorem character_lift (pc : Continuous P) (ran : P.range = GK K)
    (cen : P.ker ≤ center E) (χ : P.ker →* Multiplicative (ZMod m))
    (hi : Complex.I ∈ K) (hm : ∀ z : ℂ, z^m = 1 → z ∈ K)
    (hp : m.Prime)
    (loc : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (ι : qbar →+* Qpbar ℓ), SplitsAt P K ι) :
    ∃ α : E →* Multiplicative (ZMod m), IsLocallyConstant α ∧
      ∀ k : P.ker, α k = χ k := by
  let : NeZero m := ⟨hp.ne_zero⟩
  let e := rootEquiv m
  obtain ⟨α,he,ha⟩ := central_lift P pc ran cen (e.toMonoidHom.comp χ) hi hm hp loc
  refine ⟨e.symm.toMonoidHom.comp α,locally_constant_of_one _ ?_,fun k => ?_⟩
  · filter_upwards [he] with g hg
    rw [MonoidHom.comp_apply,hg,map_one]
  · simp only [MonoidHom.comp_apply,ha,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]

end ECPoints.Global

#print axioms ECPoints.Global.character_lift

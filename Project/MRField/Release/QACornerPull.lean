import MRField.Release.QACornerAdic
import MRField.Release.ScoutLocalMap

/-!
# The local pullback reaches every automorphism of the completion

This direction is needed to *recover* geometric finite tests from
local cochains on the arithmetic decomposition group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7200
namespace QACorner
open MRScout MRScout.PlaceMap OAI.NumberTheory.Transcendence Arith Arith.Local
open Function
variable (J : IntermediateField ℚ ℂ) [NumberField J] {ℓ : ℕ} [Fact ℓ.Prime]
    (e : qbar →+* Qpbar ℓ)
local notation "v" => finPlace J e
local notation "E" => SAV.Place.Completion (PlaceMap.place J e)
local notation "L" => Qpbar ℓ
local notation "F" => localField J e
local notation "t" => PlaceMap.top J e

theorem onto_base (x : ↥F) : ∃ y : E, PlaceMap.base J e y = x.val := by
  obtain ⟨z,hz⟩ := (completionEquiv J e).surjective x
  obtain ⟨y,hy⟩ := onto_bridge v z
  refine ⟨y,?_⟩
  change (completionEquiv J e (Adic.bridge v y)).val = x.val
  rw [hy,hz]

theorem bijective_over {k B C : Type} [Field k] [Field B] [Field C] [IsAlgClosed B]
    [Algebra k C] [Algebra.IsIntegral k C] (u : B →+* C)
    (h : ∀ x : k, ∃ y, u y = algebraMap k C x) : Bijective u := by
  choose f hf using h
  let i : k →+* B := {
    toFun := f
    map_zero' := u.injective (by rw [hf,map_zero,map_zero])
    map_one' := u.injective (by rw [hf,map_one,map_one])
    map_add' := fun a b => u.injective (by rw [hf,map_add,map_add,hf,hf])
    map_mul' := fun a b => u.injective (by rw [hf,map_mul,map_mul,hf,hf]) }
  let := i.toAlgebra
  let := u.toAlgebra
  let : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq (fun x => (hf x).symm)
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  intro x
  exact IsIntegral.tower_top (A := B) (Algebra.IsIntegral.isIntegral (R := k) x)

theorem top_bijective : Bijective t := by
  apply bijective_over (k := ℚ_[ℓ])
  intro x
  obtain ⟨y,hy⟩ := onto_base J e (algebraMap ℚ_[ℓ] F x)
  exact ⟨algebraMap E _ y,(PlaceMap.top_spec J e y).trans hy⟩

theorem pull_surjective : Surjective (PlaceMap.pull J e) := by
  intro σ
  let w := RingEquiv.ofBijective t (top_bijective J e)
  let g := w.symm.trans (σ.toRingEquiv.trans w)
  have comp (x) : g (t x) = t (σ x) := by
    change w (σ (w.symm (w x))) = w (σ x)
    rw [RingEquiv.symm_apply_apply]
  have fix (x : ↥F) : g x.val = x.val := by
    obtain ⟨y,hy⟩ := onto_base J e x
    rw [← hy,← PlaceMap.top_spec,comp,AlgEquiv.commutes]
  let a : GQp ℓ := { g with commutes' := fun x => fix (algebraMap ℚ_[ℓ] F x) }
  have ha : a ∈ localGal J e := by
    rw [← fixingSubgroup_localField,IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => fix ⟨x,hx⟩
  refine ⟨⟨a,ha⟩,?_⟩
  ext x
  apply (t).injective
  rw [PlaceMap.pull_spec]
  exact comp x

end QACorner
#print axioms QACorner.onto_base
#print axioms QACorner.top_bijective
#print axioms QACorner.pull_surjective

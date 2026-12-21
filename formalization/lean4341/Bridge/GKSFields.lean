import Bridge.GKSLocal
import Bridge.CyclicHyperplane
import Bridge.DetectionClasses

/-!
# Actual local fields and reciprocity for the enlarged Tate line

Use the cyclic invariant at the actual localized Tate line.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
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

include ht in
theorem scalar_data [Fintype T] (odd : 2 < p.val) (M : Marks T)
    (χ : GKS T →* ZMod p) (e : χ = quotientTate T p ht) (H : Conditions χ (𝓝)) :
    ∃ (L : ∀ v, Conditions (χ.comp ((sites M).loc v)) (𝓝))
      (I : ∀ v, (L v).H2 →ₗ[ZMod p] ZMod p),
      (∀ v, Injective (I v)) ∧
      ∀ a : H.H2, ∑ v, I v (ScalarRealization.res ((sites M).loc v) H (L v)
        ((Procyclic.places T).cont v) a) = 0 := by
  subst χ
  obtain ⟨I,hi,h⟩ := Cyclic.scalar_reciprocity T ht odd
  exact ⟨localConditions T ht,I,hi,h⟩

local notation "B" => (⊥ : IntermediateField ℚ ℂ)

theorem rational_degree (v : FinPlace B) :
    (base p v).deg = if p = v.resPrime then 1 else 0 := by
  rw [ECPoints.Local.FieldBase.deg]
  change (if p.val = v.resPrime.val then ((localGal B (pointAt v)).subtype.range).index else 0) = _
  rw [Subgroup.range_subtype,localGal_bot,Subgroup.index_top]
  by_cases h : p = v.resPrime
  · rw [ite_eq_left h,ite_eq_left (congrArg Subtype.val h)]
  · rw [ite_eq_right h,ite_eq_right (fun e => h (Subtype.ext e))]

theorem degree_sum {R : Set (FinPlace B)} [Fintype R]
    (hr : ∀ v ∉ R, ¬v.resPrime.val ∣ p.val) : ∑ v : R, (base p v.val).deg = 1 := by
  classical
  obtain ⟨v,hv⟩ := (FinPlace.botEquiv.surjective p)
  have hv' : v.resPrime = p := hv
  have mem : v ∈ R := by
    by_contra h
    exact hr v h (dvd_of_eq (congrArg Subtype.val hv'))
  rw [Finset.sum_eq_single (⟨v,mem⟩ : R),rational_degree,ite_eq_left (Eq.symm hv')]
  · intro w _ hw
    rw [rational_degree,ite_eq_right]
    exact fun h => hw (Subtype.ext (FinPlace.botEquiv.injective (h.symm.trans hv'.symm)))
  · simp

end ECPoints.Global.Arithmetic

#print axioms ECPoints.Global.Arithmetic.scalar_data
#print axioms ECPoints.Global.Arithmetic.degree_sum

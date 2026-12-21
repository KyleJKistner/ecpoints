import Bridge.ProcyclicPrimeCount
import Bridge.CurveInertia

/-!
# An event obtained by subtracting two identity classes

For finite Galois fields R ≤ M, an element of Gal(M/ℚ) restricting trivially
to R but nontrivially to M occupies the difference between the two identity
proportions. No independence hypothesis is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North
open Selmer.Support
open scoped Classical Topology
open ECPoints.Curve.Record ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open IntermediateField

section Group
variable {A B : Type*} [Group A] [Group B] [Finite A]

theorem kernel_portion (f : A →* B) (hf : Function.Surjective f) (P : A → Prop)
    (hP : ∀ a, P a ↔ f a = 1 ∧ a ≠ 1) :
    portionOf P + portionOf (fun a : A => a = 1) = portionOf (fun b : B => b = 1) := by
  have hd : Disjoint P (fun a => a = 1) := by
    intro Q h h' a ha
    exact ((hP a).mp (h a ha)).2 (h' a ha)
  have e : Nat.card {a // P a} + Nat.card {a : A // a = 1} = Nat.card f.ker := by
    rw [← Nat.card_sum]
    let u := subtypeOrEquiv P (fun a => a = 1) hd
    refine Nat.card_congr (u.symm.trans ((Equiv.refl _).subtypeEquiv ?_))
    intro a
    change (P a ∨ a = 1) ↔ f a = 1
    rw [hP]
    by_cases ha : a = 1
    · simp [ha]
    · simp [ha]
  have ec : Nat.card B * Nat.card f.ker = Nat.card A := by
    simpa only [Subgroup.index_ker,MonoidHom.range_eq_top.mpr hf,Subgroup.card_top]
      using f.ker.index_mul_card
  have hc : (Nat.card f.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [portionOf,portionOf,portionOf,← add_div,← Nat.cast_add,e,← ec,Nat.cast_mul]
  simp only [Nat.card_unique,Nat.cast_one]
  field_simp

end Group

variable (R M : IntermediateField ℚ QB)
    [NumberField R] [NumberField M] [IsGalois ℚ R] [IsGalois ℚ M]
    (le : R ≤ M) (P : Gal(M/ℚ) → Prop)
    (hP : ∀ g : GQ, P (AlgEquiv.restrictNormalHom M g) ↔
      g ∈ R.fixingSubgroup ∧ g ∉ M.fixingSubgroup)

omit [NumberField R] in
include le hP in
theorem event_portion :
    portionOf P + portionOf (fun a : Gal(M/ℚ) => a = 1) =
      portionOf (fun b : Gal(R/ℚ) => b = 1) := by
  let m := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := QB) M
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := QB) R
  have sur : Function.Surjective m := AlgEquiv.restrictNormalHom_surjective QB
  have em : m.ker = M.fixingSubgroup := IntermediateField.restrictNormalHom_ker M
  have er : r.ker = R.fixingSubgroup := IntermediateField.restrictNormalHom_ker R
  have he : m.ker ≤ r.ker := by rw [em,er]; exact fixingSubgroup_antitone le
  let f := m.liftOfSurjective sur ⟨r,he⟩
  have comp (g : GQ) : f (m g) = r g :=
    m.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv sur) ⟨r,he⟩ g
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨g,eg⟩ := (show Function.Surjective r from AlgEquiv.restrictNormalHom_surjective QB) a
    exact ⟨m g,(comp g).trans eg⟩
  refine kernel_portion f hf P ?_
  intro a
  obtain ⟨g,rfl⟩ := sur a
  rw [comp,← MonoidHom.mem_ker,ne_eq,← MonoidHom.mem_ker,em,er]
  exact hP g

omit [NumberField R] [NumberField M] in
include hP in
theorem event_at (q : Nat.Primes) :
    P (atPrime M q) ↔ atPrime R q = 1 ∧ atPrime M q ≠ 1 := by
  have h := hP (loc q (frob q))
  simp only [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker] at h
  exact h

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.kernel_portion
#print axioms ECPoints.Exclusion.Sparse.event_portion
#print axioms ECPoints.Exclusion.Sparse.event_at

import MRField.Release.QACornerPull

/-! At an infinite place the local absolute Galois group has order at
most two. We use the real and complex completion equivalences. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
namespace QACorner
open Function NumberField NumberField.InfinitePlace
variable {K : Type} [Field K] [NumberField K]

theorem two_automorphisms {E : Type} [Field E] (u : E →+* ℂ)
    (h : ∀ x : ℝ, ∃ y, u y = algebraMap ℝ ℂ x) :
    Finite (SAV.GK E) ∧ Nat.card (SAV.GK E) ≤ 2 := by
  let := u.toAlgebra
  let i : AlgebraicClosure E →ₐ[E] ℂ := IsAlgClosed.lift
  have cover : ∀ x : ℝ, ∃ y, i.toRingHom y = algebraMap ℝ ℂ x := by
    intro x
    obtain ⟨y,hy⟩ := h x
    exact ⟨algebraMap E _ y,(i.commutes y).trans hy⟩
  let w := RingEquiv.ofBijective i.toRingHom (bijective_over _ cover)
  let F (g : SAV.GK E) : ℂ →ₐ[ℝ] ℂ := {
    (w.symm.trans (g.toRingEquiv.trans w)).toRingHom with
    commutes' := by
      intro x
      obtain ⟨y,hy⟩ := h x
      have hy' : w (algebraMap E _ y) = algebraMap ℝ ℂ x := (i.commutes _).trans hy
      change w (g (w.symm (algebraMap ℝ ℂ x))) = algebraMap ℝ ℂ x
      rw [← hy',RingEquiv.symm_apply_apply,AlgEquiv.commutes] }
  have inj : Injective F := by
    intro a b eq
    ext x
    have e := DFunLike.congr_fun eq (w x)
    change w (a (w.symm (w x))) = w (b (w.symm (w x))) at e
    rw [RingEquiv.symm_apply_apply] at e
    exact w.injective e
  exact ⟨Finite.of_injective F inj,(Nat.card_le_card_of_injective F inj).trans
    ((card_algHom_le_finrank ℝ ℂ ℂ).trans_eq Complex.finrank_real_complex)⟩

theorem arch_order (v : InfinitePlace K) :
    Finite (SAV.GK (SAV.Place.infinite v).Completion) ∧
      Nat.card (SAV.GK (SAV.Place.infinite v).Completion) ≤ 2 := by
  change Finite (SAV.GK v.Completion) ∧ Nat.card (SAV.GK v.Completion) ≤ 2
  rcases v.isReal_or_isComplex with r|c
  · let e := Completion.ringEquivRealOfIsReal r
    refine two_automorphisms ((algebraMap ℝ ℂ).comp e.toRingHom) (fun x => ⟨e.symm x,?_⟩)
    exact congrArg (algebraMap ℝ ℂ) (e.apply_symm_apply x)
  let e := Completion.ringEquivComplexOfIsComplex c
  exact two_automorphisms e.toRingHom (fun x => e.surjective _)

end QACorner
#print axioms QACorner.two_automorphisms
#print axioms QACorner.arch_order

import MRField.Release.QAInterpDetection
import OAI.NumberTheory.ShaAV.Place.Extension

/-! Localize the restriction along *any* lift to a completion.
The two libraries normalize the finite absolute value differently,
but have equivalent completion fields and conjugate pointed subgroups. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace QAInterp
open MRField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local NumberField
open scoped Classical

theorem closure_model {L E : Type} [Field L] [Field E] (F C : Type) [Field F] [Field C]
    [Algebra F C] [IsAlgClosure F C] [Algebra F E] [FiniteDimensional F E] (e : L ≃+* E) :
    ∃ u : AlgebraicClosure L ≃+* C, ∀ g : SAV.GK L, ∃ σ : Gal(C/F), ∀ x, u (g x) = σ (u x) := by
  let _ : Algebra F L := (e.symm.toRingHom.comp (algebraMap F E)).toAlgebra
  let f : L →ₐ[F] E := { e.toRingHom with commutes' := fun x => e.apply_symm_apply _ }
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.of_injective f f.injective
  have : IsAlgClosure F (AlgebraicClosure L) :=
    ⟨inferInstance,Algebra.IsAlgebraic.trans F L _⟩
  let u := IsAlgClosure.equiv F (AlgebraicClosure L) C
  refine ⟨u.toRingEquiv,fun g => ⟨u.autCongr (g.restrictScalars F),fun x => ?_⟩⟩
  change u (g x) = u (g (u.symm (u x)))
  rw [AlgEquiv.symm_apply_apply]

variable {k J : Type} [Field k] [NumberField k] [Field J] [NumberField J] [Algebra k J]

theorem finite_equiv (v : FinPlace J) :
    Nonempty ((SAV.Place.finite v).Completion ≃+* v.place.Completion) := by
  let w := SAV.Place.finite v
  obtain ⟨e,_,_,_⟩ := OAI.NumberTheory.StrongArtin.equiv_extend_field
    (algebraMap J w.Completion) (algebraMap J v.place.Completion)
    (SAV.Place.denseRange_completionMap w) v.place.denseRange_algebraMap
    (fun x => by
      rw [Place.norm_algebraMap,Place.abv_fin,
        ← pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne',v.abv_pow_deg,
        FinPlace.mathlib,FinitePlace.equivHeightOneSpectrum_symm_apply]
      rfl)
  exact ⟨e⟩

theorem finite_model (v : FinPlace J) :
    ∃ u : AlgebraicClosure (SAV.Place.finite v).Completion ≃+* Qpbar v.resPrime.val,
      ∀ g : SAV.GK (SAV.Place.finite v).Completion, ∃ σ : GQp v.resPrime.val,
        ∀ x, u (g x) = σ (u x) := by
  let a : PPlace J v.resPrime.val := ⟨v,rfl⟩
  obtain ⟨e⟩ := finite_equiv v
  exact closure_model (E := a.place.Completion) ℚ_[v.resPrime.val] (Qpbar v.resPrime.val) e

theorem finite_region (v : FinPlace J) (f : SAV.Lift k k (SAV.Place.finite v).Completion) :
    ∃ ι : qbar →+* Qpbar v.resPrime.val, ∀ g, Arch.group k (f.res g) ∈
      decompAt (Arch.number k) ι := by
  obtain ⟨u,hu⟩ := finite_model v
  let ι := u.toRingHom.comp (f.top.toRingHom.comp (Arch.iso k).symm.toRingHom)
  refine ⟨ι,fun g => ?_⟩
  obtain ⟨σ,hσ⟩ := hu g
  have he : resQ ι σ = (Arch.group k (f.res g)).val := by
    apply AlgEquiv.ext
    intro x
    apply ι.injective
    rw [resQ_apply]
    change σ (u (f.top ((Arch.iso k).symm x))) =
      u (f.top ((Arch.iso k).symm (Arch.iso k (f.res g ((Arch.iso k).symm x)))))
    rw [AlgEquiv.symm_apply_apply,f.res_spec,hσ]
  have hs : σ ∈ localGal (Arch.number k) ι :=
    (mem_localGal ..).mpr (he.symm ▸ (Arch.group k (f.res g)).prop)
  exact ⟨⟨σ,hs⟩,Subtype.ext he⟩

theorem finite_factors (D : Marks k) (v : FinPlace J)
    (f : SAV.Lift k k (SAV.Place.finite v).Completion) :
    ∃ w : Site k, w.resPrime = v.resPrime ∧ Factors f D w := by
  obtain ⟨ι,hi⟩ := finite_region v f
  let w := finPlace (Arch.number k) ι
  obtain ⟨a,ha⟩ := exists_conjFrob (ι := ι) (D.above w).symm
  refine ⟨w,Subtype.ext (resPrime_finPlace _ _),(Arch.group k).symm a,fun g => ?_⟩
  change Arch.group k _ ∈ decompAt (Arch.number k) (D.emb w)
  rw [map_mul,map_mul,map_inv,MulEquiv.apply_symm_apply]
  exact (ha.decomp _).mp (hi g)

open InfinitePlace.Completion in
theorem infinite_model (v : InfinitePlace J) :
    ∃ u : AlgebraicClosure (SAV.Place.infinite v).Completion ≃+* ℂ,
      ∀ g : SAV.GK (SAV.Place.infinite v).Completion, ∃ σ : Gal(ℂ/ℝ), ∀ x, u (g x) = σ (u x) := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  rcases v.isReal_or_isComplex with h|h
  · exact closure_model ℝ ℂ (ringEquivRealOfIsReal h)
  exact closure_model ℝ ℂ (ringEquivComplexOfIsComplex h)

theorem infinite_unique (v : InfinitePlace J)
    (g h : SAV.GK (SAV.Place.infinite v).Completion) (hg : g ≠ 1) (hh : h ≠ 1) : g = h := by
  obtain ⟨u,hu⟩ := infinite_model v
  have hu' (g : SAV.GK (SAV.Place.infinite v).Completion) (hg : g ≠ 1) (x) :
      u (g x) = Complex.conjAe (u x) := by
    obtain ⟨σ,hσ⟩ := hu g
    have e : σ.toAlgHom ≠ AlgHom.id ℝ ℂ := by
      intro e
      apply hg
      exact AlgEquiv.ext fun x =>
        u.injective ((hσ x).trans (DFunLike.congr_fun e _))
    exact (hσ x).trans (DFunLike.congr_fun ((Complex.real_algHom_eq_id_or_conj _).resolve_left e) _)
  exact AlgEquiv.ext fun x => u.injective ((hu' g hg x).trans (hu' h hh x).symm)

open Orbit
variable {A : SAV.AbVar k} {p t : ℕ} [Fact p.Prime]
  {φ : SAV.GK k →* Indices p t} {hc : IsLocallyConstant φ}
  {z : SAV.GK k → Change.fibre A p t k}

omit [NumberField k] in
theorem infinite_test (odd : Odd p) (v : InfinitePlace J)
    (f : SAV.Lift k k (SAV.Place.infinite v).Completion)
    (hz : (Change.model A φ hc).crossed z) (hk : ∀ g, p • z g = 0) :
    z ∈ Change.test A φ hc f := by
  let G := SAV.GK (SAV.Place.infinite v).Completion
  let ρ := Change.model A φ hc
  suffices ∃ y, ∀ g : G, ρ.boundary y (f.res g) = z (f.res g) by
    obtain ⟨y,hy⟩ := this
    refine ⟨Change.embed A p t f y,funext fun g => ?_⟩
    rw [← Change.map_boundary A f φ hc]
    exact congrArg (Change.embed A p t f) (hy g)
  have atOne (y) : ρ.boundary y (f.res 1) = z (f.res 1) := by
    rw [map_one,crossed_one hz,DiscreteAction.boundary,map_one,AddMonoid.End.one_apply,sub_self]
  by_cases h : ∃ g : G, g ≠ 1
  · obtain ⟨g,hg⟩ := h
    obtain ⟨n,hn⟩ := odd
    refine ⟨n • z (f.res g),fun u => ?_⟩
    by_cases hu : u = 1
    · subst u
      exact atOne _
    rw [infinite_unique v u g hu hg]
    have inv : g⁻¹ = g := infinite_unique v g⁻¹ g (inv_ne_one.mpr hg) hg
    have two : f.res g * f.res g = 1 := by
      rw [← map_mul,show g * g = 1 from (congrArg (· * g) inv.symm).trans (inv_mul_cancel g),map_one]
    have he := hz.2 (f.res g) (f.res g)
    rw [two,crossed_one hz] at he
    have ha : ρ.act (f.res g) (z (f.res g)) = - z (f.res g) :=
      neg_eq_of_add_eq_zero_right he.symm |>.symm
    have h0 : (2*n+1) • z (f.res g) = 0 :=
      (congrArg (fun a : ℕ => a • z (f.res g)) hn.symm).trans (hk _)
    rw [two_mul,add_smul,one_smul,add_smul] at h0
    rw [DiscreteAction.boundary,map_nsmul,ha,smul_neg]
    rw [sub_eq_add_neg,← neg_add]
    exact neg_eq_of_add_eq_zero_right h0
  refine ⟨0,fun u => ?_⟩
  rw [show u = 1 from Classical.byContradiction (fun hu => h ⟨u,hu⟩)]
  exact atOne _

end QAInterp
#print axioms QAInterp.closure_model
#print axioms QAInterp.finite_region
#print axioms QAInterp.finite_factors
#print axioms QAInterp.infinite_unique
#print axioms QAInterp.infinite_test

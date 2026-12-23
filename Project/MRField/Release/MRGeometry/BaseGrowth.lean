import MRField.Orbit
import MRField.Arch

/-! # Transfer point growth at each character, without reordering any fields -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5700
namespace MRGeometry.Base
open MRField SAV OAI.NumberTheory.Transcendence.Arith
open scoped Classical
variable {k K : Type} [Field k] [Field K] [NumberField k] [NumberField K]
    {A : AbVar k} {B : AbVar K} (η : SAV.GK K ≃ₜ* SAV.GK k)
    (e : Geom B ≃+ Geom A)
    (act : ∀ g x, e (B.act g x) = A.act (η g) (e x))

def pull : Character k ≃* Character K where
  toFun χ := χ.comp η.toMulEquiv.toMonoidHom η.continuous
  invFun χ := χ.comp η.symm.toMulEquiv.toMonoidHom η.symm.continuous
  left_inv χ := CFT.Char.ext fun g => congrArg χ (η.apply_symm_apply g)
  right_inv χ := CFT.Char.ext fun g => congrArg χ (η.symm_apply_apply g)
  map_mul' _ _ := CFT.Char.ext fun _ => rfl

omit [NumberField k] [NumberField K] in
@[simp] theorem pull_order (χ : Character k) : orderOf (pull η χ) = orderOf χ :=
  orderOf_injective (pull η).toMonoidHom (pull η).injective χ

theorem all_fixed (A : AbVar k) (x : Geom A) :
    x ∈ basePoints A ↔ ∀ g : SAV.GK k, A.act g x = x := by
  constructor
  · rintro ⟨y,rfl⟩ g
    exact A.act_toClosure g y
  · exact A.descent x

include act in
theorem base_iff (x : Geom B) :
    e x ∈ basePoints A ↔ x ∈ basePoints B := by
  rw [all_fixed,all_fixed]
  constructor
  · intro h g
    exact e.injective ((act g x).trans (h (η g)))
  · intro h g
    obtain ⟨t,rfl⟩ := η.surjective g
    exact (act t x).symm.trans (congrArg e (h t))

include act in
theorem cut_iff (χ : Character k) (x : Geom B) :
    e x ∈ ptsAt A χ.cut ↔ x ∈ ptsAt B (pull η χ).cut := by
  rw [Orbit.overField,Orbit.overField]
  constructor
  · intro h g hg
    exact e.injective ((act g x).trans (h (η g) hg))
  · intro h g hg
    obtain ⟨t,rfl⟩ := η.surjective g
    exact (act t x).symm.trans (congrArg e (h t hg))

include act in
theorem stable_iff (χ : Character k) :
    Stable A χ.cut ↔ Stable B (pull η χ).cut := by
  rw [Stable,Stable,← equal_iff,← equal_iff]
  constructor
  · intro h
    ext x
    rw [← cut_iff η e act χ,← base_iff η e act,h]
  · intro h
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [cut_iff η e act χ,base_iff η e act,h]

include act in
theorem growth_iff (χ : Character k) :
    Growth A χ.cut ↔ Growth B (pull η χ).cut := by
  rw [Orbit.growth,Orbit.growth]
  constructor
  · rintro ⟨y,hy,hn⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    refine ⟨x,(cut_iff η e act χ x).mp hy,fun n p h => hn n p ?_⟩
    rw [← map_nsmul]
    exact (base_iff η e act _).mpr h
  · rintro ⟨x,hx,hn⟩
    refine ⟨e x,(cut_iff η e act χ x).mpr hx,fun n p h => hn n p ?_⟩
    apply (base_iff η e act _).mp
    rwa [map_nsmul]

end MRGeometry.Base
#print axioms MRGeometry.Base.pull_order
#print axioms MRGeometry.Base.stable_iff
#print axioms MRGeometry.Base.growth_iff

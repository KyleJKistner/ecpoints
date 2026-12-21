import Selmer.KummerControlColumns
import Selmer.PositiveQuotient
import Selmer.RowsGlobal

/-!
# Using the integral comparison with separately chosen finite charts

The basis columns of a finite two-term complex suffice to identify its
image. The residual primitive test for a chart follows as well. Integral
cup primitives reduce to the required continuous finite primitives.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerControl
open Filter Primitive Bar FibreSubgroup ContinuousFibre

variable {R T G X Y : Type*} [CommRing R] [AddCommGroup T] [Module R T] [Group G]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  {π : R} {L : G →* Module.End R T} {N : G → Filter G}
  {P : Submodule R (H π L N)} {A : Lattice π L N} {D : Presentation P X Y}
  {S V : Type*} [CommRing S] [AddCommGroup V] [Module S V]
  {L' : G →* Module.End S V} {m : ℕ} {ι J : Type*}

namespace Presentation.Lift
variable (U : D.Lift A) (Q : Level π m L L')

section Comparison
variable {X' Y' : Type*} [AddCommGroup X'] [Module S X'] [AddCommGroup Y'] [Module S Y']
  (e : Basis ι R X) (u : Basis J R Y) (e' : Basis ι S X') (u' : Basis J S Y')
  (a : X' →ₗ[S] V) (b : Y' →ₗ[S] (G → V)) (δ : X' →ₗ[S] Y')
  (lc : ∀ y, LC₁ N (b y)) (chain : ∀ x, d0 L' (a x) = b (δ x))
  (closed : ∀ y, d1 L' (b y) = 0)
  (col₀ : ∀ i, Q.p (U.a (e i)) = a (e' i))
  (col₁ : ∀ i g, Q.p ((U.b (u i)).val g) = b (u' i) g)

include col₀ col₁ in
theorem short_eq : Positive.short a b δ lc chain closed = U.positive Q := by
  have h₀ : LinearMap.range a = (U.positive Q).u0 := by
    ext z
    rw [PositiveQuotient.image_of_columns Q.surj Q.p Q.smul e e' U.a a col₀ z]
    exact ⟨by rintro ⟨_,⟨x,rfl⟩,h⟩; exact ⟨x,h⟩,
      fun ⟨x,h⟩ => ⟨_,⟨x,rfl⟩,h⟩⟩
  have h₁ : LinearMap.range b = (U.positive Q).u1 := by
    ext z
    rw [PositiveQuotient.image_of_columns Q.surj (Q.p.compLeft G)
      (fun r x => funext fun g => Q.smul r (x g)) u u' ((Z π L N).subtype ∘ₗ U.b) b
      (fun i => funext (col₁ i)) z]
    exact ⟨by rintro ⟨_,⟨y,rfl⟩,h⟩; exact ⟨y,h⟩,
      fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,h⟩⟩
  simp only [Positive.short,positive] at *
  congr 1

include U Q col₀ col₁ in
theorem atPlace_short : AtPlace (Positive.short a b δ lc chain closed) := by
  rw [U.short_eq Q e u e' u' a b δ lc chain closed col₀ col₁]
  exact U.atPlace Q

end Comparison

section Residue

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
  {L₀ : G →* Module.End k W} (q : Level π m L L₀)

theorem compare : ResidualRows.LocalComparison (U.positive q) :=
  ResidualRows.LocalComparison.of_primitive (U.atPlace q).primitive

end Residue

section Pairing

variable [StarRing R] [StarRing S] {f : Translation.Form R T} {f' : Translation.Form S V}
  {χ : G →* R} {χ' : G →* S}

theorem good (kill : Q.ρ (π ^ m) = 0)
    (pair : ∀ x y, Q.ρ (f.pair x y) = f'.pair (Q.p x) (Q.p y))
    (char : ∀ g, Q.ρ (χ g) = χ' g)
    (iso : ∀ x y, ∃ c ∈ adic π N, s1 χ c = cup11 f L (U.b x).val (U.b y).val) :
    (U.positive Q).Good f' χ' := by
  refine Or.inr ⟨rfl,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  obtain ⟨c,hc,dc⟩ := iso x y
  refine ⟨Q.ρ ∘ c,?_,?_⟩
  · intro g
    apply (hc g m).mono
    rintro h ⟨r,hr⟩
    change Q.ρ (c h) = Q.ρ (c g)
    rw [← sub_eq_zero,← map_sub,hr,smul_eq_mul,map_mul,kill,zero_mul]
  · funext g h
    have e := congrArg Q.ρ (congrFun (congrFun dc g) h)
    simpa only [s1,cup11,Function.comp_apply,map_sub,map_add,map_mul,char,pair,Q.act] using e

end Pairing

end Presentation.Lift

namespace Presentation
variable (D : Presentation P X Y) (A : Lattice π L N) (Q : Level π m L L')

include D A in
/-- The positive subgroup has precisely the integral Kummer relations
modulo π^m. This includes torsion in the integral subgroup. -/
theorem same_class (u v : P) :
    Q.mapH N u.val = Q.mapH N v.val ↔ ∃ t : P, u - v = π ^ m • t := by
  rw [← sub_eq_zero,← map_sub,Q.mapH_kernel A]
  constructor
  · rintro ⟨z,hz⟩
    have mem := D.saturated_pow m z (hz ▸ P.sub_mem u.property v.property)
    exact ⟨⟨z,mem⟩,Subtype.ext hz⟩
  · rintro ⟨t,ht⟩
    exact ⟨t.val,congrArg Subtype.val ht⟩

end Presentation
end Selmer.KummerControl

#print axioms Selmer.KummerControl.Presentation.Lift.short_eq
#print axioms Selmer.KummerControl.Presentation.Lift.atPlace_short
#print axioms Selmer.KummerControl.Presentation.Lift.compare
#print axioms Selmer.KummerControl.Presentation.Lift.good
#print axioms Selmer.KummerControl.Presentation.same_class

import Selmer.KummerActionPlaces

/-!
# Pullback to local records enlarged by an unramified character

The full residue kernel is a property of the initial decomposition
image. Enlarging this image by a character reading arithmetic Frobenius
can introduce a kernel on the field which is unramified. We therefore
descend values before this enlargement, then pull back the value and
residue data. The map on inertia is a bijection. In particular the
newly computed Kummer corrections, even if they choose different tests,
give exactly the same normalized global primitive.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.KummerAction
open Boundary Frobenius OldPrimes LocalQuotient

variable {k F Γ S W : Type*} {R : Type} [Field k] [Field F] [Group Γ]
  [CommRing R] {D : Roots k F} {L : Γ →* (F →+* F)} {A : Sites Γ S}
  {v : S} {q : ℕ} {C : Site D L A v q} {old : Finset S}

variable (P : ∀ v, Source R (A.D v) (A.inertia v) (A.fr v))

def project (v : S) : (sites A P).inertia v →* A.inertia v where
  toFun a := ⟨(P v).forget a.val, (P v).forget_inert a.property⟩
  map_one' := Subtype.ext (map_one (P v).forget)
  map_mul' a b := Subtype.ext (map_mul (P v).forget a.val b.val)

theorem project_bijective (v : S) : Function.Bijective (project P v) := by
  constructor
  · intro a b h
    exact Subtype.ext ((P v).inert_inj a.property b.property (congrArg Subtype.val h))
  · intro a
    obtain ⟨b,hb,e⟩ := (P v).inert_surj a a.property
    exact ⟨⟨b,hb⟩,Subtype.ext e⟩

theorem refine_finite (h : Finite (A.inertia v)) : Finite ((sites A P).inertia v) :=
  Finite.of_injective (project P v) (project_bijective P v).1

theorem refine_faithful (h : Function.Injective (restriction L A v)) :
    Function.Injective (restriction L (sites A P) v) :=
  fun _ _ e => (project_bijective P v).1 (h e)

theorem refine_normal (h : (A.inertia v).Normal) : ((sites A P).inertia v).Normal := by
  change (P v).refined.Normal
  constructor
  intro a ha g
  have hmem : (P v).forget (g*a*g⁻¹) ∈ A.inertia v := by
    rw [map_mul,map_mul,map_inv]
    exact h.conj_mem _ ((P v).forget_inert ha) _
  obtain ⟨b,hb,e⟩ := (P v).inert_surj _ hmem
  have he : b = g*a*g⁻¹ := by
    apply (P v).joint_inj _ _ e
    rw [(P v).read_inert b hb,(P v).read_mul,(P v).read_mul,
      (P v).read_inert a ha,add_zero,← (P v).read_mul,mul_inv_cancel,(P v).read_one]
  exact he ▸ hb

def Site.refine (C : Site D L A v q) : Site D L (sites A P) v q where
  K := C.K
  fieldK := C.fieldK
  J := C.J
  char := C.char
  e := C.e
  size := C.size
  inertia _ ha := C.inertia _ ((P v).forget_inert ha)
  frobenius := by rw [LocalQuotient.σ]; exact C.frobenius
  gen := (P v).generate

/-- Inertia-fixed fields agree. No full-kernel condition is imposed
on the refined record. -/
def Valuation.refine (V : Valuation C) : Valuation (C.refine P) where
  ord := V.ord
  nonzero := V.nonzero
  div := V.div
  power := V.power
  unit := V.unit
  unram x hx h := by
    apply V.unram _ hx
    intro a ha
    obtain ⟨b,hb,rfl⟩ := (P v).inert_surj a ha
    exact h b hb

/-- Descend on the original field, then refine. -/
def LocalValue.refine [Finite (A.D v)] (V : LocalValue C) (H : Integral C) :
    Valuation (C.refine P) := (V.valuation H).refine P

namespace Family
variable (B : Family D L A old)

def refine : Family D L (sites A P) old where
  apart := B.apart
  prime := B.prime
  distinct := B.distinct
  site v := (B.site v).refine P
  radical := B.radical
  value v := (B.value v).refine P
  finite v := refine_finite P (B.finite v)
  faithful v := refine_faithful P (B.faithful v)

variable [StarRing R] [AddCommGroup W] [Module R W] {ι' : Type*} {f : Translation.Form R W}
  (ι : k →+* R) (c : Cochain f Γ ι') (eqχ : c.χ = D.cyclo L ι)
  (u : S → ι' → W)

theorem refine_unramified (h : (B.kummer ι eqχ).unramified c v) :
    ((B.refine P).kummer ι eqχ).unramified c v :=
  fun _ ha => h _ ((P v).forget_inert ha)

/-- Testing elements may change upon making fresh choices. The
coefficients are still identical, by uniqueness of simultaneous
splitting on inertia. -/
theorem refine_coeff (ho : OldData A old c u) :
    ((B.refine P).kummer ι eqχ).coeff c u = (B.kummer ι eqχ).coeff c u := by
  let K := B.kummer ι eqχ
  let K' := (B.refine P).kummer ι eqχ
  let U := Source.cast_unit_of_field ι
  let K₀ := LocalQuotient.kummer A P K U
  have ho' := LocalQuotient.old_data A P c u ho
  have e : K'.coeff c u = K₀.coeff c u := by
    apply (K₀.split_iff c u ho' _).mp
    exact (K'.split_iff c u ho' _).mpr rfl
  exact e.trans (funext (LocalQuotient.coefficient A P U c u K))

theorem refine_prepare (ho : OldData A old c u) {t : R} (half : t + t = 1) :
    ((B.refine P).kummer ι eqχ).prepare c u half = (B.kummer ι eqχ).prepare c u half := by
  unfold Kummer.prepare
  rw [B.refine_coeff P ι (c.symmetrize half) eqχ u ho]
  rfl

theorem refine_value (ho : OldData A old c u) {t : R} (half : t + t = 1) (s : S) :
    (((B.refine P).kummer ι eqχ).prepare c u half).value ((sites A P).σ s) =
      ((B.kummer ι eqχ).prepare c u half).value (A.σ s) := by
  rw [B.refine_prepare P ι c eqχ u ho half,LocalQuotient.σ]

end Family

namespace Places
variable (B : Places D L A old)
  [StarRing R] [AddCommGroup W] [Module R W] {ι' U : Type*} [AddCommGroup U]
  {f : Translation.Form R W} (ι : k →+* R) (c : Cochain f Γ ι')
  (eqχ : c.χ = D.cyclo L ι) (r : Residual A old c U) [Finite W]

include r in
/-- The old and marked local hypotheses on the refined sites follow
from data on the original decomposition images. -/
theorem refine_inputs :
    OldData (sites A P) old c (fun v => c.primitive (A.σ v)) ∧
      ∀ v, v = (sites A P).q₀ ∨ v = (sites A P).q₁ →
        c.Silent ((sites A P).σ v) ∧
          ((B.family.refine P).kummer ι eqχ).unramified c v := by
  refine ⟨LocalQuotient.old_data A P c _ (B.old_data ι c eqχ r),fun v hv => ?_⟩
  obtain ⟨hs,hi⟩ := B.marks ι c eqχ r v hv
  rw [LocalQuotient.σ]
  exact ⟨hs,B.family.refine_unramified P ι c eqχ hi⟩

include r in
/-- The compact-support trace may use the enlarged local records.
Both Frobenius matrices on the right are computed entirely on the
original field. The trace and scalar generator tests are separate inputs. -/
theorem refine_evaluate [DecidableEq S] [Fintype S]
    {t : R} (half : t + t = 1) (d : Direction Γ R)
    (tr : (sites A P).Top R →ₗ[R] R) (scale : R)
    (test : ∀ v, relevant A old v → (sites A P).generatorTest c d tr scale v)
    (fixedPlaces : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g, d.ψ (A.loc v g) = 0)
    (kills : ∀ a, tr ((sites A P).compact c.χ a) = 0) (i j : ι') :
    let u := fun v => c.primitive (A.σ v)
    let b := (B.family.kummer ι eqχ).prepare c u half
    tr ((sites A P).actual c d (extend (sites A P) c u) i j) =
      scale * (b.value (A.σ A.q₁) i j - b.value (A.σ A.q₀) i j) := by
  let u := fun v => c.primitive (A.σ v)
  obtain ⟨ho,hm⟩ := B.refine_inputs P ι c eqχ r
  have h := ((B.family.refine P).kummer ι eqχ).evaluate c u half ho hm test
    (fun v hv h₀ h₁ g => fixedPlaces v hv h₀ h₁ ((P v).forget g)) kills i j
  dsimp only at h
  rw [B.family.refine_prepare P ι c eqχ u (B.old_data ι c eqχ r) half,
    LocalQuotient.σ,LocalQuotient.σ] at h
  exact h

end Places
end Selmer.KummerAction

#print axioms Selmer.KummerAction.project_bijective
#print axioms Selmer.KummerAction.refine_faithful
#print axioms Selmer.KummerAction.refine_normal
#print axioms Selmer.KummerAction.LocalValue.refine
#print axioms Selmer.KummerAction.Family.refine
#print axioms Selmer.KummerAction.Family.refine_unramified
#print axioms Selmer.KummerAction.Family.refine_coeff
#print axioms Selmer.KummerAction.Family.refine_prepare
#print axioms Selmer.KummerAction.Family.refine_value
#print axioms Selmer.KummerAction.Places.refine_inputs
#print axioms Selmer.KummerAction.Places.refine_evaluate

import Selmer.ArithInvLift
import Selmer.FibreSubgroup

/-!
# Reduction on scalar H¹ and exact lifting of cocycles
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithInv
open Primitive Boundary Filter ContinuousFibre FibreSubgroup Bar

variable {Γ R k : Type*} [CommRing R] [Field k] [Group Γ]
    {θ : R →+* k} {t : R} {ω : Γ →* R} {χ : Γ →* k}
    (char : ∀ g, θ (ω g) = χ g) (N : Γ → Filter Γ)

include char in
theorem red_s1 (u : Γ → R) (g h : Γ) :
    s1 χ (θ ∘ u) g h = θ (s1 ω u g h) := by
  simp only [s1,Function.comp_apply,map_add,map_sub,map_mul,char]

def oneCycle : cycles (scalar ω) N →+ cycles (scalar χ) N where
  toFun x := ⟨θ ∘ x.val,fun g => (x.property.1 g).mono fun _ h => congrArg θ h,by
    change s1 χ (θ ∘ x.val) = 0
    have hx : s1 ω x.val = 0 := x.property.2
    funext g h
    rw [red_s1 char,hx]
    exact map_zero θ⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero θ)
  map_add' x y := Subtype.ext (funext fun _ => map_add θ _ _)

def reductionH1 : H1 (scalar ω) N →+ H1 (scalar χ) N :=
  QuotientAddGroup.lift (boundaries (scalar ω) N).toAddSubgroup
    ((boundaries (scalar χ) N).mkQ.toAddMonoidHom.comp (oneCycle char N)) (by
      rintro a ⟨u,hu⟩
      change d0 (scalar ω) u = a.val at hu
      apply (class_zero (oneCycle char N a)).mpr
      refine ⟨θ u,?_⟩
      change d0 (scalar χ) (θ u) = θ ∘ a.val
      rw [← hu]
      funext g
      change χ g * θ u - θ u = θ (ω g * u - u)
      rw [map_sub,map_mul,char])

variable {N}

/-- Surjectivity on the ordinary quotient implies surjectivity on
continuous crossed homomorphisms, by a principal correction. -/
theorem lift_one (D : Step θ t) (lc : LC₁ N ω)
    (onto : Function.Surjective (reductionH1 char N))
    (b : Γ → k) (hb : LC₁ N b) (db : s1 χ b = 0) :
    ∃ u : Γ → R, LC₁ N u ∧ s1 ω u = 0 ∧ θ ∘ u = b := by
  let y : cycles (scalar χ) N := ⟨b,hb,db⟩
  obtain ⟨a,ha⟩ := onto ((boundaries (scalar χ) N).mkQ y)
  obtain ⟨x,rfl⟩ := (boundaries (scalar ω) N).mkQ_surjective a
  obtain ⟨w,hw⟩ := (class_eq (oneCycle char N x) y).mp ha
  let v : cycles (scalar ω) N :=
    ⟨d0 (scalar ω) (D.lift w),d0_lc (lc_scalar lc) _,d1_d0 _ _⟩
  refine ⟨(x-v).val,(x-v).property.1,(x-v).property.2,?_⟩
  funext g
  have h : χ g * w - w = θ (x.val g) - b g := congrFun hw g
  change θ (x.val g - (ω g * D.lift w - D.lift w)) = b g
  rw [map_sub,map_sub,map_mul,char,D.reduced,h,sub_sub_cancel]

end Selmer.ArithInv
#print axioms Selmer.ArithInv.reductionH1
#print axioms Selmer.ArithInv.lift_one

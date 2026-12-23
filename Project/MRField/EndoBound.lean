import MRField.DigitRange

/-!
# Bounding simultaneous endomorphism data on finite groups

Consider an additive subgroup of endomorphisms commuting with d,
closed under composition with d. Its quotient by d has size bounded
solely in terms of the size of the kernel of d.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace MRField.Isogeny
open MRField
open scoped Classical
variable {B : Type} [AddCommGroup B] [Finite B]

theorem coker_card (d : B →+ B) : Nat.card (B ⧸ d.range) = Nat.card d.ker := by
  apply mul_right_cancel₀ (show Nat.card d.range ≠ 0 from Nat.card_pos.ne')
  rw [← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,LiftGap.card_formula d,mul_comm]

variable (d : B →+ B) (H : AddSubgroup (B →+ B))
  (c : ∀ f ∈ H, ∀ x, f (d x) = d (f x))
  (s : ∀ f ∈ H, d.comp f ∈ H)

def post (s : ∀ f ∈ H, d.comp f ∈ H) : H →+ H where
  toFun f := ⟨_,s _ f.prop⟩
  map_zero' := Subtype.ext (AddMonoidHom.ext fun _ => map_zero d)
  map_add' _ _ := Subtype.ext (AddMonoidHom.ext fun _ => map_add d _ _)

abbrev symbols (s : ∀ f ∈ H, d.comp f ∈ H) := ↥H ⧸ (post d H s).range

theorem finite_ends (H : AddSubgroup (B →+ B)) : Finite H :=
  Finite.of_injective (fun f : H => (f.val : B → B))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))

include c in
theorem symbol_bound (s : ∀ f ∈ H, d.comp f ∈ H) :
    Nat.card (symbols d H s) ≤ Nat.card d.ker ^ Nat.card d.ker := by
  have := finite_ends H
  have h : ∀ f : (post d H s).ker, ∀ x, d (f.val.val x) = 0 := by
    intro f x
    exact DFunLike.congr_fun (congrArg Subtype.val (show post d H s f.val = 0 from f.prop)) x
  let F (f : (post d H s).ker) : B ⧸ d.range →+ B :=
    QuotientAddGroup.lift _ f.val.val (by
      rintro _ ⟨x,rfl⟩
      exact (c _ f.val.prop x).trans (h _ _))
  have hh (f : (post d H s).ker) (y : B ⧸ d.range) : F f y ∈ d.ker := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact h f x
  let u : (post d H s).ker → (B ⧸ d.range → d.ker) := fun f y => ⟨_,hh f y⟩
  have hi : Function.Injective u := by
    intro f g he
    apply Subtype.ext
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact congrArg Subtype.val (congrFun he (QuotientAddGroup.mk' d.range x))
  have b := Nat.card_le_card_of_injective u hi
  rw [Nat.card_fun,coker_card] at b
  unfold symbols
  rw [coker_card]
  exact b

end MRField.Isogeny
#print axioms MRField.Isogeny.symbol_bound

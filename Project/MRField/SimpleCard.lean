import MRField.FirstQuotient
import Mathlib.GroupTheory.PGroup
noncomputable section
set_option autoImplicit false
namespace MRField.Isogeny.Kernel
variable {B U I : Type} [AddCommGroup B] [AddCommGroup U]

theorem killed_via (f : B →+ (I → U)) (hi : Function.Injective f) (p : ℕ)
    (h : ∀ x i, p • f x i = 0) (x : B) : p • x = 0 := by
  apply hi
  rw [map_nsmul,map_zero]
  exact funext (h x)

theorem size_via [Finite B] {p : ℕ} [hp : Fact p.Prime] (kill : ∀ x : B, p • x = 0) :
    Nat.card B = p ^ Nat.log p (Nat.card B) := by
  have h : IsPGroup p (Multiplicative B) := by
    intro z
    exact ⟨1,Multiplicative.toAdd.injective (by rw [pow_one]; exact kill z.toAdd)⟩
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp h
  change Nat.card B = _ at hr
  rw [hr,Nat.log_pow hp.out.one_lt]
end MRField.Isogeny.Kernel

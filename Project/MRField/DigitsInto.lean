import MRField.FiniteResidual

/-! # Upper bounds from an ambient set of residual cocycles -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace MRField.Isogeny.Kernel
open SAV MRField Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime] {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
  (N : Isogeny.Kernel (model A φ hc) (D A p a k) l)


theorem surviving_le (Z : AddSubgroup (GK k → N.Space)) (hf : Finite Z)
    (h : ∀ z ∈ N.admissible, (∀ g, N.parameter (z g) = 0) → z ∈ Z) :
    surviving A φ hc l ≤ Nat.log p (Nat.card Z) := by
  let f : N.small → Z := fun z =>
    ⟨N.residue z,h _ (N.passes_all z) (N.killed_residue z)⟩
  have hi : Function.Injective f :=
    fun _ _ e => N.injective_value (congrArg (fun x : Z => x.val) e)
  exact N.upper.trans (Nat.log_mono_right (Nat.card_le_card_of_injective f hi))

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.surviving_le

import FrameCertificate

/-!
# Norm-family presentation with finite duality tests

All other inputs of the original theorem are unchanged. This statement
retains the specialization, tuple transport and common-frame quantifiers.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open Matrix Normalize KummerPreimage KummerPreimage.Tower Primitive Additive

variable {J k E : Type} [CommRing J] [StarRing J] [Field k] [Finite k] [AddCommGroup E]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  {R : Type*} [CommRing R] {N : Γ → Filter Γ} {ρ₀ : R →+* k} {H₀ : Γ →* AddMonoid.End E}
  (D₀ : TateData p ρ₀ H₀ N) (complete : Complete C.π)
  (dR : Γ →* R) (χ : Additive Γ →+ Fin p) (ψ : ι → Additive Γ →+ Fin p)
  (lc : LC₁ N (fun g => χ (ofMul g)))

variable [StarRing k] [TrivialStar k] {r : ℕ} (bound : m ≤ (p-1)*r)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
theorem norm_family_finite (P : D₀.WeilLevels dR) :
    letI := tupleModule C D₀.prime E
    let U := tupleModel C D₀.prime E
    let D := pointData (U.plain D₀ complete) χ lc
    let f := D₀.coefficient C complete
    let a := baseline C χ (baseMatrices D₀.action D₀.basis f)
    (∀ e act, TupleTransport C D₀ complete χ ψ lc U a e act) ∧
    FinitePresentations C hm D₀.basis D₀.action dR f χ ψ D (U.columns D₀ complete) bound
      (D₀.multiplier C f r dR) (D₀.multiplier_reduce C f r dR bound) := by
  letI := tupleModule C D₀.prime E
  intro U D f a
  obtain ⟨tr,pr⟩ := norm_family C hm D₀ complete dR χ ψ lc bound P
  exact ⟨tr,(presentations_iff C hm D₀.basis D₀.action dR f χ ψ D
    (U.columns D₀ complete) bound (D₀.multiplier C f r dR)
    (D₀.multiplier_reduce C f r dR bound)).mp pr⟩

end Selmer.SwitchRing.Frame.Arithmetic
#print axioms Selmer.SwitchRing.Frame.Arithmetic.norm_family_finite

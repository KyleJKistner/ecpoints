import MRField.Release.ScoutOrbitRank

/-!
# Put a fixed functional at every point above a representative

Only surjectivity of the labels and the stabilizer test enter.
The transporters may be chosen independently at all points.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRScout.Orbits
open Module LinearMap Function
open scoped Classical
variable {k Γ H I Ω : Type} [Field k] [Group Γ]
  [AddCommGroup H] [Module k H] (ρ : Γ →* H ≃ₗ[k] H)

variable (F : I → Γ) (label : Ω → I) (move : Ω → Γ)

def prescribe : Input ρ F →ₗ[k] H →ₗ[k] (Ω → k) where
  toFun u := LinearMap.pi fun w =>
    (u (label w)).val.comp (ρ (move w)⁻¹).toLinearMap
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem faithful (sur : Surjective label) :
    Injective (prescribe ρ F label move) := by
  intro u v h
  funext i
  obtain ⟨w,rfl⟩ := sur i
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (ρ (move w)⁻¹).surjective x
  exact congrFun (DFunLike.congr_fun h y) w

theorem independent (f : Γ) (u : Slot ρ f) (a b : Γ)
    (h : b⁻¹ * a ∈ Subgroup.zpowers f) (x : H) :
    u.val (ρ b⁻¹ x) = u.val (ρ a⁻¹ x) := by
  have e := fixed_all ρ f u h (ρ a⁻¹ x)
  rwa [← composition, mul_assoc, mul_inv_cancel, mul_one] at e

theorem transport (u : Input ρ F) (g : Γ) (v w : Ω)
    (same : label v = label w)
    (stab : (move w)⁻¹ * (g * move v) ∈ Subgroup.zpowers (F (label w))) (x : H) :
    prescribe ρ F label move u (ρ g⁻¹ x) v = prescribe ρ F label move u x w := by
  change (u (label v)).val (ρ (move v)⁻¹ (ρ g⁻¹ x)) = (u (label w)).val (ρ (move w)⁻¹ x)
  rw [same,← composition,← mul_inv_rev]
  exact (independent ρ _ _ _ _ stab x).symm

variable {T : Type} [MulAction Γ T]
    (rep : I → T) (point : Ω → T)

theorem transport_of_smul (u : Input ρ F)
    (moves : ∀ w, move w • rep (label w) = point w)
    (cyc : ∀ i a, a • rep i = rep i → a ∈ Subgroup.zpowers (F i))
    (g : Γ) (v w : Ω) (same : label v = label w) (sends : g • point v = point w)
    (x : H) :
    prescribe ρ F label move u (ρ g⁻¹ x) v = prescribe ρ F label move u x w := by
  apply transport ρ F label move u g v w same
  apply cyc
  rw [mul_smul, mul_smul,← same,moves,sends,same,← moves w,inv_smul_smul]

end MRScout.Orbits
#print axioms MRScout.Orbits.prescribe
#print axioms MRScout.Orbits.faithful
#print axioms MRScout.Orbits.independent
#print axioms MRScout.Orbits.transport
#print axioms MRScout.Orbits.transport_of_smul

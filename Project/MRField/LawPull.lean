import MRField.BalancedFibres

/-!
# Pulling a conditional counting law through an exactly uniform map
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical


namespace Sites
open Finset Frobenius Real
variable {Ω X G : Type} [Fintype Ω] [Fintype X]
  {e : Ω → X} {p : X → G} {Y δ c k : ℝ}

theorem EqualMass.aggregate (h : EqualMass e c) (p : X → G)
    (B : Finset G) (f : G → ℝ) :
    Sites.aggregate (p ∘ e) B f = c * Sites.aggregate p B f :=
  h.total fun x => gate B f (p x)

theorem EqualMass.fibre [Fintype G] (h : EqualMass e c) (p : X → G) (B : Finset G) :
    (Nat.card {u : Ω // (p ∘ e) u ∈ B} : ℝ) =
      c * Nat.card {x : X // p x ∈ B} := by
  rw [← aggregate_count,← aggregate_count,h.aggregate]

theorem Law.pull [Fintype G] (h : Law p Y δ k) (he : EqualMass e c) :
    Law (p ∘ e) Y δ (k/c) := by
  intro B hB f hf
  have hh := h B hB f hf
  dsimp only
  rw [he.fibre,he.aggregate,mul_div_mul_left _ _ he.pos.ne',
    ← mul_assoc (k/c) c,div_mul_cancel₀ _ he.pos.ne']
  exact ⟨hh.1,mul_pos he.pos hh.2.1,hh.2.2⟩

theorem Law.of_equal {q : X → G} (h : Law p Y δ k) (hf : ∀ x, p x = q x) :
    Law q Y δ k := (funext hf : p = q) ▸ h

end Sites
end MRField
#print axioms MRField.Sites.Law.pull

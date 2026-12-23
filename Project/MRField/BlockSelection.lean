import MRField.BlockCompare
import MRField.RowSuccess
import MRField.Observation

/-! # Selecting simultaneous tests from the residual rank gaps -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
open Detection MRChecks MRChecks.ScalarRows Module
variable (H : Block N) (θ : Labels k p a) (s : Finset Marked)
    {D₀ : Type} [Group D₀] {π : GK k →* D₀}
    (hπ : TrivialOn N π)
attribute [local instance] finite_space
local notation "W" => primal N H θ s hπ
open EvaluationLists

theorem observed (v : Marked) (g : GK k) (hg : g ∈ groupAt k v)
    (hs : Function.Surjective ((W).x g)) :
    Nat.card H.H ≤ Nat.card (seen k v (space N H θ s)) :=
  (actual N H θ s hπ).sees (loc k N.Space v) g
    (fun _ _ he => congrFun he ⟨g,hg⟩) hs

theorem select_rows [Fintype D₀] (Y : Space p π)
    [Module.Finite (ZMod p) Y.H] [Fintype (Functional Y)]
    {d : ℕ} {M : ℝ} (hi : ∀ e, (∀ g, Y.x g e = 0) → e = 0)
    (hm : d + (Fintype.card D₀ : ℝ) * Nat.log p (Nat.card H.H) ≤ M)
    (hm' : (Fintype.card (Functional Y) : ℝ) * d +
      Fintype.card D₀ * (finrank (ZMod p) Y.H : ℝ) ≤ M)
    (gap : ∀ V : Block N, V.H < H.H →
      M + rnk N V θ s ≤ (rnk N H θ s : ℝ))
    (large : M ≤ (finrank (ZMod p) Y.E : ℝ)) :
    ∃ q : Lists W Y d, ∀ j, independent (value (tests W) q j) π := by
  have : Finite (W).H := block_finite N H
  have : Module.Finite (ZMod p) (W).H := Module.Finite.of_finite
  apply selection (S := W) (M := M) hi _ hm' _ large
  · rw [finrank_log]
    exact hm
  · intro U hu hn
    obtain ⟨V,hv,he⟩ := smaller N H θ s hπ U hu hn
    rw [he,primal_dim]
    exact gap V hv

end MRField.Ambient
#print axioms MRField.Ambient.observed
#print axioms MRField.Ambient.select_rows

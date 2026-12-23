import MRField.BlockRows

/-! # The lower ranks needed for the scalar evaluation test are among the smaller blocks -/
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

abbrev primal := (actual N H θ s hπ).rows

theorem primal_dim :
    finrank (ZMod p) (primal N H θ s hπ).E = rnk N H θ s := by
  have : Finite (primal N H θ s hπ).E := finite_space _ _ _ _
  exact finrank_log _

theorem smaller (U : Submodule (ZMod p) (primal N H θ s hπ).H)
    (hu : ScalarRows.stable (primal N H θ s hπ) U) (hn : U ≠ ⊤) :
    ∃ V : Block N, V.H < H.H ∧
      finrank (ZMod p) (project (primal N H θ s hπ) U).ker = rnk N V θ s := by
  let a := actual N H θ s hπ
  let V : Block N := ⟨a.group U,(a.below U).trans H.killed,a.invariant U hu⟩
  exact ⟨V,a.proper U hn,a.comparison U (space N V θ s)
    (inverse_test N H θ s (T := V) (a.below U))⟩

end MRField.Ambient
#print axioms MRField.Ambient.smaller

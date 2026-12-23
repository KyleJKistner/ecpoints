import MRField.SmallerReal
import MRField.ResidualStart

/-! # The primal scalar tests on every stable subgroup of a candidate -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
open Detection
variable (H : Block N) (θ : Labels k p a) (s : Finset Marked)

theorem inverse_test {T : Block N} (h : T.H ≤ H.H) (z : GK k → N.Space) :
    z ∈ space N T θ s ↔ z ∈ space N H θ s ∧ ∀ g, z g ∈ T.H := by
  constructor
  · intro hz
    refine ⟨⟨hz.1,fun g => h (hz.2.1 g),?_,hz.2.2.2⟩,hz.2.1⟩
    intro v hv
    exact ⟨(hz.2.2.1 v hv).1,fun t => h (hz.2.1 _)⟩
  rintro ⟨hz,hT⟩
  exact ⟨hz.1,hT,fun v hv => ⟨(hz.2.2.1 v hv).1,fun t => hT _⟩,hz.2.2.2⟩

variable {D₀ : Type} [Group D₀] {π : GK k →* D₀}

def TrivialOn (π : GK k →* D₀) :=
  ∀ t ∈ π.ker, ∀ u ∈ N.parameter.ker, (neutral N).action.act t u = u

theorem actual (hs : TrivialOn N π) :
    Actual p π (neutral N).action H.H (space N H θ s) where
  kill _ h := (neutral N).killed_first (H.killed h)
  stable g _ h := H.stable g h
  fixes g hg x h := hs g hg x (H.killed h)
  crosses _ hz := hz.1
  values _ hz := hz.2.1

end MRField.Ambient
#print axioms MRField.Ambient.inverse_test
#print axioms MRField.Ambient.actual

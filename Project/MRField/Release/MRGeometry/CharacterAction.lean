import MRField.Release.MRGeometry.TateAction
import MRField.Release.MRGeometry.Direct

/-! # The sampling projection from a single comparison chart -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 8100
namespace MRGeometry.Direct
open AlgebraicGeometry CategoryTheory Matrix OAI.NumberTheory.Transcendence
open Groups RSys MumfordTate AGp MRScout MRScout.Abelian
open MRField MRField.ChangeLattice QADuality
open scoped OAI.NumberTheory.Transcendence.MumfordTate Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : IntermediateField ℚ ℂ} [NumberField K] {n : Type} [DecidableEq n] [Fintype n]
    {A : SAV.AbVar K} {X : Sys K n} {M : MHS n} {p : ℕ} [hp : Fact p.Prime]
    {m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n} {hi : m.Integral}
    (hc : X.ArithmeticComparison) (hr : Reductive X.group)
    (h : Realize.Chart X (group A) (Sp.pt (algebraMap K ℂ)) M m.period)
    (rel : Related (Comparison.prime p) (m.int hi) X)

theorem ground_eq (p : ℕ) [Fact p.Prime]
    (m : (group A).Mark (Sp.pt (algebraMap K ℂ)) n) (hi : m.Integral) :
    TateAction.model (Comparison.prime p) m hi ℚ_[p] = Betti.rational A m hi p := by
  apply MonoidHom.ext
  intro g
  change Matrix.toLinAlgEquiv' ((Adic.actual (Comparison.prime p) (m.int hi) g).map
    (algebraMap ℚ_[p] ℚ_[p])) = Matrix.toLinAlgEquiv' (Adic.actual (Comparison.prime p) (m.int hi) g)
  exact congrArg (Matrix.toLinAlgEquiv' : Matrix n n ℚ_[p] ≃ₐ[ℚ_[p]] _)
    (Matrix.ext fun _ _ => rfl)

include hc hr h rel in
theorem input : Betti.TateInput A m hi p := by
  have h₀ := TateAction.result (Comparison.prime p) m hi ℚ_[p] hc hr h rel
  rw [ground_eq p m hi] at h₀
  refine ⟨h₀.1,fun R hR => ?_⟩
  obtain ⟨x,hx⟩ := (h₀.2 (Matrix.toLinAlgEquiv' R)).mp
    (fun g => (hR g).map Matrix.toLinAlgEquiv')
  exact ⟨x,Matrix.toLinAlgEquiv'.injective hx⟩

include hc hr h rel in
theorem prepare :
    ∃ (B : Polarization A K) (C : ∀ b, ConstituentsAt A p b), ∀ b, (C b).B = B :=
  all_layers (input hc hr h rel)

end MRGeometry.Direct
#print axioms MRGeometry.Direct.ground_eq
#print axioms MRGeometry.Direct.input
#print axioms MRGeometry.Direct.prepare

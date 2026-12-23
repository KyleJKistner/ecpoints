import MRField.Models
import MRField.InertiaNorm
import OAI.NumberTheory.ShaAV.Twist.Conclusion
import OAI.NumberTheory.ShaAV.Descent.Bridge

/-!
# The inertia criterion away from finitely many rational primes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
namespace MRField.Ambient
open SAV SAV.Descent OAI.NumberTheory.ShaFiniteness
open scoped Classical
variable {k K : Type} [Field k] [NumberField k] [Algebra k ℂ]
  [Field K] [NumberField K] [Algebra k K]
  (A : AbVar k) (i : AlgebraicClosure K →ₐ[k] ℂ) {r : Nat.Primes}

attribute [local instance] PV.cubeLaw

theorem good : ∀ᶠ r in Filter.cofinite, (action A i).InertiaGood r := by
  let _ := Models.standard
  obtain ⟨X,d,f,hf⟩ := model A (base i)
  exact (action A i).cofinite_inertiaGood X d f hf

end MRField.Ambient
#print axioms MRField.Ambient.good

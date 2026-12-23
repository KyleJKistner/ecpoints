import MRField.LayerData
import MRField.CommonTest
import MRField.TrialIndex

/-! # A single finite list of tests fixed by the projection data -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
namespace MRField.ChangeLattice.ConstituentsAt
open QADuality MRField QAInterp FinitePair Sampling.Series.Window
open scoped Classical
attribute [local instance 5000] pieceAdd pieceModule
variable {k : Type} [Field k] [NumberField k] [Algebra k ℂ]
    {A : SAV.AbVar k} {p t : ℕ} [hp : Fact p.Prime]
    (C : ConstituentsAt A p t) {l q r B : ℕ}
    (w : C.I) (z : trials C.pieces l q r B w)

abbrev test : z.Test p :=
  Matched.fixed (C.proj w) C.B.pos C.B.bound (modules C.pieces l q r w) z

abbrev scenarios (l q r B : ℕ) := TrialIndex C.pieces l q r B

theorem finite_scenarios (l q r B : ℕ) : Finite (C.scenarios l q r B) :=
  finiteIndex C.pieces l q r B

theorem precision (B : ℕ) : ∃ r q, r+1 ≤ q ∧ (∀ i, C.dualCost r i + (r+1) + (B+1) ≤ q) ∧
    ∀ i b, Initial.enough (Coeff.pi p t) r (B+2) (fun g => (C.pieces i b).representation g) := by
  obtain ⟨r,good⟩ := C.orbit (B+2)
  obtain ⟨q,hq,high⟩ := C.common_bound r (B+1)
  exact ⟨r,q,hq,high,good⟩

end MRField.ChangeLattice.ConstituentsAt
#print axioms MRField.ChangeLattice.ConstituentsAt.test
#print axioms MRField.ChangeLattice.ConstituentsAt.precision

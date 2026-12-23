import MRField.Release.QAProbeWorkingPairs

/-! The bad places excluded by the §5 stamp already cover all the
prolongations needed by the §7 working representatives. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
namespace QAProbe.Native
open MRField QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local NumberField Filter Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k) (p : ℕ) [Fact p.Prime]

theorem bad_sub : badPlaces A p ⊆ QAInterp.bad A p := by
  intro w hw
  by_contra outside
  have no : ¬ goodAt A p w :=
    (eventually_cofinite.mp (cofinite_good A p)).mem_toFinset.mp hw
  apply no
  intro q ι eq g hg
  have e : w.resPrime = q := by
    rw [← eq]
    exact Subtype.ext (resPrime_finPlace _ _)
  have ok := safe_out A outside
  rw [e] at ok
  exact ok ι ((Arch.group k).symm g) (by rwa [MulEquiv.apply_symm_apply])

theorem reserve_sub : badPlaces A p ⊆ exceptions A p :=
  (bad_sub A p).trans (contains_bad A p)

end QAProbe.Native
#print axioms QAProbe.Native.bad_sub
#print axioms QAProbe.Native.reserve_sub

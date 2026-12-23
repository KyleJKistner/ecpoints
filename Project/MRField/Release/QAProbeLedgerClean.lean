import MRField.ScaledPieceTable
import MRField.Release.QAProbeReserve

/-! Relate the two existing finite exceptional sets. The host's
good reduction assumption already excludes the places where the
proof of the batch's quietness could fail. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace QAProbe.Ledger
open MRField QAInterp Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Local MRField.Auxiliary
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    (p : ℕ) [Fact p.Prime]

theorem subset_bad : badPlaces A p ⊆ QAInterp.bad A p := by
  intro w h
  have hn := (eventually_cofinite.mp (cofinite_good A p)).mem_toFinset.mp h
  by_contra out
  apply hn
  intro q ι he g hg
  have sr : w.resPrime = q := by rw [← he]; exact Subtype.ext (resPrime_finPlace _ _)
  have ok := safe_out A out
  rw [sr] at ok
  exact ok ι ((Arch.group k).symm g) (by rwa [MulEquiv.apply_symm_apply])

variable {A p} {K : IntermediateField ℚ ℂ} [NumberField K]
    {h : Arch.number k ≤ K} {m : ℕ} {s : Setup h (p^(m+1))}

theorem clean_reserve (clean : ∀ w ∉ s.S, Ambient.Good A p w.resPrime) :
    badPlaces A p ⊆ s.S :=
  Finset.Subset.trans (subset_bad A p) (ChangeLattice.reserve_bad clean)

end QAProbe.Ledger
#print axioms QAProbe.Ledger.subset_bad
#print axioms QAProbe.Ledger.clean_reserve

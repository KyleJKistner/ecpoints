import MRField.Release.QAInterpSplitField
import MRField.FixedPool
import MRField.Release.QACornerFrobenius

/-! A single setup for the proper table and the outside tests.
The arbitrary extra set can contain all prescribed auxiliary places. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6900
namespace QAInterp
open MRField MRField.Sampling
open OAI.NumberTheory.Transcendence Arith
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {L : IntermediateField ℚ ℂ} [NumberField L]

theorem joint_setup (h : Arch.number k ≤ L) [(GKrel (Arch.number k) L).Normal]
    (p m d : ℕ) [hp : Fact p.Prime] (extra : Finset (Site k)) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (hl : Arch.number k ≤ K)
        (s : Auxiliary.Setup hl (p^(m+1))),
      L ≤ K ∧ extra ⊆ s.S ∧ exceptions A p ⊆ s.S ∧ TrivialAt A (p^d) K ∧
      (∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime) ∧
      (∀ w ∉ s.S, QACorner.Good.Frobenius A p w.resPrime) := by
  obtain ⟨D,hd⟩ := Ambient.excluded_places
    (fun r => QACorner.Good.sound A p r ∧ QACorner.Good.Frobenius A p r)
    (Arch.number k) (QACorner.Good.eventually_frobenius A p)
  obtain ⟨K,hK,hl,s,le,sub,bad,fix⟩ := setup_split A h p m d (extra ∪ D)
  have ok (w : Site k) (hw : w ∉ s.S) := hd w (fun h => hw (sub (Finset.mem_union_right _ h)))
  exact ⟨K,hK,hl,s,le,Finset.subset_union_left.trans sub,bad,fix,
    fun w hw => (ok w hw).1,fun w hw => (ok w hw).2⟩

end QAInterp
#print axioms QAInterp.joint_setup

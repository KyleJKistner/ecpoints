import MRField.RankProduct
import Mathlib.Data.Int.Interval

/-! # A finite alphabet determined by bounded local gains -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories MRChecks.Balance
open scoped Classical BigOperators
variable {I H : Type} [Fintype I] [Fintype H] (B : ℕ) (P : Bounds)
    (w : H → I → ℤ) (e : I → Bool) (outside : H → ℝ)

abbrev Alphabet (H : Type) (B : ℕ) :=
  (H → ↥(Icc (-(B : ℤ)) B)) × Bool

instance inhabited_letters : Nonempty (Alphabet H B) :=
  ⟨fun _ => ⟨0,mem_Icc.mpr (by omega)⟩,false⟩

def letterScore (U : H) (j : Alphabet H B) : ℝ := ((j.1 U).val : ℝ)
def credit (e : Bool) : ℝ := if e then 1 else 0
def letterSplit (j : Alphabet H B) : ℝ := credit j.2

variable (hw : ∀ U i, |w U i| ≤ B)

def encode (hw : ∀ U i, |w U i| ≤ B) (i : I) : Alphabet H B :=
  (fun U => ⟨w U i,mem_Icc.mpr (abs_le.mp (hw U i))⟩,e i)

omit [Fintype H] [Fintype I] in
theorem letterBound (U : H) (j : Alphabet H B) :
    |letterScore B U j| ≤ B := by
  have h : |(j.1 U).val| ≤ (B : ℤ) := abs_le.mpr (mem_Icc.mp (j.1 U).prop)
  unfold letterScore
  exact_mod_cast h

omit [Fintype H] [Fintype I] in
theorem netBound (U : H) (j : Alphabet H B) :
    |net (letterScore B) (letterSplit B) U j| ≤ (B : ℝ) + 1 := by
  refine (abs_sub _ _).trans (add_le_add (letterBound B U j) ?_)
  unfold letterSplit credit
  split <;> norm_num

structure Margins : Prop where
  more : 0 < Fintype.card I
  step : (B : ℝ) + 1 ≤ P.D
  sparse : ∀ U, |outside U| ≤ P.R * Fintype.card I
  best : ∀ U, outside U + ∑ i, (w U i : ℝ) ≤ 0
  plenty : 4 * P.R * Fintype.card I ≤ ∑ i, credit (e i)

include hw in
theorem margins (h : Margins B P w e outside) :
    Totals P (amounts (encode B w e hw)) (letterScore B) (letterSplit B) outside := by
  refine ⟨?_,fun U j => (letterBound _ U j).trans (by linarith [h.step]),
    fun U j => (netBound _ U j).trans h.step,?_,?_,?_⟩
  · rw [amount_size]; exact h.more
  · rw [amount_size]; exact h.sparse
  · intro U
    rw [weighted]
    exact h.best U
  · rw [amount_size,weighted]
    exact h.plenty

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.margins

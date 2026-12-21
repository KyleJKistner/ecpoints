import Bridge.ProcyclicTiltCombined

/-!
# Pay only for records of good original marks

Rows with empty or discarded original support need no moment hypothesis.
The failure event is charged only in the original measure.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift ECPoints.Resample

namespace Row
variable {L : Type} (W : Row L)

def harmless : Row L :=
  {W with width := fun _ => 0, le := fun _ => Nat.zero_le _, fixed := 0, t := [],
          valid := fun _ h => False.elim (by simp only [List.not_mem_nil] at h)}

theorem harmless_le : W.harmless.load ≤ W.harmless.credit := by
  simp [harmless,load,amount,credit]

def fallback : Row L := if W.load ≤ W.credit then W else W.harmless

theorem fallback_le : W.fallback.load ≤ W.fallback.credit := by
  by_cases h : W.load ≤ W.credit
  · simpa only [fallback,ite_eq_left h] using h
  · simpa only [fallback,ite_eq_right h] using W.harmless_le
end Row

variable {B C D : Type} [Fintype B] [Fintype D] {L : D → Type}
    [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]
    (record : B → C) (r : ∀ d, Fibre (L d)) (b : D → ℚ)
    {e : Before r → B}
    (R : B → Prop) (rank : B → ℕ) (good : B → Prop) (W : ∀ d, Row (L d))
    (pos : ∀ d, 0 ≤ b d)
    (history : ∀ x : Before r, ¬ R (e x) →
      (W x.1).load ≤ (W x.1).credit ∧ ∃ h : ℕ,
        Exposure rank good ((W x.1).t.map lower) h (cell record (e x)) ∧
        base^h ≤ (W x.1).cost ((r x.1).read x.2))


include pos history in
theorem retained_tail (fits : Fits (old r) e (fun _ => 1 / Fintype.card B)) (n : ℕ) :
    rate univ (fun y => n ≤ rank y) ≤
      (∑ d, b d) * (8 / base^n) + rate univ R +
      (1 - ∑ x, old r x) + ECPoints.Resample.bill r b +
      rate univ (fun y => ¬ good y) := by
  refine uniform_tail record r b R rank good (fun d => (W d).fallback)
    (fun d => (W d).fallback_le) pos ?_ fits n
  intro x hx
  obtain ⟨hl,hh⟩ := history x hx
  simpa only [Row.fallback,ite_eq_left hl] using hh

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Row.harmless_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Row.fallback_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.retained_tail

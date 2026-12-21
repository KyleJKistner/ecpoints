import Bridge.ProcyclicSamplingOrdinary

/-!
# Finite unions at the retained-row level

Type estimates may be supplied one type at a time. The bound
uses the original mass of each row and needs no independence.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Resample
variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
    (f : ∀ d, Fibre (L d))
    {p c : ℕ} {u t : ℚ} {n₁ n₂ m h : ∀ d, L d → ℕ}
    {A : D → ℚ} {b : D → ℚ} {P : ∀ d, L d → Prop}

variable {C : Type*} {A' : Finset C}

theorem rejected_nonneg (ok : D → Prop) : 0 ≤ rejected f ok := by
  refine sum_nonneg fun d _ => ?_
  split
  · exact le_rfl
  · exact row_nonneg _

theorem rejected_le {ok ok' : D → Prop} (h : ∀ d, ok d → ok' d) :
    rejected f ok' ≤ rejected f ok := by
  refine sum_le_sum fun d _ => ?_
  by_cases hg : ok d
  · rw [ite_eq_left hg,ite_eq_left (h _ hg)]
  · rw [ite_eq_right hg]
    split
    · exact row_nonneg _
    · exact le_rfl

theorem rejected_cover {R : C → D → Prop} :
    rejected f (fun d => ∀ c ∈ A', R c d) ≤ ∑ c ∈ A', rejected f (R c) := by
  unfold rejected
  rw [sum_comm (s := A')]
  refine sum_le_sum fun d _ => ?_
  have nonneg : ∀ c ∈ A', 0 ≤ (if R c d then 0 else rowMass (f d)) := by
    intro c _
    split
    · exact le_rfl
    · exact row_nonneg _
  split
  · exact sum_nonneg nonneg
  · rename_i hbad
    push Not at hbad
    obtain ⟨c,hc,h⟩ := hbad
    simpa only [ite_eq_right h] using single_le_sum nonneg hc


section Moving
open Filter
open scoped Topology
variable {X : Type*} {l : Filter X}
    {D' : X → Type} [∀ x, Fintype (D' x)]
    {L' : (x : X) → D' x → Type} [∀ x d, Fintype (L' x d)]
    {f' : ∀ x d, Fibre (L' x d)}
    {R : C → ∀ x, D' x → Prop} {ok : ∀ x, D' x → Prop}

theorem rejected_finite
    (single : ∀ c ∈ A', Tendsto (fun x => (rejected (f' x) (R c x) : ℝ)) l (𝓝 0))
    (suff : ∀ x d, (∀ c ∈ A', R c x d) → ok x d) :
    Tendsto (fun x => (rejected (f' x) (ok x) : ℝ)) l (𝓝 0) := by
  have h := tendsto_finsetSum (a := fun _ => (0 : ℝ)) A' single
  simp only [sum_const_zero] at h
  refine squeeze_zero (fun x => Rat.cast_nonneg.mpr (rejected_nonneg (f' x) (ok x))) ?_ h
  intro x
  rw [← Rat.cast_sum]
  exact Rat.cast_le.mpr ((rejected_le (f' x) (suff x)).trans
    (rejected_cover (f' x) (R := fun c => R c x)))

end Moving

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.rejected_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.rejected_cover
#print axioms ECPoints.Curve.Sampling.Moments.Counts.rejected_finite

import MRField.ProductStep

/-!
# Producing a history from a conditional estimate in a single slot

All coordinates except the current slot may be held fixed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories
open scoped Classical BigOperators
variable {I H : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)] (j : I)

variable {P : Bounds} {T : Process (∀ i, X i) H} {i : ℕ} {U : H}
    {running z : ℝ}

theorem make_history (uniform : ∀ x, T.weight x = 1 / (Fintype.card (∀ i, X i) : ℝ))
    (live : ∀ x, T.live i x = true)
    (before : ∀ x y, T.rank U i (update x j y) = T.rank U i x)
    (inc : ∀ x, T.rank U (i+1) x ≤ T.rank U i x + P.D)
    (dual : ∀ x, T.rank U i x - T.dual U i x ≤ running + P.D)
    (test : ∀ x, large P T U i x →
      prob (fun y : X j => ¬ T.rank U (i+1) (update x j y) ≤ T.rank U i x + z) ≤ tolerance P)
    (r : ∀ i, X i) : History P T U i running z (sectionAt j r) := by
  by_cases hn : (sectionAt j r).Nonempty
  · obtain ⟨x,hx⟩ := hn
    have he (y : ∀ i, X i) (hy : y ∈ sectionAt j r) : T.rank U i y = T.rank U i x := by
      rw [(change_iff j hx y).mp hy,before]
    refine History.active (T.rank U i x) (fun y hy => ⟨live y,he y hy⟩)
      (fun y hy => (inc y).trans_eq (congrArg (· + P.D) (he y hy)))
      (fun y hy => by rw [← he y hy]; exact dual _) ?_
    intro y hy h
    let F := univ.filter (fun w => ¬ T.rank U (i+1) w ≤ T.rank U i y + z)
    refine ⟨F,?_,fun w _ hw => ?_⟩
    · simp only [uniform]
      apply section_bound j hy _ _ _ (by positivity)
      simpa only [F,mem_filter,mem_univ,true_and] using test y h
    rw [← he y hy]
    exact Classical.byContradiction (fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact History.killed (fun y hy => (hn ⟨y,hy⟩).elim)

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.make_history

import MRField.ScoreProcess
import MRField.BlockDrift
import MRField.RankRestriction
import MRField.GridProbability

/-! # A product of marked choices for the residual rank process -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
open Sampling Sampling.Uniform MRChecks.Quotas Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)]
  [∀ i, Nonempty (X i)]

structure Board (X : I → Type) where
  θ : (∀ i, X i) → Labels k p a
  s : Finset I → (∀ i, X i) → Finset Marked
  atIndex : ∀ i, X i → Marked
  live : I → Prop
  split : I → Bool
  w : Block N → I → ℤ
  out : Block N → ℝ
  held : ∀ u j, j ∉ u → ∀ x y, s u (update x j y) = s u x
  sameBefore : ∀ u j, j ∉ u → ∀ x y, same (s u x) (θ (update x j y)) (θ x)
  adding : ∀ u j, j ∉ u → live j → ∀ x, s (insert j u) x = insert (atIndex j (x j)) (s u x)
  constant : ∀ j, live j → ∀ H x, gain N H (θ x) (atIndex j (x j)) = w H j
  skip : ∀ j, ¬ live j → split j = false ∧ (∀ H, w H j = 0) ∧
    ∀ u, j ∉ u → ∀ x, s (insert j u) x = s u x

namespace Board
variable {N} (R : Board N X)

def score (H : Block N) (u : Finset I) (x : ∀ i, X i) :=
  rnk N H (R.θ x) (R.s u x)

theorem prior (H : Block N) (u : Finset I) (j : I) (hj : j ∉ u) (x : ∀ i, X i) (y : X j) :
    R.score H u (update x j y) = R.score H u x := by
  rw [score,score,R.held u j hj]
  exact same_rank N H _ _ _ (R.sameBefore u j hj x y)

theorem inc (H : Block N) (u : Finset I) (j : I) (hj : j ∉ u) (x : ∀ i, X i) :
    R.score H (insert j u) x ≤ R.score H u x + stepSize A p a := by
  unfold score
  by_cases live : R.live j
  · rw [R.adding u j hj live]
    exact increase N H _ _ _
  rw [(R.skip j live).2.2 u hj]
  exact Nat.le_add_right _ _

def bad (H : Block N) (u : Finset I) (j : I) (x : ∀ i, X i) (y : X j) :=
  let v := R.atIndex j y
  ¬ (Nat.card H.H ≤ Nat.card (seen k v (space N H (R.θ x) (R.s u x))) ∧
     (R.split j = true → misses N H (R.θ (update x j y)) (R.s u x) v))

theorem tested (H : Block N) (u : Finset I) (j : I) (hj : j ∉ u)
    (x : ∀ i, X i) (y : X j) (ok : R.live j → ¬ R.bad H u j x y) :
    (R.score H (insert j u) (update x j y) : ℤ) ≤
      R.score H u x + R.w H j - (if R.split j then 1 else 0) := by
  rw [← R.prior H u j hj x y]
  by_cases live : R.live j
  · have ho := ok live
    unfold bad at ho
    dsimp only at ho
    obtain ⟨old,stop⟩ := not_not.mp ho
    unfold score
    rw [R.adding _ _ hj live,← R.constant j live H (update x j y),
      update_self,R.held u j hj]
    rw [← same_space N H _ _ _ (R.sameBefore u j hj x y)] at old
    exact drift N H _ _ _ _ old stop
  obtain ⟨hs,hw,he⟩ := R.skip j live
  simp only [score,he u hj,hs,hw,Bool.false_eq_true,↓reduceIte,add_zero,sub_zero,le_refl]

end Board
end MRField.Ambient
#print axioms MRField.Ambient.Board.tested

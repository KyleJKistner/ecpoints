import MRField.ScoreTags

/-! # Uniform tail bound with integer ranks and integer observations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace MRField.Sampling.Uniform
open Finset Function MRChecks MRChecks.Quotas MRChecks.Histories MRChecks.Balance
open scoped Classical BigOperators
variable {I H : Type} [Fintype I] [Fintype H] (B : ℕ) (P : Bounds)
    (w : H → I → ℤ) (e : I → Bool) (outside : H → ℝ)
variable [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
  (r : H → Finset I → (∀ i, X i) → ℕ)
  (dim : H → ℕ) (lower : H → Finset H) (top : H)

structure DiscreteTests : Prop where
  margins : Margins B P w e outside
  size : ∀ U i, |w U i| ≤ B
  depth : dim top < P.depth
  less : ∀ U, ∀ V ∈ lower U, dim V < dim U
  limit : ∀ U, (lower U).card ≤ P.branches
  start : ∀ U x, (r U ∅ x : ℝ) ≤ P.R * Fintype.card I + P.D
  inc : ∀ U s j, j ∉ s → ∀ x, (r U (insert j s) x : ℝ) ≤ r U s x + P.D
  prior : ∀ U s j, j ∉ s → ∀ x y, r U s (update x j y) = r U s x
  single : ∀ U s j, j ∉ s → ∀ x,
    P.M + (outside U + ∑ t ∈ s, (w U t : ℝ)) + P.D ≤ r U s x →
    (∀ V ∈ lower U, P.M + r V s x ≤ (r U s x : ℝ)) →
    prob (fun y : X j => ¬ (r U (insert j s) (update x j y) : ℤ) ≤
      r U s x + w U j - (if e j then 1 else 0)) ≤ tolerance P

variable {B P w e outside r dim lower top}

def cap (H : Type) [Fintype H] (B : ℕ) (P : Bounds) :=
  Tight.budget (constants P (Fintype.card (Alphabet H B)))

theorem DiscreteTests.bound (h : DiscreteTests B P w e outside r dim lower top)
    (b : ℕ) : prob (fun x => b ≤ r top univ x) * ((b:ℝ)+1) ≤ cap H B P := by
  have he : RankTests (encode B w e h.size) P (letterScore B) (letterSplit B) outside
      (fun U s x => (r U s x : ℝ)) dim lower top := by
    refine ⟨Uniform.margins B P w e outside h.size h.margins,
      h.depth,h.less,h.limit,h.start,h.inc,?_,?_⟩
    · intro U s j hj x y
      rw [h.prior U s j hj x y]
    intro U s j hj x hr hl
    refine le_trans (le_of_eq (congrArg prob (funext fun y => propext ?_)))
      (h.single U s j hj x hr hl)
    apply not_congr
    change (_ : ℝ) ≤ (r U s x : ℝ) + ((w U j : ℝ) - credit (e j)) ↔ _
    rw [← add_sub_assoc]
    unfold credit
    split <;> exact_mod_cast Iff.rfl
  simpa only [cap,Nat.cast_le] using he.bound b

end MRField.Sampling.Uniform
#print axioms MRField.Sampling.Uniform.DiscreteTests.bound

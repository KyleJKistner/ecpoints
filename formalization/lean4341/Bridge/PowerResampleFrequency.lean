import Bridge.PowerResampleCover

/-!
# A one-sided comparison at the level of individual marked vectors

A record with key y must have the model height or a smaller one.
The keys can be chosen after the original sample is observed.
Weights need only dominate the observed masses in aggregate, with
a one-sided excess. There is no conditioning on survivors.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

namespace RankModel

abbrev Key (M : RankModel) := Σ d, M.L d

variable (M : RankModel) {B : Type} [Fintype B]
  (ν : B → ℚ) (A : M.Key → B → Prop)

def weight : M.Key → ℚ := flatWeight (L := M.L) M.b

def excess := Cover.debit ν A M.weight

theorem cover_bound (hp : ∀ x, 0 ≤ ν x) (H : B → ℕ) (R : B → Prop)
    (ok : ∀ y x, A y x → ¬R x → M.retain y.1 ∧ H x ≤ M.height y.1 y.2)
    {r : ℚ} (hr : 1 ≤ r) (n : ℕ) :
    mass ν (fun x => n ≤ H x) ≤ M.moment r / r^n + mass ν R +
      mass ν (Cover.missed A) + M.excess ν A := by
  have h := Cover.by_cover ν A M.weight hp (fun x => n ≤ H x) R
    (fun y => M.retain y.1 ∧ n ≤ M.height y.1 y.2)
    (fun y x hxy hn hs => ⟨(ok y x hxy hs).1,hn.trans (ok y x hxy hs).2⟩)
  unfold excess
  exact h.trans (by gcongr; exact M.upper hr n)

theorem weight_nonneg (y : M.Key) : 0 ≤ M.weight y :=
  div_nonneg (M.pos y.1) (Nat.cast_nonneg _)

theorem weight_sum : ∑ y, M.weight y = ∑ d, M.b d := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun d _ => even_total (M.b d)

theorem excess_of_relative {ε : ℚ} (he : 0 ≤ ε)
    (h : ∀ y, mass ν (A y) ≤ (1+ε) * M.weight y) :
    M.excess ν A ≤ ε * ∑ d, M.b d := by
  rw [← M.weight_sum, Finset.mul_sum]
  apply Cover.debit_le ν A M.weight
  · intro y
    simpa only [add_mul,one_mul] using h y
  · exact fun y => mul_nonneg he (M.weight_nonneg y)

end RankModel
end ECPoints.Resample

#print axioms ECPoints.Resample.RankModel.cover_bound
#print axioms ECPoints.Resample.RankModel.excess_of_relative

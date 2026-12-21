import Bridge.PowerResampleRank

/-!
# Tail transfer from retained label arrays

A plan may omit records, have more than one record per marked object,
and use row budgets different from the observed masses. A bad event
on the original sample costs its probability once. The moment only
refers to the model.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

variable {B : Type} [Fintype B]

structure Plan (M : RankModel) (ν : B → ℚ) (height : B → ℕ) (R : B → Prop) where
  rows : ∀ d, Fibre (M.L d)
  mark : Before rows → B
  fits : Fits (old rows) mark ν
  ok : ∀ x, ¬R (mark x) →
    M.retain x.1 ∧ height (mark x) ≤ M.height x.1 ((rows x.1).read x.2)

namespace Plan
variable {M : RankModel} {ν : B → ℚ} {height : B → ℕ} {R : B → Prop}
  (A : Plan M ν height R)

def loss : ℚ := 1 - ∑ x, old A.rows x + bill A.rows M.b

theorem tail (h : ∑ x, ν x ≤ 1) {r : ℚ} (hr : 1 ≤ r) (n : ℕ) :
    mass ν (fun x => n ≤ height x) ≤ M.moment r / r^n + mass ν R + A.loss := by
  let Q := fun d (z : M.L d) => M.retain d ∧ n ≤ M.height d z
  have hq := outside A.rows M.b A.fits (fun x => n ≤ height x) R Q
    (fun x hx hn => ⟨(A.ok x hn).1, hx.trans (A.ok x hn).2⟩)
  unfold Q at hq
  unfold loss
  linarith only [hq,h,M.upper hr n]

omit [Fintype B] in
theorem loss_le {a : ℚ} {e : M.D → ℚ}
    (cover : 1 - a ≤ ∑ x, old A.rows x)
    (hb : ∀ d, (A.rows d).total ≤ M.b d + e d) (hn : ∀ d, 0 ≤ e d) :
    A.loss ≤ a + ∑ d, (e d + (A.rows d).cost) := by
  exact add_le_add (by linarith only [cover]) (bill_le A.rows M.b hb hn)

end Plan
end ECPoints.Resample

#print axioms ECPoints.Resample.Plan.tail
#print axioms ECPoints.Resample.Plan.loss_le

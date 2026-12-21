import Bridge.ProcyclicTiltPayment
import Bridge.ProcyclicMarginsUniform

/-!
# A single event before the choice of records or the exposure history

The quantifier over all rows comes after the good mark is chosen.
This avoids specifying any row at a discarded mark.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open Margin

variable {X : Type} {l : Filter X} {T A B L F : X → ℝ} {a b r : ℝ}

/-- A scalar certificate for all width-one rows at one fixed mark. -/
def Paid (a t u v s f : ℝ) :=
  f / 2 + (u - s + f) / 2 + 5 * (v + f) / 4 + a / 128 * t <
    55 / 243 * (s - f)

/-- A scalar certificate for all width-two arrays at one fixed mark. -/
def WidePaid (a t u v s f : ℝ) :=
  f + 3 * (v - s + u + f) + a/4 * t < 2 * (s-f) / 3

theorem paid (h : Margin.Narrow l T A B L a b) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/100) :
    ∀ᶠ x in l, Paid a (T x) (A x) (B x) (L x) (F x) :=
  reserve (H := F) (U := fun x => A x - L x + F x) (V := fun x => B x + F x)
    (N := fun x => L x - F x) h hT loss tiny
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)

theorem wide_paid (h : Margin.Wide l T A B L a) (hT : Tendsto T l atTop)
    (loss : Slope l T F r) (tiny : r ≤ a/24) :
    ∀ᶠ x in l, WidePaid a (T x) (A x) (B x) (L x) (F x) := by
  have e := Margin.second (s := a/4) hT h.all h.selected
    ((loss.times (14/3)).add (h.rare.times 3)) (by linarith only [tiny,h.pos])
  filter_upwards [e] with x hx
  unfold WidePaid
  linarith only [hx]

variable {t u v s f : ℝ}

theorem Paid.all {Z : Type} [Fintype Z] (h : Paid a t u v s f)
    (ha : 0 < a) (ht : 0 < t) (W : Row Z)
    (fixed : (W.fixed : ℝ) ≤ f) (one : W.amount 1 ≤ u-s+f)
    (two : W.amount 2 ≤ v+f) (kept : s-f ≤ (W.t.sum : ℝ)) :
    (W.factor : ℝ) < Real.exp (-(a/128*t)) ∧ W.load ≤ W.credit ∧ Budget W.t W.cost := by
  have e : W.load + a/128*t < W.credit := by
    unfold Row.load Row.credit
    unfold Paid at h
    linarith only [h,fixed,one,two,kept]
  have le : W.load ≤ W.credit := by linarith only [e,mul_pos ha ht]
  refine ⟨lt_of_le_of_lt W.factor_le ?_,le,W.budget le⟩
  rw [Real.exp_lt_exp]
  linarith only [e]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.paid
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.wide_paid
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Paid.all

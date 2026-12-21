import Bridge.ProcyclicSamplingExceptional
import Bridge.ProcyclicSamplingRegular

/-!
# Effective counts from type predictions in probability

This route needs no moment bound on an exceptional row, no
uniform upper bound on the candidate count, and no cross-tests
between the three different subsets.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Resample Filter
open scoped Topology
variable {X : Type*} {l : Filter X} {p : ℕ}
    {D : X → Type} [∀ x, Fintype (D x)]
    {L : (x : X) → D x → Type} [∀ x d, Fintype (L x d)]
    {f : ∀ x d, Fibre (L x d)}
    {n₁ n₂ m : ∀ x d, L x d → ℕ} {b : (x : X) → D x → ℚ}
    {T : X → ℝ} {u : X → ℚ} {α : ℝ}
variable {P : ∀ x d, L x d → Prop} {ok : ∀ x, D x → Prop} {A : X → ℝ}

theorem event_tendsto
    (mass : ∀ᶠ x in l, rows (f x) ≤ 1)
    (compare : Tendsto (fun x => (bill (f x) : ℝ)) l (𝓝 0))
    (loss : Tendsto (fun x => (rejected (f x) (ok x) : ℝ)) l (𝓝 0))
    (nonneg : ∀ᶠ x in l, 0 ≤ A x)
    (small : Tendsto A l (𝓝 0))
    (good : ∀ᶠ x in l, ∀ d, ok x d → ((counting (L x d)).mass (P x d) : ℝ) ≤ A x) :
    Tendsto (fun x => (oldMass (f x) (P x) : ℝ)) l (𝓝 0) := by
  have zero := compare.add (loss.add small)
  rw [zero_add,zero_add] at zero
  refine squeeze_zero' (Eventually.of_forall fun x =>
    Rat.cast_nonneg.mpr (old_nonneg (f x) (P x))) ?_ zero
  filter_upwards [mass,nonneg,good] with x h₁ h₂ h₃
  exact good_event (f x) h₂ h₁ h₃


theorem effective_counts {r s v : (x : X) → D x → ℚ}
    (large : Tendsto T l atTop)
    (mass : ∀ᶠ x in l, rows (f x) ≤ 1)
    (compare : Tendsto (fun x => (bill (f x) : ℝ)) l (𝓝 0))
    (tests : ∀ᶠ x in l, ∀ d, Regular (counting (L x d))
      (n₁ x d) (n₂ x d) (m x d) (r x d) (s x d) (v x d))
    (forecast : ∀ e : ℝ, 0 < e →
      Tendsto (fun x => (rejected (f x) (fun d =>
        Accurate p (T x) α e (r x d) (s x d) (v x d)) : ℝ)) l (𝓝 0))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun x => (oldMass (f x) (fun d g =>
      ¬ Within p (T x) α ε (n₁ x d g) (n₂ x d g) (m x d g)) : ℝ)) l (𝓝 0) := by
  have pos := large.eventually (eventually_gt_atTop (0:ℝ))
  refine event_tendsto mass compare (forecast ε he)
    (pos.mono fun x hx => div_nonneg (regularCost_nonneg p α he) hx.le)
    (large.const_div_atTop (regularCost p α ε)) ?_
  filter_upwards [pos,tests] with x hx hq
  exact fun d hd => (hq d).bound hx he hd

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.event_tendsto
#print axioms ECPoints.Curve.Sampling.Moments.Counts.effective_counts

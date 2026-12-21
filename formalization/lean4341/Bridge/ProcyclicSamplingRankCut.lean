import Bridge.ProcyclicSamplingObserved

/-!
# The initial-height cuts in the original marked sample

The height can depend on the entire original mark. It need not
be determined by its comparison labels. Only its upper bound
uses the retained counts.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Resample ECPoints.Drift Filter
open scoped Topology
variable {X C : Type*} {l : Filter X} {p : Nat.Primes} {a c : ℕ} {A : Finset C}
    {D : X → Type} [∀ x, Fintype (D x)]
    {L : (x : X) → D x → Type} [∀ x d, Fintype (L x d)]
    {f : ∀ x d, Fibre (L x d)} {T : X → ℝ}
    (R : ∀ x d, Panel p a A (L x d)) (k : C → ℕ)
    (odd : 3 ≤ p.val) (nonempty : A.Nonempty) (hk : ∀ c ∈ A, k c ≤ a)
    (large : Tendsto T l atTop) (mass : ∀ᶠ x in l, rows (f x) ≤ 1)
    (compare : Tendsto (fun x => (bill (f x) : ℝ)) l (𝓝 0))
    (freq : CandidateLimits l T f R)

def excluded {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
    (f : ∀ d, Fibre (L d)) (P : Before f → Prop) :=
  Selmer.Support.mass (old f) P

variable {h : ∀ x, Before (f x) → ℕ}
    (rank : ∀ᶠ x in l, ∀ y : Before (f x), h x y ≤
      c + (R x y.1).unselected k ((f x y.1).read y.2) +
      2 * (R x y.1).n₂ k ((f x y.1).read y.2))

include odd nonempty hk large mass compare freq rank in
theorem initial_cuts :
    Tendsto (fun x => (excluded (f x) (fun y =>
      2 * (R x y.1).nominal k < 5 * (h x y : ℚ) ∨
      44 * (R x y.1).nominal k < 100 * (h x y : ℚ)) : ℝ)) l (𝓝 0) := by
  have hw (x : X) (y : Before (f x)) : 0 ≤ old (f x) y := (f x y.1).pos y.2
  refine squeeze_zero' (Eventually.of_forall fun x =>
    Rat.cast_nonneg.mpr (Selmer.Support.mass_nonneg (hw x) _)) ?_
    (observed_tendsto R k odd nonempty hk large mass compare freq c)
  filter_upwards [rank] with x hx


  unfold excluded oldMass
  apply Rat.cast_le.mpr
  apply Selmer.Support.mass_mono (hw x)
  intro y bad shot
  change (R x y.1).ready k c ((f x y.1).read y.2) at shot
  unfold Panel.ready at shot
  have pos := (Nat.cast_nonneg c).trans shot.fixed
  rcases bad with bad | bad
  · exact not_lt.mpr (shot.two_fifths (hx y) (by linarith only [pos])) bad
  · exact not_lt.mpr (shot.budget (hx y) (by linarith only [pos])) bad

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.initial_cuts

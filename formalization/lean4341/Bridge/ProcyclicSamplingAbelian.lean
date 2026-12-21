import Bridge.ProcyclicSamplingPanel
import Bridge.ProcyclicSamplingTypeRows

/-!
# The effective count formula on the original retained marked weights

The analytic hypotheses are a vanishing row comparison cost and the
three candidate-frequency windows in probability for each active type.
T is real. Rows and supports vary freely along the filter.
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
variable {X C : Type*} {l : Filter X} {p : Nat.Primes} {a : ℕ} {A : Finset C}
    {D : X → Type} [∀ x, Fintype (D x)]
    {L : (x : X) → D x → Type} [∀ x d, Fintype (L x d)]
    {f : ∀ x d, Fibre (L x d)} {T : X → ℝ}
    (R : ∀ x d, Panel p a A (L x d)) (k : C → ℕ)

def effectiveAlpha (p : Nat.Primes) (a : ℕ) (A : Finset C) (k : C → ℕ) :=
  alpha p.val A (Panel.rate p a k)

theorem effectiveAlpha_pos (h : A.Nonempty) : 0 < effectiveAlpha p a A k :=
  alpha_pos p.val p.property.pos h (fun c _ => Panel.rate_pos _ _ _ c)

def CandidateLimits (l : Filter X) (T : X → ℝ) (f : ∀ x d, Fibre (L x d))
    (R : ∀ x d, Panel p a A (L x d)) : Prop :=
  ∀ c ∈ A, ∀ d : ℝ, 0 < d →
    Tendsto (fun x => (rejected (f x) (fun i => (R x i).widths (T x) d c) : ℝ)) l (𝓝 0)


theorem predicted_limits (nonempty : A.Nonempty) (freq : CandidateLimits l T f R)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun x => (rejected (f x) (fun i =>
      Accurate p.val (T x) (effectiveAlpha p a A k) ε
        ((R x i).expected k (R x i).one) ((R x i).expected k (R x i).two)
        ((R x i).nominal k)) : ℝ)) l (𝓝 0) := by
  let W := ((∑ c ∈ A, Panel.rate p a k c : ℚ) : ℝ)
  have hw : 0 < W := Rat.cast_pos.mpr (sum_pos (fun c _ => Panel.rate_pos p a k c) nonempty)
  let d := (ε/2)/W
  have hd : 0 < d := div_pos (half_pos he) hw
  refine rejected_finite (R := fun c x i => (R x i).widths (T x) d c)
    (fun c hc => freq _ hc d hd) ?_
  intro x i h
  exact (R x i).accurate k h (div_mul_cancel₀ _ hw.ne').le

theorem abelian (nonempty : A.Nonempty) (hk : ∀ c ∈ A, k c ≤ a)
    (large : Tendsto T l atTop) (mass : ∀ᶠ x in l, rows (f x) ≤ 1)
    (compare : Tendsto (fun x => (bill (f x) : ℝ)) l (𝓝 0))
    (freq : CandidateLimits l T f R) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun x => (oldMass (f x) (fun i g =>
      ¬ Within p.val (T x) (effectiveAlpha p a A k) ε
        ((R x i).n₁ k g) ((R x i).n₂ k g) ((R x i).m k g)) : ℝ)) l (𝓝 0) :=
  effective_counts large mass compare (Eventually.of_forall
    (fun x i => (R x i).regular k hk)) (predicted_limits R k nonempty freq) ε he

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.effectiveAlpha_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.predicted_limits
#print axioms ECPoints.Curve.Sampling.Moments.Counts.abelian

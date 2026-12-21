import Bridge.ProcyclicSamplingExpenses

/-!
# Convergence in probability of all three effective counts

Samples, rows and label vectors can all vary with the parameter.
Use the original marked weights. The hypotheses are convergence of
the prediction on the real scale, vanishing comparison cost, and
an integrated centered second moment negligible against T squared.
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

theorem counts_tendsto
    (pos : ∀ᶠ x in l, 0 < T x)
    (pred : Tendsto (fun x => (u x : ℝ) / T x) l (𝓝 α))
    (tests : ∀ᶠ x in l, ∀ d, Triple (counting (L x d)) p (u x)
      (n₁ x d) (n₂ x d) (m x d) (b x d))
    (compare : Tendsto (fun x => (bill (f x) : ℝ)) l (𝓝 0))
    (variance : Tendsto (fun x => (average (f x) (b x) : ℝ) / (T x)^2) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun x => (oldMass (f x) (fun d g =>
      ¬ Within p (T x) α ε (n₁ x d g) (n₂ x d g) (m x d g)) : ℝ)) l (𝓝 0) := by
  have zero := compare.add (variance.div_const ((ε/2)^2))
  rw [zero_div,add_zero] at zero
  refine squeeze_zero' (Eventually.of_forall fun _ => Rat.cast_nonneg.mpr (old_nonneg _ _))
    ?_ zero
  filter_upwards [pos,tests,fits_eventually p pred hε] with x ht hq hf
  exact row_scaled (f x) hq ht hε hf


theorem counts_tendsto_direct {Y : X → Type*} [∀ x, Fintype (Y x)]
    {μ : ∀ x, Law (Y x)} {n₁ n₂ m : ∀ x, Y x → ℕ} {B : X → ℚ}
    (pos : ∀ᶠ x in l, 0 < T x)
    (pred : Tendsto (fun x => (u x : ℝ) / T x) l (𝓝 α))
    (tests : ∀ᶠ x in l, Triple (μ x) p (u x) (n₁ x) (n₂ x) (m x) (B x))
    (variance : Tendsto (fun x => (B x : ℝ) / (T x)^2) l (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun x => ((μ x).mass (fun g =>
      ¬ Within p (T x) α ε (n₁ x g) (n₂ x g) (m x g)) : ℝ)) l (𝓝 0) := by
  have zero := variance.div_const ((ε/2)^2)
  rw [zero_div] at zero
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    Rat.cast_nonneg.mpr (Law.mass_nonneg _ _)) ?_ zero
  filter_upwards [pos,tests,fits_eventually p pred hε] with x ht hq hf
  have le := hq.within _ ht hε hf
  simpa only [zero_add] using normalized_bound (a := 0) (h := (B x : ℝ)) (z := ((μ x).mass (fun g => ¬ Within p (T x) α ε (n₁ x g) (n₂ x g) (m x g)) : ℝ)) ht hε
    (by rw [zero_mul,zero_add]; exact le)

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.counts_tendsto
#print axioms ECPoints.Curve.Sampling.Moments.Counts.counts_tendsto_direct

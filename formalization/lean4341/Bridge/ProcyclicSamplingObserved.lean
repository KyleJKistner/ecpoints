import Bridge.ProcyclicSamplingEstimate

/-!
# The observable width-one budget holds with high probability

The event used in the initial history records only the effective
unselected width-one count, the effective width-two count and
the nominal mass of the selected positions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Drift

namespace Panel

variable {C : Type*} {p : Nat.Primes} {a c : ℕ} {A : Finset C}
    {L : Type} (R : Panel p a A L) (k : C → ℕ)

def unselected (g : L) := R.n₁ k g - R.m k g
def ready (c : ℕ) (g : L) :=
  Observed (estimate (R.nominal k)) (estimate (R.nominal k)/81)
    c (R.unselected k g) (R.n₂ k g) (R.nominal k)
end Panel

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


include odd nonempty hk large mass compare freq in
theorem observed_tendsto (c : ℕ) :
    Tendsto (fun x => (oldMass (f x) (fun i g => ¬ (R x i).ready k c g) : ℝ))
      l (𝓝 0) := by
  let α := (effectiveAlpha p a A k : ℝ)
  let ε := α/200
  have ha : 0 < α := Rat.cast_pos.mpr (effectiveAlpha_pos k nonempty)
  have he : 0 < ε := div_pos ha (by norm_num)
  have pos := large.eventually (eventually_gt_atTop (0:ℝ))
  have hc := (large.const_div_atTop (c:ℝ)).eventually (gt_mem_nhds he)
  refine event_tendsto mass compare (predicted_limits R k nonempty freq ε he)
    (pos.mono fun x hx => div_nonneg (regularCost_nonneg p.val α he) hx.le)
    (large.const_div_atTop (regularCost p.val α ε)) ?_
  filter_upwards [pos,hc] with x ht hfix
  intro d ok
  refine le_trans (Rat.cast_le.mpr (Law.mono _ ?_))
    (((R x d).regular k hk).bound ht he ok)
  intro g bad win
  exact bad ((estimate_forecast odd ht ha hfix.le win ok.2.2).observed
    ((R x d).selected_le k g))

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.observed_tendsto

import Bridge.ProcyclicSamplingSimultaneous
import Bridge.PowerRankBudget

/-!
# The three effective counts and their width-one initial budget

Use u for α T and t for the allowed absolute error. All three counts
may be functions of the very same label vector. The nominal activity
L can vary with the retained data, provided its stated window holds.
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

def secondTarget (p : ℕ) (u : ℚ) := u / ((p : ℚ)^2-1)
def selectedTarget (u : ℚ) := 19 * u / 20

def Close (p : ℕ) (u t : ℚ) (a b m : ℕ) : Prop :=
  |(a : ℚ) - u| ≤ t ∧ |(b : ℚ) - secondTarget p u| ≤ t ∧
  |(m : ℚ) - selectedTarget u| ≤ t

/-- Separate centered moment budgets can be allocated in any proportion. -/
def Triple (μ : Law Ω) (p : ℕ) (u : ℚ) (n₁ n₂ m : Ω → ℕ) (b : ℚ) : Prop :=
  ∃ x y z, x+y+z ≤ b ∧ Risk μ (fun g => n₁ g) u x ∧
    Risk μ (fun g => n₂ g) (secondTarget p u) y ∧
    Risk μ (fun g => m g) (selectedTarget u) z

variable {μ : Law Ω} {p c : ℕ} {u t b : ℚ} {n₁ n₂ m h : Ω → ℕ} {L : Ω → ℚ}
    {P : Ω → Prop}

theorem Triple.bad (q : Triple μ p u n₁ n₂ m b) (ht : 0 ≤ t)
    (h : ∀ g, Close p u t (n₁ g) (n₂ g) (m g) → ¬ P g) :
    μ.mass P * t^2 ≤ b := by
  obtain ⟨_,_,_,le,r,s,d⟩ := q
  exact (triple_bad r s d ht (fun g hx hy hz => h g ⟨hx,hy,hz⟩)).trans le

theorem Triple.miss (q : Triple μ p u n₁ n₂ m b) (ht : 0 ≤ t) :
    μ.mass (fun g => ¬ Close p u t (n₁ g) (n₂ g) (m g)) * t^2 ≤ b :=
  q.bad ht fun _ h => not_not.mpr h


theorem Close.forecast {a d k : ℕ} {l : ℚ} (q : Close p u t a d k)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : |l - selectedTarget u| ≤ t) : Forecast u t c a d k l :=
  Forecast.of_frequencies p odd pos fixed q.1 q.2.1 q.2.2 nom

theorem Triple.forecast (q : Triple μ p u n₁ n₂ m b)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ g, |L g - selectedTarget u| ≤ t) :
    μ.mass (fun g => ¬ Forecast u t c (n₁ g) (n₂ g) (m g) (L g)) * t^2 ≤ b :=
  q.bad ((Nat.cast_nonneg _).trans fixed) fun g hg =>
    not_not.mpr (hg.forecast odd pos fixed (nom g))

theorem Triple.observed (q : Triple μ p u n₁ n₂ m b)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ g, |L g - selectedTarget u| ≤ t)
    (sub : ∀ g, m g ≤ n₁ g) :
    μ.mass (fun g => ¬ Observed u t c (n₁ g - m g) (n₂ g) (L g)) * t^2 ≤ b :=
  q.bad ((Nat.cast_nonneg _).trans fixed) fun g hg =>
    not_not.mpr ((hg.forecast odd pos fixed (nom g)).observed (sub g))

theorem Triple.initial (q : Triple μ p u n₁ n₂ m b)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ g, |L g - selectedTarget u| ≤ t)
    (sub : ∀ g, m g ≤ n₁ g)
    (rank : ∀ g, h g ≤ c + (n₁ g - m g) + 2 * n₂ g)
    (slack : 135*t ≤ 2*u) :
    μ.mass (fun g => 2 * L g < 5 * (h g : ℚ)) * t^2 ≤ b := by
  refine q.bad ((Nat.cast_nonneg _).trans fixed) ?_
  intro g hg
  exact not_lt.mpr (((hg.forecast odd pos fixed (nom g)).observed
    (sub g)).two_fifths (rank g) slack)


theorem Triple.budget (q : Triple μ p u n₁ n₂ m b)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ g, |L g - selectedTarget u| ≤ t)
    (sub : ∀ g, m g ≤ n₁ g)
    (rank : ∀ g, h g ≤ c + (n₁ g - m g) + 2 * n₂ g)
    (slack : 2720*t ≤ 59*u) :
    μ.mass (fun g => 44 * L g < 100 * (h g : ℚ)) * t^2 ≤ b := by
  refine q.bad ((Nat.cast_nonneg _).trans fixed) ?_
  intro g hg
  exact not_lt.mpr (((hg.forecast odd pos fixed (nom g)).observed
    (sub g)).budget (rank g) slack)

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.bad
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.miss
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Close.forecast
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.forecast
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.observed
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.initial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Triple.budget

import Bridge.HaarFiniteFullPivot
import Bridge.HaarFiniteBoxReady

/-!
# Simultaneous width frequencies in all nontrivial cyclic inertia classes

The limiting constants are independent of the inertia order. These
finite unions have the same outer cutoff and the same exceptional set
as the box law.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))


open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef

include hp in
theorem rate_level (hi : (residual E p).IsIrreducible)
    (a d : ℕ) (hd : d < 3) : rate E p a d = rate E p 0 d := by
  rcases residual_dichotomy E p hp hi with hf | ⟨hc,_⟩
  · obtain ⟨h₁,h₂,h₀,_⟩ := rates_full E p a hp hf
    obtain ⟨u₁,u₂,u₀,_⟩ := rates_full E p 0 hp hf
    interval_cases d
    · rw [h₀,u₀,h₁,h₂,u₁,u₂]
    · rw [h₁,u₁]
    · rw [h₂,u₂]
  · obtain ⟨h₁,h₂,h₀,_⟩ := rates_coprime E p a hp hi hc
    obtain ⟨u₁,u₂,u₀,_⟩ := rates_coprime E p 0 hp hi hc
    interval_cases d
    · rw [h₀,u₀,h₂,u₂]
    · rw [h₁,u₁]
    · rw [h₂,u₂]

def CountError (δ : ℝ) (C : Subgroup G) (d : ℕ) (X : ℝ) (φ : ↥(MarkedSpace G X)) : Prop :=
  δ ≤ |fullNumber E p T C d φ.val / scale X - rate E p 0 d| ∨
  δ ≤ |chosenNumber E p T C d X φ.val / scale X - 19 * rate E p 0 d / 20|

include hp hG in
theorem marked_all_counts (hi : (residual E p).IsIrreducible) {δ : ℝ} (hδ : 0 < δ) :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ∃ C ∈ cyclicSubgroups G, ∃ d ∈ Finset.range 3, CountError E p T δ C d X φ) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  refine rare.finite (cyclicSubgroups G) (fun C X φ =>
    ∃ d ∈ Finset.range 3, CountError E p T δ C d X φ) ?_
  intro C hC
  obtain ⟨a,ha⟩ := Pivot.cyclic_card p C hG hC
  refine rare.finite (Finset.range 3) (CountError E p T δ C) ?_
  intro d hd
  have h := marked_both_counts E p T hp hG hC ha d hδ
  rw [rate_level E p hp hi a d (Finset.mem_range.mp hd)] at h
  exact h

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.rate_level
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_all_counts

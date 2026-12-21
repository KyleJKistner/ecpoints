import Bridge.ProcyclicHarmonicFraction

/-!
# Explicit width constants at every cyclotomic level

The full-image formula includes p = 3. In the prime-to-p image
case the determinant-one image controls the width-two mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Curve ECPoints.Curve.Record OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.NorthBridge MarkedData
open Reef
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)

def rate (d : ℕ) := (Gamma.frac p E n d : ℝ)

theorem rates_full (hp : 3 ≤ p.val) (hf : Function.Surjective (residual E p).asGroupHom) :
    rate E p n 1 = 1 / (p.val : ℝ) ∧
    rate E p n 2 = 1 / ((p.val : ℝ) * ((p.val : ℝ)^2-1)) ∧
    rate E p n 0 = 1 - rate E p n 1 - rate E p n 2 ∧ 0 < rate E p n 0 := by
  obtain ⟨h₂,h₁,h₀,h⟩ := Gamma.full p E n 0 (Nat.zero_le _) ∅ hp hf
  simp only [Gamma.weight_eq] at h₂ h₁ h₀ h
  unfold rate
  exact ⟨by rw [h₁,Rat.cast_div,Rat.cast_one,Rat.cast_natCast],by exact_mod_cast h₂,by exact_mod_cast h₀,by exact_mod_cast h⟩

theorem rates_coprime (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range) :
    rate E p n 1 = 0 ∧ rate E p n 2 = 1 / (Nat.card (Delta E p) : ℝ) ∧
    rate E p n 0 = 1 - rate E p n 2 ∧ 0 < rate E p n 0 := by
  obtain ⟨h₂,h₁,h₀,h⟩ := Gamma.coprime p E n 0 (Nat.zero_le _) ∅ hp hi hd
  simp only [Gamma.weight_eq] at h₂ h₁ h₀ h
  unfold rate
  exact ⟨by exact_mod_cast h₁,by rw [h₂,Rat.cast_div,Rat.cast_one,Rat.cast_natCast],by exact_mod_cast h₀,by exact_mod_cast h⟩

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.rates_full
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.rates_coprime

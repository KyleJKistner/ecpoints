import Bridge.PowerReplacementSplitUniform
import Bridge.PowerReplacementModeUniform

/-!
# A common absolute degree bound for all projected heights

The two arithmetic reductions can use a single degree ceiling. The
finite list of lower fields for quadratic descent depends only on the
curve, the coefficient prime and the upper bound on the group order.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Module NumberField IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)

/-- One bound for full marked groups of order at most g. -/
def commonDegree (g : ℕ) : ℕ := max 2 (g * Nat.card (Delta E p) * max g (p.val ^ 2))

include odd hi in
theorem lower_degree :
    finrank ℚ (lower E p n) =
      Nat.totient (p.val ^ (n+1)) * Nat.card (Delta E p) := by
  let _ := (cut_galois _ (level_lc p n)).1
  change finrank ℚ (Kummer.linearField E p n) = _
  rw [← over_mul (Kummer.linear_le E p n),relative_index,Subgroup.relIndex,
    ← Kummer.special_ker E p n,Subgroup.index_ker,Record.level_degree,
    Nat.totient_prime_pow_succ p.property,← Sampling.linear_card E p n odd hi]

include odd hi in
theorem common_degree {g : ℕ} (hn : p.val^(n+1) ≤ g) :
    n < g ∧ finrank ℚ (lower E p n) * p.val^2 ≤ commonDegree E p g ∧
    ∀ k ≤ n, Pivot.degreeCap E p k n ≤ commonDegree E p g := by
  have hb : finrank ℚ (lower E p n) ≤ g * Nat.card (Delta E p) := by
    rw [lower_degree E p n odd hi]
    exact Nat.mul_le_mul_right _ ((Nat.totient_le _).trans hn)
  refine ⟨?_, (Nat.mul_le_mul hb (le_max_right g (p.val ^ 2))).trans (le_max_right _ _),
    fun k hk => ?_⟩
  · exact Nat.lt_two_pow_self.trans_le
      ((Nat.pow_le_pow_left p.property.two_le _).trans
        ((Nat.pow_le_pow_right p.property.pos (Nat.le_succ n)).trans hn))
  · have hp : p.val ^ (k+1) ≤ g :=
      (Nat.pow_le_pow_right p.property.pos (Nat.succ_le_succ hk)).trans hn
    exact (Nat.mul_le_mul hb (hp.trans (le_max_left _ _))).trans (le_max_right _ _)

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.lower_degree
#print axioms ECPoints.PowerLocal.Replacement.Split.common_degree

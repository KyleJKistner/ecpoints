import Bridge.PowerReplacementHistory

/-!
# The initial width-two cut with assigned labels

Bound the old dimension by the number of effective places outside the
remaining positions. An explicit frequency window implies the paper's
initial cut and the weaker contraction budget.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p

namespace Assignment
variable {E p d} (A : Assignment E p d) (odd : 3 ≤ p.val)
  (hi : (residual E p).IsIrreducible) (T : Set Nat.Primes)

def outside : Finset Nat.Primes :=
  A.kept.filter (fun v => A.hit v ∧ v ∉ T)

theorem mem_outside (v : Nat.Primes) : v ∈ A.outside T ↔ A.hit v ∧ v ∉ T := by
  rw [outside,Finset.mem_filter,and_iff_right_iff_imp]
  exact fun h => A.covers v (.inl (A.active_of_hit h.1))

include odd hi in
theorem initial_rank :
    finrank (k) (A.space T) ≤ c₃ E p + 2 * (A.outside T).card := by
  obtain ⟨_,β,R⟩ := A.exists_realization odd hi
  rw [A.space_eq odd T R]
  apply (initial_cost E p d β R.lc odd T (A.outside T) (fun v => by
    rw [A.mem_outside,Set.mem_sdiff,A.effective_iff_hit odd R v])).trans
  apply Nat.add_le_add_left
  have h := Finset.sum_le_sum (s := A.outside T) fun v _ => width_le_two E p v
  rwa [Finset.sum_const,smul_eq_mul,mul_comm] at h

theorem budget {m c b : ℕ} (small : c + 2 * b ≤ m) :
    (2 : ℚ)^(c + 2 * b) ≤ 3^m :=
  (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) small).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

/-- Here u is the proposed total effective mass α₂T. -/
theorem counts {m c b : ℕ} {u : ℚ} (fixed : (c:ℚ) ≤ u/20)
    (outside : |(b:ℚ) - u/20| ≤ u/20) (inside : |(m:ℚ) - 19*u/20| ≤ u/20) :
    2 * (c + 2 * b) ≤ m := by
  have h₀ := (Nat.cast_nonneg (α := ℚ) c).trans fixed
  have h : 2 * ((c : ℚ) + 2 * (b:ℚ)) ≤ m := by
    linarith only [h₀,fixed,(abs_le.mp outside).2,(abs_le.mp inside).1]
  exact_mod_cast h

include odd hi in
theorem cut_of_counts {m : ℕ} {u : ℚ} (fixed : (c₃ E p:ℚ) ≤ u/20)
    (out : |((A.outside T).card:ℚ) - u/20| ≤ u/20)
    (inside : |(m:ℚ) - 19*u/20| ≤ u/20) :
    2 * finrank (k) (A.space T) ≤ m ∧
      (2 : ℚ)^(c₃ E p + 2 * (A.outside T).card) ≤ 3^m := by
  have hc := counts fixed out inside
  exact ⟨(Nat.mul_le_mul_left 2 (A.initial_rank odd hi T)).trans hc,budget (by omega)⟩

end Assignment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.initial_rank
#print axioms ECPoints.PowerLocal.Replacement.Assignment.cut_of_counts

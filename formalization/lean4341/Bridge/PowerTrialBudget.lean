import Bridge.CommonHistoryCap
import Bridge.HaarFiniteTargets

/-!
# A uniform degree cap and an explicit finite trial tail

The cap is fixed before the number of attempts and the conductor cutoff.
-/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor.HaarFinite PairSchedule
open scoped Classical

variable (p : Nat.Primes) (d m l : ℕ)

def targetCap : ℕ := 1 + ∑ w : Target d m, recordCap p w.order l d

theorem targetCap_pos : 0 < targetCap p d m l := by unfold targetCap; omega

theorem le_targetCap (w : Target d m) : recordCap p w.order l d ≤ targetCap p d m l := by
  have h := Finset.single_le_sum (f := fun t : Target d m => recordCap p t.order l d)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
  exact h.trans (Nat.le_add_left _ _)

theorem small_group (G : Type) [Finite G] (hp : 3 ≤ p.val) :
    Nat.card G ≤ p.val ^ Nat.card G :=
  (Nat.lt_two_pow_self (n := Nat.card G)).le.trans
    (Nat.pow_le_pow_left (by omega) _)

def trialLoss (d m l M r : ℕ) : ℝ :=
  ∑ w : Target d m, ((w.order*l:ℕ):ℝ) * (1 - 1/(2*(M:ℝ)))^r

theorem trialLoss_nonneg (M r : ℕ) (pos : 0 < M) : 0 ≤ trialLoss d m l M r := by
  have one : (1:ℝ) ≤ M := by exact_mod_cast pos
  have h : 0 ≤ 1 - 1/(2*(M:ℝ)) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity : (0:ℝ) < 2*M)).mpr (by linarith))
  exact Finset.sum_nonneg (fun w _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h r))

end ECPoints.Exclusion.Pair

#print axioms ECPoints.Exclusion.Pair.le_targetCap
#print axioms ECPoints.Exclusion.Pair.small_group
#print axioms ECPoints.Exclusion.Pair.trialLoss_nonneg

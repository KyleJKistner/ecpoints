import Bridge.ProcyclicSamplingTriple

/-!
# A single observable cost suffices for the initial height cut

Only the effective width-one primes outside the selected set and
effective width-two primes enter the cost. The bound can therefore
be used without any tests of the future width-one decisions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

def cost (n b : ℕ) : ℚ := (n : ℚ) + 2*b
def costTarget (p : ℕ) (u : ℚ) : ℚ := u/20 + 2 * secondTarget p u

variable {μ : Law Ω} {p c : ℕ} {u t b z : ℚ} {n n₂ h : Ω → ℕ} {L : Ω → ℚ}

theorem costTarget_bounds (odd : 3 ≤ p) (pos : 0 ≤ u) :
    0 ≤ costTarget p u ∧ costTarget p u ≤ 3*u/10 := by
  have hp : (3 : ℚ) ≤ p := by exact_mod_cast odd
  have de : (8 : ℚ) ≤ (p : ℚ)^2 - 1 := by nlinarith
  have le := div_le_div_of_nonneg_left pos (by norm_num : (0:ℚ) < 8) de
  have ge : 0 ≤ u / ((p : ℚ)^2-1) := div_nonneg pos (by linarith only [de])
  unfold costTarget secondTarget
  constructor <;> linarith only [ge,pos,le]

theorem score_rank {m k r : ℕ} (h : r ≤ c + m + 2 * k) :
    (r : ℚ) ≤ c + cost m k := by
  have hh : (r : ℚ) ≤ (c : ℚ) + m + 2 * k := by exact_mod_cast h
  simpa only [cost,add_assoc] using hh

theorem cost_upper (q : Risk μ (fun g => cost (n g) (n₂ g)) z b)
    (ht : 0 ≤ t) (rank : ∀ g, h g ≤ c + n g + 2 * n₂ g)
    {a : ℚ} (ha : 0 ≤ a) (room : ∀ g, a * (c + (z+t)) ≤ L g) :
    μ.mass (fun g => L g < a * h g) * t^2 ≤ b := by
  apply q.bad ht
  intro g hg
  apply le_trans _ (le_abs_self _)
  by_contra! e
  have hv : (h g : ℚ) ≤ c + (z+t) := (score_rank (rank g)).trans
    (add_le_add le_rfl (by linarith only [e]))
  exact not_lt.mpr ((mul_le_mul_of_nonneg_left hv ha).trans (room g)) hg


theorem cost_initial (q : Risk μ (fun g => cost (n g) (n₂ g)) (costTarget p u) b)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ g, selectedTarget u - t ≤ L g)
    (rank : ∀ g, h g ≤ c + n g + 2 * n₂ g) (slack : 30 * t ≤ u) :
    μ.mass (fun g => 2 * L g < 5 * (h g : ℚ)) * t^2 ≤ b := by
  refine cost_upper q ((Nat.cast_nonneg _).trans fixed) rank
    (by norm_num : (0:ℚ) ≤ 5) (L := fun g => 2 * L g) ?_
  intro g
  specialize nom g
  unfold selectedTarget at nom
  linarith only [(costTarget_bounds odd pos).2,fixed,nom,slack]

theorem cost_budget (q : Risk μ (fun g => cost (n g) (n₂ g)) (costTarget p u) b)
    (odd : 3 ≤ p) (pos : 0 ≤ u) (fixed : (c : ℚ) ≤ t)
    (nom : ∀ g, selectedTarget u - t ≤ L g)
    (rank : ∀ g, h g ≤ c + n g + 2 * n₂ g) (slack : 1220 * t ≤ 59 * u) :
    μ.mass (fun g => 44 * L g < 100 * (h g : ℚ)) * t^2 ≤ b := by
  refine cost_upper q ((Nat.cast_nonneg _).trans fixed) rank
    (by norm_num : (0:ℚ) ≤ 100) (L := fun g => 44 * L g) ?_
  intro g
  specialize nom g
  unfold selectedTarget at nom
  linarith only [(costTarget_bounds odd pos).2,fixed,nom,slack]

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.costTarget_bounds
#print axioms ECPoints.Curve.Sampling.Moments.Counts.cost_upper
#print axioms ECPoints.Curve.Sampling.Moments.Counts.cost_initial
#print axioms ECPoints.Curve.Sampling.Moments.Counts.cost_budget

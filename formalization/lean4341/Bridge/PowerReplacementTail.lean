import Bridge.PowerReplacementFilter
import Bridge.PowerReplacementCondition

/-!
# A cut and the original weighted rank tail

The entire initial rejection and the lost survivors are charged at
their actual mass, with no double counting. Both the threshold and
the upper bound concern the original assignments.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 110000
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
variable (m : ℕ)
variable {Ω Γ : Type} [Fintype Ω]

namespace Experiment
variable {E p d m} (P : Experiment E p d m Ω Γ)
variable (good : Ω → Prop) [DecidablePred good]

def discarded := Selmer.Support.mass P.μ (fun ω => ¬good ω ∨ ¬P.alive m ω)

theorem split_weight :
    (P.keep good).weight + (P.keep (fun ω => ¬ good ω)).weight = P.weight :=
  Fintype.sum_subtype_add_sum_subtype good P.μ

theorem keep_le : (P.keep good).weight ≤ P.weight := by
  rw [← P.split_weight good]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => P.nonneg ω.val)

theorem split_loss :
    (P.keep good).lost + (P.keep (fun ω => ¬ good ω)).weight = P.discarded good := by
  unfold discarded Selmer.Support.mass
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  congr 1
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : P.alive m x.val <;> simp [x.property,keep,h]
  · apply Finset.sum_congr rfl
    intro x _
    rw [ite_eq_left (Or.inl x.property)]
    rfl

theorem split_upper (n : ℕ) :
    P.upper n ≤ (P.keep good).upper n + (P.keep (fun ω => ¬good ω)).weight := by
  unfold upper Selmer.Support.mass
  rw [← Fintype.sum_subtype_add_sum_subtype good]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro x _
  split
  · exact le_rfl
  · exact P.nonneg x.val

theorem charge (n : ℕ) (q : ℚ) (hq : 0 ≤ q)
    (h : (P.keep good).upper n ≤ (P.keep good).lost + q * (P.keep good).weight) :
    P.upper n ≤ P.discarded good + q * P.weight := by
  have hw := mul_le_mul_of_nonneg_left (P.keep_le good) hq
  linarith only [P.split_upper good n,P.split_loss good,h,hw]

omit [DecidablePred good] in
theorem check_on (known : P.Known)
    (past : ∀ i : Fin m, ∀ ω, good ω → P.alive (i.val+1) ω → ∀ x,
      P.tag i.val x = P.tag i.val ω → P.alive i.val x)
    (law : ∀ i : Fin m, ∀ ω, good ω → P.alive (i.val+1) ω → P.Frequency i ω) :
    P.CheckedOn good := by
  constructor
  · intro i ω hg ha x hx
    exact past i ω hg ha x ((P.mem_bucket i ω x).mp hx).2
  intro i ω hg ha
  unfold test
  rw [P.bucket_fibre known i ω]
  intro x hx ne
  have h := law i ω hg ha x hx ne
  have hp : (0:ℚ) < p.val := by exact_mod_cast p.property.pos
  rw [tolerance,div_mul_eq_mul_div] at h
  rw [ZMod.card,mul_comm]
  exact (le_div_iff₀ (pow_pos hp _)).mp h

variable {P} (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) {t : ℕ}

theorem CheckedOn.counted
    (L : P.CheckedOn (fun ω => (P.draw ω).A.hits.card ≤ t))
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (budget : (2:ℚ) ^ allowance (c₃ E p) t m ≤ 3^m) (n : ℕ) :
    P.upper n ≤ P.discarded (fun ω => (P.draw ω).A.hits.card ≤ t) +
      (13/2) * P.weight / 2^n := by
  rw [mul_div_right_comm]
  apply P.charge _ n _ (by positivity)
  have h := L.keep (P.observable_count t)
  have e := (P.keep (fun ω => (P.draw ω).A.hits.card ≤ t)).start odd hi
    (t := t) (fun ω => ω.property)
  rw [div_mul_eq_mul_div]
  exact h.tail odd hi _ e budget n

include odd hi in
theorem CheckedOn.window
    (L : P.CheckedOn (fun ω => (P.draw ω).A.hits.card ≤ t))
    {u δ : ℚ} (w : Window u δ (c₃ E p) t m) (small : 1580 * δ ≤ 337 * u) (n : ℕ) :
    P.upper n ≤ P.discarded (fun ω => (P.draw ω).A.hits.card ≤ t) +
      (13/2) * P.weight / 2^n :=
  L.counted odd hi (w.budget small) n

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.charge
#print axioms ECPoints.PowerLocal.Replacement.Experiment.CheckedOn.window

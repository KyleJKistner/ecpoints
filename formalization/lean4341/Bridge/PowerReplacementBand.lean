import Bridge.PowerReplacementSplit
import Bridge.PowerReplacementCondition

/-!
# Two complete-splitting counts for a single prime band

A prime may have many markings. Only its total weight enters the
one-coordinate test. Relative errors at most 4/49 in two split-prime
counts suffice for every odd p, including p = 3.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField

namespace Split

theorem All.below {K L : IntermediateField ℚ QB} {q : Nat.Primes} (h : All L q) (le : K ≤ L) :
    All K q := by
  have hsub : L.fixingSubgroup ≤ K.fixingSubgroup := by
    intro g hg
    rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    exact fun x hx => hg x (le hx)
  exact ⟨fun g hg => hsub (h.1 g hg),hsub h.2⟩

structure Band where
  primes : Finset Nat.Primes
  ω : Nat.Primes → ℚ
  expected : ℚ

namespace Band
variable (B : Band) (K L : IntermediateField ℚ QB)

def mass := ∑ q ∈ B.primes, if All K q then B.ω q else 0
def count := (finrank ℚ K : ℚ) * B.mass K

def enough := 45 * B.expected ≤ 49 * B.count K
def few := 49 * B.count K ≤ 53 * B.expected

theorem of_error (h : |B.count K - B.expected| ≤ 4/49 * B.expected) :
    B.enough K ∧ B.few K := by
  unfold enough few
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem ratio (p : Nat.Primes) (odd : 3 ≤ p.val)
    (positive : 0 < finrank ℚ K) (degree : finrank ℚ L = finrank ℚ K * p.val^2)
    (pos : 0 ≤ B.mass K) (low : B.enough K) (high : B.few L) :
    B.mass L ≤ Experiment.tolerance p * B.mass K := by
  have hp : (3:ℚ) ≤ p.val := by exact_mod_cast odd
  have hp' : (0:ℚ) < p.val := by linarith
  have hd : (0:ℚ) < (finrank ℚ K : ℚ) := by exact_mod_cast positive
  unfold enough count at low
  unfold few count at high
  rw [degree,Nat.cast_mul,Nat.cast_pow] at high
  have first : B.mass L * (p.val:ℚ)^2 ≤ 53/45 * B.mass K := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [low,high]
  rw [Experiment.tolerance,div_mul_eq_mul_div,le_div_iff₀ (pow_pos hp' _)]
  exact first.trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) pos)

variable {X : Type} [Fintype X] (q : X → Nat.Primes) (w : X → ℚ)

/-- The sum of marking weights over each eligible prime is exactly
the stated weight of that prime. -/
structure Reads : Prop where
  belongs : ∀ a, q a ∈ B.primes
  atom : ∀ v ∈ B.primes, (∑ a, if q a = v then w a else 0) = if All K v then B.ω v else 0

variable {B K L q w}

theorem Reads.read (h : B.Reads K q w) (P : Nat.Primes → Prop) :
    (∑ a, if P (q a) then w a else 0) =
      ∑ v ∈ B.primes, if All K v ∧ P v then B.ω v else 0 := by
  have e (v) (hv : v ∈ B.primes) :
      (if All K v ∧ P v then B.ω v else 0) =
        ∑ a, if q a = v then (if P (q a) then w a else 0) else 0 := by
    by_cases hp : P v
    · simp only [hp,and_true]
      rw [← h.atom v hv]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases eq : q a = v <;> simp [eq,hp]
    · have he : ¬(All K v ∧ P v) := fun a => hp a.2
      rw [ite_eq_right he]
      symm
      apply Finset.sum_eq_zero
      intro a _
      by_cases eq : q a = v <;> simp [eq,hp]
  rw [Finset.sum_congr rfl e,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [h.belongs a]

theorem Reads.total (h : B.Reads K q w) : (∑ a, w a) = B.mass K := by
  simpa only [mass,and_true,ite_true] using h.read (fun _ => True)

theorem Reads.marked (h : B.Reads K q w) (le : K ≤ L) :
    (∑ a, if All L (q a) then w a else 0) = B.mass L := by
  rw [h.read,mass]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : All L v
  · simp only [h,h.below le,and_self,ite_true]
  · simp only [h,and_false,ite_false]

end Band
end Split
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Split.Band.ratio
#print axioms ECPoints.PowerLocal.Replacement.Split.Band.Reads.marked

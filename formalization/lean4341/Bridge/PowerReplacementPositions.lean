import Bridge.PowerReplacementRecorded
import Bridge.PowerReplacementSwap

/-!
# Exposures in interval order

Each position has its own finite sample space. A mark may include
the prime, an orientation and a label. Equally, a label indexed by
position can be fixed in advance in a stratum. The only restrictions
relating different draws are equality of the initial table and locality
of each exposed entry.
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

namespace Positions
variable {m : ℕ} (X : Fin m → Type)

abbrev Past := ∀ j, Option (X j)

def past (n : ℕ) (y : Row X) : Past X :=
  fun j => if j.val < n then some (y j) else none

variable {X}

theorem agree {n} {y z : Row X} (h : past X n y = past X n z) {j : Fin m} (hj : j.val < n) :
    y j = z j := by
  have hs := congrFun h j
  simp only [past,ite_eq_left hj,Option.some.injEq] at hs
  exact hs

theorem initial {n l} {y z : Row X} (h : past X n y = past X n z) (hl : l ≤ n) :
    past X l y = past X l z := by
  funext j
  by_cases hj : j.val < l
  · simp only [past,ite_eq_left hj,agree h (lt_of_lt_of_le hj hl)]
  · simp only [past,ite_eq_right hj]

theorem unchanged (y : Row X) (i : Fin m) (a : X i) :
    past X i.val ((exchange X i).reset y a) = past X i.val y := by
  funext j
  by_cases hj : j.val < i.val
  · have he : j ≠ i := fun e => Nat.lt_irrefl i.val (e ▸ hj)
    simp only [past,ite_eq_left hj,exchange,Function.update_of_ne he]
  · simp only [past,ite_eq_right hj]

end Positions

open Positions

/-- A fixed stratum. Its total mass can be arbitrary. -/
structure Intervals (X : Fin m → Type) [∀ i, Fintype (X i)] where
  draw : Row X → Draw E p d m
  prime : ∀ i, X i → Nat.Primes
  location : ∀ y i, (draw y).place i = prime i (y i)
  base : ∀ y z, (draw y).record 0 = (draw z).record 0
  entry : ∀ y z i, y i = z i → (draw y).slot i = (draw z).slot i
  w : ∀ i, X i → ℚ
  nonneg : ∀ i a, 0 ≤ w i a
  pos : ∀ i, 0 < ∑ a, w i a

namespace Intervals
variable {E p d m} {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Intervals E p d m X)

theorem known {n : ℕ} (hn : n ≤ m) {y z : Row X} (h : past X n y = past X n z) :
    (B.draw y).A.Match ((B.draw y).future n) (B.draw z).A ((B.draw z).future n) := by
  apply Assignment.match_of_table
  exact Draw.record_eq hn (B.base y z) fun j hj => B.entry y z j (agree h hj)

theorem space_eq {n : ℕ} (hn : n ≤ m) {y z : Row X} (h : past X n y = past X n z) :
    (B.draw y).current n = (B.draw z).current n :=
  (B.draw y).A.same_space _ _ _ (B.known hn h)

theorem total_eq (y z : Row X) : (B.draw y).A.hits.card = (B.draw z).A.hits.card := by
  have h := Assignment.match_of_table _ _ _ _ (B.base y z)
  exact (B.draw y).same_total (Nat.zero_le m) ((B.draw y).A.same_view _ _ _ h)

/-- A test of just one finite mark law against each nonzero old class. -/
def test (i : Fin m) (y : Row X) : Prop :=
  ∀ x ∈ (B.draw y).current i.val, x ≠ 0 →
    (∑ a, if restrictAt E p (B.prime i a) x = 0 then B.w i a else 0) ≤
      Experiment.tolerance p * ∑ a, B.w i a

theorem test_eq (i : Fin m) {y z : Row X} (h : past X i.val y = past X i.val z) :
    B.test i y = B.test i z := by
  unfold test
  rw [B.space_eq i.isLt.le h]

def model : Experiment E p d m (Row X) (Past X) where
  draw := B.draw
  μ := weight B.w
  nonneg y := Finset.prod_nonneg fun i _ => B.nonneg i (y i)
  tag := past X
  alive n y := ∀ j : Fin m, j.val < n → B.test j y

theorem model_known : B.model.Known :=
  fun i _ _ h => B.known i.isLt.le h

theorem survived (i : Fin m) (y : Row X) (h : B.model.alive (i.val+1) y)
    (z : Row X) (he : B.model.tag i.val z = B.model.tag i.val y) : B.model.alive i.val z := by
  intro j hj
  rw [B.test_eq j (initial he hj.le)]
  exact h j (Nat.lt_succ_of_lt hj)

end Intervals
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Intervals.total_eq
#print axioms ECPoints.PowerLocal.Replacement.Intervals.model_known
#print axioms ECPoints.PowerLocal.Replacement.Intervals.survived

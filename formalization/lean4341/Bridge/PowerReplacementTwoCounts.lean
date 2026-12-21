import Bridge.PowerReplacementSupport
import Bridge.PowerReplacementBand

/-!
# A pair of split-prime inequalities gives the one-coordinate test

The base count is shared by all old classes. Each nonzero old class
requires one upper count for a degree-p² extension of that same base.
Primes of zero weight need no congruence assumption.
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
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions

namespace Split.Band.Reads

variable {X : Type} [Fintype X] {B : Band} {K : IntermediateField ℚ QB}
  {q : X → Nat.Primes} {w : X → ℚ} (h : B.Reads K q w)

include h in
theorem split_of_pos (nonneg : ∀ a, 0 ≤ w a) (a : X) (ne : w a ≠ 0) : All K (q a) := by
  by_contra no
  have z := h.atom (q a) (h.belongs a)
  rw [ite_eq_right no] at z
  have le : (if q a = q a then w a else 0) ≤ ∑ b, if q b = q a then w b else 0 :=
    Finset.single_le_sum (f := fun b => if q b = q a then w b else 0)
      (fun b _ => by split; exact nonneg b; exact le_rfl) (Finset.mem_univ a)
  rw [ite_eq_left rfl,z] at le
  exact ne (le_antisymm le (nonneg a))

end Split.Band.Reads

namespace Intervals
variable {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Intervals E p d m X)

theorem good (i : Fin m) (y : Row X) (a : X i) : ¬bad E p (B.prime i a) := by
  let z := (exchange X i).reset y a
  have eq : (B.draw z).place i = B.prime i a :=
    (B.location z i).trans (congrArg (B.prime i) ((exchange X i).get y a))
  rw [← eq]
  exact ((B.draw z).A.active_of_hit ((B.draw z).effective i)).1

variable (i : Fin m) (y : Row X) (n : ℕ) (I : Split.Band)
  (read : I.Reads (Split.lower E p n) (B.prime i) (B.w i))

include read in
theorem zero_mass (z : Cycle E p) (hz : Split.cls E p z ∈ (B.draw y).current i.val) :
    (∑ a, if restrictAt E p (B.prime i a) (Split.cls E p z) = 0 then B.w i a else 0) =
      I.mass (Split.upper E p n z) := by
  rw [← read.marked (Split.inclusion E p n z)]
  apply Finset.sum_congr rfl
  intro a _
  by_cases zero : B.w i a = 0
  · simp only [zero,ite_self]
  have good := B.good i y a
  have ne : B.prime i a ≠ p := fun e => good (.inl e)
  have hg : Ramification.Good E (B.prime i a) := by_contra fun h => good (.inr h)
  have h := (Split.lower_iff E p n _ ne hg).mp (read.split_of_pos (B.nonneg i) a zero)
  have eq := Split.upper_iff E p n z _ ne hg h.1 h.2 (B.unram i y hz a)
  simp only [eq]

include read in
theorem test_of_split (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (low : I.enough (Split.lower E p n))
    (high : ∀ z : Cycle E p, Split.cls E p z ∈ (B.draw y).current i.val →
      Split.cls E p z ≠ 0 → I.few (Split.upper E p n z)) :
    B.test i y := by
  intro x hx ne
  obtain ⟨z,rfl⟩ := Split.witness E p x
  rw [B.zero_mass i y n I read z hx,read.total]
  let _ := (Split.lower_galois E p n).1
  have hb : 0 ≤ I.mass (Split.lower E p n) := by rw [← read.total]; exact (B.pos i).le
  exact I.ratio _ _ p odd finrank_pos (Split.degree E p n z odd hi ne) hb low (high z hx ne)

end Intervals
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Intervals.zero_mass
#print axioms ECPoints.PowerLocal.Replacement.Intervals.test_of_split

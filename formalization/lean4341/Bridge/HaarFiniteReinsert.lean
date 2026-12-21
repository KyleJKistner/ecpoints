import Bridge.PowerLocalBoxReads
import Bridge.HaarFiniteSurjective

/-!
# Restoring the excluded factors after resampling

The original wild character and the excluded tame data are retained.
An alternative reduced sample therefore gives a character bounded by
the very same outer conductor cutoff. Its labels recover the alternative.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

open ECPoints.PowerLocal.Box

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {X Y : ℝ} {p : Nat.Primes} {n : ℕ}

variable (T : PrimeSet) (a : Coordinates p n G X)
  (y : Sample G ({p} ∪ T) (adjusted T a))

def reinsert : Coordinates p n G X :=
  ⟨a.1, Split.restore (X := X / (cost a.1 : ℝ)) (Split.record T a.2) y⟩

def redrawn : Characters G X := realize (reinsert T a y)

theorem reinsert_self : reinsert T a (reduced T a) = a := by
  simp only [reinsert,reduced,Split.restore_record]

theorem redrawn_self : redrawn T a (reduced T a) = realize a := by
  rw [redrawn,reinsert_self]

theorem redrawn_reads : Reads y (redrawn T a y).val := by
  refine ⟨(redrawn T a y).property.1,?_⟩
  intro q hq
  have hp : q ≠ p := fun e => hq (Finset.mem_union_left _ (Finset.mem_singleton.mpr e))
  have ht : q ∉ T := fun h => hq (Finset.mem_union_right _ h)
  unfold redrawn
  rw [read_value (reinsert T a y) hp]
  exact (Split.value_restore (X := X / (cost a.1 : ℝ)) (Split.record T a.2) y q).trans
    (ite_eq_right ht)

theorem redrawn_injective : Injective (redrawn T a) := by
  intro y z h
  apply Split.ext
  intro q
  by_cases hq : q ∈ ({p} ∪ T : PrimeSet)
  · rw [Split.value_off y (fun hy => Split.outside y hy hq),
      Split.value_off z (fun hz => Split.outside z hz hq)]
  rw [← (redrawn_reads T a y).value q hq,← (redrawn_reads T a z).value q hq,h]

theorem redrawn_wild (i : GLoc p) (hi : i ∈ inertia p) :
    (redrawn T a y).val (loc p i) = (realize a).val (loc p i) :=
  (combine_wild a.1 (reinsert T a y).2 i hi).trans (combine_wild a.1 a.2 i hi).symm

theorem redrawn_excluded {q : Nat.Primes} (hq : q ∈ T) (hqp : q ≠ p) :
    read (redrawn T a y).val q = read (realize a).val q := by
  unfold redrawn
  rw [read_value _ hqp, read_value _ hqp]
  exact (Split.value_restore (X := X / (cost a.1 : ℝ)) (Split.record T a.2) y q).trans
    ((ite_eq_left hq).trans (Split.badValue_record T a.2 hq))

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.redrawn_self
#print axioms ECPoints.Conductor.HaarFinite.Tame.redrawn_reads
#print axioms ECPoints.Conductor.HaarFinite.Tame.redrawn_injective
#print axioms ECPoints.Conductor.HaarFinite.Tame.redrawn_wild
#print axioms ECPoints.Conductor.HaarFinite.Tame.redrawn_excluded

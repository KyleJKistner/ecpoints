import Mathlib.Data.Fin.Tuple.Sort

/-!
# Enumerating a subset by decreasing projected degree, using increasing primes for ties
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Finset
open scoped Classical


variable {A : Type} [LinearOrder A] (s : Finset A) (w : A → ℕ)

def sortWeight (i : Fin s.card) : ℕᵒᵈ := OrderDual.toDual (w (s.orderEmbOfFin rfl i))

def enumerate (i : Fin s.card) : A := s.orderEmbOfFin rfl (Tuple.sort (sortWeight s w) i)

theorem enumerate_mem (i : Fin s.card) : enumerate s w i ∈ s :=
  s.orderEmbOfFin_mem rfl _

theorem enumerate_distinct : Function.Injective (enumerate s w) :=
  (s.orderEmbOfFin rfl).injective.comp (Tuple.sort (sortWeight s w)).injective

theorem enumerate_range : Set.range (enumerate s w) = (↑s : Set A) := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact enumerate_mem _ _ _
  · intro h
    obtain ⟨j,hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨a,h⟩
    obtain ⟨i,hi⟩ := (Tuple.sort (sortWeight s w)).surjective j
    refine ⟨i,?_⟩
    rw [enumerate,hi]
    exact congrArg Subtype.val hj

theorem enumerate_order : Antitone (fun i => w (enumerate s w i)) :=
  fun _ _ h => Tuple.monotone_sort (sortWeight s w) h

theorem enumerate_tie {i j : Fin s.card} (h : i < j)
    (e : w (enumerate s w i) = w (enumerate s w j)) :
    enumerate s w i < enumerate s w j := by
  have rule := (Tuple.eq_sort_iff.mp (rfl : Tuple.sort (sortWeight s w) = _)).2
  exact (s.orderEmbOfFin rfl).strictMono (rule i j h (congrArg OrderDual.toDual e))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.enumerate_distinct
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.enumerate_range
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.enumerate_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.enumerate_tie

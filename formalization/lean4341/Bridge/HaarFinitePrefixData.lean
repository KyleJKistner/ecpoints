import Bridge.HaarFiniteJetTargets
import Bridge.HaarFinitePrefixNil
import Bridge.HaarFinitePrefixStar

/-!
# Concrete hypotheses for the archived one-pair evaluation

The prefix ring retains variables for the full array, with unused slots
specialized to zero. Its maximal ideal is killed in degree j. Entries
of the prescribed next matrix have degree j minus one. The residue field
and its scalar section, the signed star and the nilpotence exponent are
fixed here, independently of the chosen finite realization.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 370000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open DualNumber TrivSqZeroExt
open scoped Classical Selmer.Pairing

variable {p : Nat.Primes} {d j l : ℕ} {I : Type}
local notation "C₀" => PrefixRing p j l
local notation "K" => ZMod p.val
local notation "Q" => Fin j × Fin l

theorem jetTarget_coeff_zero (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l)
    (hq : q ∉ P) (v : K) (U : Finset (Fin j × Fin l)) (hu : U.card ≠ j - 1) :
    stepCoeff P q (columnCoeff v) U = 0 := by
  unfold stepCoeff
  split
  · next hs =>
    apply Finset.sum_eq_zero
    intro c _
    apply ite_eq_right
    intro he
    have hc := congrArg Finset.card he
    have hn : q ∉ U := fun h => hq (hs h)
    rw [Finset.card_insert_of_notMem hn, graph_card, Fintype.card_fin] at hc
    omega
  · rfl

theorem jetTarget_high (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l) (hq : q ∉ P)
    (V : ResidualMatrix p d) (a b : Fin d) :
    jetTarget P q V a b ∈ (maximal (K) (Q) (j - 1)) ^ (j - 1) := by
  rw [jetTarget, Matrix.of_apply, polynomial]
  refine Ideal.sum_mem _ fun U _ => ?_
  by_cases hu : U.card = j - 1
  · apply Ideal.mul_mem_left
    have h := monomial_mem (K) (Q) (j - 1) U
    rwa [hu] at h
  · rw [jetTarget_coeff_zero P q hq _ U hu, map_zero, zero_mul]
    exact Ideal.zero_mem _

theorem prefix_finite (p : Nat.Primes) (j l : ℕ) :
    Finite (PrefixRing p j l) ∧ FiniteDimensional (ZMod p.val) (PrefixRing p j l) :=
  ⟨ReadRing.finite _ _ _, ReadRing.module_finite _ _ _⟩

theorem prefix_nilpotent (p : Nat.Primes) (j l : ℕ) :
    RingHom.ker (augmentation (ZMod p.val) (Fin j × Fin l) (j - 1)).toRingHom ^
      (j - 1 + 1) = ⊥ := ReadRing.nilpotent _ _ _

theorem prefix_units (x : C₀) (hx : augmentation (K) (Q) (j - 1) x ≠ 0) :
    IsUnit x := ReadRing.units _ _ x hx

theorem jetSlot_star (u : Fin j × Fin l ↪ I) (P : Finset (Fin j × Fin l)) (q : Fin j × Fin l)
    (i : I) :
    letI := signedStar (K) (Q) (j - 1)
    star (jetSlot p u P q i) = -jetSlot p u P q i := by
  let := signedStar (K) (Q) (j - 1)
  by_cases hi : i ∈ Set.range u
  · obtain ⟨r, rfl⟩ := hi
    by_cases hr : r = q
    · rw [hr, jetSlot_eps, Selmer.Pairing.star_eps]
    rw [jetSlot_apply, jetVariable, ite_eq_right hr]
    apply TrivSqZeroExt.ext
    · change star (oldVariable (K) (j - 1) P r) = -oldVariable (K) (j - 1) P r
      unfold oldVariable
      split
      · exact ReadRing.star_variable _ _ _ _
      · rw [star_zero, neg_zero]
    · change -star (0 : C₀) = -0
      rw [star_zero]
  · rw [jetSlot_unused u P q i hi]
    exact (star_zero (R := DualNumber (C₀))).trans neg_zero.symm

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.jetTarget_high
#print axioms ECPoints.Conductor.HaarFinite.prefix_finite
#print axioms ECPoints.Conductor.HaarFinite.prefix_nilpotent
#print axioms ECPoints.Conductor.HaarFinite.prefix_units
#print axioms ECPoints.Conductor.HaarFinite.jetSlot_star

import Bridge.HaarFiniteReadTargets
import Selmer.SwitchAny

/-!
# One new direction over the truncated prefix ring

The dual-number coefficient of a square-free polynomial keeps exactly
monomials containing the new position, with all other positions in the
old prefix. No ordering of the original switches is required here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 7000

namespace ECPoints.Conductor.HaarFinite.ReadRing

open DualNumber TrivSqZeroExt
open scoped Classical

variable {K Q : Type} [CommRing K] [DecidableEq Q] (e : ℕ)
  (P : Finset Q) (q : Q)
local notation "C₀" => Poly K Q e
local notation "β" => base K Q e
local notation "t" => variableAt K Q e

def oldVariable (K : Type) [CommRing K] (e : ℕ) (P : Finset Q) (i : Q) : Poly K Q e :=
  if i ∈ P then variableAt K Q e i else 0

def jetVariable (K : Type) [CommRing K] (e : ℕ) (P : Finset Q) (q i : Q) :
    DualNumber (Poly K Q e) :=
  if i = q then ε else algebraMap _ _ (oldVariable K e P i)

theorem oldVariable_sq (i : Q) : oldVariable K e P i * oldVariable K e P i = 0 := by
  by_cases hi : i ∈ P <;> simp [oldVariable, hi, square]

theorem jetVariable_sq (i : Q) : jetVariable K e P q i * jetVariable K e P q i = 0 := by
  by_cases hi : i = q
  · simp only [jetVariable, hi, ↓reduceIte, DualNumber.eps_mul_eps]
  · rw [jetVariable, ite_eq_right hi, ← map_mul, oldVariable_sq, map_zero]

theorem jetVariable_prod {T : Finset Q} (hq : q ∉ T) :
    (∏ i ∈ T, jetVariable K e P q i) =
      algebraMap (C₀) (DualNumber (C₀)) (∏ i ∈ T, oldVariable K e P i) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [jetVariable, ite_eq_right (show i ≠ q from fun h => hq (h ▸ hi))]

theorem oldVariable_prod (T : Finset Q) :
    (∏ i ∈ T, oldVariable K e P i) = if T ⊆ P then ∏ i ∈ T, (t) i else 0 := by
  by_cases h : T ⊆ P
  · rw [ite_eq_left h]
    exact Finset.prod_congr rfl fun i hi => ite_eq_left (h hi)
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero hi (ite_eq_right hn)

/-- The coefficient of a monomial after removing the new variable. -/
def stepCoeff (a : Finset Q → K) (U : Finset Q) : K :=
  if U ⊆ P then a (insert q U) else 0

def jetBase (K Q : Type) [CommRing K] (e : ℕ) : K →+* DualNumber (Poly K Q e) :=
  (algebraMap _ _).comp (base K Q e)

theorem jetTerm_snd (a : Finset Q → K) (T : Finset Q) :
    (jetBase K Q e (a T) * ∏ i ∈ T, jetVariable K e P q i).snd =
      if q ∈ T then (β) (a T) * ∏ i ∈ T.erase q, oldVariable K e P i else 0 := by
  by_cases hq : q ∈ T
  · rw [ite_eq_left hq, ← Finset.mul_prod_erase _ _ hq, jetVariable_prod e P q
      (Finset.notMem_erase q T)]
    simp only [jetVariable, ↓reduceIte, jetBase, RingHom.comp_apply, algebraMap_eq_inl,
      DualNumber.snd_mul, fst_inl, snd_inl]
    simp
  · rw [ite_eq_right hq, jetVariable_prod e P q hq]
    simp only [jetBase, RingHom.comp_apply, algebraMap_eq_inl, DualNumber.snd_mul,
      snd_inl, mul_zero, zero_mul, zero_add]

variable [Fintype Q]

theorem jetPolynomial_snd (a : Finset Q → K) (hq : q ∉ P) :
    (∑ T : Finset Q, jetBase K Q e (a T) * ∏ i ∈ T, jetVariable K e P q i).snd =
      polynomial e (stepCoeff P q a) := by
  rw [snd_sum]
  simp_rw [jetTerm_snd]
  rw [← Finset.sum_filter, polynomial]
  have outside (U : Finset Q) (hu : q ∈ U) :
      (β) (stepCoeff P q a U) * (∏ i ∈ U, (t) i) = 0 := by
    simp [stepCoeff, show ¬U ⊆ P from fun h => hq (h hu)]
  rw [← Finset.sum_subset (Finset.filter_subset (fun U : Finset Q => q ∉ U) Finset.univ)
    (fun U _ hu => outside U (by simpa using hu))]
  refine Finset.sum_bij' (fun T _ => T.erase q) (fun U _ => insert q U)
    (by simp) (by simp) (fun T hT => Finset.insert_erase (Finset.mem_filter.mp hT).2)
    (fun U hU => Finset.erase_insert (Finset.mem_filter.mp hU).2) ?_
  intro T hT
  rw [oldVariable_prod]
  have h := (Finset.mem_filter.mp hT).2
  simp only [stepCoeff, Finset.insert_erase h]
  split <;> simp

end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.jetVariable_sq
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.jetTerm_snd
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.jetPolynomial_snd

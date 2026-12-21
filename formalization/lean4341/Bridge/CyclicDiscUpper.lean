import Bridge.CyclicDiscShape

/-!
# Discriminant divisibility in the cyclic conductor sample

The minimal conductor embeds each field in its cyclotomic overfield.
Its square-free tame part and wild depth at most two make the
cyclotomic discriminant ceiling exact enough for a divisibility.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8500

namespace ECPoints.Conductor.Fields
open ECPoints.Discriminant ECPoints.Statement ECPoints.Conductor.HaarFinite
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

theorem as_cyclotomic {f : ℕ} (hf : 0 < f) :
    IsCyclotomicExtension {f} ℚ (cyclotomicSubfield f) := by
  have h := IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
    ({f} : Set ℕ) ℚ QB (fun n _ hn => ⟨North.zeta n, North.primitive_zeta hn⟩)
  have hset : {b : QB | ∃ n ∈ ({f} : Set ℕ), n ≠ 0 ∧ b ^ n = 1} =
      {ζ : QB | ζ ^ f = 1} := by
    ext
    simp [hf.ne']
  rw [hset] at h
  exact h

variable (p : Nat.Primes) (hp : 3 ≤ p.val)
local notation "C" => Multiplicative (ZMod p.val)

theorem degree_cyclic (F : IntermediateField ℚ QB) (h : hasGroup (C) F) :
    Module.finrank ℚ F = p.val := by
  obtain ⟨_,_,⟨e⟩⟩ := h
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr e.toEquiv]
  simp [Nat.card_eq_fintype_card,ZMod.card]

include hp in
theorem kw_valid (F : IntermediateField ℚ QB) (h : hasGroup (C) F) :
    0 < kwConductor F ∧ F ≤ cyclotomicSubfield (kwConductor F) := by
  obtain ⟨_,_,⟨e⟩⟩ := h
  have hw := Patching.marked_kw p hp (cyclic_group p) (marking F e)
  rw [fixed_marking] at hw
  exact Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ F ≤ cyclotomicSubfield n}) hw

include hp in
theorem disc_dvd_conductor (F : IntermediateField ℚ QB) (h : hasGroup (C) F) :
    discriminant F ∣ kwConductor F ^ (p.val - 1) := by
  obtain ⟨hf,hle⟩ := kw_valid p hp F h
  let : NumberField F := h.1
  let : NeZero (kwConductor F) := ⟨hf.ne'⟩
  let L := cyclotomicSubfield (kwConductor F)
  let : IsCyclotomicExtension {kwConductor F} ℚ L := as_cyclotomic hf
  let : NumberField L := IsCyclotomicExtension.numberField {kwConductor F} ℚ L
  let : Algebra F L := (IntermediateField.inclusion hle).toAlgebra
  have sh : Shape (Module.finrank ℚ F) (kwConductor F) := by
    rw [degree_cyclic p F h]
    exact conductor_shape_field p hp F h
  have hv := cyclotomic_dvd (K := F) (L := L) sh
  rw [degree_cyclic p F h] at hv
  simpa only [discriminant, dite_eq_left h.1] using hv

end ECPoints.Conductor.Fields

#print axioms ECPoints.Conductor.Fields.disc_dvd_conductor

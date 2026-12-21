import Bridge.PowerReplacementSplit

/-!
# Localization zero as complete splitting in a single-class field

One cocycle recording field has relative degree exactly p² over
the lower field. On split primes of that lower field, localization
to zero is equivalent to complete splitting in the recording field.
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
open Selmer.FibreSubgroup

namespace Split
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
  (z : Cycle E p)

abbrev singleton : Unit → Cycle E p := fun _ => z
abbrev cls := (boundaries (residual E p) (𝓝)).mkQ z
abbrev upper := fieldOf E p (level p n) (singleton E p z)

theorem witness (x : residualH1 E p) : ∃ z : Cycle E p, cls E p z = x :=
  (boundaries (residual E p) (𝓝)).mkQ_surjective x

theorem independent (hne : cls E p z ≠ 0) :
    LinearIndependent (ZMod p) (classes E p (singleton E p z)) :=
  linearIndependent_unique_iff.mpr hne

theorem degree (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) (hne : cls E p z ≠ 0) :
    finrank ℚ (upper E p n z) = finrank ℚ (lower E p n) * p.val^2 := by
  have h := joint_le E p (level p n) (singleton E p z) (level_lc p n)
  rw [upper,← over_mul h,field_over_joint E p _ _ odd hi (independent E p z hne) (level_lc p n),
    Fintype.card_unit,mul_one]

theorem inclusion : lower E p n ≤ upper E p n z :=
  joint_le E p (level p n) (singleton E p z) (level_lc p n)

theorem lower_galois : NumberField (lower E p n) ∧ IsGalois ℚ (lower E p n) := by
  obtain ⟨_,h⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  exact ⟨NumberField.of_module_finite ℚ _,h⟩

theorem upper_galois : NumberField (upper E p n z) ∧ IsGalois ℚ (upper E p n z) := by
  obtain ⟨_,h⟩ := galois E p (level p n) (singleton E p z) (level_lc p n)
  exact ⟨NumberField.of_module_finite ℚ _,h⟩

theorem upper_iff (q : Nat.Primes) (ne : q ≠ p) (good : Ramification.Good E q)
    (wide : width E p q = 2) (cong : p.val^(n+1) ∣ q.val-1)
    (unram : restrictAt E p q (cls E p z) ∈ unramifiedAt E p q) :
    All (upper E p n z) q ↔ restrictAt E p q (cls E p z) = 0 := by
  let _ := (upper_galois E p n z).1
  have lc := recording_lc E p (level p n) (singleton E p z) (level_lc p n)
  have hu : Unram (upper E p n z) q :=
    (recording_unramified_iff E p q (singleton E p z) n ne good).mpr fun _ => unram
  have hr := (width_two_iff E p q).mp wide
  have ht := (level_frob p n ne).mpr cong
  rw [upper,fieldOf,cut_iff _ lc q ((unram_iff_ker _ lc q).mp hu),
    recording_trivial,restrictAt_zero_iff E p q hr _ unram]
  exact ⟨fun h => h.2.2 (),fun h => ⟨hr,ht,fun _ => h⟩⟩

end Split
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Split.degree
#print axioms ECPoints.PowerLocal.Replacement.Split.upper_iff

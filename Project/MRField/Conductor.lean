import MRField.Depth

/-!
# Full finite conductor ideal and its norm
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Cond
open Finset
variable {K : Type} [Field K] [NumberField K] (ψ η : Hecke K)

def ideal : Ideal (𝓞 K) := ∏ v ∈ ram ψ, v.asIdeal ^ depth ψ v
def size : ℕ := (ideal ψ).absNorm

theorem formula : size ψ = ∏ v ∈ ram ψ, v.asIdeal.absNorm ^ depth ψ v := by
  simp only [size,ideal,map_prod,map_pow]

theorem qpos (v : FinPlace K) : 0 < v.asIdeal.absNorm :=
  lt_trans Nat.one_pos (NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem pos : 0 < size ψ := by
  rw [formula]
  exact prod_pos fun v _ => pow_pos (qpos v) _

@[simp] theorem size_one : size (1 : Hecke K) = 1 := by simp [formula]

theorem expand (T : Finset (FinPlace K)) (h : ram ψ ⊆ T) :
    size ψ = ∏ v ∈ T, v.asIdeal.absNorm ^ depth ψ v := by
  rw [formula]
  apply prod_subset h
  intro v _ hv
  rw [(zero ψ v).mpr (by simpa using hv),pow_zero]

theorem ram_bound (v : FinPlace K) (h : v ∈ ram ψ) : v.asIdeal.absNorm ≤ size ψ := by
  rw [formula]
  exact le_trans (Nat.le_self_pow ((positive ψ v).mpr h).ne' _) (Nat.le_of_dvd
    (prod_pos fun w _ => pow_pos (qpos w) _) (dvd_prod_of_mem _ h))

theorem pow (i : ℕ) : size (ψ ^ i) ≤ size ψ := by
  have sub : ram (ψ ^ i) ⊆ ram ψ := fun v hv =>
    (positive ψ v).mp (((positive _ _).mpr hv).trans_le (pow_le _ _ _))
  rw [expand _ _ sub, formula ψ]
  exact Finset.prod_le_prod fun v _ => Nat.pow_le_pow_right (qpos v) (pow_le ψ v i)

theorem div : size (ψ / η) ≤ size ψ * size η := by
  let T := ram ψ ∪ ram η
  have sub : ram (ψ / η) ⊆ T := by
    intro v hv
    have h := ((positive _ _).mpr hv).trans_le (div_le ψ η v)
    rw [lt_max_iff,positive,positive] at h
    exact mem_union.mpr h
  rw [expand _ T sub,expand ψ T subset_union_left,expand η T subset_union_right,
      ← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro v _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (qpos v) ((div_le _ _ _).trans (max_le (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)))

theorem finite_primes (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {v : FinPlace K | v.asIdeal.absNorm ≤ X}.Finite :=
  (show {I : Ideal (𝓞 K) | I.absNorm ≤ X}.Finite from
    Ideal.finite_setOfPred_absNorm_le X).preimage
    IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn

end Cond
end MRField
#print axioms MRField.Cond.div

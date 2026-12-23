import MRField.PrimeUpper
import OAI.NumberTheory.Transcendence.Arith.Prime.PrimeIdeal
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# Degree-one primes upstairs give all local choices downstairs
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Local IsLocalRing Prime.PIT
open scoped Topology
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {n : ℕ}

def bonus (n : ℕ) (v : FinPlace K) : ℝ :=
  if n ∣ v.asIdeal.absNorm - 1 then 1 else 0

theorem bonus_bounds (n : ℕ) (v : FinPlace K) : 0 ≤ bonus n v ∧ bonus n v ≤ 1 := by
  unfold bonus
  split <;> simp

theorem reduce {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (v : FinPlace L) (ht : ¬ v.resPrime.val ∣ n) : n ∣ v.asIdeal.absNorm - 1 := by
  have hn : n ≠ 0 := fun e => ht (e.symm ▸ dvd_zero _)
  let R := integers v.place.Completion
  let F := res v.place.Completion
  have : Finite F := Nat.finite_of_card_ne_zero (v.card_res ▸ (Cond.qpos v).ne')
  have hz := hζ.map_of_injective (algebraMap L v.place.Completion).injective
  let a : R := ⟨algebraMap L v.place.Completion ζ,(norm_one_of_pow_one hz.pow_eq_one hn).le⟩
  have hpr : IsPrimitiveRoot a n := ⟨Subtype.ext hz.pow_eq_one,
    fun i hi => hz.dvd_of_pow_eq_one i (congrArg Subtype.val hi)⟩
  have ha : IsPrimitiveRoot (residue R a) n := by
    refine ⟨by rw [← map_pow,hpr.pow_eq_one,map_one],fun i hi => hpr.dvd_of_pow_eq_one i ?_⟩
    exact root_of_unity_ext (Tame.unit v ht)
      (by rw [pow_right_comm,hpr.pow_eq_one,one_pow]) (one_pow n)
      (by rw [map_pow,hi,map_one])
  let z : Fˣ := (ha.isUnit hn).unit
  have he : n = orderOf z := by
    rw [← orderOf_units]
    exact ha.eq_orderOf
  rw [he,← v.card_res, ← Nat.card_units]
  exact orderOf_dvd_natCard z

omit [NumberField K] [NumberField L] in
theorem downstairs (f : K →+* L) (w : FinPlace L) (h : w.f = 1) :
    (w.comap f).f = 1 := by
  have he := FinPlace.f_eq (w := w) (i := f) rfl
  exact Nat.eq_one_of_dvd_one (dvd_of_mul_right_eq (w.relF f) (he.symm.trans h))

theorem plentiful (K : Type) [Field K] [NumberField K] (hn : n ≠ 0)
    {p : Nat.Primes} (hp : n < p.val) (h : (ones (CyclotomicField n K) p).Nonempty) :
    ∃ v : FinPlace K, v.resPrime = p ∧ q v = p.val ∧ bonus n v = 1 := by
  let L := CyclotomicField n K
  let f := algebraMap K L
  obtain ⟨w,hw⟩ := h
  obtain ⟨hw',h₁⟩ := mem_filter.mp hw
  have e := mem_pPlaces.mp hw'
  obtain ⟨ζ,hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (S := {n}) K L
    (Set.mem_singleton n) hn
  have ht : ¬ w.resPrime.val ∣ n := by rw [e]; exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) hp
  have hd := reduce hζ w ht
  have hv : (w.comap f).asIdeal.absNorm = p.val := by
    rw [FinPlace.absNorm_eq,FinPlace.resPrime_comap,downstairs f w h₁,pow_one,e]
  rw [w.absNorm_eq,h₁,pow_one,e] at hd
  exact ⟨w.comap f,by rw [FinPlace.resPrime_comap]; exact Subtype.ext e,
    by rw [q,hv],by simp [bonus,hv,hd]⟩

theorem mean (K : Type) [Field K] [NumberField K] :
    Tendsto (fun m : ℕ => log m / m * ∑ p ∈ primes m, ((ones K p).card : ℝ))
      atTop (𝓝 1) := by
  have := Thesis.assemblyStepLTheory
  exact hasMean_ones K

end Primes
end MRField
#print axioms MRField.Primes.plentiful
#print axioms MRField.Primes.mean

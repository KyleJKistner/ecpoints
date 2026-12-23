import MRField.Reserve

/-!
# Normalization at the reserve

A bounded-order prescription on the reserve which kills diagonal
S-units extends to a character unramified away from the reserve.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

theorem part_twice (x : Idele K) : part S (part S x) = part S x := by
  apply Idele.ext
  intro w
  by_cases hw : w ∈ region S
  · exact part_in _ hw
  rw [part_out _ hw,part_out _ hw]

theorem no_outside (hψ : ψ ∈ allowed S n) (hx : x ∈ level (region S)) :
    ψ x = ψ (part S x) := by
  rw [allowed_eq] at hψ
  have h := ((membership ψ _).mp hψ).1 (div_packs_block_mem_tail (finite_region S) hx)
  change ψ (x / part S x) = 1 at h
  rwa [map_div,div_eq_one_iff_eq (ψ.ne_zero _)] at h

theorem adjust (hn : n ≠ 0) (hr : Reserve n S u) (hψ : ψ^n = 1)
    (hk : ∀ a : Kˣ, a ∈ SUnits K u → ψ (part S (diag a)) = 1) :
    ∃ η ∈ allowed S n, ∀ x, η (part S x) = ψ (part S x) := by
  have hop := open_ray hn (finite_region S)
  have hd : diag.range ≤ ray (region S) n := le_sup_right
  have := Idele.finiteIndex hop hd
  let f := ψ.toChar.comp (part S) (continuous_part S)
  have h : (ray (region S) n).comap (part S) ≤ f.ker := by
    intro x hx
    obtain ⟨y,hy,_,⟨a,rfl⟩,he⟩ :=
      Subgroup.mem_sup.mp (show part S x ∈ raw (region S) n ⊔ diag.range from hx)
    obtain ⟨t,ht,_,⟨w,rfl⟩,he'⟩ := Subgroup.mem_sup.mp hy
    obtain ⟨z,hz,b,hb⟩ := hr.clear.factor w
    have eq : t * z ^ n * diag (b^n*a) = part S x := by
      change t * w ^ n = y at he'
      rw [map_mul,map_pow,← he,← he',hb,mul_pow]
      simp only [mul_assoc]
    have ha : b^n*a ∈ SUnits K u := by
      rw [← diag_mem_restricted]
      have ht' : t ∈ restricted K u := by
        change t ∈ level (places K u)
        rw [← hr.region_eq]
        exact tail_le_level _ _ ht
      refine ((restricted K u).mul_mem_cancel_left
        ((restricted K u).mul_mem ht' ((restricted K u).pow_mem hz n))).mp ?_
      rw [eq]
      change part S x ∈ level (places K u)
      rw [← hr.region_eq]
      exact part_level x
    change ψ (part S x) = 1
    rw [← part_twice x,← eq,map_mul (part S),map_mul (part S),map_pow (part S),part_tail ht,
      one_mul,map_mul ψ,map_pow ψ,← Hecke.pow_apply,hψ,hk _ ha,Hecke.one_apply,one_mul]
  obtain ⟨χ,hχ⟩ := extend_quotient hop (part S) f h
  let η := (Hecke.annEquiv hd).symm χ
  rw [allowed_eq]
  exact ⟨η.val,η.prop,fun x => hχ x⟩

theorem normalize (hn : n ≠ 0) (hr : Reserve n S u) (hψ : ψ ∈ allowed (insert v S) n)
    {φ : Hecke K} (hφ : φ^n = 1)
    (he : ∀ a : Kˣ, a ∈ SUnits K u → ψ (part S (diag a)) = φ (part S (diag a)))
    (hv : v ∉ S) :
    ∃ η ∈ allowed (insert v S) n, reading v η = reading v ψ ∧
      ∀ x, η (part S x) = φ (part S x) := by
  obtain ⟨ρ,hρ,eq⟩ := adjust (ψ := ψ / φ) hn hr (by rw [div_pow,hψ.1,hφ,div_one])
    (fun a ha => by rw [Hecke.div_apply,he _ ha,div_self (φ.ne_zero _)])
  refine ⟨ψ / ρ,?_,?_,?_⟩
  · have hh : ρ ∈ allowed (insert v S) n :=
      ⟨hρ.1,hρ.2.trans (subset_insert _ _)⟩
    rw [allowed_eq] at hψ hh ⊢
    exact Subgroup.div_mem _ hψ hh
  · have h : reading v ρ = 1 := silent.mpr (fun hv' => hv (hρ.2 hv'))
    rw [map_div,h,div_one]
  · intro x
    rw [Hecke.div_apply,eq,Hecke.div_apply,div_div_cancel₀ (ψ.ne_zero _)]

end Ray
end MRField
#print axioms MRField.Ray.normalize

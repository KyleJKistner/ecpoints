import MRField.Signature

/-!
# Extending readings of global elements to local units

A character of global elements killing local powers descends to an
open quotient. If it detects powers on units, the resulting alphabet
element generates the full alphabet.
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

theorem approximate (hn : n ≠ 0) (v : FinPlace K) (x : v.place.subgroup) :
    ∃ a : Kˣ, ∃ ha : isUnitAt v a,
      (⟨diag a v.place,ha⟩ : v.place.subgroup) / x ∈ modulus n v := by
  have ho := (v.place.isOpen_subgroup).inter
    ((local_open hn v.place).preimage (continuous_id.div_const x.val))
  obtain ⟨a,ha,hb⟩ := v.place.denseRange_algebraUnits.exists_mem_open ho
    ⟨x.val,x.prop,by
      change x.val / x.val ∈ powers _ n
      rw [div_self']
      exact Subgroup.one_mem _⟩
  exact ⟨a,ha,hb⟩

theorem extend_reading (v : FinPlace K) (hn : n ≠ 0) (f : Kˣ →* qbar)
    (hf : ∀ a, v.place.algebraUnits a ∈ powers v.place.Completionˣ n → f a = 1) :
    ∃ χ : Alphabet n v, ∀ (a : Kˣ) (ha : isUnitAt v a),
      χ.val ⟨diag a v.place,ha⟩ = f a := by
  let U := powers v.place.Completionˣ n
  have : U.FiniteIndex := v.finiteIndex_pow_range hn
  let g := (QuotientGroup.mk' U).comp v.place.algebraUnits
  have hker : g.ker ≤ f.ker := fun a ha =>
    hf a ((QuotientGroup.eq_one_iff (N := U) _).mp ha)
  obtain ⟨φ,hφ⟩ := extends_char g f hker
  let χ := Char.dualIncl (local_open hn v.place) φ.toHomUnits
  let ξ := χ.val.comp v.place.subgroup.subtype continuous_subtype_val
  exact ⟨⟨ξ,fun _ hx => χ.prop hx⟩,fun a _ => hφ a⟩

theorem faithful (hn : n ≠ 0) (χ : Alphabet n v)
    (hf : ∀ (a : Kˣ) (ha : isUnitAt v a), χ.val ⟨diag a v.place,ha⟩ = 1 →
      v.place.algebraUnits a ∈ powers v.place.Completionˣ n) :
    χ.val.ker = modulus n v := by
  refine le_antisymm ?_ χ.prop
  intro x hx
  obtain ⟨a,ha,h⟩ := approximate hn v x
  have hh : (⟨diag a v.place,ha⟩ : v.place.subgroup) ∈ χ.val.ker :=
    by simpa only [div_mul_cancel] using χ.val.ker.mul_mem (χ.prop h) hx
  have h' : (⟨diag a v.place,ha⟩ : v.place.subgroup) ∈ modulus n v := hf a ha hh
  simpa only [div_div_cancel] using (modulus n v).div_mem h' h

theorem all_powers (hn : n ≠ 0) (χ : Alphabet n v) (he : χ.val.ker = modulus n v) :
    orderOf χ.val = choices n v.place ∧
      ∀ ψ : Alphabet n v, ∃ d : ℕ, χ.val ^ d = ψ.val := by
  have : (powers v.place.Completionˣ n).FiniteIndex := v.finiteIndex_pow_range hn
  have hh : χ.val.ker.FiniteIndex := by rw [he]; infer_instance
  refine ⟨(χ.val.orderOf_eq hh).trans ?_,fun ψ => Char.pow_of_ker_le hh ?_⟩
  · rw [he]; rfl
  · rw [he]; exact ψ.prop

end Ray
end MRField
#print axioms MRField.Ray.all_powers

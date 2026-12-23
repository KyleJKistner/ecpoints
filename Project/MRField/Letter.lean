import MRField.Advantage
import MRField.Profile

/-!
# Actual tame labels and their sizes

We take characters on local units trivial on the intersection with
n-th powers. At a prime in the support the label is nontrivial.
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

abbrev modulus (n : ℕ) (v : FinPlace K) :=
  (powers v.place.Completionˣ n).comap v.place.subgroup.subtype

abbrev Alphabet (n : ℕ) (v : FinPlace K) := Char.ann (modulus n v)

theorem alphabet_size (hn : n ≠ 0) (v : FinPlace K) :
    Nat.card (Alphabet n v) = choices n v.place := by
  have : (powers v.place.Completionˣ n).FiniteIndex := v.finiteIndex_pow_range hn
  exact Char.card_ann' ((local_open hn v.place).preimage continuous_subtype_val)

instance alphabetFinite [NeZero n] (v : FinPlace K) : Finite (Alphabet n v) := by
  have hn : n ≠ 0 := NeZero.ne _
  have : (powers v.place.Completionˣ n).FiniteIndex := v.finiteIndex_pow_range hn
  apply Nat.finite_of_card_ne_zero
  rw [alphabet_size hn]
  exact Subgroup.FiniteIndex.index_ne_zero (H := modulus n v)

instance alphabetCount [NeZero n] (v : FinPlace K) : Fintype (Alphabet n v) :=
  Fintype.ofFinite _

abbrev Letter (n : ℕ) (v : FinPlace K) := {a : Alphabet n v // a ≠ 1}

theorem letters [NeZero n] (v : FinPlace K) :
    Primes.w n v = (Fintype.card (Letter n v) : ℝ) := by
  have h := alphabet_size (NeZero.ne n) v
  rw [Nat.card_eq_fintype_card] at h
  rw [Primes.w,weight,← h]
  congr 1
  have he := Fintype.card_subtype_compl (fun a : Alphabet n v => a = 1)
  rw [Fintype.card_subtype_eq] at he
  exact he.symm

def reading (v : FinPlace K) : Hecke K →* Char v.place.subgroup where
  toFun ψ := (ψ.component v.place).comp v.place.subgroup.subtype continuous_subtype_val
  map_one' := CFT.Char.ext fun _ => rfl
  map_mul' _ _ := CFT.Char.ext fun _ => rfl

theorem reading_apply (ψ : Hecke K) (v : FinPlace K) (x : v.place.subgroup) :
    reading v ψ x = ψ.component v.place x.val := rfl

theorem silent {ψ : Hecke K} : reading v ψ = 1 ↔ v ∉ Cond.ram ψ := by
  rw [Cond.mem_ram,not_not]
  exact ⟨fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩,
    fun h => CFT.Char.ext fun x => h x.val x.property⟩

theorem in_alphabet {ψ : Hecke K} (h : ψ^n = 1) (v : FinPlace K) :
    reading v ψ ∈ Alphabet n v := by
  rintro x ⟨y,hy⟩
  change y ^ n = x.val at hy
  rw [Char.mem_ker,reading_apply,← hy,map_pow,← Char.pow_apply,← Hecke.component_pow,h]
  rfl

def letter (v : FinPlace K) (ψ : Hecke K) (h : ψ^n = 1) (hv : v ∈ Cond.ram ψ) :
    Letter n v :=
  ⟨⟨reading v ψ,in_alphabet h v⟩,fun he => silent.mp (congrArg Subtype.val he) hv⟩

theorem letter_eq (ψ : Hecke K) (h : ψ^n = 1) (hv : v ∈ Cond.ram ψ) :
    (letter v ψ h hv).1.1 = reading v ψ := rfl

theorem alphabet_iff (hn : n ≠ 0) (a : Char v.place.subgroup) :
    a ∈ Alphabet n v ↔ a ^ n = 1 := by
  constructor
  · intro h
    exact CFT.Char.ext fun x => by
      rw [Char.pow_apply,← map_pow]
      exact h (show x ^ n ∈ modulus n v from ⟨x.val,rfl⟩)
  intro h x
  rintro ⟨y,hy⟩
  change y ^ n = x.val at hy
  have ho := mem_subgroup_ord.mpr x.property
  rw [← hy,v.ord_pow] at ho
  have hz := (mul_eq_zero.mp ho).resolve_left (by exact_mod_cast hn)
  let z : v.place.subgroup := ⟨y,mem_subgroup_ord.mp hz⟩
  have he : z ^ n = x := Subtype.ext hy
  rw [Char.mem_ker,← he,map_pow,← Char.pow_apply,h]
  rfl

end Ray
end MRField
#print axioms MRField.Ray.letters
#print axioms MRField.Ray.alphabet_iff

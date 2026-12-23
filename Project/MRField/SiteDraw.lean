import MRField.Sites
import MRField.ReadAvoid
import MRField.Thin

/-!
# Passing from the randomized group reading to actual local symbols

The conjugating coordinate disappears in the abelian Kummer quotient.
Each degree-one place contributes one copy of each letter of order n
as the unit used to power Frobenius varies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}

scoped instance rootsType (n : ℕ) [NeZero n] : Fintype (rootsOfUnity n qbar) :=
  Fintype.ofFinite _

def values (y : GroupOf I n) (j : I) : qbar := (y j).val

def localValues (α : I → Kˣ) (x : Letter m v) (j : I) := Ray.symbol x (α j)

def oneTotal (m n : ℕ) [NeZero m] (α : I → Kˣ)
    (f : (I → qbar) → ℝ) (v : FinPlace K) : ℝ :=
  ∑ a : Exact v m n, f (localValues α a.val)

theorem at_place (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (h : Safe S t L n r) (ha : ∀ j, Pole S (t j) (α j))
    (f : (I → qbar) → ℝ) (w : ↥(ones L r)) (x : GroupOf I n) :
    randomize n (f ∘ values)
      (read (groupMap hζ (algebraMap K L) α) h.clear w x) =
    oneTotal m n α f (w.val.comap (algebraMap K L)) / Fintype.card (ZMod n)ˣ := by
  obtain ⟨e,he⟩ := marking hζ h.tame hn (NeZero.ne m) hd h.clear w
    (i := algebraMap K L) rfl
  have hr := (mem.mp (downstairs (K := K) w.prop)).1
  rw [randomize,oneTotal,← e.sum_comp]
  congr 1
  refine sum_congr rfl fun b _ => congrArg f (funext fun j => ?_)
  rw [localValues,he b _ (h.units ha _ hr j),Frobenius.read,
    mul_comm x⁻¹, mul_assoc,inv_mul_cancel,mul_one]
  exact Units.val_pow_eq_pow_val _ _

def coefficient (K : Type) [Field K] (L : IntermediateField ℚ ℂ) [Algebra K L]
    (I : Type) [Fintype I] (n : ℕ) [NeZero n] : ℝ :=
  (Fintype.card (GroupOf I n) : ℝ) * (Module.finrank K L : ℝ) / Fintype.card (ZMod n)ˣ

theorem coeff_pos : 0 < coefficient K L I n := by
  have : 0 < Module.finrank K L := Module.finrank_pos
  unfold coefficient
  positivity

theorem per_prime (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) (hd : n ∣ m)
    (h : Safe S t L n r) (ha : ∀ j, Pole S (t j) (α j))
    (f : (I → qbar) → ℝ) :
    row (groupMap hζ (algebraMap K L) α) n (f ∘ values) r =
      coefficient K L I n * ∑ v ∈ sites K L r, oneTotal m n α f v := by
  rw [row,dite_eq_left h.clear]
  simp_rw [at_place hζ hn hd h ha f,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_sum,← sum_div]
  have he := sum_attach (ones L r) (fun w => oneTotal m n α f (w.comap (algebraMap K L)))
  rw [attach_eq_univ] at he
  rw [he,down_sum h.clear,coefficient]
  ring

end Sites
end MRField
#print axioms MRField.Sites.per_prime

import Selmer.LinePoisson

/-!
# Removing a bounded profile-dependent shift in total variation

The law of a nonnegative integer is specified by the supremum of its
finite sums with the indicated likelihood recurrence. No assumption
about distances between a count and its translates is used.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line.Poisson
open Finset
open scoped Classical
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

structure Distribution (b : F) extends Weights b where
  positive : 0 < b
  prob : (ℕ → Prop) → F
  norm : prob (fun _ => True) = 1
  series : ∀ A, IsLUB {x | ∃ K : ℕ, b^2 ≤ (K : F) ∧ x = toWeights.test K A} (prob A)

variable {b : F} (P : Distribution b)
namespace Distribution

theorem translate (A : ℕ → Prop) (c : ℤ) :
    |P.prob (fun i => A ((i : ℤ) + c).toNat) - P.prob A| ≤ (c.natAbs : F) * (1/b) := by
  let T := fun i : ℕ => A ((i : ℤ) + c).toNat
  rw [abs_sub_le_iff,sub_le_iff_le_add,sub_le_iff_le_add]
  constructor
  · apply (P.series T).2
    rintro x ⟨K,hK,rfl⟩
    have e := (abs_sub_le_iff.mp (P.toWeights.shift P.positive hK A c)).1
    exact (sub_le_iff_le_add.mp e).trans (add_le_add_left
      ((P.series A).1 ⟨K,hK,rfl⟩) _)
  · apply (P.series A).2
    rintro x ⟨K,hK,rfl⟩
    have e := (abs_sub_le_iff.mp (P.toWeights.shift P.positive hK A c)).2
    exact (sub_le_iff_le_add.mp e).trans (add_le_add_left
      ((P.series T).1 ⟨K,hK,rfl⟩) _)

end Distribution

/-- A finite record drawn independently of the Poisson count. -/
structure Independent (Λ : Type*) [Fintype Λ] (b : F) where
  count : Distribution b
  weight : Λ → F
  nonneg : ∀ l, 0 ≤ weight l
  norm : ∑ l, weight l = 1

namespace Independent
variable {Λ Ω : Type*} [Fintype Λ] [Fintype Ω] (M : Independent Λ b)

def prob (E : Λ → ℕ → Prop) : F := ∑ l, M.weight l * M.count.prob (E l)

def liftEvent (E : Λ → ℕ → Prop) (s : Λ → ℤ) (l : Λ) (i : ℕ) : Prop :=
  E l ((i : ℤ) + s l).toNat

theorem smooth (E : Λ → ℕ → Prop) {s : Λ → ℤ} {B : ℕ}
    (size : ∀ l, |s l| ≤ (B : ℤ)) :
    |M.prob (liftEvent E s) - M.prob E| ≤ (B : F) * (1/b) := by
  have inside (l : Λ) :
      |M.count.prob (liftEvent E s l) - M.count.prob (E l)| ≤ (B : F) * (1/b) := by
    have small : (s l).natAbs ≤ B := by
      have e := size l
      rw [← Int.natCast_natAbs] at e
      exact_mod_cast e
    exact (M.count.translate (E l) (s l)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr small)
        (div_nonneg zero_le_one M.count.positive.le))
  unfold prob
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have e : (B : F) * (1/b) = ∑ l, M.weight l * ((B : F) * (1/b)) := by
    rw [← sum_mul,M.norm,one_mul]
  rw [e]
  refine sum_le_sum fun l _ => ?_
  rw [← mul_sub]
  refine abs_le.mpr ⟨?_,mul_le_mul_of_nonneg_left (abs_le.mp (inside l)).2 (M.nonneg _)⟩
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (abs_le.mp (inside l)).1 (M.nonneg _)


/-- The arithmetic comparison tests the profile and the count only.
    The dimension may be completely dependent on both. -/
def CountEstimate (ν : Trials.Law Ω) (retain : Ω → Λ) (n : Ω → ℕ) (τ : F) : Prop :=
  ∀ E : Λ → ℕ → Prop, |(ν.mass (fun a => E (retain a) (n a)) : F) - M.prob E| ≤ τ

theorem transfer (ν : Trials.Law Ω) (retain : Ω → Λ) (n d : Ω → ℕ)
    (s : Λ → ℤ) {B : ℕ} (size : ∀ l, |s l| ≤ (B : ℤ))
    {τ : F} (base : M.CountEstimate ν retain n τ) {loss : ℚ}
    (err : ν.mass (fun a => (d a : ℤ) ≠ (n a : ℤ) + s (retain a)) ≤ loss) :
    M.CountEstimate ν retain d ((loss : F) + τ + (B : F) * (1/b)) := by
  intro E
  let A := fun a => E (retain a) (d a)
  let U := fun a => liftEvent E s (retain a) (n a)
  let bad := fun a => (d a : ℤ) ≠ (n a : ℤ) + s (retain a)
  have eq (a) (good : ¬ bad a) : A a = U a := by
    have h : (d a : ℤ) = (n a : ℤ) + s (retain a) := not_not.mp good
    simp only [A,U,liftEvent,← h,Int.toNat_natCast]
  have near : |ν.mass A - ν.mass U| ≤ loss := by
    have le : ν.mass A ≤ ν.mass U + ν.mass bad := by
      apply ν.union
      intro a h
      exact or_iff_not_imp_right.mpr (fun good => (eq a good) ▸ h)
    have ge : ν.mass U ≤ ν.mass A + ν.mass bad := by
      apply ν.union
      intro a h
      exact or_iff_not_imp_right.mpr (fun good => (eq a good).symm ▸ h)
    change ν.mass bad ≤ loss at err
    rw [abs_sub_le_iff]
    constructor <;> linarith only [le,ge,err]
  have near' : |(ν.mass A : F) - (ν.mass U : F)| ≤ (loss : F) := by
    rw [← Rat.cast_sub,← Rat.cast_abs,Rat.cast_le]
    exact near
  refine (abs_sub_le (ν.mass A : F) (M.prob (liftEvent E s)) _).trans
    (add_le_add ?_ (M.smooth E size))
  exact (abs_sub_le _ (ν.mass U : F) _).trans (add_le_add near' (base (liftEvent E s)))

/-- One can pay the absolute errors on disjoint observed strata.
    Rare histories require no uniform bound after conditioning. -/
theorem average {H : Type*} [Fintype H] (ν : Trials.Law Ω) (hist : Ω → H)
    (retain : Ω → Λ) (n d : Ω → ℕ) (s : Λ → ℤ) {B : ℕ} (size : ∀ l, |s l| ≤ (B : ℤ))
    {τ : F} (base : M.CountEstimate ν retain n τ) (err : H → ℚ)
    (per : ∀ h, ν.mass (fun a => hist a = h ∧ (d a : ℤ) ≠ (n a : ℤ) + s (retain a)) ≤ err h) :
    M.CountEstimate ν retain d (((∑ h, err h : ℚ) : F) + τ + (B : F) * (1/b)) := by
  apply M.transfer ν retain n d s size base
  rw [ν.fibres hist]
  exact sum_le_sum fun h _ => per h

end Independent
end Selmer.Line.Poisson

#print axioms Selmer.Line.Poisson.Distribution.translate
#print axioms Selmer.Line.Poisson.Independent.smooth
#print axioms Selmer.Line.Poisson.Independent.transfer
#print axioms Selmer.Line.Poisson.Independent.average

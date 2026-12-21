import Selmer.CycloQuotient
import Selmer.GeoGenerators
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# A complete uniformizer from a principal maximal ideal

The completion of a Noetherian domain at a principal maximal ideal
satisfies the exact regularity, factorization and convergence requirements
for the coefficient input of the point model.
-/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Coef

open Selmer.KummerPreimage Ideal IsLocalRing AdicCompletion

section Principal

variable {A : Type*} [CommRing A] (π : A)

theorem complete [IsPrecomplete (Ideal.span {π}) A] : Complete π := by
  intro f h
  have H := IsPrecomplete.prec' (I := Ideal.span {π}) f
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at H
  have aux {m n : ℕ} (hmn : m ≤ n) : π^m ∣ f m - f n := by
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ j hj ih =>
      rw [show f m - f (j+1) = f m - f j - (f (j+1) - f j) by abel]
      exact dvd_sub ih (dvd_trans (pow_dvd_pow _ hj) (h j))
  obtain ⟨x,hx⟩ := H @aux
  exact ⟨x,fun n => dvd_neg.mp (by rw [neg_sub]; exact hx n)⟩

theorem uniform [IsAdicComplete (Ideal.span {π}) A] [(Ideal.span {π}).IsMaximal]
    (reg : Function.Injective (fun x : A => π • x)) : Uniformizer π where
  regular := reg
  factor x hx := by
    classical
    let := isLocalRing_of_isAdicComplete_maximal (Ideal.span {π})
    have fail : ∃ n : ℕ, ¬ π ^ n ∣ x := by
      by_contra! h
      apply hx
      apply IsHausdorff.haus' (I := Ideal.span {π})
      simpa only [← Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,sub_zero,
        Ideal.span_singleton_pow,Ideal.mem_span_singleton] using h
    have bad := Nat.find_spec fail
    cases h : Nat.find fail with
    | zero => exact (bad (by rw [h,pow_zero]; exact one_dvd _)).elim
    | succ m =>
      have d : π ^ m ∣ x := by
        by_contra e
        exact Nat.find_min fail (by rw [h]; exact m.lt_succ_self) e
      obtain ⟨y,hy⟩ := d
      have unit : IsUnit y := by
        rw [← IsLocalRing.notMem_maximalIdeal,← IsLocalRing.eq_maximalIdeal
          (inferInstance : (Ideal.span {π}).IsMaximal),Ideal.mem_span_singleton]
        intro hd
        apply bad
        rw [h,pow_succ,hy]
        exact mul_dvd_mul_left _ hd
      exact ⟨m,unit.unit,hy⟩

end Principal

section Completion
variable {R : Type*} [CommRing R] (t : R)

abbrev I := Ideal.span {t}
abbrev J := AdicCompletion (I t) R
abbrev toJ := algebraMap R (J t)

theorem mapped :
    Ideal.map (toJ t) (I t) = I (toJ t t) := by
  unfold I
  rw [Ideal.map_span,Set.image_singleton]

theorem comp : IsAdicComplete (I (toJ t t)) (J t) := by
  rw [← mapped]
  exact AdicCompletion.isAdicComplete_self (I t) (Submodule.fg_span_singleton t)

theorem max [(I t).IsMaximal] : (I (toJ t t)).IsMaximal := by
  rw [← mapped]
  exact AdicCompletion.isMaximal_map_of_le (I t) (I t) le_rfl (Submodule.fg_span_singleton t)

theorem uniformizer [IsDomain R] [IsNoetherianRing R] [(I t).IsMaximal] (ht : t ≠ 0) : Uniformizer (toJ t t) := by
  let := comp t
  let := max t
  apply uniform
  intro x y h
  apply smul_right_injective (J t) ht
  change t • x = t • y
  rw [Algebra.smul_def,Algebra.smul_def]
  exact h

theorem kernel (x : J t) : evalOneₐ (I t) x = 0 ↔ toJ t t ∣ x := by
  change (evalOneₐ (I t)).toRingHom x = 0 ↔ _
  rw [← RingHom.mem_ker,ker_evalOneₐ_eq_map (I t) (Submodule.fg_span_singleton t)]
  exact Iff.trans (Iff.of_eq (congrArg (fun S : Ideal (J t) => x ∈ S) (mapped t))) Ideal.mem_span_singleton

end Completion
end ECPoints.Coef
#print axioms ECPoints.Coef.uniformizer

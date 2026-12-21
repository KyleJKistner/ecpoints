import Selmer.FrameTateWeil
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# The actual p-adic coefficient ring for TateData
-/
noncomputable section
set_option autoImplicit false
namespace ECPoints.Bridge
open PadicInt IsLocalRing
open Selmer.KummerPreimage

variable (p : ℕ) [hp : Fact p.Prime]

theorem residue (x : ℤ_[p]) : toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker,ker_toZMod,maximalIdeal_eq_span_p,Ideal.mem_span_singleton]

theorem uniform : Uniformizer (p : ℤ_[p]) where
  regular := fun _ _ h => mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) h
  factor x hx := ⟨x.valuation,unitCoeff hx,(unitCoeff_spec hx).trans (mul_comm ..)⟩

theorem complete : Complete (p : ℤ_[p]) := by
  intro f h
  have H := IsPrecomplete.prec' (I := maximalIdeal ℤ_[p]) f
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem, maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at H
  have aux {m n : ℕ} (hmn : m ≤ n) : (p:ℤ_[p])^m ∣ f m - f n := by
    induction n, hmn using Nat.le_induction with
    | base => rw [sub_self]; exact dvd_zero _
    | succ j hj ih =>
      rw [show f m - f (j+1) = f m - f j - (f (j+1) - f j) by abel]
      exact dvd_sub ih (dvd_trans (pow_dvd_pow _ hj) (h j))
  obtain ⟨x,hx⟩ := H @aux
  exact ⟨x,fun n => dvd_neg.mp (by rw [neg_sub]; exact hx n)⟩

end ECPoints.Bridge
#print axioms ECPoints.Bridge.complete

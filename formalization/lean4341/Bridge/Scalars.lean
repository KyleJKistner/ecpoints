import Bridge.Completion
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
  have : IsPrecomplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  exact ECPoints.Coef.complete _

end ECPoints.Bridge
#print axioms ECPoints.Bridge.complete

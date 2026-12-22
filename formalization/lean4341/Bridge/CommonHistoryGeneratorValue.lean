import Bridge.CommonHistoryStableTarget
import Bridge.PrimeWeightPower

/-!
# Cyclotomic compensation for a generator change in a finite recording
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.FrobeniusAverage
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open Selmer ECPoints.Global.Prime.Excision.Weight

section Value
variable {R W Γ ι : Type*} [CommRing R] [StarRing R] [AddCommGroup W] [Module R W]
    [Group Γ] {f : Translation.Form R W} [Finite W] (c : Frobenius.Cochain f Γ ι)
    {g : Γ} (hg : c.Silent g)

include hg in
/-- The mark contributes the inverse multiplier to the power. -/
theorem value_compensated (u : Power g) (δ : Γ) (hd : c.χ δ = (u.n:R)) :
    c.value (δ⁻¹ * g^u.n * δ) = c.value g := by
  have h := c.value_conj (u.silent c hg) δ⁻¹
  rw [inv_inv,u.value c hg,← hd,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at h
  exact h
end Value

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve ECPoints.Curve.Record ECPoints.Global.NorthBridge

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

theorem silent_of_power (g : GQ) (i : ℕ) (h : Silent E p (g^i)) :
    Silent E p g := by
  rw [residual_silent_iff] at h ⊢
  intro v e
  apply h
  clear h
  induction i with
  | zero => rw [pow_zero,map_one,Module.End.one_apply]
  | succ i ih => rw [pow_succ,map_mul,Module.End.mul_apply,e,ih]

theorem silent_conj_iff (g δ : GQ) :
    Silent E p (δ⁻¹*g*δ) ↔ Silent E p g := by
  rw [residual_silent_iff,residual_silent_iff]
  constructor
  · exact fixed_of_conj E p g δ
  · intro h
    apply fixed_of_conj E p _ δ⁻¹
    rwa [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,
      mul_assoc,mul_inv_cancel,mul_one]

theorem quiet_generators (n : ℕ) {A : Type*} [Group A] (o : BaseGal p n →* A)
    (T : A → Prop) (eq : ∀ x, T (o x) ↔ Silent E p x.val)
    (x y : BaseGal p n) (δ : GQ) (i j : ℕ)
    (he : y.val = δ⁻¹*x.val^i*δ) (hb : (o x ^ i) ^ j = o x) :
    T (o y) ↔ T (o x) := by
  rw [eq,eq,he,silent_conj_iff]
  refine ⟨silent_of_power E p _ _,?_⟩
  intro h
  have h' := (eq ((x^i)^j)).mp (by rw [map_pow,map_pow,hb]; exact (eq x).mpr h)
  exact silent_of_power E p _ j h'

#print axioms value_compensated
#print axioms quiet_generators

end ECPoints.Conductor.HaarFinite.FrobeniusAverage

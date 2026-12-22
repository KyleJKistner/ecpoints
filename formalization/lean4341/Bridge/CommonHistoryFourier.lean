import Bridge.CommonHistoryCounts
import Bridge.RadicalVector

/-!
# Fourier inversion with arbitrary additional predicates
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


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

def embed : QB →ₐ[ℚ] ℂ := IsAlgClosed.lift

variable {J : Type*} [Fintype J] {N : ℕ} [NeZero N]

theorem reading_norm (x : Kummer.Labels J N) (u : J → Fin N) :
    ‖embed (Kummer.reading x u)‖ = 1 := by
  apply Complex.norm_eq_one_of_pow_eq_one _ (NeZero.ne N)
  rw [← map_pow,Kummer.reading,← Finset.prod_pow]
  have one (j : J) : ((x j).val : QB) ^ N = 1 := congrArg Units.val (x j).property
  rw [Finset.prod_eq_one (fun j _ => by rw [pow_right_comm,one,one_pow]),map_one]

omit [NeZero N] in
theorem inversion (z x : Kummer.Labels J N) :
    ∑ u : J → Fin N, embed (Kummer.reading (x * z⁻¹) u) =
      if x = z then (Nat.card (J → Fin N):ℂ) else 0 := by
  by_cases h : x = z
  · simp [h,Kummer.reading,Nat.card_eq_fintype_card]
  · simp only [h,↓reduceIte]
    rw [← map_sum,Kummer.sum_reading _ (mt mul_inv_eq_one.mp h),map_zero]

variable {C : Type*} (T : C → Prop) (Λ : C → Kummer.Labels J N) (z : Kummer.Labels J N)

def test (u : J → Fin N) (x : C) : ℂ :=
  if T x then embed (Kummer.reading (Λ x * z⁻¹) u) else 0

theorem test_norm (u : J → Fin N) (x : C) :
    ‖test T Λ z u x‖ ≤ 1 := by
  unfold test
  split
  · exact (reading_norm _ _).le
  · simp

omit [NeZero N] in
theorem test_sum (x : C) :
    ∑ u : J → Fin N, test T Λ z u x =
      if T x ∧ Λ x = z then (Nat.card (J → Fin N):ℂ) else 0 := by
  by_cases h : T x
  · simpa [test,h] using inversion z (Λ x)
  · simp [test,h]

omit [NeZero N] in
theorem test_eq {u : J → Fin N} {x y : C}
    (c : T x ↔ T y) (e : Kummer.reading (Λ x) u = Kummer.reading (Λ y) u) :
    test T Λ z u x = test T Λ z u y := by
  simp only [test,Kummer.reading_mul,c,e]

#print axioms inversion
#print axioms test_eq

end ECPoints.Conductor.HaarFinite.FrobeniusAverage

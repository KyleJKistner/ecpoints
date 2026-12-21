import Bridge.PowerResampleCollapse

/-!
# Bounded tests on retained rows

The same one-sided error used for events controls every test in [0,1].
For a rank tail this allows the conditional upper bound to be truncated
at one before exposing any new labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

variable {Ω V : Type*} [Fintype Ω] [Fintype V]

theorem regroup_test (μ : Ω → ℚ) (f : Ω → V) (P : V → ℚ) :
    (∑ x, μ x * P (f x)) = ∑ y, atoms μ f y * P y := by
  simp only [atoms,mass,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm (f := fun y x => if f x = y then μ x * P y else 0)]
  simp

theorem bounded_of_events {a b : V → ℚ} {δ : ℚ}
    (ev : ∀ E : V → Prop, mass a E ≤ mass b E + δ)
    (P : V → ℚ) (h : ∀ y, 0 ≤ P y ∧ P y ≤ 1) :
    (∑ y, a y * P y) ≤ (∑ y, b y * P y) + δ := by
  have cut := ev (fun y => b y ≤ a y)
  apply sub_le_iff_le_add'.mp
  refine le_trans ?_ (sub_le_iff_le_add'.mpr cut)
  rw [mass,mass,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← sub_mul]
  split_ifs with hy
  · exact mul_le_of_le_one_right (sub_nonneg.mpr hy) (h y).2
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hy)) (h y).1).trans_eq
      (sub_self _).symm

theorem Fits.bounded {a : Ω → ℚ} {f : Ω → V} {b : V → ℚ} (keep : Fits a f b)
    (P : V → ℚ) (h : ∀ y, 0 ≤ P y ∧ P y ≤ 1) :
    (∑ y, b y * P y) ≤ (∑ x, a x * P (f x)) + ((∑ y, b y) - ∑ x, a x) := by
  rw [regroup_test a f P]
  exact bounded_of_events (fun E => by rw [← regroup a f]; exact keep.bound E) P h

theorem Fibre.upper_bounded {L : Type} [Fintype L] [Nonempty L] (r : Fibre L)
    (b : ℚ) (P : L → ℚ) (h : ∀ z, 0 ≤ P z ∧ P z ≤ 1) :
    (∑ x, r.μ x * P (r.read x)) ≤
      (∑ z, even L b z * P z) + (r.excess b + r.cost) := by
  rw [regroup_test]
  exact bounded_of_events (fun E => by rw [← regroup]; exact r.upper b E) P h

variable {D B : Type} [Fintype D] [Fintype B] {L : D → Type}
  [∀ d, Fintype (L d)] [∀ d, Nonempty (L d)]
  (r : ∀ d, Fibre (L d)) (b : D → ℚ) {e : Before r → B} {ν : B → ℚ}

theorem outside_bounded (keep : Fits (old r) e ν) (P : B → ℚ) (R : B → Prop)
    (Q : ∀ d, L d → ℚ)
    (ok : ∀ x, ¬R (e x) → P (e x) ≤ Q x.1 ((r x.1).read x.2))
    (h : ∀ y, 0 ≤ P y ∧ P y ≤ 1) (hq : ∀ d z, 0 ≤ Q d z ∧ Q d z ≤ 1) :
    (∑ y, ν y * P y) ≤ (∑ d, ∑ z, even (L d) (b d) z * Q d z) +
      mass ν R + ((∑ y, ν y) - ∑ x, old r x) + bill r b := by
  have hp : (∑ x, old r x * P (e x)) ≤
      (∑ x : Before r, old r x * Q x.1 ((r x.1).read x.2)) + mass (old r) (R ∘ e) := by
    rw [mass,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hn : 0 ≤ old r x := (r x.1).pos _
    simp only [Function.comp_apply]
    split_ifs with hx
    · exact (mul_le_of_le_one_right hn (h _).2).trans
        (le_add_of_nonneg_left (mul_nonneg hn (hq _ _).1))
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (ok x hx) hn
  have hc : (∑ x : Before r, old r x * Q x.1 ((r x.1).read x.2)) ≤
      (∑ d, ∑ z, even (L d) (b d) z * Q d z) + bill r b := by
    rw [Fintype.sum_sigma,bill,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ => (r d).upper_bounded (b d) (Q d) (hq d)
  linarith only [keep.bounded P h,hp,keep.lower R,hc]

end ECPoints.Resample

#print axioms ECPoints.Resample.outside_bounded

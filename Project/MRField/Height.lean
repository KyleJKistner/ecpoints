
import OAI.NumberTheory.ShaAV.Metric.Northcott
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Bounded-degree Northcott on a single classical model

The packing argument of OAI.NumberTheory.ShaAV.Metric.Northcott is used
here across fields. Two points may live over distinct degree-d fields.
For their separation use a field of degree at most d². For the norm
bound for one point only degree d is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Height

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC
open OAI.NumberTheory.ShaFiniteness SAV Real Module

def Small (X : PV) (d : ℕ) (x : X) : Prop :=
  ∃ K : Amb, NumberField K ∧ finrank ℚ K ≤ d ∧ X.Rat K x

theorem bounded_naive (X : PV) (d : ℕ) (B : ℝ) :
    {x | Small X d x ∧ X.naiveHeight x ≤ B}.Finite := by
  let s := {x | Small X d x ∧ X.naiveHeight x ≤ B}
  let C := max B 0
  have cp : 0 ≤ C := le_max_right _ _
  have bound : ∀ x ∈ s, X.naiveHeight x ≤ C :=
    fun _ hx => hx.2.trans (le_max_left _ _)
  have hb : TotallyBounded (X.coord '' s) := by
    refine (isCompact_closedBall 0 (exp (d * C))).totallyBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨K, _, hk, rat⟩ := hx.1
    rw [Metric.mem_closedBall, dist_zero_right, ← World.sup_one_eq_norm]
    refine (X.size_le_exp rat _).trans (exp_le_exp.mpr ?_)
    exact (mul_le_mul_of_nonneg_left (bound x hx) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) cp)
  let r := exp (-((d:ℝ) * d * (C + C + log 2)))
  have hr : 0 < r := exp_pos _
  obtain ⟨t, hts, ht, h⟩ := Metric.finite_approx_of_totallyBounded hb (r/2) (by positivity)
  refine Set.Finite.of_finite_image (ht.subset ?_) X.coord_injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, hyt, hd⟩ := Set.mem_iUnion₂.mp (h ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := hts hyt
  rcases eq_or_ne x y with rfl | hne
  · exact hyt
  exfalso
  obtain ⟨K, _, hk, rx⟩ := hx.1
  obtain ⟨L, _, hl, ry⟩ := hy.1
  have rl : X.Rat (K ⊔ L) x := fun i => (show K ≤ K ⊔ L from le_sup_left) (rx i)
  have rr : X.Rat (K ⊔ L) y := fun i => (show L ≤ K ⊔ L from le_sup_right) (ry i)
  have deg : (finrank ℚ ↥(K ⊔ L) : ℝ) ≤ d * (d:ℝ) := by
    exact_mod_cast (IntermediateField.finrank_sup_le K L).trans (Nat.mul_le_mul hk hl)
  have hlow : r ≤ X.chord (.inf 1) x y := by
    refine le_trans ?_ (X.chord_separation rl rr hne _)
    apply exp_le_exp.mpr
    apply neg_le_neg
    refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right deg (by positivity))
    exact add_le_add_left (add_le_add (bound x hx) (bound y hy)) _
  rw [Metric.mem_ball, dist_eq_norm, ← World.sup_one_eq_norm] at hd
  have hu := X.chord_le_sub (.inf 1) x y 1 1
  rw [one_smul, one_smul] at hu
  mist only [hd, hlow, hu]

theorem bounded [MetricKit] (X : AV) [X.Standard] [X.Algebraic] (d : ℕ) (B : ℝ) :
    {x | Small X.toPV d x ∧ X.height x ≤ B}.Finite := by
  refine (bounded_naive X.toPV d (B + asum (fun w => log (X.slack w)))).subset ?_
  rintro x ⟨hx, h⟩
  refine ⟨hx, ?_⟩
  obtain ⟨K, _, _, rat⟩ := hx
  unfold PV.naiveHeight
  linarith [(abs_le.mp (X.abs_height_sub rat.alg)).1]

theorem torsion [MetricKit] (X : AV) [X.Standard] [X.Algebraic] (d : ℕ) :
    {x | Small X.toPV d x ∧ IsOfFinAddOrder x}.Finite := by
  refine (bounded X d 0).subset ?_
  rintro x ⟨hx,h⟩
  refine ⟨hx, ?_⟩
  obtain ⟨K, _, _, rat⟩ := hx
  exact (X.height_tors rat.alg h).le

end MRField.Height
#print axioms MRField.Height.torsion

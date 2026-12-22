import Bridge.PowerReplacementRationalError

/-!
# Conjugation averages via rational level sets

The discrepancy of each fixed-field test can also be recovered from
rational conjugacy tests. The level decomposition preserves the error
constant in this direction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open Finset
variable {G : Type*} [Group G]

theorem conjugators_conj (P : G → Prop) (x g : G) :
    conjugators P (g⁻¹ * x * g) = conjugators P x := by
  apply Nat.card_congr
  refine (Equiv.mulLeft g).subtypeEquiv fun a => ?_
  change P (a⁻¹ * (g⁻¹ * x * g) * a) ↔ P ((g * a)⁻¹ * x * (g * a))
  simp only [mul_inv_rev,mul_assoc]

theorem conjugators_right (x g y : G) :
    conjugators (· = g⁻¹ * y * g) x = conjugators (· = y) x := by
  apply Nat.card_congr
  refine (Equiv.mulRight g⁻¹).subtypeEquiv fun a => ?_
  change a⁻¹ * x * a = g⁻¹ * y * g ↔ (a * g⁻¹)⁻¹ * x * (a * g⁻¹) = y
  rw [mul_inv_rev,inv_inv,← mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
  simp only [mul_assoc]

theorem conjugators_generators (P : G → Prop) (h : Generators P) (x y : G)
    (e : Subgroup.zpowers x = Subgroup.zpowers y) : conjugators P x = conjugators P y := by
  apply Nat.card_congr
  refine (Equiv.refl G).subtypeEquiv fun a => ?_
  have h' := h.pull (MulAut.conj a⁻¹).toMonoidHom x y e
  simpa only [Equiv.refl_apply,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] using h'

def level (H : Subgroup G) (j : ℕ) (x : G) : Prop := j < conjugators (· ∈ H) x

theorem level_stable (H : Subgroup G) (j : ℕ) : Stable (level H j) := by
  intro x g
  rw [level,level,conjugators_conj]

theorem level_generators (H : Subgroup G) (j : ℕ) : Generators (level H j) := by
  intro x y e
  rw [level,level,conjugators_generators _ (Generators.subgroup H) x y e]

variable [Fintype G] (H : Subgroup G) (A : G → ℝ)

theorem level_sum :
    ∑ j ∈ range (Nat.card G), ∑ g : G with level H j g, A g =
      ∑ g : G, (conjugators (· ∈ H) g : ℝ) * A g := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  have hc : conjugators (· ∈ H) g ≤ Nat.card G :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have e : ((range (Nat.card G)).filter fun j => level H j g) =
      range (conjugators (· ∈ H) g) := by
    ext j
    rw [mem_filter,mem_range,mem_range]
    exact and_iff_right_of_imp (fun hj => lt_of_lt_of_le hj hc)
  rw [← sum_filter,e,sum_const,card_range,nsmul_eq_mul]

theorem weight_sum (ha : ∀ g a, A (a⁻¹ * g * a) = A g) :
    ∑ g : G, (conjugators (· ∈ H) g : ℝ) * A g = Nat.card G * total A H := by
  have e (g : G) : (conjugators (· ∈ H) g : ℝ) * A g =
      ∑ a : G, if a⁻¹ * g * a ∈ H then A g else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,conjugators,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  simp_rw [e]
  rw [sum_comm,Nat.card_eq_fintype_card,←card_univ,← nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro a _
  rw [total,sum_filter]
  refine Fintype.sum_equiv (MulAut.conj a⁻¹).toEquiv _ _ fun g => ?_
  change (if a⁻¹ * g * a ∈ H then A g else 0) =
    if MulAut.conj a⁻¹ g ∈ H then A (MulAut.conj a⁻¹ g) else 0
  simp only [MulAut.conj_apply,inv_inv,ha]

theorem total_bound {ε : ℝ} (ha : ∀ g a, A (a⁻¹ * g * a) = A g)
    (h : ∀ j, |∑ g : G with level H j g, A g| ≤ ε) : |total A H| ≤ ε := by
  have hd : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply le_of_mul_le_mul_left _ hd
  conv_lhs => rw [← abs_of_pos hd,← abs_mul,← weight_sum H A ha,←level_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => h j).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.conjugators_conj
#print axioms ECPoints.Exclusion.PrimeIdeals.conjugators_right
#print axioms ECPoints.Exclusion.PrimeIdeals.conjugators_generators
#print axioms ECPoints.Exclusion.PrimeIdeals.level_sum
#print axioms ECPoints.Exclusion.PrimeIdeals.weight_sum
#print axioms ECPoints.Exclusion.PrimeIdeals.total_bound

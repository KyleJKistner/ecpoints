import Bridge.ProcyclicTiltRow
import Bridge.ProcyclicMarginsCyclic
import Bridge.ProcyclicSamplingEffective
import Bridge.PowerDecisions

/-!
# Actual projected inertia and the minimum activity

The exponent d+1 belongs to the quotient. The parent cyclic subgroup
itself may have a strictly larger order.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

def probability (C : Subgroup G) :=
  (Nat.card (C.map π) : ℚ) / Nat.card (M)

def positiveLabel (C : Subgroup G) (z : (M)) :=
  z ^ Nat.card (C.map π) = 1

omit [Fintype G] in
theorem probability_eq (C : Subgroup G) :
    (probability p d π C : ℝ) = Margin.weight π C := by
  rw [probability,Margin.weight,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]

omit [Fintype G] in
theorem valid_probability (C : Subgroup G) :
    0 < probability p d π C ∧ probability p d π C ≤ 1 := by
  have h : 0 < (Nat.card (M):ℚ) := Nat.cast_pos.mpr Nat.card_pos
  exact ⟨div_pos (Nat.cast_pos.mpr Nat.card_pos) h,
    div_le_one_of_le₀ (Nat.cast_le.mpr (C.map π).card_le_card_group) h.le⟩

theorem level {C : Subgroup G} (hc : C ∈ Margin.active π) :
    ∃ k, 0 < k ∧ k ≤ d+1 ∧ Nat.card (C.map π) = p.val^k ∧
      probability p d π C = (p.val : ℚ)^k / (p.val : ℚ)^(d+1) := by
  have h := Sampling.cyclic_card p (d+1)
  obtain ⟨k,hk,le,e,_⟩ := Margin.projected_order π p (IsPGroup.of_card h) h hc
  exact ⟨k,hk,le,e,by rw [probability,e,h,Nat.cast_pow,Nat.cast_pow]⟩


theorem minimum {C : Subgroup G} (hc : C ∈ Margin.active π) :
    1 / (p.val : ℚ)^d ≤ probability p d π C := by
  obtain ⟨k,hk,_,_,e⟩ := level p d π hc
  have hp : (1 : ℚ) < p.val := by exact_mod_cast p.property.one_lt
  have he : (1 : ℚ) / (p.val : ℚ)^d = p.val / (p.val : ℚ)^(d+1) := by
    rw [pow_succ,mul_comm,← div_div,div_self (zero_lt_one.trans hp).ne']
  rw [e,he]
  exact div_le_div_of_nonneg_right (le_self_pow₀ hp.le hk.ne') (by positivity)

theorem frequency {C : Subgroup G} (hc : C ∈ Margin.active π) :
    (Fintype.card {z // positiveLabel p d π C z} : ℚ) =
      Fintype.card (M) * probability p d π C := by
  obtain ⟨k,_,le,card,_⟩ := level p d π hc
  have h (z : (M)) : positiveLabel p d π C z ↔ Sampling.Effective p (d+1) k z := by
    rw [positiveLabel,card]
    exact power_value p d le z
  let e : {z // positiveLabel p d π C z} ≃
      {z // Sampling.Effective p (d+1) k z} := Equiv.subtypeEquivRight h
  rw [← Nat.card_eq_fintype_card,Nat.card_congr e,Sampling.effective_card p _ _ le,
    probability,card,← Nat.card_eq_fintype_card,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.probability_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.valid_probability
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.level
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.minimum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.frequency

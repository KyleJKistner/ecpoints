import Bridge.ProcyclicSamplingWidths
import Bridge.ProcyclicSamplingPartial

/-!
# Unconditional probabilities of the widths in every attained joint image

The marginal on the linear action is uniform even when the radical and
linear extensions meet. In particular the calculation applies without
change to the p = 3 common cubic case.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Matrix
open scoped Matrix
namespace Gamma
variable (p : Nat.Primes)
local notation "F" => ScalarF p
local notation "M" => PlaneSL p

open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (n k : ℕ) (hk : k ≤ n+1)
    (T : Finset Nat.Primes)
local notation "J₀" => Joint E p n k hk T
local notation "S₀" => LinearImage E p n

def projection : J₀ →* S₀ where
  toFun := linear E p n k hk T
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

theorem joint_uniform (R : S₀ → Prop) :
    Nat.card {u : J₀ // R (linear E p n k hk T u)} * Nat.card (S₀) =
    Nat.card (J₀) * Nat.card {t : S₀ // R t} := by
  have h : ∀ v : S₀, ∃ u : J₀, projection p E n k hk T u = v ∧
      ∀ _ : J₀, True ↔ True := by
    intro v
    obtain ⟨g,rfl⟩ := (special E p n).rangeRestrict_surjective v
    exact ⟨(pair E p n k T hk).rangeRestrict g,rfl,fun _ => Iff.rfl⟩
  have e := shifts_count (projection p E n k hk T) (fun _ => True) h (Equiv.refl _) R
  simp only [true_and,Equiv.refl_apply,Nat.card_subtype_true] at e
  exact e

def weight (d : ℕ) : ℚ :=
  (Nat.card {u : J₀ // dim p u.val.1 = d} : ℚ) / Nat.card (J₀)

def frac (d : ℕ) : ℚ :=
  (Nat.card {u : S₀ // dim p u.val = d} : ℚ) / Nat.card (S₀)

theorem weight_eq (d : ℕ) : weight p E n k hk T d = frac p E n d := by
  have he := joint_uniform p E n k hk T (fun t => dim p t.val = d)
  have h₁ : (Nat.card (J₀) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h₂ : (Nat.card (S₀) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [weight,frac,div_eq_div_iff h₁ h₂,mul_comm _ (Nat.card (J₀) : ℚ)]
  exact_mod_cast he

theorem count_two : Nat.card {u : S₀ // dim p u.val = 2} = 1 := by
  let _ : Unique {u : S₀ // u = 1} := ⟨⟨⟨1,rfl⟩⟩,fun u => Subtype.ext u.property⟩
  have eq (u : S₀) : dim p u.val = 2 ↔ u = 1 := by
    rw [dim_eq_two]
    exact (Subtype.ext_iff (a1 := u) (a2 := 1)).symm
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),Nat.card_unique]


variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    (hf : Function.Surjective (residual E p).asGroupHom)
local notation "W" => weight p E n k hk T

include hp hi in
theorem weight_two : (W) 2 = 1 / (Nat.card (Delta E p) : ℚ) := by
  rw [weight_eq,frac,count_two,Nat.cast_one,linear_card E p n hp hi]

include hp hi hd in
theorem one_empty : IsEmpty {u : S₀ // dim p u.val = 1} := by
  constructor
  rintro ⟨u,h⟩
  have hn : u ≠ 1 := by
    intro hu
    have he : dim p u.val = 2 := (dim_eq_two _ _).mpr (congrArg Subtype.val hu)
    omega
  have hz : dim p u.val = 0 := (quiet_prime_to_p E p n hp hi hd u).mpr hn
  omega

include hp hi hd in
theorem coprime :
    (W) 2 = 1 / (Nat.card (Delta E p) : ℚ) ∧ (W) 1 = 0 ∧
    (W) 0 = 1 - (W) 2 ∧ 0 < (W) 0 := by
  have h₂ := weight_two p E n k hk T hp hi
  have h₀ : Nat.card {u : S₀ // dim p u.val = 0} = Nat.card (Delta E p) - 1 :=
    quiet_card E p n hp hi hd
  have hpos : 0 < Nat.card {u : S₀ // dim p u.val = 0} := quiet_pos E p n hp hi
  let _ := units_finite p
  have hne : (Nat.card (Delta E p) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨h₂,?_,?_,?_⟩
  · let _ := one_empty p E n hp hi hd
    rw [weight_eq,frac,Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
  · rw [h₂,weight_eq,frac,h₀,linear_card E p n hp hi,
      Nat.cast_sub (show 1 ≤ Nat.card (Delta E p) by omega),Nat.cast_one,sub_div,div_self hne]
  · rw [weight_eq,frac]
    exact div_pos (by exact_mod_cast hpos) (by exact_mod_cast (Nat.card_pos (α := S₀)))

include hp hf in
theorem full_weight (d : ℕ) :
    (W) d = (Nat.card {A : M // dim p A = d} : ℚ) / Nat.card (M) := by
  let e : (S₀) ≃ M := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective,fun u => ⟨⟨u,special_onto E p n hp hf u⟩,rfl⟩⟩
  let f : {u : S₀ // dim p u.val = d} ≃ {A : M // dim p A = d} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [weight_eq,frac,Nat.card_congr f,Nat.card_congr e]


include hp hf in
theorem full :
    (W) 2 = 1 / ((p.val : ℚ) * ((p.val : ℚ)^2 - 1)) ∧
    (W) 1 = 1 / (p.val : ℚ) ∧
    (W) 0 = 1 - (W) 1 - (W) 2 ∧ 0 < (W) 0 := by
  have hle : 1 ≤ p.val^2 := Nat.one_le_pow _ _ p.property.pos
  have hc := card_zero_pos p
  rw [card_zero] at hc
  have hN : (Nat.card (M) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hP : (p.val : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have sum : Nat.card {A : M // dim p A = 0} + Nat.card {A : M // dim p A = 1} +
      Nat.card {A : M // dim p A = 2} = Nat.card (M) := by
    rw [card_zero,card_one,card_two,order]
    omega
  rw [full_weight p E n k hk T hp hf 2,full_weight p E n k hk T hp hf 1,
    full_weight p E n k hk T hp hf 0]
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_two,order,Nat.cast_one,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_one,Nat.cast_pow]
  · apply (div_eq_div_iff hN hP).mpr
    rw [card_one,order,Nat.cast_mul,one_mul,mul_comm]
  · rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,← add_div,← add_div,
      ← Nat.cast_add,← Nat.cast_add,add_right_comm,sum,div_self hN]
  · exact div_pos (by exact_mod_cast card_zero_pos p)
      (by exact_mod_cast (Nat.card_pos (α := M)))

end Gamma

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.Gamma.joint_uniform
#print axioms ECPoints.Curve.Sampling.Gamma.weight_eq
#print axioms ECPoints.Curve.Sampling.Gamma.weight_two
#print axioms ECPoints.Curve.Sampling.Gamma.coprime
#print axioms ECPoints.Curve.Sampling.Gamma.full_weight
#print axioms ECPoints.Curve.Sampling.Gamma.full

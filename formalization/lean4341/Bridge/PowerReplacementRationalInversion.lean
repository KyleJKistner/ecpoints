import Bridge.PowerReplacementRational
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Inverting the tests for cyclic subgroups

Ordinary prime-ideal counts will control sums over whole cyclic subgroups.
Möbius inversion on element orders recovers control on sets of generators.
No dependence on the number of subfields enters beyond the group order.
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
open Finset Subgroup ArithmeticFunction
open scoped IsMulCommutative ArithmeticFunction.Moebius
variable {G : Type*} [Group G]

def torsionPart (C : Subgroup G) [IsCyclic C] (d : ℕ) : Subgroup G where
  carrier := {x | x ∈ C ∧ x ^ d = 1}
  one_mem' := ⟨C.one_mem,one_pow _⟩
  mul_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    have h : Commute x y := (Commute.all (⟨x,hx⟩ : C) ⟨y,hy⟩).map C.subtype
    exact ⟨C.mul_mem hx hy,by rw [h.mul_pow,ex,ey,one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx,ex⟩
    exact ⟨C.inv_mem hx,by rw [inv_pow,ex,inv_one]⟩

theorem torsionPart_cyclic (C : Subgroup G) [IsCyclic C] (d : ℕ) :
    IsCyclic (torsionPart C d) :=
  Subgroup.isCyclic_of_le (show torsionPart C d ≤ C from fun _ h => h.1)

variable [Fintype G] (A : G → ℝ)

def total (C : Subgroup G) : ℝ := ∑ x : G with x ∈ C, A x
def packet (C : Subgroup G) : ℝ := ∑ x : G with zpowers x = C, A x
def orderPacket (C : Subgroup G) (d : ℕ) : ℝ :=
  ∑ x ∈ (univ.filter fun y => y ∈ C) with orderOf x = d, A x

theorem order_packet_sum (C : Subgroup G) [IsCyclic C] (d : ℕ) (hd : 0 < d) :
    ∑ m ∈ d.divisors, orderPacket A C m = total A (torsionPart C d) := by
  rw [total]
  unfold orderPacket
  rw [sum_fiberwise_eq_sum_filter,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter,mem_univ,true_and,Nat.mem_divisors,hd.ne',ne_eq,
    not_false_eq_true,and_true,orderOf_dvd_iff_pow_eq_one]
  rfl

theorem order_packet_top (C : Subgroup G) : orderPacket A C (Nat.card C) = packet A C := by
  rw [orderPacket,packet,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp only [mem_filter,mem_univ,true_and]
  rw [← zpowers_le]
  have hc : Nat.card (zpowers x) = orderOf x := by
    rw [Nat.card_eq_fintype_card,Fintype.card_zpowers]
  rw [← hc]
  exact ⟨fun h => eq_of_le_of_card_ge h.1 h.2.ge,fun h => ⟨h.le,by rw [h]⟩⟩

theorem packet_formula (C : Subgroup G) [IsCyclic C] :
    packet A C = ∑ d ∈ (Nat.card C).divisorsAntidiagonal,
      (μ d.1 : ℝ) * total A (torsionPart C d.2) := by
  rw [← order_packet_top]
  exact (sum_eq_iff_sum_mul_moebius_eq.mp (order_packet_sum A C) (Nat.card C) Nat.card_pos).symm

theorem packet_abs {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ C : Subgroup G, IsCyclic C → |total A C| ≤ ε) (C : Subgroup G) [IsCyclic C] :
    |packet A C| ≤ Nat.card C * ε := by
  rw [packet_formula]
  have hc : (Nat.card C).divisorsAntidiagonal.card ≤ Nat.card C := by
    rw [← Nat.map_div_right_divisors,card_map]
    exact Nat.card_divisors_le_self _
  calc
    _ ≤ ∑ d ∈ (Nat.card C).divisorsAntidiagonal,
        |(μ d.1 : ℝ) * total A (torsionPart C d.2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ (Nat.card C).divisorsAntidiagonal, ε := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      have hb : |(μ d.1 : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d.1)
      exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans
        (h _ (torsionPart_cyclic C d.2))
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hε

theorem sum_packets (P : G → Prop) (hp : Generators P) :
    ∑ x : G with P x, A x =
      ∑ C ∈ (univ.filter P).image zpowers, packet A C := by
  rw [← sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem zpowers hx) A]
  refine sum_congr rfl fun C hc => ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
  rw [packet,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext y
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp (fun he => (hp y x he).mpr (mem_filter.mp hx).2)

theorem generator_bound {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ C : Subgroup G, IsCyclic C → |total A C| ≤ ε)
    (P : G → Prop) (hp : Generators P) :
    |∑ x : G with P x, A x| ≤ (Nat.card G : ℝ) ^ 2 * ε := by
  rw [sum_packets A P hp]
  let U := (univ.filter P).image zpowers
  have hu : U.card ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact card_image_le.trans ((Finset.card_filter_le _ _).trans_eq card_univ)
  calc
    _ ≤ ∑ C ∈ U, |packet A C| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _C ∈ U, Nat.card G * ε := by
      apply sum_le_sum
      intro C hc
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      exact (packet_abs A hε h _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (zpowers x).card_le_card_group) hε)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (by positivity)

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.order_packet_sum
#print axioms ECPoints.Exclusion.PrimeIdeals.order_packet_top
#print axioms ECPoints.Exclusion.PrimeIdeals.packet_formula
#print axioms ECPoints.Exclusion.PrimeIdeals.packet_abs
#print axioms ECPoints.Exclusion.PrimeIdeals.sum_packets
#print axioms ECPoints.Exclusion.PrimeIdeals.generator_bound

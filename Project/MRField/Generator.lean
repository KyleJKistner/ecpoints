import MRField.Twist
import MRField.Coefficient

/-!
# The scalar operator and its cyclotomic polynomial
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Orbit
variable {C M : Type} [CommGroup C] [Fintype C] [AddCommGroup M]
  {d p a : ℕ} [hp : Fact p.Prime]

theorem generator_exists (d : ℕ) [NeZero d] : ∃ t : Circle d, orderOf t = d := by
  obtain ⟨t,ht⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (Circle d))
  exact ⟨t,ht.trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _)⟩

def generator (d : ℕ) [NeZero d] := (generator_exists d).choose

theorem generator_order (d : ℕ) [NeZero d] : orderOf (generator d) = d :=
  (generator_exists d).choose_spec

theorem whole (d : ℕ) [NeZero d] : Subgroup.zpowers (generator d) = ⊤ := by
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers,generator_order]
  exact (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm

theorem coordinates (d : ℕ) [NeZero d] (x : Circle d) :
    ∃ j : ℕ, generator d ^ j = x := by
  apply (Submonoid.mem_powers_iff _ _).mp
  rw [mem_powers_iff_mem_zpowers,whole]
  exact Subgroup.mem_top _

theorem trace_gen {t : C} (H : Subgroup C) (ht : H = Subgroup.zpowers t) (F : C → M) (x : C) :
    trace H F x = ∑ i ∈ Finset.range (orderOf t), F (t^i * x) := by
  subst H
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (finEquivZPowers (isOfFinOrder_of_finite t))
    (fun j => F (j.val * x))).symm

abbrev Indices (p a : ℕ) := Circle (p^(a+1))
abbrev LastStep (p a : ℕ) := Last p (Indices p a)
abbrev Points (p a : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :=
  ↥(integral (LastStep p a) M)

theorem last_group (p a : ℕ) [hp : Fact p.Prime] :
    LastStep p a = Subgroup.zpowers (generator (p^(a+1)) ^ (p^a)) := by
  let t := generator (p^(a+1))
  apply le_antisymm
  · intro x hx
    obtain ⟨j,rfl⟩ := coordinates _ x
    change (t ^ j) ^ p = 1 at hx
    rw [← pow_mul,← orderOf_dvd_iff_pow_eq_one,show orderOf t = _ from generator_order _,
      pow_succ] at hx
    obtain ⟨z,hz⟩ := (Nat.dvd_of_mul_dvd_mul_right hp.out.pos hx)
    rw [hz,pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · apply Subgroup.zpowers_le.mpr
    change (t ^ p^a)^p = 1
    rw [← pow_mul,← pow_succ,← orderOf_dvd_iff_pow_eq_one]
    exact dvd_of_eq (generator_order _)

theorem order_last (p a : ℕ) [hp : Fact p.Prime] :
    orderOf (generator (p^(a+1)) ^ (p^a)) = p := by
  have h : p^a ∣ orderOf (generator (p^(a+1))) := by
    rw [generator_order,pow_succ]
    exact dvd_mul_right _ _
  rw [orderOf_pow_of_dvd (pow_ne_zero a hp.out.ne_zero) h,generator_order,pow_succ,
      Nat.mul_div_cancel_left _ (pow_pos hp.out.pos _)]

def root (p a : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] : AddMonoid.End (Points p a M) :=
  shift (LastStep p a) M (generator (p^(a+1)))

def delta (p a : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] : AddMonoid.End (Points p a M) :=
  root p a M - 1

theorem polynomial (p a : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M] :
    ∑ j ∈ Finset.range p, (root p a M ^ (p^a)) ^ j = 0 := by
  apply AddMonoidHom.ext
  intro F
  apply Subtype.ext
  funext x
  let ev : AddMonoid.End (Points p a M) →+ M :=
    ⟨⟨fun T => (T F).val x,rfl⟩,fun _ _ => rfl⟩
  change ev (∑ j ∈ Finset.range p, (root p a M ^ (p^a)) ^ j) = 0
  have ht := (mem.mp F.property) x
  rw [trace_gen _ (last_group p a),order_last] at ht
  rw [map_sum]
  simp only [root,← map_pow]
  exact ht

end Orbit
end MRField
#print axioms MRField.Orbit.polynomial

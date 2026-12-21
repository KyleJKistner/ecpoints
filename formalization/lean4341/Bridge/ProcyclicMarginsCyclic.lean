import Bridge.ConductorWeights
import Mathlib.GroupTheory.PGroup

/-!
# Active cyclic types and the supply of full projected order

The source group may have exponent larger than the quotient order.
All cyclic subgroups mapping onto the quotient get weight one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor
variable {G H : Type} [CommGroup G] [Fintype G] [CommGroup H]
variable (π : G →* H)

theorem lift_generator [Nontrivial H] [IsCyclic H] (sur : Function.Surjective π) :
    ∃ C ∈ cyclicSubgroups G, C.map π = ⊤ := by
  obtain ⟨h,hh⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic H)
  obtain ⟨g,rfl⟩ := sur h
  have ne : g ≠ 1 := by
    intro e
    rw [e,map_one,Subgroup.zpowers_one_eq_bot] at hh
    exact bot_ne_top hh
  exact ⟨_,zpowers_mem_cyclicSubgroups G ne,by rw [MonoidHom.map_zpowers,hh]⟩

def active := (cyclicSubgroups G).filter fun C => C.map π ≠ ⊥

theorem mem_active {C : Subgroup G} :
    C ∈ active π ↔ C ∈ cyclicSubgroups G ∧ C.map π ≠ ⊥ := mem_filter

variable [Finite H]

def weight (C : Subgroup G) : ℝ := (Nat.card (C.map π) : ℝ) / Nat.card H
def sumWeight : ℝ := ∑ C ∈ active π, weight π C

omit [Fintype G] in
theorem weight_pos (C : Subgroup G) : 0 < weight π C :=
  div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)

omit [Fintype G] in
theorem weight_one {C : Subgroup G} (hc : C.map π = ⊤) : weight π C = 1 := by
  rw [weight,hc,Subgroup.card_top,div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

theorem weight_floor [Nontrivial H] [IsCyclic H] (sur : Function.Surjective π) :
    1 ≤ sumWeight π := by
  obtain ⟨C,hc,eq⟩ := lift_generator π sur
  have ha := (mem_active π).mpr ⟨hc,eq ▸ top_ne_bot⟩
  exact (weight_one π eq).symm.le.trans
    (single_le_sum (f := weight π) (fun i _ => (weight_pos π i).le) ha)

theorem cyclic_order (p : Nat.Primes) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G) :
    ∃ n : ℕ, Nat.card C = p.val^(n+1) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨n,hn⟩ := (hG.to_subgroup C).exists_card_eq
  cases n with
  | zero =>
    rw [pow_zero] at hn
    exact False.elim ((C.one_lt_card_iff_ne_bot.mpr
      ((mem_cyclicSubgroups G).mp hC).1).ne hn.symm)
  | succ n => exact ⟨n,hn⟩

theorem projected_order (p : Nat.Primes) (hh : IsPGroup p.val H)
    {a : ℕ} (order : Nat.card H = p.val^a) {C : Subgroup G} (hc : C ∈ active π) :
    ∃ k, 0 < k ∧ k ≤ a ∧ Nat.card (C.map π) = p.val^k ∧
      weight π C = (p.val : ℝ)^k / (p.val : ℝ)^a := by
  let : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨k,hk⟩ := (hh.to_subgroup (C.map π)).exists_card_eq
  have ht := (C.map π).one_lt_card_iff_ne_bot.mpr ((mem_active π).mp hc).2
  refine ⟨k,Nat.pos_of_ne_zero ?_,?_,hk,?_⟩
  · intro h
    rw [hk,h,pow_zero] at ht
    exact lt_irrefl _ ht
  · have h := (C.map π).card_le_card_group
    rw [hk,order] at h
    exact (Nat.pow_le_pow_iff_right p.property.one_lt).mp h
  · rw [weight,hk,order,Nat.cast_pow,Nat.cast_pow]

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.lift_generator
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.weight_pos
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.weight_one
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.weight_floor
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.cyclic_order

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.projected_order

import Bridge.PowerReplacementFullLevel

/-!
# Lifting projected tame inertia generators

For a cyclic subgroup C of order p^(h+1) with image of nontrivial
order p^(n+1), every lift in C of a projected generator generates C.
Each direction of order p^(n+1) in the target occurs and its lifts
form a torsor under the kernel of the restriction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}

variable {G : Type} [CommGroup G]

structure InertiaType (ℓ : G →* Sampling.Cyclic p (d+1)) (C : Subgroup G) (h n : ℕ) : Prop where
  cyclic : IsCyclic C
  order : Nat.card C = p.val^(h+1)
  image : Nat.card (C.map ℓ) = p.val^(n+1)

abbrev Generator (C : Subgroup G) := {g : G // Subgroup.zpowers g = C}

abbrev Residue (ℓ : G →* Sampling.Cyclic p (d+1)) (C : Subgroup G) :=
  ↥(ℓ.comp C.subtype).ker

variable {ℓ : G →* Sampling.Cyclic p (d+1)} {C : Subgroup G} {h n : ℕ}

theorem Generator.mem (x : Generator C) : x.val ∈ C :=
  x.property.le (Subgroup.mem_zpowers x.val)

namespace InertiaType
variable (H : InertiaType ℓ C h n)

include H in
theorem order_eq (x : Generator C) : orderOf x.val = p.val^(h+1) := by
  rw [← Nat.card_zpowers,x.property,H.order]

include H in
theorem projected_order (x : Generator C) : orderOf (ℓ x.val) = p.val^(n+1) := by
  rw [← Nat.card_zpowers,← MonoidHom.map_zpowers,x.property,H.image]

def project (H : InertiaType ℓ C h n) (x : Generator C) : Choice.Direction p d n :=
  ⟨ℓ x.val,H.projected_order x⟩

include H in
theorem onto_direction (t : Choice.Direction p d n) :
    ∃ x : C, ℓ x.val = t.val := by
  have eq : Subgroup.zpowers t.val = C.map ℓ := by
    rw [IsCyclic.subgroup_eq_iff_card_eq,Nat.card_zpowers,t.property,H.image]
  have hm : t.val ∈ C.map ℓ := eq ▸ Subgroup.mem_zpowers t.val
  obtain ⟨x,hx,he⟩ := hm
  exact ⟨⟨x,hx⟩,he⟩

variable [Fintype G]

include H in
theorem generates {x : G} (hx : x ∈ C) (he : orderOf (ℓ x) = p.val^(n+1)) :
    Subgroup.zpowers x = C := by
  obtain ⟨g,hg⟩ := C.isCyclic_iff_exists_zpowers_eq_top.mp H.cyclic
  have xg : x ∈ Subgroup.zpowers g := hg.symm ▸ hx
  obtain ⟨k,rfl : g ^ k = x⟩ := mem_powers_iff_mem_zpowers.mpr xg
  have ng : orderOf g = p.val^(h+1) := H.order_eq ⟨g,hg⟩
  have ne : orderOf (ℓ g) = p.val^(n+1) := H.projected_order ⟨g,hg⟩
  have hk : ¬ p.val ∣ k := by
    rintro ⟨a,rfl⟩
    have small : ℓ (g^(p.val*a)) ^ (p.val^n) = 1 := by
      rw [map_pow,← pow_mul,mul_right_comm p.val a _,← pow_succ',pow_mul,← ne,
        pow_orderOf_eq_one,one_pow]
    have dv := orderOf_dvd_of_pow_eq_one small
    rw [he] at dv
    exact (pow_lt_pow_right₀ p.property.one_lt (Nat.lt_succ_self n)).not_ge
      (Nat.le_of_dvd (pow_pos p.property.pos _) dv)
  have co : k.Coprime (orderOf g) := by
    rw [ng]
    exact p.property.coprime_pow_of_not_dvd hk
  obtain ⟨l,hl⟩ := exists_pow_eq_self_of_coprime co
  refine le_antisymm (Subgroup.zpowers_le_of_mem hx) ?_
  rw [← hg]
  apply Subgroup.zpowers_le_of_mem
  have hm := (Subgroup.zpowers (g^k)).pow_mem (Subgroup.mem_zpowers _) l
  rw [hl] at hm
  exact hm

include H in
theorem kernel_size : Fintype.card (Residue ℓ C) = p.val^(h-n) := by
  have hr : (ℓ.comp C.subtype).range = C.map ℓ := by
    rw [MonoidHom.range_comp,Subgroup.range_subtype]
  have hm := (ℓ.comp C.subtype).ker.card_mul_index
  rw [Subgroup.index_ker,hr,H.order,H.image] at hm
  have le : n ≤ h := by
    have d : p.val^(n+1) ∣ p.val^(h+1) := ⟨_,hm.symm.trans (mul_comm _ _)⟩
    exact Nat.le_of_succ_le_succ ((Nat.pow_le_pow_iff_right p.property.one_lt).mp
      (Nat.le_of_dvd (pow_pos p.property.pos _) d))
  rw [← Nat.card_eq_fintype_card]
  exact Nat.eq_of_mul_eq_mul_right (pow_pos p.property.pos (n+1)) (hm.trans (by
    rw [← pow_add,← Nat.add_assoc,Nat.sub_add_cancel le]))

end InertiaType
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.InertiaType.projected_order
#print axioms ECPoints.PowerLocal.Replacement.InertiaType.generates
#print axioms ECPoints.PowerLocal.Replacement.InertiaType.kernel_size

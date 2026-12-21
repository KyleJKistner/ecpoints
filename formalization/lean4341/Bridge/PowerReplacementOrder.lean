import Bridge.PowerReplacementLiftAction

/-!
# Exact full and projected levels

A selected cyclic subgroup can be arbitrary subject to nontrivial
projection. Its order can exceed that of the cyclic quotient.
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
open Positions Selmer.Support
open Assignment (Inputs)

namespace InertiaType
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}
  {C : Subgroup G} {h n : ℕ}

theorem cyclic_p : IsPGroup p.val (Sampling.Cyclic p (d+1)) :=
  isPGroup_iff_card_dvd_pow.mpr ⟨d+1,(Sampling.cyclic_card p (d+1)).dvd⟩

theorem C_ne (H : InertiaType ℓ C h n) : C ≠ ⊥ := by
  rw [Ne,Subgroup.eq_bot_iff_card,H.order]
  exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero h)).ne'

theorem projection_ne (H : InertiaType ℓ C h n) : C.map ℓ ≠ ⊥ := by
  rw [Ne,Subgroup.eq_bot_iff_card,H.image]
  exact (one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero n)).ne'

theorem le (H : InertiaType ℓ C h n) : n ≤ h := by
  have dvd := C.card_map_dvd ℓ
  rw [H.image,H.order] at dvd
  exact Nat.le_of_succ_le_succ ((Nat.pow_le_pow_iff_right p.property.one_lt).mp
    (Nat.le_of_dvd (pow_pos p.property.pos _) dvd))

theorem small (H : InertiaType ℓ C h n) : n ≤ d := by
  have dvd := (C.map ℓ).card_subgroup_dvd_card
  rw [H.image,Sampling.cyclic_card] at dvd
  exact Nat.le_of_succ_le_succ ((Nat.pow_le_pow_iff_right p.property.one_lt).mp
    (Nat.le_of_dvd (pow_pos p.property.pos _) dvd))

theorem classify [Finite G] (hG : IsPGroup p.val G) (cyc : IsCyclic C)
    (usable : C.map ℓ ≠ ⊥) : ∃ h n, InertiaType ℓ C h n := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨h,hh⟩ := (hG.to_subgroup C).exists_card_eq
  obtain ⟨n,hn⟩ := (cyclic_p.to_subgroup (C.map ℓ)).exists_card_eq
  have hn' : n ≠ 0 := fun z => usable ((C.map ℓ).eq_bot_iff_card.mpr (by rw [hn,z,pow_zero]))
  have hh' : h ≠ 0 := by
    intro z
    have hc := C.eq_bot_iff_card.mpr (by rw [hh,z,pow_zero])
    exact usable (by rw [hc,Subgroup.map_bot])
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'
  exact ⟨h,n,cyc,hh,hn⟩

end InertiaType
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.InertiaType.classify
#print axioms ECPoints.PowerLocal.Replacement.InertiaType.le
#print axioms ECPoints.PowerLocal.Replacement.InertiaType.small

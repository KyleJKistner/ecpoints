import Selmer.GeoRankGrowth

/-!
# Local rank from the rational point lattice

Once the finite torsion has stabilized, two successive p-power indices
determine the free rank. The same calculation gives the residual positive
dimension and the Euler-characteristic comparison with the prescribed
local rank d.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open KummerControl ResidualRows Index

variable {p d : ℕ}

namespace PointLattice
variable {Y : Type*} [AddCommGroup Y] (V : PointLattice Y p d)

include V in
theorem stable : ∃ b : ℕ, ∀ n ≥ b,
    (↑(p ^ (n+1)) : AddMonoid.End Y).ker = (↑(p ^ n) : AddMonoid.End Y).ker := by
  obtain ⟨b,hb⟩ := finite_exponent (fun n (y : Y) => (p ^ n) • y = 0)
    (fun i j y h => by dsimp only at h ⊢; rw [pow_add,mul_smul,h,smul_zero])
    _ V.finite_primary (fun _ h => h)
  refine ⟨b,fun n hn => SetLike.ext fun y => ?_⟩
  change (p ^ (n+1)) • y = 0 ↔ (p ^ n) • y = 0
  constructor
  · intro h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    have e := hb y ⟨_,h⟩
    rw [add_comm,pow_add,mul_smul,e,smul_zero]
  · intro h
    rw [pow_succ',mul_smul,h,smul_zero]

include V in
theorem ker_pos (n : ℕ) : 0 < Nat.card (↑(p ^ n) : AddMonoid.End Y).ker := by
  let u := (↑(p ^ n) : AddMonoid.End Y)
  haveI : Finite u.ker := Set.finite_coe_iff.mpr
    (V.finite_primary.subset (show (u.ker : Set Y) ⊆ _ from fun _ hx => ⟨n,hx⟩))
  exact Nat.card_pos (α := u.ker)

end PointLattice

theorem Uniformizer.ker_residue {R k : Type*} [CommRing R] [Field k]
    {π : R} (u : Uniformizer π) (ρ : R →+* k) (kill : ρ π = 0) (r : R) :
    ρ r = 0 ↔ π ∣ r := by
  constructor
  · intro h
    by_cases z : r = 0
    · rw [z]; exact dvd_zero _
    obtain ⟨n,v,rfl⟩ := u.factor _ z
    cases n with
    | zero =>
      rw [pow_zero,one_mul] at h
      exact ((v.isUnit.map ρ).ne_zero h).elim
    | succ n =>
      rw [pow_succ',mul_assoc]
      exact dvd_mul_right _ _
  · rintro ⟨a,rfl⟩
    rw [map_mul,kill,zero_mul]

namespace Tower.Points.Decomposition

variable {G A R T D : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] [AddCommGroup D] [Module R D]
  {π : R} {M : G →* AddMonoid.End A} {L : G →* Module.End R T}
  {N : G → Filter G} {J : G →* Module.End R D}
  {W : Tower π L N M} {E : Embedding J M} {P : W.Points E} (C : P.Decomposition)
  (V : PointLattice (rational M) p d) (ram : W.Ramified p) (hp : 1 < p)

include V ram hp in
theorem freeRank (residue : index (multiply π) = p) : Fintype.card C.U = d := by
  obtain ⟨b,hb⟩ := V.stable
  let n := max b C.threshold
  have large : C.threshold ≤ (p-1)*n := (le_max_right _ _).trans
    (Nat.le_mul_of_pos_left _ (show 0 < p-1 by omega))
  have size := W.point_growth V ram n
  have next := W.point_growth V ram (n+1)
  have stable := hb n (le_max_left _ _)
  rw [stable,Nat.mul_succ,Nat.mul_succ,pow_add,mul_right_comm,← size] at next
  have positive : 0 < Nat.card (W.quotient ((p-1)*n)) := by
    rw [size]
    exact Nat.mul_pos (pow_pos (by omega) _) (V.ker_pos n)
  have calc_size := C.quotient_growth large (p-1)
  rw [residue] at calc_size
  have h := Nat.eq_of_mul_eq_mul_left positive (calc_size.symm.trans next)
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p-1) (Nat.pow_right_injective hp h)

variable {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
  {L₀ : G →* Module.End k B} (q : Level π 1 L L₀)
  (uniform : Uniformizer π) (kill : q.ρ π = 0) (size : Nat.card k = p)

include V ram hp uniform kill size in
theorem freeRank_residual : Fintype.card C.U = d :=
  C.freeRank V ram hp ((index_residue q.ρ q.surj (uniform.ker_residue q.ρ kill)).trans size)

include V ram hp uniform kill size in
theorem positiveRank_local :
    Module.finrank k (placeImage L₀ N (C.positive q).u1) =
      Module.finrank k (LinearMap.ker (FibreSubgroup.principal L₀)) + d := by
  rw [C.positiveRank q kill,C.fixedRank q kill,C.freeRank_residual V ram hp q uniform kill size,
    add_comm]

include V ram hp uniform kill size in
theorem dimension_local (euler : Module.finrank k (PlaceH1 L₀ N) =
      2 * (Module.finrank k (LinearMap.ker (FibreSubgroup.principal L₀)) + d)) :
    Module.finrank k (PlaceH1 L₀ N) =
      2 * Module.finrank k (placeImage L₀ N (C.positive q).u1) := by
  rw [C.positiveRank_local V ram hp q uniform kill size,euler]

end Tower.Points.Decomposition
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.PointLattice.stable
#print axioms Selmer.KummerPreimage.Uniformizer.ker_residue
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.freeRank
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.freeRank_residual
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.positiveRank_local
#print axioms Selmer.KummerPreimage.Tower.Points.Decomposition.dimension_local

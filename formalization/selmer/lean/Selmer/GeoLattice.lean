import Selmer.GeoIndex
import Selmer.GeoLimit

/-!
# The local additive lattice and rational point growth

A subgroup of finite index with injective multiplication by p and known
index modulo p controls all p-power point indices. It need not be stable
under the isogeny. The common torsion correction stabilizes.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage
open Index

variable {Y : Type*} [AddCommGroup Y] {p d : ℕ}

/-- At p the additive lattice has rank p-1, away from p its quotient
by p is trivial. The parameter d records these two possible indices. -/
structure PointLattice (Y : Type*) [AddCommGroup Y] (p d : ℕ) where
  U : AddSubgroup Y
  [finite : Finite (Y ⧸ U)]
  regular : Function.Injective (p : AddMonoid.End U)
  size : index (p : AddMonoid.End U) = p ^ ((p-1)*d)

attribute [instance] PointLattice.finite

namespace PointLattice
variable (V : PointLattice Y p d)

theorem regular_pow (n : ℕ) : Function.Injective (↑(p ^ n) : AddMonoid.End V.U) := by
  rw [Nat.cast_pow]
  induction n with
  | zero => rw [pow_zero]; exact Function.injective_id
  | succ n ih => rw [pow_succ]; exact ih.comp V.regular

include V in
theorem point_index (n : ℕ) : index (↑(p ^ n) : AddMonoid.End Y) =
    p ^ ((p-1)*d*n) * Nat.card (↑(p ^ n) : AddMonoid.End Y).ker := by
  rw [Index.lattice V.U _ (↑(p ^ n) : AddMonoid.End V.U) (fun _ => rfl) (V.regular_pow n),
    show (↑(p ^ n) : AddMonoid.End V.U) = (↑p : AddMonoid.End V.U) ^ n by rw [Nat.cast_pow],Index.power _ V.regular,V.size,← pow_mul]

def primary (Y : Type*) [AddCommGroup Y] (p : ℕ) : Set Y :=
  {y | ∃ n : ℕ, (p ^ n) • y = 0}

include V in
theorem finite_primary : (primary Y p).Finite := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun y : primary Y p => QuotientAddGroup.mk' V.U y.val)
  intro x y e
  have mem : x.val - y.val ∈ V.U := (QuotientAddGroup.eq_zero_iff _).mp (by
    change QuotientAddGroup.mk' V.U (x.val - y.val) = 0
    rw [map_sub,sub_eq_zero]
    exact e)
  obtain ⟨n,hn⟩ := x.property
  obtain ⟨m,hm⟩ := y.property
  let z : V.U := ⟨_,mem⟩
  have hz : z = 0 := V.regular_pow (n+m) (by
    apply Subtype.ext
    change (p ^ (n+m)) • (x.val - y.val) = (p ^ (n+m)) • (0 : Y)
    rw [smul_zero,smul_sub,pow_add,mul_smul,mul_smul,hm,smul_zero,
      smul_comm,hn,smul_zero,sub_zero])
  exact Subtype.ext (sub_eq_zero.mp (congrArg Subtype.val hz))

end PointLattice

namespace Tower

variable {G A R T : Type*} [Group G] [AddCommGroup A] [CommRing R]
  [AddCommGroup T] [Module R T] {π : R} {M : G →* AddMonoid.End A}
  {L : G →* Module.End R T} {N : G → Filter G} (W : Tower π L N M)

/-- The geometric p-power and isogeny-power maps agree up to an
automorphism on rational points. -/
def Ramified (p : ℕ) : Prop := ∃ u : rational M ≃+ rational M,
    ∀ x, W.isogeny (p-1) x = p • u x

variable (V : PointLattice (rational M) p d) (ram : W.Ramified p) (hp : 1 < p)

theorem isogeny_add (n m : ℕ) (x : rational M) :
    W.isogeny (n+m) x = W.isogeny n (W.isogeny m x) := by
  apply Subtype.ext
  change (W.φ ^ (n+m)) x.val = (W.φ ^ n) ((W.φ ^ m) x.val)
  rw [pow_add]
  rfl

include ram in
theorem ramified_pow (n : ℕ) : ∃ u : rational M ≃+ rational M,
    ∀ x, W.isogeny ((p-1)*n) x = (p ^ n) • u x := by
  obtain ⟨u,hu⟩ := ram
  induction n with
  | zero =>
    refine ⟨AddEquiv.refl _,fun x => ?_⟩
    rw [mul_zero,pow_zero,one_smul]
    exact Subtype.ext (show (W.φ ^ 0) x.val = x.val by rw [pow_zero]; rfl)
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨u.trans v,fun x => ?_⟩
    rw [Nat.mul_succ,W.isogeny_add,hv,hu,map_nsmul,pow_succ,mul_smul]
    rfl

include V ram in
theorem point_growth (n : ℕ) :
    Nat.card (W.quotient ((p-1)*n)) =
      p ^ ((p-1)*d*n) * Nat.card (↑(p ^ n) : AddMonoid.End (rational M)).ker := by
  obtain ⟨u,hu⟩ := W.ramified_pow ram n
  have he : (W.isogeny ((p-1)*n)).range = (↑(p ^ n) : AddMonoid.End (rational M)).range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨u x,(hu x).symm⟩
    · rintro _ ⟨y,rfl⟩
      exact ⟨u.symm y,by rw [hu,u.apply_symm_apply]; rfl⟩
  unfold quotient
  rw [he]
  exact V.point_index n

include V ram hp in
theorem fixedFinite : W.FixedFinite := by
  apply (V.finite_primary.image (fun x => x.val)).subset
  rintro a ⟨ha,n,hn⟩
  let x : rational M := ⟨a,ha⟩
  refine ⟨x,⟨n,?_⟩,rfl⟩
  obtain ⟨u,hu⟩ := W.ramified_pow ram n
  apply u.injective
  rw [map_nsmul,map_zero,← hu]
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left n (show 0 < p-1 by omega))
  rw [hm,add_comm,W.isogeny_add,show W.isogeny n x = 0 from Subtype.ext hn,map_zero]

include V ram hp in
theorem finiteFirst : Finite (W.quotient 1) := by
  let u := (↑(p ^ 1) : AddMonoid.End (rational M))
  haveI : Finite u.ker := Set.finite_coe_iff.mpr
    (V.finite_primary.subset (show (u.ker : Set (rational M)) ⊆ _ from
      fun _ hx => ⟨1,hx⟩))
  have pos : 0 < Nat.card (W.quotient ((p-1)*1)) := by
    rw [W.point_growth V ram]
    exact Nat.mul_pos (pow_pos (by omega) _) (Nat.card_pos (α := u.ker))
  haveI := (Nat.card_pos_iff.mp pos).2
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 1 ≤ (p-1)*1 by omega)
  let r := QuotientAddGroup.lift (W.isogeny ((p-1)*1)).range (W.project 1) (by
    rintro _ ⟨x,rfl⟩
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨W.isogeny m x,by rw [hm,W.isogeny_add]⟩)
  exact Finite.of_surjective r (by
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact ⟨W.project _ x,rfl⟩)

end Tower
end Selmer.KummerPreimage

#print axioms Selmer.KummerPreimage.Tower.point_growth
#print axioms Selmer.KummerPreimage.Tower.fixedFinite
#print axioms Selmer.KummerPreimage.Tower.finiteFirst

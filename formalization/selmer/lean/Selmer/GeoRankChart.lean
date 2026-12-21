import Selmer.GeoRankOrder
import Selmer.WildPoints

/-!
# Finite-index additive charts at the finite places

For an additive copy of Z_v^(p−1), the rank parameter is the
indicator of v = p. At p the chart also supplies the separation
and positive rank used by ordinary reduction.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.KummerPreimage.PointLattice
open Index

variable {Y Z k : Type*} [AddCommGroup Y] [CommRing Z] [Field k]
  {v p : ℕ} (U : AddSubgroup Y) (e : U ≃+ (Fin (p-1) → Z))

theorem chart_smul (n : ℕ) (x : U) (i : Fin (p-1)) :
    e (n • x) i = (n : Z) * e x i := by
  rw [map_nsmul,Pi.smul_apply,nsmul_eq_mul]

include e in
theorem chart_regular (inj : Function.Injective (fun z : Z => (p : Z) * z)) :
    Function.Injective (p : AddMonoid.End U) := by
  intro x y h
  change p • x = p • y at h
  exact e.injective (funext fun i => inj (by
    change (p : Z) * e x i = (p : Z) * e y i
    rw [← chart_smul U e,← chart_smul U e,h]))

variable [Finite (Y ⧸ U)]

def atPrime (uni : Uniformizer (p : Z)) (ρ : Z →+* k)
    (onto : Function.Surjective ρ) (kill : ρ p = 0) (size : Nat.card k = p) :
    PointLattice Y p 1 where
  U := U
  regular := chart_regular U e uni.regular
  size := by
    let red : U →+ (Fin (p-1) → k) := {
      toFun x := ρ ∘ e x
      map_zero' := by rw [map_zero]; exact funext fun _ => map_zero ρ
      map_add' x y := by rw [map_add]; exact funext fun _ => map_add ρ _ _ }
    have surj : Function.Surjective red := by
      intro x
      choose y hy using fun i => onto (x i)
      refine ⟨e.symm y,?_⟩
      change ρ ∘ e (e.symm y) = x
      rw [e.apply_symm_apply]
      exact funext hy
    have equal : index (p : AddMonoid.End U) = Nat.card (Fin (p-1) → k) := by
      apply card_of_kernel (QuotientAddGroup.mk' (p : AddMonoid.End U).range) red
        (QuotientAddGroup.mk'_surjective _) surj
      intro x
      rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
      change (∃ y : U, p • y = x) ↔ ρ ∘ e x = 0
      constructor
      · rintro ⟨y,rfl⟩
        funext i
        change ρ (e (p • y) i) = 0
        rw [chart_smul,map_mul,kill,zero_mul]
      · intro h
        choose y hy using fun i => (uni.ker_residue ρ kill (e x i)).mp (congrFun h i)
        refine ⟨e.symm y,e.injective (funext fun i => ?_)⟩
        rw [chart_smul,e.apply_symm_apply,hy]
    rw [equal,Nat.card_fun,size,Nat.card_eq_fintype_card,Fintype.card_fin,mul_one]

def away (u : IsUnit (p : Z)) : PointLattice Y p 0 where
  U := U
  regular := chart_regular U e u.mul_right_injective
  size := by
    haveI : Subsingleton (cokernel (p : AddMonoid.End U)) := by
      have zero (x : cokernel (p : AddMonoid.End U)) : x = 0 := by
        obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
        apply (QuotientAddGroup.eq_zero_iff _).mpr
        obtain ⟨a,ha⟩ := u.exists_right_inv
        refine ⟨e.symm (fun i => a * e y i),?_⟩
        change p • e.symm (fun i => a * e y i) = y
        apply e.injective
        funext i
        rw [chart_smul,e.apply_symm_apply,← mul_assoc,ha,one_mul]
      exact ⟨fun x y => (zero x).trans (zero y).symm⟩
    rw [mul_zero,pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

variable (hp : Irreducible p) (hv : Irreducible v) (uni : Uniformizer (v : Z))
  (ρ : Z →+* k) (kill : ρ v = 0)

include hp hv uni kill in
theorem other_unit (ne : v ≠ p) : IsUnit (p : Z) := by
  have hc : (v : k) = 0 := by rwa [map_natCast] at kill
  have nz : ρ p ≠ 0 := by
    rw [map_natCast,ne_eq,Cyclo.cast_zero_iff hv hc]
    intro dvd
    exact ne (Nat.dvd_antisymm dvd (hv.dvd_symm hp dvd))
  obtain ⟨n,u,h⟩ := uni.factor p (fun h => nz (by rw [h,map_zero]))
  cases n with
  | zero => rw [h,pow_zero,one_mul]; exact u.isUnit
  | succ n =>
    exfalso
    exact nz ((uni.ker_residue ρ kill _).mpr (by
      rw [h,pow_succ',mul_assoc]; exact dvd_mul_right _ _))

def ofChart [Finite k] (size : Nat.card k = v) :
    PointLattice Y p (if v = p then 1 else 0) := by
  by_cases hvp : v = p
  · rw [if_pos hvp]
    subst hvp
    refine atPrime U e uni ρ ?_ kill size
    have hc : (v : k) = 0 := by rwa [map_natCast] at kill
    have bound : Nat.card k ≤ Nat.card (Fin v) := by
      rw [size,Nat.card_eq_fintype_card,Fintype.card_fin]
    intro x
    obtain ⟨a,ha⟩ := ((Cyclo.cast_injective hp hc).bijective_of_nat_card_le bound).2 x
    exact ⟨a.val,by rw [map_natCast]; exact ha⟩
  · rw [if_neg hvp]
    exact away U e (other_unit hp hv uni ρ kill hvp)

include hp e in
theorem wild (unif : Uniformizer (p : Z)) (zero : ρ p = 0) : Wild.LatticeAt p Y := by
  have hz := hp.ne_zero
  have h1 : p ≠ 1 := fun h => hp.not_isUnit (Nat.isUnit_iff.mpr h)
  let i : Fin (p-1) := ⟨0,by omega⟩
  refine ⟨U,inferInstance,⟨e.symm (fun _ => 1),?_⟩,?_⟩
  · intro h
    have he := congrArg e h
    rw [e.apply_symm_apply,map_zero] at he
    exact one_ne_zero (show (1 : k) = 0 from by
      simpa only [map_one,map_zero] using congrArg ρ (show (1 : Z) = 0 from congrFun he i))
  · intro x hx
    apply e.injective
    rw [map_zero]
    funext j
    apply unif.separated ρ zero
    intro n
    obtain ⟨y,rfl⟩ := hx n
    exact ⟨e y j,by rw [chart_smul,Nat.cast_pow]⟩

end Selmer.KummerPreimage.PointLattice

#print axioms Selmer.KummerPreimage.PointLattice.atPrime
#print axioms Selmer.KummerPreimage.PointLattice.away
#print axioms Selmer.KummerPreimage.PointLattice.ofChart
#print axioms Selmer.KummerPreimage.PointLattice.wild

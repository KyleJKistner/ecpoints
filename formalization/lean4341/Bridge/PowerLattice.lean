import Bridge.PowerGrowth
import Selmer.GeoRankChart

/-!
# Additive charts consisting of h norm blocks

The index of p on h blocks is the h-th power of the index on one block.
The finite-index embedding does not need to respect any choice of a
cyclotomic generator.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace ECPoints.Global.PowerLocal
open Selmer KummerPreimage Index Function

variable {X Y Z k : Type*} [AddCommGroup Y] [AddCommGroup X] [CommRing Z] [Field k]
  {v p h d : ℕ} (U : AddSubgroup Y) [Finite (Y ⧸ U)]

def ofBlocks (e : U ≃+ (Fin h → X)) (inj : Injective (p : AddMonoid.End X))
    (size : index (p : AddMonoid.End X) = p ^ ((p-1)*d)) :
    PointLattice Y p (h*d) where
  U := U
  regular := by
    intro x y hx
    change p • x = p • y at hx
    apply e.injective
    funext i
    apply inj
    change p • e x i = p • e y i
    exact congrFun (by rw [← map_nsmul,← map_nsmul,hx] : p • e x = p • e y) i
  size := by
    let T := (p : AddMonoid.End X).range
    let f : U →+ (Fin h → X ⧸ T) := AddMonoidHom.mk'
      (fun x => QuotientAddGroup.mk' T ∘ e x)
      (fun x y => by rw [map_add]; exact funext fun _ => map_add _ _ _)
    have surj : Surjective f := by
      intro y
      choose x hx using fun i => QuotientAddGroup.mk'_surjective T (y i)
      refine ⟨e.symm x,?_⟩
      change QuotientAddGroup.mk' T ∘ e (e.symm x) = y
      rw [e.apply_symm_apply]
      exact funext hx
    have eq : index (p : AddMonoid.End U) = Nat.card (Fin h → X ⧸ T) := by
      refine card_of_kernel (QuotientAddGroup.mk' (p : AddMonoid.End U).range) f
        (QuotientAddGroup.mk'_surjective _) surj (fun x => ?_)
      rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
      change (∃ y : U, p • y = x) ↔ QuotientAddGroup.mk' T ∘ e x = 0
      constructor
      · rintro ⟨y,rfl⟩
        rw [map_nsmul]
        funext i
        exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨e y i,rfl⟩
      · intro hx
        have all (i : Fin h) : e x i ∈ T :=
          (QuotientAddGroup.eq_zero_iff _).mp (congrFun hx i)
        choose y hy using fun i => show ∃ b : X, p • b = e x i from all i
        exact ⟨e.symm y,e.injective (by rw [map_nsmul,e.apply_symm_apply]; exact funext hy)⟩
    rw [eq,Nat.card_fun,show Nat.card (Fin h) = h by rw [Nat.card_eq_fintype_card,Fintype.card_fin]]
    change (index (p : AddMonoid.End X)) ^ h = _
    rw [size,← pow_mul,mul_assoc,mul_comm d h]


def ofChart [Finite k] (e : U ≃+ (Fin h → Fin (p-1) → Z))
    (hp : Irreducible p) (hv : Irreducible v)
    (uni : Uniformizer (v : Z)) (ρ : Z →+* k) (kill : ρ v = 0)
    (size : Nat.card k = v) : PointLattice Y p (h * (if v = p then 1 else 0)) := by
  let A := Fin (p-1) → Z
  let V := (⊤ : AddSubgroup A)
  let e₀ : V ≃+ A := AddSubgroup.topEquiv
  let f := e.trans (AddEquiv.piCongrRight fun _ => e₀.symm)
  by_cases hvp : v = p
  · simp only [hvp, ↓reduceIte]
    subst hvp
    have hc : (v : k) = 0 := by rwa [map_natCast] at kill
    have bound : Nat.card k ≤ Nat.card (Fin v) := by
      rw [size,Nat.card_eq_fintype_card,Fintype.card_fin]
    have onto : Surjective ρ := by
      intro x
      obtain ⟨a,ha⟩ := ((Cyclo.cast_injective hp hc).bijective_of_nat_card_le bound).2 x
      exact ⟨a.val,by rw [map_natCast]; exact ha⟩
    let L := PointLattice.atPrime V e₀ uni ρ onto kill size
    exact ofBlocks U f L.regular L.size
  · simp only [hvp, ↓reduceIte]
    let L := PointLattice.away V e₀ (PointLattice.other_unit hp hv uni ρ kill hvp)
    exact ofBlocks U f L.regular L.size

end ECPoints.Global.PowerLocal

#print axioms ECPoints.Global.PowerLocal.ofBlocks
#print axioms ECPoints.Global.PowerLocal.ofChart

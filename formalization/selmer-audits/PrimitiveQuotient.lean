import PrimitiveTower

/-!
# The cyclotomic quotient and the relative trace kernel

A direct projection computes an integral preimage under 1 − U^q.
This works with arbitrary additive coefficients, including p-torsion.
-/
set_option autoImplicit false
noncomputable section
namespace ECPoints.PrimePowerSwitch
open Finset

variable {N p q : ℕ} [NeZero N] [NeZero p] [NeZero q] {E : Type*} [AddCommGroup E]
  (hN : N = q*p)

include hN in
theorem block_add_nat (i : Fin N) (j : ℕ) :
    block p q (i + ((q*j : ℕ) : Fin N)) = block p q i + j := by
  apply Fin.ext
  simp only [block, Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  have h (m : ℕ) : m % N / q = m / q % p := by rw [hN,Nat.mod_mul_right_div_self]
  rw [h,Nat.add_mul_div_left _ _ (NeZero.pos q), Nat.mod_mod,Nat.mod_add_mod]

include hN in
theorem cyclic_partition :
    (∑ j ∈ range p, (shift N E ^ q) ^ (p-j) * slice p q * (shift N E ^ q) ^ j) = 1 := by
  let T := shift N E ^ q
  have hT : T^p = 1 := by rw [show T = _ from rfl, ← pow_mul,shift_cycle hN]
  apply AddMonoidHom.ext
  intro x
  funext i
  rw [end_sum, Finset.sum_apply,Finset.sum_range]
  have val (j : Fin p) :
      ((T ^ (p-j.val) * slice (N := N) (E := E) p q * T^j.val) x) i =
        if block p q i = j then x i else 0 := by
    have he : block p q (i + ((q * (p - j.val) : ℕ) : Fin N)) = block p q i - j := by
      rw [block_add_nat hN,Nat.cast_sub j.isLt.le,Fin.natCast_self,zero_sub,
        Fin.cast_val_eq_self,sub_eq_add_neg]
    have he' : ((T ^ (p-j.val)) ((T ^ j.val) x)) i = x i := by
      change ((T ^ (p-j.val) * T ^ j.val) x) i = x i
      rw [← pow_add, Nat.sub_add_cancel j.isLt.le,hT]; rfl
    change ((T ^ (p-j.val)) (slice p q ((T ^ j.val) x))) i = _
    unfold T at he' ⊢
    rw [← pow_mul,shift_apply] at he' ⊢
    change (if block p q _ = 0 then _ else 0) = _
    simp only [he,sub_eq_zero,he']
  change (∑ j : Fin p, ((T ^ (p-j.val) * slice (N := N) (E := E) p q * T ^ j.val) x) i) = x i
  simp only [val, sum_ite_eq,mem_univ,if_true]

def restore (p q : ℕ) [NeZero p] (N : ℕ) [NeZero N] (E : Type*) [AddCommGroup E] :
    AddMonoid.End (Fin N → E) :=
  ∑ j ∈ range p, geom (p-j) (shift N E ^ q) * slice p q * (shift N E ^ q) ^ j

theorem sign_shift {S : Type*} [Ring S] (a b : S) : (1-a)*(-b)=(a-1)*b := by
  rw [← neg_sub a,neg_mul_neg]

include hN in
theorem restore_eq :
    (1 - shift N E ^ q) * (-restore p q N E) =
      1 - slice p q * rel p q (shift N E) := by
  let T := shift N E ^ q
  have he (j : ℕ) :
      (T - 1) * (geom (p-j) T * slice p q * T ^ j) =
        T ^ (p-j) * slice p q * T ^ j - slice p q * T ^ j := by
    rw [← mul_assoc, ← mul_assoc,geom,mul_geom_sum,sub_mul,one_mul,sub_mul]
  rw [sign_shift, restore,mul_sum]
  change (∑ j ∈ range p, (T - 1) * (geom (p-j) T * slice p q * T ^ j)) = _
  simp only [he,sum_sub_distrib]
  unfold T
  rw [cyclic_partition hN,← mul_sum]
  rfl

def relativeMap : (Fin N → E) →+ Core p q N E where
  toFun x := ⟨(1-shift N E ^ q) x, DFunLike.congr_fun
    (norm_embed p q (shift N E) (shift_cycle hN)) x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem relativeMap_onto : Function.Surjective (relativeMap (E := E) hN) := by
  intro x
  refine ⟨(-restore p q N E) x.val,Subtype.ext ?_⟩
  change (((1 - shift N E ^ q) * (-restore p q N E)) x.val) = x.val
  rw [restore_eq hN]
  change x.val - slice p q (rel p q (shift N E) x.val) = x.val
  rw [show rel p q (shift N E) x.val = 0 from x.property,map_zero,sub_zero]

theorem relativeMap_kernel :
    (relativeMap (E := E) hN).ker = (rel p q (shift N E)).range := by
  ext x
  constructor
  · intro hx
    have ht : x - (shift N E ^ q) x = 0 :=
      congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)
    exact ⟨slice p q x,projection hN x (sub_eq_zero.mp ht).symm⟩
  · rintro ⟨y,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Subtype.ext
    change rel p q (shift N E) y - (shift N E ^ q) (rel p q (shift N E) y) = 0
    exact sub_eq_zero.mpr (DFunLike.congr_fun
      (shift_norm p q (shift N E) (shift_cycle hN)) y).symm

/-- The quotient by Φ_N(U) is isomorphic to its kernel, integrally. -/
def quotient : ((Fin N → E) ⧸ (rel p q (shift N E)).range) ≃+ Core p q N E :=
  (QuotientAddGroup.quotientAddEquivOfEq (relativeMap_kernel hN).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (relativeMap_onto hN))

theorem quotient_mk (x : Fin N → E) : quotient hN x = relativeMap hN x := rfl

theorem quotient_spike (x : E) : quotient hN (spike (N := N) x) = embed hN x := rfl

theorem quotient_shift (x : Fin N → E) :
    quotient hN (shift N E x) = spin p q N E (quotient hN x) := by
  apply Subtype.ext
  change shift N E x - (shift N E ^ q) (shift N E x) =
    shift N E (x - (shift N E ^ q) x)
  rw [map_sub]
  have he : shift N E ^ q * shift N E = shift N E * shift N E ^ q :=
    (pow_succ _ _).symm.trans (pow_succ' _ _)
  exact congrArg (shift N E x - ·) (DFunLike.congr_fun he x)

end ECPoints.PrimePowerSwitch

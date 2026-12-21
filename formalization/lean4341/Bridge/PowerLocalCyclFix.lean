import Bridge.Statement
import OAI.NumberTheory.RankCircuits.XL.North.Axis

/-!
# Cyclotomic characters on the fixing subgroup of a common cyclotomic field

An automorphism fixing the field of m-th roots fixes a primitive root of
each order dividing m. Evaluating the cyclotomic action on that root
determines the residue of the character at each required precision.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
namespace ECPoints.PowerLocal.CyclFix
open OAI.NumberTheory.RankCircuits.XL North

theorem fixed_root {m t : ℕ} (ht : t ∣ m) (x : QB) (hx : x ^ t = 1)
    {g : GQ} (hg : g ∈ (Statement.cyclotomicSubfield m).fixingSubgroup) :
    g x = x := by
  have hxm : x ^ m = 1 := by
    obtain ⟨k, rfl⟩ := ht
    rw [pow_mul, hx, one_pow]
  have mem : x ∈ Statement.cyclotomicSubfield m :=
    IntermediateField.subset_adjoin ℚ {ζ : QB | ζ ^ m = 1} hxm
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg x mem

theorem padic (p : Nat.Primes) (k : ℕ) {m : ℕ} (hd : p.val ^ k ∣ m)
    {g : GQ} (hg : g ∈ (Statement.cyclotomicSubfield m).fixingSubgroup) :
    Units.map (PadicInt.toZModPow k).toMonoidHom (North.cycl p g) = 1 := by
  have h := primitive_zeta (pow_ne_zero k p.property.ne_zero)
  apply Units.ext
  change PadicInt.toZModPow k (North.cycl p g).val = 1
  apply root_injective h
  exact (North.cycl_pow p g h.pow_eq_one).symm.trans
    ((fixed_root hd _ h.pow_eq_one hg).trans (root_one h.pow_eq_one).symm)

theorem prime (q : Nat.Primes) {m : ℕ} (hd : q.val ∣ m)
    {g : GQ} (hg : g ∈ (Statement.cyclotomicSubfield m).fixingSubgroup) :
    North.cycl₁ q g = 1 := by
  have h := primitive_zeta q.property.ne_zero
  apply Units.ext
  apply root_injective h
  exact (North.cycl₁_pow q g h.pow_eq_one).symm.trans
    ((fixed_root hd _ h.pow_eq_one hg).trans (root_one h.pow_eq_one).symm)

theorem exists_modulus (p : Nat.Primes) (n : ℕ) (S : Finset Nat.Primes) :
    ∃ m : ℕ, 0 < m ∧ ∀ g ∈ (Statement.cyclotomicSubfield m).fixingSubgroup,
      Units.map (PadicInt.toZModPow (n + 1)).toMonoidHom (North.cycl p g) = 1 ∧
      ∀ q ∈ S, North.cycl₁ q g = 1 := by
  refine ⟨p.val ^ (n + 1) * ∏ q ∈ S, q.val, Nat.mul_pos (pow_pos p.property.pos _)
    (Finset.prod_pos fun q _ => q.property.pos), ?_⟩
  intro g hg
  refine ⟨padic p (n + 1) (dvd_mul_right _ _) hg, ?_⟩
  intro q hq
  exact prime q (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : Nat.Primes => q.val) hq) _) hg

end ECPoints.PowerLocal.CyclFix

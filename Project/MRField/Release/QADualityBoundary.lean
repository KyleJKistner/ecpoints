import MRField.Cohomology
import MRField.Kummer
import MRField.Release.ScoutLatPrimary
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Comparing fixed points with primary boundaries

A primitive for a torsion boundary need not be primary. A single
integer, chosen using its order and the level, corrects this at all
Galois elements simultaneously.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace QADuality
open MRField DiscreteAction MRScout.Lattice
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {D : AddMonoid.End M}
    {p e : ℕ} [hp : Fact p.Prime] (r : Ramified ρ D p e)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "σ" => Primary.action p ρ
local notation "E" => Primary.operator p D
namespace Boundary
theorem primary {n : ℕ} {x : M} (hx : IsOfFinAddOrder x)
    (z : G → X) (hz : ∀ g, p^n • (z g).val = 0)
    (he : ∀ g, ρ.boundary x g = (z g).val) : z ∈ (σ).boundaries := by
  obtain ⟨m,hm,em⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  obtain ⟨s,d,nd,ed⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.out.ne_one
  have co : Nat.Coprime (p^n) d := (hp.out.coprime_iff_not_dvd.mpr nd).pow_left n
  obtain ⟨c,hc,hd⟩ := Nat.chineseRemainder co 1 0
  have t : c • x ∈ AddCommGroup.primaryComponent M p := by
    obtain ⟨b,eb⟩ := Nat.modEq_zero_iff_dvd.mp hd
    refine AddCommGroup.mem_primaryComponent.mpr ⟨s,?_⟩
    rw [eb,← mul_smul,← mul_assoc,← ed,mul_comm,mul_smul,em,smul_zero]
  refine ⟨⟨_,t⟩,funext fun g => Subtype.ext ?_⟩
  change ρ.boundary (c • x) g = (z g).val
  rw [boundary_nsmul,he]
  exact (nsmul_eq_nsmul_iff_modEq.mpr (hc.of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hz g)))).trans (one_smul _ _)

omit hp in
theorem lift (sur : Function.Surjective D) (x : ρ.fixed) :
    ∃ Z : Division ρ D, Z.base = x := by
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  exact ⟨⟨fun n => s^[n] x.val,x.prop,fun n => by
    rw [Function.iterate_succ_apply']; exact hs _⟩,rfl⟩

include r
theorem torsion {n : ℕ} {t : M} (h : IsOfFinAddOrder ((D^n) t)) : IsOfFinAddOrder t := by
  obtain ⟨b,hb,eb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  have he : (D^n) (b • t) = 0 := by rw [map_nsmul,eb]
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨p^n*b,Nat.mul_pos (pow_pos hp.out.pos _) hb,by rw [mul_smul]; exact r.killed he⟩

omit hp in
theorem fixed_mul (n : ℕ) (y : ρ.fixed) :
    ∃ z : ρ.fixed, (D^(e*n)) y.val = p^n • z.val := by
  obtain ⟨u,hu,_,he⟩ := r.units
  have hv : ρ.stable (u⁻¹).val := fun g => (hu g).units_inv_right
  have ee : D ^ e = p * (u⁻¹).val := by rw [← he,mul_assoc,Units.mul_inv,mul_one]
  refine ⟨restrict (hv.pow n) y,?_⟩
  rw [pow_mul,ee,(Nat.cast_commute p _).mul_pow,← Nat.cast_pow]
  rfl

omit hp in
theorem fixed_div (n : ℕ) (y : ρ.fixed) :
    ∃ z : ρ.fixed, (D^n) z.val = p^n • y.val := by
  obtain ⟨u,hu,hc,he⟩ := r.units
  have le : n ≤ e*n := Nat.le_mul_of_pos_left _ r.positive
  let w := restrict (hu.pow n) y
  refine ⟨restrict (r.stable.pow (e*n-n)) w,?_⟩
  change (D^n) ((D^(e*n-n)) ((u.val^n) y.val)) = _
  rw [← end_mul,← pow_add,Nat.add_sub_of_le le,← end_mul,pow_mul,
    ← (hc.pow_left e).mul_pow,he,← Nat.cast_pow]
  rfl

theorem iff_fixed {n : ℕ} (z : G → X) {y : M} (hz : ∀ g, ρ.boundary y g = (z g).val)
    (hy : (D^n) y ∈ ρ.fixed) :
    z ∈ (σ).boundaries ↔ ∃ w : ρ.fixed, IsOfFinAddOrder ((D^n) y - (D^n) w.val) := by
  constructor
  · rintro ⟨v,hv⟩
    have hf : y - v.val ∈ ρ.fixed := by
      apply (ρ.fixed_iff _).mpr
      funext g
      rw [boundary_sub,hz]
      exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun hv g).symm)
    refine ⟨⟨_,hf⟩,?_⟩
    change IsOfFinAddOrder ((D^n) y - (D^n) (y - v.val))
    rw [map_sub,sub_sub_cancel]
    obtain ⟨s,hs⟩ := AddCommGroup.mem_primaryComponent.mp v.prop
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨_,pow_pos hp.out.pos _,by rw [← map_nsmul,hs,map_zero]⟩
  · rintro ⟨w,hw⟩
    apply primary (n := n) (ρ := ρ) (torsion r (t := y - w.val) (n := n) (by rw [map_sub]; exact hw))
    · intro g
      apply r.killed (n := n)
      rw [← hz,← boundary_map _ (r.stable.pow n),(ρ.fixed_iff _).mp hy]
      rfl
    · intro g
      rw [boundary_sub,(ρ.fixed_iff _).mp w.prop,Pi.zero_apply,sub_zero,hz]

end Boundary
end QADuality
#print axioms QADuality.Boundary.primary
#print axioms QADuality.Boundary.fixed_mul
#print axioms QADuality.Boundary.fixed_div
#print axioms QADuality.Boundary.iff_fixed

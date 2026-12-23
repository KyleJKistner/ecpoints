import MRField.Release.QADualityLinear

/-!
# The point-support criterion

On a ramified division tower, all primary classes of a finite expansion
vanish exactly when its integer tests on fixed points vanish. The
necessary direction uses level e*s to test divisibility by p^s.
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
namespace Fixed
variable {I : Type} [Fintype I] (U : I → AddMonoid.End M) (hs : ∀ i, ρ.stable (U i))
    (hc : ∀ i, Commute (U i) D) (c : I → ℤ_[p])

include hc
theorem at_level (Z : Division ρ D) (n : ℕ) :
    (fun g => expansion U c (digits r Z n g)) ∈ (σ).boundaries ↔
      ∃ w : ρ.fixed, IsOfFinAddOrder
        ((approxFixed U hs c n Z.base).val - (D^n) w.val) := by
  have E₀ : (D^n) (approx U c n (Z.y n)) = (approxFixed U hs c n Z.base).val :=
    (approx_power U hc c Z n).trans (coe_approx U hs c n Z.base).symm
  have hf : (D^n) (approx U c n (Z.y n)) ∈ ρ.fixed := E₀.symm ▸ (approxFixed U hs c n Z.base).prop
  rw [Boundary.iff_fixed r _ (approx_boundary r U hs c Z n) hf,E₀]

theorem fixed_test (sur : Function.Surjective D) (h : Invisible r (expansion U c)) :
    Null U hs c := by
  intro x f
  obtain ⟨Z,rfl⟩ := Boundary.lift sur x
  apply PadicInt.ext_of_toZModPow.mp
  intro s
  obtain ⟨w,hw⟩ := (at_level r U hs hc c Z (e*s)).mp (h Z (e*s))
  obtain ⟨y,hy⟩ := Boundary.fixed_mul r s w
  rw [hy] at hw
  have t : IsOfFinAddOrder (approxFixed U hs c (e*s) Z.base - p^s • y) := by
    obtain ⟨b,hb,eb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hw
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨b,hb,Subtype.ext eb⟩
  have eq := Integer.zero f t
  rw [map_sub,map_nsmul,nsmul_eq_mul,sub_eq_zero] at eq
  rw [test_reduce U hs c _ _ (Nat.le_mul_of_pos_left s r.positive),
    map_zero,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨f y,eq⟩

theorem invisible_of_null [Module.Finite ℤ ρ.fixed] (h : Null U hs c) :
    Invisible r (expansion U c) := by
  intro Z n
  apply (at_level r U hs hc c Z n).mpr
  obtain ⟨y,hy⟩ := Integer.divisible _ _ ((null_iff U hs c).mp h n n le_rfl Z.base)
  obtain ⟨w,hw⟩ := Boundary.fixed_div r n y
  refine ⟨w,?_⟩
  rw [hw]
  obtain ⟨b,hb,eb⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨b,hb,congrArg Subtype.val eb⟩

theorem criterion [Module.Finite ℤ ρ.fixed] (sur : Function.Surjective D) :
    Invisible r (expansion U c) ↔ Null U hs c :=
  ⟨fixed_test r U hs hc c sur,invisible_of_null r U hs hc c⟩

end Fixed
end QADuality
#print axioms QADuality.Fixed.at_level
#print axioms QADuality.Fixed.fixed_test
#print axioms QADuality.Fixed.invisible_of_null
#print axioms QADuality.Fixed.criterion

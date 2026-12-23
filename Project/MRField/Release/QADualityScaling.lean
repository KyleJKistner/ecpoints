import MRField.Release.QADualityLinear

/-!
# Vanishing of all primary point classes is insensitive to p-power scaling

Pass from level n to n+em, use the p^m-vanishing there, and apply the
inverse ramification unit to its boundary witness. No divisibility of
the fixed-point group is used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 510000
namespace QADuality
open MRField DiscreteAction MRScout.Lattice
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {D : AddMonoid.End M}
    {p e : ℕ} (r : Ramified ρ D p e)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "σ" => Primary.action p ρ
local notation "E" => Primary.operator p D
namespace Fixed

theorem digits_shift (Z : Division ρ D) (g : G) (n m : ℕ) :
    (E^m) (digits r Z (n+m) g) = digits r Z n g := by
  induction m with
  | zero => rw [pow_zero,Nat.add_zero]; rfl
  | succ m ih =>
    rw [pow_succ,end_mul,Nat.add_succ]
    have h : E (digits r Z (n+m+1) g) = digits r Z (n+m) g :=
      Subtype.ext (Z.compatible r.stable (n+m) g)
    rw [h,ih]

include r in
theorem stable_power (m : ℕ) :
    ∃ U : AddMonoid.End X, (σ).stable U ∧ ∀ x : X, (E^(e*m)) x = U (p^m • x) := by
  obtain ⟨u,hu,_,he⟩ := r.units
  have hv : ρ.stable (u⁻¹).val := fun g => (hu g).units_inv_right
  have ee : D ^ e = p * (u⁻¹).val := by rw [← he,mul_assoc,Units.mul_inv,mul_one]
  refine ⟨Primary.operator p ((u⁻¹).val ^ m),Primary.stable p (hv.pow m),?_⟩
  intro x
  apply Subtype.ext
  refine (Primary.unwrap_pow p D _ x).trans ?_
  change (D^(e*m)) x.val = ((u⁻¹).val^m) (p^m • x.val)
  rw [pow_mul,ee,(Nat.cast_commute p _).mul_pow,← Nat.cast_pow,map_nsmul]
  rfl

theorem scale {u : AddMonoid.End X} (h : Invisible r u) (a : ℕ) : Invisible r (a • u) :=
  fun Z n => (σ).boundaries.nsmul_mem (h Z n) a

theorem cancel {u : AddMonoid.End X} (comm : Commute u E)
    (m : ℕ) (h : Invisible r (p^m • u)) : Invisible r u := by
  obtain ⟨U,hU,he⟩ := stable_power r m
  intro Z n
  obtain ⟨y,hy⟩ := h Z (n+e*m)
  refine ⟨U y,funext fun g => ?_⟩
  rw [boundary_map _ hU,hy]
  change U (p^m • u (digits r Z (n+e*m) g)) = u (digits r Z n g)
  rw [← he,← end_mul,(comm.pow_right _).symm.eq,end_mul,digits_shift]

end Fixed
end QADuality
#print axioms QADuality.Fixed.stable_power
#print axioms QADuality.Fixed.scale
#print axioms QADuality.Fixed.cancel

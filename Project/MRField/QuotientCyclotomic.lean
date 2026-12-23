import MRField.Retwist
import MRField.QuotientLevel

/-!
# The cyclotomic identity descends to every quotient
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Isogeny.Kernel
open MRField Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}
    (N : Isogeny.Kernel (twist (LastStep p a) ρ φ hc) (delta p a M) l)

def rootOn : AddMonoid.End N.Space := N.parameter + 1

theorem rootOn_q (x : Points p a M) :
    N.rootOn (N.q x) = N.q (root p a M x) := by
  change N.q (root p a M x - x) + N.q x = _
  rw [map_sub,sub_add_cancel]

theorem rootOn_pow (x : Points p a M) (j : ℕ) :
    (N.rootOn^j) (N.q x) = N.q ((root p a M ^ j) x) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ j ih =>
    rw [pow_succ' N.rootOn j,pow_succ' (root p a M) j,end_mul,end_mul,ih,N.rootOn_q]

theorem polynomial_on : ∑ j ∈ Finset.range p, (N.rootOn ^ (p^a)) ^ j = 0 := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective N.C y
  let ev {X : Type} [AddCommGroup X] (x : X) : AddMonoid.End X →+ X :=
    ⟨⟨fun f => f x,rfl⟩,fun _ _ => rfl⟩
  have v := congrArg (ev x) (polynomial p a M)
  rw [map_sum,map_zero] at v
  change ev (N.q x) (∑ j ∈ Finset.range p, (N.rootOn ^ (p^a)) ^ j) = 0
  rw [map_sum]
  have h (j : ℕ) : ev (N.q x) ((N.rootOn ^ (p^a)) ^ j) =
      N.q (ev x ((root p a M ^ (p^a)) ^ j)) := by
    rw [← pow_mul,← pow_mul]
    exact N.rootOn_pow x _
  simp only [h,← map_sum,v,map_zero]

theorem killed_by_power {x : N.Space} {n : ℕ} (hx : (p^n) • x = 0) :
    x ∈ level N.parameter (Coeff.e p a * n) := by
  obtain ⟨u,hu,_,_⟩ := Coeff.factors N.rootOn N.polynomial_on
  rw [rootOn,add_sub_cancel_right] at hu
  have e : N.parameter ^ Coeff.e p a = (p : AddMonoid.End N.Space) * (u⁻¹).val := by
    rw [← hu,mul_assoc,Units.mul_inv,mul_one]
  rw [level.mem,pow_mul,e,(Nat.cast_commute p ((u⁻¹).val : AddMonoid.End N.Space)).mul_pow,
    ← Nat.cast_pow,end_mul]
  change p^n • (((u⁻¹).val ^ n) x) = 0
  rw [← map_nsmul,hx,map_zero]

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.killed_by_power

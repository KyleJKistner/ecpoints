import MRField.QuotientCyclotomic
import Mathlib.Algebra.Module.ZMod

/-!
# The first quotient level is an elementary abelian group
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

theorem killed_first {x : N.Space} (h : N.parameter x = 0) : p • x = 0 := by
  have e : N.rootOn x = x := by
    change N.parameter x + x = x
    rw [h,zero_add]
  have f (j : ℕ) : (N.rootOn ^ j) x = x := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih => rw [pow_succ' N.rootOn j,end_mul,ih,e]
  let ev : AddMonoid.End N.Space →+ N.Space := ⟨⟨fun u => u x,rfl⟩,fun _ _ => rfl⟩
  have hf (j : ℕ) : ev ((N.rootOn ^ (p^a)) ^ j) = x := by
    rw [← pow_mul]
    exact f _
  have hh := congrArg ev N.polynomial_on
  rw [map_sum,map_zero] at hh
  simpa only [hf,Finset.sum_const,Finset.card_range] using hh

abbrev vector : Module (ZMod p) N.parameter.ker :=
  AddCommGroup.zmodModule fun x => Subtype.ext (N.killed_first x.prop)

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.killed_first

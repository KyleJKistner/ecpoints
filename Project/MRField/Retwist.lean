import MRField.StableQuotient
import MRField.Residual

/-!
# Transporting a subgroup across twists

Stability under the parameter gives stability under the whole group
of shifts. All twists have the same action on the first quotient level.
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

local notation "rot" => shift (LastStep p a) M

theorem rot_mem (t : Indices p a) {x : Points p a M} (hx : x ∈ N.C) :
    rot t x ∈ N.C := by
  obtain ⟨j,rfl⟩ := coordinates _ t
  induction j with
  | zero => rw [pow_zero]; rw [map_one]; exact hx
  | succ j ih =>
    rw [pow_succ' (generator (p^(a+1))) j, map_mul, end_mul]
    have cancel (u v : Points p a M) (h : u-v ∈ N.C) (hv : v ∈ N.C) : u ∈ N.C := by
      simpa only [sub_add_cancel] using N.C.add_mem h hv
    exact cancel _ _ (N.step ih) ih

theorem rotate_action (ψ : G →* Indices p a) (ht : IsLocallyConstant ψ)
    (g : G) (x : Points p a M) :
    (twist (LastStep p a) ρ ψ ht).act g x = (twist (LastStep p a) ρ φ hc).act g (rot ((ψ g)⁻¹ * φ g) x) := by
  apply Subtype.ext
  funext i
  simp only [twist_apply,shift_apply,mul_assoc,mul_inv_cancel_left]

def retwist (ψ : G →* Indices p a) (ht : IsLocallyConstant ψ) :
    Isogeny.Kernel (twist (LastStep p a) ρ ψ ht) (delta p a M) l where
  C := N.C
  killed := N.killed
  stable g := by
    intro x hx
    change (twist (LastStep p a) ρ ψ ht).act g x ∈ N.C
    rw [rotate_action (φ := φ) (hc := hc)]
    exact N.stable _ (N.rot_mem _ hx)
  step := N.step

theorem rotate_mod {x : Points p a M} (hx : N.parameter (N.q x) = 0)
    (t : Indices p a) : N.q (rot t x) = N.q x := by
  obtain ⟨j,rfl⟩ := coordinates _ t
  induction j with
  | zero => rw [pow_zero]; rw [map_one]; rfl
  | succ j ih =>
    rw [pow_succ' (generator (p^(a+1))) j,map_mul,end_mul]
    have aux (y : Points p a M) (he : N.q y = N.q x) :
        N.q (rot (generator (p^(a+1))) y) = N.q y := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact (congrArg N.parameter he).trans hx
    exact (aux _ ih).trans ih

theorem same_action (ψ : G →* Indices p a) (ht : IsLocallyConstant ψ)
    (g : G) {x : N.Space} (hx : N.parameter x = 0) :
    (N.retwist ψ ht).action.act g x = N.action.act g x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N.C x
  have h (w : Points p a M) : (N.retwist ψ ht).action.act g (N.q w) = N.q ((twist (LastStep p a) ρ ψ ht).act g w) := rfl
  rw [h]
  rw [rotate_action (φ := φ) (hc := hc),← N.act,N.rotate_mod hx]

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.same_action

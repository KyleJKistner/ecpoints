import MRChecks.Layout

/-!
# Descent of the actual commutator to a finite joint quotient

The larger group supplies both initial elements. The group H supplies
the tested Frobenius. No extension of the outgoing characters to G
is used and no assumption of linear disjointness is made.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open MRChecks MRChecks.Fresh MRChecks.Directions MRChecks.Layout
open MRChecks.Translation MRChecks.Inertia MRChecks.Cochains
open scoped Classical BigOperators
variable {p k : ℕ} [Fact p.Prime] {Λ : Type}
    {G H D₀ C : Type} [Group G] [Group H] [Group D₀] [CommGroup C]
    {P : Plan p k Λ}

abbrev Slice (κ : D₀ →* C) (r : C) := {d : D₀ // κ d = r}

def permuteSlice (κ : D₀ →* C) (r : C) (w : D₀) (hw : κ w = 1) :
    Equiv.Perm (Slice κ r) where
  toFun d := ⟨w * d.val,by rw [map_mul,hw,one_mul,d.prop]⟩
  invFun d := ⟨w⁻¹ * d.val,by rw [map_mul,map_inv,hw,inv_one,one_mul,d.prop]⟩
  left_inv d := Subtype.ext (inv_mul_cancel_left w d.val)
  right_inv d := Subtype.ext (mul_inv_cancel_left w d.val)

theorem enters (ι : H →* G) (τ : Fin k → G)
    (stop : ∀ i g, comm (τ i) g ∈ ι.range) (g : G) (l : List (Fin k)) (hl : l ≠ []) :
    ∃ y, ι y = nested τ g l := by
  cases l with
  | nil => contradiction
  | cons i l => exact stop i (nested τ g l)

theorem orbit (ι : H →* G) (π : H →* D₀) (onto : Function.Surjective π)
    (κ : D₀ →* C) (r : C) (τ : Cell P.s.pads Bool → Fin k → G)
    (stop : ∀ a i g, comm (τ a i) g ∈ ι.range)
    (u : Cell P.s.pads Bool) (g h : G) :
    ∃ e : Equiv.Perm (Slice κ r), ∀ d, ∃ y z : H,
      π y = d.val ∧ π z = (e d).val ∧ ι z = mover P.s τ u g h * ι y := by
  obtain ⟨l,hl⟩ := enters ι (τ u) (stop u) g P.s.l P.s.nl
  obtain ⟨b,hb⟩ := enters ι (τ u) (stop u) h P.s.r P.s.nr
  have hw : κ (π (comm l b)) = 1 := by simp [Cochains.comm,mul_assoc]
  refine ⟨permuteSlice κ r _ hw,fun d => ?_⟩
  obtain ⟨y,hy⟩ := onto d.val
  refine ⟨y,comm l b * y,hy,?_,?_⟩
  · rw [map_mul,hy]; rfl
  simp [mover,Cochains.comm,hl,hb]

end MRField.Phase
#print axioms MRField.Phase.orbit

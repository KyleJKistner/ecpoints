import MRField.Release.MRScout.Valuations

/-!
# One dual coordinate for each orbit representative

No averaging is used, so neither the group nor a stabilizer needs
order invertible in the coefficient field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRScout.Orbits
open Module LinearMap Function
open scoped Classical
variable {k Γ H I Ω : Type} [Field k] [Group Γ]
  [AddCommGroup H] [Module k H] (ρ : Γ →* H ≃ₗ[k] H)

def difference (f : Γ) : H →ₗ[k] H := (ρ f).toLinearMap - LinearMap.id
abbrev Slot (f : Γ) := ker (difference ρ f).dualMap
abbrev Input (F : I → Γ) := (i : I) → Slot ρ (F i)

theorem fixed (f : Γ) (u : Slot ρ f) (x : H) :
    u.val (ρ f x) = u.val x := by
  have h := DFunLike.congr_fun (mem_ker.mp u.property) x
  change u.val (ρ f x - x) = 0 at h
  rwa [map_sub,sub_eq_zero] at h

theorem composition (a b : Γ) (x : H) : ρ (a*b) x = ρ a (ρ b x) := by
  rw [map_mul]
  rfl

def preserves (u : Dual k H) : Subgroup Γ where
  carrier := { g | ∀ x, u (ρ g x) = u x }
  one_mem' x := by rw [map_one]; rfl
  mul_mem' {g h} hg hh x := by rw [composition,hg _,hh _]
  inv_mem' {g} hg x := by
    have e := hg (ρ g⁻¹ x)
    rw [← composition, mul_inv_cancel, map_one] at e
    exact e.symm

theorem fixed_all (f : Γ) (u : Slot ρ f) {g : Γ} (hg : g ∈ Subgroup.zpowers f) (x : H) :
    u.val (ρ g x) = u.val x := by
  have h : Subgroup.zpowers f ≤ preserves ρ u.val :=
    Subgroup.zpowers_le.mpr (fixed ρ f u)
  exact h hg x

theorem dimension [Fintype I] [FiniteDimensional k H] (F : I → Γ) :
    finrank k (Input ρ F) = ∑ i, finrank k (ker (difference ρ (F i))) := by
  have : ∀ i : I, Module.Free k (Slot ρ (F i)) := fun i =>
    Module.Free.of_divisionRing k (Slot ρ (F i))
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => Valuations.dual_kernel _

end MRScout.Orbits
#print axioms MRScout.Orbits.difference
#print axioms MRScout.Orbits.Slot
#print axioms MRScout.Orbits.Input
#print axioms MRScout.Orbits.fixed
#print axioms MRScout.Orbits.composition
#print axioms MRScout.Orbits.preserves
#print axioms MRScout.Orbits.fixed_all
#print axioms MRScout.Orbits.dimension

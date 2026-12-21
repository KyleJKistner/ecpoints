import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.Ring

/-! The one-prime jump lemma. V is the relaxed space. In hyperbolic
coordinates the localization map is (u,t). Isotropy and nonvanishing
are explicit inputs to be supplied by arithmetic duality. -/
set_option autoImplicit false
namespace Selmer.Jump
open Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem axis (u t : V →ₗ[K] K) (iso : ∀ x, u x * t x = 0) :
    u = 0 ∨ t = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  have hu' : ∃ x, u x ≠ 0 := by
    by_contra! h
    exact hu (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hu'
  have tx := (mul_eq_zero.mp (iso x)).resolve_left hx
  ext y
  change t y = 0
  by_contra hy
  have uy := (mul_eq_zero.mp (iso y)).resolve_right hy
  have bad := iso (x+y)
  rw [map_add, map_add, uy, tx, add_zero, zero_add] at bad
  exact (mul_ne_zero hx hy) bad

variable [FiniteDimensional K V]

theorem codim_one (f : V →ₗ[K] K) (hf : f ≠ 0) :
    finrank K (LinearMap.ker f) + 1 = finrank K V := by
  have hn : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨x,hx⟩ := hn
  have htop : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro c
    refine ⟨(c / f x) • x, ?_⟩
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
  have hr := f.finrank_range_add_finrank_ker
  rw [htop, finrank_top, Module.finrank_self, Nat.add_comm] at hr
  exact hr

/-- The old local line has second coordinate zero. The localization
test is the restriction of u to that old space. -/
theorem transition (u t : V →ₗ[K] K)
    (iso : ∀ x, u x * t x = 0) (full : ∃ x, u x ≠ 0 ∨ t x ≠ 0) :
    let old := LinearMap.ker t
    let fresh := LinearMap.ker u
    ((∀ x ∈ old, u x = 0) ∧ finrank K fresh = finrank K old + 1) ∨
    ((∃ x ∈ old, u x ≠ 0) ∧ finrank K old = finrank K fresh + 1) := by
  dsimp only
  obtain ⟨x,hx⟩ := full
  rcases axis u t iso with zu|zt
  · left
    subst u
    have ht : t ≠ 0 := by intro h; simp [h] at hx
    constructor
    · simp
    rw [LinearMap.ker_zero, finrank_top]
    exact (codim_one t ht).symm
  · right
    subst t
    have nz : u x ≠ 0 := by simpa using hx
    have hu : u ≠ 0 := by intro h; simp [h] at nz
    rw [LinearMap.ker_zero]
    refine ⟨⟨x, Submodule.mem_top, nz⟩, ?_⟩
    rw [finrank_top]
    exact (codim_one u hu).symm

end Selmer.Jump
#print axioms Selmer.Jump.transition

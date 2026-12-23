import MRChecks.Generators
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Finset.Max

/-!
# Choosing the common power used on the second coefficient lattice

Two generated lattices contain the l-th powers in the original dual
lattices. A single unit pairing before passing to these lattices is
enough. There is no residual irreducibility hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Scale
open Finset MRChecks.Power

variable {R M N : Type} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (π : R) (B : M →ₗ[R] N →ₗ[R] R)

def Divisible (h : ℕ) := ∀ x y, ∃ z : R, B x y = π^h * z

theorem divide (hπ : π ≠ 0) (h : ℕ) (all : Divisible π B h) :
    ∃ F : M →ₗ[R] N →ₗ[R] R, ∀ x y, B x y = π^h * F x y := by
  choose z hz using all
  have cancel {b c : R} : π^h * b = π^h * c → b = c := mul_left_cancel₀ (pow_ne_zero h hπ)
  refine ⟨LinearMap.mk₂ R z ?_ ?_ ?_ ?_,hz⟩
  · intro x u y
    apply cancel
    rw [mul_add,← hz,← hz,← hz,map_add,LinearMap.add_apply]
  · intro c x y
    apply cancel
    rw [smul_eq_mul,mul_left_comm,← hz,← hz,map_smul,LinearMap.smul_apply,smul_eq_mul]
  · intro x y v
    apply cancel
    rw [mul_add,← hz,← hz,← hz,map_add]
  · intro c x y
    apply cancel
    rw [smul_eq_mul,mul_left_comm,← hz,← hz,map_smul,smul_eq_mul]

variable {p : ℕ} [Fact p.Prime] (red : R →+* ZMod p)

theorem last (hπ : π ≠ 0)
    (ker : ∀ u, red u = 0 → ∃ z, u = π * z)
    (r : ℕ) (exact : ∃ x y, B x y = π^r) :
    ∃ (h : ℕ) (F : M →ₗ[R] N →ₗ[R] R),
      h ≤ r ∧ (∀ x y, B x y = π^h * F x y) ∧ ∃ x y, red (F x y) ≠ 0 := by
  classical
  have initial : Divisible π B 0 := fun x y => ⟨B x y,by simp⟩
  let candidates := (range (r+1)).filter (Divisible π B)
  have start : candidates.Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),initial⟩⟩
  obtain ⟨h,hc,max⟩ := exists_max_image candidates id start
  obtain ⟨hr,hd⟩ := mem_filter.mp hc
  have le := Nat.le_of_lt_succ (mem_range.mp hr)
  obtain ⟨F,hF⟩ := divide π B hπ h hd
  refine ⟨h,F,le,hF,?_⟩
  by_contra! bad
  have extra : Divisible π B (h+1) := by
    intro x y
    obtain ⟨z,hz⟩ := ker _ (bad x y)
    exact ⟨z,by rw [hF,hz,pow_succ,mul_assoc]⟩
  have eq : h = r := by
    by_contra ne
    have bigger : h+1 ∈ candidates := mem_filter.mpr
      ⟨mem_range.mpr (by omega),extra⟩
    exact Nat.not_succ_le_self h (max _ bigger)
  subst h
  obtain ⟨x,y,xy⟩ := exact
  have unit : F x y = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero r hπ)
    rw [← hF,xy,mul_one]
  have absurd := bad x y
  rw [unit,map_one] at absurd
  exact one_ne_zero absurd

/-- Division bound in the original dual pair. -/
theorem lattices (hπ : π ≠ 0)
    (ker : ∀ u, red u = 0 → ∃ z, u = π * z)
    (unit : ∃ x y, B x y = 1)
    (P : Submodule R M) (Q : Submodule R N) (l : ℕ)
    (hp : multiples π l M ≤ P) (hq : multiples π l N ≤ Q) :
    ∃ (h : ℕ) (F : P →ₗ[R] Q →ₗ[R] R),
      h ≤ 2*l ∧ (∀ x y, B x.val y.val = π^h * F x y) ∧
      ∃ x y, red (F x y) ≠ 0 := by
  let A := LinearMap.mk₂ R (fun x : P => fun y : Q => B x.val y.val)
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  apply last π A red hπ ker
  obtain ⟨x,y,h⟩ := unit
  refine ⟨⟨π^l • x,hp ⟨x,rfl⟩⟩,⟨π^l • y,hq ⟨y,rfl⟩⟩,?_⟩
  change B (π^l • x) (π^l • y) = _
  simp [h, two_mul, pow_add]

end MRChecks.Scale
#print axioms MRChecks.Scale.lattices

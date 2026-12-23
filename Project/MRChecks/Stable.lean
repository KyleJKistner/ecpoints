import MRChecks.Power
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Stability of the generated lattice

The inverse of a switch requires only a unit 1+πa. Work with the
original lattices and allow all coefficient identities to have errors
in π^n. The collection of boxes is arbitrary.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Stable
open Finset Submodule MRChecks.Action MRChecks.Power

variable {R ι M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (π : R)

theorem cancel (P : Submodule R M) {a : R} (ha : IsUnit a)
    {x : M} (hx : a • x ∈ P) : x ∈ P := by
  obtain ⟨u,rfl⟩ := ha
  have h := P.smul_mem (↑(u⁻¹) : R) hx
  rwa [← mul_smul,Units.inv_mul,one_smul] at h

theorem undo (P : Submodule R M) (a : ι → R) (l : List ι)
    (D : Finset ι) (F : Finset ι → M)
    (unit : ∀ i ∈ l, IsUnit (1 + π * a i))
    (mem : ∀ H ⊆ D, act π a l F H ∈ P) :
    ∀ H ⊆ D, F H ∈ P := by
  induction l with
  | nil => exact mem
  | cons i l ih =>
    refine ih (fun j hj => unit j (List.mem_cons_of_mem _ hj)) ?_
    intro H hH
    have step := mem H hH
    rw [act,adjust] at step
    by_cases hi : i ∈ H
    · rw [ite_eq_left hi] at step
      have lower := mem (H.erase i) ((erase_subset _ _).trans hH)
      rw [act,adjust,ite_eq_right (notMem_erase i H)] at lower
      apply cancel P (unit _ (List.mem_cons_self ..))
      simpa using P.sub_mem step (P.smul_mem (a i) lower)
    · rwa [ite_eq_right hi] at step

variable {B G : Type} [Mul G] (ρ : G → Module.End R M)
    (D : B → Finset ι) (F : B → G → Finset ι → M)

def values (D : B → Finset ι) (F : B → G → Finset ι → M) : Set M :=
  {x | ∃ b g H, H ⊆ D b ∧ F b g H = x}

def lattice (n : ℕ) : Submodule R M :=
  span R (values D F) ⊔ multiples π n M

variable (n : ℕ)

/-- Allow the coefficient action at one vertex to be any unit multiple
of the fixed representation. The defect may be known only modulo π^n. -/
def Identity : Prop :=
  ∀ b g h, ∃ (u : R) (a : ι → R), IsUnit u ∧
    (∀ i ∈ (D b).toList, IsUnit (1 + π * a i)) ∧
    ∀ H ⊆ D b, act π a (D b).toList (fun I => u • ρ g (F b h I)) H -
      (F b (g*h) H - F b g H) ∈ multiples π n M

theorem invariant (eq : Identity π ρ D F n) (g : G) :
    ∀ x ∈ lattice π D F n, ρ g x ∈ lattice π D F n := by
  let P := lattice π D F n
  have each (b : B) (h : G) (I : Finset ι) (hi : I ⊆ D b) : F b h I ∈ P :=
    (le_sup_left : span R (values D F) ≤ P) (subset_span ⟨b,h,I,hi,rfl⟩)
  have lo : multiples π n M ≤ P := le_sup_right
  suffices P ≤ P.comap (ρ g) from fun _ hx => this hx
  refine sup_le (span_le.mpr ?_) ?_
  · rintro x ⟨b,h,H,hh,rfl⟩
    obtain ⟨u,a,hu,ha,rel⟩ := eq b g h
    change ρ g (F b h H) ∈ P
    apply cancel P hu
    refine undo π P a (D b).toList (D b) (fun I => u • ρ g (F b h I)) ha ?_ H hh
    intro I hi
    have q := P.sub_mem (each b (g*h) I hi) (each b g I hi)
    simpa using P.add_mem (lo (rel I hi)) q
  · rintro x ⟨y,rfl⟩
    exact lo ⟨ρ g y, map_smul (ρ g) _ _⟩

theorem depth (eq : Identity π ρ D F n) (l : ℕ)
    (orbit : ∀ x ∉ multiples π 2 M,
      multiples π l M ≤ span R (Set.range fun g => ρ g x))
    (prim : ∃ x ∈ values D F, x ∉ multiples π 2 M) :
    multiples π l M ≤ lattice π D F n := by
  obtain ⟨x,hx,hp⟩ := prim
  apply (orbit x hp).trans
  apply span_le.mpr
  rintro _ ⟨g,rfl⟩
  exact invariant π ρ D F n eq g x
    ((le_sup_left : span R (values D F) ≤ lattice π D F n) (subset_span hx))

end MRChecks.Stable
#print axioms MRChecks.Stable.depth

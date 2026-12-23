import MRChecks.Inertia
import MRChecks.Translation
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# The conditioned Frobenius fiber and the two ordered terms

The new element fixes a chosen extension. Radicals over that extension
give an abelian quotient of the kernel. No assumption of disjointness
between the various governing and radical fields is needed here.
-/

noncomputable section
set_option autoImplicit false
namespace MRChecks.Readout

open Finset MRChecks.Cochains MRChecks.Inertia MRChecks.Local MRChecks.Translation

variable {ι G H C : Type} [Group G] [Group H] [CommGroup C]

/-- One commutator suffices for membership in the kernel. -/
theorem enter (φ : G →* H) (τ : ι → G) (fixed : ∀ i, φ (τ i) = 1)
    (g : G) (l : List ι) (hl : l ≠ []) : nested τ g l ∈ φ.ker := by
  cases l with
  | nil => contradiction
  | cons i l => simp [MonoidHom.mem_ker,nested,Cochains.comm,fixed]

/-- The last commutator acts bijectively inside every permitted abelian
fiber of the kernel. The two initial group elements are unrestricted. -/
theorem preserve (φ : G →* H) (κ : φ.ker →* C) (b : C)
    (τ : ι → G) (fixed : ∀ i, φ (τ i) = 1)
    (g h : G) (l r : List ι) (nl : l ≠ []) (nr : r ≠ []) :
    ∃ e : Equiv.Perm {x : φ.ker // κ x = b},
      ∀ x, ((e x).val : G) = comm (nested τ g l) (nested τ h r) * (x.val : G) := by
  let u : φ.ker := ⟨_,enter φ τ fixed g l nl⟩
  let v : φ.ker := ⟨_,enter φ τ fixed h r nr⟩
  let w := comm u v
  have hw : κ w = 1 := by simp [w,Cochains.comm,mul_assoc]
  let e : Equiv.Perm {x : φ.ker // κ x = b} :=
    { toFun := fun x => ⟨w * x.val, by rw [map_mul,hw,one_mul,x.property]⟩
      invFun := fun x => ⟨w⁻¹ * x.val, by rw [map_mul,map_inv,hw,inv_one,one_mul,x.property]⟩
      left_inv := fun x => Subtype.ext (inv_mul_cancel_left w x.val)
      right_inv := fun x => Subtype.ext (mul_inv_cancel_left w x.val) }
  exact ⟨e,fun _ => rfl⟩

section partition
variable {V W A : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup A]
  [DecidableEq ι]

/-- Pair the two top coefficients using the same ordered partition. -/
theorem transpose (β : V →+ W →+ A) (J : Finset ι)
    (X X' : Finset ι → V) (Y Y' : Finset ι → W) (e : ℤ) :
    top β J X Y' - e • top β J X' Y =
      ∑ I ∈ J.powerset, (β (X I) (Y' (J \ I)) - e • β (X' (J \ I)) (Y I)) := by
  have h : (∑ I ∈ J.powerset, β (X' I) (Y (J \ I))) =
      ∑ I ∈ J.powerset, β (X' (J \ I)) (Y I) := by
    refine sum_bij' (fun I _ => J \ I) (fun I _ => J \ I)
      (fun _ _ => mem_powerset.mpr sdiff_subset)
      (fun _ _ => mem_powerset.mpr sdiff_subset) ?_ ?_ ?_
    · intro I hI
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)
    · intro I hI
      exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)
    · intro I hI
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hI)]
  unfold top
  rw [h,smul_sum,sum_sub_distrib]

end partition

/-- The residue field is prime. A common nonzero multiplier on any
one increment can be divided out inside the subgroup of translations. -/
theorem normalize {p : ℕ} [Fact p.Prime] {Ω A : Type} [AddCommGroup A]
    [Module (ZMod p) A] (φ : Ω → A) (c : ZMod p) (v : A)
    (hc : c ≠ 0) (h : c • v ∈ translations φ) : v ∈ translations φ := by
  let S := AddSubgroup.toZModSubmodule p (translations φ)
  have mem : c • v ∈ S := h
  have hi := S.smul_mem c⁻¹ mem
  rw [← mul_smul,inv_mul_cancel₀ hc,one_smul] at hi
  exact hi

end MRChecks.Readout
#print axioms MRChecks.Readout.preserve
#print axioms MRChecks.Readout.transpose
#print axioms MRChecks.Readout.normalize

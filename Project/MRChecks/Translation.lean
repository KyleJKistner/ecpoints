import MRChecks.Grid
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# From the commutator increments to exact joint uniformity

The probability space here is a finite fiber of the prescribed Frobenius
data. The hypothesis on permutations records the increments supplied by
commutators, separately for each tuple of the remaining directions.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Translation

open Submodule Finset MRChecks.Grid

variable {Ω A : Type} [AddCommGroup A]

def translations (φ : Ω → A) : AddSubgroup A where
  carrier := {t | ∃ e : Ω ≃ Ω, ∀ w, φ (e w) = φ w + t}
  zero_mem' := ⟨Equiv.refl _, fun _ => (add_zero _).symm⟩
  add_mem' := by
    rintro a b ⟨e,he⟩ ⟨f,hf⟩
    exact ⟨e.trans f, fun w => by simp only [Equiv.trans_apply, hf, he, add_assoc]⟩
  neg_mem' := by
    rintro a ⟨e,he⟩
    refine ⟨e.symm, fun w => ?_⟩
    have h := he (e.symm w)
    rw [Equiv.apply_symm_apply] at h
    rw [← sub_eq_add_neg,eq_sub_iff_add_eq]
    exact h.symm

theorem same_sizes (φ : Ω → A) (x y : A) (h : y-x ∈ translations φ) :
    Nat.card {w // φ w = x} = Nat.card {w // φ w = y} := by
  obtain ⟨e,he⟩ := h
  apply Nat.card_congr
  refine e.subtypeEquiv ?_
  intro w
  rw [he,← eq_sub_iff_add_eq,sub_sub_cancel]

variable {Cell Part Slot V G Pad : Type} [Fintype Cell] [Fintype Part] [Fintype Pad]
variable {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V]

theorem decompose [DecidableEq Cell] (d : (Cell → ZMod p) →ₗ[ZMod p] ZMod p)
    (x : Cell → ZMod p) :
    d x = ∑ c, d (Pi.single c 1) * x c := by
  conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
  refine sum_congr rfl fun c _ => ?_
  have eq : Pi.single c (x c) = x c • (Pi.single c 1 : Cell → ZMod p) := by
    ext j
    by_cases h : j = c <;> simp [h]
  rw [eq,map_smul,smul_eq_mul,mul_comm]

variable [DecidableEq Pad]

/-- Every possible translation exists. The hypotheses on the slot
vectors are exactly those used by no_annihilator. -/
theorem full (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (F : G → Slot → V)
    (l r : Cell → Part → Slot)
    (inj : Function.Injective (fun a : Cell × Part => (l a.1 a.2, r a.1 a.2)))
    (detected : ∀ c, ∃ (j : Part) (x y : Slot → V),
      x ∈ span (ZMod p) (Set.range F) ∧ y ∈ span (ZMod p) (Set.range F) ∧
      (∀ i, i ≠ l c j → x i = 0) ∧ (∀ i, i ≠ r c j → y i = 0) ∧
      B (x (l c j)) (y (r c j)) ≠ 0)
    (φ : Ω → Pad → Cell → ZMod p)
    (moves : ∀ (a : Pad) (g h : G),
      Pi.single a (fun c => ∑ j, B (F g (l c j)) (F h (r c j))) ∈ translations φ)
    (z : Pad → Cell → ZMod p) :
    z ∈ translations φ := by
  classical
  rw [← Finset.univ_sum_single z]
  apply AddSubgroup.sum_mem
  intro a _
  let S := AddSubgroup.toZModSubmodule p (translations φ)
  let insert : (Cell → ZMod p) →ₗ[ZMod p] (Pad → Cell → ZMod p) :=
    LinearMap.single (ZMod p) (fun _ => Cell → ZMod p) a
  let D := S.comap insert
  change z a ∈ D
  by_contra miss
  obtain ⟨d,hd,hd'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem miss inferInstance
  let w : Cell → ZMod p := fun c => d (Pi.single c 1)
  have van (g h : G) : weighted B w l r (F g) (F h) = 0 := by
    let inc : Cell → ZMod p := fun c => ∑ j, B (F g (l c j)) (F h (r c j))
    have he : d inc ∈ D.map d := Submodule.mem_map_of_mem (show inc ∈ D from moves a g h)
    rw [hd', Submodule.mem_bot,decompose d] at he
    exact he
  have zw := no_annihilator B F l r inj detected w van
  apply hd
  rw [decompose d]
  exact Finset.sum_eq_zero fun i _ => by
    have h : d (Pi.single i 1) = 0 := congrFun zw i
    rw [h, zero_mul]

end MRChecks.Translation
#print axioms MRChecks.Translation.full
#print axioms MRChecks.Translation.same_sizes

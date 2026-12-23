import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Forgetting the scalars of an extended representation

As a representation over the smaller field the extension is a sum
of images of the original one. Semisimplicity thus supplies a projection
on every invariant subspace, linear for the smaller field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 470000
set_option maxRecDepth 5400
namespace QADuality.Extension
open OAI.NumberTheory.Transcendence.Groups
open scoped Classical
variable {k F G n : Type} [Field k] [Field F] [Algebra k F] [Monoid G]
    (ρ : Representation k G (n → k)) (σ : Representation F G (n → F))
local notation "ι" => algebraMap k F
variable (agree : ∀ (g : G) (x : n → k), σ g (algebraMap k F ∘ x) = algebraMap k F ∘ ρ g x)

variable (k) in
def forget : Representation k G (n → F) where
  toFun g := (σ g).restrictScalars k
  map_one' := by rw [map_one];rfl
  map_mul' g t := by rw [map_mul];rfl

variable (k n) in
def inclusion (c : F) : (n → k) →ₗ[k] (n → F) where
  toFun x := c • (ι ∘ x)
  map_add' x y := by
    funext i
    simp [mul_add]
  map_smul' a x := by
    funext i
    simp [Algebra.smul_def,mul_left_comm]

local notation "τ" => forget k σ
local notation "f" => inclusion k n

include agree in
theorem equivariant (c : F) (g : G) (x : n → k) :
    f c (ρ g x) = τ g (f c x) := by
  change c • (ι ∘ ρ g x) = σ g (c • (ι ∘ x))
  rw [map_smul,agree]

include agree in
theorem stable (c : F) : RepStable τ (LinearMap.range (f c)) := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨_,equivariant ρ σ agree c g x⟩

variable (k F n) in
theorem covers [Fintype n] : (⨆ c : F, LinearMap.range (f c)) = ⊤ := by
  apply top_unique
  intro x _
  have he : x = ∑ i, f (x i) (Pi.single i 1) := by
    funext j
    simp [Finset.sum_apply,inclusion,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ =>
    (le_iSup (fun c : F => LinearMap.range (f c)) (x i)) (LinearMap.mem_range_self _ _)

include agree in
theorem forget_semisimple [Fintype n] (ss : ρ.IsSemisimpleRepresentation) :
    (τ).IsSemisimpleRepresentation := by
  apply ssRep_of_iSup _ (stable ρ σ agree) _ (covers k F n)
  intro c
  exact ssRep_of_surjective ss (f c).rangeRestrict (by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩)
    fun g x => Subtype.ext (equivariant ρ σ agree c g x)

include agree in
theorem weak_projection [Fintype n] (ss : ρ.IsSemisimpleRepresentation)
    (W : Submodule F (n → F)) (st : RepStable σ W) :
    ∃ u : Module.End k (n → F), LinearMap.IsProj W u ∧ ∀ g x, u (σ g x) = σ g (u x) := by
  have hs : RepStable τ (W.restrictScalars k) := fun g _ hx => st g hx
  obtain ⟨u,hu,hg⟩ := hs.exists_proj (forget_semisimple ρ σ agree ss)
  exact ⟨u,⟨hu.map_mem,hu.map_id⟩,hg⟩

end QADuality.Extension
#print axioms QADuality.Extension.equivariant
#print axioms QADuality.Extension.covers
#print axioms QADuality.Extension.forget_semisimple
#print axioms QADuality.Extension.weak_projection


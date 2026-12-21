import Bridge.IntegralImages
import Mathlib.Algebra.Module.Projective

/-!
# Lifting generators from a finite matrix cokernel

The generators lift by projectivity. Their span is the whole module by
separation and completeness, even when compatible lifts were never chosen.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace ECPoints.Global.Adic
open Function Filter Module Selmer Selmer.KummerPreimage Selmer.Duality
open scoped Classical

variable {J : Type} [CommRing J] {M N : Type*} [AddCommGroup M] [Module J M]
  [AddCommGroup N] [Module J N] {π : J} {I : Type} [Fintype I]

local notation "U" => (hyperfilter ℕ : Filter ℕ)

open Selmer.Normalize Matrix
variable [StarRing J] {κ : Type} [Field κ] {p : ℕ} (C : Cyclo.Data J κ p)
  {k m : ℕ} (Y : Matrix I I J)

def Presented (M : Type*) [AddCommGroup M] [Module J M]
    (m : ℕ) (D : Matrix I I (C.R m)) : Prop :=
  letI : Module J (Coker D) := Module.compHom (Coker D) (C.fJ m)
  Nonempty (Coker D ≃ₗ[J] ModScalar M (C.π ^ m))

omit [Fintype I] in
theorem reduce_vector (v w : I → J) (m : ℕ) :
    reduce C.π (I → J) m v = reduce C.π (I → J) m w ↔
      C.fJ m ∘ v = C.fJ m ∘ w := by
  rw [reduce_eq,funext_iff]
  simp only [Function.comp_apply,C.eq]
  constructor
  · rintro ⟨z,h⟩ i
    exact ⟨z i,congrFun h i⟩
  · intro h
    choose z hz using h
    exact ⟨z,funext hz⟩

def project (m : ℕ) (D : Matrix I I (C.R m)) :
    letI : Module J (Coker D) := Module.compHom (Coker D) (C.fJ m)
    (I → J) →ₗ[J] Coker D := by
  letI : Module J (Coker D) := Module.compHom (Coker D) (C.fJ m)
  let q := (LinearMap.range (differential D)).mkQ
  exact {
    toFun := fun x => q (mapVector (C.fJ m) x)
    map_add' := fun x y => by rw [map_add,map_add]
    map_smul' := fun r x => by
      change q (mapVector _ (r • x)) = C.fJ m r • q (mapVector _ x)
      rw [map_smulₛₗ,map_smul] }

theorem project_surjective (m : ℕ) (D : Matrix I I (C.R m)) :
    Surjective (project C m D) := by
  intro z
  obtain ⟨v,rfl⟩ := (LinearMap.range (differential D)).mkQ_surjective z
  choose x hx using fun i => C.onto m (v i)
  exact ⟨x,congrArg (LinearMap.range (differential D)).mkQ (funext hx)⟩

theorem project_zero (v : I → J) (m : ℕ) :
    project C m (Y.map (C.fJ m)) v = 0 ↔
      ∃ w, reduce C.π (I → J) m v = reduce C.π (I → J) m (differential Y w) := by
  let D := Y.map (C.fJ m)
  change (Submodule.Quotient.mk (p := LinearMap.range (differential D)) (C.fJ m ∘ v) = 0) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  have eq (w : I → J) :
      C.fJ m ∘ differential Y w = differential D (C.fJ m ∘ w) :=
    funext ((C.fJ m).map_mulVec Y w)
  simp only [reduce_vector,eq]
  constructor
  · rintro ⟨y,hy⟩
    choose w hw using fun i => C.onto m (y i)
    exact ⟨w,hy.symm.trans (congrArg (differential D) (funext hw).symm)⟩
  · rintro ⟨w,h⟩
    exact ⟨_,h.symm⟩

theorem witness (c : Complete C.π) (sm : Separates C.π M)
    (hm : 0 < m) (h : Presented C M m (Y.map (C.fJ m))) :
    Witness (differential Y) C.π M m := by
  let D := Y.map (C.fJ m)
  let : Module J (Coker D) := Module.compHom (Coker D) (C.fJ m)
  obtain ⟨e⟩ := h
  let g := e.toLinearMap.comp (project C m D)
  have sur : Surjective g := e.surjective.comp (project_surjective C m D)
  obtain ⟨f,hf⟩ := Module.projective_lifting_property (reduce C.π M m) g
    (Submodule.mkQ_surjective _)
  refine ⟨f,sm.gen c f ?_,?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (LinearMap.lsmul J M (C.π^1))) z
    obtain ⟨v,hv⟩ := sur (reduce C.π M m x)
    exact ⟨v,reduce_mono C.π hm ((DFunLike.congr_fun hf v).trans hv)⟩
  · intro v
    have eq : reduce C.π M m (f v) = e (project C m D v) := DFunLike.congr_fun hf v
    rw [eq,map_eq_zero_iff e e.injective]
    exact project_zero C Y v m

theorem witness_mono (Z : Matrix I I J) (le : k ≤ m)
    (eq : Z.map (C.fJ k) = Y.map (C.fJ k))
    (h : Witness (differential Z) C.π M m) :
    Witness (differential Y) C.π M k := by
  obtain ⟨f,sur,hf⟩ := h
  refine ⟨f,sur,?_⟩
  intro v
  rw [hf.descend _ sur le]
  refine exists_congr fun w => ?_
  have hz : reduce C.π (I → J) k (differential Z w) =
      reduce C.π (I → J) k (differential Y w) := by
    rw [reduce_vector]
    exact (funext ((C.fJ k).map_mulVec Z w)).trans ((congrArg
      (fun t => t *ᵥ (C.fJ k ∘ w)) eq).trans (funext ((C.fJ k).map_mulVec Y w)).symm)
  rw [hz]

theorem coker_of_approximations [Finite κ] (c : Complete C.π) (sm : Separates C.π M)
    (h : ∀ k : ℕ, 0 < k → ∃ (m : ℕ) (Z : Matrix I I J), k ≤ m ∧
      Z.map (C.fJ k) = Y.map (C.fJ k) ∧ Presented C M m (Z.map (C.fJ m))) :
    Nonempty (Coker Y ≃ₗ[J] M) := by
  apply lift (differential Y) c (limits C c) (separated C) sm
  intro k hk
  obtain ⟨m,Z,le,eq,hZ⟩ := h k hk
  exact witness_mono C Y Z le eq (witness C Z c sm (hk.trans_le le) hZ)

end ECPoints.Global.Adic

#print axioms ECPoints.Global.Adic.coker_of_approximations

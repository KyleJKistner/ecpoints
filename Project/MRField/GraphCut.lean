import MRField.CutEquality
import MRField.MoveBlock

/-! # Comparison over an arbitrary base group and representation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace MRField.Ambient
open MRField Orbit Isogeny
open scoped Classical

variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    {ρ : DiscreteAction G M} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} (hc : IsLocallyConstant φ)
    (N : Family ρ p a l)
    (H : (specialize N 1 (one_lc _ _ _)).Subspace) (U : Set G) {I : Subgroup G}

def graph (θ : G → Indices p a) : N.Space →+ (U → N.Space) where
  toFun x g := N.action.boundary x (g.val,θ g.val)
  map_zero' := funext fun _ => by simp [DiscreteAction.boundary]
  map_add' x y := by
    funext t
    simp only [DiscreteAction.boundary,Pi.add_apply,map_add]
    abel

def boundaryCut (θ : G → Indices p a) : AddSubgroup (U → N.Space) :=
  (level N.parameter (Coeff.e p a + 1)).map (graph N U θ) ⊓ valued H.H

theorem graph_eq (θ : G → Indices p a) (he : ∀ t ∈ U, θ t = φ t) :
    graph N U θ = (specialize N φ hc).coboundary U := by
  apply AddMonoidHom.ext
  intro x
  funext t
  change N.action.boundary x (t.val,θ t.val) = _
  rw [he _ t.prop]
  rfl

theorem boundary_eq (θ : G → Indices p a) (he : ∀ t ∈ U, θ t = φ t)
    (good : InertiaGood ρ I p) (hr : ¬ I ≤ φ.ker) (hu : (I : Set G) ⊆ U) :
    boundaryCut N H U θ =
      (specialize N φ hc).condition (moveBlock N 1 φ (one_lc _ _ _) hc H) U (Coeff.e p a) :=
by
  let T := specialize N φ hc
  let V := moveBlock N 1 φ (one_lc _ _ _) hc H
  have h : (level T.parameter (Coeff.e p a + 1)).map (graph N U θ) ⊓ valued V.H =
      T.condition V U (Coeff.e p a) :=
    cut_eq T V U good hr hu (graph N U θ) (graph_eq hc N U θ he)
  have hp' : N.parameter = T.parameter := rfl
  have hv : H.H = V.H := rfl
  unfold boundaryCut
  rw [hp',hv]
  exact h

end MRField.Ambient
#print axioms MRField.Ambient.boundary_eq

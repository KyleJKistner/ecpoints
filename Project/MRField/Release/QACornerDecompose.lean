import MRField.Release.QACornerLifts
import MRField.Release.QACornerDigits

/-! Derive the local decompositions with exponents |J| and 1 from the
integral charts and local lifts, keeping the finite term explicit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace QACorner.Projection
open MRField MRScout.Scalar Finset MRChecks MRChecks.Faces MRChecks.Interpolation
variable {ι G U M : Type} [DecidableEq ι] [Group G] [TopologicalSpace G]
    {p t : ℕ} [Fact p.Prime] [AddCommGroup U] [Module (Coeff.O p t) U]
    [AddCommGroup M] {D : AddMonoid.End M} {ρ : DiscreteAction G M}
    {z : ι} {J : Finset ι}
    {F : Facets (Coeff.pi p t) z J G U}
    {L : ρ.stable D}
variable (X : Projection F L)
    {A : Type} (τ : A → G) {C P : Submodule (Coeff.O p t) (A → U)}
    {i : ι} {S : Finset ι} {x : G → U}
local notation "π" => Coeff.pi p t
local notation "raw" => F.atSite τ

def up (x : G → U) (g : G) := X.hi (x g)

def delta (x : G → U) (g : G) := X.hi (Levels.total F g) - X.hi (x g)

/-- Definitionally the local lifting property returned by Levels.solve. -/
def localLift (P : Submodule (Coeff.O p t) (A → U)) (x : G → U) :=
  ∃ u ∈ P, (∀ g, X.up x (τ g) = X.hi (u g)) ∧
    ∃ v, u - eval π raw (insert z J) = π^2 • v

theorem left (d : Chart π C P raw i S) (e : insert i S = insert z J)
    (h : X.localLift τ P x) :
    ∃ a ∈ P, ∀ g, X.delta x (τ g) =
      X.hi (a g) + shift D (1+(#J+1)) (#J) (X.hi (raw S g)) := by
  obtain ⟨u,hu,eu,_⟩ := h
  have size : #S = #J := by
    have eq := congrArg Finset.card e
    rw [card_insert_of_notMem d.out,card_insert_of_notMem F.out] at eq
    exact Nat.succ.inj eq
  have a := Faces.error d u hu
  rw [e,size] at a
  refine ⟨_,a,?_⟩
  intro g
  change X.hi (Levels.total F (τ g)) - X.up x (τ g) = _
  rw [eu,← X.shift_hi,Pi.sub_apply,Pi.sub_apply,Pi.smul_apply,
    F.eval_at,map_sub,map_sub,sub_add_cancel]
  rfl

theorem right (d : Chart π C P raw i S) (e : insert i S = insert z J)
    (h : X.localLift τ P x) :
    ∃ u ∈ C, ∃ q : A → level D (1+(#J+1)),
      (∀ g, X.up x (τ g) = shift D _ 1 (q g)) ∧
      ∀ g, level.reduce D 1 (#J+1) (q g) = X.red (raw {i} g) + X.red (u g) := by
  obtain ⟨y,_,ey,near⟩ := h
  rw [← e] at near
  obtain ⟨u,hu,v,hv⟩ := Faces.divide d y near
  let w := raw {i} + u + π • v
  refine ⟨u,hu,X.hi ∘ w,?_,?_⟩
  · intro g
    rw [ey,hv,Pi.smul_apply,Function.comp_apply,← X.shift_hi,pow_one]
  · intro g
    change X.red ((raw {i} g + u g) + π • v g) = _
    rw [map_add,map_add,X.red_pi,add_zero]

theorem fixed_left (d : F.fixed τ P) (h : X.localLift τ P x) :
    ∃ a ∈ P, ∀ g, X.delta x (τ g) = X.hi (a g) := by
  obtain ⟨u,hu,eu,_⟩ := h
  refine ⟨_,P.sub_mem (Facets.finite_eval τ d) hu,?_⟩
  intro g
  change X.hi (Levels.total F (τ g)) - X.up x (τ g) = _
  rw [eu,Pi.sub_apply,map_sub,F.eval_at]
  rfl

end QACorner.Projection
#print axioms QACorner.Projection.left
#print axioms QACorner.Projection.right
#print axioms QACorner.Projection.fixed_left

import MRField.KernelLocal
import MRField.LocalCondition

/-!
# The genuine Kummer tests on a quotient of the trace twist

They retain the original quantification over all embeddings and places.
The reverse map multiplies by the fixed comparison power.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace MRField.Isogeny.Kernel
open SAV MRField Orbit Change
open scoped Classical
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    {A : AbVar k} {p a l : ℕ} [hp : Fact p.Prime]
    {φ : GK K →* Indices p a} {hc : IsLocallyConstant φ}
    (N : Isogeny.Kernel (model A φ hc) (D A p a K) l)
    (f : Lift k K L)

abbrev here := N.transport (embed A p a f) (delta_map A p a f) f.res
    (map_action A f φ hc)

abbrev send := N.includeAt (embed A p a f) (delta_map A p a f) f.res
    (map_action A f φ hc)

theorem send_injective : Function.Injective (N.send f) :=
  N.local_injective _ _ _ _ (injective A p a f)

def localized : (GK K → N.Space) →+ (GK L → (N.here f).Space) where
  toFun z g := N.send f (z (f.res g))
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def localTest : AddSubgroup (GK K → N.Space) :=
  (N.here f).action.boundaries.comap (N.localized f)

theorem into_test {z : GK K → fibre A p a K} (hz : z ∈ test A φ hc f) :
    (fun g => N.q (z g)) ∈ N.localTest f := by
  obtain ⟨x,hx⟩ := hz
  refine ⟨(N.here f).q x,funext fun g => ?_⟩
  rw [Kernel.boundary,hx]
  rfl

theorem back_test {z : GK K → N.Space} (hz : z ∈ N.localTest f) :
    (fun g => N.returnMap (z g)) ∈ test A φ hc f := by
  obtain ⟨x,hx⟩ := hz
  refine ⟨(N.here f).returnMap x,funext fun g => ?_⟩
  have hs := (Orbit.ramified p a (pointAction A L) (φ.comp f.res) (local_char f φ hc)).stable
  rw [Kernel.returned_boundary _ hs,hx]
  exact N.returned _ _ _ _ (z (f.res g))

theorem stable_test {z : GK K → N.Space} (hz : z ∈ N.localTest f) :
    pointwise N.parameter z ∈ N.localTest f := by
  obtain ⟨x,hx⟩ := hz
  refine ⟨(N.here f).parameter x,funext fun g => ?_⟩
  have hs := (Orbit.ramified p a (pointAction A L) (φ.comp f.res) (local_char f φ hc)).stable
  rw [DiscreteAction.boundary_map _ ((N.here f).equivariant hs),hx]
  exact (N.descends _ _ _ _ (z (f.res g))).symm

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.into_test
#print axioms MRField.Isogeny.Kernel.back_test

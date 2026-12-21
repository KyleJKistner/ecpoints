import Selmer.FrameGraphLift
import Selmer.FrameNilpotent
import Selmer.FrameUniversal

/-!
# The cyclotomic order acts on the actual kernel of summation

On integer tuples every relation in the coefficient order acts as zero.
Dividing the relation by powers of the root minus one makes its action
divisible by arbitrarily high powers of p. Testing the same polynomial
on integer tuples transfers the result to every additive group, even
one containing divisible torsion.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic

variable {J k : Type} [CommRing J] [StarRing J] [Field k]
  {p : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hp : Irreducible p)

include hp in
theorem integer_relations (v : AddMonoid.End (Tuples p ℤ)) (hv : (0,v) ∈ graph C (rotate p ℤ)) :
    v = 0 := by
  have one : p ≠ 1 := by
    intro e
    exact hp.not_isUnit (e.symm ▸ isUnit_one)
  have pos : 0 < p := Nat.pos_of_ne_zero hp.ne_zero
  apply AddMonoidHom.ext
  intro x
  apply tuples_separated (v x) (by omega)
  intro n
  obtain ⟨a,ea⟩ := graph_division C _ hp (rotate_sum p ℤ) hv (p*n)
  obtain ⟨t,et⟩ := rotation_factor C hp _ (rotate_pow p ℤ) n
  refine ⟨t (a x),?_⟩
  rw [ea,et,← Nat.cast_pow]
  exact AddMonoid.End.natCast_apply _ _

variable (E : Type*) [AddCommGroup E]
include hp in
theorem tuple_relations (v : AddMonoid.End (Tuples p E)) (hv : (0,v) ∈ graph C (rotate p E)) :
    v = 0 := by
  obtain ⟨u,hu,comp⟩ := graph_lift C (rotate p ℤ) _ hv
  apply universal_zero
  intro F hF x
  rw [← comp F hF x,integer_relations C hp u hu]
  exact map_zero F

def tupleModule : Module C.order (Tuples p E) :=
  Module.compHom _ (graphMap C (rotate p E) (tuple_relations C hp E))

theorem tuple_root (x : Tuples p E) :
    letI := tupleModule C hp E
    C.rootInOrder • x = rotate p E x := by
  change graphMap C (rotate p E) (tuple_relations C hp E) C.rootInOrder x = _
  rw [graphMap_root]

def tupleModel :
    letI := tupleModule C hp E
    Augment C E (Tuples p E) :=
  letI := tupleModule C hp E
  tuples E C (tuple_root C hp E)

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.integer_relations
#print axioms Selmer.SwitchRing.Frame.Arithmetic.tuple_relations
#print axioms Selmer.SwitchRing.Frame.Arithmetic.tuple_root
#print axioms Selmer.SwitchRing.Frame.Arithmetic.tupleModel

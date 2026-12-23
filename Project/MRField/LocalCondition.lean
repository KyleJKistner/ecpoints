import MRField.BaseChange
import MRField.Drops

/-!
# Crossed homomorphisms with Kummer local conditions

At each completion require that the cocycle be a boundary in the whole
geometric group after forgetting its finite coefficient bound. Include
all finite base changes explicitly to allow restriction without choices.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open Orbit
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
  (A : AbVar k) {p a : ℕ} [Fact p.Prime] (φ : GK K →* Indices p a) (hc : IsLocallyConstant φ)

def test (hc : IsLocallyConstant φ) (f : Lift k K L) : AddSubgroup (GK K → fibre A p a K) :=
  (model A (φ.comp f.res) (local_char f φ hc)).boundaries.comap (pull A p a f)

theorem passes (hc : IsLocallyConstant φ) (f : Lift k K L) :
    (model A φ hc).boundaries ≤ test A φ hc f := by
  rintro _ ⟨x,rfl⟩
  exact ⟨embed A p a f x,funext fun g => (map_boundary A f φ hc g x).symm⟩

theorem closed_test (hc : IsLocallyConstant φ) (f : Lift k K L)
    {z : GK K → fibre A p a K} (hz : z ∈ test A φ hc f) :
    pointwise (D A p a K) z ∈ test A φ hc f := by
  obtain ⟨t,ht⟩ := hz
  refine ⟨D A p a L t,funext fun g => ?_⟩
  let hs := (ramified p a (pointAction A L) (φ.comp f.res) (local_char f φ hc)).stable
  rw [DiscreteAction.boundary_map _ hs,ht]
  exact (delta_map A p a f _).symm

def allowed (hc : IsLocallyConstant φ) : AddSubgroup (GK K → fibre A p a K) where
  carrier := {z | z ∈ (model A φ hc).cycles ∧
    ∀ (J : Type) [Field J] [NumberField J] [Algebra k J] (f : Lift k K J) (v : Place J),
      z ∈ test A φ hc ((v.lift k).comp f)}
  zero_mem' := ⟨(model A φ hc).cycles.zero_mem,fun _ _ _ _ _ _ => AddSubgroup.zero_mem _⟩
  add_mem' hx hy := ⟨(model A φ hc).cycles.add_mem hx.1 hy.1,
    fun J _ _ _ f v => AddSubgroup.add_mem _ (hx.2 J f v) (hy.2 J f v)⟩
  neg_mem' hx := ⟨(model A φ hc).cycles.neg_mem hx.1,
    fun J _ _ _ f v => AddSubgroup.neg_mem _ (hx.2 J f v)⟩

theorem d_allowed (hc : IsLocallyConstant φ) :
    (model A φ hc).boundaries ≤ allowed A φ hc :=
  fun _ h => ⟨(model A φ hc).d_le h,fun _ _ _ _ _ _ => passes A φ hc _ h⟩

theorem closed (hc : IsLocallyConstant φ) {z : GK K → fibre A p a K}
    (hz : z ∈ allowed A φ hc) : pointwise (D A p a K) z ∈ allowed A φ hc :=
  ⟨(model A φ hc).mapped (ramified p a _ _ hc).stable hz.1,
    fun J _ _ _ f v => closed_test A φ hc _ (hz.2 J f v)⟩

def parameter (hc : IsLocallyConstant φ) : AddMonoid.End (allowed A φ hc) where
  toFun z := ⟨_,closed A φ hc z.property⟩
  map_zero' := Subtype.ext (map_zero (pointwise (D A p a K)))
  map_add' _ _ := Subtype.ext (map_add (pointwise (D A p a K)) _ _)

theorem parameter_value (hc : IsLocallyConstant φ) (z : allowed A φ hc) (n : ℕ) (g : GK K) :
    ((parameter A φ hc ^ n) z).val g = (D A p a K ^ n) (z.val g) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ' (parameter A φ hc) n,pow_succ' (D A p a K) n,end_mul,end_mul]
    exact congrArg (D A p a K) ih

def selmer (hc : IsLocallyConstant φ) (n : ℕ) := level (parameter A φ hc) n

theorem selmer_iff (hc : IsLocallyConstant φ) (z : allowed A φ hc) (n : ℕ) :
    z ∈ selmer A φ hc n ↔ ∀ g, (D A p a K ^ n) (z.val g) = 0 := by
  rw [selmer,level.mem,Subtype.ext_iff,funext_iff]
  simp only [parameter_value]
  rfl

def global (hc : IsLocallyConstant φ) (T : Division (model A φ hc) (D A p a K)) (n : ℕ) :
    selmer A φ hc n :=
  ⟨⟨T.z n,d_allowed A φ hc ⟨_,rfl⟩⟩,
    (selmer_iff A φ hc _ n).mpr (T.torsion (ramified p a _ _ hc).stable n)⟩

end Change
end MRField
#print axioms MRField.Change.global

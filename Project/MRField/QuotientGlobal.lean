import MRField.QuotientTest

/-!
# The global comparison on actual locally trivial cocycles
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

def admissible : AddSubgroup (GK K → N.Space) where
  carrier := {z | z ∈ N.action.cycles ∧
    ∀ (J : Type) [Field J] [NumberField J] [Algebra k J] (f : Lift k K J) (v : Place J),
      z ∈ N.localTest ((v.lift k).comp f)}
  zero_mem' := ⟨N.action.cycles.zero_mem,fun _ _ _ _ _ _ => AddSubgroup.zero_mem _⟩
  add_mem' hx hy := ⟨N.action.cycles.add_mem hx.1 hy.1,
    fun J _ _ _ f v => AddSubgroup.add_mem _ (hx.2 J f v) (hy.2 J f v)⟩
  neg_mem' hx := ⟨N.action.cycles.neg_mem hx.1,
    fun J _ _ _ f v => AddSubgroup.neg_mem _ (hx.2 J f v)⟩

theorem quotient_stable : N.action.stable N.parameter :=
  N.equivariant (Orbit.ramified p a (pointAction A K) φ hc).stable

theorem stable_admissible {z : GK K → N.Space} (hz : z ∈ N.admissible) :
    pointwise N.parameter z ∈ N.admissible :=
  ⟨N.action.mapped N.quotient_stable hz.1,
    fun J _ _ _ f v => N.stable_test _ (hz.2 J f v)⟩

def operator : AddMonoid.End N.admissible where
  toFun z := ⟨_,N.stable_admissible z.prop⟩
  map_zero' := Subtype.ext (map_zero (pointwise N.parameter))
  map_add' _ _ := Subtype.ext (map_add (pointwise N.parameter) _ _)

def toQuotient : allowed A φ hc →+ N.admissible where
  toFun z := ⟨(fun g => N.q (z.val g)),
    ⟨⟨z.prop.1.1.comp N.q,fun g t => by dsimp only; rw [z.prop.1.2,map_add,N.act]⟩,
     fun J _ _ _ f v => N.into_test _ (z.prop.2 J f v)⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero N.q)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add N.q _ _)

def fromQuotient : N.admissible →+ allowed A φ hc where
  toFun z := ⟨(fun g => N.returnMap (z.val g)),
    ⟨⟨z.prop.1.1.comp N.returnMap,fun g t => by
       dsimp only; rw [z.prop.1.2,map_add,N.backwards (Orbit.ramified p a (pointAction A K) φ hc).stable]⟩,
     fun J _ _ _ f v => N.back_test _ (z.prop.2 J f v)⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero N.returnMap)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add N.returnMap _ _)

def compare : LiftGap.Compare N.operator (Change.parameter A φ hc) l where
  into := N.toQuotient
  back := N.fromQuotient
  fst _ := rfl
  snd z := Subtype.ext (funext fun g => N.return_step (z.val g))
  recover z := Subtype.ext (funext fun g =>
    (N.recover (z.val g)).trans (parameter_value A φ hc z l g).symm)

end MRField.Isogeny.Kernel
#print axioms MRField.Isogeny.Kernel.compare

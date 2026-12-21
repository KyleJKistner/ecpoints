import Selmer.FrameDivisionRoot

/-!
# Transporting a polynomial in a rotation to another point group

A relation in the graph at the target lifts to the source. A single
lift works simultaneously for all additive maps commuting with the
rotations. Uniqueness in the target then defines the order action.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic

variable {J k : Type} [CommRing J] [StarRing J] [Field k] {p : ℕ}
  (C : Cyclo.Data J k p) {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  (r : AddMonoid.End A) (s : AddMonoid.End B)

theorem graph_lift {j : J} {v : AddMonoid.End B} (hv : (j,v) ∈ graph C s) :
    ∃ u : AddMonoid.End A, (j,u) ∈ graph C r ∧
      ∀ F : A →+ B, (∀ x, F (r x) = s (F x)) → ∀ x, F (u x) = v (F x) := by
  suffices lift : ∀ z ∈ graph C s, ∃ u : AddMonoid.End A, (z.1,u) ∈ graph C r ∧
      ∀ F : A →+ B, (∀ x, F (r x) = s (F x)) → ∀ x, F (u x) = z.2 (F x) from
    lift (j,v) hv
  intro z hz
  change z ∈ Subring.closure {(C.u,s)} at hz
  induction hz using Subring.closure_induction with
  | mem z h =>
    obtain rfl := Set.mem_singleton_iff.mp h
    exact ⟨r,Subring.subset_closure (Set.mem_singleton _),fun _ hF => hF⟩
  | zero => exact ⟨0,(graph C r).zero_mem,fun F _ _ => map_zero F⟩
  | one => exact ⟨1,(graph C r).one_mem,fun _ _ _ => rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨u,hu,eu⟩ := hy
    obtain ⟨v,hv,ev⟩ := hz
    refine ⟨u+v,(graph C r).add_mem hu hv,fun F hF x => ?_⟩
    change F (u x + v x) = y.2 (F x) + z.2 (F x)
    rw [map_add,eu F hF,ev F hF]
  | neg z _ hz =>
    obtain ⟨u,hu,eu⟩ := hz
    refine ⟨-u,(graph C r).neg_mem hu,fun F hF x => ?_⟩
    change F (-u x) = -z.2 (F x)
    rw [map_neg,eu F hF]
  | mul y z _ _ hy hz =>
    obtain ⟨u,hu,eu⟩ := hy
    obtain ⟨v,hv,ev⟩ := hz
    refine ⟨u*v,(graph C r).mul_mem hu hv,fun F hF x => ?_⟩
    change F (u (v x)) = y.2 (z.2 (F x))
    rw [eu F hF,ev F hF]

variable (h : ∀ v : AddMonoid.End B, (0,v) ∈ graph C s → v = 0)

include h in
theorem graph_unique {j : J} {a b : AddMonoid.End B}
    (ha : (j,a) ∈ graph C s) (hb : (j,b) ∈ graph C s) : a = b := by
  have e := (graph C s).sub_mem ha hb
  rw [Prod.mk_sub_mk,sub_self] at e
  exact sub_eq_zero.mp (h _ e)

def graphMap : C.order →+* AddMonoid.End B where
  toFun y := (graph_onto C s y).choose
  map_one' := graph_unique C s h (graph_onto C s 1).choose_spec (graph C s).one_mem
  map_zero' := graph_unique C s h (graph_onto C s 0).choose_spec (graph C s).zero_mem
  map_add' x y := graph_unique C s h (graph_onto C s (x+y)).choose_spec
    ((graph C s).add_mem (graph_onto C s x).choose_spec (graph_onto C s y).choose_spec)
  map_mul' x y := graph_unique C s h (graph_onto C s (x*y)).choose_spec
    ((graph C s).mul_mem (graph_onto C s x).choose_spec (graph_onto C s y).choose_spec)

theorem graphMap_root : graphMap C s h C.rootInOrder = s :=
  graph_unique C s h (graph_onto C s C.rootInOrder).choose_spec
    (Subring.subset_closure (Set.mem_singleton _))

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.graph_lift
#print axioms Selmer.SwitchRing.Frame.Arithmetic.graph_unique
#print axioms Selmer.SwitchRing.Frame.Arithmetic.graphMap_root

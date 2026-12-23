import MRField.Release.QAInterpApplication
import MRField.Release.QACornerSwitch

/-! The geometric-sum slopes of the §5 grids satisfy the §6
switch condition on the actual pair of Galois characters. Both
orientations use the same ratio. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace QAInterp
open MRField MRField.Orbit SAV Finset
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ} [hp : Fact p.Prime]
    (F : Grid k p m t l M) (u v : Fin l → Fin M)

omit hp in
theorem switch_ratio (b : Bool) (i : Fin l) (g : GK k) :
    switch F u v (actSign p t b) i g =
      actSign p t b (Character.rotation (F.order (vertex u v {i})) g /
        Character.rotation (F.order (vertex u v ∅)) g) := by
  rw [map_div]
  rfl

omit hp in
theorem switch_opposite (i : Fin l) (g : GK k) :
    switch F u v (actSign p t false) i g * switch F u v (actSign p t true) i g = 1 := by
  rw [switch_ratio,switch_ratio]
  simp only [actSign,orientation,Bool.false_eq_true,↓reduceIte,
    MonoidHom.comp_apply,invMonoidHom_apply,MonoidHom.id_apply,inv_inv,inv_mul_cancel]

theorem slope_opposite (i : Fin l) (g : GK k) :
    QACorner.residue p t (slope F u v (actSign p t true) g i) =
      -QACorner.residue p t (slope F u v (actSign p t false) g i) := by
  apply QACorner.opposite
  rw [slope,slope,digit_eq,digit_eq,← map_mul,switch_opposite,map_one]

variable {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    {j : Fin l} {J : Finset (Fin l)}

theorem facets_switch (ht : t ≤ m) (b : Bool)
    (C : QACorner.Facets (Coeff.pi p t) j J (GK k) P)
    (ha : ∀ g, C.a g j = slope F u v (actSign p t b) g j) :
    C.Switch (p^(m+1)) (F.χ (vertex u v {j}) / F.χ (vertex u v ∅)) := by
  cases b
  · apply C.inverse_switch (F.order (vertex u v {j})) (F.order (vertex u v ∅)) ht
    intro g
    refine ⟨exponent (switch F u v (actSign p t false) j g),?_,ha g⟩
    rw [exponent_eq,switch_ratio]
    rfl
  apply C.rotation_switch (F.order (vertex u v {j})) (F.order (vertex u v ∅)) ht
  intro g
  refine ⟨exponent (switch F u v (actSign p t true) j g),?_,ha g⟩
  rw [exponent_eq,switch_ratio]
  exact inv_inv _

end QAInterp
#print axioms QAInterp.switch_ratio
#print axioms QAInterp.switch_opposite
#print axioms QAInterp.slope_opposite
#print axioms QAInterp.facets_switch

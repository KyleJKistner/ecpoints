import MRField.Release.QAInterpDiv
import MRField.Release.QACornerConditions

/-! First readings of the interpolation residual group. The comparison
action is arbitrary provided it agrees on first digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
namespace QAInterp.LatticeDigits
open MRField MRChecks.Power
open scoped Classical
variable {R U M G : Type} [CommRing R] [AddCommGroup U] [Module R U]
    [AddCommGroup M] [Group G] [TopologicalSpace G] {π : R}
    {D : AddMonoid.End M} (q : QACorner.Readings π U D)
    (α : DiscreteAction G M) (ρ : G →* Module.End R U)
    (tests : Submodule R (G → U)) (I : Set G)

theorem zero_read (n : ℕ) (x : U) : q.value n x = 0 ↔ x ∈ multiples π n U := by
  simpa using q.congr n x 0

omit [Group G] [TopologicalSpace G] in
theorem same_read (x y : G → U) :
    q.value 1 ∘ x = q.value 1 ∘ y ↔ reduce π x = reduce π y := by
  constructor
  · intro h
    exact funext fun g => (Submodule.Quotient.eq _).mpr ((q.congr _ _ _).mp (congrFun h g))
  · intro h
    exact funext fun g => (q.congr _ _ _).mpr ((Submodule.Quotient.eq _).mp (congrFun h g))

theorem lift_first (agree : ∀ g u, q.value 1 (ρ g u) = α.act g (q.value 1 u))
    (sat' : sat π tests ≤ tests)
    (cont : ∀ x ∈ tests, IsLocallyConstant (q.value 1 ∘ x))
    {z : G → Dig π 1 U} (hz : z ∈ residual π ρ tests I) :
    ∃ x ∈ tests, reduce π x = z ∧ α.crossed (q.value 1 ∘ x) ∧
      ∀ g ∈ I, q.value 1 (x g) = 0 := by
  obtain ⟨x,⟨⟨hl,hi⟩,he⟩,rfl⟩ := Submodule.mem_map.mp hz
  obtain ⟨y,hy,w,hw,e⟩ := Submodule.mem_sup.mp hl
  have h (g : G) : q.value 1 (x g) = q.value 1 (y g) := by
    rw [← e,Pi.add_apply,map_add,(zero_read _ _ _).mpr ((pi_mem _).mp hw g),add_zero]
  refine ⟨y,sat' hy,((same_read q x y).mp (funext h)).symm,⟨cont y (sat' hy),?_⟩,?_⟩
  · intro g a
    have hm : ρ g (x a) + (x g - x (g*a)) ∈ multiples π 1 U :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp he g) a
    have eq := (zero_read q 1 _).mpr hm
    rw [map_add,map_sub,agree,h,h,h,← add_sub_assoc,sub_eq_zero,add_comm] at eq
    exact eq.symm
  intro g hg
  exact (h g).symm.trans ((zero_read q 1 _).mpr
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hi g) hg))

omit [Group G] [TopologicalSpace G] in
theorem reduce_zero {x : G → U} (g : G) : reduce π x g = 0 ↔ q.value 1 (x g) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).trans (zero_read q _ _).symm

end QAInterp.LatticeDigits
#print axioms QAInterp.LatticeDigits.zero_read
#print axioms QAInterp.LatticeDigits.same_read
#print axioms QAInterp.LatticeDigits.lift_first
#print axioms QAInterp.LatticeDigits.reduce_zero

import MRField.BaseChange

/-!
# All torsion coordinates over a completion descend to the global closure
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace MRField.Change
open SAV Orbit
open scoped Classical
variable {k K L : Type} [Field k] [NumberField k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] (A : AbVar k) {p a : ℕ} [Fact p.Prime] (f : Lift k K L)

theorem torsion_descend {n : ℕ} (hn : 0 < n) (y : fibre A p a L) (hy : n • y = 0) :
    ∃ x : fibre A p a K, n • x = 0 ∧ embed A p a f x = y := by
  choose t ht he using fun i => PowAPI.desc A hn f.top (y.val i)
    (congrFun (congrArg Subtype.val hy) i)
  have hf : t ∈ integral (LastStep p a) (A.Point (AlgebraicClosure K)) := by
    intro j
    apply A.map_injective f.top
    rw [trace,map_sum,map_zero]
    simp only [he]
    exact y.prop j
  exact ⟨⟨t,hf⟩,Subtype.ext (funext ht),Subtype.ext (funext he)⟩

end MRField.Change
#print axioms MRField.Change.torsion_descend

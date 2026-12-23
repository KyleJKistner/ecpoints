
import MRField.Geometry

/-!
# The field of definition of a geometric point
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace MRField
open SAV IntermediateField InfiniteGalois

variable {k : Type} [Field k] (A : AbVar k) (x : Geom A)

def fixPoint : Subgroup (GK k) where
  carrier := {g | A.act g x = x}
  one_mem' := A.act_one x
  mul_mem' {g h} hg hh := (A.act_mul g h x).trans ((congrArg (A.act g) hh).trans hg)
  inv_mem' {g} hg := by
    change A.act g⁻¹ x = x
    calc
      _ = A.act g⁻¹ (A.act g x) := congrArg _ (Eq.symm hg)
      _ = x := by rw [← A.act_mul,inv_mul_cancel,A.act_one]

theorem clopen_fixPoint : IsClopen (fixPoint A x : Set (GK k)) :=
  (A.continuous_action x).isClopen_fiber x

def fieldOf : Ext k := fixedField (fixPoint A x)

variable [NumberField k]

theorem fixes_fieldOf : (fieldOf A x).fixingSubgroup = fixPoint A x :=
  fixingSubgroup_fixedField ⟨fixPoint A x,(clopen_fixPoint A x).isClosed⟩

theorem fieldOf_finite : FiniteDimensional k (fieldOf A x) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [fixes_fieldOf]
  exact (clopen_fixPoint A x).isOpen

theorem fieldOf_le (L : Ext k) : fieldOf A x ≤ L ↔ x ∈ ptsAt A L := by
  constructor
  · intro h
    have sub : L.fixingSubgroup ≤ fixPoint A x := by
      rw [← fixes_fieldOf]
      exact IntermediateField.fixingSubgroup_antitone h
    apply spec_descent_of_fixed (X := A.sch) L.val
      (fun σ : L.fixingSubgroup => galHom k (σ.val : GK k))
    · intro z hz
      have mem : z ∈ fixedField L.fixingSubgroup :=
        by rw [mem_fixedField_iff]; exact fun σ hσ => hz ⟨σ,hσ⟩
      rw [fixedField_fixingSubgroup] at mem
      exact ⟨⟨z,mem⟩,rfl⟩
    · intro σ
      exact sub σ.property
  · intro hx
    calc
      fieldOf A x ≤ fixedField L.fixingSubgroup :=
        fixedField_antitone (show L.fixingSubgroup ≤ fixPoint A x
          from fun σ hσ => fixed A hx σ hσ)
      _ = L := fixedField_fixingSubgroup L

theorem fieldOf_bot : fieldOf A x = ⊥ ↔ x ∈ basePoints A := by
  constructor
  · intro h
    have eq : fixPoint A x = ⊤ := by rw [← fixes_fieldOf,h,fixingSubgroup_bot]
    exact A.descent x fun σ => (show σ ∈ fixPoint A x by rw [eq]; trivial)
  · rintro ⟨y,rfl⟩
    have eq : fixPoint A (A.map (toClosure k k) y) = ⊤ :=
      top_unique (fun σ _ => A.act_toClosure σ y)
    rw [fieldOf,eq,InfiniteGalois.fixedField_bot]

end MRField
#print axioms MRField.fieldOf_le
#print axioms MRField.fieldOf_finite
#print axioms MRField.fieldOf_bot

import Bridge.CyclicFibres

/-!
# Recovering the unmarked field sample

The image of the conductor cutoff consists of all Galois subfields
with the prescribed group and conductor. We use the open kernel of
restriction to a finite extension to supply a continuous marking.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6600

namespace ECPoints.Conductor.Fields
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement Filter Topology
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (F : IntermediateField ℚ QB)

section
variable [NumberField F] [IsGalois ℚ F] (e : Gal(F/ℚ) ≃* G)

def marking : MarkedExt G := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  refine ⟨Marked.quotient e,?_,e.surjective.comp (restrictNormalHom_surjective_qb F)⟩
  apply continuous_of_continuousAt_one
  rw [continuousAt_def]
  intro N hN
  apply Filter.mem_of_superset
    (F.fixingSubgroup_isOpen.mem_nhds F.fixingSubgroup.one_mem)
  intro g hg
  rw [← Marked.kernel e] at hg
  show Marked.quotient e g ∈ N
  rw [MonoidHom.mem_ker.mp hg]
  rw [map_one] at hN
  exact mem_of_mem_nhds hN

theorem fixed_marking : fixedField (marking F e) = F := by
  change IntermediateField.fixedField (Marked.quotient e).ker = F
  rw [Marked.kernel,InfiniteGalois.fixedField_fixingSubgroup]

end

def hasGroup (G : Type) [CommGroup G] (F : IntermediateField ℚ QB) : Prop :=
  NumberField F ∧ IsGalois ℚ F ∧ Nonempty (Gal(F/ℚ) ≃* G)

theorem mem_sample (X : ℝ) :
    F ∈ sample G X ↔ hasGroup G F ∧ (kwConductor F : ℝ) ≤ X := by
  constructor
  · rintro ⟨φ,hφ,rfl⟩
    exact ⟨⟨inferInstance, isGalois_fixedField φ, ⟨galEquiv φ⟩⟩,hφ⟩
  · rintro ⟨⟨hF,hGal,⟨e⟩⟩,h⟩
    refine ⟨marking F e, ?_, fixed_marking F e⟩
    change (kwConductor _ : ℝ) ≤ X
    rwa [fixed_marking]

end ECPoints.Conductor.Fields

#print axioms ECPoints.Conductor.Fields.fixed_marking
#print axioms ECPoints.Conductor.Fields.mem_sample

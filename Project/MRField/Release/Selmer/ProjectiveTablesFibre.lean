import MRField.Release.Selmer.ProjectiveTablesReduction
import MRField.Release.Selmer.ContinuousFibreDiagram

/-!
# Ideal membership in the four terms of the continuous fibre

Only the actual positive modules are used for the positive components.
In particular there is no implicit saturation hypothesis on a local condition.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Selmer.ProjectiveTables
open ContinuousFibre Boundary

section Products
variable {E V W ι : Type*} [CommRing E] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] (I : Ideal E)

theorem prod_mem {X : Submodule E V} {Y : Submodule E W} (z : X.prod Y) :
    z ∈ I • (⊤ : Submodule E (X.prod Y)) ↔
      (⟨z.val.1,z.property.1⟩ : X) ∈ I • (⊤ : Submodule E X) ∧
      (⟨z.val.2,z.property.2⟩ : Y) ∈ I • (⊤ : Submodule E Y) := by
  rw [equiv_mem I (prodIso X Y)]
  constructor
  · intro h
    exact ⟨map_mem I (LinearMap.fst E X Y) h, map_mem I (LinearMap.snd E X Y) h⟩
  · rintro ⟨h,k⟩
    have a := map_mem I (LinearMap.inl E X Y) h
    have b := map_mem I (LinearMap.inr E X Y) k
    have e : (prodIso X Y).symm z =
        LinearMap.inl E X Y ⟨z.val.1,z.property.1⟩ +
        LinearMap.inr E X Y ⟨z.val.2,z.property.2⟩ := by
      apply Prod.ext
      · exact (add_zero _).symm
      · exact (zero_add _).symm
    rw [e]
    exact Submodule.add_mem _ a b

theorem top_mem (x : (⊤ : Submodule E V)) :
    x ∈ I • (⊤ : Submodule E (⊤ : Submodule E V)) ↔ x.val ∈ I • (⊤ : Submodule E V) :=
  equiv_mem I Submodule.topEquiv.symm x

variable [Finite E] {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module E (U i)]

theorem fun_mem (x : ∀ i, U i) :
    x ∈ I • (⊤ : Submodule E (∀ i, U i)) ↔ ∀ i, x i ∈ I • (⊤ : Submodule E (U i)) := by
  constructor
  · intro h i
    exact map_mem I (LinearMap.proj i) h
  · intro h
    letI := Fintype.ofFinite ↥I
    choose u hu using fun i => ideal_expansion I (h i)
    have e : ∑ r : I, r.val • (fun i => u i r) = x := by
      funext i
      rw [Finset.sum_apply]
      exact hu i
    rw [← e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul i.property Submodule.mem_top

theorem pi_mem {X : ∀ i, Submodule E (U i)} (x : Submodule.pi Set.univ X) :
    x ∈ I • (⊤ : Submodule E (Submodule.pi Set.univ X)) ↔
      ∀ i, (⟨x.val i,x.property i (Set.mem_univ _)⟩ : X i) ∈ I • (⊤ : Submodule E (X i)) := by
  rw [equiv_mem I (piIso X), fun_mem I]
  rfl

end Products

variable {E V G S : Type*} [CommRing E] [AddCommGroup V] [Module E V] [Group G]
  {A : Sites G S} {N : G → Filter G} {L : G →* Module.End E V}
  {O : ∀ v, A.D v → Filter (A.D v)}
  (I : Ideal E) [Finite E] {F : Diagram A L N O}

theorem y_mem (z : F.Y) :
    z ∈ I • (⊤ : Submodule E F.Y) ↔
      (∀ g h, z.val.1 g h ∈ I • (⊤ : Submodule E V)) ∧
      (∀ v, (⟨z.val.2.1 v,((F.mem_Y _).mp z.property).2.1 v⟩ : (F.pos v).u2) ∈
        I • (⊤ : Submodule E (F.pos v).u2)) ∧
      (∀ v g, z.val.2.2 v g ∈ I • (⊤ : Submodule E V)) := by
  simp only [Diagram.Y, prod_mem, pi_mem, c2_mem, c1_mem]

theorem z_mem (z : F.Z) :
    z ∈ I • (⊤ : Submodule E F.Z) ↔
      (∀ g h l, z.val.1 g h l ∈ I • (⊤ : Submodule E V)) ∧
      (∀ v, (⟨z.val.2.1 v,((F.mem_Z _).mp z.property).2.1 v⟩ : (F.pos v).u3) ∈
        I • (⊤ : Submodule E (F.pos v).u3)) ∧
      (∀ v g h, z.val.2.2 v g h ∈ I • (⊤ : Submodule E V)) := by
  simp only [Diagram.Z, prod_mem, pi_mem, c3_mem, c2_mem]

theorem x_mem (x : F.X) :
    x ∈ I • (⊤ : Submodule E F.X) ↔
      (∀ g, x.val.1 g ∈ I • (⊤ : Submodule E V)) ∧
      (∀ v, (⟨x.val.2.1 v,((F.mem_X _).mp x.property).2 v⟩ : (F.pos v).u1) ∈
        I • (⊤ : Submodule E (F.pos v).u1)) ∧
      (∀ v, x.val.2.2 v ∈ I • (⊤ : Submodule E V)) := by
  simp only [Diagram.X, prod_mem, pi_mem, c1_mem, top_mem, fun_mem]

theorem b_mem (x : F.B) :
    x ∈ I • (⊤ : Submodule E F.B) ↔
      x.val.1 ∈ I • (⊤ : Submodule E V) ∧
      (∀ v, (⟨x.val.2 v,(F.mem_B _).mp x.property v⟩ : (F.pos v).u0) ∈
        I • (⊤ : Submodule E (F.pos v).u0)) := by
  simp only [Diagram.B, prod_mem, pi_mem, top_mem]

end Selmer.ProjectiveTables

#print axioms Selmer.ProjectiveTables.b_mem
#print axioms Selmer.ProjectiveTables.x_mem
#print axioms Selmer.ProjectiveTables.y_mem
#print axioms Selmer.ProjectiveTables.z_mem

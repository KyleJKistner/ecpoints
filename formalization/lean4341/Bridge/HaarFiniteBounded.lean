import Bridge.HaarFiniteTameRead
/-!
# Bounded characters and the lower marked comparison

No generating hypothesis is needed to bound an arbitrary character.
A tuple hitting all elements gives a surjection with a positive modulus.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8200

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {X : ℝ}

def Admits (f : GQ →* G) (m : ℕ) : Prop :=
  0 < m ∧ (cyclotomicSubfield m).fixingSubgroup ≤ f.ker

def Bounded (f : GQ →* G) (X : ℝ) : Prop :=
  IsLocallyConstant f ∧ ∃ m, Admits f m ∧ (m : ℝ) ≤ X

abbrev Characters (G : Type) [CommGroup G] (X : ℝ) :=
  {f : GQ →* G // Bounded f X}

omit [Fintype G] in
theorem admits_field {f : GQ →* G} {m : ℕ} (h : Admits f m) :
    IntermediateField.fixedField f.ker ≤ cyclotomicSubfield m :=
  (IntermediateField.fixedField_antitone h.2).trans_eq
    (InfiniteGalois.fixedField_fixingSubgroup _)

theorem marked_lc (φ : MarkedExt G) : IsLocallyConstant φ.val := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr φ.property.1

theorem marked_bounded (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (φ : ↥(MarkedSpace G X)) : Bounded φ.val.val X := by
  obtain ⟨m,hm,hk⟩ := Patching.marked_kw p hp hG φ.val
  have h : 0 < kwConductor (fixedField φ.val) ∧
      fixedField φ.val ≤ cyclotomicSubfield (kwConductor (fixedField φ.val)) :=
    Nat.sInf_mem (s := {d : ℕ | 0 < d ∧ fixedField φ.val ≤ cyclotomicSubfield d})
      ⟨m,hm,hk⟩
  refine ⟨marked_lc φ.val,_,⟨h.1,?_⟩,φ.property⟩
  rw [← fixingSubgroup_fixedField_eq_ker φ.val]
  exact IntermediateField.fixingSubgroup_antitone h.2

def removeMark (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) :
    ↥(MarkedSpace G X) ↪ Characters G X where
  toFun φ := ⟨φ.val.val,marked_bounded p hp hG φ⟩
  inj' := by
    intro a b he
    exact Subtype.ext (Subtype.ext (congrArg (fun f : Characters G X => f.val) he))

variable (x : Sample G S X)

theorem sample_pos : 0 < x.1.val :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp x.1.property).1).1

theorem sample_le : (x.1.val : ℝ) ≤ X :=
  (Nat.le_floor_iff' (sample_pos x).ne').mp
    (Finset.mem_Icc.mp (Finset.mem_filter.mp x.1.property).1).2

theorem assemble_bounded : Bounded (assemble x) X :=
  ⟨assemble_lc x,x.1.val,⟨sample_pos x,assemble_kernel x⟩,sample_le x⟩

def mark (hx : Full x) : MarkedExt G := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact ⟨assemble x,(IsLocallyConstant.iff_continuous _).mp (assemble_lc x),
    full_surjective hx (assemble x) (fun q =>
      ⟨loc (prime q) (lift (prime q)), assemble_read x q⟩)⟩

theorem mark_mem (hx : Full x) : mark x hx ∈ MarkedSpace G X := by
  have h : kwConductor (fixedField (mark x hx)) ≤ x.1.val :=
    Nat.sInf_le ⟨sample_pos x,admits_field (f := assemble x)
      ⟨sample_pos x,assemble_kernel x⟩⟩
  exact le_trans (Nat.cast_le.mpr h) (sample_le x)

def fullEmbedding (G : Type) [CommGroup G] [Fintype G] (S : PrimeSet) (X : ℝ) :
    {x : Sample G S X // Full x} ↪ ↥(MarkedSpace G X) where
  toFun x := ⟨mark x.val x.property,mark_mem x.val x.property⟩
  inj' := by
    intro a b h
    have he : assemble a.val = assemble b.val :=
      congrArg (fun φ : ↥(MarkedSpace G X) => φ.val.val) h
    exact Subtype.ext (assemble_ext a.val (fun r => congrArg (fun f => read f r) he))

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_bounded
#print axioms ECPoints.Conductor.HaarFinite.Tame.fullEmbedding

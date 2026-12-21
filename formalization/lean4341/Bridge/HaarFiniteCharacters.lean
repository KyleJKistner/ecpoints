import Bridge.HaarFiniteAllCoordinates
/-!
# The exact size of the character space

Relate the bounded-character model to the field-theoretic conductor.
Surjectivity cuts out precisely the marked extensions in this sample.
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

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}

omit [Fintype G] in
theorem fixing_ker {f : GQ →* G} (lc : IsLocallyConstant f) :
    (IntermediateField.fixedField f.ker).fixingSubgroup = f.ker := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hopen : IsOpen (f.ker : Set GQ) :=
    (isOpen_discrete ({1} : Set G)).preimage ((IsLocallyConstant.iff_continuous _).mp lc)
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨f.ker,f.ker.isClosed_of_isOpen hopen⟩

omit [Fintype G] in
theorem admits_iff_field {f : GQ →* G} (lc : IsLocallyConstant f) {m : ℕ} :
    Admits f m ↔ 0 < m ∧ IntermediateField.fixedField f.ker ≤ cyclotomicSubfield m := by
  refine ⟨fun h => ⟨h.1,admits_field h⟩,fun h => ⟨h.1,?_⟩⟩
  exact (IntermediateField.fixingSubgroup_antitone h.2).trans_eq (fixing_ker lc)

variable {p : Nat.Primes} {n : ℕ}

theorem exact_conductor (w : Choices p n G) (x : Sample G {p} X) :
    kwConductor (IntermediateField.fixedField (combine w x).ker) = cost w * x.1.val := by
  let F := IntermediateField.fixedField (combine w x).ker
  let R := {m : ℕ | 0 < m ∧ F ≤ cyclotomicSubfield m}
  have ht : cost w * x.1.val ∈ R :=
    (admits_iff_field (combine_lc w x)).mp
      ((combine_admits w x (Nat.mul_pos (cost_pos w) (sample_pos x))).mpr (dvd_refl _))
  have h := (admits_iff_field (combine_lc w x)).mpr (Nat.sInf_mem (s := R) ⟨_,ht⟩)
  exact le_antisymm (Nat.sInf_le ht)
    (Nat.le_of_dvd h.1 ((combine_admits w x h.1).mp h))

def level (p : Nat.Primes) (hG : IsPGroup p.val G) : ℕ := hG.exists_card_eq.choose + 1

theorem uniform_exp (p : Nat.Primes) (hG : IsPGroup p.val G) (g : G) :
    g ^ (p.val ^ level p hG) = 1 := by
  rw [level,pow_succ,← hG.exists_card_eq.choose_spec,pow_mul,pow_card_eq_one',one_pow]

variable (p) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

def allEquiv (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (X : ℝ) :
    Coordinates p (level p hG) G X ≃ Characters G X :=
  coordinateEquiv hp hG (Nat.succ_pos _) (uniform_exp p hG) X

include hp hG in
theorem finite_characters (X : ℝ) : Finite (Characters G X) :=
  Finite.of_equiv _ (allEquiv p hp hG X)

include hp in
theorem all_card (X : ℝ) :
    (Nat.card (Characters G X) : ℝ) =
      ∑ w : Choices p (level p hG) G, D_sum G {p} (X / (cost w : ℝ)) := by
  rw [← Nat.card_congr (allEquiv p hp hG X), Nat.card_eq_fintype_card,
    Fintype.card_sigma,Nat.cast_sum]
  exact Finset.sum_congr rfl (fun _ _ => sample_card G {p} _)

def onto (f : Characters G X) : Prop := Surjective f.val

def markOnto (f : {f : Characters G X // onto f}) : MarkedExt G := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  exact ⟨f.val.val,(IsLocallyConstant.iff_continuous _).mp f.val.property.1,f.property⟩

theorem markOnto_mem (f : {f : Characters G X // onto f}) :
    markOnto f ∈ MarkedSpace G X := by
  obtain ⟨m,hm,hx⟩ := f.val.property.2
  have h : kwConductor (fixedField (markOnto f)) ≤ m :=
    Nat.sInf_le ((admits_iff_field f.val.property.1).mp hm)
  exact (Nat.cast_le.mpr h).trans hx

def markedEquiv (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) (X : ℝ) :
    ↥(MarkedSpace G X) ≃ {f : Characters G X // onto f} where
  toFun φ := ⟨removeMark p hp hG φ,φ.val.property.2⟩
  invFun f := ⟨markOnto f,markOnto_mem f⟩
  left_inv _ := rfl
  right_inv _ := rfl

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.exact_conductor
#print axioms ECPoints.Conductor.HaarFinite.Tame.all_card
#print axioms ECPoints.Conductor.HaarFinite.Tame.markedEquiv

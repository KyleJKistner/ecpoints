import Bridge.ConductorSpace

/-!
# The markings above each abelian field

Every field in the image has one marking for each automorphism of
the target. Any statistic of the top field alone has the same
average with or without markings.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 6600

namespace ECPoints.Conductor.Fields
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]

def remark (φ : MarkedExt G) (e : G ≃* G) : MarkedExt G :=
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  ⟨e.toMonoidHom.comp φ.val, (continuous_of_discreteTopology (f := (e : G → G))).comp
    φ.property.1, e.surjective.comp φ.property.2⟩

theorem fixed_remark (φ : MarkedExt G) (e : G ≃* G) :
    fixedField (remark φ e) = fixedField φ := by
  unfold fixedField
  congr 1
  ext g
  simp [remark,MonoidHom.mem_ker]

theorem remark_injective (φ : MarkedExt G) : Function.Injective (remark φ) := by
  intro e e' h
  ext y
  obtain ⟨g,rfl⟩ := φ.property.2 y
  exact congrArg (fun ψ : MarkedExt G => ψ.val g) h

theorem remark_exists (φ ψ : MarkedExt G) (h : fixedField φ = fixedField ψ) :
    ∃ e, remark φ e = ψ := by
  have ker : φ.val.ker = ψ.val.ker := by
    rw [← fixingSubgroup_fixedField_eq_ker,← fixingSubgroup_fixedField_eq_ker,h]
  let a := QuotientGroup.quotientKerEquivOfSurjective φ.val φ.property.2
  let b := QuotientGroup.quotientKerEquivOfSurjective ψ.val ψ.property.2
  refine ⟨a.symm.trans ((QuotientGroup.quotientMulEquivOfEq ker).trans b), ?_⟩
  refine Subtype.ext (MonoidHom.ext fun g => ?_)
  have ha : a.symm (φ.val g) = QuotientGroup.mk g :=
    a.symm_apply_apply (QuotientGroup.mk g)
  change b (QuotientGroup.quotientMulEquivOfEq ker (a.symm (φ.val g))) = ψ.val g
  rw [ha]
  rfl

def sample (G : Type) [CommGroup G] [Fintype G] (X : ℝ) : Set (IntermediateField ℚ QB) :=
  fixedField '' MarkedSpace G X

variable {X : ℝ}

def rep (F : sample G X) : ↥(MarkedSpace G X) :=
  ⟨F.property.choose,F.property.choose_spec.1⟩

theorem fixed_rep (F : sample G X) : fixedField (rep F).1 = F.1 :=
  F.property.choose_spec.2

def expand (x : ↥(sample G X) × (G ≃* G)) : ↥(MarkedSpace G X) :=
  ⟨remark (rep x.1).1 x.2, by
    show (kwConductor _ : ℝ) ≤ X
    rw [fixed_remark]
    exact (rep x.1).property⟩

theorem fixed_expand (x : ↥(sample G X) × (G ≃* G)) :
    fixedField (expand x).1 = x.1.val :=
  (fixed_remark _ _).trans (fixed_rep x.1)

theorem expand_bijective :
    Function.Bijective (expand (G := G) (X := X)) := by
  constructor
  · rintro ⟨F,e⟩ ⟨L,d⟩ h
    have he : F = L := Subtype.ext <| (fixed_expand (F,e)).symm.trans <|
      (congrArg (fun x : ↥(MarkedSpace G X) => fixedField x.1) h).trans (fixed_expand (L,d))
    subst L
    have h' : e = d := remark_injective (rep F).1 (congrArg Subtype.val h)
    rw [h']
  · intro ψ
    let F : sample G X := ⟨fixedField ψ.1, ψ.1, ψ.property, rfl⟩
    obtain ⟨e,he⟩ := remark_exists (rep F).1 ψ.1 (fixed_rep F)
    exact ⟨(F,e), Subtype.ext he⟩

def productEquiv : (↥(sample G X) × (G ≃* G)) ≃ ↥(MarkedSpace G X) :=
  Equiv.ofBijective _ expand_bijective

theorem mark_count (G : Type) [CommGroup G] [Fintype G] (X : ℝ) :
    Nat.card (MarkedSpace G X) = Nat.card (sample G X) * Nat.card (G ≃* G) := by
  rw [← Nat.card_congr (productEquiv (G := G) (X := X)), Nat.card_prod]

theorem expect (h : (MarkedSpace G X).Finite) (f : IntermediateField ℚ QB → ℝ) :
    uniformExpect (MarkedSpace G X) (f ∘ fixedField) = uniformExpect (sample G X) f := by
  let := h.fintype
  let : Fintype (sample G X) := (h.image fixedField).fintype
  have hf : Finite (G ≃* G) :=
    Finite.of_injective (fun e : G ≃* G => (e : G → G)) (fun _ _ h => MulEquiv.ext (congrFun h))
  let := Fintype.ofFinite (G ≃* G)
  have hn : (Fintype.card (G ≃* G) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨MulEquiv.refl G⟩).ne'
  have hs : (∑ x : ↥(MarkedSpace G X), f (fixedField x.1)) =
      ∑ x : ↥(sample G X) × (G ≃* G), f x.1.val := by
    symm
    refine Fintype.sum_equiv (productEquiv (G := G) (X := X)) _ _ ?_
    intro x
    exact congrArg f (fixed_expand x).symm
  rw [uniformExpect,uniformExpect,tsum_fintype,tsum_fintype,mark_count]
  simp only [Function.comp_apply,hs,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Nat.cast_mul,Nat.card_eq_fintype_card]
  rw [mul_comm (Fintype.card (G ≃* G) : ℝ),mul_div_mul_right _ _ hn]

end ECPoints.Conductor.Fields

#print axioms ECPoints.Conductor.Fields.mark_count
#print axioms ECPoints.Conductor.Fields.expect

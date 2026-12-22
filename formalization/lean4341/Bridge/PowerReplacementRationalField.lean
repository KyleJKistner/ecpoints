import Bridge.PowerReplacementRational
import Bridge.PowerReplacementSparseIdeals
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# The field attached to a subgroup of the absolute test group

The field is viewed inside the same fixed algebraic closure of ℚ as M.
It need not be normal. Restricting embeddings of M gives a transitive
parametrization by Gal(M/ℚ), with each fibre of size |H|.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open IntermediateField
variable (M : IntermediateField ℚ QB) [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) (q : Nat.Primes)

/-- The field M^H realized in the original ambient algebraic closure. -/
def fixed : IntermediateField ℚ QB := (fixedField H).map M.val

omit [NumberField M] [IsGalois ℚ M] in
theorem fixed_le : fixed M H ≤ M := by
  rintro x ⟨a,_,rfl⟩
  exact a.property

def fromFixed : fixedField H ≃ₐ[ℚ] fixed M H := (fixedField H).equivMap M.val

def intoFixed : fixed M H →ₐ[ℚ] M :=
  (fixedField H).val.comp (fromFixed M H).symm.toAlgHom

omit [IsGalois ℚ M] in
theorem fixed_number : NumberField (fixed M H) := by
  let _ : FiniteDimensional ℚ (fixed M H) := (fromFixed M H).toLinearEquiv.finiteDimensional
  exact NumberField.of_module_finite ℚ _

omit [IsGalois ℚ M] in
theorem fixed_degree : finrank ℚ (fixed M H) * Nat.card H = finrank ℚ M := by
  rw [← (fromFixed M H).toLinearEquiv.finrank_eq,← finrank_fixedField_eq_card]
  exact Module.finrank_mul_finrank ℚ (fixedField H) M

omit [IsGalois ℚ M] in
theorem fixed_mem (g : Gal(M/ℚ)) :
    g ∈ H ↔ ∀ x : fixed M H, g (intoFixed M H x) = intoFixed M H x := by
  have e : g ∈ H ↔ ∀ x : fixedField H, g x = x := by
    conv_lhs => rw [← fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h x => h x.val x.property,fun h x hx => h ⟨x,hx⟩⟩
  rw [e]
  refine ⟨fun h x => h ((fromFixed M H).symm x),fun h x => ?_⟩
  have hx := h (fromFixed M H x)
  simp only [intoFixed,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply] at hx
  exact hx

def represented (g : Gal(M/ℚ)) : fixed M H →+* QL q :=
  (via q).comp <| M.val.toRingHom.comp <|
    g.toRingEquiv.toRingHom.comp (intoFixed M H).toRingHom

omit [NumberField M] [IsGalois ℚ M] in
theorem repr_val (g : Gal(M/ℚ)) (x : fixed M H) :
    represented M H q g x = via q (M.val (g (intoFixed M H x))) := rfl

omit [IsGalois ℚ M] in
theorem repr_eq (a b : Gal(M/ℚ)) :
    represented M H q a = represented M H q b ↔ a⁻¹ * b ∈ H := by
  rw [fixed_mem]
  constructor
  · intro e x
    have he : a (intoFixed M H x) = b (intoFixed M H x) :=
      M.val.injective ((via q).injective (DFunLike.congr_fun e x))
    rw [AlgEquiv.mul_apply,← he]
    exact a.symm_apply_apply _
  · intro h
    apply RingHom.ext
    intro x
    rw [repr_val,repr_val]
    have he := congrArg a (h x)
    rw [← AlgEquiv.mul_apply,← mul_assoc,mul_inv_cancel,one_mul] at he
    rw [he]

omit [NumberField M] in
theorem repr_surjective : Function.Surjective (represented M H q) := by
  intro y
  let f := y.toRatAlgHom.comp (fromFixed M H).toAlgHom
  obtain ⟨b,hb⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := M) f
  let a := ((via q).comp M.val.toRingHom).toAlgebra
  let tower : IsScalarTower ℚ M (QL q) := IsScalarTower.of_algebraMap_eq
    fun x => (((via q).comp M.val.toRingHom).toRatAlgHom.commutes x).symm
  obtain ⟨σ,rfl⟩ := (@Normal.algHomEquivAut ℚ _ (QL q) _ _ M _ _ a tower _).symm.surjective b
  refine ⟨σ,RingHom.ext fun x => ?_⟩
  have he := DFunLike.congr_fun hb ((fromFixed M H).symm x)
  change represented M H q σ x = y ((fromFixed M H) ((fromFixed M H).symm x)) at he
  rwa [AlgEquiv.apply_symm_apply] at he

theorem repr_count (Q : (fixed M H →+* QL q) → Prop) :
    Nat.card {g // Q (represented M H q g)} =
      Nat.card {v // Q v} * Nat.card H := by
  choose a ha using repr_surjective M H q
  have ev (v : {v // Q v}) (h : H) :
      represented M H q (a v.val * h.val) = v.val := by
    refine Eq.trans ?_ (ha v.val)
    symm
    exact (repr_eq M H q _ _).mpr (by rw [inv_mul_cancel_left]; exact h.property)
  let f : {v // Q v} × H → {g // Q (represented M H q g)} :=
    fun z => ⟨a z.1.val * z.2.val,by rw [ev]; exact z.1.property⟩
  rw [← Nat.card_prod]
  symm
  apply Nat.card_congr (Equiv.ofBijective f ?_)
  constructor
  · rintro ⟨v,h⟩ ⟨w,k⟩ e
    have he : a v.val * h.val = a w.val * k.val := congrArg Subtype.val e
    have eq : v = w := Subtype.ext ((ev v h).symm.trans
      ((congrArg (represented M H q) he).trans (ev w k)))
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  · rintro ⟨g,hg⟩
    let v : {v // Q v} := ⟨represented M H q g,hg⟩
    have e : (a v.val)⁻¹ * g ∈ H := (repr_eq M H q _ _).mp (ha v.val)
    exact ⟨(v,⟨_,e⟩),Subtype.ext (mul_inv_cancel_left _ _)⟩

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.fixed_number
#print axioms ECPoints.Exclusion.PrimeIdeals.fixed_degree
#print axioms ECPoints.Exclusion.PrimeIdeals.fixed_mem
#print axioms ECPoints.Exclusion.PrimeIdeals.repr_eq
#print axioms ECPoints.Exclusion.PrimeIdeals.repr_surjective
#print axioms ECPoints.Exclusion.PrimeIdeals.repr_count

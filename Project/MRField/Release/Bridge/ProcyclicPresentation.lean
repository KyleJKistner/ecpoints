import MRField.Release.Bridge.ProcyclicClearing

/-!
# Finite presentation of the S-class defect

For J the finite set of extra places in a clearing support T, there
is an exact sequence
    T-units → (J → 𝔽_p) → ClassMod p S → 0.
The same J and the same first map also compute the difference between
the two spaces of global one-cocycles when the Tate action is trivial.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.Idele
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) {t : Set Nat.Primes} (ht : t.Finite)

local notation "k" => ZMod p
local notation "J" => Extra S t

variable (p) in
/-- The rank of the usual S-class quotient modulo p. -/
def classRank : ℕ := Module.finrank k (ClassMod p S)

variable (p t) in
/-- T-unit relations on the added places. -/
def unitRelations : Submodule k (J → k) where
  carrier := {d | ∃ u : SUnits K t, ∀ v : J, d v = (valuation v.val u.val : k)}
  zero_mem' := ⟨1,fun v => by rw [Subgroup.coe_one,valuation_one,Int.cast_zero]; rfl⟩
  add_mem' := by
    rintro D E ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun v => by
      rw [Pi.add_apply,ha v,hb v,Subgroup.coe_mul,valuation_mul,Int.cast_add]⟩
  smul_mem' := by
    rintro c D ⟨a,ha⟩
    exact ⟨a^c.val,fun v => by
      rw [Pi.smul_apply,smul_eq_mul,ha v,Subgroup.coe_pow,valuation_pow,Int.cast_mul,
        Int.cast_natCast,ZMod.natCast_zmod_val]⟩

variable (p) in
/-- Extend by zero outside the added places. -/
def extend : (J → k) →ₗ[k] (FinPlace K →₀ k) where
  toFun d := Finsupp.ofSupportFinite (fun v => if h : v ∈ J then d ⟨v,h⟩ else 0)
    ((extra_finite S ht).subset fun _ h => by
      by_contra he; exact h (dite_eq_right he))
  map_add' := by
    intro a b
    ext v
    simp only [Finsupp.add_apply,Finsupp.ofSupportFinite_coe]
    split <;> simp
  map_smul' := by
    intro c a
    ext v
    simp only [Finsupp.smul_apply,Finsupp.ofSupportFinite_coe,RingHom.id_apply]
    split <;> simp

theorem extend_in (d : J → k) (v : J) : extend p S ht d v.val = d v :=
  dite_eq_left v.property

theorem extend_off (d : J → k) (v : FinPlace K) (h : v ∉ J) :
    extend p S ht d v = 0 := dite_eq_right h

variable (p) in
def presentation : (J → k) →ₗ[k] ClassMod p S := (relations p S).mkQ.comp (extend p S ht)

variable (hST : S ⊆ Detection.support K t) (hc : Clears K t)
include hST hc

variable (p) in
theorem presentation_ker :
    (presentation p S ht).ker = unitRelations p S t := by
  ext d
  rw [LinearMap.mem_ker,presentation,LinearMap.comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  change Principal S (extend p S ht d) ↔
    ∃ u : SUnits K t, ∀ v : J, d v = (valuation v.val u.val : k)
  constructor
  · rintro ⟨a,ha⟩
    have off (v : FinPlace K) (h : v ∉ Detection.support K t) :
        (valuation v a : k) = 0 := by
      rw [← ha v (fun hv => h (hST hv)),extend_off S ht d v (fun hv => h hv.1)]
    obtain ⟨u,hu⟩ := clear_relation hc a off
    refine ⟨u,fun v => ?_⟩
    rw [hu,← ha v.val v.property.2,extend_in]
  · rintro ⟨u,hu⟩
    refine ⟨u.val, fun v hv => ?_⟩
    by_cases e : v ∈ Detection.support K t
    · let j : J := ⟨v,e,hv⟩
      exact (extend_in S ht d j).trans (hu j)
    · rw [extend_off S ht d v (fun h => e h.1),unit_off u v e,Int.cast_zero]

omit hST in
variable (p) in
theorem presentation_surjective :
    Function.Surjective (presentation p S ht) := by
  intro x
  obtain ⟨D,rfl⟩ := (relations p S).mkQ_surjective x
  let f (v : FinPlace K) : ℤ := (D v).val
  have fin : {v | f v ≠ 0}.Finite := D.hasFiniteSupport.subset fun v hv e =>
    hv (by simp [f,e])
  obtain ⟨a,ha⟩ := realize_off hc f fin
  let d : J → k := fun v => D v.val - (valuation v.val a : k)
  refine ⟨d,Eq.symm ?_⟩
  rw [presentation,LinearMap.comp_apply,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨a,fun v hv => ?_⟩
  rw [Finsupp.sub_apply]
  by_cases e : v ∈ Detection.support K t
  · let j : J := ⟨v,e,hv⟩
    change D j.val - extend p S ht d j.val = _
    rw [extend_in]
    exact sub_sub_cancel _ _
  · rw [extend_off S ht d v (fun h => e h.1),sub_zero,ha v e]
    exact (Int.cast_natCast (D v).val).trans (ZMod.natCast_zmod_val _) |>.symm

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.presentation_ker
#print axioms ECPoints.Global.Procyclic.Defect.presentation_surjective

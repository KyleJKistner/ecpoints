import MRField.Release.Bridge.ProcyclicDefectKernel

/-!
# The S-divisor class group modulo p as the kernel of inflation

Use the usual presentation by finite divisors modulo principal
divisors, p-multiples and the places in S. In this presentation the
coefficient ring already imposes the p-multiple relation. The quotient
is independent of any later auxiliary support or clearing hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith
open Selmer.ScalarRealization Cyclic
open scoped Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

local notation "k" => ZMod p

theorem valuation_mul (v : FinPlace K) (a b : Kˣ) :
    valuation v (a*b) = valuation v a + valuation v b := by
  rw [valuation,map_mul,v.ord_mul]; rfl

theorem valuation_one (v : FinPlace K) : valuation v 1 = 0 := by
  rw [valuation,map_one,v.ord_one]

variable (p) in
/-- Principal divisors and all divisors supported in S. -/
def relations : Submodule k (FinPlace K →₀ k) where
  carrier := {D | Principal S D}
  zero_mem' := ⟨1,fun v _ => by rw [valuation_one,Int.cast_zero]; rfl⟩
  add_mem' := by
    rintro D E ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b,fun v hv => by
      rw [Finsupp.add_apply,ha v hv,hb v hv,valuation_mul,Int.cast_add]⟩
  smul_mem' := by
    rintro c D ⟨a,ha⟩
    exact ⟨a^c.val,fun v hv => by
      rw [Finsupp.smul_apply,smul_eq_mul,ha v hv,valuation_pow,Int.cast_mul,
        Int.cast_natCast,ZMod.natCast_zmod_val]⟩

variable (p) in
/-- The S-class group modulo p in its divisor presentation. -/
abbrev ClassMod := (FinPlace K →₀ k) ⧸ relations p S

theorem Models.unique {x y : (quotientConditions S away).H2}
    {D : FinPlace K → k} (a : Models S away x D) (b : Models S away y D) : x = y := by
  apply (a.eq_iff b).mpr
  exact ⟨1,fun v _ => by rw [Pi.sub_apply,sub_self,valuation_one,Int.cast_zero]⟩

private def classOf (D : FinPlace K →₀ k) : (quotientConditions S away).H2 :=
  (transgress S away D D.hasFiniteSupport).choose

private theorem classOf_models (D : FinPlace K →₀ k) :
    Models S away (classOf S away D) D :=
  (transgress S away D D.hasFiniteSupport).choose_spec

private theorem classOf_add (D E : FinPlace K →₀ k) :
    classOf S away (D+E) = classOf S away D + classOf S away E := by
  apply sub_eq_iff_eq_add.mp
  have a := (classOf_models S away (D+E)).sub (classOf_models S away E)
  rw [Finsupp.coe_add,add_sub_cancel_right] at a
  exact Models.unique S away a (classOf_models S away D)

/-- Transgression from finite divisors. -/
def classMap : (FinPlace K →₀ k) →ₗ[k] (quotientConditions S away).H2 :=
  (AddMonoidHom.mk' (classOf S away) (classOf_add S away)).toZModLinearMap p

theorem classMap_models (D : FinPlace K →₀ k) :
    Models S away (classMap S away D) D :=
  classOf_models S away D

theorem classMap_ker : (classMap S away).ker = relations p S := by
  exact Submodule.ext fun D => (classMap_models S away D).zero_iff

theorem classMap_range : (classMap S away).range = (inflate S away).ker := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨D,rfl⟩
    exact (classMap_models S away D).inflate_zero
  intro hx
  obtain ⟨D,fin,h⟩ := kernel_model S away hx
  exact ⟨Finsupp.ofSupportFinite D fin,Models.unique S away (classMap_models S away _) h⟩

/-- This is a linear equivalence for all number fields and every
prime coefficient. Only the support condition over p is required. -/
def classEquiv : ClassMod p S ≃ₗ[k] (inflate S away).ker :=
  (Submodule.quotEquivOfEq _ _ (classMap_ker S away).symm).trans
    ((classMap S away).quotKerEquivRange.trans
      (LinearEquiv.ofEq _ _ (classMap_range S away)))

end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.classMap_ker
#print axioms ECPoints.Global.Procyclic.Defect.classMap_range
#print axioms ECPoints.Global.Procyclic.Defect.classEquiv

import MRField.Release.ScoutTorsion
import OAI.NumberTheory.ShaAV.Statement.H1
import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField

/-!
# The two absolute Galois groups in OAI

Choose an identification of algebraic closures. All statements about
points use the same embedding, and the comparison respects the Krull
topologies in both directions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
namespace MRScout.Fields
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Groups Filter
open scoped Topology
variable (K : IntermediateField ℚ ℂ) [NumberField K]

local instance alg : Algebra K qbar :=
  (IntermediateField.inclusion (nf_le_qbar K)).toAlgebra

def identification : AlgebraicClosure K ≃ₐ[K] qbar :=
  letI : IsAlgClosure K qbar :=
    ⟨inferInstance, ⟨fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top K⟩⟩
  IsAlgClosure.equiv K _ _

def inclusion : qbar →ₐ[K] ℂ where
  toRingHom := qbar.val.toRingHom
  commutes' _ := rfl

def embedding : AlgebraicClosure K →ₐ[K] ℂ :=
  (inclusion K).comp (identification K).toAlgHom

def fixedEquiv : GK K ≃* Gal(qbar/K) where
  toFun g := AlgEquiv.ofRingEquiv (f := g.val.toRingEquiv)
    (fun x => (mem_GK K).mp g.property _ x.property)
  invFun g := ⟨g.restrictScalars ℚ,(mem_GK K).mpr
    (fun x hx => g.commutes ⟨x,hx⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def transport : GK K ≃* SAV.GK K :=
  (fixedEquiv K).trans (identification K).symm.autCongr

theorem transport_apply (g : GK K) (x : AlgebraicClosure K) :
    identification K (transport K g x) = g.val (identification K x) :=
  (identification K).apply_symm_apply _

theorem continuous : Continuous (transport K) := by
  refine continuous_krull_iff.mpr (fun x _ g => ?_)
  have h := eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic
    (R := ℚ) (identification K x)) g.val
  filter_upwards [(continuous_subtype_val.tendsto g).eventually h] with u hu
  exact (identification K).injective (by rw [transport_apply,transport_apply]; exact hu)

def absolute : GK K ≃ₜ* SAV.GK K where
  toMulEquiv := transport K
  continuous_toFun := continuous K
  continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
    (f := (transport K).toEquiv) (continuous K)

variable {K} {σ : GalC}
def onComplex (h : Fixes σ K) : ℂ →ₐ[K] ℂ where
  toRingHom := σ.toRingHom
  commutes' := h

theorem square (h : Fixes σ K) :
    (embedding K).comp (SAV.galHom K (absolute K h.resGK)) =
      (onComplex h).comp (embedding K) := by
  ext x
  change (identification K (transport K h.resGK x) : ℂ) = σ (identification K x)
  rw [transport_apply,Fixes.resGK_val,galCRes_coe]

theorem point (A : SAV.AbVar K) (h : Fixes σ K) (x : A.Point (AlgebraicClosure K)) :
    A.map (embedding K) (A.act (absolute K h.resGK) x) =
      A.map (onComplex h) (A.map (embedding K) x) := by
  rw [SAV.AbVar.act, ← A.map_comp, square, A.map_comp]

open MRScout.Abelian
theorem faithful (A : SAV.AbVar K) : Function.Injective (A.map (embedding K)) := by
  intro x y e
  obtain ⟨u,rfl⟩ := (compare A (AlgebraicClosure K)).surjective x
  obtain ⟨v,rfl⟩ := (compare A (AlgebraicClosure K)).surjective y
  rw [← natural, ← natural] at e
  exact congrArg _ ((group A).map_field_injective _ _ ((compare A ℂ).injective e))

end MRScout.Fields
#print axioms MRScout.Fields.identification
#print axioms MRScout.Fields.absolute
#print axioms MRScout.Fields.square
#print axioms MRScout.Fields.point
#print axioms MRScout.Fields.faithful

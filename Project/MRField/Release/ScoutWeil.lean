import MRField.Release.ScoutAssembly
import MRField.Release.ScoutGalois

/-!
# Integral periods on the actual ShaAV torsion groups

The same Riemann form works at every positive modulus. The pairing
identity is the analytic Weil compatibility, now evaluated on the
geometric points used by the number-field formalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace MRScout.Periods
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Groups AGp
open MRScout.Abelian MRScout.Fields
attribute [local instance] MRScout.Analytic.exponential
variable {K : IntermediateField ℚ ℂ} [NumberField K] (A : SAV.AbVar K)
  {n : ℕ} (hn : 0 < n)
local notation "sK" => Sp.pt (algebraMap K ℂ)

def period (v : (group A).lattice sK) : A.Point (AlgebraicClosure K) :=
  (Division.lift_points A (embedding K) hn
    ((Division.complex_points A hn (compare A ℂ (divide n v))).mpr ⟨v,rfl⟩)).choose

theorem realization (v : (group A).lattice sK) :
    A.map (embedding K) (period A hn v) = compare A ℂ (divide n v) :=
  (Division.lift_points A (embedding K) hn
    ((Division.complex_points A hn (compare A ℂ (divide n v))).mpr ⟨v,rfl⟩)).choose_spec

def torsionMap : (group A).lattice sK →+ A.Point (AlgebraicClosure K) where
  toFun := period A hn
  map_zero' := by
    apply faithful A
    rw [realization,map_zero]
    exact ((compare A ℂ).toAddMonoidHom.comp (Division.point n)).map_zero
  map_add' v w := by
    apply faithful A
    rw [realization,map_add,realization,realization]
    exact ((compare A ℂ).toAddMonoidHom.comp (Division.point n)).map_add v w

theorem exact_left (v : (group A).lattice sK) :
    torsionMap A hn v = 0 ↔ ∃ w : (group A).lattice sK, v = n • w := by
  change period A hn v = 0 ↔ _
  rw [← (faithful A).eq_iff,realization,map_zero, ← (compare A ℂ).map_zero,
    (compare A ℂ).injective.eq_iff,Division.kernel hn]

theorem exact_right (x : A.Point (AlgebraicClosure K)) :
    n • x = 0 ↔ ∃ v : (group A).lattice sK, torsionMap A hn v = x := by
  rw [← (faithful A).eq_iff,map_zero,map_nsmul,Division.complex_points A hn]
  exact exists_congr fun v => by
    change _ ↔ period A hn v = x
    rw [← (faithful A).eq_iff,realization]

theorem transition {d : ℕ} (hd : 0 < d) (v : (group A).lattice sK) :
    d • torsionMap A (Nat.mul_pos hd hn) v = torsionMap A hn v := by
  apply faithful A
  change A.map _ (d • period A (Nat.mul_pos hd hn) v) = A.map _ (period A hn v)
  rw [map_nsmul,realization,realization,← map_nsmul,Division.transition hn hd]

theorem action (f : group A ⟶ group A) (v : (group A).lattice sK) :
    on_points A f (AlgebraicClosure K) (torsionMap A hn v) =
      torsionMap A hn (f.dZ sK v) := by
  apply faithful A
  change A.map _ (on_points _ _ _ (period A hn _)) = A.map _ (period A hn _)
  rw [← on_points_natural,realization,realization,← Division.functorial]
  simp only [on_points, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]

theorem galois {σ : GalC} (h : Fixes σ K) (v w : (group A).lattice sK) :
    A.act (absolute K h.resGK) (torsionMap A hn v) = torsionMap A hn w ↔
      (group A).map (onComplex h).toRingHom (base (onComplex h)) (divide n v) = divide n w := by
  change A.act _ (period A hn _) = period A hn _ ↔ _
  rw [← (faithful A).eq_iff, Fields.point A h, realization,realization,
      ← natural,(compare A ℂ).injective.eq_iff]

theorem weil :
    ∃ P : (group A).Riemann sK, P.ratForm.Nondegenerate ∧
      ∀ (σ : GalC) (h : Fixes σ K) (N : ℕ) (hN : 0 < N) (v w v' w' : (group A).lattice sK),
        A.act (absolute K h.resGK) (torsionMap A hN v) = torsionMap A hN v' →
        A.act (absolute K h.resGK) (torsionMap A hN w) = torsionMap A hN w' →
        σ (P.cyclo N v w) = P.cyclo N v' w' := by
  obtain ⟨P,hP,perfect⟩ := MRScout.Analytic.form A sK
  refine ⟨P,perfect,?_⟩
  intro σ h N hN v w v' w' ev ew
  exact hP σ (base (onComplex h)) N hN v w v' w'
    ((galois A hN h v v').mp ev) ((galois A hN h w w').mp ew)

end MRScout.Periods
#print axioms MRScout.Periods.torsionMap
#print axioms MRScout.Periods.exact_left
#print axioms MRScout.Periods.exact_right
#print axioms MRScout.Periods.transition
#print axioms MRScout.Periods.action
#print axioms MRScout.Periods.galois
#print axioms MRScout.Periods.weil

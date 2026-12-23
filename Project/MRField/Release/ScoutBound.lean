import MRField.Release.ScoutIndex

/-!
# The integral index on the original geometric points

One bound works over all extensions admitting a compatible complex embedding.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1580000
set_option maxRecDepth 5000
namespace MRScout.Bounds
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Analytic
open MRScout.Abelian
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
  {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
local notation "s" => Sp.pt (algebraMap k ℂ)

def Control (d : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [Algebra k K] [Algebra K ℂ] [IsScalarTower k K ℂ]
    (j : AlgebraicClosure K →ₐ[K] ℂ) {n : ℕ}, 0 < n →
    ∀ y : A.Point (AlgebraicClosure K), n • y = 0 →
      (∀ x, n • x = 0 → Local.weil A T j n x y = 1) → d • y = 0

variable {K : Type} [Field K] [Algebra k K] [Algebra K ℂ] [IsScalarTower k K ℂ]
    (j : AlgebraicClosure K →ₐ[K] ℂ)

theorem inject : Function.Injective (ThetaField.point j A) :=
  (compare A ℂ).symm.injective.comp (A.map_injective (j.restrictScalars k))

theorem coordinates {n : ℕ} (hn : 0 < n) (v : (group A).lattice s) :
    ∃ x, n • x = 0 ∧ ThetaField.point j A x = divide n v := by
  let : CharZero K := (algebraMap K ℂ).charZero
  obtain ⟨x,hx⟩ := Division.lift_points A (j.restrictScalars k) hn
    ((Division.complex_points A hn (compare A ℂ (divide n v))).mpr ⟨v,rfl⟩)
  have he : ThetaField.point j A x = divide n v := by
    change (compare A ℂ).symm (A.map _ x) = _
    rw [hx,AddEquiv.symm_apply_apply]
  exact ⟨x,inject A j (by rw [map_nsmul,he,Division.killed hn,map_zero]),he⟩

theorem uniform (h : T.Positive) : ∃ d : ℕ, 0 < d ∧ Control A T d := by
  obtain ⟨d,hd,hm⟩ := Index.bounded (T.riemann (abVar A) h) (abVar A)
  refine ⟨d,hd,?_⟩
  intro K _ _ _ _ e n hn y hy eq
  obtain ⟨w,hw⟩ := Division.torsion (abVar A).toGood hn (x := ThetaField.point e A y)
    (by rw [← map_nsmul,hy,map_zero])
  apply inject A e
  rw [map_nsmul,← hw,map_zero]
  apply hm n hn w
  intro v
  obtain ⟨x,hx,hv⟩ := coordinates A e hn v
  rw [← Local.formula A T e h hn x y v w hv hw.symm hx hy,eq x hx,Units.val_one,map_one]

end MRScout.Bounds
#print axioms MRScout.Bounds.uniform

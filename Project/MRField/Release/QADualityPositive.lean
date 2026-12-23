import MRField.Release.QADualityMatrix
import MRField.Release.QADualityRosati

/-!
# Positivity for the actual integral adjoints

An entrywise adjoint with transposed indices detects the image on
the product of the complex Lie spaces. This yields an integer
factorization in the geometric endomorphism algebra, which is valid
on the product of the geometric point groups as well.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5600
namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open MRScout MRScout.Abelian
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
local notation "s" => Sp.pt (algebraMap k ℂ)
local notation "V" => AGp.Lie (group A) s
local notation "B" => CategoryTheory.End (group A)
variable {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (hT : T.Positive)
local notation "P" => AGp.Theta.riemann T (abVar A) hT

/-- Extend the given integral relation in both arguments. -/
theorem PeriodAdjoint.real {f g : group A ⟶ group A} (h : PeriodAdjoint A T hT f g)
    (v w : V) : (P).form (f.d s v) w = (P).form v (g.d s w) := by
  have e (z : V) (hz : z ∈ (group A).lattice s) :
      (P).form (f.d s z) = ((P).form z).comp ((g.d s).restrictScalars ℝ) := by
    apply LinearMap.ext_on ((abVar A).span_lattice s)
    intro u hu
    have a := congrArg (fun n : ℤ => (n : ℝ)) (h ⟨z,hz⟩ ⟨u,hu⟩)
    rw [(P).intForm_cast,(P).intForm_cast,dZ_val,dZ_val] at a
    exact a
  have e' : ((P).form w).comp ((f.d s).restrictScalars ℝ) = (P).form (g.d s w) := by
    apply LinearMap.ext_on ((abVar A).span_lattice s)
    intro z hz
    change (P).form w (f.d s z) = (P).form (g.d s w) z
    rw [(P).skew w _,e z hz,(P).skew (g.d s w) z]
    rfl
  rw [(P).skew (f.d s v) w,(P).skew v (g.d s w),← e']
  rfl

def differential : B →+* AddMonoid.End V where
  toFun f := (AGp.Hom.d f s).toAddMonoidHom
  map_one' := by
    change (AGp.Hom.d (𝟙 (group A)) s).toAddMonoidHom = _
    rw [d_id];rfl
  map_zero' := by
    change (AGp.Hom.d (0 : group A ⟶ group A) s).toAddMonoidHom = _
    rw [d_zero];rfl
  map_mul' f g := by
    change (AGp.Hom.d (g ≫ f) s).toAddMonoidHom = _
    rw [d_comp];rfl
  map_add' f g := by
    change (AGp.Hom.d ((f : group A ⟶ group A) + g) s).toAddMonoidHom = _
    rw [d_add];rfl

theorem differential_faithful : Function.Injective (differential A) := by
  intro f g h
  exact (abVar A).hom_ext s (fun v _ => DFunLike.congr_fun h v)

theorem positive_real {I : Type} [Fintype I] [DecidableEq I]
    {F G : Matrix I I B} (adj : Copies.Adj (differential A) (P).form F G) :
    Aniso.Detects F G := by
  let J : AddMonoid.End V := ⟨⟨fun v => Complex.I • v,smul_zero _⟩,smul_add _⟩
  exact Copies.detects (differential A) (P).form J (differential_faithful A) (P).pos
    (fun f v => map_smul (AGp.Hom.d f s) Complex.I v) (P).skew F G
    adj

open Polynomial in
private theorem get_factor {R : Type*} [Ring R] [Module.Finite ℤ R]
    {F G : R} (h : Aniso.Detects F G) :
    ∃ (m : ℤ) (W : R), m ≠ 0 ∧ m • F = W * (G * F) := by
  obtain ⟨m,q,hm,e⟩ := Aniso.factor (h)
  have hc : Commute (G * F) (aeval (G * F) q) := by
      have h := (Commute.all X q).map (aeval (G * F))
      rwa [aeval_X] at h
  refine ⟨m,F * aeval (G*F) q,hm,?_⟩
  exact e.trans ((mul_assoc _ _ _).trans ((congrArg (F * ·) hc.eq).trans (mul_assoc _ _ _).symm))

theorem factor_real {I : Type} [Fintype I] [DecidableEq I]
    {F G : Matrix I I B} (adj : Copies.Adj (differential A) (P).form F G) :
    ∃ (m : ℤ) (W : Matrix I I B), m ≠ 0 ∧ m • F = W * (G * F) := by
  have : Module.Finite ℤ B := (abVar A).finite_hom s (group A)
  have : Module.Free ℤ B := (abVar A).free_hom s (group A)
  exact get_factor (positive_real A T hT adj)

theorem factor {I : Type} [Fintype I] [DecidableEq I]
    {F G : Matrix I I B} (adj : ∀ i j, PeriodAdjoint A T hT (F i j) (G j i)) :
    ∃ (m : ℤ) (W : Matrix I I B), m ≠ 0 ∧ m • F = W * (G * F) :=
  factor_real A T hT (F := F) (G := G) (fun i j => PeriodAdjoint.real A T hT (adj i j))

end QADuality
#print axioms QADuality.PeriodAdjoint.real
#print axioms QADuality.differential_faithful
#print axioms QADuality.positive_real
#print axioms QADuality.factor

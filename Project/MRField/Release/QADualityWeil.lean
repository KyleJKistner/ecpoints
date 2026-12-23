import MRField.Release.QADualityGeometry
import MRField.Release.ScoutBalanced

/-!
# From an integral adjoint on periods to the corrected trace pairing

The adjoint equation refers to the Riemann form of the very theta
frame used by `Balanced.form`. The two correction maps are treated
separately. Index inversion on the second twist commutes with geometric
endomorphisms.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace QADuality
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open MRField Orbit MRScout MRScout.Abelian MRScout.Normal
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize

variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
local notation "s" => Sp.pt (algebraMap k ℂ)
local notation "Λ" => AGp.lattice (group A) s
variable {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (hT : T.Positive) (f g : group A ⟶ group A)

/-- The integral adjoint relation, including non-principal polarizations. -/
def PeriodAdjoint : Prop :=
  ∀ v w : Λ, (T.riemann (abVar A) hT).intForm (f.dZ s v) w =
    (T.riemann (abVar A) hT).intForm v (g.dZ s w)

theorem PeriodAdjoint.one : PeriodAdjoint A T hT (𝟙 _) (𝟙 _) := by
  intro v w
  have idZ (v : Λ) : AGp.Hom.dZ (𝟙 (group A)) s v = v := by
    apply Subtype.ext
    rw [dZ_val]
    simp
  rw [idZ,idZ]

variable {K : Type} [Field K] [Algebra k K] [Algebra K ℂ] [IsScalarTower k K ℂ]
    (j : AlgebraicClosure K →ₐ[K] ℂ)
local notation "P" => A.Point (AlgebraicClosure K)

theorem point_map (x : P) :
    ThetaField.point j A (on_points A f (AlgebraicClosure K) x) =
      f.pt s (ThetaField.point j A x) := by
  change (compare A ℂ).symm (A.map (j.restrictScalars k) _) = _
  rw [← on_points_natural]
  simp only [on_points,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  rfl

/-- Transport the exact integral identity through the finite Weil formula. -/
theorem weil_adjoint (h : PeriodAdjoint A T hT f g) {n : ℕ} (hn : 0 < n)
    (x y : P) (hx : n • x = 0) (hy : n • y = 0) :
    Local.weil A T j n (on_points A f (AlgebraicClosure K) x) y =
      Local.weil A T j n x (on_points A g (AlgebraicClosure K) y) := by
  obtain ⟨v,hv⟩ := MRScout.Division.torsion (abVar A).toGood hn (x := ThetaField.point j A x)
    (by rw [← map_nsmul,hx,map_zero])
  obtain ⟨w,hw⟩ := MRScout.Division.torsion (abVar A).toGood hn (x := ThetaField.point j A y)
    (by rw [← map_nsmul,hy,map_zero])
  have hf : ThetaField.point j A (on_points A f (AlgebraicClosure K) x) =
      divide n (f.dZ s v) := by rw [point_map,← hv,MRScout.Division.functorial]
  have hg : ThetaField.point j A (on_points A g (AlgebraicClosure K) y) =
      divide n (g.dZ s w) := by rw [point_map,← hw,MRScout.Division.functorial]
  apply Units.ext
  apply (show Function.Injective j from j.injective)
  rw [Local.formula A T j hT hn _ _ _ _ hf hw.symm (by rw [← map_nsmul,hx,map_zero]) hy,
      Local.formula A T j hT hn _ _ _ _ hv.symm hg hx (by rw [← map_nsmul,hy,map_zero]),
      Riemann.cyclo,Riemann.cyclo,h v w]

variable {p a : ℕ} [hp : Fact p.Prime] (φ : SAV.GK K →* Indices p a)
    (hc : IsLocallyConstant φ) (r : ℕ)
local notation "V" => Change.fibre A p a K
local notation "D" => Change.D A p a K
local notation "J" => Balanced.form A T j φ hc
local notation "N" => p^(r+1)

omit [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem geom_first (x : V) :
    (Correct.data A φ hc r).one.H (geom A p a K f x) =
      geom A p a K f ((Correct.data A φ hc r).one.H x) := by
  obtain ⟨z,rfl⟩ := level.surj D r (Steps.onto A) x
  have comm : Commute (geom A p a K f) D := AddMonoidHom.ext (geom_delta A f)
  have e (w : V) : (Correct.data A φ hc r).one.H ((D^r) w) = N • w :=
    DFunLike.congr_fun (Correct.data A φ hc r).one.right w
  rw [← MRField.end_mul (geom A p a K f), (comm.pow_right r).eq,MRField.end_mul,e,e,map_nsmul]

omit [Algebra k ℂ] [Algebra K ℂ] [IsScalarTower k K ℂ] in
theorem geom_block (x : V) :
    block p a P (geom A p a K f x) = geom A p a K f (block p a P x) :=
  Subtype.ext (funext fun i => (map_sub (on_points A f (AlgebraicClosure K))
    (x.val i) (x.val ((rot p a)⁻¹ * i))).symm)

/-- Transport through the unequal first and second division maps. -/
theorem corrected_adjoint (h : PeriodAdjoint A T hT f g)
    (x y : V) (hx : (D^r) x = 0) (hy : (D^r) y = 0) :
    Correct.value A T j φ hc r (geom A p a K f x) y =
      Correct.value A T j φ hc r x (geom A p a K g y) := by
  let l := Correct.data A φ hc r
  obtain ⟨v,hv⟩ := l.one.onto x
  obtain ⟨w,hw⟩ := l.two y
  have kv : N • v = 0 := first_kill l.one _ (by rw [hv,hx])
  have kw : N • w = 0 := second_kill _ (by rw [hw];exact l.kill y hy)
  have fx := (geom_preserves A f φ hc).at_level hx
  have gy := (geom_preserves A g φ hc).at_level hy
  have ev := (geom_first A f φ hc r v).trans (congrArg (geom A p a K f) hv)
  have ew := (geom_block A g w).trans (congrArg (geom A p a K g) hw)
  apply Additive.toMul.injective
  rw [Correct.evaluate A T j φ hc r _ y fx hy _ w ev hw,
      Correct.evaluate A T j φ hc r x _ hx gy v _ hv ew]
  exact Finset.prod_congr rfl fun i _ =>
    weil_adjoint A T hT f g j h (pow_pos hp.out.pos _) _ _ (coord kv i) (coord kw i)

/-- No conjugation of geometric coefficients on the reflected twist. -/
theorem balanced_adjoint (h : PeriodAdjoint A T hT f g)
    (x y : V) (hx : (D^r) x = 0) (hy : (D^r) y = 0) :
    (J).b r (geom A p a K f x) y = (J).b r x (geom A p a K g y) :=
  corrected_adjoint A T hT f g j φ hc r h x (Reflect.rev y) hx (Reflect.killed _ hy)

end QADuality
#print axioms QADuality.PeriodAdjoint.one
#print axioms QADuality.weil_adjoint
#print axioms QADuality.corrected_adjoint
#print axioms QADuality.balanced_adjoint

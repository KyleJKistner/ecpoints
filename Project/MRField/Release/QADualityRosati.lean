import MRField.Release.QADualityWeil
import MRField.Release.QADualityLie

/-!
# Descending the integral multiple of the Rosati adjoint

One auxiliary tower of orders prime to a bound for the Weil radical
suffices. The auxiliary tower has no relation to the prime in the
question. In particular the selected prime may divide the bound.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7400
namespace QADuality.Rosati
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open OAI.NumberTheory.Transcendence.Arith.CentralLift
open MRScout MRScout.Abelian
open scoped Classical
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
    MRScout.Analytic.morphisms

variable {k : Type} [Field k] [Algebra k ℂ] (A : SAV.AbVar k)
local notation "s" => Sp.pt (algebraMap k ℂ)
local notation "Λ" => AGp.lattice (group A) s
local notation "P" => A.Point (AlgebraicClosure k)
variable {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)
    (hT : T.Positive) (j : AlgebraicClosure k →ₐ[k] ℂ)
    {n d : ℕ} (hn : 0 < n)
local notation "b" => Local.weil A T j n
local notation "pt" => ThetaField.point j A

/-- Restriction works without a surjectivity assumption on the complex
field endomorphism. -/
theorem restrict (i : ℂ →+* ℂ) (hi : (s).map i = s) :
    ∃ σ : SAV.GK k, ∀ x : P, (group A).map i hi (pt x) = pt (A.act σ x) := by
  have fix : i.comp (algebraMap k ℂ) = algebraMap k ℂ := by
    simpa only [Sp.toRingHom_map,Sp.toRingHom_pt] using congrArg Scheme.pt.toRingHom hi
  let i' : ℂ →ₐ[k] ℂ := ⟨i, fun x => DFunLike.congr_fun fix x⟩
  let : Algebra (AlgebraicClosure k) ℂ := j.toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) ℂ :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  let σ : SAV.GK k := i'.restrictNormal' (AlgebraicClosure k)
  have sq : i'.comp (j.restrictScalars k) =
      (j.restrictScalars k).comp (SAV.galHom k σ) :=
    AlgHom.ext fun x => (i'.restrictNormal_commutes (AlgebraicClosure k) x).symm
  refine ⟨σ,fun x => ?_⟩
  apply (compare A ℂ).injective
  change compare A ℂ ((group A).map i'.toRingHom (base i') _) = _
  rw [natural,ThetaField.point,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,
    ← A.map_comp,sq,A.map_comp]
  rfl

theorem ordinary (σ : SAV.GK k) (x y : P) (hx : n • x = 0) (hy : n • y = 0) :
    spin σ (b x y) = b (A.act σ x) (A.act σ y) := by
  rw [Local.weil,Local.weil,Central.comm,Central.comm,map_div,
      ThetaField.equivariant j A T σ x y hy,ThetaField.equivariant j A T σ y x hx]

include hn in
theorem separate (ctrl : Bounds.Control A T d) (cop : n.Coprime d)
    (y z : P) (hy : n • y = 0) (hz : n • z = 0)
    (same : ∀ x : P, n • x = 0 → b x y = b x z) : y = z := by
  have hk : n • (y-z) = 0 := by rw [smul_sub,hy,hz,sub_zero]
  have hd : d • (y-z) = 0 := by
    apply ctrl j hn _ hk
    intro x hx
    have e := (Correct.form A T j n).right x (y-z) z hx hk hz
    rw [sub_add_cancel] at e
    have h' : Correct.scalar A T j n x y = Correct.scalar A T j n x z :=
      congrArg Additive.ofMul (same x hx)
    have h0 : Correct.scalar A T j n x (y-z) = 0 :=
      add_right_cancel (e.symm.trans (h'.trans (zero_add _).symm))
    exact congrArg Additive.toMul h0
  have o := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hd)
  rw [cop.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at o
  exact sub_eq_zero.mp o

variable (f : group A ⟶ group A) (t : (group A).lattice (Sp.pt (algebraMap k ℂ)) →ₗ[ℤ] (group A).lattice (Sp.pt (algebraMap k ℂ)))
variable (adj : ∀ v w : (group A).lattice (Sp.pt (algebraMap k ℂ)),
    (T.riemann (abVar A) hT).intForm (f.dZ (Sp.pt (algebraMap k ℂ)) v) w =
    (T.riemann (abVar A) hT).intForm v (t w))
local notation "F" => on_points A f (AlgebraicClosure k)

include hn adj in
theorem formula (x y z : P) (v : Λ) (hx : n • x = 0) (hy : n • y = 0) (hz : n • z = 0)
    (ey : pt y = divide n v) (ez : pt z = divide n (t v)) :
    b (F x) y = b x z := by
  obtain ⟨u,hu⟩ := MRScout.Division.torsion (abVar A).toGood hn (x := pt x)
    (by rw [← map_nsmul,hx,map_zero])
  have hf : pt (F x) = divide n (f.dZ s u) := by
    rw [point_map,← hu,MRScout.Division.functorial]
  apply Units.ext
  apply (show Function.Injective j from j.injective)
  rw [Local.formula A T j hT hn _ _ _ _ hf ey (by rw [← map_nsmul,hx,map_zero]) hy,
      Local.formula A T j hT hn _ _ _ _ hu.symm ez hx hz,
      Riemann.cyclo,Riemann.cyclo,adj u v]

include hn adj in
theorem commutes (ctrl : Bounds.Control A T d) (cop : n.Coprime d)
    (i : ℂ →+* ℂ) (hi : (s).map i = s) (v w : Λ)
    (e : (group A).map i hi (divide n v) = divide n w) :
    (group A).map i hi (divide n (t v)) = divide n (t w) := by
  let j : AlgebraicClosure k →ₐ[k] ℂ := IsAlgClosed.lift
  obtain ⟨σ,hσ⟩ := restrict A j i hi
  obtain ⟨y,hy,ey⟩ := Bounds.coordinates A j hn v
  obtain ⟨z,hz,ez⟩ := Bounds.coordinates A j hn (t v)
  obtain ⟨z',hz',ez'⟩ := Bounds.coordinates A j hn (t w)
  have ew : ThetaField.point j A (A.act σ y) = divide n w := by rw [← hσ,ey,e]
  have act {x : P} (hx : n • x = 0) : n • A.act σ x = 0 := by rw [← map_nsmul,hx,map_zero]
  rw [← ez,← ez',hσ]
  apply congrArg (ThetaField.point j A)
  apply separate A T j hn ctrl cop _ _ (act hz) hz'
  intro x hx
  let u := A.act σ⁻¹ x
  have hu : n • u = 0 := by unfold u; rw [← map_nsmul,hx,map_zero]
  have eu : A.act σ u = x := by unfold u; rw [← A.act_mul,mul_inv_cancel,A.act_one]
  have ef : A.act σ (F u) = F x :=
    (on_points_natural A f (SAV.galHom k σ) u).symm.trans (congrArg F eu)
  have eq := ordinary A T j σ (F u) y (by rw [← map_nsmul,hu,map_zero]) hy
  rw [formula A T hT j hn f t adj u y z v hu hy hz ey ez,
    ordinary A T j σ u z hu hz,ef,eu] at eq
  exact eq.trans (formula A T hT j hn f t adj x _ z' w hx (act hy) hz' ew ez')

/-- Construct both the denominator and an endomorphism over the ground field.
No Rosati action or comparison theorem is supplied as a hypothesis. -/
theorem exists_adjoint (f : group A ⟶ group A) :
    ∃ m : ℕ, 0 < m ∧ ∃ g : group A ⟶ group A, PeriodAdjoint A T hT (m • f) g := by
  obtain ⟨m,hm,l,u,hl,hu⟩ := integral (T.riemann (abVar A) hT) (abVar A) f
  obtain ⟨d,hd,ctrl⟩ := Bounds.uniform A T hT
  obtain ⟨g,hg⟩ := OnePrime.lift (abVar A) (show 1 < d+1 by omega) l u hl (by
    intro i hi a v w e
    exact commutes A T hT (pow_pos (Nat.succ_pos d) a) (m • f) u hu ctrl
      (Nat.Coprime.pow_left a (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)))
      i hi v w e)
  refine ⟨m,hm,g,fun v w => ?_⟩
  have h : g.dZ s w = u w := Subtype.ext (by rw [dZ_val,hg,hl])
  rw [h,hu]

end QADuality.Rosati
#print axioms QADuality.Rosati.restrict
#print axioms QADuality.Rosati.separate
#print axioms QADuality.Rosati.commutes
#print axioms QADuality.Rosati.exists_adjoint

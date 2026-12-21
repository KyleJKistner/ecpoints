import Bridge.CurveRelative
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Full residual image over every cyclotomic level

The Galois image on the subgroup fixing μ_{p^(n+1)} is all of SL₂
provided the original residual image is GL₂ and p is odd. This includes
p=3. For p≥5 a further abelian restriction over the cyclotomic base
still surjects onto SL₂. This last assertion fails at three.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix IntermediateField Selmer
open scoped MatrixGroups Matrix
namespace ECPoints.Curve.Record

section Algebra

variable {K : Type*} [Field K]

def reflect (K : Type*) [Field K] : GL (Fin 2) K :=
  let D : Matrix (Fin 2) (Fin 2) K := !![-1,0;0,1]
  have hd : D * D = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  ⟨D,D,hd,hd⟩

theorem reflect_exchange {i j : Fin 2} (hij : i ≠ j) (b : K) :
    reflect K * SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij b) =
      (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij b))⁻¹ * reflect K := by
  rw [← map_inv,SpecialLinearGroup.transvection_inv]
  apply Units.ext
  ext a d
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (hij rfl)
    | fin_cases a <;> fin_cases d <;>
      simp [reflect, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]

theorem transvection_derived (h2 : (2 : K) ≠ 0) {i j : Fin 2} (hij : i ≠ j) (c : K) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) ∈
      Scalar.derived (GL (Fin 2) K) := by
  let b := -c / 2
  let T := SpecialLinearGroup.transvection hij b
  have he : T⁻¹ * T⁻¹ = SpecialLinearGroup.transvection hij c := by
    rw [show T = _ from rfl, SpecialLinearGroup.transvection_inv]
    apply Subtype.ext
    change Matrix.transvection i j (-b) * Matrix.transvection i j (-b) =
      Matrix.transvection i j c
    rw [Matrix.transvection_mul_transvection_same _ _ hij]
    have hb : -b + -b = c := by unfold b; field_simp; ring
    rw [hb]
  have hc := Scalar.comm_mem (reflect K) (SpecialLinearGroup.toGL T)
  rw [Scalar.comm,reflect_exchange, mul_assoc _ (reflect K), mul_inv_cancel, mul_one,
    ← map_inv,← map_mul,he] at hc
  exact hc

theorem special_derived (h2 : (2 : K) ≠ 0) (T : SL(2,K)) :
    SpecialLinearGroup.toGL T ∈ Scalar.derived (GL (Fin 2) K) := by
  induction T using Matrix.SL2.transvection_induction with
  | htransvec _ _ h c => exact transvection_derived h2 h c
  | hmul A B ha hb =>
    rw [map_mul]
    exact (Scalar.derived _).mul_mem ha hb

variable {G A : Type*} [Group G] [CommGroup A]

theorem abelian_lift (h2 : (2 : K) ≠ 0) (ρ : G →* GL (Fin 2) K)
    (hρ : Function.Surjective ρ) (χ : G →* A) (T : SL(2,K)) :
    ∃ g : G, χ g = 1 ∧ ρ g = SpecialLinearGroup.toGL T := by
  obtain ⟨g,hg,he⟩ := Scalar.lift_derived ρ hρ (special_derived h2 T)
  exact ⟨g,Scalar.fixes_abelian hg χ,he⟩


/-- Above three, every abelian coordinate is independent of the linear one. -/
theorem perfect_lifts {p : Nat.Primes} (hp : 5 ≤ p.val)
    (r : G →* SL(2,ZMod p)) (hr : Function.Surjective r) (κ : G →* A) :
    κ.ker.map r = ⊤ := by
  have h2 : (2 : ZMod p)^2 ≠ 1 := by
    have h3 : (3 : ZMod p) ≠ 0 := by
      have h : (3 : ℕ) < p.val := by omega
      have he := ZMod.val_natCast_of_lt h
      intro hzero
      rw [Nat.cast_ofNat,hzero,ZMod.val_zero] at he
      exact Nat.zero_ne_add_one _ he
    intro he
    exact h3 (by linear_combination he)
  have h : (commutator G).map r = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hr, ← commutator_def,
      Matrix.SL2.commutator_eq_top (Frames.two_ne (show 3 ≤ p.val by omega)) h2]
  exact top_unique (h ▸ Subgroup.map_mono (f := r) (Abelianization.commutator_subset_ker κ))

end Algebra

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)

/-- The actual residual representation in matrix units. -/
def matrices : GQ →* GL (Fin 2) (ZMod p) := (Tate.rep E p).bar.rho.toHomUnits

theorem matrices_onto (hf : Function.Surjective (residual E p).asGroupHom) :
    Function.Surjective (matrices E p) := by
  intro T
  obtain ⟨g,hg⟩ := hf (Units.map Matrix.toLinAlgEquiv'.toMonoidHom T)
  refine ⟨g,Units.ext ?_⟩
  apply Matrix.toLin'.injective
  exact congrArg Units.val hg

/-- Galois group of the algebraic closure over the cyclotomic base. -/
abbrev BaseGal (p : Nat.Primes) (n : ℕ) := (cut (level p n)).fixingSubgroup

theorem base_det (g : BaseGal p n) : ((Tate.rep E p).bar.rho g.val).det = 1 := by
  have hg : g.val ∈ (cut (level p n)).fixingSubgroup := g.property
  rw [cut_fixing _ (level_lc p n)] at hg
  rw [GRes.det_rho,MonoidHom.mem_ker.mp (level_ker p n hg),Units.val_one]

def special : BaseGal p n →* SL(2,ZMod p) where
  toFun g := ⟨(Tate.rep E p).bar.rho g.val,base_det E p n g⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem special_onto (hp : 3 ≤ p.val) (hf : Function.Surjective (residual E p).asGroupHom) :
    Function.Surjective (special E p n) := by
  intro T
  obtain ⟨g,hg,he⟩ := abelian_lift (Frames.two_ne hp) _ (matrices_onto E p hf) (level p n) T
  have hb : g ∈ BaseGal p n := by
    rw [BaseGal,cut_fixing _ (level_lc p n)]
    exact MonoidHom.mem_ker.mpr hg
  exact ⟨⟨g,hb⟩,Subtype.ext (congrArg Units.val he)⟩


/-- A lift at the level of actual Galois elements preserving all of E[p]. -/
theorem level_lift_odd (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (g : GQ) (hg : cycl₁ p g = 1) :
    ∃ u : GQ, level p n u = 1 ∧
      (residual E p).asGroupHom u = (residual E p).asGroupHom g := by
  by_cases hd : p.val ∣ Nat.card (residual E p).asGroupHom.range
  · let T : SL(2,ZMod p) := ⟨(Tate.rep E p).bar.rho g,
      by rw [GRes.det_rho,hg,Units.val_one]⟩
    obtain ⟨u,hu⟩ := special_onto E p n hp (residual_full E p hi hd) T
    have he : u.val ∈ (cut (level p n)).fixingSubgroup := u.property
    rw [cut_fixing _ (level_lc p n)] at he
    exact ⟨u.val,MonoidHom.mem_ker.mp he,Units.ext (congrArg Matrix.toLin' (congrArg Subtype.val hu))⟩
  · exact level_lift E p n hd g hg

theorem restricted_odd (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    (restricted E p (level p n)).range = Delta E p := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    exact (delta_iff E p g.val).mpr (MonoidHom.mem_ker.mp (level_ker p n g.property))
  · rw [← restricted_first]
    rintro _ ⟨g,rfl⟩
    obtain ⟨u,hu,he⟩ := level_lift_odd E p n hp hi g.val (MonoidHom.mem_ker.mp g.property)
    exact ⟨⟨u,MonoidHom.mem_ker.mpr hu⟩,he⟩

/-- The cyclotomic intersection in both residual image branches. -/
theorem intersection_odd (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    torsionField E p ⊓ ℚ⟮North.zeta (p.val ^ (n+1))⟯ = ℚ⟮North.zeta p.val⟯ := by
  rw [← cut_level,← cut_first]
  apply le_antisymm
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_inf.mp hx
    apply (mem_fixedField_iff _ x).mpr
    intro g hg
    obtain ⟨u,hu,he⟩ := level_lift_odd E p n hp hi g (MonoidHom.mem_ker.mp hg)
    have huv : u x = x := (mem_fixedField_iff _ x).mp hb u (MonoidHom.mem_ker.mpr hu)
    have ht : g * u⁻¹ ∈ (residual E p).asGroupHom.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
    have hx' := (mem_fixedField_iff _ x).mp ha _ ht
    calc
      g x = (g * u⁻¹) (u x) := by rw [← AlgEquiv.mul_apply, inv_mul_cancel_right]
      _ = x := by rw [huv,hx']
  · refine le_inf (fixedField_le ?_) (fixedField_le (level_ker p n))
    intro g hg
    rw [MonoidHom.mem_ker, ← residual_det_unit E p g,MonoidHom.mem_ker.mp hg,map_one]

theorem level_exact_odd {ι : Type*} [Fintype ι] (z : ι → Cycle E p)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hz : LinearIndependent (ZMod p) (classes E p z)) :
    relativeFinrank (abelian_le E p (level p n) z (level_lc p n)) =
      Nat.card (Delta E p) * p.val ^ (2 * Fintype.card ι) := by
  rw [field_over_abelian_exact E p _ z hp hi hz (level_lc p n),restricted_odd E p n hp hi]

end ECPoints.Curve.Record
#print axioms ECPoints.Curve.Record.abelian_lift
#print axioms ECPoints.Curve.Record.perfect_lifts
#print axioms ECPoints.Curve.Record.special_onto
#print axioms ECPoints.Curve.Record.intersection_odd
#print axioms ECPoints.Curve.Record.level_exact_odd

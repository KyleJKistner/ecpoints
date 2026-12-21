import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import OAI.NumberTheory.Transcendence.Arith.Arch
import OAI.NumberTheory.RankCircuits.XL.North.Axis

/-!
# Identifying the two algebraic closures of the rationals

Use the given archimedean embedding to identify the abstract closure QB
with the algebraic numbers in the complex field. This normalization
preserves every specified root of unity and complex conjugation.
Conjugating automorphisms gives an isomorphism of topological groups.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL
open Function Filter Topology
open scoped Classical

def embedding : North.QB →ₐ[ℚ] qbar :=
  North.arch.toRatAlgHom.codRestrict qbar.toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom
      North.arch.toRatAlgHom)

theorem embedding_onto : Surjective embedding := by
  intro x
  have h : IsAlgebraic ℚ (x : ℂ) := mem_algebraicClosure_iff.mp x.property
  obtain ⟨y,hy⟩ := North.descends North.QB (h.tower_top North.QB)
  exact ⟨y,Subtype.ext hy⟩

def closure : North.QB ≃ₐ[ℚ] qbar :=
  AlgEquiv.ofBijective embedding ⟨embedding.injective,embedding_onto⟩

lemma coe_closure (x : North.QB) : (closure x : ℂ) = North.arch x := rfl

lemma closure_zeta (n : ℕ) : closure (North.zeta n) = tateRoot n := by
  apply Subtype.ext
  rw [coe_closure,North.arch_zeta,coe_tateRoot]

theorem continuous_autCongr {A B : Type} [Field A] [Field B]
    [Algebra ℚ A] [Algebra ℚ B] [Algebra.IsAlgebraic ℚ A] (e : A ≃ₐ[ℚ] B) :
    Continuous e.autCongr := by
  refine continuous_krull_iff.mpr fun x _ g => ?_
  filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := ℚ)
    (e.symm x)) g] with j hj
  exact congrArg e hj

def absolute : North.GQ ≃ₜ* GQ :=
  ⟨closure.autCongr,continuous_autCongr closure,continuous_autCongr closure.symm⟩

lemma absolute_apply (g : North.GQ) (x : North.QB) : absolute g (closure x) = closure (g x) := by
  change closure (g (closure.symm (closure x))) = _
  rw [AlgEquiv.symm_apply_apply]

lemma absolute_arch (g : Gal(ℂ/ℚ)) : absolute (North.resC g) = galRes g := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := closure.surjective x
  apply Subtype.ext
  rw [absolute_apply,coe_galRes,coe_closure,coe_closure,North.arch_resC]

lemma absolute_conj : absolute North.conjInf = conjQ := absolute_arch _

variable (p : Nat.Primes)

lemma absolute_cyc (g : North.GQ) : cycQ p (absolute g) = North.cycl p g := by
  have (i : ℕ) : HasEnoughRootsOfUnity North.QB (p.val^i) :=
    ⟨⟨_,North.primitive_zeta (pow_ne_zero i p.property.ne_zero)⟩,inferInstance⟩
  exact (Local.cyclotomicCharacter_eq p.val closure.toRingHom g.toRingEquiv
    (absolute g).toRingEquiv (fun x => (absolute_apply g x).symm)).symm

lemma absolute_modCyc (g : North.GQ) : modCyc p (absolute g) = North.cycl₁ p g := by
  apply (modCyc_eq_iff (isPrimitiveRoot_tateRoot p.val) _ _).mpr
  rw [← closure_zeta,absolute_apply,
    North.cycl₁_pow p g (North.primitive_zeta p.property.ne_zero).pow_eq_one,map_pow]

lemma absolute_modCyc_pow (g : North.GQ) (n : ℕ) :
    (modCyc (p.val^n) (absolute g)).val =
      PadicInt.toZModPow n (North.cycl p g).val := by
  rw [← cycQ_toZModPow,absolute_cyc]

/-- Transport the given p-adic embedding, including its choice of root of unity. -/
def point : qbar →+* Qpbar p := (North.via p).comp closure.symm.toRingHom

lemma point_apply (x : North.QB) : point p (closure x) = North.via p x := by
  change North.via p (closure.symm (closure x)) = _
  rw [AlgEquiv.symm_apply_apply]

lemma point_tateRoot (n : ℕ) : point p (tateRoot n) = North.via p (North.zeta n) := by
  rw [← closure_zeta,point_apply]

theorem absolute_loc (g : North.GLoc p) :
    absolute (North.loc p g) = resQ (point p) g := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨x,rfl⟩ := closure.surjective x
  apply (point p).injective
  rw [absolute_apply,resQ_apply (point p) g (closure x),point_apply,point_apply]
  exact North.via_loc p g x

theorem exists_shift (ι : qbar →+* Qpbar p) :
    ∃ a : North.GQ, (point p).comp (absolute a).toRingHom = ι := by
  obtain ⟨g,hg⟩ := exists_gq_comp (point p) ι
  exact ⟨absolute.symm g,by rw [ContinuousMulEquiv.apply_symm_apply]; exact hg⟩

def shift (ι : qbar →+* Qpbar p) : North.GQ := (exists_shift p ι).choose

lemma shift_spec (ι : qbar →+* Qpbar p) :
    (point p).comp (absolute (shift p ι)).toRingHom = ι :=
  (exists_shift p ι).choose_spec

lemma shifted_loc (ι : qbar →+* Qpbar p) (g : North.GLoc p) :
    absolute ((shift p ι)⁻¹ * North.loc p g * shift p ι) = resQ ι g := by
  rw [map_mul,map_mul,map_inv,absolute_loc,← resQ_pre (point p) (absolute (shift p ι)) g,shift_spec]

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.absolute
#print axioms ECPoints.Global.NorthBridge.absolute_cyc
#print axioms ECPoints.Global.NorthBridge.absolute_loc
#print axioms ECPoints.Global.NorthBridge.shifted_loc

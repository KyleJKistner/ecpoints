import MRField.Release.ScoutTheta
import MRField.Release.ScoutNinety

/-!
# Descending the factor set to the geometric field

The base k can be a number field, K a completion. Choose the embeddings
compatibly once. The scalar is in the algebraic closure of K by invariance
under all automorphisms of the complex numbers fixing that closure.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 5200
namespace MRScout.ThetaField
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence AGp
open Arith.CentralLift MRScout.Abelian
open OAI.NumberTheory.Transcendence.Analytic
attribute [local instance] MRScout.Analytic.exponential MRScout.Analytic.algebraize
variable {K : Type} [Field K] [Algebra K ℂ] (j : AlgebraicClosure K →ₐ[K] ℂ)
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K

def push (j : AlgebraicClosure K →ₐ[K] ℂ) : U →* ℂˣ :=
  Units.map j.toRingHom.toMonoidHom

theorem faithful : Function.Injective (push j) :=
  fun _ _ h => Units.ext (j.injective (congrArg Units.val h))

theorem extend (g : G) : ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ x, σ (j x) = j (g x) := by
  have : Algebra.IsAlgebraic K j.fieldRange :=
    Algebra.IsAlgebraic.of_injective j.equivFieldRange.symm.toAlgHom j.equivFieldRange.symm.injective
  let f := (j.comp g.toAlgHom).comp j.equivFieldRange.symm.toAlgHom
  obtain ⟨σ,hσ⟩ := OAI.NumberTheory.Transcendence.Fields.exists_extend f
    (Or.inl (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos))
  refine ⟨σ, fun x => ?_⟩
  have eq := hσ (j.equivFieldRange x)
  simpa [f] using eq

theorem fixed (x : ℂˣ) (h : ∀ σ : ℂ ≃ₐ[K] ℂ, (∀ t, σ (j t) = j t) → σ x.val = x.val) :
    ∃ y, push j y = x := by
  have hx : x.val ∈ j.fieldRange := by
    apply (OAI.NumberTheory.Transcendence.Fields.fixed_iff_mem j.fieldRange _).mp
    intro σ
    exact h (σ.restrictScalars K) (fun t => σ.commutes (j.equivFieldRange t))
  obtain ⟨y,hy⟩ := AlgHom.mem_fieldRange.mp hx
  have hy' : y ≠ 0 := fun e => x.ne_zero (hy.symm.trans (by rw [e,map_zero]))
  exact ⟨Units.mk0 y hy',Units.ext hy⟩

variable {k : Type} [Field k] [Algebra k ℂ] [Algebra k K] [IsScalarTower k K ℂ]
    (A : SAV.AbVar k) {n : ℕ}
local notation "s" => Sp.pt (algebraMap k ℂ)
local notation "P" => A.Point (AlgebraicClosure K)

def point : P →+ (group A).pt s :=
  (compare A ℂ).symm.toAddMonoidHom.comp (A.map (j.restrictScalars k))

theorem movement (g : G) (σ : ℂ ≃ₐ[K] ℂ) (e : ∀ t, σ (j t) = j (g t)) (x : P) :
    (group A).map (σ.restrictScalars k).toAlgHom.toRingHom
      (base (σ.restrictScalars k).toAlgHom) (point j A x) = point j A (A.act g x) := by
  have he : (σ.restrictScalars k).toAlgHom.comp (j.restrictScalars k) =
      (j.restrictScalars k).comp (SAV.galHom k g) := AlgHom.ext e
  apply (compare A ℂ).injective
  rw [natural,point,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,
    ← A.map_comp,he,A.map_comp]
  rfl

variable {L : (group A).alg.X.Line} (T : AGp.Theta (group A) (Sp.pt (algebraMap k ℂ)) L)


theorem conjugate (g : G) (σ : ℂ ≃ₐ[K] ℂ) (e : ∀ t, σ (j t) = j (g t)) (x y : P)
    (hy : n • y = 0) :
    Units.map σ.toRingEquiv.toRingHom (MRScout.Theta.value (abVar A) T n (point j A x) (point j A y)) =
      MRScout.Theta.value (abVar A) T n (point j A (A.act g x)) (point j A (A.act g y)) := by
  have h : n • point j A y = 0 := by rw [← map_nsmul,hy,map_zero]
  rw [← movement j A g σ e, ← movement j A g σ e]
  exact MRScout.Theta.conjugate (abVar A) T (σ.restrictScalars k).toRingEquiv
    (base (σ.restrictScalars k).toAlgHom) _ _ h

theorem exists_value (x y : P) (hy : n • y = 0) :
    ∃ a, push j a = MRScout.Theta.value (abVar A) T n (point j A x) (point j A y) := by
  apply fixed
  intro σ e
  have h := conjugate j A T 1 σ e x y hy
  rw [A.act_one,A.act_one] at h
  exact congrArg Units.val h

open Classical in
def value (n : ℕ) (x y : P) : U :=
  if h : n • y = 0 then (exists_value j A T x y h).choose else 1

theorem realize (x y : P) (hy : n • y = 0) :
    push j (value j A T n x y) = MRScout.Theta.value (abVar A) T n (point j A x) (point j A y) := by
  rw [value,dite_eq_left hy]
  exact (exists_value j A T x y hy).choose_spec

theorem equivariant (g : G) (x y : P) (hy : n • y = 0) :
    spin g (value j A T n x y) = value j A T n (A.act g x) (A.act g y) := by
  obtain ⟨σ,e⟩ := extend j g
  have h : n • A.act g y = 0 := by rw [← map_nsmul,hy,map_zero]
  apply faithful j
  have he (u : U) : push j (spin g u) = Units.map σ.toRingEquiv.toRingHom (push j u) :=
    Units.ext (e u.val).symm
  rw [he,realize j A T _ _ hy,realize j A T _ _ h]
  exact conjugate j A T g σ e x y hy

theorem factor (n : ℕ) : Central.Factor n (value j A T n) := by
  intro a x y hx hy
  have hxy : n • (x+y) = 0 := by rw [smul_add,hx,hy,add_zero]
  apply faithful j
  rw [map_mul,map_mul,realize j A T _ _ hx,realize j A T _ _ hy,
    realize j A T _ _ hxy,realize j A T _ _ hy,map_add,map_add]
  exact MRScout.Theta.factor (abVar A) T n _ _ _ (by rw [← map_nsmul,hx,map_zero])
    (by rw [← map_nsmul,hy,map_zero])

theorem killed (x y : P) (hx : n • x = 0) (hy : n • y = 0) :
    Central.comm (value j A T n) x y ^ n = 1 := by
  apply faithful j
  rw [map_pow,map_one,Central.comm,map_div,realize j A T _ _ hy,realize j A T _ _ hx]
  exact MRScout.Theta.killed (abVar A) T _ _ (by rw [← map_nsmul,hx,map_zero])
    (by rw [← map_nsmul,hy,map_zero])

end MRScout.ThetaField
#print axioms MRScout.ThetaField.movement
#print axioms MRScout.ThetaField.extend
#print axioms MRScout.ThetaField.fixed
#print axioms MRScout.ThetaField.equivariant
#print axioms MRScout.ThetaField.factor
#print axioms MRScout.ThetaField.killed

import OAI.NumberTheory.ShaAV.Statement.Place
import OAI.NumberTheory.Transcendence.Arith.Place.Defs

/-!
# The two finite completions use different absolute values

Extend the identity via the dense copy of K. Passing from the usual
finite-place norm to the normalized one divides the exponent by the
positive local degree. No comparison of prime factorizations is needed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
namespace MRScout.Adic
open OAI.NumberTheory.Transcendence.Arith NumberField IsDedekindDomain Function
variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)
local notation "E" => HeightOneSpectrum.adicCompletion K v
local notation "B" => Place.Completion (Place.fin v)
local notation "W" => WithAbs v.mathlib.val

def source : W →+* E :=
  (algebraMap K E).comp (WithAbs.equiv v.mathlib.val).toRingHom

def dest : W →+* B :=
  (algebraMap K B).comp (WithAbs.equiv v.mathlib.val).toRingHom

theorem norm_source (x : W) : ‖source v x‖ = ‖x‖ := by
  rw [WithAbs.norm_eq_apply_ofAbs]
  exact (FinitePlace.equivHeightOneSpectrum_symm_apply v x.ofAbs).symm

theorem dense : DenseRange (source v) := by
  intro a
  apply closure_mono _ (HeightOneSpectrum.denseRange_algebraMap K v a)
  rintro _ ⟨x,rfl⟩
  exact ⟨(WithAbs.equiv v.mathlib.val).symm x,rfl⟩

theorem inducing : IsUniformInducing (source v) :=
  (AddMonoidHomClass.isometry_of_norm (source v) (norm_source v)).isUniformInducing

theorem norm_dest (x : W) : ‖dest v x‖ ^ v.deg = ‖x‖ := by
  change ‖algebraMap K B x.ofAbs‖ ^ v.deg = _
  rw [Place.norm_algebraMap, WithAbs.norm_eq_apply_ofAbs]
  exact v.abv_pow_deg _

theorem uniform : UniformContinuous (dest v) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ⟨ε ^ v.deg,pow_pos hε _,?_⟩
  intro x y h
  apply (pow_lt_pow_iff_left₀ dist_nonneg hε.le v.deg_pos.ne').mp
  rw [dist_eq_norm,← map_sub,norm_dest,← dist_eq_norm]
  exact h

def bridge : E →+* B :=
  IsDenseInducing.extendRingHom (inducing v) (dense v) (uniform v)

theorem bridge_base (x : K) : bridge v (algebraMap K E x) = algebraMap K B x :=
  IsDenseInducing.extend_eq ((inducing v).isDenseInducing (dense v))
    (uniform v).continuous ((WithAbs.equiv v.mathlib.val).symm x)

def atFinite : SAV.Place.Completion (SAV.Place.finite v) →+* B := bridge v

theorem agree (x : K) :
    atFinite v (algebraMap K (SAV.Place.finite v).Completion x) = algebraMap K B x :=
  bridge_base v x

end MRScout.Adic
#print axioms MRScout.Adic.agree

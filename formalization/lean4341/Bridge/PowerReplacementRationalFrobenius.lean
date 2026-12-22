import Bridge.PowerReplacementRationalPlaces
import Bridge.UnramifiedFrobenius
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Fixed cosets count degree-one primes

For an unramified rational prime and an arbitrary subgroup H, the
Frobenius conjugates in H, counted with multiplicity, have cardinality
|H| times the number of degree-one primes of the fixed field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
namespace ECPoints.Exclusion.PrimeIdeals
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits hiding FinPlace
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open scoped Classical Topology
open IntermediateField
variable (M : IntermediateField ℚ QB) [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) (q : Nat.Primes)
open OAI.NumberTheory.Transcendence.Arith
open ECPoints.Curve.Record

def relative : GLoc q →* Gal(M/ℚ) :=
  (AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=QB) M).comp (North.loc q)

theorem relative_powers (hu : Unram M q) (g : GLoc q) :
    ∃ n : ℕ, relative M q g = atPrime M q ^ n := by
  have lc : IsLocallyConstant (relative M q) := (IsLocallyConstant.iff_continuous _).mpr
    ((InfiniteGalois.restrictNormalHom_continuous M).comp (continuous_loc q))
  obtain ⟨n,i,hi,hg⟩ := ECPoints.Curve.north_generates q g _
    ((IsLocallyConstant.iff_eventually_eq _).mp lc g)
  have h : relative M q i = 1 := by
    have e := (unram_iff_fix M q).mp hu i hi
    rw [← M.restrictNormalHom_ker,MonoidHom.mem_ker] at e
    exact e
  refine ⟨n,(show relative M q (North.frob q ^ n * i) = relative M q g from hg).symm.trans ?_⟩
  rw [map_mul,map_pow,h,mul_one]
  rfl

omit [NumberField M] in
theorem via_relative (g : GLoc q) (x : M) :
    g (via q (M.val x)) = via q (M.val (relative M q g x)) := by
  rw [← via_loc]
  exact congrArg (via q) ((loc q g).restrictNormal_commutes M x).symm

theorem repr_invariant (a : Gal(M/ℚ)) (g : GLoc q) :
    (∀ x, g (represented M H q a x) = represented M H q a x) ↔
      a⁻¹ * relative M q g * a ∈ H := by
  rw [fixed_mem]
  constructor
  · intro h x
    have hx := h x
    rw [repr_val,via_relative] at hx
    have hh := M.val.injective ((via q).injective hx)
    rw [mul_assoc,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hh]
    exact a.symm_apply_apply _
  · intro h x
    rw [repr_val,via_relative]
    have he := congrArg a (h x)
    rw [← AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply] at he
    rw [he]

theorem repr_degree_one [NumberField (fixed M H)] (hu : Unram M q) (a : Gal(M/ℚ)) :
    (PPlace.ofHom q.val (represented M H q a)).val.deg = 1 ↔
      a⁻¹ * atPrime M q * a ∈ H := by
  rw [deg_one]
  simp_rw [repr_invariant]
  constructor
  · exact fun h => h (North.frob q)
  · intro h g
    obtain ⟨n,e⟩ := relative_powers M q hu g
    rw [e]
    have z := H.pow_mem h n
    have hz := map_pow (MulAut.conj a⁻¹) (atPrime M q) n
    simp only [MulAut.conj_apply,inv_inv] at hz
    rwa [hz]

def multiplicity {G : Type*} [Group G] (U : Subgroup G) (x : G) :=
  Nat.card {a : G // a⁻¹ * x * a ∈ U}

theorem frobenius_count [NumberField (fixed M H)] (hu : Unram M q) :
    multiplicity H (atPrime M q) = (degreeOne (fixed M H) q).card * Nat.card H := by
  rw [←degreeOne_count,← repr_count]
  exact Nat.card_congr ((Equiv.refl _).subtypeEquiv fun a => (repr_degree_one M H q hu a).symm)

end ECPoints.Exclusion.PrimeIdeals

#print axioms ECPoints.Exclusion.PrimeIdeals.relative_powers
#print axioms ECPoints.Exclusion.PrimeIdeals.via_relative
#print axioms ECPoints.Exclusion.PrimeIdeals.repr_invariant
#print axioms ECPoints.Exclusion.PrimeIdeals.repr_degree_one
#print axioms ECPoints.Exclusion.PrimeIdeals.frobenius_count

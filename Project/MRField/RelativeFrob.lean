import MRField.FrobAtSlot

/-! # Restricting a Frobenius at a degree-one prime -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical
namespace Auxiliary
open Local Place Finset IntermediateField Frobenius Ray Primes
variable {K M L : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [NumberField L]
  {n m : ℕ} [NeZero n] [NeZero m] {r : Nat.Primes}
open Primes.Cells Sites Euler Ray Symbols
variable {h : K ≤ L} {h' : K ≤ M} {s : Setup h m}
  {U X a : ℝ} {i j J : ℕ} {I : Type} [Fintype I] {t : I → FinPlace K}

open Prime.PIT

abbrev descend (h' : K ≤ M) := Subgroup.inclusion (GK_antitone h')

theorem descend_at (h' : K ≤ M) (w : ↥(ones M r)) :
    finPlace K (Frobenius.choose w) = w.val.comap (inc h') := by
  rw [← comap_finPlace _ h',Frobenius.chosen]

theorem descend_degree (h' : K ≤ M) (w : ↥(ones M r)) :
    (finPlace K (Frobenius.choose w)).f = 1 := by
  rw [descend_at h']
  exact Primes.downstairs _ w.val (mem_filter.mp w.prop).2

theorem descend_geo (h' : K ≤ M) (hc : Clear M r) (w : ↥(ones M r)) :
    IsGeoFrobK K (Frobenius.choose w) (descend h' (globalFrob hc w)) := by
  let ι := Frobenius.choose w
  let g := (exists_geoFrob r.val).choose
  have he : g ∈ localGal K ι := by
    rw [local_top (hc.below h') ((one_at _).mpr (descend_degree h' w))]
    trivial
  have hr : resCard K ι = r.val := by
    rw [resCard_eq_pow,resDeg_eq_f,descend_degree h' w,pow_one]
  exact (isGeoFrobK_iff ..).mpr ⟨⟨g,he⟩,by rw [hr];exact (exists_geoFrob r.val).choose_spec,rfl⟩

theorem descend_split (h : K ≤ L) [hn : (GKrel K L).Normal] (h' : K ≤ M)
    (hc : Clear M r) (w : ↥(ones M r)) (ha : Clear L r) :
    aboveOne (inc h) (w.val.comap (inc h')) ↔ descend h' (globalFrob hc w) ∈ GKrel K L := by
  rw [← descend_at]
  exact frob_splits_iff h _ ha (descend_degree h' w) (descend_geo h' hc w)

theorem descend_prime (h' : K ≤ M) (hc : Clear M r) (w : ↥(ones M r)) (σ : GK M) (e : ℕ) :
    primeElement (w.val.comap (inc h'))
      (descend h' ((σ⁻¹ * globalFrob hc w * σ)^e)) := by
  rw [← descend_at,map_pow,map_mul,map_mul,map_inv]
  exact primeElement.of_power _ (descend_geo h' hc w) _ e

end Auxiliary
end MRField
#print axioms MRField.Auxiliary.descend_split
#print axioms MRField.Auxiliary.descend_prime

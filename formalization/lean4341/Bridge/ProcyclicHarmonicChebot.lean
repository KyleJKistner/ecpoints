import Bridge.ProcyclicHarmonicPlacement
import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Fixed-field Chebotarev for conjugacy-invariant events

Convert the log-window theorem on embeddings to ordinary primes,
then apply it to any locally constant finite quotient of Gℚ.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open Module

def charge (P : Nat.Primes → Prop) (q : Nat.Primes) :=
  if P q then pWeight q else 0

def Stable {B : Type*} [Group B] (R : B → Prop) :=
  ∀ x g, R (g⁻¹ * x * g) ↔ R x

def portionOf {B : Type*} (R : B → Prop) :=
  (Nat.card {x // R x} : ℝ) / Nat.card B

section Field
variable (K : IntermediateField ℚ QB) [NumberField K] [IsGalois ℚ K]
    (R : Gal(K/ℚ) → Prop) (hr : Stable R)

include hr in
theorem finite_placements {q : Nat.Primes} (h : Unram K q) :
    (∑ g ∈ univ.filter R, ∑ v : FinEmb K q,
      if frobeniusAt v = g then pWeight q else 0) =
    (finrank ℚ K : ℝ) * charge (fun q => R (atPrime K q)) q := by
  rw [sum_comm]
  have all (v : FinEmb K q) :
      (∑ g ∈ univ.filter R, if frobeniusAt v = g then pWeight q else 0) =
        charge (fun q => R (atPrime K q)) q := by
    obtain ⟨g,hg⟩ := conjugate_placement K q h v
    have he : R (frobeniusAt v) ↔ R (atPrime K q) := hg ▸ hr _ g
    simp [charge,he]
  simp_rw [all]
  rw [sum_const,card_univ,NumberField.Embeddings.card,nsmul_eq_mul]


include hr in
theorem fixed :
    LogDensity (charge (fun q => R (atPrime K q))) (portionOf R) := by
  let w (g : Gal(K/ℚ)) (q : Nat.Primes) :=
    ∑ v : FinEmb K q, if frobeniusAt v = g then pWeight q else 0
  let _ : LogChebot := logChebot
  have den := LogDensity.sum (t := univ.filter R) (w := w) (d := fun _ => 1)
    (fun g _ => LogChebot.density g)
  have positive : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  have divided := den.const_mul ((finrank ℚ K : ℝ)⁻¹)
  rw [sum_const,nsmul_eq_mul,mul_one,← div_eq_inv_mul] at divided
  rw [portionOf,IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  refine divided.congr ?_
  filter_upwards [cofinite_unram K] with q hq
  dsimp only [w]
  rw [finite_placements K R hr hq,inv_mul_cancel_left₀ positive]

end Field

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.finite_placements
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.fixed

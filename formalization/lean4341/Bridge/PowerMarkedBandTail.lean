import Bridge.PowerMarkedBands

/-!
# A tail bound using actual marked counts in conductor bands

This formulation uses a one-sided sum of positive excesses. It
does not require a global choice of a distinguished representation
for a field in several bands.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal.Replacement ECPoints.PowerLocal
open ECPoints.Exclusion ECPoints.Global.NorthBridge
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℝ → ℕ)

open ECPoints.PowerLocal.Conditioning

namespace BandFamily
variable {E p k ℓ X} (A : BandFamily E p k ℓ X)

theorem missed_mass [Fintype ↥(MarkedSpace G X)] :
    (mass (unitMass (MarkedSpace G X)) (Cover.missed (A.records odd hG)) : ℝ) =
      prob (A.missed odd hG) := by
  have h : Cover.missed (A.records odd hG) = A.missed odd hG :=
    funext fun φ => propext (A.missed_iff odd hG φ)
  rw [h]
  unfold prob mass unitMass
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,Rat.cast_div,Rat.cast_natCast]

variable (S : Finset Nat.Primes) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)

structure Controlled (C : ℚ) : Prop where
  tests : ∀ i, (A.sectionAt odd i).tests F (T X) S
  fits : ∀ i, (A.sectionAt odd i).fits
  limit : A.total odd ≤ C

include hi covers in
theorem tail {C : ℚ} (control : A.Controlled odd F T S C) (n : ℕ) :
    uniformProb (MarkedSpace G X) (fun φ => n ≤ rankOfMark E p k ℓ φ) ≤
      (13/2 * (C : ℝ)) / 2^n + uniformProb (MarkedSpace G X) (exception F T X) +
      prob (A.missed odd hG) + (A.overrun odd hG : ℝ) := by
  have hf := markedSpace_finite (Patching.marked_kw p odd hG) X
  let := hf.fintype
  have bound := (A.model odd F T).cover_bound (unitMass (MarkedSpace G X))
    (A.records odd hG) (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
    (fun φ => rankOfMark E p k ℓ φ.val) (fun φ => exception F T X φ.val)
    (fun _ _ h => A.retained odd hi hG F T h) (by norm_num : (1:ℚ) ≤ 2) n
  rw [A.excess_eq odd hG F T] at bound
  have moment : (A.model odd F T).moment 2 ≤ 13/2 * C :=
    RankStratum.budget F (T X) odd hi S covers A.w A.pos (A.sectionAt odd)
      control.tests control.fits control.limit
  have realBound := (Rat.cast_le (K := ℝ)).mpr bound
  have realMoment := (Rat.cast_le (K := ℝ)).mpr moment
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] at realBound realMoment
  rw [unit_event hf,unit_event hf,← A.missed_mass odd hG]
  exact realBound.trans (by gcongr; exact le_rfl)

end BandFamily
end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.BandFamily.tail

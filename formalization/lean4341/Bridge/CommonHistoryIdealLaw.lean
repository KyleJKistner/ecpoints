import Bridge.PowerLOSUniform
import Bridge.PowerReplacementRationalScale

/-!
# Conditional law with scalar prime ideal counts over cyclic fixed fields

The sparse exceptional-field input is unchanged.  For each admissible
ambient field only the unit-character count is required on the fixed
fields of cyclic subgroups.  No estimate for a single nontrivial
Frobenius conjugacy class is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
namespace ECPoints.Conductor.HaarFinite
open ECPoints.Exclusion ECPoints.Exclusion.PrimeIdeals
open Selmer.Support Module NumberField Filter
open ECPoints.Conductor ECPoints.PowerLocal
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open scoped Topology Classical

structure IdealLaw (D : ℕ) where
  bad : IntermediateField ℚ QB → Prop
  exceptional : IntermediateField ℚ QB → Prop
  beta : IntermediateField ℚ QB → ℝ
  sparse : Sparse.LOS D (Sparse.epsilon D) bad
  quad : ∀ J, exceptional J → finrank ℚ J = 2
  lt : ∀ J, exceptional J → beta J < 1
  A : ℕ
  C : ℝ
  c : ℝ
  H : ℝ
  K : ℝ
  K_nonneg : 0 ≤ K
  C_pos : 0 < C
  c_pos : 0 < c
  count : ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    finrank ℚ L ≤ D → ∀ t : ℝ, H ≤ t →
    (Real.log (3 * (discr L).natAbs)) ^ A < t →
    (∀ J : IntermediateField ℚ QB, ∀ [NumberField J] [IsGalois ℚ J], J ≤ L → bad J →
      C * Real.log (3 * (discr J).natAbs) ^ 2 ≤ Real.log t ∧
      (exceptional J → 1 / (40 * Real.sqrt (Real.log t)) ≤ 1 - beta J)) →
    CyclicIdeals L t (K * rate c t)

namespace IdealLaw
variable {D : ℕ} (W : IdealLaw D) (S : Finset Nat.Primes) (hD : 2 ≤ D)

def family := Sparse.family D S W.bad hD W.sparse

def factor : ℝ := (D : ℝ)^2 * PrimeIdeals.loss 2 S W.K

theorem factor_nonneg : 0 ≤ W.factor S :=
  mul_nonneg (sq_nonneg _) (loss_nonneg _ _ W.K_nonneg)

def error (t : ℝ) := W.factor S * rate W.c t

theorem uniform
    (M : ℕ → IntermediateField ℚ QB)
    (fin : ∀ n, NumberField (M n)) (gal : ∀ n, IsGalois ℚ (M n)) (g : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ n < g, ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X ^ 2 →
      ¬hit (W.family S hD) (Limits.threshold X) P →
      ∀ t : ℝ, Selected.lower X ≤ t →
      ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
        finrank ℚ L ≤ D →
        (∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → J ≤ M n) →
        (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ L →
          Discriminant.radical S J ∣ P ∧
          (discr J).natAbs ≤ RationalLaw.supportBound D S * (Discriminant.radical S J)^D) →
        RationalError L t (W.error S t) := by
  obtain ⟨H₀,hgap⟩ := eventually_atTop.mp
    (ClassCount.fixed_gap W.exceptional W.beta M fin gal g W.lt)
  have hB : 0 < RationalLaw.supportBound D S := RationalLaw.supportBound_pos S
  filter_upwards [PrimeIdeals.transfer_rate W.c,Limits.test_field (D:=D) (by omega) hB W.A,
    Limits.subfield W.C_pos, Limits.lower_top.eventually_ge_atTop H₀,
    Limits.lower_top.eventually_ge_atTop W.H, Limits.lower_top.eventually_gt_atTop 0]
    with X rate' main small g0 gh gx
  intro n hn P hp hx safe t ht L _ _ hd descent support
  apply (rate' t ht D 2 S W.K L hd P hp hx (support L le_rfl).1).1
  apply W.count L hd t (gh.trans ht)
  · obtain ⟨hdiv,hd'⟩ := support L le_rfl
    exact main t ht P _ hx (Int.natAbs_pos.mpr (discr_ne_zero L))
      (hd'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hp hdiv) _)))
  · intro J _ _ hJ hb
    have hlt := Sparse.subfield_small D S W.bad hD W.sparse safe hd hJ hb (support J hJ).1
    exact ⟨small t ht _ (Int.natAbs_pos.mpr (discr_ne_zero J)) hlt,
      fun e => hgap t (g0.trans ht) n hn L descent J hJ (W.quad J e) e⟩


#print axioms uniform
end IdealLaw
end ECPoints.Conductor.HaarFinite

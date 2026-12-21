import Bridge.PowerLOSClass

/-!
# Uniform class counts on the screened conductor support

The support product may be as large as the product of two conductors.
The same exceptional set works at both ends of every interval and
simultaneously for all tests of the fixed degree bound.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
namespace ECPoints.Exclusion
open Selmer.Support Module NumberField Filter
open ECPoints.Conductor ECPoints.PowerLocal
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open scoped Topology Classical

namespace RationalLaw

theorem uniform {D : ℕ} (W : RationalLaw D) (S : Finset Nat.Primes) (hD : 2 ≤ D)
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
          (discr J).natAbs ≤ supportBound D S * (Discriminant.radical S J)^D) →
        ∀ R : Gal(L/ℚ) → Prop, Stable R → PrimeError L R t (W.error t) := by
  obtain ⟨H₀,hgap⟩ := eventually_atTop.mp
    (ClassCount.fixed_gap W.exceptional W.beta M fin gal g W.lt)
  have hB : 0 < supportBound D S := supportBound_pos S
  filter_upwards [Limits.test_field (D:=D) (by omega) hB W.A,
    Limits.subfield W.C_pos, Limits.lower_top.eventually_ge_atTop H₀,
    Limits.lower_top.eventually_ge_atTop W.H, Limits.lower_top.eventually_gt_atTop 0]
    with X main small g0 gh gx
  intro n hn P hp hx safe t ht L _ _ hd descent support R stable
  have tpos := gx.trans_le ht
  unfold error
  apply ClassCount.event L R t (by positivity) hd stable
  apply W.count L hd t (gh.trans ht)
  · obtain ⟨hdiv,hd'⟩ := support L le_rfl
    exact main t ht P _ hx (Int.natAbs_pos.mpr (discr_ne_zero L))
      (hd'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hp hdiv) _)))
  · intro J _ _ hJ hb
    have hlt := Sparse.subfield_small D S W.bad hD W.sparse safe hd hJ hb (support J hJ).1
    exact ⟨small t ht _ (Int.natAbs_pos.mpr (discr_ne_zero J)) hlt,
      fun e => hgap t (g0.trans ht) n hn L descent J hJ (W.quad J e) e⟩

end RationalLaw
end ECPoints.Exclusion
#print axioms ECPoints.Exclusion.RationalLaw.uniform

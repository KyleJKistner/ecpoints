import Bridge.CommonHistoryIdealLaw
import Bridge.PowerReplacementSparseLoss
import Bridge.PowerReplacementSparseTests
import Bridge.PowerReplacementRationalMode

/-!
# A single ideal-count law covers all the splitting and silent fields

The ambient bound D may be strictly larger than the bound required by
this family. There is no change of exceptional predicate, support family,
or degree threshold when enlarging the bound.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7600
set_option synthInstance.maxHeartbeats 180000

namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion ECPoints.Exclusion.PrimeIdeals
open Module NumberField Selmer.Support

theorem support_mono (T : PrimeSet) {d D a : ℕ} (hd : d ≤ D) (ha : 0 < a) :
    RationalLaw.supportBound d T * a^d ≤ RationalLaw.supportBound D T * a^D := by
  unfold RationalLaw.supportBound
  have h : 0 < D.factorial * ∏ q ∈ T, q.val :=
    Nat.mul_pos (Nat.factorial_pos _) (Finset.prod_pos fun q _ => q.property.pos)
  exact Nat.mul_le_mul
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.factorial_le hd)) _).trans
      (Nat.pow_le_pow_right h hd))
    (Nat.pow_le_pow_right ha hd)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
    (F : BadFields U good) (cutoff : ℝ → ℕ)
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
local notation "S₀" => (Singleton.singleton p ∪ T : PrimeSet)
local notation "D₀" => commonDegree E p g

def RationalTests (c K X : ℝ) : Prop :=
  ∀ n : ℕ, p.val^(n+1) ≤ g →
  ∀ P : ℕ, 0 < P → (P : ℝ) ≤ X → ¬ hit F (cutoff X) P →
  ∀ t : ℝ, Selected.lower X ≤ t →
  ∀ L : IntermediateField ℚ QB, ∀ [NumberField L] [IsGalois ℚ L],
    finrank ℚ L ≤ (D₀) →
    (∀ J : IntermediateField ℚ QB, J ≤ L → finrank ℚ J = 2 → J ≤ lower E p n) →
    (∀ J : IntermediateField ℚ QB, ∀ [NumberField J], J ≤ L →
      Discriminant.radical (S₀) J ∣ P ∧
      (discr J).natAbs ≤ RationalLaw.supportBound (D₀) (S₀) *
        (Discriminant.radical (S₀) J)^(D₀)) →
    RationalError L t (K * Tame.Thin.allowance c X t - (S₀).card)

include odd hi in
theorem rational_tests {D : ℕ} (cap : commonDegree E p g ≤ D) (W : IdealLaw D) :
    ∃ c K : ℝ, 0 < c ∧ c ≤ 1/2 ∧ 0 ≤ K ∧
      ∀ᶠ X : ℝ in atTop, RationalTests E p T g
        (W.family (S₀) ((le_max_left 2 _).trans cap)) Limits.threshold c K X := by
  have hd : 2 ≤ D := (le_max_left _ _).trans cap
  obtain ⟨c,hc,hc',K,hK,hab⟩ :=
    Sparse.absorb ⌈W.factor (S₀)⌉₊ (S₀).card W.c_pos
  refine ⟨c,K,hc,hc',hK,?_⟩
  have hu := W.uniform (S₀) hd (lower E p) (fun n => (lower_galois E p n).1)
    (fun n => (lower_galois E p n).2) g
  filter_upwards [hu,hab,eventually_ge_atTop (1 : ℝ)] with X h a hx
  intro n hn P hp hP safe t ht L _ _ dim quad support R stable gen
  have hl : n < g := (common_degree E p n odd hi hn).1
  have num : W.error (S₀) t ≤ K * Tame.Thin.allowance c X t - (S₀).card := by
    have nn : 0 ≤ rate W.c t := mul_nonneg ((Real.exp_pos _).le.trans ht) (Real.exp_pos _).le
    exact (mul_le_mul_of_nonneg_right (Nat.le_ceil _) nn).trans
      (le_sub_iff_add_le.mpr (a t ht))
  apply le_trans _ num
  apply h n hl P hp (hP.trans (le_self_pow₀ hx (by decide))) safe t ht L
    (dim.trans cap) quad _ R stable gen
  intro J _ le
  obtain ⟨h₁,h₂⟩ := support J le
  exact ⟨h₁,h₂.trans (support_mono _ cap (Nat.pos_of_dvd_of_pos h₁ hp))⟩

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.support_mono
#print axioms ECPoints.PowerLocal.Replacement.Split.RationalTests
#print axioms ECPoints.PowerLocal.Replacement.Split.rational_tests

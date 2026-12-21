import Bridge.ProcyclicHarmonicApplication
import Bridge.HaarFiniteInertiaCount

/-!
# Inertia and width frequencies on the marked space

This is the first count of eq. (abelian-counts). It applies to the
entire conductor away from S₀, including primes outside the central
range, and uses the original conductor bound X in the normalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 6400

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    {C : Subgroup G} (hC : C ∈ cyclicSubgroups G)
    {n : ℕ} (order : Nat.card C = p.val^(n+1))

omit [Nontrivial G] in
theorem inertia_profile (S : PrimeSet) (C : Subgroup G) (d : ℕ) :
    inertiaLabels S C (fun q => MarkedData.width E p q = d) = profile E p S C d := by
  funext q
  ext g
  simp only [inertiaLabels,profile,Finset.mem_filter]

theorem scale_eq : ECPoints.Conductor.HaarFinite.Tame.scale = scale := rfl

include hp hG hC order in
theorem marked_full_count (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun X => prob (fun φ : ↥(MarkedSpace G X) =>
      δ ≤ |inertiaCount ({p} ∪ T) C (fun q => MarkedData.width E p q = d) φ.val /
        scale X - rate E p n d|)) atTop (𝓝 0) := by
    rw [← scale_eq]
    refine marked_frequency p T hp hG (fun q => MarkedData.width E p q = d) hC
      (I := band lower) ?_ ?_ δ hd
    · rw [scale_eq]
      exact lower_iff
    · rw [inertia_profile]
      intro ε he
      rw [scale_eq]
      exact full_count E p ({p} ∪ T) hC order d he

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.marked_full_count

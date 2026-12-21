import Bridge.ProcyclicTiltSiteTail
import Bridge.ProcyclicTiltTight

/-!
# Tightness from first-site total variation and original-cell exposure
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} {C : Subgroup G} (φ : ↥(MarkedSpace G X))
    (A : Box.Silent X (reduced S (markedCoordinates p hp hG φ)) (MarkedData.width E p) C)

local notation "f₀" => markFiber p S hp hG φ A
local notation "J₀" => activeSites E p S hp hG d π φ

open Margin ECPoints.PowerLocal.Conditioning ECPoints.Conductor.Primitive
open ECPoints.Global.RelativeVariety

/-- The two exceptional sets here are measured under the original law. -/
structure Input (X ε : ℝ) where
  [finite : Fintype ↥(MarkedSpace G X)]
  Y : Type
  record : ↥(MarkedSpace G X) → Y
  good : ↥(MarkedSpace G X) → Prop
  loss : prob (fun y => ¬ Original p d π E S hp hG record good y) +
     prob (fun y => ¬ good y) < ε

def Histories : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, Nonempty (Input p d π E S hp hG X ε)

include hG hb in
theorem tight_of_tv [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    (tests : Histories p d π E S hp hG)
    (C : Subgroup G) (δ : ℝ)
    (tv : ∀ ε : ℝ, 0 < ε → rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬SiteSuccess E p S hp hG d π C δ ε X φ)) :
    TightAt π (family E p d hp π) := by
  intro ε hε
  change ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ => D < dimension π (family E p d hp π) φ) < ε
  have err : 0 < ε/5 := by positivity
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt ((8:ℝ) / (ε/5)) (by norm_num : (1:ℝ) < 3/2)
  have hs : (8:ℝ)/(3/2)^(D+1) < ε/5 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < (3/2)^(D+1)),mul_comm (ε/5)]
    exact (div_lt_iff₀ err).mp
      (hD.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ D)))
  let _ : Nontrivial (Sampling.Cyclic p (d+1)) := target_nontrivial p d
  have rej := rejected_small p d π E S hp hG (fixedCost p E S) sur hf
    (Slope.fixed (marked_top p hp hG) ((c₃ E p + S.card * 2 : ℕ) : ℝ))
    (div_nonneg (alpha_pos π p sur).le (by norm_num))
  have hh := tv (ε/5) err
  unfold rare at hh
  refine ⟨D,?_⟩
  filter_upwards [tests _ err, rej.eventually (gt_mem_nhds err),
    hh.eventually (gt_mem_nhds err)] with X hx hr hv
  let I := hx.some
  let _ := I.finite
  have h := marked p d π E S hp hG hb I.record I.good sur C δ (ε/5) err (D+1)
  simp_rw [← dimension_mark p d π E hp hi] at h
  exact h.trans_lt (by linarith only [hs,hr,hv,I.loss])

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.Histories
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.tight_of_tv

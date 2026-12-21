import Bridge.ProcyclicTiltApprox
import Bridge.PowerTight

/-!
# Tightness on the actual marked primitive family, from averaged row errors

The envelope bound may depend on the requested accuracy. Only the
slot tests and resampling comparison remain as family inputs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))

local notation "M" => Sampling.Cyclic p (d+1)

open ECPoints.Conductor ECPoints.Statement ECPoints.Global.NorthBridge
open ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North Module
attribute [local instance] isGalois_fixedField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet) (T : Set Nat.Primes)
   (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open Margin ECPoints.PowerLocal.Conditioning ECPoints.Conductor.Primitive
open ECPoints.Conductor.HaarFinite ECPoints.Global.RelativeVariety

variable (F : Margin.Mark G → ℝ)

local notation "μ₀" => marked_filter p hp hG

include hG in
theorem rejected_small [Nontrivial G] (sur : Function.Surjective π)
    (hf : Function.Surjective (residual E p).asGroupHom)
    {r : ℝ} (loss : Slope (μ₀) markedScale F r) (tiny : r ≤ alpha π p / 100) :
    Tendsto (fun X : ℝ => prob (rejected p d π E S F (X := X))) atTop (𝓝 0) := by
  let _ : Nontrivial (Sampling.Cyclic p (d+1)) := target_nontrivial p d
  obtain ⟨all,chosen⟩ := marked_freq E p S hp hG
  obtain ⟨h₁,h₂⟩ := all.full π hG hp hf
  rw [one_mul] at h₁ h₂
  have w : Narrow (μ₀) markedScale (Margin.volume π (allWidths E p S) 1)
      (Margin.volume π (allWidths E p S) 2) (Margin.volume π (retainedWidths E p S) 1)
      (alpha π p) (secondAlpha π p) := by
    refine ⟨alpha_pos π p sur,second_le π sur hp,h₁,h₂,?_⟩
    simpa only [div_mul_eq_mul_div] using (chosen.full π hG hp hf).1
  have top := marked_top p hp hG
  have ok := (top.eventually_gt_atTop 0).and (paid w top loss tiny)
  exact (marked_event p hp hG (fun a => 0 < markedScale a ∧
    narrowEvent E p S π F a)).mp ok

/-- An absolute envelope for fixed accuracy, with all error terms
in the units of the original marked sample. -/
def Estimates (hp : 3 ≤ p.val) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
    ∀ᶠ X : ℝ in atTop, Nonempty (Comparison p d π E S hp F X B ε)

include hp in
theorem dimension_mark (hi : (residual E p).IsIrreducible) {X : ℝ}
    (y : ↥(MarkedSpace G X)) :
    dimension π (family E p d hp π) y.val = markedRank p d π E y := by
  rw [dimension_eq E p d hp hi,markedRank,stage_end]
  rfl

include hG in
theorem tight_with [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    {r : ℝ} (loss : Slope (μ₀) markedScale F r) (tiny : r ≤ alpha π p / 100)
    (estimates : Estimates p d π E S F hp) :
    TightAt π (family E p d hp π) := by
  intro ε hε
  change ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ => D < dimension π (family E p d hp π) φ) < ε
  have err : 0 < ε/3 := by positivity
  obtain ⟨B,hB,cmp⟩ := estimates (ε/3) err
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt (B*8 / (ε/3))
    (by norm_num : (1:ℝ) < 3/2)
  have hs : B * (8/(3/2)^(D+1)) < ε/3 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ) < (3/2)^(D+1)),mul_comm (ε/3)]
    exact (div_lt_iff₀ err).mp
      (hD.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ D)))
  refine ⟨D,?_⟩
  filter_upwards [cmp,(rejected_small p d π E S hp hG F sur hf loss tiny).eventually
    (gt_mem_nhds err)] with X hX hb
  have h := Comparison.tail p d π E S hp hG F X B (ε/3) hX.some sur (D+1)
  simp_rw [← dimension_mark p d π E hp hi] at h
  exact h.trans (by linarith only [hb,hs])

include hG in
theorem tight [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    (loss : Slope (μ₀) markedScale F 0)
    (estimates : Estimates p d π E S F hp) :
    TightAt π (family E p d hp π) := by
  let _ : Nontrivial (Sampling.Cyclic p (d+1)) := target_nontrivial p d
  exact tight_with p d π E S hp hG F sur hi hf loss
    (div_nonneg (alpha_pos π p sur).le (by norm_num)) estimates

/-- One deterministic allowance works for every cutoff. -/
def quota (a : Margin.Mark G) : ℝ :=
  ((c₃ E p + S.card * 2 : ℕ) : ℝ) + alpha π p / 100 * markedScale a

include hG in
theorem tight_quota [Nontrivial G] (sur : Function.Surjective π)
    (hi : (residual E p).IsIrreducible)
    (hf : Function.Surjective (residual E p).asGroupHom)
    (estimates : Estimates p d π E S (quota p d π E S) hp) :
    TightAt π (family E p d hp π) := by
  have top := marked_top p hp hG
  refine tight_with p d π E S hp hG _ sur hi hf ?_ le_rfl estimates
  unfold quota
  simpa only [zero_add] using
    (Slope.fixed top ((c₃ E p + S.card * 2 : ℕ) : ℝ)).add
      (Slope.linear top (alpha π p / 100))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.rejected_small
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Estimates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.dimension_mark
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.tight_with

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.tight
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.tight_quota

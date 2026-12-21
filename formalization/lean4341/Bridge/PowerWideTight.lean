import Bridge.PowerWideLaw
import Bridge.PowerProfile
import Bridge.PowerTight

/-!
# Width-two approximation on the marked sample

The comparison is required only for events of the retained local profile.
Each block can be discarded on its original weight. Its local labels
can be realized by distinct global characters at each step.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Global.RelativeVariety
open ECPoints.PowerLocal Selmer.Support
open Filter Topology HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G]
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))

structure WideApprox (X ε : ℝ) where
  ι : Type
  [finite : Fintype ι]
  blocks : ι → WideBlock E p k
  weight : (∑ i, (blocks i).weight) ≤ 1
  loss : ((∑ i, (blocks i).lost : ℚ) : ℝ) < ε
  labels : ∀ i, (blocks i).Ω → LocalProfile E p k
  endpoint : ∀ i ω, profileDim E p k (labels i ω) = (blocks i).height (blocks i).m ω
  compare : ∀ F : LocalProfile E p k → Prop,
    uniformProb (MarkedSpace G X) (fun φ => F (profileOf E p k (ℓ.comp φ.1))) ≤
      ((∑ i, mass (blocks i).μ (F ∘ labels i) : ℚ) : ℝ) + ε

attribute [instance] WideApprox.finite

variable {E p k ℓ} {X ε : ℝ}
include odd in
theorem WideApprox.bound (b : WideApprox E p k ℓ X ε) (n : ℕ) :
    uniformProb (MarkedSpace G X) (fun φ => n ≤ profileDim E p k (profileOf E p k (ℓ.comp φ.1))) <
      13/2/2^n + 2*ε := by
  have cmp := b.compare (fun a => n ≤ profileDim E p k a)
  have rank (i) : mass (b.blocks i).μ ((fun a => n ≤ profileDim E p k a) ∘ b.labels i) =
      (b.blocks i).upper n := by
    unfold WideBlock.upper
    congr 1
    funext ω
    rw [Function.comp_apply,b.endpoint]
  simp_rw [rank] at cmp
  have h : (∑ i, (b.blocks i).upper n) ≤ (∑ i,(b.blocks i).lost) + 13/2 / 2^n := by
    refine (mixed_bound odd b.blocks n).trans (add_le_add_right
      (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left b.weight (by norm_num : (0:ℚ) ≤ 13/2)
  have cast : ((∑ i, (b.blocks i).upper n : ℚ):ℝ) ≤
      ((∑ i, (b.blocks i).lost : ℚ):ℝ) + 13/2/2^n := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr h
  linarith only [cmp,cast,b.loss]

variable (E p k ℓ)

def WideCounts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, Nonempty (WideApprox E p k ℓ X ε)

include hi in
theorem tight_of_wide (h : WideCounts E p k ℓ) :
    TightAt ℓ (family E p k odd ℓ) := by
  intro ε hε
  change ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ => D < dimension ℓ (family E p k odd ℓ) φ) < ε
  simp_rw [dimension_profile E p k odd hi]
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt ((13/2:ℝ) / (ε/2)) (by norm_num : (1:ℝ) < 2)
  have hs : 13/2 / (2:ℝ)^(D+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^(D+1)),mul_comm]
    exact (div_lt_iff₀ (half_pos hε)).mp
      (hD.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ D)))
  refine ⟨D,?_⟩
  filter_upwards [h (ε/4) (by positivity)] with X hx
  exact (hx.some.bound odd (D+1)).trans (by linarith only [hs])

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.WideApprox.bound
#print axioms ECPoints.Conductor.Primitive.tight_of_wide

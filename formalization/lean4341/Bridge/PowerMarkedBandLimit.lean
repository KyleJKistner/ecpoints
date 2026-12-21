import Bridge.PowerMarkedBandTail

/-!
# Width-two tightness with overlapping conductor bands

The hypothesis asks for a cover by actual projected inertia and
Frobenius readings. The missing mass and one-sided atom excess are
measured on the original space, including the surjectivity restriction.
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

variable (S : Finset Nat.Primes) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)

def BandCounts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℚ, ∀ᶠ X : ℝ in atTop, ∃ A : BandFamily E p k ℓ X,
    A.Controlled odd F T S C ∧ prob (A.missed odd hG) + (A.overrun odd hG : ℝ) < ε

variable [Nontrivial G]
include hi covers in
theorem tight_of_bands (ht : Tendsto T atTop atTop)
    (h : BandCounts E p k odd hG ℓ F T S) :
    TightAt ℓ (family E p k odd ℓ) := by
  intro ε hε
  change ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ => D < dimension ℓ (family E p k odd ℓ) φ) < ε
  simp_rw [dimension_profile E p k odd hi]
  have hsmall : 0 < ε/3 := by positivity
  obtain ⟨C,hC⟩ := h (ε/3) hsmall
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((13/2 * (C : ℝ))/(ε/3))
    (by norm_num : (1:ℝ) < 2)
  have hs : (13/2 * (C : ℝ)) / 2^(n+1) < ε/3 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^(n+1)),mul_comm (ε / 3)]
    exact (div_lt_iff₀ hsmall).mp
      (hn.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)))
  refine ⟨n,?_⟩
  have hbad := (Exclusion.marked F p odd hG T ht).eventually (gt_mem_nhds hsmall)
  filter_upwards [hC,hbad] with X hx hb
  obtain ⟨A,ha,he⟩ := hx
  change uniformProb (MarkedSpace G X) (exception F T X) < ε/3 at hb
  exact (A.tail odd hi hG F T S covers ha (n+1)).trans_lt (by linarith only [hs,hb,he])

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.tight_of_bands

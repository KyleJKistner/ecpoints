import Bridge.PowerScreen
import Bridge.PowerMarkedPresentation
import Bridge.HaarFiniteFamily
import Bridge.CyclicExpMoments

/-!
# Tightness on the original marked sample from finite exposure counts

At each cutoff the survivor predicate records every exceptional history.
The probability bound uses the original sample, without conditioning on
survival. The only input is a partition with the specified frequencies
and small total discarded mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 3600000
namespace ECPoints.Conductor.Primitive
open ECPoints.Drift ECPoints.Statement ECPoints.Global.RelativeVariety
open Filter Topology HaarFinite
open scoped Classical

variable {Ω : Type*}

theorem uniform_rate {S : Set Ω} (hs : S.Finite) (P : Ω → Prop) :
    uniformProb S P = (rate hs.toFinset P : ℝ) := by
  rw [uniformProb_eq_finset_card_div hs]
  simp only [rate, mass, Rat.cast_div, Rat.cast_natCast]

def CountInput (S : ℝ → Set Ω) (r : Ω → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∃ (hs : (S X).Finite) (good : Ω → Prop),
      Screened r good hs.toFinset ∧ uniformProb (S X) (fun x => ¬ good x) < ε

theorem screened_bound {S : Set Ω} {r : Ω → ℕ} {good : Ω → Prop} (hs : S.Finite)
    (H : Screened r good hs.toFinset) (n : ℕ) :
    uniformProb S (fun x => n ≤ r x) ≤
      69/5 / 2^n + uniformProb S (fun x => ¬ good x) := by
  rw [uniform_rate hs,uniform_rate hs]
  simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr (H.unconditional n)

theorem CountInput.tight {S : ℝ → Set Ω} {r : Ω → ℕ} (H : CountInput S r)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ᶠ X : ℝ in atTop, uniformProb (S X) (fun x => D < r x) < ε := by
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt ((69/5:ℝ) / (ε/2)) (by norm_num : (1:ℝ) < 2)
  have hs : 69/5 / (2:ℝ)^(D+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^(D+1)),mul_comm]
    exact (div_lt_iff₀ (half_pos hε)).mp
      (hD.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ D)))
  refine ⟨D,?_⟩
  filter_upwards [H _ (half_pos hε)] with X hx
  obtain ⟨f,g,h,b⟩ := hx
  exact (screened_bound f h (D+1)).trans_lt ((add_lt_add hs b).trans_eq (add_halves ε))

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G]
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1))))

def Counts : Prop :=
  CountInput (MarkedSpace G) (fun φ => number E p k (ℓ.comp φ.val))

include hi in
theorem tight_of_counts (h : Counts E p k ℓ) :
    TightAt ℓ (family E p k odd ℓ) := by
  intro ε hε
  change ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ => D < dimension ℓ (family E p k odd ℓ) φ) < ε
  simp_rw [dimension_eq E p k odd hi]
  exact CountInput.tight h ε hε

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.screened_bound
#print axioms ECPoints.Conductor.Primitive.tight_of_counts

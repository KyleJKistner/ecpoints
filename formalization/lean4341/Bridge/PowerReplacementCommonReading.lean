import Bridge.PowerReplacementCommonLaw
import Bridge.PowerReplacementSparsePlaced
import Bridge.PowerThinReadings

/-!
# The rational-event estimate at both types of endpoint

The coprime-image comparison asks only for identity classes. The
silent-pivot count also works for the full image because its actual
predicate is invariant under changing generators.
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
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
    (F : BadFields U good) (cutoff : ℝ → ℕ)
    (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {n P i : ℕ} {L : IntermediateField ℚ QB} {c K X : ℝ}
local notation "S₀" => (Singleton.singleton p ∪ T : PrimeSet)
local notation "D₀" => commonDegree E p g


include hb odd hi in
theorem identity_of_rational (hx : 1 < X) (h : RationalTests E p T g F cutoff c K X) :
    IdentityEstimate E p T g F cutoff c K X := by
  intro a ha P hp hu safe j hj t ht L _ _ tested
  obtain ⟨_,hl,_⟩ := segment hx hj ht
  obtain ⟨_,_,hd,hq,hs⟩ := Tested.hypotheses E p T g hb odd hi ha tested
  exact h a ha P hp hu safe t hl L hd hq hs _ (identity_stable L) Pivot.identity_generators

variable {G : Type} [CommGroup G] [Fintype G] (k : ℕ) (ℓ : G →* Sampling.Cyclic p (k+1))
    {C : Subgroup G} (H : InertiaType ℓ C n k) (hk : k ≤ n)
open IntermediateField

include hb odd hi H hk in
theorem reading_of_rational (hn : p.val^(n+1) ≤ g) (hx : 1 < X)
    (h : RationalTests E p T g F cutoff c K X) :
    PrimeCountEstimates E p T k ℓ F cutoff C n c (Pivot.cost p n * K) X := by
  intro B pos _ bound safe j hj t ht
  obtain ⟨ht₀,hl,_⟩ := segment hx hj ht
  let P := ∏ q ∈ B, q.val
  let r := K * Tame.Thin.allowance c X t - (S₀).card
  have hp : 0 < P := Finset.prod_pos fun q _ => q.property.pos
  have hP : ∀ q ∈ B, q.val ∣ P := fun _ hq => Finset.dvd_prod_of_mem _ hq
  have hd := (common_degree E p n odd hi hn).2.2 k hk
  have field (u : Nat.Primes → ℕ) (L : IntermediateField ℚ QB)
      [NumberField L] [IsGalois ℚ L] (le : L ≤ Mode.field p (k+1) B u (Kummer.linearField E p n)) :
      RationalError L t r :=
    h n hn P hp bound safe t hl L ((Pivot.subfield_bound E p k n B hk u le).trans hd)
      (fun _ hj => Pivot.absolute_quadratic E p k n B hk u odd (hj.trans le))
      (fun _ _ hj => Pivot.mode_support E p k n B hk u (S₀) hb hP hd (hj.trans le))
  have h₁ : Pivot.ProgressError p n t r := by
    let _ := Pivot.progress_number p n
    let _ := (cut_galois _ (level_lc p n)).2
    exact field 0 _ (Pivot.progression_le E p k n B 0) _
      (Pivot.progress_stable p n) Pivot.identity_generators
  have h₂ (u : Nat.Primes → ℕ) : Pivot.ModeError E p k n B hk u t r := by
    let _ := Pivot.mode_number E p k n B u
    let _ := Pivot.mode_galois E p k n B hk u
    let _ : Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n)) :=
      (Pivot.mode_galois E p k n B hk u).2
    exact field u _ le_rfl _ (Pivot.event_stable E p k n B hk u)
      (Pivot.event_generators E p k n B hk u)
  have raw := Pivot.prime_of_galois E p k n B hk (S₀) hb
    (fun q hq => (pos q hq).2) (fun q hq => (pos q hq).1) odd ht₀ ℓ H h₁ h₂
  unfold r at raw
  rwa [sub_add_cancel,← mul_assoc] at raw

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.identity_of_rational
#print axioms ECPoints.PowerLocal.Replacement.Split.reading_of_rational

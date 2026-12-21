import Bridge.PowerReplacementSparseTests

/-!
# Identity-class estimates suffice for both coprime tests

The common allowance pays for all progressions and all individual mode fields.
Subtracting two splitting counts costs a factor two, uniformly in the size
of the set of label places.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1420000
set_option maxRecDepth 6700
set_option synthInstance.maxHeartbeats 135000
namespace ECPoints.PowerLocal.Replacement.Split
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion
open Module NumberField Selmer.Support
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
    (F : BadFields U good) (cutoff : ℝ → ℕ)
    (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    {n P i : ℕ} {L : IntermediateField ℚ QB} {c K X : ℝ}
local notation "S₀" => (Singleton.singleton p ∪ T : PrimeSet)
local notation "D₀" => commonDegree E p g

include hb odd hi in
theorem bounds_of_identity (hx : 1 < X) (h : IdentityEstimate E p T g F cutoff c K X) :
    PrimeCountBounds F (cutoff X) T X E p g c (((D₀) : ℝ) * K) := by
  intro j hj he a ha P hp hu safe L hL t ht
  obtain ⟨ht₀,_,_⟩ := segment hx hj ht
  have nothit : ¬ hit F (cutoff X) P := by
    rintro ⟨u,hu',hd',hdv⟩
    exact safe u hu' hd' hdv
  have tested : Tested E p T a P j X L := .inl ⟨he,hL⟩
  obtain ⟨_,_,deg,_,_⟩ := Tested.hypotheses E p T g hb odd hi ha tested
  have e := h a ha P hp hu nothit j hj t ht L tested
  simpa only [sub_add_cancel,mul_assoc] using cumulative_error p T L ht₀ deg e

variable {G : Type} [CommGroup G] [Fintype G] (k : ℕ) (ℓ : G →* Sampling.Cyclic p (k+1))
    {C : Subgroup G} (H : InertiaType ℓ C n k) (hk : k ≤ n)

include hb odd hi hd H hk in
theorem reading_of_identity (hn : p.val^(n+1) ≤ g) (hx : 1 < X)
    (h : IdentityEstimate E p T g F cutoff c K X) :
    PrimeCountEstimates E p T k ℓ F cutoff C n c (Pivot.cost p n * (2 * K)) X := by
  intro B pos size bound safe j hj t ht
  obtain ⟨ht₀,_,_⟩ := segment hx hj ht
  let P := ∏ q ∈ B, q.val
  let r := K * Tame.Thin.allowance c X t - (S₀).card
  have hp : 0 < P := Finset.prod_pos fun q _ => q.property.pos
  have test (u : Nat.Primes → ℕ) (L : IntermediateField ℚ QB)
      [NumberField L] [IsGalois ℚ L]
      (e : L = cut (level p n) ∨ L = Mode.field p (k+1) B u (cut (level p n)) ∨
        L = Mode.field p (k+1) B u (Kummer.linearField E p n)) :
      PrimeError L (fun z => z = 1) t r :=
    h n hn P hp bound safe j hj t ht L (.inr ⟨k,hk,B,pos,size,rfl,u,e⟩)
  have progress : Pivot.ProgressError p n t (r + r + (S₀).card) := by
    let _ := Pivot.progress_number p n
    let _ := (cut_galois _ (level_lc p n)).2
    have h₀ := test 0 (cut (level p n)) (.inl rfl)
    have hr : 0 ≤ r := (abs_nonneg _).trans h₀
    exact le_trans h₀ (by linarith [Nat.cast_nonneg (α := ℝ) (S₀).card])
  have mode (u : Nat.Primes → ℕ) :
      Pivot.ModeError E p k n B hk u t (r + r + (S₀).card) := by
    let _ := Pivot.radical_number p k n B u
    let _ := Pivot.radical_galois p k n B hk u
    let _ := Pivot.mode_number E p k n B u
    let _ := Pivot.mode_galois E p k n B hk u
    exact Pivot.mode_of_splitting E p k n B hk u (S₀) hb odd hi hd
      (test u _ (.inr (.inl rfl))) (test u _ (.inr (.inr rfl)))
  have raw := Pivot.prime_of_galois E p k n B hk (S₀) hb
    (fun q hq => (pos q hq).2) (fun q hq => (pos q hq).1) odd ht₀ ℓ H progress mode
  rw [show Pivot.cost p n * (r + r + (S₀).card + (S₀).card) =
      Pivot.cost p n * (2 * K) * Tame.Thin.allowance c X t by unfold r; ring] at raw
  exact raw

end ECPoints.PowerLocal.Replacement.Split

#print axioms ECPoints.PowerLocal.Replacement.Split.bounds_of_identity
#print axioms ECPoints.PowerLocal.Replacement.Split.reading_of_identity

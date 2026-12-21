import Bridge.PowerThinFields

/-!
# A single bounded Galois estimate also controls silent-site readings

Every mode uses one radical. The implied constant depends on the
inertia height and is independent of the size of the frequency group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 140000
namespace ECPoints.PowerLocal.Replacement
open Filter
open scoped Topology Classical
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Conductor.HaarFinite ECPoints.Exclusion
open Module NumberField Selmer.Support
namespace Split
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (T : PrimeSet) (g : ℕ) {U : Type*} {good : ℕ → Prop}
  (F : BadFields U good) (cut : ℝ → ℕ)

variable (hb : ∀ q, MarkedData.bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (k n : ℕ) (ℓ : G →* Sampling.Cyclic p (k+1))
  {C : Subgroup G} (H : InertiaType ℓ C n k) (hk : k ≤ n)
  {c K X : ℝ}

include hb odd hi H hk in
theorem prime_of_estimate (hn : p.val^(n+1) ≤ g) (hx : 1 < X)
    (h : estimate E p T g F cut c K X) :
    PrimeCountEstimates E p T k ℓ F cut C n c (Pivot.cost p n * K) X := by
  intro B pos _ bound safe i hi' t ht
  obtain ⟨ht₀,hl,ht'⟩ := segment hx hi' ht
  let P := ∏ q ∈ B, q.val
  have hp : 0 < P := Finset.prod_pos fun q _ => q.property.pos
  obtain ⟨err,he,u⟩ := h n hn P hp bound safe t hl ht'
  have hd := (common_degree E p n odd hi hn).2.2 k hk
  have hP : ∀ q ∈ B, q.val ∣ P := fun _ hq => Finset.dvd_prod_of_mem _ hq
  obtain ⟨h₁,h₂⟩ := Pivot.uniform_counts E p k n B hk ({p} ∪ T) hb odd hd hP u
  have raw := Pivot.prime_of_galois E p k n B hk ({p} ∪ T) hb
    (fun q hq => (pos q hq).2) (fun q hq => (pos q hq).1) odd ht₀ ℓ H h₁ h₂
  rw [mul_assoc]
  have cost := mul_le_mul_of_nonneg_left he (Pivot.cost_pos p n).le
  exact ⟨raw.1.trans cost,fun ψ => (raw.2 ψ).trans cost⟩

end Split
end ECPoints.PowerLocal.Replacement
#print axioms ECPoints.PowerLocal.Replacement.Split.prime_of_estimate

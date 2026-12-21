import Bridge.ConductorConditionalSilent
import Bridge.ConductorConditionalRestriction
noncomputable section
namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record Record.Kummer
open scoped Classical
open ECPoints.Conductor

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
open Filter Topology

include hp hi in
/-- Restrict a finite site to width zero and read the selected coordinates.
The site, width predicate and observations may all vary with the history. -/
theorem silent_site_tv {C c η K : ℝ} (hc : 0 < c) (hη : 0 < η) (hK : 0 ≤ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ (U : Finset Nat.Primes) (σ : Equiv.Perm (Reading p k U))
      (Ω : Type*) [Finite Ω] (W : Ω → Prop) (f : Ω → Reading p k U),
      common E p n k U = cut (level p n) →
      (U.card : ℝ) ≤ Real.log (Real.log X) ^ 2 + C →
      (∀ v, |restrictedMass W f v - silentJointMass E p n k hk U σ v| ≤ K * losError c η X) →
      Nonempty {x : Ω // W x} ∧
      (∑ v, |(Nat.card {x : {x : Ω // W x} // f x.val = v} : ℝ) / Nat.card {x : Ω // W x}
        - 1 / ((p.val : ℝ) ^ k) ^ U.card|) / 2 < δ := by
  filter_upwards [silent_tv E p n k hk hp hi (C := C) hc hη hK hδ] with X hx
  intro U σ Ω _ W f hfield hU he
  obtain ⟨hpos, htv⟩ := hx U σ (restrictedMass W f) hfield hU (restrictedMass_nonneg W f) he
  refine ⟨?_, by simpa only [restrictedMass_normalize] using htv⟩
  rw [restrictedMass_sum] at hpos
  by_contra! h
  simp [Nat.card_of_isEmpty] at hpos

end ECPoints.Curve.Sampling
#print axioms ECPoints.Curve.Sampling.silent_site_tv

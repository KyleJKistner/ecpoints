import Bridge.ProcyclicSamplingExposure

/-!
# Exact finite comparison for a one-dimensional localization slot
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Record (Cycle classes values BaseGal)
open ECPoints.Curve.Record.Kummer (pair)
open OAI.NumberTheory.RankCircuits.XL Reef

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (d n k : ℕ) (hk : k ≤ n+1) (T : Finset Nat.Primes)
  (ξ : GQ →* Sampling.Cyclic p (d+1)) {m : ℕ} (z : Fin m → Cycle E p)

local notation "D₀" => Sampling.Data E p n ξ k hk T z
local notation "Y₀" => Sampling.Conditions E p (B := Sampling.Cyclic p (d+1)) n k hk T
local notation "R₀" => Sampling.reads E p n ξ k hk T z
local notation "Z₀" => Sampling.allZero E p n ξ k hk T z
local notation "A₀" => ECPoints.Curve.Record.level p n

/-- Equalities on the attained finite image. The cut may specify any
feasible label vector in the radical image, together with the linear part. -/
def Exact : Prop :=
  ∃ f : D₀ ≃ Y₀ × (Fin m → Leaf p),
    (∀ g : (A₀).ker, f ((R₀) g) =
      (Sampling.marginal E p n ξ k hk T g,values E p z g.val)) ∧
    ∀ P : (pair E p n k T hk).range → Prop,
      Nat.card {g : D₀ // P (f g).1.1} = p.val ^ (d+1-k) *
        Nat.card {g : D₀ // P (f g).1.1 ∧ Effective p (d+1) k (f g).1.2} ∧
      ((∀ g : BaseGal p n, P ((pair E p n k T hk).rangeRestrict g) →
        width p (residual E p g.val) = 1) →
      Nat.card {g : D₀ // P (f g).1.1} = p.val ^ (d+1-k + m) *
        Nat.card {g : D₀ // (P (f g).1.1 ∧ Effective p (d+1) k (f g).1.2) ∧ (Z₀) g})

theorem exact_of_silent (q : Nat.Primes) (hne : q ≠ p) (hq : Ramification.Good E q)
    (ht : q ∉ T) (onto : ∀ b, ∃ g ∈ inertia q, ξ (loc q g) = b) (hp : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible) (hk' : k ≤ d+1)
    (hz : LinearIndependent (ZMod p) (classes E p z)) : Exact E p d n k hk T ξ z := by
  obtain ⟨f,hf⟩ := model E p n ξ k hk T q hne hq ht onto hp hi z hz
  refine ⟨f,hf,fun P => ⟨count_effective E p n (d+1) k ξ hk T z f P hk',fun hw => ?_⟩⟩
  simpa only [Fintype.card_fin,one_mul] using
    count_effective_zero E p n (d+1) k ξ hk T z f hf P hk' hp hi hz 1 hw

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.Exact
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Trial.exact_of_silent

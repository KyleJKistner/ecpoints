import Bridge.ProcyclicTiltTreeMotion
import Bridge.ProcyclicTiltTreePath

/-!
# From the two actual prime frequencies to the entire exposure
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL North
open Module
open scoped ECPoints.Tate
set_option synthInstance.maxHeartbeats 275000

variable {Ω : Type} {p : Nat.Primes} {d m : ℕ}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {α : Ω → North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}

namespace Ordered
variable (R : Ordered E p d m α)
local notation "S₁" => R.schedule

open ECPoints.Drift
variable {G : Type} [CommGroup G] [Fintype G] (π : G →* Sampling.Cyclic p (d+1))
    (C : Fin m → Subgroup G) (good : Ω → Prop)
local notation "μ₂" => fun i => probability p d π (C i)

/-- An arbitrary independent pair of old residual classes. -/
structure Witness (i : Fin m) (x : Ω) where
  pair : Fin 2 → residualH1 E p
  old : ∀ j, pair j ∈ R.space i.val x
  independent : LinearIndependent (ZMod p) pair

theorem available (i : Fin m) (x : Ω) (h : 2 ≤ R.height i.val x) :
    Nonempty (R.Witness i x) := by
  unfold height at h
  obtain ⟨u,hu⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨⟨fun j => (u j).val,fun j => (u j).property,
    hu.map' (R.space i.val x).subtype (LinearMap.ker_eq_bot.mpr (R.space i.val x).subtype_injective)⟩⟩

def joint {i : Fin m} {x : Ω} (w : R.Witness i x) (y : Ω) : Prop :=
  R.hit i y ∧ ∀ j, R.zeroAt i y (w.pair j)

variable [Fintype Ω]

/-- Complete prefixes use their original denominators, including later failures.
One chosen pair of old classes suffices at a prefix of rank at least two. -/
def Tests : Prop :=
  ∀ i : Fin m, ∀ x, good x →
    |rate (slice R.disclosed i.val x) (R.hit i) - probability p d π (C i)| ≤ precision p d ∧
    (2 ≤ R.height i.val x → ∃ w : R.Witness i x,
      rate (slice R.disclosed i.val x) (R.joint w) ≤
        probability p d π (C i) / (p.val:ℚ)^2 + precision p d)

variable (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (tests : R.Tests π C good)

omit [Fintype G] in
include hp hi tests in
theorem checked : Tested R.disclosed R.height p d π C good := by
  intro i x hx
  obtain ⟨a,b⟩ := tests i x hx
  have e : moving R.height i = R.hit i := funext (fun y => propext (R.moves hp hi i y))
  rw [e]
  refine ⟨a,fun h => ?_⟩
  obtain ⟨w,hw⟩ := b h
  refine le_trans (rate_mono ?_) hw
  rintro y hy ⟨h₁,h₂⟩
  exact ⟨h₁,fun j => R.up_zero hp hi i y h₁ h₂ (w.pair j)
    (by rw [R.fixed_space hp hy]; exact w.old j)⟩

include hp hi tests in
theorem exposure (pos : ∀ i, C i ∈ Margin.active π) (x : Ω) :
    Exposure (R.height m) good ((List.ofFn (μ₂)).map lower) (R.height 0 x) univ :=
  assemble R.disclosed R.height p d π C good hp pos (R.heights_known hp)
    (R.delta hp hi) (R.checked π C good hp hi tests) x

end Ordered

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.available
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.Tests
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.checked
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.Ordered.exposure

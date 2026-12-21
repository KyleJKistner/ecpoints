import Bridge.PowerReplacementView
import Bridge.PowerWideHistory

/-!
# From synthetic histories to the arithmetic width-two estimate

The input cell carries assigned labels and their common old view.
Global characters realizing these assignments are constructed here
without changing the underlying sample, weights or survival predicates.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p

variable {Ω : Type*} (s : Finset Ω) (μ : Ω → ℚ)
  (old new : Ω → ℕ) (before after : Ω → Prop)

structure Cell where
  prior : View p d
  outcome : Ω → Assignment E p d
  place : Ω → Nat.Primes
  later : Ω → Set Nat.Primes
  scheduled : ∀ ω ∈ s, p ∉ later ω ∧ place ω ∉ later ω
  effective : ∀ ω ∈ s, (outcome ω).hit (place ω)
  width_two : ∀ ω ∈ s, width E p (place ω) = 2
  previous : ∀ ω ∈ s, prior = (outcome ω).view (insert (place ω) (later ω))
  past : ∀ ω ∈ s, before ω ∧ old ω = finrank (k) (View.space E p d prior)
  change : ∀ ω ∈ s, after ω → new ω = finrank (k) ((outcome ω).space (later ω))
  single : SingleAt (W := fun ω => classesAt E p (place ω)) s μ (View.space E p d prior)
    (fun ω => restrictAt E p (place ω))

namespace Cell
variable {E p d s μ old new before after}
  (c : Cell E p d s μ old new before after) (odd : 3 ≤ p.val)
  (hi : (residual E p).IsIrreducible)

include c odd hi in
theorem wide : Nonempty (WideCell E p d s μ old new before after) := by
  choose v β h using fun ω => (c.outcome ω).exists_realization odd hi
  refine ⟨⟨View.space E p d c.prior,c.place,β,c.later,
    fun ω _ => (h ω).lc,c.scheduled,?_,c.width_two,?_,c.past,?_,c.single⟩⟩
  · intro ω hω
    exact ((c.outcome ω).effective_iff_hit odd (h ω) (c.place ω)).mpr (c.effective ω hω)
  · intro ω hω
    rw [c.previous ω hω,(c.outcome ω).read]
    exact (c.outcome ω).space_eq odd _ (h ω)
  · intro ω hω ha
    rw [c.change ω hω ha,(c.outcome ω).space_eq odd _ (h ω)]

include c odd hi in
theorem dominated : OneClass.Dominated (k) μ s old new before after := by
  obtain ⟨w⟩ := c.wide odd hi
  exact WideCell.dominated odd w

end Cell
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Cell.wide
#print axioms ECPoints.PowerLocal.Replacement.Cell.dominated

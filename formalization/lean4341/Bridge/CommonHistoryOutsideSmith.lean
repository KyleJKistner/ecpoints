import Bridge.CommonHistoryOutsideMoments
import Bridge.HaarFiniteSlice

/-!
# Specializing Smith II, Theorem 2.6, after Tamagawa cancellation
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.CyclicRank ECPoints.Curve
open ECPoints.Global.NorthBridge ECPoints.Global.NorthBridge.Signed
open ECPoints.Global.RelativeVariety.Residues ECPoints.RelativeTwist.Prime
open Selmer.Primitive
open scoped ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hi : (residual E p).IsIrreducible)
local notation "C₀" => Multiplicative (ZMod p.val)
local notation "λ₀" => MulEquiv.toMonoidHom (firstMap p)
variable (f : GQ →* Multiplicative (ZMod p.val))

/-- Smith, Selmer groups in twist families II, Theorem 2.6, specialized
to the irreducible prime-order elliptic example after cancelling the
Tamagawa factors. This is an external moment estimate. The trivial
character remains in the sample, and p and T are omitted from height.
The cardinality of the residual module is p². -/
def smithFixed : Prop :=
  ∃ T : PrimeSet, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 30 < H → ∀ g : ℕ, 0 < g →
    ((p.val : ℝ)^2)^(200*g) ≤ Real.log (Real.log H) →
    (∑' f : ↥(sample p T (C₀) H), (fixedSize p E f.val : ℝ)^g) ≤
      Real.exp (C * (g : ℝ)^2) * (Nat.card (sample p T (C₀) H) : ℝ)

theorem smithFixed.moments (h : smithFixed p E) : fixedMoments p E := by
  obtain ⟨S,C,_,hC⟩ := h
  refine ⟨S, ?_⟩
  intro n
  let g := n+1
  refine ⟨g,Nat.le_succ n,Real.exp (C * (g : ℝ)^2), ?_⟩
  have l : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (30 : ℝ),
    l.eventually (eventually_ge_atTop (((p.val : ℝ)^2)^(200*g)))] with H hH hle
  exact hC H hH g (Nat.succ_pos n) hle

include hp hi

theorem smithFixed.signed (h : smithFixed p E) : SignedMoments E p :=
  signed_moments p hp E hi (h.moments p E)

include hG in
theorem convergence (stab : TheoremSimultaneousStability E p G)
    (e : Nonempty (G ≃* Multiplicative (ZMod p.val))) (mom : fixedMoments p E) :
    TheoremCyclicExpMoments E p :=
  let : Nontrivial G := e.some.symm.injective.nontrivial
  cyclic_of_stable E p (Tame.marked_sieve G p hp hG) stab e (cyclic p hp E hi mom)

#print axioms smithFixed.moments
#print axioms smithFixed.signed
#print axioms convergence

end ECPoints.Conductor.HaarFinite.Outside

import Bridge.CommonHistoryOutsideRatio
import Bridge.CommonHistoryOutsideSmith

/-!
# From Smith's normalized integer moments to cyclic convergence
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

/-- Smith II Theorem 2.6 in the prime-order elliptic example, with
its actual Tamagawa denominator and its stated cutoff. This is a
hypothesis about an arithmetic sum, not a proof of the estimate. -/
def SmithII : Prop :=
  ∃ T : PrimeSet, ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 30 < H → ∀ g : ℕ, 0 < g →
    (Nat.card (omega p E).ker : ℝ)^(200*g) ≤ Real.log (Real.log H) →
    (∑' χ : ↥(sample p T (C₀) H), (normalized p T E χ)^g) ≤
      Real.exp (C * (g : ℝ)^2) * (Nat.card (sample p T (C₀) H) : ℝ)

include hi

theorem SmithII.cancel (h : SmithII p E) : smithFixed p E := by
  obtain ⟨S,C,hC,h⟩ := h
  refine ⟨S,C,hC,fun H hH g hg cut => ?_⟩
  have z := h H hH g hg (by rw [card_residue p E,Nat.cast_pow]; exact cut)
  simpa only [normalized_eq p S E hi] using z

include hp

theorem SmithII.signed (h : SmithII p E) : SignedMoments E p :=
  (h.cancel p E hi).signed p hp E hi

theorem SmithII.cyclic (h : SmithII p E) : CyclicBound E p :=
  bound_of_signed E p hp hi (h.signed p hp E hi)

include hG in
theorem SmithII.convergence (stab : TheoremSimultaneousStability E p G)
    (e : Nonempty (G ≃* Multiplicative (ZMod p.val))) (h : SmithII p E) :
    TheoremCyclicExpMoments E p :=
  Outside.convergence p hp hG E hi stab e ((h.cancel p E hi).moments p E)

#print axioms SmithII.cancel
#print axioms SmithII.signed
#print axioms SmithII.cyclic
#print axioms SmithII.convergence

end ECPoints.Conductor.HaarFinite.Outside

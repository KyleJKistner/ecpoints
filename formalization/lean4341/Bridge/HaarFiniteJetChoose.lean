import Bridge.HaarFiniteJetSlope
import Bridge.HaarFiniteJetAmplitudes
import Bridge.HaarFiniteJetPrimitive

/-!
# A direction for the actual projected switch

The two amplitudes are prescribed by the residue values of the
distinguished inertia generators. This supplies the matching and
direction hypotheses simultaneously.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate Topology

variable {p : Nat.Primes} {k : ℕ} {I T : Type}
    {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}


open Selmer.SwitchRing.Frame.Arithmetic


open ECPoints.Global.Prime.Excision Marked.FieldModel


open Selmer ContinuousFibre ResidualRows ProjectiveTables SwitchRing.Frame
open ECPoints.Global.Prime

namespace RetainedSites.Pair

variable {S : SwitchSource E χ δ} {B : RetainedSites S} (Q : Pair B)

structure Marking (Q : Pair B) (i : I) where
  embedding : Embeddings
  outside : ∀ q, q ≠ Q.left → q ≠ Q.right → embedding q = point q
  weight₀ : (weights p embedding Q.sites.marks.q₀).val =
    (reducedCharacter (δ i) (North.loc Q.left (North.tau Q.left))).toAdd
  weight₁ : (weights p embedding Q.sites.marks.q₁).val =
    -(reducedCharacter (δ i) (North.loc Q.right (North.tau Q.right))).toAdd
  slope : Q.Slope embedding i

theorem marking_exists (i : I) (H : PrimitivePair E (δ i) Q.left Q.right) :
    Nonempty (Q.Marking i) := by
  have ho : ∀ v, v ≠ Q.left → v ≠ Q.right → ∀ g ∈ North.inertia v,
      reducedCharacter (δ i) (North.loc v g) = 1 :=
    fun v ha hb g hg => reduced_one _ (H.away v ha hb g hg)
  obtain ⟨e, h₀, h₁, he, h⟩ := choose_amplitudes H.quiet₀.away H.quiet₁.away
    H.distinct H.split₀ H.split₁ (reducedCharacter (δ i)) (reducedCharacter_lc H.lc)
    ho H.active₀ H.active₁
  refine ⟨e, he, ?_, ?_, ?_⟩
  · change -(amplitude p e Q.left).val = _
    rw [h₀, neg_neg]
  · change -(amplitude p e Q.right).val = _
    rw [h₁]
  · apply Q.slope_of_absolute
    intro g
    rw [Prefix.Stage.delta, AddMonoidHom.sub_apply, map_sub,
      Mark.etaAt_π, Mark.etaAt_π, Mark.eta_value, Mark.eta_value]
    exact h g

variable {Q} {i : I} (M : Q.Marking i)

theorem Marking.matched : Q.sites.stage.Matched M.embedding :=
  Q.matched M.embedding i M.slope

end RetainedSites.Pair
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.marking_exists
#print axioms ECPoints.Conductor.HaarFinite.RetainedSites.Pair.Marking.matched

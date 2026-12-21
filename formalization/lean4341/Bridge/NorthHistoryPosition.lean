import Bridge.NorthJoinedCriterion
import Bridge.PrimeHistoryAction

/-!
# Evaluating a fixed cochain on the old support

The cochain in the criterion is constructed from any representatives
of the specified old basis. It can be evaluated at arbitrary primes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge.SwitchInput
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open ECPoints.Global.Prime Selmer.SwitchRing.Frame.Arithmetic Signed
open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

open ECPoints.Global.Prime.Excision


variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  (D : SwitchInput E p ι) [Fintype D.s] (K : Coef.Model p.val p.val)
  (odd : 2 < p.val) {m : ℕ} (hm : 0 < m)

local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "δ" => Signed.multiplier E p D.hp D.good K.C K.complete

namespace Position
variable {D K odd hm} {j : ι} {e : Embeddings} (P : Position D j e)
  {b : Basis d (ZMod p) (GlobalSelmer
    (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet))}
  {Δ : Matrix d d (Frame.B K.C m ι)} (Y : Realization D K odd hm b Δ)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (supp : Supported E p D u P.S.earlier)

variable [Finite R] [FiniteDimensional (ZMod p) R]
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (x : OldContinuous.Columns (P.action σ u sq ch neg supp K).diagram d)

local notation "B" => action P σ u sq ch neg supp K


open Marked.FieldModel

variable (U : Finset P.S.earlier)
  (hu : U.map (old P.S.keep) = P.S.prior)

abbrev history := Prefix.Action.history (B) odd nil (short P Y) x U

local notation "Z" => History.difference p (history P Y σ u sq ch neg supp nil x U)
  (Subtype.val (Marks.q₀ (Position.M P))) (Subtype.val (Marks.q₁ (Position.M P)))
  (weights p e (Marks.q₀ (Position.M P))) (weights p e (Marks.q₁ (Position.M P)))

include hu in
theorem reading_history :
    observed P Y σ u sq ch neg supp nil x = Z := by
  let := P.fs
  exact Prefix.Action.weighted_history (B) odd nil (short P Y) x e E
    (fun _ => action_prime E p _ _) (fun v hv => D.hquiet _ (P.quiet v hv)) U hu

include hu in
theorem history_iff
    (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)
    (reps : Given P (b := b) σ u sq ch neg supp x)
    (H : Matrix d d R) (ann : ∀ r ∈ RingHom.ker σ.toRingHom, ∀ a b, r * H a b = 0) :
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ch) = Pairing.deform 0 H ↔ Z = H := by
  rw [← reading_history P Y σ u sq ch neg supp nil x U hu]
  exact joined_iff P Y σ u sq ch neg supp nil x eps other reps H ann

end Position
end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.reading_history
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.history_iff

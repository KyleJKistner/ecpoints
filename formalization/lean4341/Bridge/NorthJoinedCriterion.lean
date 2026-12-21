import Bridge.NorthJoinedTest
import Bridge.PrimeJoinedSlope

/-!
# Intrinsic comparison at every order

The zero old matrix is equivalent to the existence of suitable old
columns. For any such choice compare the actual coefficient over the
old ring with the arithmetic difference by one chain map reducing to
the identity in each degree. Any specified target annihilated by the
maximal ideal is detected exactly, in either direction.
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

abbrev observed : Matrix d d R :=
  letI := P.fs
  Prefix.Action.weighted_target (B) odd nil (short P Y) x e

local notation "δ₀" => Read.oldMap (K.C.residue hm) u sq ch
local notation "δ₁" => Read.scalarMap (K.C.residue hm) u sq ch

variable (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)

include eps other in
theorem comparison (reps : Given P (b := b) σ u sq ch neg supp x) :
    Δ.map (δ₀) = 0 ∧ Transfer.Step (RingHom.ker σ.toRingHom)
      (observed P Y σ u sq ch neg supp nil x) (Joined.slope (Δ.map (δ₁))) :=
  Joined.comparison nil (joined P Y σ u sq ch neg supp nil x eps other reps)

include Y nil eps other in
theorem old_iff :
    Δ.map (δ₀) = 0 ↔ ∃ y : OldContinuous.Columns (B).diagram d,
      Given P (b := b) σ u sq ch neg supp y := by
  refine ⟨old_columns P Y σ u sq ch neg supp,?_⟩
  rintro ⟨y,hy⟩
  exact (comparison P Y σ u sq ch neg supp nil y eps other hy).1

include eps other in
theorem leading (reps : Given P (b := b) σ u sq ch neg supp x) {n : ℕ}
    (order : ∀ a b, observed P Y σ u sq ch neg supp nil x a b ∈ RingHom.ker σ.toRingHom ^ n) :
    ∀ a b, ((Δ.map (δ₁)) a b).snd - observed P Y σ u sq ch neg supp nil x a b ∈
      RingHom.ker σ.toRingHom ^ (n+1) :=
  Joined.leading (comparison P Y σ u sq ch neg supp nil x eps other reps).2 order

include eps other in
theorem detection (H : Matrix d d R)
    (ann : ∀ r ∈ RingHom.ker σ.toRingHom, ∀ a b, r * H a b = 0) :
    Δ.map (δ₁) = Pairing.deform 0 H ↔ ∃ y : OldContinuous.Columns (B).diagram d,
      Given P (b := b) σ u sq ch neg supp y ∧ observed P Y σ u sq ch neg supp nil y = H := by
  constructor
  · intro eq
    have zero : Δ.map (δ₀) = 0 := Matrix.ext fun a b =>
      congrArg (fun N : Matrix d d R[ε] => (N a b).fst) eq
    obtain ⟨y,hy⟩ := old_columns P Y σ u sq ch neg supp zero
    exact ⟨y,hy,(joined_iff P Y σ u sq ch neg supp nil y eps other hy H ann).mp eq⟩
  · rintro ⟨y,hy,h⟩
    exact (joined_iff P Y σ u sq ch neg supp nil y eps other hy H ann).mpr h

include eps other in
theorem change_columns (reps : Given P (b := b) σ u sq ch neg supp x)
    (y : OldContinuous.Columns (B).diagram d) (hy : Given P (b := b) σ u sq ch neg supp y) :
    Transfer.Step (RingHom.ker σ.toRingHom)
      (observed P Y σ u sq ch neg supp nil x) (observed P Y σ u sq ch neg supp nil y) :=
  Joined.chain_step (comparison P Y σ u sq ch neg supp nil x eps other reps).2
    (Joined.reverse_step nil (comparison P Y σ u sq ch neg supp nil y eps other hy).2)

end Position
end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.old_iff
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.leading
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.detection
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.change_columns

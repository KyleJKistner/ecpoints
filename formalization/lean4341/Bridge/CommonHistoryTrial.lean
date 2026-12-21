import Bridge.CommonHistoryReindex

/-!
# A single comparison independent of all future slots and their indices
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type} [Group Γ]
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (V : ResidualMatrix p d)
    (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1))) (r : Fin j × Fin l → ℕ)

open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)

namespace PairSchedule

variable [Fintype I] [DecidableEq I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {χ : ProfileChar p k} {δ : I → ProfileChar p k}
    {place} (C : PairSchedule E δ place) (S : SwitchSource E χ δ)
    (aux : S.Auxiliary) (P : (C.step r q S aux).Cut)
    (K : Coef.Model p.val (p.val ^ (k + 1)))

attribute [local instance] arrayStar
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
local notation "Q" => C.step r q S aux
local notation "B" => C.retained r q S aux
local notation "T" => Set.range (previous place r q)
local notation "R" => OldRing p r q
local notation "J" => oldArrayTest place q V S.changeBy r
local notation "A" => Higher.matrix E p k S.prime S.good K S.baseline


open CommonHistory
open scoped Topology
attribute [local instance] ReadRing.finite ReadRing.module_finite

variable (odd : 2 < p.val)

local notation "σ₀" => priorResidue q r p
local notation "D" => S.fieldInput aux
local notation "θ" => priorWeight q r p k (δ ∘ previous place r q)
local notation "α" => CommonHistory.tests E p k (decode p k χ)
local notation "ch" => dual_char p (OldRing p r q)
local notation "neg₀" => oldArrayTest_neg place q V S.changeBy r
local notation "off" => oldArrayTest_absent place q V S.changeBy r
local notation "ok" => C.cut_supported r q S aux P (JetTest.t (J)) (off)
local notation "nil" => JetTest.nil (J) (σ₀)
local notation "wt" => schedule_weight q V r S aux


local notation "W" => C.cutSource q V r S aux P K odd
local notation "L" => C.cutDirections q V r S aux P K odd


open Marked.FieldModel
local notation "act₀" => RetainedSites.Pair.Cut.prefixAction P K (σ₀)
  (JetTest.t (J)) (JetTest.sq (J)) (ch) (neg₀) (ok)
local notation "short₀" => RetainedSites.Pair.Cut.history_short P K

variable (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))



variable {m : ℕ} (hm : 0 < m)
  {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m I)}
  (Y : S.Framed K odd hm b Δ)
  {U : Finset Nat.Primes} {η : ↥(earlier r q) → ProfileChar p k}
  (old : U = P.previous) (same : η = δ ∘ previous place r q)


/-- The matrix to prescribe is fixed even before choosing the current pair. -/
def priorTarget : Matrix (Fin d) (Fin d) (R) :=
  (jetTarget (earlier r q) q V).map (priorProjection (ZMod p.val) (j-1) (earlier r q))

include Y old same in
theorem prior_after
    (minimal : Δ.map (Frame.ρ K.C hm I) = 0) (hr : Function.Injective r)
    (past : ∀ z ∈ earlier r q, (oldArrayTest place z V S.changeBy r).Holds (K.C.residue hm) Δ) :
    Nonempty (PairSchedule.Prior E χ q r U η b odd) := by
  obtain ⟨a⟩ := C.packet_after q V r S aux P K odd b hm Y old same minimal hr past
  exact ⟨a.reindex (Function.Embedding.refl _)⟩

include Y old same in
theorem prior_iff (a : PairSchedule.Prior E χ q r U η b odd) :
    (J).Holds (K.C.residue hm) Δ ↔
      a.readout (δ (place q)) (C.left (place q)) (C.right (place q)) = priorTarget q V r :=
  C.packet_readout_iff q V r S aux P K odd b hm Y old same (a.reindex place)

/-- A successful trial requires only the effect of the current pair on the
single canonical recording for the exposed data. This condition is asked
only on prefixes admitting a record. -/
def Wins (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val) (V : ResidualMatrix p d) (φ : ProfileChar p k) (v w : Nat.Primes) : Prop :=
  ∀ h : Nonempty (PairSchedule.Prior E χ q r U η b odd),
    (Packet.choose h).readout φ v w = priorTarget q V r

include Y old same in
theorem step_iff (minimal : Δ.map (Frame.ρ K.C hm I) = 0) (hr : Function.Injective r)
    (past : ∀ z ∈ earlier r q, (oldArrayTest place z V S.changeBy r).Holds (K.C.residue hm) Δ) :
    (J).Holds (K.C.residue hm) Δ ↔
      Wins E χ q r U η b odd V (δ (place q)) (C.left (place q)) (C.right (place q)) := by
  constructor
  · exact fun h u => (C.prior_iff q V r S aux P K odd b hm Y old same (Packet.choose u)).mp h
  · intro win
    have hp := C.prior_after q V r S aux P K odd b hm Y old same minimal hr past
    exact (C.prior_iff q V r S aux P K odd b hm Y old same (Packet.choose hp)).mpr (win hp)

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.prior_after
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.prior_iff
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.step_iff

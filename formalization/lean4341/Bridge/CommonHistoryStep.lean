import Bridge.CommonHistoryMatrix
import Bridge.CommonHistoryPrimes
import Bridge.CommonHistoryEarlier

/-!
# One arithmetic step after a successful prefix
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


namespace Packet

variable {q r b odd}
  (a : Packet E χ place q r U η b odd)

abbrev atPrime (v : Nat.Primes) : Matrix (Fin d) (Fin d) (OldRing p r q) :=
  a.record.descend.value (a.record.π (History.frobenius a.s v))

def readout (φ : ProfileChar p k) (left right : Nat.Primes) :=
  orientedRead (a.W.table odd a.sites a.x.x) φ left right

omit [Fintype I] [DecidableEq I] in
theorem readout_eq (φ : ProfileChar p k) (left right : Nat.Primes) :
    a.readout φ left right =
      (algebraMap (ZMod p) (R) (-inertiaValue φ right) • a.atPrime right -
        algebraMap (ZMod p) (R) (inertiaValue φ left) • a.atPrime left)ᵀ := by
  rw [readout, orientedRead, atPrime, atPrime, a.record.value, a.record.value]

end Packet

include Y old same in
theorem packet_after
    (minimal : Δ.map (Frame.ρ K.C hm I) = 0) (hr : Function.Injective r)
    (past : ∀ z ∈ earlier r q, (oldArrayTest place z V S.changeBy r).Holds (K.C.residue hm) Δ) :
    Nonempty (Packet E χ place q r U η b odd) :=
  C.packet_of_zero q V r S aux P K odd b hm Y old same
    (earlier_zero S.changeBy place r q V (K.C.residue hm) minimal hr past)

include Y in
theorem cut_readout_iff
    {s : Set Nat.Primes} (hs : s = priorSupport E χ ∅ P.previous)
    (W₀ : Source E p s (α) (θ)) (x : W₀.Lift (σ₀) (fun i => (b i).val))
    (U₀ : Finset s) (hu : U₀.image Subtype.val = P.previous) :
    (J).Holds (K.C.residue hm) Δ ↔
      orientedRead (W₀.table odd U₀ x.x) (δ (place q)) (C.left (place q)) (C.right (place q)) =
        (J).Z := by
  have hs' : s = P.support := hs.trans P.support_eq.symm
  clear hs
  subst s
  have hu' : U₀ = sitesWithin P.previous P.contains := by
    ext v
    rw [sitesWithin_mem]
    constructor
    · intro hv
      exact hu ▸ Finset.mem_image_of_mem Subtype.val hv
    · intro h
      obtain ⟨w,hw,e⟩ := Finset.mem_image.mp (hu.symm ▸ h)
      exact (show w = v from Subtype.ext e) ▸ hw
  subst U₀
  exact P.primes_iff K odd hm b Y (σ₀) (J).t (J).sq (ch) (neg₀) (ok) (J).order
    (nil) (place q) (J).eps (J).other (θ) (wt) W₀ x (C.clean q) (J).Z ((J).high (σ₀))

include Y old same in
theorem packet_readout_iff (a : Packet E χ place q r U η b odd) :
    (J).Holds (K.C.residue hm) Δ ↔
      a.readout (δ (place q)) (C.left (place q)) (C.right (place q)) = (J).Z := by
  subst U η
  exact C.cut_readout_iff q V r S aux P K odd b hm Y a.support a.W a.x a.sites a.image

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.Packet.readout_eq
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.packet_after
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_readout_iff
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.packet_readout_iff

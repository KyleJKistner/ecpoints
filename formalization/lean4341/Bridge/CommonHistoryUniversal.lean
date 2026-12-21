import Bridge.CommonHistoryPacket

/-!
# Build a common record from one realization and reuse it at any other realization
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

variable [Fintype I] {E : WeierstrassCurve ℚ} [E.IsElliptic]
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



variable {U : Finset Nat.Primes} {η : ↥(earlier r q) → ProfileChar p k}
    (old : U = P.previous) (same : η = δ ∘ previous place r q)

include old same in
theorem packet_exists (x : C.CutLift q V r S aux P K odd (fun i => (b i).val)) :
    Nonempty (Packet E χ place q r U η b odd) := by
  subst U η
  refine ⟨P.support, P.support_eq, sitesWithin P.previous P.contains, ?_, (W), x,
    (P.common_ready K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt) (W) x).1,
    (L), fun i g => C.cut_direction_at q V r S aux P K odd ⟨_,⟨i,rfl⟩⟩ g⟩
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (sitesWithin_mem P.previous P.contains w).mp hw
  · intro hv
    exact ⟨⟨v,P.contains hv⟩, (sitesWithin_mem P.previous P.contains _).mpr hv, rfl⟩

include old same in
theorem packet_classes
    (a : Packet E χ place q r U η b odd)
    (e : (Q).Marking (place q)) {g₀ g₁ : a.record.Q}
    (hg₀ : a.record.descend.Silent g₀) (hg₁ : a.record.descend.Silent g₁)
    (left : History.Matches a.record (Q).left (weights p e.embedding P.sites.marks.q₀) g₀)
    (right : History.Matches a.record (Q).right (weights p e.embedding P.sites.marks.q₁) g₁) :
    letI := P.finite.fintype
    ∃ y : OldContinuous.Columns (act₀).diagram (Fin d),
      GlobalBasis (P.restricted K) ((act₀).lifted y) ∧
      (act₀).weighted_target odd (nil) (short₀) y e.embedding =
        (a.record.descend.value g₁ - a.record.descend.value g₀)ᵀ := by
  subst U η
  exact C.cut_classes q V r S aux P K odd b a.support a.W a.x a.sites a.image
    a.record e hg₀ hg₁ left right

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.packet_exists
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.packet_classes

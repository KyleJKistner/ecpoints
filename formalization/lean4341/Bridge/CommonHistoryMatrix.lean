import Bridge.CommonHistoryComparison

/-!
# Obtain and apply the same prior field in the simultaneous arithmetic matrix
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


include Y old same in
theorem packet_of_zero
    (zero : Δ.map (Read.oldMap (K.C.residue hm) (J).t (J).sq (J).order) = 0) :
    Nonempty (Packet E χ place q r U η b odd) := by
  obtain ⟨x⟩ := P.lift_of_zero K odd hm b Y (σ₀) (J).t (J).sq (ch) (neg₀) (ok)
    (J).order (nil) (θ) (wt) zero
  exact C.packet_exists q V r S aux P K odd b old same x

private theorem uniqueSites {s : Set Nat.Primes} (a : Finset s)
    (U₀ : Finset Nat.Primes) (hU : (↑U₀ : Set Nat.Primes) ⊆ s)
    (e : a.image Subtype.val = U₀) : a = sitesWithin U₀ hU := by
  ext v
  rw [sitesWithin_mem, ← e, Finset.mem_image]
  exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨w,h,hw⟩ => (show w = v from Subtype.ext hw) ▸ h⟩

include Y in
theorem cut_iff
    {s : Set Nat.Primes} (hs : s = priorSupport E χ ∅ P.previous)
    (W₀ : Source E p s (α) (θ)) (x : W₀.Lift (σ₀) (fun i => (b i).val))
    (U₀ : Finset s) (hu : U₀.image Subtype.val = P.previous)
    {F : Type} [Group F] (rec₀ : Recording (W₀.table odd U₀ x.x) F)
    (e : (Q).Marking (place q)) {g₀ g₁ : rec₀.Q}
    (hg₀ : rec₀.descend.Silent g₀) (hg₁ : rec₀.descend.Silent g₁)
    (left : History.Matches rec₀ (Q).left (weights p e.embedding P.sites.marks.q₀) g₀)
    (right : History.Matches rec₀ (Q).right (weights p e.embedding P.sites.marks.q₁) g₁) :
    (J).Holds (K.C.residue hm) Δ ↔
      (rec₀.descend.value g₁ - rec₀.descend.value g₀)ᵀ = (J).Z := by
  have hs' : s = P.support := hs.trans P.support_eq.symm
  clear hs
  subst s
  have hu' := uniqueSites U₀ P.previous P.contains hu
  subst U₀
  exact P.recorded_iff K odd hm b Y (σ₀) (J).t (J).sq (ch) (neg₀) (ok) (J).order
    (nil) (place q) (J).eps (J).other e (θ) (wt) W₀ x rec₀ hg₀ hg₁ left right
    (J).Z ((J).high (σ₀))

include Y old same in
theorem packet_iff
    (a : Packet E χ place q r U η b odd)
    (e : (Q).Marking (place q)) {g₀ g₁ : a.record.Q}
    (hg₀ : a.record.descend.Silent g₀) (hg₁ : a.record.descend.Silent g₁)
    (left : History.Matches a.record (Q).left (weights p e.embedding P.sites.marks.q₀) g₀)
    (right : History.Matches a.record (Q).right (weights p e.embedding P.sites.marks.q₁) g₁) :
    (J).Holds (K.C.residue hm) Δ ↔
      (a.record.descend.value g₁ - a.record.descend.value g₀)ᵀ = (J).Z := by
  subst U η
  exact C.cut_iff q V r S aux P K odd b hm Y a.support a.W a.x a.sites a.image
    a.record e hg₀ hg₁ left right

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.packet_of_zero
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_iff
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.packet_iff

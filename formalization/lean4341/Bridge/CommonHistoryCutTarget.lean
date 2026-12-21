import Bridge.CommonHistoryCutSampling

/-!
# Reuse of one prior field at any next scheduled pair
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

private theorem cutSites_unique {s : Set Nat.Primes} (a : Finset s)
    (U : Finset Nat.Primes) (hU : (↑U : Set Nat.Primes) ⊆ s)
    (e : a.image Subtype.val = U) : a = sitesWithin U hU := by
  ext v
  rw [sitesWithin_mem, ← e, Finset.mem_image]
  exact ⟨fun h => ⟨v,h,rfl⟩,fun ⟨w,h,hw⟩ => (show w = v from Subtype.ext hw) ▸ h⟩

variable (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))


theorem cut_classes
    {s : Set Nat.Primes} (hs : s = priorSupport E χ ∅ P.previous)
    (W₀ : Source E p s (α) (θ)) (x : W₀.Lift (σ₀) (fun i => (b i).val))
    (U₀ : Finset s) (hu : U₀.image Subtype.val = P.previous)
    {F : Type} [Group F] (m : Recording (W₀.table odd U₀ x.x) F)
    (e : (Q).Marking (place q)) {g₀ g₁ : m.Q}
    (hg₀ : m.descend.Silent g₀) (hg₁ : m.descend.Silent g₁)
    (left : History.Matches m (Q).left (weights p e.embedding P.sites.marks.q₀) g₀)
    (right : History.Matches m (Q).right (weights p e.embedding P.sites.marks.q₁) g₁) :
    letI := P.finite.fintype
    ∃ y : OldContinuous.Columns (act₀).diagram (Fin d),
      GlobalBasis (P.restricted K) ((act₀).lifted y) ∧
      (act₀).weighted_target odd (nil) (short₀) y e.embedding =
        (m.descend.value g₁ - m.descend.value g₀)ᵀ := by
  have hs' : s = P.support := hs.trans P.support_eq.symm
  clear hs
  subst s
  have hu' := cutSites_unique U₀ P.previous P.contains hu
  subst U₀
  let z := P.moved K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt) W₀ x
  refine ⟨z.x, ?_, ?_⟩
  · exact P.common_basis K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt) b W₀ x
  exact P.common_classes K (σ₀) (J).t (J).sq (ch) (neg₀) (ok) odd (nil) (θ) (wt)
    W₀ x e.embedding m hg₀ hg₁ left right

end PairSchedule
end ECPoints.Conductor.HaarFinite
#print axioms ECPoints.Conductor.HaarFinite.PairSchedule.cut_classes

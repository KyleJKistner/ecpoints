import Bridge.CommonHistoryWord
import Bridge.PowerReplacementSilent

/-!
# A candidate at every cyclotomic level, preserving all abelian side data
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

open ECPoints.Curve.Record
variable {n : ℕ}
local notation "M₀" => level p n
local notation "C₀" => BaseGal p n
local notation "K₀" => extraKernel E q r η (level p n)

theorem extra_base : K₀ ≤ C₀ := by
  intro g hg
  rw [BaseGal,cut_fixing _ (level_lc p n)]
  exact MonoidHom.mem_ker.mpr (extra_observation (M₀) (E := E) (q := q) (r := r) (η := η) ⟨g,hg⟩)

theorem split_base (g : C₀) : North.cycl₁ p g.val = 1 :=
  MonoidHom.mem_ker.mp (level_ker p n (by
    rw [← cut_fixing _ (level_lc p n)]
    exact g.property))

theorem silent_base {g : C₀} (hg : Curve.Silent E p g.val) :
    a.absolute.Silent g.val :=
  a.silent (split_base g) ((residual_silent_iff E p _).mp hg)

/-- One candidate works for every abelian quotient of the cyclotomic
kernel, including the radical labels without any disjointness assumption. -/
theorem candidate (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {g : C₀} (hg : Curve.Silent E p g.val)
    (Z : Matrix (Fin d) (Fin d) R) (hz : Zᴴ = Z) :
    ∃ h : C₀, Curve.Silent E p h.val ∧ Curve.residual E p h.val = Curve.residual E p g.val ∧
      ζ h.val = ζ g.val ∧ a.absolute.x h.val = a.absolute.x g.val ∧
      a.absolute.value h.val = Z ∧
      ∀ {A : Type*} [CommGroup A] (ψ : C₀ →* A), ψ h = ψ g := by
  obtain ⟨w,_,_,hx,hv⟩ := a.word_target (M₀) hi wit (a.silent_base hg) Z hz
  let u : K₀ →* C₀ := Subgroup.inclusion extra_base
  let h := u (Translation.word w) * g
  have hr : Curve.residual E p h.val = Curve.residual E p g.val := by
    change Curve.residual E p ((Translation.word w).val * g.val) = _
    rw [map_mul, word_action, one_mul]
  refine ⟨h,?_,hr,?_,hx,hv,?_⟩
  · rw [residual_silent_iff, hr, ← residual_silent_iff]
    exact hg
  · change ζ ((Translation.word w).val * g.val) = _
    rw [map_mul, word_signs, one_mul]
  · intro A _ ψ
    have he := Translation.Cochain.word_abelian (ψ.comp u) w
    change ψ (u (Translation.word w)) = 1 at he
    rw [show h = _ from rfl, map_mul, he, one_mul]

#print axioms candidate

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite

import Bridge.CommonHistoryUniform
import Bridge.CommonHistoryWins

/-!
# The exact conditional law on the finite observed image
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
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
variable {n : ℕ} {A : Type*} [CommGroup A]
    (ψ : BaseGal p n →* A) (z : A)

def seen (u : a.record.Q) : Prop := ∃ g : North.GQ, a.observation g = u ∧ Curve.Silent E p g

theorem seen_iff (g : North.GQ) : a.seen (a.observation g) ↔ Curve.Silent E p g := by
  constructor
  · rintro ⟨h,he,hs⟩
    rw [residual_silent_iff, ← (a.captures h g he).1,← residual_silent_iff]
    exact hs
  · exact fun h => ⟨g,rfl,h⟩

abbrev observations := (a.relativeObs n).prod ψ

local notation "W₀" => observations a ψ

def condition (u : (W₀).range) : Prop := a.seen u.val.1 ∧ u.val.2 = z

def success (Z : Matrix (Fin d) (Fin d) R) (u : (W₀).range) : Prop :=
  a.condition ψ z u ∧ a.record.descend.value u.val.1 = Z

theorem condition_iff (g : BaseGal p n) :
    a.condition ψ z ((W₀).rangeRestrict g) ↔ Curve.Silent E p g.val ∧ ψ g = z :=
  and_congr (a.seen_iff g.val) Iff.rfl

theorem success_iff (Z : Matrix (Fin d) (Fin d) R) (g : BaseGal p n) :
    a.success ψ z Z ((W₀).rangeRestrict g) ↔
      (Curve.Silent E p g.val ∧ ψ g = z) ∧ a.absolute.value g.val = Z :=
  and_congr (a.condition_iff ψ z g) (iff_of_eq (congrArg (fun x => x = Z) (a.recording_value g.val)))

/-- Conditional on silence and any value of *any finite abelian*
observation of the cyclotomic subgroup, every Hermitian matrix occurs
equally often. No product decomposition of the image is assumed. -/
theorem exact_count [Finite A] (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) {Z : Matrix (Fin d) (Fin d) R} (hz : Zᴴ = Z) :
    Nat.card {u // a.condition ψ z u} =
      Nat.card (Herm p r q d) * Nat.card {u // a.success ψ z Z u} := by
  let _ : Finite a.record.Q := a.ready.1
  refine a.uniform_count hi wit ψ (W₀).rangeRestrict (W₀).rangeRestrict_surjective
    (a.condition ψ z) (fun u => a.record.descend.value u.val.1) ?_ ?_ ?_ hz
  · exact fun g h => ((a.condition_iff ψ z g).mp h).1
  · intro g h ht he
    rw [a.condition_iff,a.condition_iff,residual_silent_iff,residual_silent_iff,ht,he]
    exact id
  · exact fun g _ => a.recording_value g.val

omit [E.IsElliptic] in
theorem herm_card_le :
    Nat.card (Herm p r q d) ≤ Nat.card R ^ (d^2) := by
  have hc : Nat.card (Matrix (Fin d) (Fin d) R) = Nat.card R ^ (d^2) := by
    change Nat.card (Fin d → Fin d → R) = _
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,← pow_mul,pow_two]
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hc

theorem condition_card_le [Finite A] :
    Nat.card {u // a.condition ψ z u} ≤ Nat.card a.record.Q := by
  let _ : Finite a.record.Q := a.ready.1
  exact Nat.card_le_card_of_injective (fun u => u.val.val.1)
    (fun x y h => Subtype.ext (Subtype.ext
      (Prod.ext h (x.property.2.trans y.property.2.symm))))

#print axioms success_iff
#print axioms exact_count
#print axioms condition_card_le
#print axioms herm_card_le

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite

import Bridge.CommonHistoryKernel
import Bridge.CurveDescent
import Bridge.RadicalFields

/-!
# Cyclotomic observation field with a bounded relative degree
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 860000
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


open OAI.NumberTheory.RankCircuits
open ECPoints.Curve.Record
open Module IntermediateField
variable (n : ℕ)
local notation "C₀" => cut (level p n)
local notation "L₀" => Kummer.linearField E p n

abbrev observedField := cut (a.combined n)
local notation "M₀" => a.observedField n

theorem contains_linear : (L₀) ≤ (M₀) := by
  apply (IntermediateField.le_iff_le (a.combined n).ker _).mpr
  rw [Kummer.linearField,cut_fixing _ (joint_lc E p _ (level_lc p n))]
  exact a.combined_kernel n

theorem contains_base : (C₀) ≤ (M₀) :=
  (Kummer.linear_le E p n).trans (a.contains_linear n)

theorem observed_number : NumberField (M₀) := by
  let _ := (cut_galois _ (a.combined_lc n)).1
  exact NumberField.of_module_finite ℚ _

theorem observed_galois : IsGalois ℚ (M₀) :=
  (cut_galois _ (a.combined_lc n)).2

theorem observed_power :
    ∃ i, relativeFinrank (a.contains_linear n) = p.val ^ i := by
  let _ : FiniteDimensional ℚ (L₀) := (cut_galois _ (joint_lc E p _ (level_lc p n))).1
  let _ : Finite a.record.Q := a.ready.1
  rw [relative_index,observedField,Kummer.linearField,
    cut_fixing _ (a.combined_lc n),cut_fixing _ (joint_lc E p _ (level_lc p n)),
    Subgroup.relIndex,show (a.combined n).ker.subgroupOf (Curve.joint E p (level p n)).ker =
      (a.overLinear n).ker from rfl, Subgroup.index_ker]
  exact IsPGroup.iff_card.mp (a.overLinear_group n)

abbrev relativeObs := a.observation.comp (BaseGal p n).subtype

theorem relative_ker : (a.relativeObs n).ker =
    (M₀).fixingSubgroup.subgroupOf (BaseGal p n) := by
  rw [observedField,cut_fixing _ (a.combined_lc n)]
  ext g
  rw [MonoidHom.mem_ker,Subgroup.mem_subgroupOf,MonoidHom.mem_ker]
  have h : g.val ∈ (C₀).fixingSubgroup := g.property
  rw [cut_fixing _ (level_lc p n),MonoidHom.mem_ker] at h
  exact ⟨fun e => Prod.ext e h, fun e => congrArg Prod.fst e⟩

theorem observed_degree :
    relativeFinrank (a.contains_base n) = Nat.card (a.relativeObs n).range := by
  let _ := (cut_galois _ (level_lc p n)).1
  rw [relative_index,Subgroup.relIndex,← a.relative_ker n,Subgroup.index_ker]

theorem relative_le :
    relativeFinrank (a.contains_base n) ≤ Nat.card a.record.Q := by
  let _ : Finite a.record.Q := a.ready.1
  rw [a.observed_degree n]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem observed_unram [NumberField (a.observedField n)]
    {v : Nat.Primes} (hv : v ∉ priorSupport E χ ∅ U) (ne : v ≠ p) : Unram (M₀) v := by
  apply (unram_iff_ker _ (a.combined_lc n) v).mpr
  intro g hg
  exact Prod.ext (a.observation_unramified v hv g hg) (level_unram p v n ne hg)

#print axioms observed_power
#print axioms relative_le
#print axioms observed_unram

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
